#!/bin/sh
# Install an exact methodology source tree for the studies. Ignore Lake's build products.
set -eu
start=$(pwd -P)
cd "$(dirname "$0")"
pin=$(cat method.tree)
if [ "$#" -gt 1 ]; then
    echo "usage: ./setup.sh [path-to-tamarin-lean]" >&2
    exit 2
fi
tmp=$(mktemp -d .method-XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" -eq 1 ]; then
    case $1 in /*) src=$1 ;; *) src=$start/$1 ;; esac
elif [ -e .method ] || [ -L .method ]; then
    src=.method
elif [ -z "${TAMARIN_LEAN_URL:-}" ] && [ -z "${TAMARIN_LEAN_REV:-}" ] && [ -d ../tamarin-lean ]; then
    src=../tamarin-lean
else
    url=${TAMARIN_LEAN_URL:-https://github.com/cascremers/tamarin-lean.git}
    rev=${TAMARIN_LEAN_REV:-$(cat method.rev)}
    git init -q "$tmp/source"
    if ! git -C "$tmp/source" fetch --quiet --depth 1 --no-tags -- "$url" "$rev"; then
        echo "Cannot fetch tamarin-lean. Check repository access or run ./setup.sh /path/to/tamarin-lean with the pinned sources." >&2
        exit 1
    fi
    git -C "$tmp/source" checkout --quiet --detach FETCH_HEAD
    src=$tmp/source
fi
if [ ! -f "$src/tamarin/lakefile.toml" ]; then
    echo "Missing $src/tamarin/lakefile.toml. See README.md for the required tamarin-lean checkout." >&2
    exit 1
fi
src=$(cd "$src" && pwd -P)
# A tree pin also works in a Zenodo tarball or after splitting out a new Git history.
# Build a private index so this check never stages files in either checkout.
git init -q --bare --object-format=sha1 "$tmp/index.git"
index_git() {
    git -c core.autocrlf=false -c core.fileMode=true --git-dir="$tmp/index.git" --work-tree="$src" "$@"
}
index_git add -f -- . ':(exclude,glob)**/.lake/**' ':(exclude,glob)**/__pycache__/**'
actual=$(index_git write-tree)
if [ "$actual" != "$pin" ]; then
    echo "Expected methodology tree $pin, found $actual in $src." >&2
    echo "Use the tamarin-lean revision in method.rev or its matching archive. See README.md." >&2
    exit 1
fi
if [ -e .method ] || [ -L .method ]; then
    if [ ! .method -ef "$src" ]; then
        echo "A different .method already exists. Move it aside before switching checkouts." >&2
        exit 1
    fi
elif [ "$src" = "$(pwd -P)/$tmp/source" ]; then
    mv "$tmp/source" .method
elif [ -d ../tamarin-lean ] && [ ../tamarin-lean -ef "$src" ]; then
    ln -s ../tamarin-lean .method
else
    ln -s "$src" .method
fi
printf 'Verified tamarin-lean tree %s\n' "$pin"
