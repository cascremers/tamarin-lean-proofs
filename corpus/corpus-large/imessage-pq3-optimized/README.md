# iMessage PQ3 with proof automation

The certificate experiment uses Kevin Milner’s [Model Optimisation pull request](https://github.com/tamarin-pq3/tamarin-pq3/pull/1). It adds proof tactics and 59 auxiliary lemmas to the 32 lemmas of the [original model](../imessage-pq3/model.spthy) by Felix Linker, Ralf Sasse and David Basin. Both versions use the [MIT licence](LICENSE).

Run these commands from the [proof collection root](../../../README.md#fetch-external-models).

```sh
python3 fetch_models.py imessage-pq3-optimized
python3 fetch_models.py --check imessage-pq3-optimized
```

The first command retrieves [the pinned revision](https://github.com/tamarin-pq3/tamarin-pq3/blob/246694934d7e2a608fb804d3e0ce661d84609f00/model.spthy) as `corpus/corpus-large/imessage-pq3-optimized/model.spthy`. The second verifies its SHA-256 digest offline. These commands prepare the input only. The 91 lemmas belong to a separate experiment outside the frozen proof index.
