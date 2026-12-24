# Large Tamarin case studies

The upstream sources for 19 case studies specify no licence, so this repository omits their Tamarin models and the Lean files that embed them. To retrieve all external models and generate the corresponding Lean files, run [`fetch_models.py`](../../fetch_models.py) from this directory with Python 3.10 or later and curl installed.

```sh
python3 ../../fetch_models.py
```

The script also retrieves the MIT-licensed [optimized iMessage PQ3 model](imessage-pq3-optimized/README.md) for the certificate experiment. To fetch individual studies or verify downloads, see [Fetch external models](../../README.md#fetch-external-models).
