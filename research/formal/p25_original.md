# Geometric premises of the unrestricted three-cap certificate

The original input bank contains 54,960 clauses in the order of the SHA-pinned, unblocked `p2_5.inputs.xz` packet. Global literal codes `2*i` and `2*i+1` denote the negative and positive chart choices. Of the input rows, 29 enforce an original edge row, 6,870 exclude overlapping charts, and 48,061 express a prescribed polygon closure. The generator rejects other input types.

`Census.P25UpperChunks.original_valid` is an unconditional theorem about every original three-cap selector. For every input index below 54,960 it proves that the selector satisfies the corresponding ordered signed clause. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. The proof uses the original chart domains and polygon equations, independently of search output or positive witnesses.

From `formal/`, use the pinned Lean 4.24.0 executable, Python, a C++17 compiler and python-sat for packet reconstruction. An existing packet with the pinned digests can be reused. The numerical proof itself uses Lean's standard library.

~~~sh
python -B generate.py
python -B trivial_search_upper_replay.py /tmp/marked-upper p2_5
python -B p25_original_check.py /tmp/marked-upper /tmp/p25-original --build --jobs 2
~~~

All 430 shards and the full aggregate passed. An independent source-only bootstrap also rebuilt the geometric dependencies and the first 128 inputs. The ordered signed-bank source has SHA-256 `1f389239b7656bab17c752f8f75e7926169cf7c27ee9b2b55d2f6edfab2e3ef3`. Each completed 128-clause shard can be reused. The driver fingerprints its source and the imported proof objects before reusing it. Generated data use the absolute dictionary IDs, and all shards feed the same source-level root. Checking the original bank is distinct from checking derived clauses and the quantitative counting tree. [Complete numerical certificate](trivial_search_upper.md)


## Adjacent two-cap input bank

The same geometry checker accepts `--table p1_4`. The original unblocked dictionary has 67,557 clauses on 414 charts. Its 29 row clauses, 9,185 clash clauses and 58,343 polygon clauses contain no model-blocking assumptions. The pinned Lean 4.24.0 kernel checked all 528 original signed pages. `Census.P14UpperChunks.original_valid` proves every original selector satisfies every clause at its actual signed ID 0 through 67,556. Its transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. Independent regeneration reproduced the 531 signed-data, checker, page and aggregate sources byte for byte. The SHA-256 of the sorted `sha256sum` lines over those files is `f5391eafc3c54662c595800b505f53d5096ea3775adbb35883e1ef952569e9ad`. The original signed-bank data source has SHA-256 `caa48726ff4ac1e65e9049ac44888d74f4cc4d7c2c4bbcb7fc907d7057ccfabe`.

The [absolute-ID prefix](p14_absolute_prefix.md) extends this theorem through all of the first 1,024 derived rows. The quantitative upper bound is still open in Lean. The [chart-408 proof](p14_direct_column.md) already closes that whole column through a targeted refutation. The original three-cap generator still emits all 433 prior sources byte for byte.

~~~sh
python -B trivial_search_upper_replay.py /tmp/marked-upper p1_4
python -B p25_original_check.py /tmp/marked-upper /tmp/p14-input --table p1_4 --build
~~~

For a shorter replay, `--limit 49152` still builds the separate original prefix used in the chart-pair certificates.
