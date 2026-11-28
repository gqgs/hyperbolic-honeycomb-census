# Exact right chart-2 fiber

The unrestricted `p0_5` selector table has exactly **100** completions containing charts 2 and 51. The kernel-checked statement is

```lean
Census.P05Chart2.RightCheckpoint.exact100 :
  Census.TrivialMask.count Census.p0_5 (2^51 ||| 2^2) = 100
```

The upper bound uses 85,988 original geometric deductions. The lower bound is the earlier `Census.P05Chart2.lower51` witness count. Each is available independently of the chart-50 branch. The equality and the complete right arithmetic root both print `[propext, Classical.choice, Quot.sound]` under Lean 4.24.0.

From the formal directory and the upstream environment documented in `p05_chart2_replay.md`, run

```sh
sha256sum -c p05_chart2_right_sources.sha256
sha256sum -c p05_chart2_sources.sha256
python -B p05_chart2_checkpoint.py
python -B p05_chart2_right_exact.py
```

To join an already verified right root, use `python -B p05_chart2_right_exact.py --join-only`. The arithmetic input SHA-256 is `169b66c20b4556479900369f51624531b3c72d33f2fd54858ea3e805f68b6e56`. The 363-source replay manifest SHA-256 is `33eee3beed79c8592b3615958771750f05881e5cf342969e685c4daf09f7e48b`. This hashes the concatenated `sha256sum` lines sorted by module name for the modules recorded in the completed replay journal, including the four checker prerequisites. The chart-50 fiber and the whole chart-2 equality were pending when this independent right checkpoint was recorded.
