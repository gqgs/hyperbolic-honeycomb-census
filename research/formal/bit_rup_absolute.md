# Incremental replay of the unrestricted three-cap learned clauses

The private `p2_5` certificate numbers its 54,960 original clauses from zero. The 804,097 learned clauses occupy IDs 54,960 through 859,056. Literal codes `2*i` and `2*i+1` denote the negative and positive occurrences of chart `i`. Both replays below use these absolute clause IDs for every unit and conflict reference in the CRUP1 packet. They accept only the pinned input and RUP archives. The source of the original clause with a given ID is fixed by first-occurrence deduplication in the input archive.

## Independently closed selector prefix

`Census.P25UpperChunks.learned_valid` proves that every original full selector satisfies the 2,048 learned clauses with IDs 54,960 through 57,007. The first page uses 1,024 ordered signed-list equalities to import the previous selector theorem. The second page has 5,795 references and uses 1,819 distinct original clauses. For each used input, a compact ticket records its absolute ID, ordered signed literals and a geometry witness. Lean checks the witness against the original selector problem and also checks the ordered list against `P25UpperChunks.original`. Every learned or conflict antecedent must have a smaller absolute ID. Unused original slots have a tautological default in the reduction, and a separate Boolean test requires an actual ticket for each cited original. Page two imports the first page's proved earlier assertions.

An independently checked variant `Census.P25UpperChunks.from_originals` gives every signed clause below ID 57,008 assuming the full original bank is satisfied. The unconditional learned theorem covers every original full selector and uses no premise about missing models or blocked selectors. Both theorem roots printed only `propext`, `Classical.choice` and `Quot.sound`. The shared source checker and exact literal interpretation are in [the original-bank notes](p25_original.md).

## Shared dictionary and reusable RUP pages

`bit_rup_shared.py` streams the CRUP1 records into 1,024-row pages, with 257 rows on the final page. Each learned signed list is a length followed by its base-1,024 literal digits. Within each 16-row block the generator chooses a fixed integer width and concatenates its values. It encodes proof hints separately. The page lookup balances complete power-of-two ranges and retains each completed range for later pages. A kernel proof on each page establishes equality with the preceding page throughout its earlier learned interval.

`Census.P25SharedRup.maskDigits_eq` proves that shift-and-OR decoding gives the exact signed-clause mask. Both the scalar checker and the external tree can therefore use the same original code bank. The per-page `extend` theorem accepts a satisfaction proof for the previous frontier. The cumulative `Pxxxx.consequence` composes each new proof with its checked predecessors. It quantifies over every assignment satisfying all 54,960 original clauses. The optional `Pxxxx.selectors` applies the independent geometric theorem for all originals. Each page's numerical tests import data without importing earlier test shards.

The first 8,192 learned clauses passed 64 kernel reduction shards. The eight pages took 161.0 seconds of summed Lean worker time and peaked at 894,380 KiB RSS. Their source files, proof objects and build records occupied about 10.2 MiB. The conditional cumulative proof extends through page 15 and all 16,384 learned clauses, with final global ID 71,343. Its absolute references include 44,689 earlier learned antecedents and 9,077 distinct original clauses, with 97,635 references in total. The final-bank theorem `Census.P25SharedRup.Bank.boundary_P0015` proves every signed row below 71,344 for every assignment satisfying the original clauses. It printed only `propext`, `Classical.choice` and `Quot.sound`. At the first eight pages' measured rate the whole learned stage would take roughly 4.4 hours of single-worker time and 1.0 GiB of artifacts. Later environment sizes, the distribution of antecedents and any smaller retry batches can change those costs. A completed data page supplies its actual clause lookup independently of how far the RUP proof has progressed.

## Reproduce from private source

From `formal`, generate the chart tables and the pinned upper packet as documented in the [whole-selector reproduction](trivial_search_upper.md). Packet generation requires C++17 and python-sat. Kernel replay uses the pinned Lean 4.24.0 distribution and the Python standard library.

```sh
python -B generate.py
python -B trivial_search_upper_replay.py /tmp/marked-upper p2_5
python -B trivial_search_indices.py
python -B TrivialMaskPrefixCompact.py --data-only
python -B bit_rup_shared.py /tmp/p25-shared --directory /tmp/marked-upper --count 8192 --build
```

The last command compiles missing local Lean dependencies, creates the canonical original data module and builds all eight learned pages. Increase `--count` in an existing directory to extend the proof. Use multiples of 1,024 or the final count 804,097. Each retained object is identified by SHA-256 of its source, compiler binary, directly imported objects and resulting object. A working directory may reuse explicitly supplied prebuilt dependency directories. Every reduction uses `decide +kernel`. A worker samples Lean RSS and enforces a 1,120 MiB ceiling. If a test module fails, its reduction interval can be split down to individual rows on that page, and the chosen layout is recorded. A successful proof of the same page interval is still required.

For the independent 2,048-row selector proof, first reconstruct the released 1,024-row proof and provide the checked generic dependencies from the previous command.

```sh
python -B bit_rup_flat_upper.py /tmp/p25-pilot --directory /tmp/marked-upper --build --selectors
python -B bit_rup_absolute.py /tmp/p25-absolute --directory /tmp/marked-upper --count 2048 --prebuilt /tmp/p25-pilot/olean --prebuilt /tmp/p25-shared/olean --build
```

To build and share the complete signed dictionary before the full learned proof finishes, generate only its data modules.

```sh
python -B bit_rup_shared.py /tmp/p25-bank --directory /tmp/marked-upper --count 804097 --stage data --build
python -B bit_rup_shared_bank.py /tmp/p25-bank --count 804097 --verify-packet /tmp/marked-upper --build
```

All 786 signed data modules compiled. The 20,937,843 emitted source bytes yielded 357,622,256 bytes of data proof objects, with peak RSS 914,384 KiB observed in the complete-bank run. The run reused the first twelve previously verified modules.

An independent reader parses the emitted balanced Lean lookup expressions and decodes their literal digits. All 804,097 ordered learned lists matched the pinned CRUP stream, with no trailing records. The SHA-256 of the little-endian uint16 sequence of row lengths followed by each row's literal codes is `c0148749c8c83088dbfdb2a0301d16af8dfa56d5b50387196d3b0d40435ea644`.

Module `P25SharedBank` supplies `Census.P25SharedRup.Bank.row`, `.mask` and `.mask_eq`. Module `P25SharedBankAlignment` supplies the `row_Pxxxx` equalities under the appropriate earlier ID bound. The `local_Pxxxx` lemmas identify the packed local code selected by every ID in each page. To transport a cumulative RUP theorem into the final dictionary, run the bank script with `--anchor K` and add the RUP output's object directory to its `--prebuilt` paths. For example, `--anchor 15` emits `Bank.boundary_P0015` for all IDs below 71,344. The reusable per-page inputs are `P25SharedPxxxxData` and `Census.P25SharedRup.Pxxxx.code`. For example, `P0785` contains the last 257 rows.

For a full selector instantiation, produce the complete original proof with `p25_original_check.py` and pass its checked output directory to `bit_rup_shared.py --marked --build`. The complete three-cap upper bound additionally requires the separate quantitative tree theorem on these same signed clauses.

## Independent numerical intervals

Jobs can build disjoint inclusive page ranges against the one fully compiled bank. Each job writes the page hint module, test modules, a checked Step module and a hash-bound receipt. It reuses the bank's verified data object and produces no cumulative Result for that page. For example, the following command starts at page 97.

```sh
python -uB bit_rup_shared_steps.py /tmp/p25-steps --bank /tmp/p25-bank --directory /tmp/marked-upper --first 97 --last 160 --jobs 2 --build
python -uB bit_rup_shared_steps.py /tmp/p25-steps --bank /tmp/p25-bank --directory /tmp/marked-upper --first 97 --last 160 --compose-only --build
```

The theorem for page `k` is `Census.P25SharedRup.Pxxxx.extend`. It takes a proof that every preceding signed clause holds for the assignment, using the prior page's table, and returns that fact through the end of the current page. Use `Bank.row_Pxxxx` to move those equalities to the shared final dictionary when composing independently produced pages. The interval composer checks the page receipts, joins groups of up to eight Steps, then pairs the groups until one theorem covers the requested interval. For 97 through 160 its starting assumption concerns the preceding page 96 and all IDs below 154,288. Its conclusion concerns page 160 and every ID below 219,824. The composer runs one symbolic worker and accepts an explicit RSS limit. The separately checked numerical workers retain the 1,120 MiB ceiling. Each concrete interval requires a successful kernel check.

All 64 steps for pages 97 through 160 passed with 380,486 absolute references. Their numerical workers took a combined 1,497.87 seconds, sampled up to 1,121,688 KiB RSS, and generated about 62.4 MB including sources and objects. The mixed checkpoint `Census.P25SharedRup.I0097_0160.selectors` discharges both the original input hypotheses and the page-96 seed. It proves that every full original selector satisfies all final-bank IDs below 219,824, including 164,864 learned clauses. Its printed axioms are `propext`, `Classical.choice` and `Quot.sound`. The isolated symbolic join took 8.909 seconds with sampled peaks of 2,189,624 KiB RSS and 110,300 KiB anonymous memory. Most of the imported pages were file-backed. A 700 MiB available-system-memory floor applied throughout. Minimum observed availability was 5,028 MiB.

The interval composer accepts `--mixed` for the typed 16–95 seed and the checked local page 96. As a lower-memory source alternative, compile scalar Steps 16 through 95 in a separate directory. Run its `--compose-only --scalar-seed96` with the previously checked page-15 Result and local page-96 Step directories on the prebuilt path. Then select `--scalar-marked` instead of `--mixed` for an interval beginning at 97. The fallback leaves every later checked Step untouched. The active mixed run used the typed seed. For larger symbolic joins `--compose-anon-mib`, `--compose-rss-mib` and `--memory-floor` enable separate guards and a per-module memory report.

`p25_scalar_steps_layout.json.xz` records the exact reduction grouping and the SHA-256 of each checked page’s generated sources and signed-bank source. To replay pages in the release, add `--layout p25_scalar_steps_layout.json.xz` to the numerical command. Omitting `--build` regenerates and checks the source fingerprints without invoking a new numerical kernel run. The verified continuation through page 255 checked 926,937 references over 159 pages. Its kernel theorem `Census.P25SharedRup.I0097_0255.selectors` proves all final-bank IDs below 317,104 for every original `p2_5` selector, including 262,144 learned rows. Its only printed axioms are `propext`, `Classical.choice` and `Quot.sound`. The final join took 22.909 seconds and reached 1,787,512 KiB sampled RSS and 114,304 KiB anonymous. The 159-page layout for 97 through 255 has SHA-256 `4589004f3eb5c512f40c4dc1170862aae94e64343605736da12bd310f5ba4394`.

The next marked checkpoint `Census.P25SharedRup.I0097_0393.selectors` gives all final-bank IDs below 458,416 on every original `p2_5` selector. This includes 403,456 learned clauses. In particular, it covers every dictionary ID through 457,853 required by the reduced counting-tree recipe. The 297 scalar Steps from pages 97 through 393 verified 1,784,174 antecedent references. The isolated final join printed the same three standard axioms and took 43.440 seconds, with sampled peaks of 1,517,156 KiB RSS and 127,460 KiB anonymous memory. The measured minimum available system memory was 3,325 MiB. The independently regenerated 22,684-byte layout has SHA-256 `ed641dad279b6c526f8aa835e79ffcea058fd4df4a2dfbfcbb7465df772d0be7`.

The new hand sources are `BitRupAbsolute.lean`, `bit_rup_absolute.py`, `BitRupShared.lean`, `bit_rup_shared.py`, `bit_rup_shared_bank.py` and `bit_rup_shared_steps.py`. The generated page code, reduction layouts, objects and logs belong in the chosen work directory.

## Paused replay and the retained upper pages

The released selector theorem through page 393 is sufficient for the reduced counting recipe's signed-clause premise. To replay it, first prepare the original proof, the shared signed bank and the page-96 seed using the [mixed-prefix commands](p25_term_pages.md). With their directory names, run the following from `formal/` in Bash.

```sh
d=(--prebuilt /tmp/p25-original --prebuilt /tmp/p25-shared/olean --prebuilt /tmp/p25-tools --prebuilt /tmp/p25-typed --prebuilt /tmp/p25-local --prebuilt /tmp/p25-mixed)
python -B bit_rup_shared_steps.py /tmp/p25-steps --bank /tmp/p25-bank --directory /tmp/marked-upper --first 97 --last 393 --layout p25_scalar_steps_layout.json.xz "${d[@]}" --build
python -B bit_rup_shared_steps.py /tmp/p25-steps --bank /tmp/p25-bank --directory /tmp/marked-upper --first 97 --last 393 --compose-only --mixed --compose-rss-mib 3584 --compose-anon-mib 1536 --memory-floor 700 "${d[@]}" --build
```

The replay also retains 303 individually checked later page extensions covering pages 394–443, 468–471, 496–608 and 650–785. They certify another 309,505 learned implication steps with 1,826,568 antecedent references. Each extension accepts a proof that its earlier dictionary rows hold. The remaining 89 pages of the original unrestricted proof are 444–467, 472–495 and 609–649. These intervals contain 91,136 learned rows. All numerical workers stopped at completed page boundaries.

File `p25_scalar_tail_layout.json.xz` contains the four later intervals' source fingerprints and layouts. The 23,136-byte compressed file has SHA-256 `0c15d507cba4a849327a0856c7f84a9fccf672ed78825ab0261a0bf0093adea8`. A separate read-only audit matched all 5,205 generated source files and checked objects for these four intervals to their individual build stamps and retained receipts. To reproduce a saved interval, use the first command above with its page endpoints and the tail layout. To export a possibly disjoint set of checked pages, use `--checked-only --export-layout`. This selection preserves the dependency on the earlier dictionary for every saved Step. The geometry-to-register correspondence and the counting-tree theorem have their own proof obligations.
