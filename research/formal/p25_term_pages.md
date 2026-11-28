# Typed proof terms and compact local dictionaries for the three-cap upper bound

The three replays use the same absolute clause IDs and signed order. The geometric bank has 54,960 original clauses. Page numbers start at zero and contain 1,024 learned rows each, except the final 257-row page. The whole packet has 804,097 learned rows. The full counting tree has a separate clause-binding obligation. [Forest proof](trivial_search_forest.md)

The cumulative scalar bridge now proves that the first **262,144 learned clauses** hold for every original selector, through absolute ID 317,103 inclusive. The full compressed dictionary, every individual source page and its actual marked-prefix theorem have separate certificates. [Scalar source, ranges and reproducibility](bit_rup_absolute.md)

## Typed replay

`Census.BitRup.Terms.Curry` expresses a signed clause as a function from denials of all its literals to falsehood. The theorem `curry_iff` proves equivalence to the signed-list satisfaction predicate. Each unit antecedent forces one Boolean value. Applying the final antecedent to the denied literals produces a contradiction. Every older clause is checked against its absolute ID and actual literals. Each conclusion must agree with the packed global dictionary.

`BitRupTermCompiler.lean` reads untrusted JSON and constructs ordinary Lean theorem terms. It sends each closed theorem to `Lean.addDecl` and rejects the debug option that disables kernel type checking. The replay uses `checked_rup_block` with asynchronous elaboration disabled. Changing the first antecedent's ID to zero leaves the printed literals intact and produces a kernel let-declaration type mismatch. Pages build independently. The cumulative Result transports each page across the proved equality of earlier dictionary rows. Cached proof objects are bound to the dynamic JSON, generated Lean source, compiler, imported objects and resulting object by SHA-256.

Pages 16 through 95 each have a verified Step, covering 81,920 learned clauses beyond the scalar prefix of 16,384. The Steps use only `propext` and `Quot.sound`. The 80 compiled Steps occupy roughly 570 MiB. The scalar engine uses less disk for later pages.

## Compact local replay

Page 96 has 1,087 distinct earlier clause masks and 1,024 new goals. Lean checks each earlier mask against its actual older global row, each new mask against its global goal, and all unit and conflict steps on this small local dictionary. `Census.P25LocalMask.extend` proves that these three checks transfer satisfaction back to the global page. `Census.P25LocalMask.P0096.bound` verified all 1,024 rows and uses only `propext`, `Classical.choice` and `Quot.sound`. The bounded page occupied 3.3 MiB including generated sources.

## Unconditional result

`Census.P25Mixed.selectors` proves, for every original selector and every absolute ID below 154,288, satisfaction of the actual final `Bank.row`. This covers all 54,960 original clauses and the first 99,328 learned clauses. The 16 scalar, 80 typed, and one local-mask page compose without any assumption about unidentified selectors. The root reports only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Prepare the packet and original bank as in [the geometric input check](p25_original.md). Build the scalar prefix and immutable signed dictionary as in [the scalar replay](bit_rup_absolute.md). Use `--count 16384` for the scalar proof and `--count 804097 --stage data` for the bank. Run the following in Bash from `formal/` with Lean 4.24.0 on PATH. The commands assume separate directories at `/tmp/p25-shared` and `/tmp/p25-bank`, and a complete original proof at `/tmp/p25-original`.

~~~sh
mkdir -p /tmp/p25-tools
export LEAN_PATH="/tmp/p25-tools:/tmp/p25-shared/olean:/tmp/p25-bank/olean:/tmp/p25-original:${LEAN_PATH:-}"
for m in BitRupTerms BitRupTermBlocks BitRupTermCompiler BitRupTermTransfer BitRupLocalMask
do
  lean -j1 -s 49152 -o "/tmp/p25-tools/$m.olean" "$m.lean"
done
d=(--deps /tmp/p25-tools --deps /tmp/p25-shared/olean --deps /tmp/p25-bank/olean --deps /tmp/p25-original)
python -B p25_term_pages.py /tmp/marked-upper /tmp/p25-typed "${d[@]}" --start 16 --stop 96 --jobs 2 --bootstrap shared
python -B p25_term_pages.py /tmp/marked-upper /tmp/p25-typed "${d[@]}" --stop 1 --negative-control
python -B p25_local_mask.py /tmp/marked-upper /tmp/p25-local 96 "${d[@]}"
python -B p25_mixed_prefix.py /tmp/p25-mixed "${d[@]}" --deps /tmp/p25-typed --deps /tmp/p25-local --marked
~~~

The scripts accept `--lean /path/to/lean` if the binary lives outside their project-relative default. The marked command additionally requires `P25SharedBankAlignment` and `P25UpperOriginal`. The full original-selector upper bound requires the remaining learned clauses and the forest's canonical clause binding.
