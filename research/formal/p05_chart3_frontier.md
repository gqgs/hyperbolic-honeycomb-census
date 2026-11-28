# An eight-bit frontier for chart 3

The original chart-3 count satisfies its target upper bound of 3,096 if and only if 121 explicitly named, unblocked original-mask inequalities hold. The largest upper value required on any branch is 220. The chart-3 root itself is still pending in Lean.

Start with the [three-term decomposition](p05_chart3_reduction.md). In each of its two larger terms, split on the 42 choices of original row 12. Only for choice 323, split once more on the 22 choices of original row 15. This produces 63 leaves per term. For the first term their allocations sum to 2,032, with 42 positive entries and a maximum of 220. For the second term they sum to 864, with 31 positive entries and a maximum of 134. Each list contains the three globally excluded options 113, 182, and 322 once. Removing them leaves 60 original subcubes per term. The third term, bounded by 100, keeps its coefficient of two. Of the 121 obligations, 74 require a positive bound and 47 require a zero.

`Census.P05Chart3.Frontier.upper_iff_121` makes both implications precise. The checked original row identities partition the count. The 126 leaf allocations are independently verified lower bounds from the 28,354 accepted witnesses. Thus any attained upper bound at the root forces every subcube to attain its own allocation. Conversely the indicated subcube upper bounds sum to the root upper bound. The two numerical quota lists are exported as `caps95` and `caps97`, in the order of `leaves [95,49,3]` and `leaves [97,49,3]`. `lowerCount` gives the certified allocation of a concrete seed directly. The whole equivalence reports only `propext`, `Classical.choice`, and `Quot.sound`.

The original complete row packet gives a second, external cross-check, using only original geometric split rules and the chart-3 seed. Its 29,422-node branch has 3,096 distinct terminal masks. The terminal set equals the independent positive bank restricted to chart 3. Each of the 127 allocations before zero removal agrees. This checks every omission and every terminal in the external row packet branch. It does not supply the 121 kernel upper proofs.

A comparison with the 85,988- and 92,765-record minimized chart-2 DAG packets found six direct reusable zero keys among the 53 initial zero quotas. They are precisely the three globally excluded singletons already removed in both base families. Adding the chart-3-forced 351 and closing polygon prefixes does not yield further immediate hits. Shared contradictions deeper in the residual searches may still reduce replay cost. The remaining quotas fit the existing eight-bit bounds. This makes the 100 branch and individual positive and zero subcubes independent candidates for the original indexed arithmetic checker. The 18-bit reference limit must still be checked against each generated DAG.

After building [the chart-3 reduction](p05_chart3_reduction.md) and staging the original positive masks, run from `formal/`:

```sh
lake env python -B p05_chart3_frontier.py --output .p05-chart3 \
  --masks .trivial-search/p0_5.masks --build
python -B p05_chart3_packet.py --masks .trivial-search/p0_5.masks
```

For the optional cross-branch reuse profile, add `--shared .p05-chart2/candidates/p05_chart2_right_short.gdg.xz --shared .p05-chart2/candidates/p05_chart2_left_short.gdg.xz` to the packet replay. The generator writes only `P05Chart3Quota95.lean` and `P05Chart3Quota97.lean`. Their equality to the original witness-column populations is checked by the kernel. Each source file can be regenerated from the same masks without access to the original upper packet.
