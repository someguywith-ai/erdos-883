# L5 report: rank domination, forced vertices, m-ranges, Lemma D (P2 steps 3, 4, 6, 7, 8)

## Deliverable
`lean/Erdos883/Domination.lean` (808 lines, namespace `Erdos883.Dom`). Built with
`lake build Erdos883.Domination` (olean present). It is not imported from `Erdos883.lean`.
- No `sorry`, no `native_decide`.
- `#print axioms` on every main theorem: ⊆ {propext, Classical.choice, Quot.sound}. Some use fewer.
- The exact statements are in `agents/l5/INTERFACE.md`.

Everything is abstract. `α` is any linear order, `V : Finset α` is the universe, and
`rk V x = #{v ∈ V | v ≤ x}` (1-based rank). Bounds `g` are any functions that are monotone in both
arguments, into any preorder. Goodness is `DGood`/`Good` from Lists.lean, and `goodList_iff_good`
links it to `Assembly.GoodList`.

Technical note: Mathlib's `Finset.sort` / `orderEmbOfFin` is not built in this project, so the file
defines `srt` (core `List.mergeSort` of `toList`) with its own API.

## What is proved (by part)
(a) **Rank domination.** `rank_domination`: index i of the ascending sort of S ⊆ V has V-rank ≥ i+1.
  Equivalently, the i-th largest has rank ≥ k−i+1 (`rank_domination_largest`). Also proved:
  - top-K windows (`rank_domination_top`, `topWin_rank_domination`, `topWin_forall₂` against
    `modelWin c K = (c−K+1..c)`);
  - deletion form (`rank_domination_sdiff`);
  - `rk_max'_ge` (rank u* ≥ k) and `rk_lt_rk_max'`.

(b) **Position-wise domination.** Proved:
  - `chainDem_forall₂`: monotone g plus entrywise-larger chain gives entrywise-larger demands;
  - `IL_forall₂` and `IL_map`;
  - `SubDom` ("delete some model entries, raise the rest"), closed under append, cons and trans;
  - `SubDom.dgood` (DGood monotonicity) and `good_append_replicate` (via `shift_lemma`).
  Template `bridge_chain_dom` shows the composition: the actual top-j bridges in IL order dominate
  the chain `IL(k0−j+1..k0)` at rank level.

(c) **Lemma X, both forms.** Proved:
  - `lemmaX_tau` (threshold form: more than r elements of C with rank ≥ x gives rank(τ_def) ≥ x)
    and `lemmaX_tau_card` (mode P: X = c − r);
  - `lemmaX_u'` ((y−1) + #{non-P units with rank in [y,R)} < |S| gives rank(u') ≥ y), its mode-P
    form `lemmaX_u'_card`, and the version packaged for U_A and u* = max, `lemmaX_u'_top`
    (condition ≤ k−2). In each case τ_def and u' are defined as `max'`.

(d) **m-ranges.** Proved:
  - `IL_dom_prefix_list`: if y_i ≥ x_{s+i} and x is sorted, then IL y dominates the prefix of IL x;
  - `IL_mrange_chain`: SubDom for chains `p ++ IL x` and `p' ++ IL y`, which covers the X/τ_def or
    u' prefix;
  - `chainDem_subDom_prefix`;
  - `IL_last_prefix_list`: last(y) ≥ last(x).
  The general engine is `IL_dom_gen`, which assumes domination only at the light positions
  (2q+1 < n) and the heavy positions (2q < n).

(e) **Lemma D (family C).** Proved:
  - `IL_dom_ext` / `IL_dom_ext_sorted`: the longer actual list dominates the model on the first
    |x| IL entries;
  - `IL_extra_pair`: every extra pair k ≥ J0−1 has its light entry ≥ y_p and its heavy entry
    ≥ y_{p+1}, where p = (J0−1)/2;
  - `lemmaD_index`: P2's c = max(1, ⌊J0/2⌋) ≤ p+1, so y_p ≥ b+c and y_{p+1} ≥ b+c+1;
  - `chainDem_extend` and `lemmaD_IL`: the actual demands dominate the model demands followed by
    (J−J0) copies of λ;
  - `IL_last_ext` (pad).

## Finding: a gap in P2's Lemma D (family C, UU shape, j0 = 2, w ≥ 1)
P2 §2 step 8 claims that the actual list dominates the model list plus w copies of λ_x, including
the pad. In crit.c (`eval_diag` and `eval_diag_coarse`, shape UU) the pad is
`lbETU(cch[L-1], bch[Lb-1])` with `Lb = j0−1`. For j0 = 2 the model bridge chain is `IL(klo)`, so
the pad uses U-rank klo.

At δ = r − rlo = 1 the actual bridges are (f, u*), where f is the top of U_A∖{u*, u'}. The IL order
is (u*, f), so the pad uses f, whose rank is only guaranteed ≥ b+1 = klo−1.

Concrete instance in rank space: klo = 5, b = 3, U_A has ranks 1..6, u* = 6, u' = 5, f = 4.
- Actual pad uses LTU(·, 4).
- Model pad uses LTU(·, 5).
- Lean witness: `example : (IL [5]).getLast? = some 5 ∧ (IL [4,6]).getLast? = some 4 := by decide`.

Because LTU is nondecreasing, the model pad can exceed the actual lower bound. The domination claim
is therefore false in this case, and C(n)'s family-C passes for such boxes are not justified as
stated.

Repair: in family C, UU, j0 = 2, w ≥ 1, use bridge rank b+1 (= klo−1) in the pad. This is
justified by the proved lemma `IL_last_free_profile`, which gives last(IL y) ≥ b + ⌈J/2⌉ ≥ b+1.
For j0 ≥ 3, and for TU, P2's pad is correct (`IL_last_ext` / `IL_dom_ext`).

Not done: re-running crit with this fix. P2 describes family C as a speed-up for the strip region,
so the boxes may well pass by other families or with the corrected pad, but that must be
re-checked by whoever owns the C(n) run (L6 or P2).

I re-derived the other parts of P2 steps 3–8 by hand against crit.c's model lists. They match:
- fixed bottoms b+1+i and a+1+i;
- j ≤ k and t ≤ NT−r automatic;
- r+t constant;
- UU bridge list (free…, u*) in family A/B;
- the λ_x index clamps only lower values.

## What remains (not in my scope / not done)
- The pool-count lemmas (actual |X_d| ≥ g(rank, rank) for LEv, LT, LTT, LTU, and disjointness of
  the E∪S and T pools: step 5) and the definitions of X and Y as min-over-u (mode E). These belong to
  L6's checker. My lemmas take them as the monotone `g` and the threshold hypotheses.
- A single theorem "model list good ⇒ Supplies A m" for each shape and family. The pieces are all
  here (`topWin_forall₂`, `lemmaX_*`, `IL_mrange_chain`, `lemmaD_IL`, `SubDom.dgood`,
  `goodList_iff_good`), but assembling them requires L6's concrete bound functions and box
  semantics.
