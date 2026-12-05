module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.CyclicDales
public import Papers.arxiv_2105_10388.Defs

/-!
# Cyclic Pinnacle Orderings and Gap-Prefix Characterization

Bridge between linear pinnacle words in `\mathcal{O}(S)`
(`Papers.arxiv_2105_10388.admissibleOrderings`) and cyclic pinnacle-index orderings in
`Papers.arxiv_2105_10388.CyclicPerm (S.card + 1)`, together with the characterization of
admissible cyclic orderings via prefix sums of pinnacle gaps `n_k` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_10388.cyclicOrderingToWord`,
  `Papers.arxiv_2105_10388.cyclicOrderingToWord_injective`,
  `Papers.arxiv_2105_10388.IsAdmissibleCyclicOrdering`,
  `Papers.arxiv_2105_10388.admissibleCyclicOrderingsEquiv`,
  `Papers.arxiv_2105_10388.admissibleOrderings_empty`,
  `Papers.arxiv_2105_10388.card_admissibleOrderings_empty`.
- `Papers.arxiv_2105_10388.daleSubRank_le`,
  `Papers.arxiv_2105_10388.sum_pinnacleGap_range_eq`,
  `Papers.arxiv_2105_10388.isAdmissibleCyclicOrdering_iff`,
  `Papers.arxiv_2105_10388.isAdmissibleCyclicOrdering_iff_of_admissible`.

## Source correspondence

`main.tex` (Section 4, lines 1443–1458):
- Cyclic ordering bridge and `d = 0` base case (lines 1443–1445, 1458): `cyclicOrderingToWord`,
  `IsAdmissibleCyclicOrdering`, `cyclicPinnacleSet_mk_extendPermLast`,
  `isAdmissibleCyclicOrdering_iff_exists_cyclicPerm`, `admissibleCyclicOrderingsEquiv`,
  `admissibleOrderings_empty`, `card_admissibleOrderings_empty`.
- `` (lines 1446–1456): `isAdmissibleCyclicOrdering_iff`,
  `isAdmissibleCyclicOrdering_iff_of_admissible`.

## Formalization Notes

In `` (`main.tex` lines 1446–1453), `D_{[\tau]}` has `d + 1` dales only when `d ≥ 1`
(as noted in `main.tex` lines 1097–1104 and 1458); requiring `1 ≤ S.card` makes ``
exact (`Papers.arxiv_2105_10388.isAdmissibleCyclicOrdering_iff`), with `d = 0` handled by
`Papers.arxiv_2105_10388.admissibleOrderings_empty` and the `d = 0` counterexample proved in
`Papers.arxiv_2105_10388.AdmissibleOrderings`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

/-! ### Bridge between linear pinnacle words and cyclic pinnacle-index orderings -/

section OrderingBridge

/-- The linear pinnacle word of `S` associated with `τ : CyclicPerm (S.card + 1)`, rotating `τ` via
`CyclicPerm.equivPermInit S.card` so `Fin.last S.card` sits last and applying
`S.orderEmbOfFin rfl` to the preceding `S.card` indices. -/
def cyclicOrderingToWord (S : Finset ℕ) (τ : CyclicPerm (S.card + 1)) : List ℕ :=
  List.ofFn (fun i : Fin S.card ↦ S.orderEmbOfFin rfl (CyclicPerm.equivPermInit S.card τ i))

theorem cyclicOrderingToWord_def (S : Finset ℕ) (τ : CyclicPerm (S.card + 1)) :
    cyclicOrderingToWord S τ =
      List.ofFn (fun i ↦ S.orderEmbOfFin rfl (CyclicPerm.equivPermInit S.card τ i)) := rfl

@[simp, grind =] theorem length_cyclicOrderingToWord (S : Finset ℕ) (τ : CyclicPerm (S.card + 1)) :
    (cyclicOrderingToWord S τ).length = S.card := by simp [cyclicOrderingToWord_def]

@[simp, grind =] theorem getElem_cyclicOrderingToWord (S : Finset ℕ) (τ : CyclicPerm (S.card + 1))
    (i : ℕ) (hi : i < (cyclicOrderingToWord S τ).length) :
    (cyclicOrderingToWord S τ)[i] = S.orderEmbOfFin rfl
      (CyclicPerm.equivPermInit S.card τ ⟨i, (length_cyclicOrderingToWord S τ) ▸ hi⟩) := by
  simp [cyclicOrderingToWord_def]

/-- Every word `cyclicOrderingToWord S τ` is duplicate-free. -/
theorem nodup_cyclicOrderingToWord (S : Finset ℕ) (τ : CyclicPerm (S.card + 1)) :
    (cyclicOrderingToWord S τ).Nodup :=
  List.nodup_ofFn.mpr
    ((S.orderEmbOfFin rfl).injective.comp (CyclicPerm.equivPermInit S.card τ).injective)

@[simp, grind =] theorem mem_cyclicOrderingToWord_iff (S : Finset ℕ)
    (τ : CyclicPerm (S.card + 1)) {x : ℕ} : x ∈ cyclicOrderingToWord S τ ↔ x ∈ S := by
  rw [cyclicOrderingToWord_def, List.mem_ofFn]
  refine ⟨fun ⟨_, h⟩ ↦ h ▸ Finset.orderEmbOfFin_mem S rfl _, fun hx ↦ ?_⟩
  obtain ⟨j, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
  exact ⟨(CyclicPerm.equivPermInit S.card τ).symm j, by simp⟩

@[simp, grind =] theorem toFinset_cyclicOrderingToWord (S : Finset ℕ)
    (τ : CyclicPerm (S.card + 1)) : (cyclicOrderingToWord S τ).toFinset = S := by ext x; simp

/-- The word `cyclicOrderingToWord S τ` is a list permutation of `S.sort (· ≤ ·)`. -/
theorem perm_cyclicOrderingToWord_sort (S : Finset ℕ) (τ : CyclicPerm (S.card + 1)) :
    (cyclicOrderingToWord S τ).Perm (S.sort (· ≤ ·)) :=
  (List.perm_ext_iff_of_nodup (nodup_cyclicOrderingToWord S τ) (S.sort_nodup (· ≤ ·))).mpr
    fun x ↦ by rw [mem_cyclicOrderingToWord_iff, Finset.mem_sort]

/-- Assigning a linear pinnacle word to a cyclic pinnacle-index ordering is injective. -/
theorem cyclicOrderingToWord_injective (S : Finset ℕ) :
    Function.Injective (cyclicOrderingToWord S) := fun _ _ h ↦
  (CyclicPerm.equivPermInit S.card).injective <| Equiv.ext fun i ↦
    (S.orderEmbOfFin rfl).injective (congrFun (List.ofFn_injective h) i)

/-- A cyclic pinnacle-index ordering `τ : CyclicPerm (S.card + 1)` is admissible for `S` when
`cyclicOrderingToWord S τ ∈ admissibleOrderings S`. -/
def IsAdmissibleCyclicOrdering (S : Finset ℕ) (τ : CyclicPerm (S.card + 1)) : Prop :=
  cyclicOrderingToWord S τ ∈ admissibleOrderings S

theorem isAdmissibleCyclicOrdering_def (S : Finset ℕ) (τ : CyclicPerm (S.card + 1)) :
    IsAdmissibleCyclicOrdering S τ ↔ cyclicOrderingToWord S τ ∈ admissibleOrderings S := Iff.rfl

/-- Computable decidability of `IsAdmissibleCyclicOrdering`. -/
instance instDecidableIsAdmissibleCyclicOrdering (S : Finset ℕ) (τ : CyclicPerm (S.card + 1)) :
    Decidable (IsAdmissibleCyclicOrdering S τ) :=
  inferInstanceAs (Decidable (cyclicOrderingToWord S τ ∈ admissibleOrderings S))

/-- For `1 ≤ n` and `S ⊆ [1, n]`, `τ` is admissible for `S` iff some `π : Equiv.Perm (Fin n)`
satisfies `pinnacleSet π = S` and `pinnacleWord π = cyclicOrderingToWord S τ`. -/
theorem isAdmissibleCyclicOrdering_iff_exists_perm {S : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hS : S ⊆ Finset.Icc 1 n) (τ : CyclicPerm (S.card + 1)) :
    IsAdmissibleCyclicOrdering S τ ↔
      ∃ π : Equiv.Perm (Fin n), pinnacleSet π = S ∧ pinnacleWord π = cyclicOrderingToWord S τ :=
  mem_admissibleOrderings_iff_of_subset hn hS

/-- Appending `Fin.last n` via `extendPermLast` and passing to `CyclicPerm (n + 1)` adjoins `n + 1`
to `pinnacleSet π` when `1 ≤ n`. -/
theorem cyclicPinnacleSet_mk_extendPermLast {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    cyclicPinnacleSet (CyclicPerm.mk (extendPermLast π)) = insert (n + 1) (pinnacleSet π) := by
  rw [← CyclicPerm.equivPermInit_symm_apply, cyclicPinnacleSet_equivPermInit_symm hn,
    ← pinnacleSet_def]

/-- Characterization of `IsAdmissibleCyclicOrdering S τ` via `c : CyclicPerm (n + 1)` (constructed
via `extendPermLast`) with `cyclicPinnacleSet c = insert (n + 1) S` for `1 ≤ n` and `S ⊆ [1, n]`. -/
theorem isAdmissibleCyclicOrdering_iff_exists_cyclicPerm {S : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hS : S ⊆ Finset.Icc 1 n) (τ : CyclicPerm (S.card + 1)) :
    IsAdmissibleCyclicOrdering S τ ↔
      ∃ c : CyclicPerm (n + 1), cyclicPinnacleSet c = insert (n + 1) S ∧
        pinnacleWord (CyclicPerm.equivPermInit n c) = cyclicOrderingToWord S τ := by
  rw [isAdmissibleCyclicOrdering_iff_exists_perm hn hS]
  refine ⟨fun ⟨π, hpin, hword⟩ ↦ ⟨CyclicPerm.mk (extendPermLast π),
      hpin ▸ cyclicPinnacleSet_mk_extendPermLast hn π, by simpa using hword⟩, ?_⟩
  rintro ⟨c, hpin, hword⟩; set π := CyclicPerm.equivPermInit n c
  have hc : CyclicPerm.mk (extendPermLast π) = c := (CyclicPerm.equivPermInit n).symm_apply_apply c
  rw [← hc, cyclicPinnacleSet_mk_extendPermLast hn] at hpin
  have hnot_π : n + 1 ∉ pinnacleSet π := fun hm ↦ by
    have := (Finset.mem_Icc.mp (pinnacleSet_subset_Icc π hm)).2; omega
  have hnot_S : n + 1 ∉ S := fun hm ↦ by have := (Finset.mem_Icc.mp (hS hm)).2; omega
  have herase := congrArg (fun A : Finset ℕ ↦ A.erase (n + 1)) hpin
  exact ⟨π, by simpa only [Finset.erase_insert hnot_π, Finset.erase_insert hnot_S] using herase,
    hword⟩

/-- Canonical bijection between admissible cyclic orderings of `S` in `CyclicPerm (S.card + 1)` and
linear admissible pinnacle orderings `admissibleOrderings S`. -/
def admissibleCyclicOrderingsEquiv (S : Finset ℕ) :
    {τ : CyclicPerm (S.card + 1) // IsAdmissibleCyclicOrdering S τ} ≃ admissibleOrderings S :=
  have hl_len : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)
  have hl_nd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hperm : ∀ w ∈ admissibleOrderings S, w.Perm (S.sort (· ≤ ·)) := fun w hw ↦ by
    obtain ⟨_, π, _, hs, hw_eq⟩ := mem_admissibleOrderings_iff.mp hw
    rw [← hw_eq, ← hs]; exact perm_pinnacleWord_sort π
  let toPerm (w : List ℕ) (hw : w.Perm (S.sort (· ≤ ·))) : Equiv.Perm (Fin S.card) :=
    have hw_len : w.length = S.card := hw.length_eq.trans hl_len
    { toFun := fun i ↦ ⟨(S.sort (· ≤ ·)).idxOf (w[i.val]'(i.isLt.trans_eq hw_len.symm)),
        (List.idxOf_lt_length_iff.mpr (hw.mem_iff.mp (List.getElem_mem _))).trans_eq hl_len⟩
      invFun := fun j ↦ ⟨w.idxOf ((S.sort (· ≤ ·))[j.val]'(j.isLt.trans_eq hl_len.symm)),
        (List.idxOf_lt_length_iff.mpr (hw.mem_iff.mpr (List.getElem_mem _))).trans_eq hw_len⟩
      left_inv := fun _ ↦ Fin.ext
        (by simp [List.getElem_idxOf, (hw.nodup_iff.mpr hl_nd).idxOf_getElem])
      right_inv := fun _ ↦ Fin.ext (by simp [List.getElem_idxOf, hl_nd.idxOf_getElem]) }
  have hword : ∀ (w : List ℕ) (hw : w.Perm (S.sort (· ≤ ·))),
      cyclicOrderingToWord S ((CyclicPerm.equivPermInit S.card).symm (toPerm w hw)) = w :=
    fun w hw ↦ List.ext_getElem (by simp [hw.length_eq.trans hl_len]) fun i _ _ ↦ by
      rw [getElem_cyclicOrderingToWord, Equiv.apply_symm_apply, Finset.orderEmbOfFin_apply]
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hw.mem_iff.mp (List.getElem_mem _)))
  { toFun := fun τ ↦ ⟨cyclicOrderingToWord S τ.1, τ.2⟩
    invFun := fun w ↦ ⟨(CyclicPerm.equivPermInit S.card).symm (toPerm w.1 (hperm w.1 w.2)), by
      rw [isAdmissibleCyclicOrdering_def, hword w.1 (hperm w.1 w.2)]; exact w.2⟩
    left_inv := fun τ ↦ Subtype.ext (cyclicOrderingToWord_injective S (hword _ (hperm _ τ.2)))
    right_inv := fun w ↦ Subtype.ext (hword w.1 (hperm w.1 w.2)) }

@[simp, grind =] theorem admissibleCyclicOrderingsEquiv_apply (S : Finset ℕ)
    (τ : {τ : CyclicPerm (S.card + 1) // IsAdmissibleCyclicOrdering S τ}) :
    (admissibleCyclicOrderingsEquiv S τ).1 = cyclicOrderingToWord S τ.1 := rfl

/-- `#\mathcal{O}(S)` equals the number of admissible cyclic orderings in
`CyclicPerm (S.card + 1)`. -/
theorem card_admissibleOrderings_eq_card_admissibleCyclicOrdering (S : Finset ℕ) :
    (admissibleOrderings S).card =
      #{τ : CyclicPerm (S.card + 1) | IsAdmissibleCyclicOrdering S τ} := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (admissibleCyclicOrderingsEquiv S),
    Fintype.card_subtype]

/-- The empty pinnacle set `∅` has the unique admissible ordering `[]`. -/
@[simp, grind =] theorem admissibleOrderings_empty : admissibleOrderings ∅ = {[]} := by
  ext σ; rw [Finset.mem_singleton, mem_admissibleOrderings_iff]
  refine ⟨fun ⟨_, π, _, hpin, h⟩ ↦ h ▸ List.eq_nil_of_length_eq_zero
    (by rw [length_pinnacleWord π, hpin, Finset.card_empty]), fun h ↦ h ▸ ⟨1, 1, le_rfl,
    pinnacleSet_one 1, List.eq_nil_of_length_eq_zero
      (by rw [length_pinnacleWord, pinnacleSet_one, Finset.card_empty])⟩⟩

/-- The empty pinnacle set has exactly `1` admissible ordering. -/
theorem card_admissibleOrderings_empty : (admissibleOrderings ∅).card = 1 := by
  simp

end OrderingBridge

/-! ### Characterization of admissible cyclic orderings -/

section AdmissibleOrderingCharacterization

/-- Every ordered dale rank `daleSubRank B j` is bounded above by `d`. -/
theorem daleSubRank_le {d : ℕ} (B : Finset (DaleElem d)) (j : ℕ) : daleSubRank B j ≤ d :=
  if h : 1 ≤ j ∧ j ≤ B.card then (daleSubRank_bounds B h.1 h.2).2 else by simp [daleSubRank_def, h]

/-- For `m ≤ S.card`, the prefix sum of the first `m` pinnacle gaps is independent of `n`. -/
theorem sum_pinnacleGap_range_eq {S : Finset ℕ} (n₁ n₂ : ℕ) {m : ℕ} (hm : m ≤ S.card) :
    ∑ k ∈ Finset.range m, pinnacleGap S n₁ k = ∑ k ∈ Finset.range m, pinnacleGap S n₂ k :=
  Finset.sum_congr rfl fun _ hk ↦
    pinnacleGap_eq_of_lt_card n₁ n₂ (lt_of_lt_of_le (Finset.mem_range.mp hk) hm)

private lemma card_sdiff_filter_lt_orderEmbOfFin {S : Finset ℕ} {n : ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (r : Fin S.card) :
    ((Finset.Icc 1 n \ S).filter (· < S.orderEmbOfFin rfl r)).card =
      ∑ k ∈ Finset.range (r.val + 1), pinnacleGap S n k := by
  set s := S.orderEmbOfFin rfl r
  let A := S.filter (· < s)
  have hcard_A : A.card = r.val := by
    have himg : (Finset.Iio r).image (S.orderEmbOfFin rfl) = A := by
      ext x; simp only [A, Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
      refine ⟨fun ⟨i, hi, hx⟩ ↦ hx ▸ ⟨Finset.orderEmbOfFin_mem S rfl i,
          (S.orderEmbOfFin rfl).lt_iff_lt.mpr hi⟩, fun ⟨hxS, hlt⟩ ↦ ?_⟩
      obtain ⟨i, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      exact ⟨i, (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective, Fin.card_Iio]
  obtain ⟨hs_ge, hs_le⟩ := Finset.mem_Icc.mp (hS (Finset.orderEmbOfFin_mem S rfl r))
  rw [sum_pinnacleGap_prefix (Nat.succ_le_of_lt r.isLt) (fun x hx ↦ (Finset.mem_Icc.mp (hS hx)).1),
    pinnacleBoundary_of_lt S n (Nat.succ_pos r.val) (by simp)]
  have hsub_eq : (⟨r.val + 1 - 1, by simp⟩ : Fin S.card) = r := Fin.ext (by simp)
  have hA_sub : A ⊆ Finset.Icc 1 (s - 1) := fun x hx ↦ by
    obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
    have := (Finset.mem_Icc.mp (hS hxS)).1; rw [Finset.mem_Icc]; omega
  have hB_eq : (Finset.Icc 1 n \ S).filter (· < s) = Finset.Icc 1 (s - 1) \ A := by
    ext x; simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨h1, _⟩, hxS⟩, hlt⟩ ↦ ⟨⟨h1, by omega⟩, fun ⟨h, _⟩ ↦ hxS h⟩,
      fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨⟨⟨h1, by omega⟩, fun hxS ↦ hnot ⟨hxS, by omega⟩⟩, by omega⟩⟩
  rw [hsub_eq, hB_eq, Finset.card_sdiff_of_subset hA_sub, Nat.card_Icc, hcard_A]; omega

private def linearGapDale {d : ℕ} (hd : 1 ≤ d) (τ : CyclicPerm (d + 1)) (a : Fin (d + 1)) :
    DaleElem d := permDaleGap hd (extendPermLast (CyclicPerm.equivPermInit d τ)) (cyclicPrev a)

private lemma linearGapDale_injective {d : ℕ} (hd : 1 ≤ d) (τ : CyclicPerm (d + 1)) :
    Function.Injective (linearGapDale hd τ) :=
  (permDaleGap_injective hd _).comp cyclicPrev_injective

private lemma image_linearGapDale {d : ℕ} (hd : 1 ≤ d) (τ : CyclicPerm (d + 1)) :
    Finset.univ.image (linearGapDale hd τ) = daleRankSet τ := by
  conv_rhs => rw [← (CyclicPerm.equivPermInit d).symm_apply_apply τ,
    CyclicPerm.equivPermInit_symm_apply, daleRankSet_mk_of_pos hd]
  ext y; simp only [linearGapDale, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨cyclicPrev a, ha⟩,
    fun ⟨k, hk⟩ ↦ ⟨cyclicNext k, by simpa [cyclicPrev_cyclicNext] using hk⟩⟩

private lemma rank_linearGapDale_le_castSucc {d : ℕ} (hd : 1 ≤ d) (τ : CyclicPerm (d + 1))
    (k : Fin d) : (linearGapDale hd τ k.castSucc).rank ≤ CyclicPerm.equivPermInit d τ k := by
  rw [Fin.le_iff_val_le_val, linearGapDale, rank_permDaleGap, cyclicNext_cyclicPrev,
    extendPermLast_castSucc, Fin.val_castSucc]; exact Nat.min_le_right _ _

private lemma rank_linearGapDale_le_succ {d : ℕ} (hd : 1 ≤ d) (τ : CyclicPerm (d + 1))
    (k : Fin d) : (linearGapDale hd τ k.succ).rank ≤ CyclicPerm.equivPermInit d τ k := by
  have hprev : cyclicPrev k.succ = k.castSucc := by
    ext; simp only [val_cyclicPrev, Fin.val_succ, Fin.val_castSucc]
    have heq : k.val + 1 + (d + 1) - 1 = k.val + (d + 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt k.isLt)]
  rw [Fin.le_iff_val_le_val, linearGapDale, hprev, rank_permDaleGap, extendPermLast_castSucc,
    Fin.val_castSucc]; exact Nat.min_le_left _ _

private lemma filter_finRange_eq_ofFn {n d : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (f : Fin d → Fin n) (hmono : StrictMono f) (hiff : ∀ j : Fin n, p j ↔ j ∈ Set.range f) :
    (List.finRange n).filter (fun j ↦ decide (p j)) = List.ofFn f := by
  have hp₁ : List.Pairwise (· < ·) ((List.finRange n).filter (fun j ↦ decide (p j))) :=
    (List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simpa [Fin.lt_def] using hij).filter _
  have hp₂ : List.Pairwise (· < ·) (List.ofFn f) := List.pairwise_iff_getElem.mpr
    fun _ _ _ _ hij ↦ by simp only [List.getElem_ofFn]; exact hmono hij
  have hperm : ((List.finRange n).filter (fun j ↦ decide (p j))).Perm (List.ofFn f) :=
    (List.perm_ext_iff_of_nodup (hp₁.imp ne_of_lt) (hp₂.imp ne_of_lt)).mpr fun x ↦ by
      simp [hiff x, List.mem_ofFn]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd h₁ (not_lt_of_gt h₂)) hp₁ hp₂

private lemma isAdmissibleCyclicOrdering_only_if {S : Finset ℕ} {n : ℕ}
    (hd : 1 ≤ S.card) (hn : 1 ≤ n) (hS_sub : S ⊆ Finset.Icc 1 n)
    (τ : CyclicPerm (S.card + 1)) (hadm : IsAdmissibleCyclicOrdering S τ) :
    ∀ j : ℕ, 1 ≤ j → j ≤ S.card + 1 →
      j ≤ ∑ k ∈ Finset.range (daleSubRank (daleRankSet τ) j), pinnacleGap S n k := by
  obtain ⟨π, hpin, hword⟩ := (isAdmissibleCyclicOrdering_iff_exists_perm hn hS_sub τ).mp hadm
  let d := S.card; let σ := CyclicPerm.equivPermInit d τ; let σ' := extendPermLast σ
  let P : Finset (Fin n) := Finset.univ.filter π.IsPeakAt
  have hP_card : P.card = d := by
    rw [← card_peakSet π, ← card_pinnacleSet_eq_card_peakSet π, hpin]
  let p : Fin d ↪o Fin n := P.orderEmbOfFin hP_card
  have hp_peak : ∀ m : Fin d, π.IsPeakAt (p m) := fun m ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem P hP_card m)).2
  have hp_gap : ∀ (m₁ m₂ : Fin d), m₁ < m₂ → (p m₁).val + 1 < (p m₂).val := fun m₁ m₂ hlt ↦ by
    have hlt_p : (p m₁).val < (p m₂).val := p.strictMono hlt
    have hne : (p m₁).val + 1 ≠ (p m₂).val := fun heq ↦
      not_mem_peakSet_add_one π ((mem_peakSet_iff π).mpr ⟨p m₁, hp_peak m₁, rfl⟩)
        (heq ▸ (mem_peakSet_iff π).mpr ⟨p m₂, hp_peak m₂, rfl⟩)
    omega
  have hp_filt : (List.finRange n).filter (fun i ↦ decide (π.IsPeakAt i)) = List.ofFn p :=
    filter_finRange_eq_ofFn π.IsPeakAt p p.strictMono fun j ↦ by
      rw [Finset.range_orderEmbOfFin]; simp [P]
  have hp_val : ∀ m : Fin d, (π (p m)).val + 1 = S.orderEmbOfFin rfl (σ m) := fun m ↦ by
    have h1 : pinnacleWord π = List.ofFn (fun k : Fin d ↦ (π (p k)).val + 1) := by
      rw [pinnacleWord_def, Equiv.Perm.peakWord_def, hp_filt, List.map_map,
        List.map_ofFn]; rfl
    exact congrFun
      (List.ofFn_injective (h1.symm.trans (hword.trans (cyclicOrderingToWord_def S τ)))) m
  have hprev_lt : ∀ a : Fin (d + 1), σ' (cyclicPrev a) < σ' a → (cyclicPrev a).val < d :=
    fun a hlt ↦ by
      by_contra hc
      have hlast : cyclicPrev a = Fin.last d :=
        Fin.ext (by simp only [Fin.val_last]; have := (cyclicPrev a).isLt; omega)
      rw [hlast, extendPermLast_last] at hlt; exact absurd hlt (not_lt_of_ge (Fin.le_last _))
  have hcur_lt : ∀ a : Fin (d + 1), ¬ σ' (cyclicPrev a) < σ' a → a.val < d := fun a hge ↦ by
    by_contra hc
    have hlast : a = Fin.last d := Fin.ext (by simp only [Fin.val_last]; have := a.isLt; omega)
    rw [hlast] at hge
    have hne : cyclicPrev (Fin.last d) ≠ Fin.last d := cyclicPrev_ne_self (by omega) _
    exact hge (by
      rw [extendPermLast_last]
      exact lt_of_le_of_ne (Fin.le_last _) fun h ↦
        hne (σ'.injective (h.trans (extendPermLast_last σ).symm)))
  let rightIdx (m : Fin d) : Fin n :=
    ⟨(p m).val + 1, ((Equiv.Perm.isPeakAt_iff π (p m)).mp (hp_peak m)).2.1⟩
  let leftIdx (m : Fin d) : Fin n := ⟨(p m).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (p m).isLt⟩
  let q : Fin (d + 1) → Fin n := fun a ↦
    if hlt : σ' (cyclicPrev a) < σ' a then rightIdx ⟨(cyclicPrev a).val, hprev_lt a hlt⟩
    else leftIdx ⟨a.val, hcur_lt a hlt⟩
  have hq_bounds : ∀ a : Fin (d + 1),
      (∀ ha0 : 0 < a.val, (p ⟨a.val - 1, by have := a.isLt; omega⟩).val < (q a).val) ∧
      (∀ had : a.val < d, (q a).val < (p ⟨a.val, had⟩).val) := fun a ↦ by
    dsimp only [q]; split_ifs with hlt
    · have hk_lt := hprev_lt a hlt
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun ha0 ↦ by
        have : (cyclicPrev a).val = d := by
          simp [val_cyclicPrev, ha0, Nat.mod_eq_of_lt (Nat.lt_succ_self d)]
        omega
      have hm_eq : (⟨(cyclicPrev a).val, hk_lt⟩ : Fin d) =
          ⟨a.val - 1, by have := a.isLt; omega⟩ := Fin.ext (by
        simp only [val_cyclicPrev]
        have heq : a.val + (d + 1) - 1 = a.val - 1 + (d + 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := a.isLt; omega)])
      rw [hm_eq]; refine ⟨fun _ ↦ by dsimp [rightIdx]; omega, fun had ↦ ?_⟩
      have := hp_gap ⟨a.val - 1, by have := a.isLt; omega⟩ ⟨a.val, had⟩
        (Fin.lt_def.mpr (by dsimp; omega))
      dsimp [rightIdx]; omega
    · have ha_lt := hcur_lt a hlt
      have := ((Equiv.Perm.isPeakAt_iff π (p ⟨a.val, ha_lt⟩)).mp (hp_peak _)).1
      refine ⟨fun ha0 ↦ ?_, fun _ ↦ by dsimp [leftIdx]; omega⟩
      have := hp_gap ⟨a.val - 1, by have := a.isLt; omega⟩ ⟨a.val, ha_lt⟩
        (Fin.lt_def.mpr (by dsimp; omega))
      dsimp [leftIdx]; omega
  have hq_mono : StrictMono q := fun a₁ a₂ h12 ↦ by
    have ha₁_lt : a₁.val < d := by have := a₂.isLt; omega
    have := (hq_bounds a₁).2 ha₁_lt; have := (hq_bounds a₂).1 (by omega)
    have : (p ⟨a₁.val, ha₁_lt⟩).val ≤ (p ⟨a₂.val - 1, by have := a₂.isLt; omega⟩).val :=
      p.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))
    exact Fin.lt_def.mpr (by omega)
  have hq_not_S : ∀ a : Fin (d + 1), (π (q a)).val + 1 ∉ S := fun a hmS ↦ by
    rw [← hpin, mem_pinnacleSet_iff] at hmS
    obtain ⟨i, hi_peak, hi_eq⟩ := hmS
    have hqi : i = q a := π.injective (Fin.ext (Nat.add_right_cancel hi_eq))
    obtain ⟨m, hm_eq⟩ : q a ∈ Set.range p := by
      rw [Finset.range_orderEmbOfFin, ← hqi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_peak⟩
    by_cases ha0 : 0 < a.val
    · have hm1 : a.val - 1 < m.val := p.lt_iff_lt.mp (hm_eq.symm ▸ (hq_bounds a).1 ha0)
      by_cases had : a.val < d
      · have hm2 : m.val < a.val := p.lt_iff_lt.mp (hm_eq.symm ▸ (hq_bounds a).2 had); omega
      · have := a.isLt; have := m.isLt; omega
    · have hm2 : m.val < a.val := p.lt_iff_lt.mp (hm_eq.symm ▸ (hq_bounds a).2 (by omega)); omega
  have hq_lt : ∀ a : Fin (d + 1),
      (π (q a)).val + 1 < S.orderEmbOfFin rfl (linearGapDale hd τ a).rank := fun a ↦ by
    have hnext : cyclicNext (cyclicPrev a) = a := cyclicNext_cyclicPrev a
    dsimp only [q]; split_ifs with hlt
    · set m : Fin d := ⟨(cyclicPrev a).val, hprev_lt a hlt⟩
      obtain ⟨_, _, _, hlt_r⟩ := (Equiv.Perm.isPeakAt_iff π (p m)).mp (hp_peak m)
      have hrank : (linearGapDale hd τ a).rank = σ m := Fin.ext (by
        rw [linearGapDale, rank_permDaleGap, hnext, Nat.min_eq_left (le_of_lt hlt)]
        exact congrArg Fin.val (extendPermLast_castSucc σ m))
      rw [hrank, ← hp_val m]; have hlt_v : (π (rightIdx m)).val < (π (p m)).val := hlt_r; omega
    · set m : Fin d := ⟨a.val, hcur_lt a hlt⟩
      obtain ⟨_, _, hlt_l, _⟩ := (Equiv.Perm.isPeakAt_iff π (p m)).mp (hp_peak m)
      have hrank : (linearGapDale hd τ a).rank = σ m := Fin.ext (by
        rw [linearGapDale, rank_permDaleGap, hnext, Nat.min_eq_right (le_of_not_gt hlt)]
        exact congrArg Fin.val (extendPermLast_castSucc σ m))
      rw [hrank, ← hp_val m]; have hlt_v : (π (leftIdx m)).val < (π (p m)).val := hlt_l; omega
  intro j hj₁ hj₂
  let B := daleRankSet τ; have hB_card : B.card = d + 1 := card_daleRankSet hd τ
  let e : Fin B.card ↪o DaleElem d := B.orderEmbOfFin rfl
  let j₀ : Fin B.card := ⟨j - 1, by omega⟩; let r : Fin d := (e j₀).rank
  have hsubrank : daleSubRank B j = r.val + 1 := by
    simp [daleSubRank_def, hj₁, hB_card ▸ hj₂, e, j₀, r]
  change j ≤ ∑ k ∈ Finset.range (daleSubRank B j), pinnacleGap S n k
  rw [hsubrank, ← card_sdiff_filter_lt_orderEmbOfFin hS_sub r]
  let A : Finset (Fin (d + 1)) := Finset.univ.filter (fun a ↦ linearGapDale hd τ a ≤ e j₀)
  have hA_card : j ≤ A.card := by
    have himgA : A.image (linearGapDale hd τ) = B.filter (· ≤ e j₀) := by
      ext x; simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        ← image_linearGapDale hd τ]
      exact ⟨fun ⟨a, hle, hxa⟩ ↦ ⟨⟨a, hxa⟩, hxa ▸ hle⟩,
        fun ⟨⟨a, hxa⟩, hle⟩ ↦ ⟨a, hxa.symm ▸ hle, hxa⟩⟩
    have hsubIic : (Finset.Iic j₀).image e ⊆ B.filter (· ≤ e j₀) := fun _ hx ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem B rfl m, e.monotone (Finset.mem_Iic.mp hm)⟩
    have hcard_le := Finset.card_le_card hsubIic
    rw [Finset.card_image_of_injective _ e.injective, Fin.card_Iic, ← himgA,
      Finset.card_image_of_injective _ (linearGapDale_injective hd τ)] at hcard_le
    simpa [j₀, hj₁] using hcard_le
  let valMap : Fin (d + 1) → ℕ := fun a ↦ (π (q a)).val + 1
  have hval_inj : Function.Injective valMap := fun _ _ heq ↦
    hq_mono.injective (π.injective (Fin.ext (Nat.add_right_cancel heq)))
  have hval_sub : A.image valMap ⊆ (Finset.Icc 1 n \ S).filter (· < S.orderEmbOfFin rfl r) :=
    fun _ hx ↦ by
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hx
      have hs_le := (S.orderEmbOfFin rfl).monotone (DaleElem.rank_mono (Finset.mem_filter.mp haA).2)
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨?_, hq_not_S a⟩, lt_of_lt_of_le (hq_lt a) hs_le⟩
      rw [Finset.mem_Icc]; have := (π (q a)).isLt
      exact ⟨by dsimp [valMap]; omega, by dsimp [valMap]; omega⟩
  exact le_trans hA_card ((Finset.card_image_of_injective A hval_inj).symm ▸
    Finset.card_le_card hval_sub)

private lemma isAdmissibleCyclicOrdering_if {S : Finset ℕ} {n : ℕ}
    (hd : 1 ≤ S.card) (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n)
    (τ : CyclicPerm (S.card + 1))
    (hcond : ∀ j : ℕ, 1 ≤ j → j ≤ S.card + 1 →
      j ≤ ∑ k ∈ Finset.range (daleSubRank (daleRankSet τ) j), pinnacleGap S n k) :
    IsAdmissibleCyclicOrdering S τ := by
  let d := S.card; let σ := CyclicPerm.equivPermInit d τ
  have hS_sub : S ⊆ Finset.Icc 1 n := ((mem_admissiblePinnacleSets_iff_admissible hn).mp hS).2
  have hn_ge : 2 * d + 1 ≤ n := two_mul_card_add_one_le_of_mem_admissiblePinnacleSets hn hS
  rw [isAdmissibleCyclicOrdering_iff_exists_perm hn hS_sub]
  let T : Finset ℕ := Finset.Icc 1 n \ S
  have hT_card : T.card = n - d := by rw [Finset.card_sdiff_of_subset hS_sub, Nat.card_Icc]; omega
  let s : Fin d ↪o ℕ := S.orderEmbOfFin rfl; let t : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
  let B := daleRankSet τ
  have hB_card : B.card = d + 1 := card_daleRankSet hd τ
  let e : Fin (d + 1) ↪o DaleElem d := B.orderEmbOfFin hB_card
  have ht_lt : ∀ m : Fin (d + 1), t ⟨m.val, by omega⟩ < s (e m).rank := fun m ↦ by
    by_contra hnot
    have hs_le : s (e m).rank ≤ t ⟨m.val, by omega⟩ := le_of_not_gt hnot
    have hsubrank : daleSubRank B (m.val + 1) = (e m).rank.val + 1 := by
      have hm1 : 1 ≤ m.val + 1 := by omega
      have hm2 : m.val + 1 ≤ B.card := by omega
      simp only [daleSubRank_def, hm1, hm2, and_self, ↓reduceDIte]
      have heq : B.orderEmbOfFin rfl ⟨m.val + 1 - 1, by omega⟩ = B.orderEmbOfFin hB_card m :=
        Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
      rw [heq]
    have hj : m.val + 1 ≤ ∑ k ∈ Finset.range (daleSubRank B (m.val + 1)), pinnacleGap S n k :=
      hcond (m.val + 1) (by omega) (by omega)
    rw [hsubrank, ← card_sdiff_filter_lt_orderEmbOfFin hS_sub (e m).rank] at hj
    change m.val + 1 ≤ (T.filter (· < s (e m).rank)).card at hj
    have hfilt_sub : T.filter (· < s (e m).rank) ⊆
        (Finset.Iio (⟨m.val, by omega⟩ : Fin T.card)).image t := fun x hx ↦ by
      obtain ⟨hxT, hx_lt⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, rfl⟩ : x ∈ Set.range t := by rwa [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_Iio.mpr (t.lt_iff_lt.mp (lt_of_lt_of_le hx_lt hs_le)), rfl⟩
    have hcard_le := Finset.card_le_card hfilt_sub
    rw [Finset.card_image_of_injective _ t.injective, Fin.card_Iio] at hcard_le
    dsimp at hcard_le; omega
  have hgap_mem : ∀ a : Fin (d + 1), linearGapDale hd τ a ∈ B := fun a ↦ by
    change linearGapDale hd τ a ∈ daleRankSet τ
    rw [← image_linearGapDale hd τ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  let gapSub : Fin (d + 1) → B := fun a ↦ ⟨linearGapDale hd τ a, hgap_mem a⟩
  have hgapSub_bij : Function.Bijective gapSub :=
    (Fintype.bijective_iff_injective_and_card gapSub).mpr
      ⟨fun _ _ h ↦ linearGapDale_injective hd τ (congrArg Subtype.val h),
        by rw [Fintype.card_fin, Fintype.card_coe, hB_card]⟩
  let gapEquiv := Equiv.ofBijective gapSub hgapSub_bij
  let μ : Fin (d + 1) ≃ Fin (d + 1) := gapEquiv.trans (B.orderIsoOfFin hB_card).toEquiv.symm
  have hμ_lt : ∀ a : Fin (d + 1), (μ a).val < T.card := fun a ↦ by have := (μ a).isLt; omega
  let u : Fin (d + 1) → ℕ := fun a ↦ t ⟨(μ a).val, hμ_lt a⟩
  have hu_lt_gap : ∀ a : Fin (d + 1), u a < s (linearGapDale hd τ a).rank := fun a ↦ by
    have he_μ : e (μ a) = linearGapDale hd τ a :=
      congrArg Subtype.val ((B.orderIsoOfFin hB_card).toEquiv.apply_symm_apply (gapEquiv a))
    rw [← he_μ]; exact ht_lt (μ a)
  have hcast : ∀ k : Fin d, u k.castSucc < s (σ k) := fun k ↦
    lt_of_lt_of_le (hu_lt_gap k.castSucc) (s.monotone (rank_linearGapDale_le_castSucc hd τ k))
  have hsucc : ∀ k : Fin d, u k.succ < s (σ k) := fun k ↦
    lt_of_lt_of_le (hu_lt_gap k.succ) (s.monotone (rank_linearGapDale_le_succ hd τ k))
  let rem := n - (2 * d + 1)
  have hrem_eq : rem + (2 * d + 1) = n := Nat.sub_add_cancel hn_ge
  let tIdx : Fin n → Fin T.card := fun j ↦
    if hj : j.val < rem then ⟨n - d - 1 - j.val, by omega⟩
    else ⟨(μ ⟨(j.val - rem) / 2, by have := j.isLt; omega⟩).val, hμ_lt _⟩
  let f : Fin n → ℕ := fun j ↦
    if h : rem ≤ j.val ∧ (j.val - rem) % 2 = 1 then
      s (σ ⟨(j.val - rem) / 2, by have := j.isLt; omega⟩)
    else t (tIdx j)
  have hf_bounds : ∀ j : Fin n, 1 ≤ f j ∧ f j ≤ n := fun j ↦ by
    dsimp only [f]; split_ifs
    · exact Finset.mem_Icc.mp (hS_sub (Finset.orderEmbOfFin_mem S rfl _))
    · exact Finset.mem_Icc.mp (Finset.sdiff_subset (Finset.orderEmbOfFin_mem T rfl _))
  have hf_mem_S_iff : ∀ j : Fin n, f j ∈ S ↔ rem ≤ j.val ∧ (j.val - rem) % 2 = 1 := fun j ↦ by
    dsimp only [f]; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ Finset.orderEmbOfFin_mem S rfl _⟩
    · exact ⟨fun hm ↦ absurd hm (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem T rfl _)).2,
        fun h' ↦ absurd h' h⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    by_cases hj₁S : f j₁ ∈ S
    · have h1 := (hf_mem_S_iff j₁).mp hj₁S; have h2 := (hf_mem_S_iff j₂).mp (heq ▸ hj₁S)
      have hs_eq : s (σ ⟨(j₁.val - rem) / 2, by have := j₁.isLt; omega⟩) =
          s (σ ⟨(j₂.val - rem) / 2, by have := j₂.isLt; omega⟩) := by simpa [f, h1, h2] using heq
      have hdiv := congrArg Fin.val (σ.injective (s.injective hs_eq))
      exact Fin.ext (by dsimp at hdiv; omega)
    · have hnot1 := mt (hf_mem_S_iff j₁).mpr hj₁S
      have hnot2 := mt (hf_mem_S_iff j₂).mpr (heq ▸ hj₁S)
      simp only [f, hnot1, hnot2, ↓reduceDIte] at heq
      have hidx := congrArg Fin.val (t.injective heq)
      by_cases h1 : j₁.val < rem <;> by_cases h2 : j₂.val < rem <;>
        simp only [tIdx, h1, h2, ↓reduceDIte] at hidx
      · exact Fin.ext (by omega)
      · have := (μ ⟨(j₂.val - rem) / 2, by have := j₂.isLt; omega⟩).isLt; omega
      · have := (μ ⟨(j₁.val - rem) / 2, by have := j₁.isLt; omega⟩).isLt; omega
      · have hdiv := congrArg Fin.val (μ.injective (Fin.ext hidx))
        exact Fin.ext (by dsimp at hdiv; omega)
  let g : Fin n → Fin n := fun j ↦ ⟨f j - 1, by have := hf_bounds j; omega⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
    have hv : f j₁ - 1 = f j₂ - 1 := congrArg Fin.val h
    have := (hf_bounds j₁).1; have := (hf_bounds j₂).1; exact hf_inj (by omega)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hπ_val : ∀ j : Fin n, (π j).val + 1 = f j := fun j ↦ by
    change f j - 1 + 1 = f j; have := (hf_bounds j).1; omega
  have hlt_iff : ∀ j₁ j₂ : Fin n, π j₁ < π j₂ ↔ f j₁ < f j₂ := fun j₁ j₂ ↦ by
    rw [Fin.lt_def, ← Nat.add_lt_add_iff_right (k := 1), hπ_val, hπ_val]
  have hf_even : ∀ (j : Fin n) (a : Fin (d + 1)), j.val = rem + 2 * a.val → f j = u a :=
    fun j a _ ↦ by
      have hnot : ¬ (rem ≤ j.val ∧ (j.val - rem) % 2 = 1) := by omega
      have hnot_lt : ¬ j.val < rem := by omega
      have hdiv : (j.val - rem) / 2 = a.val := by omega
      simp [f, tIdx, u, hnot, hnot_lt, hdiv]
  have hf_odd : ∀ (j : Fin n) (k : Fin d), j.val = rem + 2 * k.val + 1 → f j = s (σ k) :=
    fun j k _ ↦ by
      have hcond : rem ≤ j.val ∧ (j.val - rem) % 2 = 1 := ⟨by omega, by omega⟩
      have hdiv : (j.val - rem) / 2 = k.val := by omega
      simp [f, hcond, hdiv]
  have hpeak_iff : ∀ j : Fin n, π.IsPeakAt j ↔ rem ≤ j.val ∧ (j.val - rem) % 2 = 1 := fun j ↦ by
    refine ⟨fun hp ↦ ?_, fun ⟨hge, hmod⟩ ↦ ?_⟩
    · obtain ⟨hpos, h2, hlt1, hlt2⟩ := (Equiv.Perm.isPeakAt_iff π j).mp hp
      rw [hlt_iff] at hlt1 hlt2; by_contra hnot
      by_cases hj : j.val < rem
      · have hj1 : j.val - 1 < rem := by omega
        have hn1 : ¬ (rem ≤ j.val - 1 ∧ (j.val - 1 - rem) % 2 = 1) := by omega
        have hn0 : ¬ (rem ≤ j.val ∧ (j.val - rem) % 2 = 1) := by omega
        simp only [f, tIdx, hn1, hn0, hj1, hj, ↓reduceDIte] at hlt1
        exact lt_asymm hlt1 (t.lt_iff_lt.mpr (by simp; omega))
      · let k : Fin d := ⟨(j.val - rem) / 2, by omega⟩
        rw [hf_even j k.castSucc (by dsimp [k]; omega),
          hf_odd ⟨j.val + 1, h2⟩ k (by dsimp [k]; omega)] at hlt2
        exact lt_asymm hlt2 (hcast k)
    · let k : Fin d := ⟨(j.val - rem) / 2, by have := j.isLt; omega⟩
      have hj_eq : j.val = rem + 2 * k.val + 1 := by dsimp [k]; omega
      have h2 : j.val + 1 < n := by have := k.isLt; omega
      refine (Equiv.Perm.isPeakAt_iff π j).mpr ⟨by omega, h2, ?_, ?_⟩
      · rw [hlt_iff, hf_even _ k.castSucc (by dsimp; omega), hf_odd j k hj_eq]; exact hcast k
      · rw [hlt_iff, hf_even _ k.succ (by dsimp; omega), hf_odd j k hj_eq]; exact hsucc k
  let p_mk : Fin d → Fin n := fun k ↦ ⟨rem + 2 * k.val + 1, by have := k.isLt; omega⟩
  have hp_filt : (List.finRange n).filter (fun j ↦ decide (π.IsPeakAt j)) = List.ofFn p_mk :=
    filter_finRange_eq_ofFn π.IsPeakAt p_mk
      (fun _ _ h12 ↦ Fin.lt_def.mpr (by dsimp [p_mk]; omega)) fun j ↦ by
        rw [hpeak_iff]
        exact ⟨fun ⟨_, hmod⟩ ↦
            ⟨⟨(j.val - rem) / 2, by have := j.isLt; omega⟩, Fin.ext (by dsimp [p_mk]; omega)⟩,
          fun ⟨k, hk⟩ ↦ hk ▸ ⟨by dsimp [p_mk]; omega, by dsimp [p_mk]; omega⟩⟩
  have hpword : pinnacleWord π = cyclicOrderingToWord S τ := by
    rw [pinnacleWord_def, Equiv.Perm.peakWord_def, hp_filt, List.map_map, List.map_ofFn,
      cyclicOrderingToWord_def]
    exact congrArg List.ofFn (funext fun k ↦ (hπ_val (p_mk k)).trans (hf_odd (p_mk k) k rfl))
  exact ⟨π, by rw [← toFinset_pinnacleWord π, hpword, toFinset_cyclicOrderingToWord], hpword⟩

/-- For `1 ≤ S.card`, `1 ≤ n`, and `S ∈ admissiblePinnacleSets n`, a cyclic pinnacle-index ordering
`τ : CyclicPerm (S.card + 1)` is admissible iff `j ≤ ∑_{k < r_j} n_k` holds for every
`1 ≤ j ≤ S.card + 1`, where `r_j = daleSubRank (daleRankSet τ) j` and `n_k = pinnacleGap S n k`. -/
theorem isAdmissibleCyclicOrdering_iff {S : Finset ℕ} {n : ℕ}
    (hd : 1 ≤ S.card) (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n)
    (τ : CyclicPerm (S.card + 1)) :
    IsAdmissibleCyclicOrdering S τ ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ S.card + 1 →
        j ≤ ∑ k ∈ Finset.range (daleSubRank (daleRankSet τ) j), pinnacleGap S n k :=
  ⟨isAdmissibleCyclicOrdering_only_if hd hn
    ((mem_admissiblePinnacleSets_iff_admissible hn).mp hS).2 τ,
   isAdmissibleCyclicOrdering_if hd hn hS τ⟩

/-- Ambient-independent characterization of admissible cyclic orderings for any nonempty admissible
pinnacle set `S`. -/
theorem isAdmissibleCyclicOrdering_iff_of_admissible {S : Finset ℕ}
    (hd : 1 ≤ S.card) (hS : IsAdmissiblePinnacleSet S) (τ : CyclicPerm (S.card + 1)) :
    IsAdmissibleCyclicOrdering S τ ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ S.card + 1 →
        j ≤ ∑ k ∈ Finset.range (daleSubRank (daleRankSet τ) j), pinnacleGap S (S.sup id) k := by
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hd
  have hs₀_3 := three_le_of_mem_of_isAdmissiblePinnacleSet hS s₀ hs₀
  have hsup_ge : 1 ≤ S.sup id := by have := Finset.le_sup (f := id) hs₀; dsimp at this; omega
  have hsub : S ⊆ Finset.Icc 1 (S.sup id) := fun x hx ↦ by
    have h3 := three_le_of_mem_of_isAdmissiblePinnacleSet hS x hx
    have hle := Finset.le_sup (f := id) hx; rw [Finset.mem_Icc]; dsimp at hle; omega
  exact isAdmissibleCyclicOrdering_iff hd hsup_ge
    ((mem_admissiblePinnacleSets_iff_admissible hsup_ge).mpr ⟨hS, hsub⟩) τ

end AdmissibleOrderingCharacterization

end Papers.arxiv_2105_10388
