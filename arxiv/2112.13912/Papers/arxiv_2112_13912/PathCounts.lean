module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.PathClassification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Enumeration of Maximum-Inner-Distance Hamiltonian Paths

Lean 4 formalization of the path enumeration theorem (Theorem 3.7) and its graph-theoretic
counterparts from Section 3.3 of Omar Aceval Garcia, *On the Number of Maximum Inner Distance
Latin Squares* (`arXiv:2112.13912v1`):

- Injectivity and exact cardinalities of positive-tail Type 1 and Type 2 extended difference rows
  (`natCard_type1Pos`, `natCard_type2Pos`).
- Pairwise disjointness across the six pieces of the path classification (zero-tail `±rowC`,
  positive/negative Type 1, and positive/negative Type 2).
- Exact enumeration of normal maximum-inner-distance rows (`evenMiDPathCount_eq`,
  `evenMiDPathCount_of_even`, `evenMiDPathCount_four_mul`, `evenMiDPathCount_four_mul_add_two`).
- Equivalence with rooted and unrooted Hamiltonian walks on `maxDistGraph (2 * m)`
  (`natCard_normalHamiltonianWalk_maxDistGraph`, `natCard_hamiltonianWalk_maxDistGraph`,
  `natCard_undirectedHamiltonianPath_maxDistGraph`) and the `n = 6` clarification for unrooted
  walks (`thm_number_of_paths_unrooted_counterexample`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `type1Pos_injective`, `type1Pos_subtype_injective`, `type1Pos_ne_extDiffNeg_rowA`,
  `natCard_type1Pos`.
- `type2Pos_inj`, `type2Pos_sigma_injective`, `natCard_type2Pos`.
- `rowC_ne_extDiffNeg_rowC`, `not_isType1PosExtDiff_and_isType2PosExtDiff`,
  `not_isType1ExtDiff_and_isType2ExtDiff`, `natCard_extDiffRowMiD`.
- `evenMiDPathCount_eq`, `evenMiDPathCount_of_even`, `evenMiDPathCount_four_mul`,
  `evenMiDPathCount_four_mul_add_two`.
- `natCard_normalHamiltonianWalk_maxDistGraph`, `natCard_hamiltonianWalk_maxDistGraph`,
  `hamWalkRev`, `hamWalkRevSetoid`, `natCard_undirectedHamiltonianPath_maxDistGraph`,
  `thm_number_of_paths_unrooted_counterexample`.

## Source correspondence

- Section 3.1 (`main.tex`, lines 548–555), Section 3.3
  (Theorem 3.7 `\label{number of paths}`, lines 780–792), and Section 3.4 (Theorem 3.17,
  lines 1117–1125): `evenMiDPathCount_eq`, `evenMiDPathCount_of_even`,
  `evenMiDPathCount_four_mul`, `evenMiDPathCount_four_mul_add_two`,
  `natCard_normalHamiltonianWalk_maxDistGraph`.

## Formalization Notes

- Theorem 3.7 (`\label{number of paths}`, `main.tex:780–782`, `arXiv:2112.13912v1`) writes
  "let `P(n)` denote the number of Hamiltonian paths in the maximum distance graph" without
  specifying the normalization starting at vertex `1` (`0` in `Fin n`) from
  `main.tex:548, 1124`; at `n = 6`, `P(6) = 10` counts rooted Hamiltonian walks from `0`, whereas
  there are `60` total directed Hamiltonian walks and `30` undirected Hamiltonian paths up to
  reversal (`thm_number_of_paths_unrooted_counterexample`).
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Type 1 and Type 2 Injectivity and Cardinality -/

section TypeCounts

/-- For `0 < m`, `type1Pos m` is injective in the tail parameter `h`. -/
theorem type1Pos_injective {m : ℕ} (hm : 0 < m) : Function.Injective (type1Pos m) := by
  intro h₁ h₂ heq
  have hlast := congrFun heq ⟨2 * m - 1, by omega⟩
  rw [type1Pos_last hm h₁, type1Pos_last hm h₂] at hlast
  exact Int.ofNat.inj hlast

/-- `type1Pos m` is injective on the admissible Type 1 tail parameters
`{h // 1 ≤ h ∧ h ≤ m - 1 ∧ h % 2 = if 2 ∣ m then 1 else 0}`. -/
theorem type1Pos_subtype_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective
      (fun h : {h : ℕ // 1 ≤ h ∧ h ≤ m - 1 ∧ h % 2 = (if 2 ∣ m then 1 else 0)} ↦
        type1Pos m h.1) :=
  fun _ _ heq ↦ Subtype.ext (type1Pos_injective hm heq)

/-- For `2 ≤ m` and `h ≤ m - 1`, `type1Pos m h` differs from `extDiffNeg (rowA (2 * m))` at index
`0` (`1 ≠ 0`). -/
theorem type1Pos_ne_extDiffNeg_rowA {m h : ℕ} (hm : 2 ≤ m) (hh : h ≤ m - 1) :
    type1Pos m h ≠ extDiffNeg (rowA (2 * m)) := by
  intro heq
  have h0 := congrFun heq ⟨0, by omega⟩
  rw [type1Pos_of_lt (by dsimp; omega), extDiffNeg_apply, rowA_apply] at h0
  simp only [show (0 : ℕ) < 2 * m - 1 by omega, ↓reduceIte, Nat.zero_mod, neg_zero] at h0
  split_ifs at h0 with hc
  · omega
  · norm_num at h0

private noncomputable def type1PosEquiv {m : ℕ} (hm : 2 ≤ m) :
    Option (Fin (m / 2)) ≃ {d : Fin (2 * m) → ℤ // IsType1PosExtDiff m d} :=
  let param : Fin (m / 2) → ℕ := fun t ↦ if 2 ∣ m then 2 * t.val + 1 else 2 * t.val + 2
  have hparam_spec : ∀ t : Fin (m / 2),
      1 ≤ param t ∧ param t ≤ m - 1 ∧ param t % 2 = (if 2 ∣ m then 1 else 0) := by
    intro t
    have ht := t.isLt
    dsimp only [param]
    split_ifs with h2m
    · obtain ⟨k, rfl⟩ := h2m
      have hk : k = 2 * k / 2 := by omega
      omega
    · omega
  let f : Option (Fin (m / 2)) → {d : Fin (2 * m) → ℤ // IsType1PosExtDiff m d}
    | none => ⟨extDiffNeg (rowA (2 * m)), isType1PosExtDiff_iff.mpr (Or.inl rfl)⟩
    | some t =>
      ⟨type1Pos m (param t), isType1PosExtDiff_iff.mpr
        (Or.inr ⟨param t, (hparam_spec t).1, (hparam_spec t).2.1, (hparam_spec t).2.2, rfl⟩)⟩
  Equiv.ofBijective f
    ⟨by
      intro x y hxy
      have hval := congrArg Subtype.val hxy
      rcases x with _ | t₁ <;> rcases y with _ | t₂
      · rfl
      · exact False.elim (type1Pos_ne_extDiffNeg_rowA hm (hparam_spec t₂).2.1 hval.symm)
      · exact False.elim (type1Pos_ne_extDiffNeg_rowA hm (hparam_spec t₁).2.1 hval)
      · have hp := type1Pos_injective (by omega) hval
        dsimp only [param] at hp
        congr 1
        ext
        split_ifs at hp <;> omega,
    by
      rintro ⟨d, hd⟩
      rw [isType1PosExtDiff_iff] at hd
      rcases hd with rfl | ⟨h, hh1, hh2, hpar, rfl⟩
      · exact ⟨none, rfl⟩
      · by_cases h2m : 2 ∣ m
        · have hodd : h % 2 = 1 := by simpa [h2m] using hpar
          refine ⟨some ⟨(h - 1) / 2, by omega⟩, Subtype.ext ?_⟩
          dsimp only [f, param]
          simp only [h2m, ↓reduceIte]
          congr 1
          omega
        · have hev : h % 2 = 0 := by simpa [h2m] using hpar
          refine ⟨some ⟨(h - 2) / 2, by omega⟩, Subtype.ext ?_⟩
          dsimp only [f, param]
          simp only [h2m, ↓reduceIte]
          congr 1
          omega⟩

/-- Exact cardinality of positive-tail Type 1 extended difference rows of order `2 * m`
(`m ≥ 2`): `m / 2 + 1`. -/
theorem natCard_type1Pos {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {d : Fin (2 * m) → ℤ // IsType1PosExtDiff m d} = m / 2 + 1 := by
  rw [← Nat.card_congr (type1PosEquiv hm), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin]

/-- For `0 < m`, `type2Pos m h l` uniquely determines `(h, l)` whenever `l < 2 * m - 1`. -/
theorem type2Pos_inj {m h₁ l₁ h₂ l₂ : ℕ} (hm : 0 < m)
    (hl₁ : l₁ < 2 * m - 1) (hl₂ : l₂ < 2 * m - 1)
    (heq : type2Pos m h₁ l₁ = type2Pos m h₂ l₂) : h₁ = h₂ ∧ l₁ = l₂ := by
  have hh_eq : h₁ = h₂ := by
    have hlast := congrFun heq ⟨2 * m - 1, by omega⟩
    rw [type2Pos_last hm h₁ l₁, type2Pos_last hm h₂ l₂] at hlast
    exact Int.ofNat.inj hlast
  refine ⟨hh_eq, ?_⟩
  subst hh_eq
  rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · have hval := congrFun heq ⟨l₁, by omega⟩
    rw [type2Pos_of_lt hl₁, type2Pos_of_lt hl₁] at hval
    dsimp only at hval
    simp only [lt_self_iff_false, ↓reduceIte, hlt] at hval
    norm_num at hval
  · rfl
  · have hval := congrFun heq ⟨l₂, by omega⟩
    rw [type2Pos_of_lt hl₂, type2Pos_of_lt hl₂] at hval
    dsimp only at hval
    simp only [lt_self_iff_false, ↓reduceIte, hgt] at hval
    norm_num at hval

/-- `type2Pos m` is injective on `Σ h : {h : ℕ // 1 ≤ h ∧ h ≤ m - 2}, Fin (m - h.1)`. -/
theorem type2Pos_sigma_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective
      (fun p : Σ h : {h : ℕ // 1 ≤ h ∧ h ≤ m - 2}, Fin (m - h.1) ↦
        type2Pos m p.1.1 p.2.1) := by
  rintro ⟨⟨h₁, hh₁_lo, hh₁_hi⟩, ⟨l₁, hl₁⟩⟩ ⟨⟨h₂, hh₂_lo, hh₂_hi⟩, ⟨l₂, hl₂⟩⟩ heq
  dsimp only at hl₁ hl₂ heq
  obtain ⟨rfl, rfl⟩ := type2Pos_inj (by omega) (by omega) (by omega) heq
  rfl

private noncomputable def type2PosEquiv {m : ℕ} (hm : 2 ≤ m) :
    (Σ h : {h : ℕ // 1 ≤ h ∧ h ≤ m - 2}, Fin (m - h.1)) ≃
      {d : Fin (2 * m) → ℤ // IsType2PosExtDiff m d} :=
  Equiv.ofBijective
    (fun p ↦ ⟨type2Pos m p.1.1 p.2.1,
      isType2PosExtDiff_iff.mpr
        ⟨p.1.1, p.2.1, p.1.2.1, p.1.2.2, by have := p.2.isLt; omega, rfl⟩⟩)
    ⟨fun _ _ h ↦ type2Pos_sigma_injective hm (congrArg Subtype.val h), by
      rintro ⟨d, hd⟩
      rw [isType2PosExtDiff_iff] at hd
      rcases hd with ⟨h, l, hh1, hh2, hl, rfl⟩
      exact ⟨⟨⟨h, hh1, hh2⟩, ⟨l, by change l < m - h; omega⟩⟩, rfl⟩⟩

private def type2ParamEquiv (m : ℕ) :
    (Σ h : {h : ℕ // 1 ≤ h ∧ h ≤ m - 2}, Fin (m - h.1)) ≃
      (Σ t : Fin (m - 2), Fin (m - 1 - t.val)) where
  toFun p := ⟨⟨p.1.1 - 1, by have := p.1.2; omega⟩,
    ⟨p.2.1, by have := p.1.2; have := p.2.isLt; dsimp only; omega⟩⟩
  invFun p := ⟨⟨p.1.val + 1, by omega, by have := p.1.isLt; omega⟩,
    ⟨p.2.val, by
      have hlt := p.2.isLt
      change p.2.val < m - (p.1.val + 1)
      omega⟩⟩
  left_inv p := by
    rcases p with ⟨⟨h, hh1, hh2⟩, ⟨l, hl⟩⟩
    refine Sigma.ext (Subtype.ext (by dsimp only; omega)) ?_
    exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl
  right_inv p := by
    rcases p with ⟨⟨t, ht⟩, ⟨l, hl⟩⟩
    refine Sigma.ext (Fin.ext (by dsimp only; omega)) ?_
    exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl

private lemma two_mul_sum_fin_sub_succ :
    ∀ m : ℕ, 2 ≤ m → 2 * ((∑ t : Fin (m - 2), (m - 1 - t.val)) + 1) = (m - 1) * m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    have h1 : k + 1 - 1 = k := by omega
    rw [hsub, h1, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    have hcongr : (∑ i : Fin (k - 2), (k - (i.val + 1))) =
        ∑ i : Fin (k - 2), (k - 1 - i.val) :=
      Finset.sum_congr rfl fun i _ ↦ by omega
    rw [hcongr]
    have hmul : 2 * (k + ∑ i : Fin (k - 2), (k - 1 - i.val) + 1) =
        2 * k + 2 * ((∑ i : Fin (k - 2), (k - 1 - i.val)) + 1) := by ring
    rw [hmul, ih]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [show k = n + 1 by omega]
    simp only [Nat.add_sub_cancel]
    ring

/-- Exact cardinality of positive-tail Type 2 extended difference rows of order `2 * m`
(`m ≥ 2`): `(m - 1) * m / 2 - 1`. -/
theorem natCard_type2Pos {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {d : Fin (2 * m) → ℤ // IsType2PosExtDiff m d} = (m - 1) * m / 2 - 1 := by
  have heq : {d : Fin (2 * m) → ℤ // IsType2PosExtDiff m d} ≃
      (Σ t : Fin (m - 2), Fin (m - 1 - t.val)) :=
    (type2PosEquiv hm).symm.trans (type2ParamEquiv m)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  have h2 := two_mul_sum_fin_sub_succ m hm
  have hdiv : (∑ t : Fin (m - 2), (m - 1 - t.val)) + 1 = (m - 1) * m / 2 := by
    rw [← h2, Nat.mul_div_right _ (by omega)]
  omega

end TypeCounts

/-! ### Pairwise Disjointness and Theorem 3.7 -/

section Theorem3_7

/-- For `2 ≤ m`, `rowC (2 * m)` and `extDiffNeg (rowC (2 * m))` differ at index `0` (`1 ≠ -1`). -/
theorem rowC_ne_extDiffNeg_rowC {m : ℕ} (hm : 2 ≤ m) :
    rowC (2 * m) ≠ extDiffNeg (rowC (2 * m)) := by
  intro heq
  have h0 := congrFun heq ⟨0, by omega⟩
  simp only [rowC_apply, extDiffNeg_apply, show (2 * m : ℕ) / 2 = m by omega,
    show (0 : ℕ) < m - 1 by omega, ↓reduceIte] at h0
  norm_num at h0

/-- Every positive-tail Type 1 extended difference row has strictly positive tail entry. -/
theorem isType1PosExtDiff_tail_pos {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsType1PosExtDiff m d) : 0 < d ⟨2 * m - 1, by omega⟩ := by
  rw [isType1PosExtDiff_iff] at hd
  rcases hd with rfl | ⟨h, hh1, _, _, rfl⟩
  · simp only [extDiffNeg_apply, rowA_apply, lt_self_iff_false, ↓reduceIte,
      show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by omega]
    omega
  · rw [type1Pos_last (by omega)]
    omega

/-- Every positive-tail Type 2 extended difference row has strictly positive tail entry. -/
theorem isType2PosExtDiff_tail_pos {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsType2PosExtDiff m d) : 0 < d ⟨2 * m - 1, by omega⟩ := by
  rw [isType2PosExtDiff_iff] at hd
  rcases hd with ⟨h, l, hh1, _, _, rfl⟩
  rw [type2Pos_last (by omega)]
  omega

/-- Positive-tail Type 1 and Type 2 classes are disjoint for `2 ≤ m`. -/
theorem not_isType1PosExtDiff_and_isType2PosExtDiff {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (h1 : IsType1PosExtDiff m d) (h2 : IsType2PosExtDiff m d) : False := by
  rw [isType2PosExtDiff_iff] at h2
  rcases h2 with ⟨h₂, l, hh₂1, hh₂2, hl, rfl⟩
  have hm3 : 3 ≤ m := by omega
  have hl1 : l + 1 < 2 * m - 1 := by omega
  have hval_neg : type2Pos m h₂ l ⟨l + 1, by omega⟩ = -1 := by
    rw [type2Pos_of_lt hl1]
    dsimp only
    split_ifs <;> omega
  rw [isType1PosExtDiff_iff] at h1
  rcases h1 with hA | ⟨h₁, _, _, _, hT1⟩
  · have hlast := congrFun hA ⟨2 * m - 1, by omega⟩
    rw [type2Pos_last (by omega), extDiffNeg_apply, rowA_apply] at hlast
    simp only [lt_self_iff_false, ↓reduceIte,
      show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by omega] at hlast
    omega
  · have hj := congrFun hT1 ⟨l + 1, by omega⟩
    rw [hval_neg, type1Pos_of_lt hl1] at hj
    split_ifs at hj

/-- Every Type 1 extended difference row has nonzero tail entry for `2 ≤ m`. -/
theorem isType1ExtDiff_tail_ne_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsType1ExtDiff m d) : d ⟨2 * m - 1, by omega⟩ ≠ 0 := by
  rw [isType1ExtDiff_iff] at hd
  rcases hd with h | h
  · exact (isType1PosExtDiff_tail_pos hm h).ne'
  · have hpos := isType1PosExtDiff_tail_pos hm h
    rw [extDiffNeg_apply] at hpos
    omega

/-- Every Type 2 extended difference row has nonzero tail entry for `2 ≤ m`. -/
theorem isType2ExtDiff_tail_ne_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsType2ExtDiff m d) : d ⟨2 * m - 1, by omega⟩ ≠ 0 := by
  rw [isType2ExtDiff_iff] at hd
  rcases hd with h | h
  · exact (isType2PosExtDiff_tail_pos hm h).ne'
  · have hpos := isType2PosExtDiff_tail_pos hm h
    rw [extDiffNeg_apply] at hpos
    omega

/-- Full Type 1 and Type 2 classes (both positive and negative tails) are disjoint for `2 ≤ m`. -/
theorem not_isType1ExtDiff_and_isType2ExtDiff {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (h1 : IsType1ExtDiff m d) (h2 : IsType2ExtDiff m d) : False := by
  rw [isType1ExtDiff_iff] at h1
  rw [isType2ExtDiff_iff] at h2
  rcases h1 with h1p | h1n <;> rcases h2 with h2p | h2n
  · exact not_isType1PosExtDiff_and_isType2PosExtDiff hm h1p h2p
  · have hp1 := isType1PosExtDiff_tail_pos hm h1p
    have hp2 := isType2PosExtDiff_tail_pos hm h2n
    rw [extDiffNeg_apply] at hp2
    omega
  · have hp1 := isType1PosExtDiff_tail_pos hm h1n
    have hp2 := isType2PosExtDiff_tail_pos hm h2p
    rw [extDiffNeg_apply] at hp1
    omega
  · exact not_isType1PosExtDiff_and_isType2PosExtDiff hm h1n h2n

private lemma rowC_tail_zero {m : ℕ} (hm : 2 ≤ m) :
    rowC (2 * m) ⟨2 * m - 1, by omega⟩ = 0 := by
  simp only [rowC_apply, show (2 * m : ℕ) / 2 = m by omega]
  split_ifs <;> omega

private lemma extDiffNeg_rowC_tail_zero {m : ℕ} (hm : 2 ≤ m) :
    extDiffNeg (rowC (2 * m)) ⟨2 * m - 1, by omega⟩ = 0 := by
  rw [extDiffNeg_apply, rowC_tail_zero hm, neg_zero]

private noncomputable def posNegEquiv {m : ℕ} (hm : 0 < m)
    (P : (Fin (2 * m) → ℤ) → Prop)
    (htail : ∀ d, P d → 0 < d ⟨2 * m - 1, by omega⟩) :
    Bool × {d : Fin (2 * m) → ℤ // P d} ≃
      {d : Fin (2 * m) → ℤ // P d ∨ P (extDiffNeg d)} :=
  let f : Bool × {d : Fin (2 * m) → ℤ // P d} →
      {d : Fin (2 * m) → ℤ // P d ∨ P (extDiffNeg d)} := fun (b, d) ↦
    if b then ⟨d.1, Or.inl d.2⟩
    else ⟨extDiffNeg d.1, Or.inr (by rw [extDiffNeg_extDiffNeg]; exact d.2)⟩
  Equiv.ofBijective f
    ⟨by
      rintro ⟨bx, dx⟩ ⟨by_, dy⟩ hxy
      have hv := congrArg Subtype.val hxy
      cases bx <;> cases by_ <;>
        simp only [f, Bool.false_eq_true, ↓reduceIte] at hv
      · have heq : dx.1 = dy.1 := by have := congrArg extDiffNeg hv; simpa using this
        rw [Subtype.ext heq]
      · exfalso
        have htail_eq := congrFun hv ⟨2 * m - 1, by omega⟩
        have hx := htail dx.1 dx.2
        have hy := htail dy.1 dy.2
        rw [extDiffNeg_apply] at htail_eq; omega
      · exfalso
        have htail_eq := congrFun hv ⟨2 * m - 1, by omega⟩
        have hx := htail dx.1 dx.2
        have hy := htail dy.1 dy.2
        rw [extDiffNeg_apply] at htail_eq; omega
      · rw [Subtype.ext hv],
    by
      rintro ⟨d, hp | hn⟩
      · exact ⟨(true, ⟨d, hp⟩), rfl⟩
      · exact ⟨(false, ⟨extDiffNeg d, hn⟩), Subtype.ext (by simp [f])⟩⟩

private noncomputable def extDiffRowMiDEquivSum {m : ℕ} (hm : 2 ≤ m) :
    (Bool ⊕ {d : Fin (2 * m) → ℤ // IsType1ExtDiff m d} ⊕
      {d : Fin (2 * m) → ℤ // IsType2ExtDiff m d}) ≃
      {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d} :=
  let toVec :
      Bool ⊕ {d : Fin (2 * m) → ℤ // IsType1ExtDiff m d} ⊕
        {d : Fin (2 * m) → ℤ // IsType2ExtDiff m d} → Fin (2 * m) → ℤ
    | Sum.inl true => rowC (2 * m)
    | Sum.inl false => extDiffNeg (rowC (2 * m))
    | Sum.inr (Sum.inl d) => d.1
    | Sum.inr (Sum.inr d) => d.1
  let f :
      Bool ⊕ {d : Fin (2 * m) → ℤ // IsType1ExtDiff m d} ⊕
        {d : Fin (2 * m) → ℤ // IsType2ExtDiff m d} →
      {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d} := fun x ↦
    ⟨toVec x, (isExtDiffRowMiD_classification hm (toVec x)).mpr (by
      rcases x with b | (d | d)
      · cases b
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl d.2))
      · exact Or.inr (Or.inr (Or.inr d.2)))⟩
  Equiv.ofBijective f
    ⟨by
      intro x y hxy
      have hv := congrArg Subtype.val hxy
      dsimp only [f] at hv
      have htail : toVec x ⟨2 * m - 1, by omega⟩ = toVec y ⟨2 * m - 1, by omega⟩ :=
        congrFun hv ⟨2 * m - 1, by omega⟩
      rcases x with bx | (dx | dx) <;> rcases y with by_ | (dy | dy) <;>
        dsimp only [toVec] at hv
      · cases bx <;> cases by_
        · rfl
        · exact False.elim (rowC_ne_extDiffNeg_rowC hm hv.symm)
        · exact False.elim (rowC_ne_extDiffNeg_rowC hm hv)
        · rfl
      · exfalso
        have hz : toVec (Sum.inl bx) ⟨2 * m - 1, by omega⟩ = 0 := by
          cases bx
          · exact extDiffNeg_rowC_tail_zero hm
          · exact rowC_tail_zero hm
        have hnz := isType1ExtDiff_tail_ne_zero hm dy.2
        exact hnz (htail.symm.trans hz)
      · exfalso
        have hz : toVec (Sum.inl bx) ⟨2 * m - 1, by omega⟩ = 0 := by
          cases bx
          · exact extDiffNeg_rowC_tail_zero hm
          · exact rowC_tail_zero hm
        have hnz := isType2ExtDiff_tail_ne_zero hm dy.2
        exact hnz (htail.symm.trans hz)
      · exfalso
        have hz : toVec (Sum.inl by_) ⟨2 * m - 1, by omega⟩ = 0 := by
          cases by_
          · exact extDiffNeg_rowC_tail_zero hm
          · exact rowC_tail_zero hm
        have hnz := isType1ExtDiff_tail_ne_zero hm dx.2
        exact hnz (htail.trans hz)
      · rw [Subtype.ext hv]
      · exact False.elim (not_isType1ExtDiff_and_isType2ExtDiff hm dx.2 (hv ▸ dy.2))
      · exfalso
        have hz : toVec (Sum.inl by_) ⟨2 * m - 1, by omega⟩ = 0 := by
          cases by_
          · exact extDiffNeg_rowC_tail_zero hm
          · exact rowC_tail_zero hm
        have hnz := isType2ExtDiff_tail_ne_zero hm dx.2
        exact hnz (htail.trans hz)
      · exact False.elim (not_isType1ExtDiff_and_isType2ExtDiff hm (hv ▸ dy.2) dx.2)
      · rw [Subtype.ext hv],
    by
      rintro ⟨d, hd⟩
      rcases (isExtDiffRowMiD_classification hm d).mp hd with rfl | rfl | h1 | h2
      · exact ⟨Sum.inl true, rfl⟩
      · exact ⟨Sum.inl false, rfl⟩
      · exact ⟨Sum.inr (Sum.inl ⟨d, h1⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨d, h2⟩), rfl⟩⟩

/-- Exact cardinality of even-order maximum-inner-distance extended difference rows (`m ≥ 2`). -/
theorem natCard_extDiffRowMiD {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d} =
      if 2 ∣ m then m ^ 2 + 2 else m ^ 2 + 1 := by
  let e1Pos : {d : Fin (2 * m) → ℤ // IsType1PosExtDiff m d} ≃ Option (Fin (m / 2)) :=
    (type1PosEquiv hm).symm
  let e2Pos : {d : Fin (2 * m) → ℤ // IsType2PosExtDiff m d} ≃
      (Σ t : Fin (m - 2), Fin (m - 1 - t.val)) :=
    (type2PosEquiv hm).symm.trans (type2ParamEquiv m)
  let e1 : {d : Fin (2 * m) → ℤ // IsType1ExtDiff m d} ≃ Bool × Option (Fin (m / 2)) :=
    (Equiv.subtypeEquivRight fun _ ↦ isType1ExtDiff_iff).trans
      ((posNegEquiv (by omega) (IsType1PosExtDiff m)
        (fun _ h ↦ isType1PosExtDiff_tail_pos hm h)).symm.trans
        (Equiv.prodCongr (Equiv.refl Bool) e1Pos))
  let e2 : {d : Fin (2 * m) → ℤ // IsType2ExtDiff m d} ≃
      Bool × (Σ t : Fin (m - 2), Fin (m - 1 - t.val)) :=
    (Equiv.subtypeEquivRight fun _ ↦ isType2ExtDiff_iff).trans
      ((posNegEquiv (by omega) (IsType2PosExtDiff m)
        (fun _ h ↦ isType2PosExtDiff_tail_pos hm h)).symm.trans
        (Equiv.prodCongr (Equiv.refl Bool) e2Pos))
  let eAll : {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d} ≃
      Bool ⊕ (Bool × Option (Fin (m / 2))) ⊕
        (Bool × (Σ t : Fin (m - 2), Fin (m - 1 - t.val))) :=
    (extDiffRowMiDEquivSum hm).symm.trans
      (Equiv.sumCongr (Equiv.refl Bool) (Equiv.sumCongr e1 e2))
  have hcard : Nat.card {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d} =
      2 + 2 * (m / 2 + 1) + 2 * ((m - 1) * m / 2 - 1) := by
    rw [Nat.card_congr eAll, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      ← Nat.card_congr e1Pos, ← Nat.card_congr e2Pos,
      natCard_type1Pos hm, natCard_type2Pos hm]
    ring
  rw [hcard]
  split_ifs with h2m
  · rcases h2m with ⟨k, rfl⟩
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [show k = t + 1 by omega]
    have hm2 : 2 * (t + 1) / 2 = t + 1 := by omega
    have hsub : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
    have hdiv : (2 * t + 1) * (2 * (t + 1)) / 2 = (2 * t + 1) * (t + 1) := by
      rw [show (2 * t + 1) * (2 * (t + 1)) = 2 * ((2 * t + 1) * (t + 1)) by ring,
        Nat.mul_div_right _ (by omega)]
    have hmul : (2 * t + 1) * (t + 1) = (2 * t ^ 2 + 3 * t) + 1 := by ring
    rw [hm2, hsub, hdiv, hmul, Nat.add_sub_cancel]
    ring
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m / 2 by omega)
    have hm_eq : m = 2 * k + 3 := by omega
    rw [hm_eq]
    have hdiv2 : (2 * k + 3) / 2 = k + 1 := by omega
    have hsub : 2 * k + 3 - 1 = 2 * (k + 1) := by omega
    have hdiv : 2 * (k + 1) * (2 * k + 3) / 2 = (k + 1) * (2 * k + 3) := by
      rw [show 2 * (k + 1) * (2 * k + 3) = 2 * ((k + 1) * (2 * k + 3)) by ring,
        Nat.mul_div_right _ (by omega)]
    have hmul : (k + 1) * (2 * k + 3) = (2 * k ^ 2 + 5 * k + 2) + 1 := by ring
    rw [hdiv2, hsub, hdiv, hmul, Nat.add_sub_cancel]
    ring

/-- Theorem 3.7: for `2 ≤ m`,
`evenMiDPathCount (2 * m) = m ^ 2 + 2` if `2 ∣ m`, and `m ^ 2 + 1` otherwise. -/
theorem evenMiDPathCount_eq {m : ℕ} (hm : 2 ≤ m) :
    evenMiDPathCount (2 * m) = if 2 ∣ m then m ^ 2 + 2 else m ^ 2 + 1 := by
  rw [evenMiDPathCount_of_pos (by omega),
    Nat.card_congr (normalMiDRowEquivExtDiffRow hm), natCard_extDiffRowMiD hm]

/-- Theorem 3.7 for any even integer `n ≥ 4`:
`evenMiDPathCount n = n ^ 2 / 4 + 2` if `4 ∣ n`, and `n ^ 2 / 4 + 1` otherwise. -/
theorem evenMiDPathCount_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    evenMiDPathCount n = if 4 ∣ n then n ^ 2 / 4 + 2 else n ^ 2 / 4 + 1 := by
  rcases heven with ⟨m, rfl⟩
  rw [← two_mul] at hn ⊢
  rw [evenMiDPathCount_eq (by omega)]
  have hdvd : 4 ∣ 2 * m ↔ 2 ∣ m := by omega
  have hsq : (2 * m) ^ 2 / 4 = m ^ 2 := by
    rw [show (2 * m) ^ 2 = 4 * m ^ 2 by ring, Nat.mul_div_right _ (by omega)]
  simp only [hdvd, hsq]

/-- Theorem 3.7 (`n = 4 * k` case, `k ≥ 1`): `P(4k) = 4k^2 + 2`. -/
theorem evenMiDPathCount_four_mul {k : ℕ} (hk : 1 ≤ k) :
    evenMiDPathCount (4 * k) = 4 * k ^ 2 + 2 := by
  have heq := evenMiDPathCount_eq (m := 2 * k) (by omega)
  rw [show 2 * (2 * k) = 4 * k by ring] at heq
  simp only [dvd_mul_right, ↓reduceIte] at heq
  rw [heq]
  ring

/-- Theorem 3.7 (`n = 4 * k + 2` case, `k ≥ 1`): `P(4k + 2) = 4k^2 + 4k + 2`. -/
theorem evenMiDPathCount_four_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    evenMiDPathCount (4 * k + 2) = 4 * k ^ 2 + 4 * k + 2 := by
  have heq := evenMiDPathCount_eq (m := 2 * k + 1) (by omega)
  rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring] at heq
  have hnd : ¬ 2 ∣ 2 * k + 1 := by omega
  simp only [hnd, ↓reduceIte] at heq
  rw [heq]
  ring

end Theorem3_7

/-! ### Hamiltonian Walks on `maxDistGraph` and Unrooted Clarification -/

section GraphPathCounts

private def normalMiDRowEquivMaxDist {m : ℕ} (hm : 2 ≤ m) :
    {r : Fin (2 * m) → Fin (2 * m) // IsNormalMiDRow (by omega) r} ≃
      {r : Fin (2 * m) → Fin (2 * m) //
        IsNormalRow (by omega) r ∧ (2 * m - 1) / 2 ≤ rowInnerDist r} :=
  Equiv.subtypeEquivRight fun r ↦ by
    rw [isNormalMiDRow_iff]
    constructor
    · rintro ⟨hr, hdist⟩; exact ⟨hr, hdist.ge⟩
    · rintro ⟨hr, hle⟩
      exact ⟨hr, le_antisymm (rowInnerDist_le_max (by omega) hr.1) hle⟩

/-- For `2 ≤ m`, the number of Hamiltonian walks in `maxDistGraph (2 * m)` starting at vertex `0`
equals `evenMiDPathCount (2 * m)`. -/
theorem natCard_normalHamiltonianWalk_maxDistGraph {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (Σ b : Fin (2 * m),
      {p : (maxDistGraph (2 * m)).Walk ⟨0, by omega⟩ b // p.IsHamiltonian}) =
      evenMiDPathCount (2 * m) := by
  have heq : {r : Fin (2 * m) → Fin (2 * m) // IsNormalMiDRow (by omega) r} ≃
      Σ b : Fin (2 * m),
        {p : (maxDistGraph (2 * m)).Walk ⟨0, by omega⟩ b // p.IsHamiltonian} :=
    (normalMiDRowEquivMaxDist hm).trans (normalRowToWalkEquiv (by omega))
  rw [← Nat.card_congr heq, evenMiDPathCount_of_pos (by omega)]

private def latinMiDRowEquivShiftNormal {m : ℕ} (hm : 2 ≤ m) :
    Fin (2 * m) × {r : Fin (2 * m) → Fin (2 * m) // IsNormalMiDRow (by omega) r} ≃
      {r : Fin (2 * m) → Fin (2 * m) //
        IsLatinRow r ∧ (2 * m - 1) / 2 ≤ rowInnerDist r} where
  toFun p :=
    ⟨rowAddShift p.2.1 p.1,
      (addPerm (2 * m) p.1).bijective.comp p.2.2.1.1,
      by rw [rowInnerDist_rowAddShift]; exact p.2.2.2.ge⟩
  invFun r :=
    (r.1 ⟨0, by omega⟩,
      ⟨rowAddShift r.1 (finNegMod (2 * m) (r.1 ⟨0, by omega⟩)),
        ⟨(addPerm (2 * m) _).bijective.comp r.2.1, by
          simp only [rowAddShift_apply]
          rw [← finSubMod_eq_finAddMod_finNegMod]
          ext; exact finSubMod_self _⟩,
        by
          rw [rowInnerDist_rowAddShift]
          exact le_antisymm (rowInnerDist_le_max (by omega) r.2.1) r.2.2⟩)
  left_inv p := by
    rcases p with ⟨s, ⟨r, hr⟩⟩
    apply Prod.ext
    · simp [rowAddShift_apply, hr.1.2]
    · apply Subtype.ext; ext j
      simp only [rowAddShift_apply, finAddMod_assoc]
      have h0 : finAddMod (2 * m) s (finNegMod (2 * m) (finAddMod (2 * m) (r ⟨0, by omega⟩) s)) =
          ⟨0, by omega⟩ := by
        rw [hr.1.2, zero_finAddMod, ← finSubMod_eq_finAddMod_finNegMod]
        ext; exact finSubMod_self _
      rw [h0, finAddMod_zero]
  right_inv r := by
    apply Subtype.ext; ext j
    simp only [rowAddShift_apply, finAddMod_assoc]
    have h0 : finAddMod (2 * m) (finNegMod (2 * m) (r.1 ⟨0, by omega⟩)) (r.1 ⟨0, by omega⟩) =
        ⟨0, by omega⟩ := by
      rw [finAddMod_comm, ← finSubMod_eq_finAddMod_finNegMod]
      ext; exact finSubMod_self _
    rw [h0, finAddMod_zero]

/-- For `2 ≤ m`, the total number of directed Hamiltonian walks on `maxDistGraph (2 * m)` (across
all starting and ending vertices) equals `2 * m * evenMiDPathCount (2 * m)`. -/
theorem natCard_hamiltonianWalk_maxDistGraph {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (Σ ab : Fin (2 * m) × Fin (2 * m),
      {p : (maxDistGraph (2 * m)).Walk ab.1 ab.2 // p.IsHamiltonian}) =
      2 * m * evenMiDPathCount (2 * m) := by
  have heq : Fin (2 * m) × {r : Fin (2 * m) → Fin (2 * m) // IsNormalMiDRow (by omega) r} ≃
      Σ ab : Fin (2 * m) × Fin (2 * m),
        {p : (maxDistGraph (2 * m)).Walk ab.1 ab.2 // p.IsHamiltonian} :=
    (latinMiDRowEquivShiftNormal hm).trans (rowToWalkEquiv (by omega))
  rw [← Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (2 * m)),
    Fintype.card_fin, evenMiDPathCount_of_pos (by omega)]

/-- Reversal of a directed Hamiltonian walk together with its swapped endpoints. -/
def hamWalkRev {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (q : Σ ab : V × V, {p : G.Walk ab.1 ab.2 // p.IsHamiltonian}) :
    Σ ab : V × V, {p : G.Walk ab.1 ab.2 // p.IsHamiltonian} :=
  ⟨(q.1.2, q.1.1), ⟨q.2.1.reverse, q.2.2.reverse⟩⟩

/-- Definitional unfolding of `hamWalkRev`. -/
lemma hamWalkRev_def {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (q : Σ ab : V × V, {p : G.Walk ab.1 ab.2 // p.IsHamiltonian}) :
    hamWalkRev q = ⟨(q.1.2, q.1.1), ⟨q.2.1.reverse, q.2.2.reverse⟩⟩ := by rfl

/-- First component of `hamWalkRev`. -/
@[simp] lemma hamWalkRev_fst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (q : Σ ab : V × V, {p : G.Walk ab.1 ab.2 // p.IsHamiltonian}) :
    (hamWalkRev q).1 = (q.1.2, q.1.1) := by rfl

/-- `hamWalkRev` is an involution. -/
@[simp] lemma hamWalkRev_hamWalkRev {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (q : Σ ab : V × V, {p : G.Walk ab.1 ab.2 // p.IsHamiltonian}) :
    hamWalkRev (hamWalkRev q) = q := by
  rcases q with ⟨⟨a, b⟩, ⟨p, hp⟩⟩
  rw [hamWalkRev_def, hamWalkRev_def]
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (SimpleGraph.Walk.reverse_reverse p)))

/-- Equivalence relation on directed Hamiltonian walks identifying each walk with its reversal
(so the quotient models undirected Hamiltonian paths). -/
def hamWalkRevSetoid {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Setoid (Σ ab : V × V, {p : G.Walk ab.1 ab.2 // p.IsHamiltonian}) where
  r q₁ q₂ := q₁ = q₂ ∨ q₁ = hamWalkRev q₂
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     by
      rintro q₁ q₂ (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hamWalkRev_hamWalkRev q₂).symm,
     by
      rintro q₁ q₂ q₃ (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (hamWalkRev_hamWalkRev q₃)⟩

/-- Relation characterization for `hamWalkRevSetoid`. -/
lemma hamWalkRevSetoid_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (q₁ q₂ : Σ ab : V × V, {p : G.Walk ab.1 ab.2 // p.IsHamiltonian}) :
    (hamWalkRevSetoid G).r q₁ q₂ ↔ q₁ = q₂ ∨ q₁ = hamWalkRev q₂ := by rfl

private lemma hamWalk_endpoints_ne {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsHamiltonian) : a ≠ b := by
  have hlen : p.length = n - 1 := by simpa using hp.length_eq
  have hlen_sup : p.support.length = n := by simpa using hp.length_support
  have h0_ne : (⟨0, by omega⟩ : Fin p.support.length) ≠
      ⟨p.length, by rw [hlen, hlen_sup]; omega⟩ :=
    Fin.ext_iff.not.mpr (by dsimp; omega)
  have hinj := hp.getVertEquiv.injective.ne h0_ne
  simpa [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using hinj

/-- For `2 ≤ m`, the number of undirected Hamiltonian paths in `maxDistGraph (2 * m)` (directed
Hamiltonian walks modulo reversal) equals `m * evenMiDPathCount (2 * m)`. -/
theorem natCard_undirectedHamiltonianPath_maxDistGraph {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (Quotient (hamWalkRevSetoid (maxDistGraph (2 * m)))) =
      m * evenMiDPathCount (2 * m) := by
  classical
  let W := Σ ab : Fin (2 * m) × Fin (2 * m),
    {p : (maxDistGraph (2 * m)).Walk ab.1 ab.2 // p.IsHamiltonian}
  let s := hamWalkRevSetoid (maxDistGraph (2 * m))
  have hne : ∀ q : W, hamWalkRev q ≠ q := fun q h ↦
    hamWalk_endpoints_ne (by omega) q.2.2 (congrArg (fun x : W ↦ x.1.1) h).symm
  let f : Bool × Quotient s → W := fun ⟨b, c⟩ ↦
    if b then Quotient.out c else hamWalkRev (Quotient.out c)
  have hf_quot : ∀ (b : Bool) (c : Quotient s), Quotient.mk s (f (b, c)) = c := by
    intro b c
    cases b
    · have hr : s.r (hamWalkRev (Quotient.out c)) (Quotient.out c) :=
        (hamWalkRevSetoid_iff _ _ _).mpr (Or.inr rfl)
      exact (Quotient.sound hr).trans (Quotient.out_eq c)
    · exact Quotient.out_eq c
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ h
      have hc : c₁ = c₂ := (hf_quot b₁ c₁).symm.trans (congrArg (Quotient.mk s) h |>.trans
        (hf_quot b₂ c₂))
      subst hc
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (hne (Quotient.out c₁) h)
      · exact False.elim (hne (Quotient.out c₁) h.symm)
      · rfl
    · intro w
      have hrel : s.r (Quotient.out (Quotient.mk s w)) w :=
        Quotient.exact (Quotient.out_eq (Quotient.mk s w))
      rw [hamWalkRevSetoid_iff] at hrel
      rcases hrel with h1 | h2
      · exact ⟨(true, Quotient.mk s w), h1⟩
      · refine ⟨(false, Quotient.mk s w), ?_⟩
        dsimp only [f]
        simp only [Bool.false_eq_true, ↓reduceIte, h2, hamWalkRev_hamWalkRev]
  have hcard : 2 * Nat.card (Quotient s) = Nat.card W := by
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hW := natCard_hamiltonianWalk_maxDistGraph hm
  change Nat.card W = 2 * m * evenMiDPathCount (2 * m) at hW
  rw [mul_assoc] at hW
  dsimp only [s] at hcard
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (hcard.trans hW)

/-- Clarification counterexample for Theorem 3.7 (`main.tex:780–782`) at `n = 6`:
`evenMiDPathCount 6 = 10` counts Hamiltonian walks on `maxDistGraph 6` starting at vertex `0`,
whereas without a fixed start vertex there are `60` directed Hamiltonian walks (`≠ 10`) and `30`
undirected Hamiltonian paths (`≠ 10`). -/
theorem thm_number_of_paths_unrooted_counterexample :
    evenMiDPathCount 6 = 10 ∧
    Nat.card (Σ ab : Fin 6 × Fin 6,
      {p : (maxDistGraph 6).Walk ab.1 ab.2 // p.IsHamiltonian}) = 60 ∧
    Nat.card (Σ ab : Fin 6 × Fin 6,
      {p : (maxDistGraph 6).Walk ab.1 ab.2 // p.IsHamiltonian}) ≠ 10 ∧
    Nat.card (Quotient (hamWalkRevSetoid (maxDistGraph 6))) = 30 ∧
    Nat.card (Quotient (hamWalkRevSetoid (maxDistGraph 6))) ≠ 10 := by
  have hP : evenMiDPathCount 6 = 10 := by
    have h := evenMiDPathCount_eq (m := 3) (by omega)
    have hnd : ¬ 2 ∣ 3 := by decide
    simp only [hnd, ↓reduceIte] at h
    exact h
  have hdir : Nat.card (Σ ab : Fin 6 × Fin 6,
      {p : (maxDistGraph 6).Walk ab.1 ab.2 // p.IsHamiltonian}) = 60 := by
    have h := natCard_hamiltonianWalk_maxDistGraph (m := 3) (by omega)
    rw [hP] at h
    exact h
  have hundir : Nat.card (Quotient (hamWalkRevSetoid (maxDistGraph 6))) = 30 := by
    have h := natCard_undirectedHamiltonianPath_maxDistGraph (m := 3) (by omega)
    rw [hP] at h
    exact h
  exact ⟨hP, hdir, by omega, hundir, by omega⟩

end GraphPathCounts

end Papers.arxiv_2112_13912
