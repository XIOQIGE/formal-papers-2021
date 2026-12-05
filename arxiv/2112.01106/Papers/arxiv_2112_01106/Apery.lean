module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel B. Branco, Isabel Colaço, Ignacio
   Ojeda, "The Frobenius Problem for Generalized Repunit Numerical Semigroups",
   arXiv:2112.01106, https://arxiv.org/abs/2112.01106, DOI:
   https://doi.org/10.1007/s00009-022-02233-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01106.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Apéry Sets and Homogeneity of Generalized Repunit Numerical Semigroups

This module formalizes Section 3 (`\label{Sect3}`, Definition 12 through Corollary 19) of Branco,
Colaço, and Ojeda, *The Frobenius problem for generalized repunit numerical semigroups*
(`arXiv:2112.01106`).

## Main declarations

- `Papers.arxiv_2112_01106.aperyCoeffs`: the Apéry coefficient set `R(b, i) ⊆ (Fin (i - 1) → ℕ)`
  (`def10`).
- `Papers.arxiv_2112_01106.aperyCoeffsTwoEquiv`,
  `Papers.arxiv_2112_01106.aperyCoeffsSplitEquiv`, `Papers.arxiv_2112_01106.aperyBasisLast`:
  explicit bijections and recursive decomposition for `R(b, i)` (`ecu2`).
- `Papers.arxiv_2112_01106.aperyCoeffs_eq_insert_image`,
  `Papers.arxiv_2112_01106.finite_aperyCoeffs`, `Papers.arxiv_2112_01106.ncard_aperyCoeffs`:
  recursive union identity (`ecu2`), finiteness, and cardinality `|R(b, i)| = r_b(i)` (`lema14`).
- `Papers.arxiv_2112_01106.aperyEval`, `Papers.arxiv_2112_01106.aperySet_grepunitSemigroup`,
  `Papers.arxiv_2112_01106.injOn_aperyEval_aperyCoeffs`: evaluation of `R(b, n)` to
  `Ap(S_a(b, n))` (`teo15`) and injectivity on `R(b, n)`.
- `Papers.arxiv_2112_01106.isHomogeneousNumerical_grepunitSemigroup`: homogeneity of `S_a(b, n)`
  (`prop17`).
- `Papers.arxiv_2112_01106.mem_aperySet_grepunitSemigroup_iff_prev`,
  `Papers.arxiv_2112_01106.mem_aperySet_grepunitSemigroup_iff_aperySet_prev`: recursive
  description of `Ap(S_a(b, i))` from `R(b, i - 1)` and from `Ap(S_a(b, i - 1))`
  (`cor18`, `cor19`).

## Source correspondence

- `arXiv:2112.01106`, Section 3 (`\label{Sect3}`):
  - `\label{def12}`: `AddSubmonoid.aperySet`, `AddSubmonoid.mem_aperySet_iff_sub`
    (`PaperLib.NumberTheory.NumericalSemigroup.Apery`).
  - `\label{def10}`: `Papers.arxiv_2112_01106.aperyCoeffs`.
  - `\label{ecu2}`: `Papers.arxiv_2112_01106.aperyCoeffs_eq_insert_image`.
  - `\label{lema14}`: `Papers.arxiv_2112_01106.ncard_aperyCoeffs`.
  - `\label{teo15}`: `Papers.arxiv_2112_01106.aperySet_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.injOn_aperyEval_aperyCoeffs`.
  - `\label{def16}`: `AddSubmonoid.lengthSet`, `AddSubmonoid.IsHomogeneousNumerical`
    (`PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius`).
  - `\label{prop17}`: `Papers.arxiv_2112_01106.isHomogeneousNumerical_grepunitSemigroup`.
  - `\label{cor18}` (`\label{ecu3}`):
    `Papers.arxiv_2112_01106.mem_aperySet_grepunitSemigroup_iff_prev`.
  - `\label{cor19}` (`\label{ecu4}`):
    `Papers.arxiv_2112_01106.mem_aperySet_grepunitSemigroup_iff_aperySet_prev`.

## Formalization notes

Proposition 17 (`Papers.arxiv_2112_01106.isHomogeneousNumerical_grepunitSemigroup`) is proved
directly under standard Lean axioms via tuple potential normalization, without using the Section 2
assertion about `x_1`-free binomials in `I_ℒ` discussed in `Papers.arxiv_2112_01106.Presentation`.
-/

@[expose] public section

namespace Papers.arxiv_2112_01106

section AperyCoeffs

/-- The Apéry coefficient set `R(b, i) ⊆ (Fin (i - 1) → ℕ)` consisting of tuples `(u_2, …, u_i)`
satisfying `u_j ≤ b` for all `j` and `u_j = b → ∀ k < j, u_k = 0`. -/
def aperyCoeffs (b i : ℕ) : Set (Fin (i - 1) → ℕ) :=
  {u : Fin (i - 1) → ℕ | (∀ j, u j ≤ b) ∧ ∀ j k, k < j → u j = b → u k = 0}

/-- Definitional unfolding of `aperyCoeffs`. -/
theorem aperyCoeffs_def (b i : ℕ) :
    aperyCoeffs b i = {u : Fin (i - 1) → ℕ | (∀ j, u j ≤ b) ∧ ∀ j k, k < j → u j = b → u k = 0} :=
  rfl

/-- Membership characterization for `aperyCoeffs`. -/
@[simp, grind =]
theorem mem_aperyCoeffs_iff {b i : ℕ} {u : Fin (i - 1) → ℕ} :
    u ∈ aperyCoeffs b i ↔ (∀ j, u j ≤ b) ∧ ∀ j k, k < j → u j = b → u k = 0 :=
  Iff.rfl

/-- Explicit bijection between `aperyCoeffs b 2` and `Set.Iic b`. -/
def aperyCoeffsTwoEquiv (b : ℕ) : aperyCoeffs b 2 ≃ Set.Iic b where
  toFun u := ⟨u.1 0, (mem_aperyCoeffs_iff.mp u.2).1 0⟩
  invFun x :=
    ⟨fun _ ↦ x.1, mem_aperyCoeffs_iff.mpr ⟨fun _ ↦ x.2, fun j k hkj _ ↦ by omega⟩⟩
  left_inv u := by
    ext j
    have hj : j = 0 := Fin.ext (by omega)
    simp [hj]
  right_inv x := by ext; rfl

/-- Forward evaluation of `aperyCoeffsTwoEquiv`. -/
@[simp, grind =]
theorem aperyCoeffsTwoEquiv_apply (b : ℕ) (u : aperyCoeffs b 2) :
    ((aperyCoeffsTwoEquiv b u : Set.Iic b) : ℕ) = u.1 0 := rfl

/-- Inverse evaluation of `aperyCoeffsTwoEquiv`. -/
@[simp, grind =]
theorem aperyCoeffsTwoEquiv_symm_apply (b : ℕ) (x : Set.Iic b) (j : Fin 1) :
    ((aperyCoeffsTwoEquiv b).symm x).1 j = x.1 := rfl

/-- Explicit splitting equivalence `(Fin (i - 2) → ℕ) × ℕ ≃ (Fin (i - 1) → ℕ)` for `3 ≤ i`. -/
def aperyCoeffsSplitEquiv {i : ℕ} (hi : 3 ≤ i) :
    ((Fin (i - 2) → ℕ) × ℕ) ≃ (Fin (i - 1) → ℕ) where
  toFun p j := if hj : j.1 < i - 2 then p.1 ⟨j.1, hj⟩ else p.2
  invFun u := (fun k ↦ u ⟨k.1, by omega⟩, u ⟨i - 2, by omega⟩)
  left_inv p := by
    ext k
    · dsimp only
      have hk : k.1 < i - 2 := k.isLt
      simp [hk]
    · dsimp only
      simp
  right_inv u := by
    ext j
    dsimp only
    split_ifs with hj
    · rfl
    · have hj_eq : i - 2 = j.1 := by omega
      simp [hj_eq]

/-- Evaluation of `aperyCoeffsSplitEquiv` on prefix coordinates `j.1 < i - 2`. -/
@[simp, grind =]
theorem aperyCoeffsSplitEquiv_apply_lt {i : ℕ} (hi : 3 ≤ i) (p : (Fin (i - 2) → ℕ) × ℕ)
    {j : Fin (i - 1)} (hj : j.1 < i - 2) :
    aperyCoeffsSplitEquiv hi p j = p.1 ⟨j.1, hj⟩ := by
  simp [aperyCoeffsSplitEquiv, hj]

/-- Evaluation of `aperyCoeffsSplitEquiv` on the last coordinate `j.1 = i - 2`. -/
@[simp, grind =]
theorem aperyCoeffsSplitEquiv_apply_last {i : ℕ} (hi : 3 ≤ i) (p : (Fin (i - 2) → ℕ) × ℕ)
    {j : Fin (i - 1)} (hj : j.1 = i - 2) :
    aperyCoeffsSplitEquiv hi p j = p.2 := by
  simp [aperyCoeffsSplitEquiv, hj]

/-- Forward evaluation of `(aperyCoeffsSplitEquiv hi).symm` (first component). -/
@[simp, grind =]
theorem aperyCoeffsSplitEquiv_symm_fst {i : ℕ} (hi : 3 ≤ i) (u : Fin (i - 1) → ℕ)
    (k : Fin (i - 2)) :
    ((aperyCoeffsSplitEquiv hi).symm u).1 k = u ⟨k.1, by omega⟩ := rfl

/-- Forward evaluation of `(aperyCoeffsSplitEquiv hi).symm` (second component). -/
@[simp, grind =]
theorem aperyCoeffsSplitEquiv_symm_snd {i : ℕ} (hi : 3 ≤ i) (u : Fin (i - 1) → ℕ) :
    ((aperyCoeffsSplitEquiv hi).symm u).2 = u ⟨i - 2, by omega⟩ := rfl

/-- The special boundary tuple `(0, …, 0, b)` in `Fin (i - 1) → ℕ`. -/
def aperyBasisLast (b i : ℕ) : Fin (i - 1) → ℕ :=
  fun j ↦ if j.1 = i - 2 then b else 0

/-- Entry evaluation of `aperyBasisLast`. -/
@[simp, grind =]
theorem aperyBasisLast_apply (b i : ℕ) (j : Fin (i - 1)) :
    aperyBasisLast b i j = if j.1 = i - 2 then b else 0 := rfl

/-- Every `aperyCoeffs b i` is finite. -/
theorem finite_aperyCoeffs (b i : ℕ) : (aperyCoeffs b i).Finite := by
  have hpi : {u : Fin (i - 1) → ℕ | ∀ j, u j ∈ Set.Iic b}.Finite :=
    Set.Finite.pi' fun _ ↦ Set.finite_le_nat b
  exact hpi.subset fun u hu j ↦ (mem_aperyCoeffs_iff.mp hu).1 j

/-- Recursive decomposition of `R(b, i)` for `3 ≤ i`:
`R(b, i) = {(0, …, 0, b)} ∪ image (R(b, i - 1) × {0, …, b - 1})`. -/
theorem aperyCoeffs_eq_insert_image (b : ℕ) {i : ℕ} (hi : 3 ≤ i) :
    aperyCoeffs b i =
      insert (aperyBasisLast b i)
        (aperyCoeffsSplitEquiv hi '' (aperyCoeffs b (i - 1) ×ˢ Set.Iio b)) := by
  ext u
  rw [mem_aperyCoeffs_iff, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro ⟨hle, hzero⟩
    let last : Fin (i - 1) := ⟨i - 2, by omega⟩
    rcases eq_or_lt_of_le (hle last) with hlast_eq | hlast_lt
    · left
      ext j
      rw [aperyBasisLast_apply]
      by_cases hj : j.1 = i - 2
      · have hj_eq : j = last := Fin.ext hj
        simp [hj_eq, hlast_eq, last]
      · have hj_lt : j < last := Fin.lt_def.mpr (by dsimp [last]; omega)
        simp [hj, hzero last j hj_lt hlast_eq]
    · right
      refine ⟨(aperyCoeffsSplitEquiv hi).symm u, ⟨?_, hlast_lt⟩,
        (aperyCoeffsSplitEquiv hi).apply_symm_apply u⟩
      rw [mem_aperyCoeffs_iff]
      refine ⟨fun k ↦ hle _, fun j k hkj hj ↦ ?_⟩
      simpa using hzero ⟨j.1, by omega⟩ ⟨k.1, by omega⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hkj)) hj
  · rintro (rfl | ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩)
    · refine ⟨fun j ↦ ?_, fun j k hkj hj ↦ ?_⟩
      · simp only [aperyBasisLast_apply]
        split_ifs <;> omega
      · simp only [aperyBasisLast_apply] at hj ⊢
        by_cases hj' : j.1 = i - 2
        · have hk' : k.1 ≠ i - 2 := by
            have := Fin.lt_def.mp hkj
            omega
          simp [hk']
        · simp [hj'] at hj
          have hk' : k.1 ≠ i - 2 := by
            have := Fin.lt_def.mp hkj
            omega
          simp [hk', hj]
    · rw [mem_aperyCoeffs_iff] at hv
      rw [Set.mem_Iio] at ht
      have hi1 : i - 1 - 1 = i - 2 := by omega
      refine ⟨fun j ↦ ?_, fun j k hkj hj ↦ ?_⟩
      · by_cases hjm : j.1 < i - 2
        · rw [aperyCoeffsSplitEquiv_apply_lt hi (v, t) hjm]
          exact hv.1 ⟨j.1, hi1 ▸ hjm⟩
        · have hj_last : j.1 = i - 2 := by omega
          rw [aperyCoeffsSplitEquiv_apply_last hi (v, t) hj_last]
          omega
      · by_cases hjm : j.1 < i - 2
        · have hkm : k.1 < i - 2 := by
            have := Fin.lt_def.mp hkj
            omega
          rw [aperyCoeffsSplitEquiv_apply_lt hi (v, t) hjm] at hj
          rw [aperyCoeffsSplitEquiv_apply_lt hi (v, t) hkm]
          exact hv.2 ⟨j.1, hi1 ▸ hjm⟩ ⟨k.1, hi1 ▸ hkm⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hkj)) hj
        · have hj_last : j.1 = i - 2 := by omega
          rw [aperyCoeffsSplitEquiv_apply_last hi (v, t) hj_last] at hj
          omega

/-- `(0, …, 0, b)` is disjoint from the `< b` last-coordinate branch for all `b` and `3 ≤ i`. -/
theorem aperyBasisLast_notMem_image {b i : ℕ} (hi : 3 ≤ i) :
    aperyBasisLast b i ∉ aperyCoeffsSplitEquiv hi '' (aperyCoeffs b (i - 1) ×ˢ Set.Iio b) := by
  rintro ⟨⟨v, t⟩, ⟨_, ht⟩, heq⟩
  rw [Set.mem_Iio] at ht
  have hval := congrArg (fun f : Fin (i - 1) → ℕ ↦ f ⟨i - 2, by omega⟩) heq
  rw [aperyCoeffsSplitEquiv_apply_last hi (v, t) rfl, aperyBasisLast_apply] at hval
  simp only [↓reduceIte] at hval
  omega

/-- Cardinality of `R(b, i)` equals `r_b(i)` for every `2 ≤ i`. -/
theorem ncard_aperyCoeffs (b : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    (aperyCoeffs b i).ncard = Nat.baseRepunit b i := by
  rcases Nat.eq_zero_or_pos b with rfl | _hb
  · have h_sub : aperyCoeffs 0 i = {0} := by
      ext u
      rw [mem_aperyCoeffs_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨h0, _⟩ ↦ funext fun x ↦ Nat.le_zero.mp (h0 x), ?_⟩
      rintro rfl; exact ⟨fun _ ↦ le_rfl, fun _ _ _ _ ↦ rfl⟩
    rw [h_sub, Set.ncard_singleton]
    rcases Nat.exists_eq_add_of_le' hi with ⟨m, rfl⟩
    simp [Nat.baseRepunit_succ]
  · have hncard_Iio : (Set.Iio b).ncard = b := by
      let e : Fin b ≃ Set.Iio b :=
        ⟨fun k ↦ ⟨k.1, k.isLt⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hncard_Iic : (Set.Iic b).ncard = b + 1 := by
      let e : Fin (b + 1) ≃ Set.Iic b :=
        ⟨fun k ↦ ⟨k.1, Nat.lt_succ_iff.mp k.isLt⟩,
          fun x ↦ ⟨x.1, Nat.lt_succ_of_le x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
    induction i using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_lt_of_le hi with rfl | hm3
      · rw [← Nat.card_coe_set_eq, Nat.card_congr (aperyCoeffsTwoEquiv b),
          Nat.card_coe_set_eq, hncard_Iic,
          show (2 : ℕ) = 1 + 1 from rfl, Nat.baseRepunit_succ, baseRepunit_one]
        ring
      · have hdecomp := aperyCoeffs_eq_insert_image b (i := m) (by omega)
        have hdisj := aperyBasisLast_notMem_image (b := b) (i := m) (by omega)
        have hfin_prod : (aperyCoeffs b (m - 1) ×ˢ Set.Iio b).Finite :=
          (finite_aperyCoeffs b (m - 1)).prod (Set.finite_lt_nat b)
        have hfin_im : (aperyCoeffsSplitEquiv (by omega : 3 ≤ m) ''
            (aperyCoeffs b (m - 1) ×ˢ Set.Iio b)).Finite := hfin_prod.image _
        rw [hdecomp, Set.ncard_insert_of_notMem hdisj hfin_im,
          Set.ncard_image_of_injective _ (aperyCoeffsSplitEquiv (by omega : 3 ≤ m)).injective,
          Set.ncard_prod, ih (m - 1) (by omega) (by omega), hncard_Iio]
        conv_rhs => rw [show m = (m - 1) + 1 from by omega, Nat.baseRepunit_succ]
        ring

end AperyCoeffs

section AperyEvaluation

/-- Linear combination `∑ j : Fin (i - 1), u j * a^{(i)}_{j+2}` evaluating an Apéry tuple. -/
def aperyEval (b i a : ℕ) (u : Fin (i - 1) → ℕ) : ℕ :=
  ∑ j : Fin (i - 1), u j * grepunitGen b i a (j.1 + 2)

/-- Definitional unfolding of `aperyEval`. -/
theorem aperyEval_def (b i a : ℕ) (u : Fin (i - 1) → ℕ) :
    aperyEval b i a u = ∑ j : Fin (i - 1), u j * grepunitGen b i a (j.1 + 2) := rfl

/-- `aperyEval b i a 0 = 0`. -/
@[simp, grind =]
theorem aperyEval_zero (b i a : ℕ) : aperyEval b i a 0 = 0 := by
  simp [aperyEval_def]

/-- Membership of `aperyEval b n a u` in `grepunitSemigroup b n a` for `u : Fin (n - 1) → ℕ`. -/
theorem aperyEval_mem_grepunitSemigroup {b n a : ℕ} (u : Fin (n - 1) → ℕ) :
    aperyEval b n a u ∈ grepunitSemigroup b n a := by
  rw [aperyEval_def]
  refine AddSubmonoid.sum_mem _ fun j _ ↦ ?_
  simpa [smul_eq_mul] using
    AddSubmonoid.nsmul_mem _ (grepunitGen_mem_grepunitSemigroup (by omega) b n a) (u j)

/-- Evaluation of `aperyBasisLast b i` under `aperyEval b i a` when `3 ≤ i`. -/
@[simp, grind =]
theorem aperyEval_aperyBasisLast (b a : ℕ) {i : ℕ} (hi : 3 ≤ i) :
    aperyEval b i a (aperyBasisLast b i) = b * grepunitGen b i a i := by
  rw [aperyEval_def, Finset.sum_eq_single (⟨i - 2, by omega⟩ : Fin (i - 1))]
  · simp [show i - 2 + 2 = i by omega]
  · intro j _ hj
    have hj_ne : j.1 ≠ i - 2 := fun h ↦ hj (Fin.ext h)
    simp [hj_ne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Shift identity relating generators of `S_a(b, i)` and `S_a(b, i - 1)` for `1 ≤ i`:
`a_j^{(i)} = a_j^{(i - 1)} + b^(i - 1)`. -/
theorem grepunitGen_step_eq (b a k : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    grepunitGen b i a k = grepunitGen b (i - 1) a k + b ^ (i - 1) := by
  have hi_eq : i = (i - 1) + 1 := (Nat.sub_add_cancel hi).symm
  rw [grepunitGen_def, grepunitGen_def]
  conv_lhs => rw [hi_eq, baseRepunit_add, baseRepunit_one, mul_one]
  ring

/-- Recursive evaluation law for `aperyEval` under `aperyCoeffsSplitEquiv` (`3 ≤ i`):
`aperyEval b i a (split (v, t)) = aperyEval b (i - 1) a v + b^(i-1) * ∑ v + t * a_i^{(i)}`. -/
theorem aperyEval_split (b a : ℕ) {i : ℕ} (hi : 3 ≤ i) (v : Fin (i - 2) → ℕ) (t : ℕ) :
    aperyEval b i a (aperyCoeffsSplitEquiv hi (v, t)) =
      aperyEval b (i - 1) a v + b ^ (i - 1) * (∑ j : Fin (i - 2), v j) +
        t * grepunitGen b i a i := by
  rw [aperyEval_def,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨i - 2, by omega⟩ : Fin (i - 1)))]
  rw [aperyCoeffsSplitEquiv_apply_last hi (v, t) rfl, show i - 2 + 2 = i by omega]
  have hcast : i - 1 - 1 = i - 2 := by omega
  have heval_cast : aperyEval b (i - 1) a v =
      ∑ j : Fin (i - 2), v j * grepunitGen b (i - 1) a (j.1 + 2) := by
    rw [aperyEval_def]
    exact Fintype.sum_equiv (finCongr hcast) _ _ fun j ↦ by simp
  have hprefix :
      (∑ x ∈ Finset.univ.erase (⟨i - 2, by omega⟩ : Fin (i - 1)),
          aperyCoeffsSplitEquiv hi (v, t) x * grepunitGen b i a (x.1 + 2)) =
        ∑ j : Fin (i - 2), (v j * grepunitGen b (i - 1) a (j.1 + 2) + b ^ (i - 1) * v j) := by
    refine Finset.sum_bij (fun x hx ↦ ⟨x.1, by
        have hne : x ≠ ⟨i - 2, by omega⟩ := (Finset.mem_erase.mp hx).1
        have hval : x.1 ≠ i - 2 := fun h ↦ hne (Fin.ext h)
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by have := Fin.mk.inj h; omega, Finset.mem_univ _⟩, rfl⟩)
      fun x hx ↦ ?_
    have hx_lt : x.1 < i - 2 := by
      have hne : x ≠ ⟨i - 2, by omega⟩ := (Finset.mem_erase.mp hx).1
      have hval : x.1 ≠ i - 2 := fun h ↦ hne (Fin.ext h)
      omega
    rw [aperyCoeffsSplitEquiv_apply_lt hi (v, t) hx_lt,
      grepunitGen_step_eq b a (x.1 + 2) (by omega)]
    dsimp only
    ring
  rw [hprefix, Finset.sum_add_distrib, ← Finset.mul_sum, heval_cast]

end AperyEvaluation

section AperySetCharacterization

/-- Cross-generator syzygy identity: `a_k + b * a_i = b * a_{k - 1} + a_{i + 1}` for all
`2 ≤ k` and `1 ≤ i`. -/
theorem grepunitGen_add_base_mul {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) (b n a : ℕ) :
    grepunitGen b n a k + b * grepunitGen b n a i =
      b * grepunitGen b n a (k - 1) + grepunitGen b n a (i + 1) := by
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hk2 : k - 1 - 1 = k - 2 := by omega
  have hi1 : i = (i - 1) + 1 := (Nat.sub_add_cancel hi).symm
  rw [grepunitGen_def, grepunitGen_def, grepunitGen_def, grepunitGen_def, Nat.add_sub_cancel, hk2]
  have hrepk : Nat.baseRepunit b (k - 1) = 1 + b * Nat.baseRepunit b (k - 2) := by
    conv_lhs => rw [hk1, Nat.baseRepunit_succ]
  have hrepi : Nat.baseRepunit b i = 1 + b * Nat.baseRepunit b (i - 1) := by
    conv_lhs => rw [hi1, Nat.baseRepunit_succ]
  rw [hrepk, hrepi]
  ring

private lemma mul_grepunitGen_mem {i : ℕ} (hi : 1 ≤ i) (b n a c : ℕ) :
    c * grepunitGen b n a i ∈ grepunitSemigroup b n a := by
  simpa [smul_eq_mul] using
    AddSubmonoid.nsmul_mem _ (grepunitGen_mem_grepunitSemigroup hi b n a) c

private lemma aperyEval_sub_single_mem {b n a : ℕ} (u : Fin (n - 1) → ℕ) {j : Fin (n - 1)}
    (hj : 1 ≤ u j) :
    aperyEval b n a u - grepunitGen b n a (j.1 + 2) ∈ grepunitSemigroup b n a := by
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun l : Fin (n - 1) ↦ u l * grepunitGen b n a (l.1 + 2)) (Finset.mem_univ j)).symm
  have hsub : aperyEval b n a u - grepunitGen b n a (j.1 + 2) =
      (u j - 1) * grepunitGen b n a (j.1 + 2) +
        ∑ l ∈ Finset.univ.erase j, u l * grepunitGen b n a (l.1 + 2) := by
    rw [aperyEval_def, hsplit]
    conv_lhs => rw [← Nat.sub_add_cancel hj, add_mul, one_mul]
    omega
  rw [hsub]
  exact AddSubmonoid.add_mem _ (mul_grepunitGen_mem (by omega) b n a _)
    (AddSubmonoid.sum_mem _ fun l _ ↦ mul_grepunitGen_mem (by omega) b n a _)

private lemma exists_min_gen_sub_aperySet {b n a ω : ℕ} (hn : 1 < n)
    (hω : ω ∈ (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1)) (hpos : 0 < ω) :
    ∃ k₀ : Fin n, 1 ≤ k₀.1 ∧ grepunitGen b n a (k₀.1 + 1) ≤ ω ∧
      ω - grepunitGen b n a (k₀.1 + 1) ∈ grepunitSemigroup b n a ∧
      ∀ m : Fin n, m < k₀ →
        ¬ (grepunitGen b n a (m.1 + 1) ≤ ω ∧
          ω - grepunitGen b n a (m.1 + 1) ∈ grepunitSemigroup b n a) := by
  classical
  obtain ⟨u, hu⟩ := (mem_grepunitSemigroup_iff_exists (by omega) b a ω).mp hω.1
  let idxSet : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
    grepunitGen b n a (k.1 + 1) ≤ ω ∧ ω - grepunitGen b n a (k.1 + 1) ∈ grepunitSemigroup b n a
  have hidx_ne : idxSet.Nonempty := by
    obtain ⟨k, hk_ne⟩ : ∃ k : Fin n, u k ≠ 0 := by
      by_contra hnone
      push Not at hnone
      simp [hnone] at hu
      omega
    have hk_ge1 : 1 ≤ u k := Nat.pos_of_ne_zero hk_ne
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun m : Fin n ↦ u m * grepunitGen b n a (m.1 + 1)) (Finset.mem_univ k)).symm
    have hs := Finset.single_le_sum
      (fun m _ ↦ Nat.zero_le (u m * grepunitGen b n a (m.1 + 1))) (Finset.mem_univ k)
    have h1 : grepunitGen b n a (k.1 + 1) ≤ u k * grepunitGen b n a (k.1 + 1) :=
      Nat.le_mul_of_pos_left _ hk_ge1
    have hsub_mem : ω - grepunitGen b n a (k.1 + 1) ∈ grepunitSemigroup b n a := by
      have hsub : ω - grepunitGen b n a (k.1 + 1) =
          (u k - 1) * grepunitGen b n a (k.1 + 1) +
            ∑ m ∈ Finset.univ.erase k, u m * grepunitGen b n a (m.1 + 1) := by
        rw [← hu, hsplit]
        conv_lhs => rw [← Nat.sub_add_cancel hk_ge1, add_mul, one_mul]
        omega
      rw [hsub]
      exact AddSubmonoid.add_mem _ (mul_grepunitGen_mem (Nat.succ_pos _) b n a _)
        (AddSubmonoid.sum_mem _ fun m _ ↦ mul_grepunitGen_mem (Nat.succ_pos _) b n a _)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hsub_mem⟩⟩
  let k₀ : Fin n := idxSet.min' hidx_ne
  have hk₀_mem : k₀ ∈ idxSet := Finset.min'_mem idxSet hidx_ne
  rw [Finset.mem_filter] at hk₀_mem
  have hk₀_pos : 1 ≤ k₀.1 := by
    by_contra h0
    have hk0 : k₀ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hle := hk₀_mem.2.1
    have hmem := hk₀_mem.2.2
    rw [hk0] at hle hmem
    exact (AddSubmonoid.mem_aperySet_iff_sub.mp hω).2 hle hmem
  exact ⟨k₀, hk₀_pos, hk₀_mem.2.1, hk₀_mem.2.2, fun m hm hcond ↦
    not_lt_of_ge (Finset.min'_le idxSet m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)) hm⟩

private lemma aperySet_step_update_mem {b n a ω : ℕ} (hb : 1 < b) (hn : 1 < n)
    (hω : ω ∈ (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1))
    {k₀ : Fin n} (hk₀_pos : 1 ≤ k₀.1) (hk₀_le : grepunitGen b n a (k₀.1 + 1) ≤ ω)
    (hk₀_min : ∀ m : Fin n, m < k₀ →
      ¬ (grepunitGen b n a (m.1 + 1) ≤ ω ∧
        ω - grepunitGen b n a (m.1 + 1) ∈ grepunitSemigroup b n a))
    {u : Fin (n - 1) → ℕ} (hu_mem : u ∈ aperyCoeffs b n)
    (hu_eval : aperyEval b n a u = ω - grepunitGen b n a (k₀.1 + 1)) :
    let m₀ : Fin (n - 1) := ⟨k₀.1 - 1, by omega⟩
    let u' : Fin (n - 1) → ℕ := Function.update u m₀ (u m₀ + 1)
    u' ∈ aperyCoeffs b n ∧ aperyEval b n a u' = ω := by
  intro m₀ u'
  have hm₀_idx : m₀.1 + 2 = k₀.1 + 1 := by dsimp [m₀]; omega
  have hu'_self : u' m₀ = u m₀ + 1 := by simp [u']
  have hu'_ne : ∀ j ≠ m₀, u' j = u j := fun j hj ↦ by simp [u', hj]
  have hcontra_prev : ∀ s ∈ grepunitSemigroup b n a, ω = grepunitGen b n a k₀.1 + s → False := by
    intro s hs hω_eq
    rcases eq_or_lt_of_le hk₀_pos with hk1 | hk2
    · have ha1 : grepunitGen b n a k₀.1 = grepunitGen b n a 1 := by rw [hk1]
      rw [ha1] at hω_eq
      exact (AddSubmonoid.mem_aperySet_iff_sub.mp hω).2 (by omega)
        (by rw [show ω - grepunitGen b n a 1 = s by omega]; exact hs)
    · let prev : Fin n := ⟨k₀.1 - 1, by omega⟩
      have hprev_lt : prev < k₀ := Fin.lt_def.mpr (by dsimp [prev]; omega)
      have hprev_idx : prev.1 + 1 = k₀.1 := by dsimp [prev]; omega
      exact hk₀_min prev hprev_lt ⟨by rw [hprev_idx]; omega, by
        rw [show ω - grepunitGen b n a (prev.1 + 1) = s by rw [hprev_idx]; omega]
        exact hs⟩
  have hu_prefix : ∀ j : Fin (n - 1), j < m₀ → u j = 0 := by
    intro j hjm
    by_contra hj_ne
    have hj_ge1 : 1 ≤ u j := Nat.pos_of_ne_zero hj_ne
    let r : Fin n := ⟨j.1 + 1, by omega⟩
    have hr_lt : r < k₀ :=
      Fin.lt_def.mpr (by dsimp [r, m₀] at *; have := Fin.lt_def.mp hjm; omega)
    have hr_eq : r.1 + 1 = j.1 + 2 := rfl
    have ha_le : grepunitGen b n a (j.1 + 2) ≤ ω - grepunitGen b n a (k₀.1 + 1) := by
      have hs := Finset.single_le_sum
        (fun l _ ↦ Nat.zero_le (u l * grepunitGen b n a (l.1 + 2))) (Finset.mem_univ j)
      have h1 : grepunitGen b n a (j.1 + 2) ≤ u j * grepunitGen b n a (j.1 + 2) :=
        Nat.le_mul_of_pos_left _ hj_ge1
      rw [← hu_eval, aperyEval_def]
      exact le_trans h1 hs
    have hsub_r : ω - grepunitGen b n a (r.1 + 1) =
        (aperyEval b n a u - grepunitGen b n a (j.1 + 2)) + grepunitGen b n a (k₀.1 + 1) := by
      rw [hr_eq, hu_eval]
      omega
    refine hk₀_min r hr_lt ⟨by rw [hr_eq]; omega, ?_⟩
    rw [hsub_r]
    exact AddSubmonoid.add_mem _ (aperyEval_sub_single_mem u hj_ge1)
      (grepunitGen_mem_grepunitSemigroup (Nat.succ_pos _) b n a)
  have hu'_eval : aperyEval b n a u' = ω := by
    have hsum_u' := (Finset.add_sum_erase Finset.univ
      (fun j : Fin (n - 1) ↦ u' j * grepunitGen b n a (j.1 + 2)) (Finset.mem_univ m₀)).symm
    have hsum_u := (Finset.add_sum_erase Finset.univ
      (fun j : Fin (n - 1) ↦ u j * grepunitGen b n a (j.1 + 2)) (Finset.mem_univ m₀)).symm
    have herase :
        ∑ j ∈ Finset.univ.erase m₀, u' j * grepunitGen b n a (j.1 + 2) =
          ∑ j ∈ Finset.univ.erase m₀, u j * grepunitGen b n a (j.1 + 2) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hu'_ne j (Finset.mem_erase.mp hj).1]
    rw [aperyEval_def, hsum_u', herase, hu'_self, add_mul, one_mul, hm₀_idx]
    rw [aperyEval_def, hsum_u, hm₀_idx] at hu_eval
    linarith [Nat.sub_add_cancel hk₀_le]
  refine ⟨mem_aperyCoeffs_iff.mpr ⟨?_, ?_⟩, hu'_eval⟩
  · intro j
    by_cases hj : j = m₀
    · subst hj
      rw [hu'_self]
      have hum_le : u m₀ ≤ b := (mem_aperyCoeffs_iff.mp hu_mem).1 m₀
      by_contra! hgt
      have hum_eq : u m₀ = b := by omega
      have hum'_eq : u' m₀ = b + 1 := by rw [hu'_self, hum_eq]
      have hsum_rest :
          (b + 1) * grepunitGen b n a (k₀.1 + 1) +
            ∑ j ∈ Finset.univ.erase m₀, u' j * grepunitGen b n a (j.1 + 2) = ω := by
        rw [← hu'_eval, aperyEval_def,
          ← Finset.add_sum_erase Finset.univ
            (fun j : Fin (n - 1) ↦ u' j * grepunitGen b n a (j.1 + 2)) (Finset.mem_univ m₀),
          hum'_eq, hm₀_idx]
      have hsyz := grepunitGen_add_base_mul (by omega : 2 ≤ k₀.1 + 1)
        (by omega : 1 ≤ k₀.1 + 1) b n a
      rw [show k₀.1 + 1 - 1 = k₀.1 by omega, show k₀.1 + 1 + 1 = k₀.1 + 2 by omega] at hsyz
      let tail := (b - 1) * grepunitGen b n a k₀.1 + grepunitGen b n a (k₀.1 + 2) +
        ∑ j ∈ Finset.univ.erase m₀, u' j * grepunitGen b n a (j.1 + 2)
      have htailS : tail ∈ grepunitSemigroup b n a :=
        AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
          (mul_grepunitGen_mem hk₀_pos b n a _)
          (grepunitGen_mem_grepunitSemigroup (by omega) b n a))
          (AddSubmonoid.sum_mem _ fun j _ ↦ mul_grepunitGen_mem (by omega) b n a _)
      have hbmul : b * grepunitGen b n a k₀.1 =
          grepunitGen b n a k₀.1 + (b - 1) * grepunitGen b n a k₀.1 := by
        zify [show 1 ≤ b by omega]
        ring
      have hω_eq : ω = grepunitGen b n a k₀.1 + tail := by
        dsimp [tail]
        linarith
      exact hcontra_prev tail htailS hω_eq
    · rw [hu'_ne j hj]
      exact (mem_aperyCoeffs_iff.mp hu_mem).1 j
  · intro j k hkj hj
    by_cases hjm : j = m₀
    · subst hjm
      rw [hu'_ne k (Fin.ne_of_lt hkj)]
      exact hu_prefix k hkj
    · rw [hu'_ne j hjm] at hj
      by_cases hkm : k = m₀
      · subst hkm
        exfalso
        have hu_m0 : u m₀ = 0 := (mem_aperyCoeffs_iff.mp hu_mem).2 j m₀ hkj hj
        have hu'_m0 : u' m₀ = 1 := by rw [hu'_self, hu_m0]
        have hu'_j : u' j = b := by rw [hu'_ne j hjm, hj]
        let S_e := (Finset.univ.erase m₀).erase j
        have hj_mem_e : j ∈ Finset.univ.erase m₀ :=
          Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ _⟩
        have hsum_split :
            ω = 1 * grepunitGen b n a (k₀.1 + 1) + b * grepunitGen b n a (j.1 + 2) +
              ∑ l ∈ S_e, u' l * grepunitGen b n a (l.1 + 2) := by
          rw [← hu'_eval, aperyEval_def,
            ← Finset.add_sum_erase Finset.univ
              (fun l : Fin (n - 1) ↦ u' l * grepunitGen b n a (l.1 + 2)) (Finset.mem_univ m₀),
            ← Finset.add_sum_erase (Finset.univ.erase m₀)
              (fun l : Fin (n - 1) ↦ u' l * grepunitGen b n a (l.1 + 2)) hj_mem_e,
            hu'_m0, hu'_j, hm₀_idx]
          ring
        have hsyz := grepunitGen_add_base_mul (by omega : 2 ≤ k₀.1 + 1)
          (by omega : 1 ≤ j.1 + 2) b n a
        rw [show k₀.1 + 1 - 1 = k₀.1 by omega, show j.1 + 2 + 1 = j.1 + 3 by omega] at hsyz
        let tail := (b - 1) * grepunitGen b n a k₀.1 + grepunitGen b n a (j.1 + 3) +
          ∑ l ∈ S_e, u' l * grepunitGen b n a (l.1 + 2)
        have htailS : tail ∈ grepunitSemigroup b n a :=
          AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
            (mul_grepunitGen_mem hk₀_pos b n a _)
            (grepunitGen_mem_grepunitSemigroup (by omega) b n a))
            (AddSubmonoid.sum_mem _ fun l _ ↦ mul_grepunitGen_mem (by omega) b n a _)
        have hbmul : b * grepunitGen b n a k₀.1 =
            grepunitGen b n a k₀.1 + (b - 1) * grepunitGen b n a k₀.1 := by
          zify [show 1 ≤ b by omega]
          ring
        have hω_eq : ω = grepunitGen b n a k₀.1 + tail := by
          dsimp [tail]
          linarith
        exact hcontra_prev tail htailS hω_eq
      · rw [hu'_ne k hkm]
        exact (mem_aperyCoeffs_iff.mp hu_mem).2 j k hkj hj

private lemma aperySet_subset_image_aperyCoeffs {b n a : ℕ} (hb : 1 < b) (hn : 1 < n) :
    (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1) ⊆
      aperyEval b n a '' aperyCoeffs b n := by
  intro ω hω
  induction ω using Nat.strong_induction_on with
  | ind ω ih =>
    rcases Nat.eq_zero_or_pos ω with rfl | hω_pos
    · exact ⟨0, ⟨fun _ ↦ Nat.zero_le _, fun _ _ _ _ ↦ rfl⟩, aperyEval_zero b n a⟩
    · obtain ⟨k₀, hk₀_pos, hk₀_le, hk₀_subS, hk₀_min⟩ :=
        exists_min_gen_sub_aperySet hn hω hω_pos
      let ω' := ω - grepunitGen b n a (k₀.1 + 1)
      have hω'_lt : ω' < ω := Nat.sub_lt hω_pos (grepunitGen_pos (by omega) b a _)
      have hω'_ap : ω' ∈ (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1) := by
        refine AddSubmonoid.mem_aperySet_iff_sub.mpr ⟨hk₀_subS, fun hle hmem ↦ ?_⟩
        refine (AddSubmonoid.mem_aperySet_iff_sub.mp hω).2 (by dsimp [ω'] at hle; omega) ?_
        rw [show ω - grepunitGen b n a 1 =
          (ω' - grepunitGen b n a 1) + grepunitGen b n a (k₀.1 + 1) by dsimp [ω']; omega]
        exact AddSubmonoid.add_mem _ hmem (grepunitGen_mem_grepunitSemigroup (Nat.succ_pos _) b n a)
      obtain ⟨u, hu_mem, hu_eval⟩ := ih ω' hω'_lt hω'_ap
      exact ⟨_, aperySet_step_update_mem hb hn hω hk₀_pos hk₀_le hk₀_min hu_mem hu_eval⟩

/-- Explicit characterization of the Apéry set of `S_a(b, n)` with respect to `a_1`:
`Ap(S_a(b, n), a_1) = {∑ u_i a_i | u ∈ R(b, n)}`. -/
theorem aperySet_grepunitSemigroup_gen_one {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1) =
      aperyEval b n a '' aperyCoeffs b n := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  have ha1_mem : grepunitGen b n a 1 ∈ grepunitSemigroup b n a :=
    grepunitGen_mem_grepunitSemigroup le_rfl b n a
  have hsub : (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1) ⊆
      aperyEval b n a '' aperyCoeffs b n :=
    aperySet_subset_image_aperyCoeffs hb hn
  have hfin_im : (aperyEval b n a '' aperyCoeffs b n).Finite :=
    (finite_aperyCoeffs b n).image _
  have hcard_ap : ((grepunitSemigroup b n a).aperySet (grepunitGen b n a 1)).ncard =
      Nat.baseRepunit b n := by
    rw [← Nat.card_coe_set_eq, hS.natCard_aperySet ha1_mem, grepunitGen_one]
  have hcard_le : (aperyEval b n a '' aperyCoeffs b n).ncard ≤
      ((grepunitSemigroup b n a).aperySet (grepunitGen b n a 1)).ncard := by
    calc (aperyEval b n a '' aperyCoeffs b n).ncard
        ≤ (aperyCoeffs b n).ncard := Set.ncard_image_le (finite_aperyCoeffs b n)
      _ = Nat.baseRepunit b n := ncard_aperyCoeffs b (by omega)
      _ = ((grepunitSemigroup b n a).aperySet (grepunitGen b n a 1)).ncard := hcard_ap.symm
  exact Set.eq_of_subset_of_ncard_le hsub hcard_le hfin_im

/-- Explicit characterization of the Apéry set of `S_a(b, n)` with respect to its multiplicity
`m(S_a(b, n)) = a_1`: `Ap(S_a(b, n)) = {∑ u_i a_i | u ∈ R(b, n)}`. -/
theorem aperySet_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).aperySet (grepunitSemigroup b n a).numericalMultiplicity =
      aperyEval b n a '' aperyCoeffs b n := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  rw [numericalMultiplicity_grepunitSemigroup hb hn ha hS, ← grepunitGen_one b n a]
  exact aperySet_grepunitSemigroup_gen_one hb hn hcop

/-- Injectivity of `aperyEval b n a` on `R(b, n)` whenever `1 < b`, `1 < n`, and
`gcd(r_b(n), a) = 1`. -/
theorem injOn_aperyEval_aperyCoeffs {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    Set.InjOn (aperyEval b n a) (aperyCoeffs b n) := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  have ha1_mem : grepunitGen b n a 1 ∈ grepunitSemigroup b n a :=
    grepunitGen_mem_grepunitSemigroup le_rfl b n a
  have him_eq := aperySet_grepunitSemigroup_gen_one hb hn hcop
  have hcard_eq : (aperyEval b n a '' aperyCoeffs b n).ncard = (aperyCoeffs b n).ncard := by
    rw [← him_eq, ← Nat.card_coe_set_eq, hS.natCard_aperySet ha1_mem, grepunitGen_one,
      ncard_aperyCoeffs b (by omega)]
  exact Set.injOn_of_ncard_image_eq hcard_eq (finite_aperyCoeffs b n)

end AperySetCharacterization

section HomogeneityAndRecursiveApery

private def aperyWeight (b n : ℕ) (j : Fin (n - 1)) : ℕ :=
  (b + 1) ^ (n - 1 - j.1)

private def aperyPotential (b n : ℕ) (w : Fin (n - 1) → ℕ) : ℕ :=
  ∑ j : Fin (n - 1), w j * aperyWeight b n j

private lemma aperyWeight_pos (b n : ℕ) (j : Fin (n - 1)) : 0 < aperyWeight b n j :=
  Nat.pow_pos (Nat.succ_pos b)

private lemma aperyWeight_step_mul {b n : ℕ} (j : Fin (n - 1)) (hjp : j.1 + 1 < n - 1) :
    aperyWeight b n j = (b + 1) * aperyWeight b n ⟨j.1 + 1, hjp⟩ := by
  simp only [aperyWeight]
  rw [show n - 1 - j.1 = (n - 1 - (j.1 + 1)) + 1 by omega, pow_succ']

private lemma aperyPotential_le_eval (b n a : ℕ) (hn : 1 < n) (w : Fin (n - 1) → ℕ) :
    aperyPotential b n w ≤ aperyEval b n a w * (b + 1) ^ (n - 1) := by
  have h1 : aperyPotential b n w ≤ (∑ j : Fin (n - 1), w j) * (b + 1) ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ ?_
    exact Nat.pow_le_pow_right (Nat.succ_pos b) (by omega)
  have h2 : ∑ j : Fin (n - 1), w j ≤ aperyEval b n a w := by
    rw [aperyEval_def]
    refine Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_right _ (grepunitGen_pos (by omega) b a _)
  exact le_trans h1 (Nat.mul_le_mul_right _ h2)

private lemma sum_fin_succ_zero {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ) (h0 : f ⟨0, hn⟩ = 0) :
    ∑ k : Fin n, f k = ∑ j : Fin (n - 1), f ⟨j.1 + 1, by omega⟩ := by
  have hsplit := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⟨0, hn⟩ : Fin n))).symm
  rw [hsplit, h0, zero_add]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - 1, by
      have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have h1 : k₁.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hk₁).1 (Fin.ext h0')
      have h2 : k₂.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hk₂).1 (Fin.ext h0')
      have hv : k₁.1 - 1 = k₂.1 - 1 := Fin.mk.inj h
      exact Fin.ext (by omega))
    (fun j _ ↦ ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ by have := Fin.mk.inj h; omega, Finset.mem_univ _⟩, Fin.ext rfl⟩)
    fun k hk ↦ by
      have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      exact congrArg f (Fin.ext (by dsimp; omega))

private lemma sum_mem_lengthSet_aperyEval {b n a : ℕ} (hb : 1 < b) (hn : 1 < n) (ha : 0 < a)
    (hcop : Nat.Coprime (Nat.baseRepunit b n) a) (w : Fin (n - 1) → ℕ) :
    (∑ j : Fin (n - 1), w j) ∈ (grepunitSemigroup b n a).lengthSet (aperyEval b n a w) := by
  have hS := isNumericalSemigroup_grepunitSemigroup hcop
  have hinj : Function.Injective (fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) :=
    grepunitGen_fin_injective (by omega) ha
  have hrange : Set.range (fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) =
      (grepunitSemigroup b n a).minimalGenerators :=
    (minimalGenerators_grepunitSemigroup hb hn ha hS).symm
  rw [AddSubmonoid.mem_lengthSet_iff_of_range_eq hinj hrange]
  let u : Fin n → ℕ := fun k ↦ if hk : k.1 = 0 then 0 else w ⟨k.1 - 1, by omega⟩
  refine ⟨u, ?_, ?_⟩
  · have h0 : u ⟨0, by omega⟩ = 0 := by simp [u]
    rw [sum_fin_succ_zero (by omega) u h0]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [u]
  · have h0 : u ⟨0, by omega⟩ * grepunitGen b n a ((⟨0, by omega⟩ : Fin n).1 + 1) = 0 := by
      simp [u]
    rw [sum_fin_succ_zero (by omega) (fun k ↦ u k * grepunitGen b n a (k.1 + 1)) h0,
      aperyEval_def]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [u, show j.1 + 1 + 1 = j.1 + 2 by omega]

private def aperyInc {m : ℕ} (j₀ : Fin m) (c : ℕ) (w : Fin m → ℕ) : Fin m → ℕ :=
  fun j ↦ w j + if j = j₀ then c else 0

private def aperyDec {m : ℕ} (j₀ : Fin m) (c : ℕ) (w : Fin m → ℕ) : Fin m → ℕ :=
  Function.update w j₀ (w j₀ - c)

private lemma sum_aperyInc_mul {m : ℕ} (j₀ : Fin m) (c : ℕ) (w g : Fin m → ℕ) :
    ∑ j : Fin m, aperyInc j₀ c w j * g j = (∑ j : Fin m, w j * g j) + c * g j₀ := by
  simp [aperyInc, add_mul, Finset.sum_add_distrib]

private lemma sum_aperyInc {m : ℕ} (j₀ : Fin m) (c : ℕ) (w : Fin m → ℕ) :
    ∑ j : Fin m, aperyInc j₀ c w j = (∑ j : Fin m, w j) + c := by
  simpa using sum_aperyInc_mul j₀ c w (fun _ ↦ 1)

private lemma sum_aperyDec_mul {m : ℕ} {j₀ : Fin m} {c : ℕ} {w : Fin m → ℕ}
    (hc : c ≤ w j₀) (g : Fin m → ℕ) :
    ∑ j : Fin m, aperyDec j₀ c w j * g j + c * g j₀ = ∑ j : Fin m, w j * g j := by
  have hs1 := (Finset.add_sum_erase Finset.univ
    (fun j : Fin m ↦ aperyDec j₀ c w j * g j) (Finset.mem_univ j₀)).symm
  have hs2 := (Finset.add_sum_erase Finset.univ
    (fun j : Fin m ↦ w j * g j) (Finset.mem_univ j₀)).symm
  have herase : ∑ j ∈ Finset.univ.erase j₀, aperyDec j₀ c w j * g j =
      ∑ j ∈ Finset.univ.erase j₀, w j * g j :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [aperyDec, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hself : aperyDec j₀ c w j₀ = w j₀ - c := by simp [aperyDec]
  rw [hs1, hs2, herase, hself]
  have hsub : (w j₀ - c) * g j₀ + c * g j₀ = w j₀ * g j₀ := by
    rw [← add_mul, Nat.sub_add_cancel hc]
  omega

private lemma sum_aperyDec {m : ℕ} {j₀ : Fin m} {c : ℕ} {w : Fin m → ℕ} (hc : c ≤ w j₀) :
    ∑ j : Fin m, aperyDec j₀ c w j + c = ∑ j : Fin m, w j := by
  simpa using sum_aperyDec_mul hc (fun _ ↦ 1)

private lemma contra_aperySet_of_add_gen_one {b n a ω r : ℕ}
    (hω : ω ∈ (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1))
    (hr : r ∈ grepunitSemigroup b n a) (heq : ω = grepunitGen b n a 1 + r) : False :=
  (AddSubmonoid.mem_aperySet_iff_sub.mp hω).2 (by omega)
    (by rw [show ω - grepunitGen b n a 1 = r by omega]; exact hr)

private lemma aperyStepA_spec {b n a : ℕ} (hb : 1 < b) (hn : 1 < n) {w : Fin (n - 1) → ℕ}
    (hω : aperyEval b n a w ∈ (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1))
    {j₀ : Fin (n - 1)} (hwj : b + 1 ≤ w j₀) :
    ∃ w' : Fin (n - 1) → ℕ,
      aperyEval b n a w' = aperyEval b n a w ∧
        ∑ j : Fin (n - 1), w' j = ∑ j : Fin (n - 1), w j ∧
        aperyPotential b n w < aperyPotential b n w' := by
  let rest := aperyEval b n a (aperyDec j₀ (b + 1) w)
  have hrestS : rest ∈ grepunitSemigroup b n a := aperyEval_mem_grepunitSemigroup _
  have hsplit : rest + (b + 1) * grepunitGen b n a (j₀.1 + 2) = aperyEval b n a w :=
    sum_aperyDec_mul hwj (fun j ↦ grepunitGen b n a (j.1 + 2))
  rw [add_mul, one_mul] at hsplit
  by_cases hj0 : j₀.1 = 0
  · exfalso
    have hsyz := grepunitGen_add_base_mul (by omega : 2 ≤ 2) (by omega : 1 ≤ 2) b n a
    rw [hj0, zero_add] at hsplit
    have hbmul : b * grepunitGen b n a 1 =
        grepunitGen b n a 1 + (b - 1) * grepunitGen b n a 1 := by
      zify [show 1 ≤ b by omega]; ring
    have heq : aperyEval b n a w = grepunitGen b n a 1 +
        ((b - 1) * grepunitGen b n a 1 + grepunitGen b n a 3 + rest) := by
      linarith
    refine contra_aperySet_of_add_gen_one hω ?_ heq
    exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (mul_grepunitGen_mem le_rfl b n a _)
      (grepunitGen_mem_grepunitSemigroup (by omega) b n a)) hrestS
  · by_cases hjl : j₀.1 = n - 2
    · exfalso
      have hj_n : j₀.1 + 2 = n := by omega
      rw [hj_n] at hsplit
      have hsyz := grepunitGen_add_base_mul (by omega : 2 ≤ n) (by omega : 1 ≤ n) b n a
      have hadd := grepunitGen_add_left le_rfl b n a
      rw [pow_zero, mul_one] at hadd
      have heq : aperyEval b n a w = grepunitGen b n a 1 +
          (a * grepunitGen b n a 1 + b * grepunitGen b n a (n - 1) + rest) := by
        linarith
      refine contra_aperySet_of_add_gen_one hω ?_ heq
      exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (mul_grepunitGen_mem le_rfl b n a _)
        (mul_grepunitGen_mem (by omega) b n a b)) hrestS
    · let jm : Fin (n - 1) := ⟨j₀.1 - 1, by omega⟩
      let jp : Fin (n - 1) := ⟨j₀.1 + 1, by omega⟩
      let w' := aperyInc jp 1 (aperyInc jm b (aperyDec j₀ (b + 1) w))
      have hsum : ∑ j : Fin (n - 1), w' j = ∑ j : Fin (n - 1), w j := by
        have hdec := sum_aperyDec hwj
        have hinc : ∑ j : Fin (n - 1), w' j =
            ∑ j : Fin (n - 1), aperyDec j₀ (b + 1) w j + b + 1 := by
          simp only [w', sum_aperyInc]
        omega
      have heval : aperyEval b n a w' = aperyEval b n a w := by
        have hsyz := grepunitGen_add_base_mul (by omega : 2 ≤ j₀.1 + 2)
          (by omega : 1 ≤ j₀.1 + 2) b n a
        have hm1 : jm.1 + 2 = j₀.1 + 1 := by dsimp [jm]; omega
        have hp1 : jp.1 + 2 = j₀.1 + 3 := rfl
        rw [show j₀.1 + 2 - 1 = j₀.1 + 1 by omega, show j₀.1 + 2 + 1 = j₀.1 + 3 by omega] at hsyz
        have hinc : aperyEval b n a w' =
            rest + b * grepunitGen b n a (j₀.1 + 1) + grepunitGen b n a (j₀.1 + 3) := by
          simp only [w', rest, aperyEval_def, sum_aperyInc_mul, hm1, hp1, one_mul]
        linarith
      have hpot : aperyPotential b n w < aperyPotential b n w' := by
        have hdec := sum_aperyDec_mul hwj (aperyWeight b n)
        have hinc : aperyPotential b n w' =
            ∑ j, aperyDec j₀ (b + 1) w j * aperyWeight b n j +
              b * aperyWeight b n jm + aperyWeight b n jp := by
          simp only [aperyPotential, w', sum_aperyInc_mul, one_mul]
        have hpot_w : aperyPotential b n w = ∑ j, w j * aperyWeight b n j := rfl
        have hrel : aperyPotential b n w' + (b + 1) * aperyWeight b n j₀ =
            aperyPotential b n w + b * aperyWeight b n jm + aperyWeight b n jp := by
          omega
        have hw1 : aperyWeight b n jm = (b + 1) * aperyWeight b n j₀ := by
          have := aperyWeight_step_mul (b := b) jm (by dsimp [jm]; omega)
          rwa [show (⟨jm.1 + 1, by dsimp [jm]; omega⟩ : Fin (n - 1)) = j₀ from
            Fin.ext (by dsimp [jm]; omega)] at this
        have hw2 : aperyWeight b n j₀ = (b + 1) * aperyWeight b n jp :=
          aperyWeight_step_mul j₀ (by omega)
        have hpos : 0 < aperyWeight b n jp := aperyWeight_pos b n jp
        have hlt_mul : (b + 1) * ((b + 1) * aperyWeight b n jp) <
            b * ((b + 1) * ((b + 1) * aperyWeight b n jp)) :=
          lt_mul_of_one_lt_left
            (Nat.mul_pos (Nat.succ_pos b) (Nat.mul_pos (Nat.succ_pos b) hpos)) hb
        rw [hw1, hw2] at hrel
        omega
      exact ⟨w', heval, hsum, hpot⟩

private lemma aperyStepB_spec {b n a : ℕ} (hb : 1 < b) (hn : 1 < n) {w : Fin (n - 1) → ℕ}
    (hω : aperyEval b n a w ∈ (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1))
    {j₀ k₀ : Fin (n - 1)} (hkj : k₀ < j₀) (hwj : w j₀ = b) (hwk : 1 ≤ w k₀) :
    ∃ w' : Fin (n - 1) → ℕ,
      aperyEval b n a w' = aperyEval b n a w ∧
        ∑ j : Fin (n - 1), w' j = ∑ j : Fin (n - 1), w j ∧
        aperyPotential b n w < aperyPotential b n w' := by
  have hk_ne : k₀ ≠ j₀ := Fin.ne_of_lt hkj
  have hdec1_le : b ≤ w j₀ := hwj.ge
  let w₁ := aperyDec j₀ b w
  have hw₁k : 1 ≤ w₁ k₀ := by simp [w₁, aperyDec, hk_ne, hwk]
  let w₂ := aperyDec k₀ 1 w₁
  let rest := aperyEval b n a w₂
  have hrestS : rest ∈ grepunitSemigroup b n a := aperyEval_mem_grepunitSemigroup _
  have hsplit1 : aperyEval b n a w₁ + b * grepunitGen b n a (j₀.1 + 2) = aperyEval b n a w :=
    sum_aperyDec_mul hdec1_le (fun j ↦ grepunitGen b n a (j.1 + 2))
  have hsplit2 : rest + 1 * grepunitGen b n a (k₀.1 + 2) = aperyEval b n a w₁ :=
    sum_aperyDec_mul hw₁k (fun j ↦ grepunitGen b n a (j.1 + 2))
  by_cases hk0 : k₀.1 = 0
  · exfalso
    have hsyz := grepunitGen_add_base_mul le_rfl (by omega : 1 ≤ j₀.1 + 2) b n a
    rw [hk0, zero_add, one_mul] at hsplit2
    rw [show 2 - 1 = 1 by rfl] at hsyz
    have hbmul : b * grepunitGen b n a 1 =
        grepunitGen b n a 1 + (b - 1) * grepunitGen b n a 1 := by
      zify [show 1 ≤ b by omega]; ring
    have heq : aperyEval b n a w = grepunitGen b n a 1 +
        ((b - 1) * grepunitGen b n a 1 + grepunitGen b n a (j₀.1 + 3) + rest) := by
      linarith
    refine contra_aperySet_of_add_gen_one hω ?_ heq
    exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (mul_grepunitGen_mem le_rfl b n a _)
      (grepunitGen_mem_grepunitSemigroup (by omega) b n a)) hrestS
  · by_cases hjl : j₀.1 = n - 2
    · exfalso
      have hj_n : j₀.1 + 2 = n := by omega
      rw [hj_n] at hsplit1
      have hsyz := grepunitGen_add_base_mul (by omega : 2 ≤ k₀.1 + 2) (by omega : 1 ≤ n) b n a
      have hadd := grepunitGen_add_left le_rfl b n a
      rw [pow_zero, mul_one] at hadd
      rw [show k₀.1 + 2 - 1 = k₀.1 + 1 by omega] at hsyz
      rw [one_mul] at hsplit2
      have heq : aperyEval b n a w = grepunitGen b n a 1 +
          (a * grepunitGen b n a 1 + b * grepunitGen b n a (k₀.1 + 1) + rest) := by
        linarith
      refine contra_aperySet_of_add_gen_one hω ?_ heq
      exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (mul_grepunitGen_mem le_rfl b n a _)
        (mul_grepunitGen_mem (by omega) b n a b)) hrestS
    · let km : Fin (n - 1) := ⟨k₀.1 - 1, by omega⟩
      let jp : Fin (n - 1) := ⟨j₀.1 + 1, by omega⟩
      let w' := aperyInc jp 1 (aperyInc km b w₂)
      have hsum : ∑ j : Fin (n - 1), w' j = ∑ j : Fin (n - 1), w j := by
        have hd1 := sum_aperyDec hdec1_le
        have hd2 := sum_aperyDec hw₁k
        have hinc : ∑ j : Fin (n - 1), w' j = ∑ j : Fin (n - 1), w₂ j + b + 1 := by
          simp only [w', sum_aperyInc]
        change ∑ j, w₁ j + b = ∑ j, w j at hd1
        change ∑ j, w₂ j + 1 = ∑ j, w₁ j at hd2
        omega
      have heval : aperyEval b n a w' = aperyEval b n a w := by
        have hsyz := grepunitGen_add_base_mul (by omega : 2 ≤ k₀.1 + 2)
          (by omega : 1 ≤ j₀.1 + 2) b n a
        have hm1 : km.1 + 2 = k₀.1 + 1 := by dsimp [km]; omega
        have hp1 : jp.1 + 2 = j₀.1 + 3 := rfl
        rw [show k₀.1 + 2 - 1 = k₀.1 + 1 by omega, show j₀.1 + 2 + 1 = j₀.1 + 3 by omega] at hsyz
        have hinc : aperyEval b n a w' =
            rest + b * grepunitGen b n a (k₀.1 + 1) + grepunitGen b n a (j₀.1 + 3) := by
          simp only [w', rest, aperyEval_def, sum_aperyInc_mul, hm1, hp1, one_mul]
        rw [one_mul] at hsplit2
        linarith
      have hpot : aperyPotential b n w < aperyPotential b n w' := by
        have hd1 := sum_aperyDec_mul hdec1_le (aperyWeight b n)
        have hd2 := sum_aperyDec_mul hw₁k (aperyWeight b n)
        have hinc : aperyPotential b n w' =
            ∑ j, w₂ j * aperyWeight b n j + b * aperyWeight b n km + aperyWeight b n jp := by
          simp only [aperyPotential, w', sum_aperyInc_mul, one_mul]
        have hrel : aperyPotential b n w' + aperyWeight b n k₀ + b * aperyWeight b n j₀ =
            aperyPotential b n w + b * aperyWeight b n km + aperyWeight b n jp := by
          change ∑ j, w₁ j * aperyWeight b n j + b * aperyWeight b n j₀ =
            aperyPotential b n w at hd1
          change ∑ j, w₂ j * aperyWeight b n j + 1 * aperyWeight b n k₀ =
            ∑ j, w₁ j * aperyWeight b n j at hd2
          omega
        have hwk' : aperyWeight b n km = (b + 1) * aperyWeight b n k₀ := by
          have := aperyWeight_step_mul (b := b) km (by dsimp [km]; omega)
          rwa [show (⟨km.1 + 1, by dsimp [km]; omega⟩ : Fin (n - 1)) = k₀ from
            Fin.ext (by dsimp [km]; omega)] at this
        have hwj' : aperyWeight b n j₀ = (b + 1) * aperyWeight b n jp :=
          aperyWeight_step_mul j₀ (by omega)
        have hlt_w : aperyWeight b n jp < aperyWeight b n k₀ := by
          simp only [aperyWeight, jp]
          have hlt_exp : n - 1 - (j₀.1 + 1) < n - 1 - k₀.1 := by
            have := Fin.lt_def.mp hkj
            omega
          exact Nat.pow_lt_pow_right (by omega) hlt_exp
        rw [hwk', hwj'] at hrel
        have hb_mul : 2 ≤ b * (b + 1) := by nlinarith
        have hdiff_mul : 2 * (aperyWeight b n k₀ - aperyWeight b n jp) ≤
            b * (b + 1) * (aperyWeight b n k₀ - aperyWeight b n jp) :=
          Nat.mul_le_mul_right _ hb_mul
        have hkeq : aperyWeight b n k₀ =
            aperyWeight b n jp + (aperyWeight b n k₀ - aperyWeight b n jp) := by omega
        have hgap : aperyWeight b n k₀ + b * ((b + 1) * aperyWeight b n jp) <
            b * ((b + 1) * aperyWeight b n k₀) + aperyWeight b n jp := by
          rw [hkeq]
          nlinarith
        omega
      exact ⟨w', heval, hsum, hpot⟩

private lemma exists_aperyCoeffs_same_len_eval_aux {b n a ω : ℕ} (hb : 1 < b) (hn : 1 < n)
    (hω : ω ∈ (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1)) :
    ∀ d : ℕ, ∀ w : Fin (n - 1) → ℕ,
      aperyEval b n a w = ω → ω * (b + 1) ^ (n - 1) - aperyPotential b n w = d →
      ∃ v ∈ aperyCoeffs b n, aperyEval b n a v = ω ∧ ∑ j, v j = ∑ j, w j := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro w hw_eval hd
    by_cases hw_mem : w ∈ aperyCoeffs b n
    · exact ⟨w, hw_mem, hw_eval, rfl⟩
    · have hstep : ∃ w' : Fin (n - 1) → ℕ,
          aperyEval b n a w' = ω ∧ ∑ j, w' j = ∑ j, w j ∧
            aperyPotential b n w < aperyPotential b n w' := by
        rw [mem_aperyCoeffs_iff] at hw_mem
        by_cases hle : ∀ j : Fin (n - 1), w j ≤ b
        · have hnot : ¬ ∀ j k : Fin (n - 1), k < j → w j = b → w k = 0 := fun hz ↦
            hw_mem ⟨hle, hz⟩
          push Not at hnot
          obtain ⟨j₀, k₀, hkj, hwj, hwk0⟩ := hnot
          obtain ⟨w', heval', hsum', hpot'⟩ :=
            aperyStepB_spec hb hn (hw_eval.symm ▸ hω) hkj hwj (Nat.pos_of_ne_zero hwk0)
          exact ⟨w', hw_eval ▸ heval', hsum', hpot'⟩
        · push Not at hle
          obtain ⟨j₀, hwj⟩ := hle
          obtain ⟨w', heval', hsum', hpot'⟩ :=
            aperyStepA_spec hb hn (hw_eval.symm ▸ hω) hwj
          exact ⟨w', hw_eval ▸ heval', hsum', hpot'⟩
      obtain ⟨w', heval', hsum', hpot'⟩ := hstep
      have hbound := aperyPotential_le_eval b n a hn w
      have hbound' := aperyPotential_le_eval b n a hn w'
      rw [hw_eval] at hbound
      rw [heval'] at hbound'
      let d' := ω * (b + 1) ^ (n - 1) - aperyPotential b n w'
      obtain ⟨v, hv_mem, hv_eval, hv_sum⟩ := ih d' (by omega) w' heval' rfl
      exact ⟨v, hv_mem, hv_eval, hv_sum.trans hsum'⟩

/-- Every generalized repunit numerical semigroup `S_a(b, n)` (`1 < b`, `1 < n`, `0 < a`,
`gcd(r_b(n), a) = 1`) is homogeneous: every element of `Ap(S_a(b, n))` has a unique
factorization length. -/
theorem isHomogeneousNumerical_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).IsHomogeneousNumerical := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  rw [AddSubmonoid.isHomogeneousNumerical_iff_subsingleton]
  refine ⟨hS, fun ω hω l₁ hl₁ l₂ hl₂ ↦ ?_⟩
  rw [numericalMultiplicity_grepunitSemigroup hb hn ha hS, ← grepunitGen_one b n a] at hω
  have hinj : Function.Injective (fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) :=
    grepunitGen_fin_injective (by omega) ha
  have hrange : Set.range (fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) =
      (grepunitSemigroup b n a).minimalGenerators :=
    (minimalGenerators_grepunitSemigroup hb hn ha hS).symm
  have hnorm : ∀ l ∈ (grepunitSemigroup b n a).lengthSet ω,
      ∃ v ∈ aperyCoeffs b n, aperyEval b n a v = ω ∧ ∑ j, v j = l := by
    intro l hl
    rw [AddSubmonoid.mem_lengthSet_iff_of_range_eq hinj hrange] at hl
    obtain ⟨u, hsum_u, heval_u⟩ := hl
    have hu0 : u ⟨0, by omega⟩ = 0 := by
      by_contra hne
      have hge1 : 1 ≤ u ⟨0, by omega⟩ := Nat.pos_of_ne_zero hne
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun k : Fin n ↦ u k * grepunitGen b n a (k.1 + 1))
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))).symm
      let tail := (u ⟨0, by omega⟩ - 1) * grepunitGen b n a 1 +
        ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), u k * grepunitGen b n a (k.1 + 1)
      have htailS : tail ∈ grepunitSemigroup b n a :=
        AddSubmonoid.add_mem _ (mul_grepunitGen_mem le_rfl b n a _)
          (AddSubmonoid.sum_mem _ fun k _ ↦ mul_grepunitGen_mem (Nat.succ_pos _) b n a _)
      have hmul0 : u ⟨0, by omega⟩ * grepunitGen b n a 1 =
          grepunitGen b n a 1 + (u ⟨0, by omega⟩ - 1) * grepunitGen b n a 1 := by
        rw [← one_add_mul, Nat.add_sub_cancel' hge1]
      have hω_eq : ω = grepunitGen b n a 1 + tail := by
        dsimp [tail] at *
        linarith
      exact contra_aperySet_of_add_gen_one hω htailS hω_eq
    let w : Fin (n - 1) → ℕ := fun j ↦ u ⟨j.1 + 1, by omega⟩
    have hw_sum : ∑ j : Fin (n - 1), w j = l := by
      rw [← hsum_u]
      exact (sum_fin_succ_zero (by omega) u hu0).symm
    have hw_eval : aperyEval b n a w = ω := by
      have h0 : u ⟨0, by omega⟩ * grepunitGen b n a ((⟨0, by omega⟩ : Fin n).1 + 1) = 0 := by
        simp [hu0]
      rw [aperyEval_def, ← heval_u,
        sum_fin_succ_zero (by omega) (fun k ↦ u k * grepunitGen b n a (k.1 + 1)) h0]
    obtain ⟨v, hv_mem, hv_eval, hv_sum⟩ :=
      exists_aperyCoeffs_same_len_eval_aux hb hn hω _ w hw_eval rfl
    exact ⟨v, hv_mem, hv_eval, hv_sum.trans hw_sum⟩
  obtain ⟨v₁, hv₁_mem, hv₁_eval, hv₁_sum⟩ := hnorm l₁ hl₁
  obtain ⟨v₂, hv₂_mem, hv₂_eval, hv₂_sum⟩ := hnorm l₂ hl₂
  have hv_eq : v₁ = v₂ :=
    injOn_aperyEval_aperyCoeffs hb hn hcop hv₁_mem hv₂_mem (hv₁_eval.trans hv₂_eval.symm)
  rw [← hv₁_sum, hv_eq, hv₂_sum]

/-- Recursive characterization of `Ap(S_a(b, i))` for `3 ≤ i` when `1 < b`, `0 < a`, and
`gcd(r_b(i), a) = 1`: `ω ∈ Ap(S_a(b, i))` iff `ω = b * a^{(i)}_i` or
`ω = aperyEval b (i - 1) a u + b^(i-1) * ∑ j, u j + t * a^{(i)}_i` for some `u ∈ R(b, i - 1)`
and `t < b`. -/
theorem mem_aperySet_grepunitSemigroup_iff_prev {b i a ω : ℕ}
    (hb : 1 < b) (hi : 3 ≤ i) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b i) a) :
    ω ∈ (grepunitSemigroup b i a).aperySet (grepunitSemigroup b i a).numericalMultiplicity ↔
      ω = b * grepunitGen b i a i ∨
        ∃ u ∈ aperyCoeffs b (i - 1), ∃ t < b,
          ω = aperyEval b (i - 1) a u + b ^ (i - 1) * (∑ j, u j) + t * grepunitGen b i a i := by
  rw [aperySet_grepunitSemigroup hb (by omega) ha hcop, aperyCoeffs_eq_insert_image b hi,
    Set.mem_image]
  constructor
  · rintro ⟨u, (rfl | ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩), rfl⟩
    · left
      exact aperyEval_aperyBasisLast b a hi
    · right
      refine ⟨v, hv, t, ht, ?_⟩
      exact aperyEval_split b a hi v t
  · rintro (rfl | ⟨u, hu, t, ht, rfl⟩)
    · exact ⟨aperyBasisLast b i, Or.inl rfl, aperyEval_aperyBasisLast b a hi⟩
    · refine ⟨aperyCoeffsSplitEquiv hi (u, t), Or.inr ⟨(u, t), ⟨hu, ht⟩, rfl⟩, ?_⟩
      exact aperyEval_split b a hi u t

/-- Recursive characterization of `Ap(S_a(b, i))` in terms of `Ap(S_a(b, i - 1))` and minimal
factorization length for `3 ≤ i` when `1 < b`, `0 < a`, and
`gcd(r_b(i), a) = gcd(r_b(i - 1), a) = 1`. -/
theorem mem_aperySet_grepunitSemigroup_iff_aperySet_prev {b i a ω : ℕ}
    (hb : 1 < b) (hi : 3 ≤ i) (ha : 0 < a)
    (hcop : Nat.Coprime (Nat.baseRepunit b i) a)
    (hcop_pred : Nat.Coprime (Nat.baseRepunit b (i - 1)) a) :
    ω ∈ (grepunitSemigroup b i a).aperySet (grepunitSemigroup b i a).numericalMultiplicity ↔
      ω = b * grepunitGen b i a i ∨
        ∃ ω' ∈ (grepunitSemigroup b (i - 1) a).aperySet
            (grepunitSemigroup b (i - 1) a).numericalMultiplicity,
          ∃ t < b,
            ω = ω' + b ^ (i - 1) * (grepunitSemigroup b (i - 1) a).minimalLength ω' +
              t * grepunitGen b i a i := by
  rw [mem_aperySet_grepunitSemigroup_iff_prev hb hi ha hcop]
  have hhom := isHomogeneousNumerical_grepunitSemigroup hb (by omega : 1 < i - 1) ha hcop_pred
  have hap := aperySet_grepunitSemigroup hb (by omega : 1 < i - 1) ha hcop_pred
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨u, hu, t, ht, rfl⟩
    have hmem : aperyEval b (i - 1) a u ∈
        (grepunitSemigroup b (i - 1) a).aperySet
          (grepunitSemigroup b (i - 1) a).numericalMultiplicity := hap ▸ ⟨u, hu, rfl⟩
    have hlen := hhom.eq_minimalLength hmem
      (sum_mem_lengthSet_aperyEval hb (by omega) ha hcop_pred u)
    exact ⟨aperyEval b (i - 1) a u, hmem, t, ht, by rw [hlen]⟩
  · rintro ⟨ω', hω', t, ht, rfl⟩
    have hω'_im := hω'
    rw [hap] at hω'_im
    obtain ⟨u, hu, rfl⟩ := hω'_im
    have hlen := hhom.eq_minimalLength hω'
      (sum_mem_lengthSet_aperyEval hb (by omega) ha hcop_pred u)
    exact ⟨u, hu, t, ht, by rw [hlen]⟩

end HomogeneityAndRecursiveApery

end Papers.arxiv_2112_01106
