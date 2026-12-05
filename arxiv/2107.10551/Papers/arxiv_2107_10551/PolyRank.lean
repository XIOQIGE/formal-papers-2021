module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrokh Labib, "Stabilizer rank and
   higher-order Fourier analysis", arXiv:2107.10551, https://arxiv.org/abs/2107.10551, DOI:
   https://doi.org/10.22331/q-2022-02-09-645. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2107_10551.Defs
public import Papers.arxiv_2107_10551.GlobalPoly
public import Papers.arxiv_2107_10551.NonclassicalPoly

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Rank, Fourier Rank, Subspace Restriction, and Williams's Theorem (Sections 3.3 & 6)

This module formalizes Sections 3.3 and 6 of Farrokh Labib,
*Stabilizer rank and higher-order Fourier analysis* (`arXiv:2107.10551`):

## Main results

* Basic properties of `polyRank`, `rank`, `fourierRank`, `classicalPolyRank`, and
  `classicalFourierRank` (Definition 3.9, `def:rank_poly`; Definition 3.12, `def:frank`),
  including affine invariance, `rank_1` on constants/non-constants, `rank_d(P) ≤ n`, and
  `frank_d(f) ≤ p^n`.
* `polyRank_implies_correlation`: Proposition 3.10 (`prop:rank_implies_uniform`,
  Hatami–Hatami–Lovett Corollary 7.16) — low `d`-rank implies correlation with degree `≤ d - 1`.
* `restrict_poly_subspace`: Lemma 3.11 (`lem:restrict_pol_subspace]`, Hatami–Hatami–Lovett
  Lemma 7.2) — restricting a degree-`d` polynomial of rank `r > p k + 1` to a codimension-`k`
  affine subspace preserves degree `d` and lowers rank by at most `p k`.
* `polyRank_le_fourierRank`, `classicalPolyRank_le_classicalFourierRank`: Lemma 3.13
  (`lemma:rank->frank`) and its classical analogue.
* `fourierRank_le_pow_polyRank`: Lemma 3.14 (`lemma:frank->rank`).
* `williams_nor_classicalPolyRank`, `williams_nor_classicalFourierRank`,
  `williams_and_classicalFourierRank`: Section 6 theorem (generalized Williams 2018) proved via
  the Chevalley–Warning theorem.
-/

public section

namespace Papers.arxiv_2107_10551

/-! ### Basic API for Polynomial Rank and Fourier Rank -/

section BasicRank

variable {p n : ℕ}

theorem polyRank_le_of_repr {d k : ℕ} {P : (Fin n → ZMod p) → UnitAddCircle}
    (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
    (Γ : (Fin k → UnitAddCircle) → UnitAddCircle)
    (hQ : ∀ i, IsNonclassicalPoly (d - 1) (Q i))
    (hΓ : ∀ x, Γ (fun i ↦ Q i x) = P x) :
    polyRank d P ≤ (k : ℕ∞) := by
  rw [polyRank_eq_sInf]
  exact sInf_le ⟨k, rfl, Q, Γ, hQ, hΓ⟩

theorem exists_repr_of_polyRank_eq_coe {d r : ℕ} {P : (Fin n → ZMod p) → UnitAddCircle}
    (hr : polyRank d P = (r : ℕ∞)) :
    ∃ (Q : Fin r → (Fin n → ZMod p) → UnitAddCircle)
      (Γ : (Fin r → UnitAddCircle) → UnitAddCircle),
      (∀ i, IsNonclassicalPoly (d - 1) (Q i)) ∧ ∀ x, Γ (fun i ↦ Q i x) = P x := by
  rw [polyRank_eq_sInf] at hr
  set S : Set ℕ∞ := { e : ℕ∞ | ∃ k : ℕ, e = k ∧
    ∃ (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
      (Γ : (Fin k → UnitAddCircle) → UnitAddCircle),
      (∀ i, IsNonclassicalPoly (d - 1) (Q i)) ∧ ∀ x, Γ (fun i ↦ Q i x) = P x }
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, sInf_empty] at hr
    exact absurd hr (by simp)
  have hmem : sInf S ∈ S := csInf_mem hne
  rw [hr] at hmem
  rcases hmem with ⟨k, hk, Q, Γ, hQ, hΓ⟩
  have hkr : r = k := Nat.cast_injective hk
  subst hkr
  exact ⟨Q, Γ, hQ, hΓ⟩

theorem polyRank_one_of_const {P : (Fin n → ZMod p) → UnitAddCircle}
    (hconst : ∀ x y, P x = P y) :
    polyRank 1 P = 0 := by
  apply le_antisymm _ zero_le
  exact polyRank_le_of_repr (k := 0) Fin.elim0
    (fun _ ↦ P 0) (fun i ↦ i.elim0) (fun x ↦ hconst 0 x)

theorem polyRank_one_of_not_const {P : (Fin n → ZMod p) → UnitAddCircle}
    (hnc : ∃ x y, P x ≠ P y) :
    polyRank 1 P = ⊤ := by
  rcases hnc with ⟨x, y, hxy⟩
  rw [polyRank_eq_sInf]
  suffices h : { r : ℕ∞ | ∃ k : ℕ, r = k ∧
      ∃ (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
        (Γ : (Fin k → UnitAddCircle) → UnitAddCircle),
        (∀ i, IsNonclassicalPoly (1 - 1) (Q i)) ∧ ∀ z, Γ (fun i ↦ Q i z) = P z } = ∅ by
    rw [h, sInf_empty]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro k _ Q Γ hQ hΓ
  have hQeq : (fun i ↦ Q i x) = (fun i ↦ Q i y) :=
    funext fun i ↦ (isNonclassicalPoly_zero_iff (Q i)).mp (hQ i) x y
  exact hxy (by rw [← hΓ x, ← hΓ y, hQeq])

theorem polyRank_le_n [NeZero p] {d : ℕ} (hd : 2 ≤ d)
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    polyRank d P ≤ (n : ℕ∞) := by
  let Q : Fin n → (Fin n → ZMod p) → UnitAddCircle := fun i x ↦ ZMod.toAddCircle (x i)
  have hQ : ∀ i, IsNonclassicalPoly (d - 1) (Q i) := by
    intro i
    refine isNonclassicalPoly_mono (by omega : 1 ≤ d - 1) ?_
    refine isClassicalPoly_imp_isNonclassicalPoly ((isClassicalPoly_iff 1 (Q i)).mpr ?_)
    refine ⟨MvPolynomial.X i, ?_, fun x ↦ by simp [Q]⟩
    simpa [MvPolynomial.X] using
      MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : ZMod p)
  let Γ : (Fin n → UnitAddCircle) → UnitAddCircle := fun z ↦
    if h : ∃ x : Fin n → ZMod p, (fun i ↦ ZMod.toAddCircle (x i)) = z then
      P (Classical.choose h)
    else 0
  refine polyRank_le_of_repr Q Γ hQ fun x ↦ ?_
  have hex : ∃ y : Fin n → ZMod p, (fun i ↦ ZMod.toAddCircle (y i)) = fun i ↦ Q i x := ⟨x, rfl⟩
  simp only [Γ, hex, ↓reduceDIte]
  have hchoose : Classical.choose hex = x := by
    ext i
    exact ZMod.toAddCircle_injective p (congrFun (Classical.choose_spec hex) i)
  rw [hchoose]

theorem polyRank_ne_top [NeZero p] {d : ℕ} (hd : 2 ≤ d)
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    polyRank d P ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top n) (polyRank_le_n hd P)

theorem exists_polyRank_eq_coe [NeZero p] {d : ℕ} (hd : 2 ≤ d)
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    ∃ r : ℕ, polyRank d P = (r : ℕ∞) :=
  ⟨(polyRank d P).toNat, (ENat.natCast_toNat (polyRank_ne_top hd P)).symm⟩

theorem polyRank_comp_affineEquiv {m : ℕ}
    (e : (Fin m → ZMod p) ≃ᵃ[ZMod p] (Fin n → ZMod p))
    (d : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle) :
    polyRank d (P ∘ e) = polyRank d P := by
  have hmem : ∀ (k : ℕ),
      (∃ (Q : Fin k → (Fin m → ZMod p) → UnitAddCircle)
        (Γ : (Fin k → UnitAddCircle) → UnitAddCircle),
        (∀ i, IsNonclassicalPoly (d - 1) (Q i)) ∧ ∀ x, Γ (fun i ↦ Q i x) = P (e x)) ↔
      (∃ (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
        (Γ : (Fin k → UnitAddCircle) → UnitAddCircle),
        (∀ i, IsNonclassicalPoly (d - 1) (Q i)) ∧ ∀ x, Γ (fun i ↦ Q i x) = P x) := by
    intro k
    constructor
    · rintro ⟨Q, Γ, hQ, hΓ⟩
      refine ⟨fun i ↦ Q i ∘ e.symm, Γ,
        fun i ↦ isNonclassicalPoly_comp_affine e.symm.toAffineMap (hQ i), fun x ↦ ?_⟩
      simpa using hΓ (e.symm x)
    · rintro ⟨Q, Γ, hQ, hΓ⟩
      refine ⟨fun i ↦ Q i ∘ e, Γ,
        fun i ↦ isNonclassicalPoly_comp_affine e.toAffineMap (hQ i), fun x ↦ ?_⟩
      exact hΓ (e x)
  simp only [polyRank_eq_sInf, Function.comp_apply, hmem]

theorem nonclassicalDegree_comp_affineEquiv_general {m : ℕ}
    (e : (Fin m → ZMod p) ≃ᵃ[ZMod p] (Fin n → ZMod p))
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    nonclassicalDegree (P ∘ e) = nonclassicalDegree P := by
  have hiff : ∀ k : ℕ, IsNonclassicalPoly k (P ∘ e) ↔ IsNonclassicalPoly k P := by
    intro k
    constructor
    · intro h
      have h' := isNonclassicalPoly_comp_affine e.symm.toAffineMap h
      have hcomp : (P ∘ e) ∘ e.symm = P := by ext x; simp
      simpa only [AffineEquiv.coe_toAffineMap, hcomp] using h'
    · exact isNonclassicalPoly_comp_affine e.toAffineMap
  simp only [nonclassicalDegree_eq_sInf, hiff]

theorem rank_comp_affineEquiv {m d : ℕ}
    (e : (Fin m → ZMod p) ≃ᵃ[ZMod p] (Fin n → ZMod p))
    {P : (Fin n → ZMod p) → UnitAddCircle} (hdeg : nonclassicalDegree P = (d : ℕ∞)) :
    rank (P ∘ e) = rank P := by
  have hdeg' : nonclassicalDegree (P ∘ e) = (d : ℕ∞) := by
    rw [nonclassicalDegree_comp_affineEquiv_general e P, hdeg]
  rw [rank_eq_polyRank hdeg', rank_eq_polyRank hdeg, polyRank_comp_affineEquiv e d P]

theorem fourierRank_le_of_repr {d k : ℕ} {f : (Fin n → ZMod p) → ℂ}
    (c : Fin k → ℂ) (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
    (hQ : ∀ i, IsNonclassicalPoly (d - 1) (Q i))
    (hf : ∀ x, f x = ∑ i, c i * phase (Q i x)) :
    fourierRank d f ≤ (k : ℕ∞) := by
  rw [fourierRank_eq_sInf]
  exact sInf_le ⟨k, rfl, c, Q, hQ, hf⟩

theorem classicalPolyRank_le_of_repr [NeZero p] {d k : ℕ}
    {P : (Fin n → ZMod p) → UnitAddCircle}
    (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
    (Γ : (Fin k → UnitAddCircle) → UnitAddCircle)
    (hQ : ∀ i, IsClassicalPoly (d - 1) (Q i))
    (hΓ : ∀ x, Γ (fun i ↦ Q i x) = P x) :
    classicalPolyRank d P ≤ (k : ℕ∞) := by
  rw [classicalPolyRank_eq_sInf]
  exact sInf_le ⟨k, rfl, Q, Γ, hQ, hΓ⟩

theorem classicalFourierRank_le_of_repr [NeZero p] {d k : ℕ}
    {f : (Fin n → ZMod p) → ℂ}
    (c : Fin k → ℂ) (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
    (hQ : ∀ i, IsClassicalPoly (d - 1) (Q i))
    (hf : ∀ x, f x = ∑ i, c i * phase (Q i x)) :
    classicalFourierRank d f ≤ (k : ℕ∞) := by
  rw [classicalFourierRank_eq_sInf]
  exact sInf_le ⟨k, rfl, c, Q, hQ, hf⟩

theorem classicalPolyRank_le_n [NeZero p] {d : ℕ} (hd : 2 ≤ d)
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    classicalPolyRank d P ≤ (n : ℕ∞) := by
  let Q : Fin n → (Fin n → ZMod p) → UnitAddCircle := fun i x ↦ ZMod.toAddCircle (x i)
  have hQ : ∀ i, IsClassicalPoly (d - 1) (Q i) := by
    intro i
    refine (isClassicalPoly_iff (d - 1) (Q i)).mpr ⟨MvPolynomial.X i, ?_, fun x ↦ by simp [Q]⟩
    have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
      simpa [MvPolynomial.X] using
        MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : ZMod p)
    omega
  let Γ : (Fin n → UnitAddCircle) → UnitAddCircle := fun z ↦
    if h : ∃ x : Fin n → ZMod p, (fun i ↦ ZMod.toAddCircle (x i)) = z then
      P (Classical.choose h)
    else 0
  refine classicalPolyRank_le_of_repr Q Γ hQ fun x ↦ ?_
  have hex : ∃ y : Fin n → ZMod p, (fun i ↦ ZMod.toAddCircle (y i)) = fun i ↦ Q i x := ⟨x, rfl⟩
  simp only [Γ, hex, ↓reduceDIte]
  have hchoose : Classical.choose hex = x := by
    ext i
    exact ZMod.toAddCircle_injective p (congrFun (Classical.choose_spec hex) i)
  rw [hchoose]

end BasicRank

/-! ### Finite-Group Fourier Expansion on `(ZMod M)^r` -/

section FiniteGroupFourier

private theorem sum_phase_zmod_mul {M : ℕ} [NeZero M] (b : ZMod M) :
    ∑ a : ZMod M, phase (ZMod.toAddCircle (b * a)) = if b = 0 then (M : ℂ) else 0 := by
  split_ifs with hb
  · subst hb
    simp [ZMod.card]
  · set S : ℂ := ∑ a : ZMod M, phase (ZMod.toAddCircle (b * a))
    have hshift : phase (ZMod.toAddCircle b) * S = S := by
      calc
        phase (ZMod.toAddCircle b) * S
          = ∑ a : ZMod M, phase (ZMod.toAddCircle b) * phase (ZMod.toAddCircle (b * a)) := by
              rw [Finset.mul_sum]
        _ = ∑ a : ZMod M, phase (ZMod.toAddCircle (b * (a + 1))) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← phase_add, ← map_add, mul_add, mul_one, add_comm]
        _ = S := by
              exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ (fun _ ↦ rfl)
    have hne : phase (ZMod.toAddCircle b) ≠ 1 := by
      intro h1
      rw [← phase_zero, ← map_zero (ZMod.toAddCircle (N := M))] at h1
      exact hb (ZMod.toAddCircle_injective M (phase_injective h1))
    have h0 : (phase (ZMod.toAddCircle b) - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-- Character orthogonality on `(ZMod M)^r`. -/
theorem sum_phase_dotProduct_zmod {M r : ℕ} [NeZero M] (α : Fin r → ZMod M) :
    ∑ z : Fin r → ZMod M, phase (ZMod.toAddCircle (α ⬝ᵥ z)) =
      if α = 0 then ((M : ℂ) ^ r) else 0 := by
  have hfact : ∑ z : Fin r → ZMod M, phase (ZMod.toAddCircle (α ⬝ᵥ z)) =
      ∏ i : Fin r, ∑ a : ZMod M, phase (ZMod.toAddCircle (α i * a)) := by
    have hprod : ∀ z : Fin r → ZMod M,
        phase (ZMod.toAddCircle (α ⬝ᵥ z)) =
          ∏ i : Fin r, phase (ZMod.toAddCircle (α i * z i)) := by
      intro z
      rw [dotProduct, map_sum]
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, phase_add, ih, Finset.prod_insert ha]
    simp_rw [hprod]
    exact (Fintype.prod_sum (fun i a ↦ phase (ZMod.toAddCircle (α i * a)))).symm
  rw [hfact]
  simp_rw [sum_phase_zmod_mul]
  split_ifs with hα
  · subst hα
    simp
  · have hex : ∃ i : Fin r, α i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Discrete Fourier inversion on `(ZMod M)^r`. -/
theorem fourier_inversion_zmod {M r : ℕ} [NeZero M] (F : (Fin r → ZMod M) → ℂ)
    (z : Fin r → ZMod M) :
    F z = ∑ α : Fin r → ZMod M,
      (((M : ℂ) ^ r)⁻¹ * ∑ w : Fin r → ZMod M, F w * star (phase (ZMod.toAddCircle (α ⬝ᵥ w)))) *
        phase (ZMod.toAddCircle (α ⬝ᵥ z)) := by
  have hM0 : (M : ℂ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr (NeZero.ne M))
  symm
  calc
    ∑ α : Fin r → ZMod M,
        (((M : ℂ) ^ r)⁻¹ *
          ∑ w : Fin r → ZMod M, F w * star (phase (ZMod.toAddCircle (α ⬝ᵥ w)))) *
        phase (ZMod.toAddCircle (α ⬝ᵥ z))
      = ((M : ℂ) ^ r)⁻¹ *
          ∑ α : Fin r → ZMod M, ∑ w : Fin r → ZMod M,
            F w * (phase (ZMod.toAddCircle (α ⬝ᵥ z)) *
              star (phase (ZMod.toAddCircle (α ⬝ᵥ w)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring
    _ = ((M : ℂ) ^ r)⁻¹ *
          ∑ w : Fin r → ZMod M, F w *
            ∑ α : Fin r → ZMod M, phase (ZMod.toAddCircle ((z - w) ⬝ᵥ α)) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        congr 1
        rw [← phase_sub, ← map_sub]
        congr 2
        rw [sub_dotProduct, dotProduct_comm z α, dotProduct_comm w α]
    _ = ((M : ℂ) ^ r)⁻¹ * ∑ w : Fin r → ZMod M, F w * if z - w = 0 then (M : ℂ) ^ r else 0 := by
        congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [sum_phase_dotProduct_zmod]
    _ = ((M : ℂ) ^ r)⁻¹ * (F z * (M : ℂ) ^ r) := by
        congr 1
        rw [Finset.sum_eq_single z]
        · simp
        · intro w _ hwz
          have hne : z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwz)
          simp [hne]
        · intro hz; exact absurd (Finset.mem_univ z) hz
    _ = F z := by field_simp [hM0]

/-- Classical degree-`d` Fourier rank on `𝔽_p^n` is at most `p ^ n` for `d ≥ 2` (Section 6). -/
theorem classicalFourierRank_le_pow {p n d : ℕ} [NeZero p] (hd : 2 ≤ d)
    (f : (Fin n → ZMod p) → ℂ) :
    classicalFourierRank d f ≤ ((p ^ n : ℕ) : ℕ∞) := by
  let e : (Fin n → ZMod p) ≃ Fin (p ^ n) :=
    Fintype.equivFinOfCardEq (by simp [ZMod.card])
  let c : Fin (p ^ n) → ℂ := fun j ↦
    ((p : ℂ) ^ n)⁻¹ *
      ∑ w : Fin n → ZMod p, f w * star (phase (ZMod.toAddCircle (e.symm j ⬝ᵥ w)))
  let Q : Fin (p ^ n) → (Fin n → ZMod p) → UnitAddCircle := fun j x ↦
    ZMod.toAddCircle (e.symm j ⬝ᵥ x)
  have hQ : ∀ j, IsClassicalPoly (d - 1) (Q j) := by
    intro j
    refine (isClassicalPoly_iff (d - 1) (Q j)).mpr
      ⟨∑ i : Fin n, MvPolynomial.C (e.symm j i) * MvPolynomial.X i, ?_, fun x ↦ ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
        simpa [MvPolynomial.X] using
          MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : ZMod p)
      have hmul : (MvPolynomial.C (e.symm j i) * MvPolynomial.X i :
          MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact hX
      omega
    · simp [Q, dotProduct]
  refine classicalFourierRank_le_of_repr c Q hQ fun x ↦ ?_
  rw [fourier_inversion_zmod f x]
  exact Fintype.sum_equiv e _ _ (fun α ↦ by simp [c, Q])

/-- Nonclassical degree-`d` Fourier rank on `𝔽_p^n` is at most `p ^ n` for `d ≥ 2` (Section 6). -/
theorem fourierRank_le_pow {p n d : ℕ} [NeZero p] (hd : 2 ≤ d)
    (f : (Fin n → ZMod p) → ℂ) :
    fourierRank d f ≤ ((p ^ n : ℕ) : ℕ∞) := by
  refine le_trans ?_ (classicalFourierRank_le_pow hd f)
  rw [fourierRank_eq_sInf, classicalFourierRank_eq_sInf]
  refine le_sInf ?_
  rintro r ⟨k, rfl, c, Q, hQ, hf⟩
  exact sInf_le ⟨k, rfl, c, Q, fun i ↦ isClassicalPoly_imp_isNonclassicalPoly (hQ i), hf⟩

end FiniteGroupFourier

/-! ### Higher-Order Fourier Decomposition, Proposition 3.10, and Lemma 3.14 -/

section InverseAndFrankRank

variable {p n : ℕ} [hp : Fact p.Prime]

private theorem depth_succ_le_one_add_ceil {d : ℕ} (hd : 2 ≤ d) :
    (d - 2) / (p - 1) + 1 ≤ 1 + ⌈((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊ := by
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_real : (((d - 2) / (p - 1) : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hpm1_pos]
    have hnat : ((d - 2) / (p - 1)) * (p - 1) ≤ d - 1 :=
      le_trans (Nat.div_mul_le_self (d - 2) (p - 1)) (by omega)
    exact_mod_cast hnat
  have hceil : (d - 2) / (p - 1) ≤ ⌈((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊ := by
    exact_mod_cast le_trans hle_real (Nat.le_ceil _)
  omega

/-- Shared higher-order Fourier expansion from a `d`-rank representation `P = Γ(Q₁, …, Qᵣ)`. -/
private theorem higher_order_fourier_expansion {d r : ℕ}
    {P : (Fin n → ZMod p) → UnitAddCircle}
    (Q : Fin r → (Fin n → ZMod p) → UnitAddCircle)
    (Γ : (Fin r → UnitAddCircle) → UnitAddCircle)
    (hQ : ∀ i, IsNonclassicalPoly (d - 1) (Q i))
    (hΓ : ∀ x, Γ (fun i ↦ Q i x) = P x) :
    let M : ℕ := p ^ ((d - 2) / (p - 1) + 1)
    ∃ (c : (Fin r → ZMod M) → ℂ)
      (R : (Fin r → ZMod M) → (Fin n → ZMod p) → UnitAddCircle),
      (∀ α, ‖c α‖ ≤ 1) ∧
      (∀ α, IsNonclassicalPoly (d - 1) (R α)) ∧
      (∀ x, phase (P x) = ∑ α : Fin r → ZMod M, c α * phase (R α x)) := by
  intro M
  have : NeZero M := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have htor : ∀ (i : Fin r) (x : Fin n → ZMod p),
      ∃ a : ZMod M, ZMod.toAddCircle a = Q i x - Q i 0 := fun i x ↦
    nonclassicalPoly_sub_zero_mem_torsion (hQ i) x
  choose q hq using htor
  let F : (Fin r → ZMod M) → ℂ := fun z ↦
    phase (Γ (fun i ↦ Q i 0 + ZMod.toAddCircle (z i)))
  let c : (Fin r → ZMod M) → ℂ := fun α ↦
    ((M : ℂ) ^ r)⁻¹ *
      ∑ w : Fin r → ZMod M, F w * star (phase (ZMod.toAddCircle (α ⬝ᵥ w)))
  let R : (Fin r → ZMod M) → (Fin n → ZMod p) → UnitAddCircle := fun α x ↦
    ∑ i : Fin r, (α i).val • (Q i x - Q i 0)
  refine ⟨c, R, ?_, ?_, ?_⟩
  · intro α
    have hMpos : (0 : ℝ) < (M : ℝ) ^ r := by
      have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
      positivity
    calc
      ‖c α‖ = ((M : ℝ) ^ r)⁻¹ *
          ‖∑ w : Fin r → ZMod M, F w * star (phase (ZMod.toAddCircle (α ⬝ᵥ w)))‖ := by
        simp [c, norm_inv, norm_pow]
      _ ≤ ((M : ℝ) ^ r)⁻¹ *
          ∑ w : Fin r → ZMod M, ‖F w * star (phase (ZMod.toAddCircle (α ⬝ᵥ w)))‖ := by
        gcongr
        exact norm_sum_le _ _
      _ = ((M : ℝ) ^ r)⁻¹ * ((M : ℝ) ^ r) := by
        congr 1
        have h1 : ∀ w : Fin r → ZMod M,
            ‖F w * star (phase (ZMod.toAddCircle (α ⬝ᵥ w)))‖ = 1 := by
          intro w
          simp only [F, norm_mul, norm_star, norm_phase, mul_one]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
          Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
      _ = 1 := inv_mul_cancel₀ hMpos.ne'
  · intro α
    have hRfun : R α = ∑ i : Fin r, (α i).val • (Q i - fun _ ↦ Q i 0) := by
      ext x
      simp [R]
    rw [hRfun]
    refine isNonclassicalPoly_sum Finset.univ fun i _ ↦ ?_
    exact isNonclassicalPoly_nsmul (α i).val
      (isNonclassicalPoly_sub (hQ i) (isNonclassicalPoly_const (d - 1) (Q i 0)))
  · intro x
    have hFx : F (fun i ↦ q i x) = phase (P x) := by
      simp only [F]
      congr 1
      have harg : (fun i ↦ Q i 0 + ZMod.toAddCircle (q i x)) = fun i ↦ Q i x := by
        ext i
        rw [hq i x, add_sub_cancel]
      rw [harg, hΓ x]
    rw [← hFx, fourier_inversion_zmod F (fun i ↦ q i x)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 2
    rw [dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hq i x, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Proposition 3.10 (`prop:rank_implies_uniform`, Hatami–Hatami–Lovett Corollary 7.16):
if `d ≥ 2` and `rank_d(P) = r`, then there exists a nonclassical polynomial `Q` of degree at most
`d - 1` such that `|⟨e(P), e(Q)⟩| ≥ p^{-(1 + ⌈(d - 1) / (p - 1)⌉) r}`. -/
theorem polyRank_implies_correlation {d r : ℕ} (hd : 2 ≤ d)
    (P : (Fin n → ZMod p) → UnitAddCircle) (hr : polyRank d P = (r : ℕ∞)) :
    ∃ Q : (Fin n → ZMod p) → UnitAddCircle,
      IsNonclassicalPoly (d - 1) Q ∧
        (p : ℝ) ^ (-(((1 + ⌈((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊) * r : ℕ) : ℝ)) ≤
          ‖avgInner (phase ∘ P) (phase ∘ Q)‖ := by
  rcases exists_repr_of_polyRank_eq_coe hr with ⟨Q, Γ, hQ, hΓ⟩
  set M : ℕ := p ^ ((d - 2) / (p - 1) + 1)
  have : NeZero M := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rcases higher_order_fourier_expansion Q Γ hQ hΓ with ⟨c, R, hc_norm, hR_deg, hdecomp⟩
  have hinner_self : avgInner (phase ∘ P) (phase ∘ P) = 1 := by
    rw [avgInner_eq]
    have h1 : ∀ x : Fin n → ZMod p, (phase ∘ P) x * star ((phase ∘ P) x) = 1 := fun x ↦
      phase_mul_star_self (P x)
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
    have hp0 : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact inv_mul_cancel₀ hp0
  have hinner_expand : avgInner (phase ∘ P) (phase ∘ P) =
      ∑ α : Fin r → ZMod M, c α * avgInner (phase ∘ R α) (phase ∘ P) := by
    simp only [avgInner_eq, Function.comp_apply]
    have hsum : ∑ x : Fin n → ZMod p, phase (P x) * star (phase (P x)) =
        ∑ α : Fin r → ZMod M, c α *
          ∑ x : Fin n → ZMod p, phase (R α x) * star (phase (P x)) := by
      calc
        ∑ x : Fin n → ZMod p, phase (P x) * star (phase (P x))
          = ∑ x : Fin n → ZMod p,
              (∑ α : Fin r → ZMod M, c α * phase (R α x)) * star (phase (P x)) := by
            refine Finset.sum_congr rfl fun x _ ↦ by rw [hdecomp x]
        _ = ∑ x : Fin n → ZMod p,
              ∑ α : Fin r → ZMod M, c α * (phase (R α x) * star (phase (P x))) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ ↦ by ring
        _ = ∑ α : Fin r → ZMod M,
              ∑ x : Fin n → ZMod p, c α * (phase (R α x) * star (phase (P x))) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun α _ ↦ by rw [← Finset.mul_sum]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  have hsymm : ∀ α, ‖avgInner (phase ∘ R α) (phase ∘ P)‖ =
      ‖avgInner (phase ∘ P) (phase ∘ R α)‖ := by
    intro α
    have hconj : star (avgInner (phase ∘ R α) (phase ∘ P)) =
        avgInner (phase ∘ P) (phase ∘ R α) := by
      simp only [avgInner_eq, Function.comp_apply, RCLike.star_def, map_mul, map_inv₀, map_pow,
        Complex.conj_natCast, map_sum, Complex.conj_conj]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [← hconj, norm_star]
  have hsum_ge : (1 : ℝ) ≤ ∑ α : Fin r → ZMod M, ‖avgInner (phase ∘ P) (phase ∘ R α)‖ := by
    calc
      (1 : ℝ) = ‖avgInner (phase ∘ P) (phase ∘ P)‖ := by rw [hinner_self, norm_one]
      _ = ‖∑ α : Fin r → ZMod M, c α * avgInner (phase ∘ R α) (phase ∘ P)‖ := by
        rw [hinner_expand]
      _ ≤ ∑ α : Fin r → ZMod M, ‖c α * avgInner (phase ∘ R α) (phase ∘ P)‖ := norm_sum_le _ _
      _ ≤ ∑ α : Fin r → ZMod M, ‖avgInner (phase ∘ P) (phase ∘ R α)‖ := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [norm_mul, hsymm α]
        calc
          ‖c α‖ * ‖avgInner (phase ∘ P) (phase ∘ R α)‖
            ≤ 1 * ‖avgInner (phase ∘ P) (phase ∘ R α)‖ :=
              mul_le_mul_of_nonneg_right (hc_norm α) (norm_nonneg _)
          _ = ‖avgInner (phase ∘ P) (phase ∘ R α)‖ := one_mul _
  have hne : (Finset.univ : Finset (Fin r → ZMod M)).Nonempty :=
    ⟨0, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ
      (fun α ↦ ‖avgInner (phase ∘ P) (phase ∘ R α)‖) hne with ⟨α₀, _, hmax⟩
  refine ⟨R α₀, hR_deg α₀, ?_⟩
  have hcard : ((Finset.univ : Finset (Fin r → ZMod M)).card : ℝ) = (M : ℝ) ^ r := by
    simp [ZMod.card]
  have hMpos : (0 : ℝ) < (M : ℝ) ^ r := by
    have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    positivity
  have hle_max : ((M : ℝ) ^ r)⁻¹ ≤ ‖avgInner (phase ∘ P) (phase ∘ R α₀)‖ := by
    have hmul : (1 : ℝ) ≤ ((M : ℝ) ^ r) * ‖avgInner (phase ∘ P) (phase ∘ R α₀)‖ := by
      calc
        (1 : ℝ) ≤ ∑ α : Fin r → ZMod M, ‖avgInner (phase ∘ P) (phase ∘ R α)‖ := hsum_ge
        _ ≤ ∑ _α : Fin r → ZMod M, ‖avgInner (phase ∘ P) (phase ∘ R α₀)‖ :=
          Finset.sum_le_sum fun α _ ↦ hmax α (Finset.mem_univ α)
        _ = ((M : ℝ) ^ r) * ‖avgInner (phase ∘ P) (phase ∘ R α₀)‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
    exact (inv_le_iff_one_le_mul₀' hMpos).mpr hmul
  have hexp_le : ((d - 2) / (p - 1) + 1) * r ≤
      (1 + ⌈((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊) * r :=
    Nat.mul_le_mul_right r (depth_succ_le_one_add_ceil hd)
  have hpow_le : (M : ℝ) ^ r ≤
      (p : ℝ) ^ ((1 + ⌈((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊) * r) := by
    have hM_eq : (M : ℝ) ^ r = (p : ℝ) ^ (((d - 2) / (p - 1) + 1) * r) := by
      simp only [M, Nat.cast_pow, ← pow_mul]
    rw [hM_eq]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
    exact pow_le_pow_right₀ hp1 hexp_le
  have hrpow_eq :
      (p : ℝ) ^ (-(((1 + ⌈((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊) * r : ℕ) : ℝ)) =
        ((p : ℝ) ^ ((1 + ⌈((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊) * r))⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_natCast]
  rw [hrpow_eq]
  exact le_trans (inv_anti₀ hMpos hpow_le) hle_max

omit hp in
/-- Lemma 3.13 (`lemma:rank->frank`): for any `P : 𝔽_p^n → 𝕋` and `d`,
`rank_d(P) ≤ frank_d(e(P))`. -/
theorem polyRank_le_fourierRank {d : ℕ} (P : (Fin n → ZMod p) → UnitAddCircle) :
    polyRank d P ≤ fourierRank d (phase ∘ P) := by
  classical
  rw [fourierRank_eq_sInf]
  refine le_sInf ?_
  rintro e ⟨k, rfl, c, Q, hQ, hf⟩
  let Γ : (Fin k → UnitAddCircle) → UnitAddCircle := fun z ↦
    if h : ∃ t : UnitAddCircle, phase t = ∑ i, c i * phase (z i) then
      Classical.choose h
    else 0
  refine polyRank_le_of_repr Q Γ hQ fun x ↦ ?_
  have hex : ∃ t : UnitAddCircle, phase t = ∑ i, c i * phase (Q i x) :=
    ⟨P x, hf x⟩
  simp only [Γ, hex, ↓reduceDIte]
  exact phase_injective ((Classical.choose_spec hex).trans (hf x).symm)

/-- Classical analogue of Lemma 3.13 (Section 6): `rank'_d(P) ≤ frank'_d(e(P))`. -/
theorem classicalPolyRank_le_classicalFourierRank {d : ℕ}
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    classicalPolyRank d P ≤ classicalFourierRank d (phase ∘ P) := by
  classical
  rw [classicalFourierRank_eq_sInf]
  refine le_sInf ?_
  rintro e ⟨k, rfl, c, Q, hQ, hf⟩
  let Γ : (Fin k → UnitAddCircle) → UnitAddCircle := fun z ↦
    if h : ∃ t : UnitAddCircle, phase t = ∑ i, c i * phase (z i) then
      Classical.choose h
    else 0
  refine classicalPolyRank_le_of_repr Q Γ hQ fun x ↦ ?_
  have hex : ∃ t : UnitAddCircle, phase t = ∑ i, c i * phase (Q i x) :=
    ⟨P x, hf x⟩
  simp only [Γ, hex, ↓reduceDIte]
  exact phase_injective ((Classical.choose_spec hex).trans (hf x).symm)

/-- Lemma 3.14 (`lemma:frank->rank`): for `d ≥ 2` and `rank_d(P) = r`,
`frank_d(e(P)) ≤ p^{(1 + ⌈(d - 1) / (p - 1)⌉) r}`. -/
theorem fourierRank_le_pow_polyRank {d r : ℕ} (hd : 2 ≤ d)
    (P : (Fin n → ZMod p) → UnitAddCircle) (hr : polyRank d P = (r : ℕ∞)) :
    fourierRank d (phase ∘ P) ≤
      ((p ^ ((1 + ⌈((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊) * r) : ℕ) : ℕ∞) := by
  rcases exists_repr_of_polyRank_eq_coe hr with ⟨Q, Γ, hQ, hΓ⟩
  set M : ℕ := p ^ ((d - 2) / (p - 1) + 1)
  have : NeZero M := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rcases higher_order_fourier_expansion Q Γ hQ hΓ with ⟨c, R, _, hR_deg, hdecomp⟩
  let e : (Fin r → ZMod M) ≃ Fin (M ^ r) :=
    Fintype.equivFinOfCardEq (by simp [ZMod.card])
  have hle_Mr : fourierRank d (phase ∘ P) ≤ ((M ^ r : ℕ) : ℕ∞) := by
    refine fourierRank_le_of_repr (fun j ↦ c (e.symm j)) (fun j ↦ R (e.symm j))
      (fun j ↦ hR_deg (e.symm j)) fun x ↦ ?_
    simp only [Function.comp_apply, hdecomp x]
    exact Fintype.sum_equiv e _ _ (fun α ↦ by simp)
  refine le_trans hle_Mr ?_
  exact_mod_cast show M ^ r ≤ p ^ ((1 + ⌈((d - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊) * r) by
    rw [show M ^ r = p ^ (((d - 2) / (p - 1) + 1) * r) by simp only [M, ← pow_mul]]
    exact Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_right r (depth_succ_le_one_add_ceil hd))

end InverseAndFrankRank

/-! ### Restriction of a Nonclassical Polynomial to an Affine Subspace (Lemma 3.11) -/

section SubspaceRestriction

variable {p : ℕ} [hp : Fact p.Prime]

/-- Base codimension-1 coordinate case of Lemma 3.11: restricting from `𝔽_p^{m + 1}` to the
coordinate hyperplane `x_m = 0`. -/
private theorem restrict_poly_codim_one {m d r : ℕ} (hd : 2 ≤ d)
    {Q : (Fin (m + 1) → ZMod p) → UnitAddCircle}
    (hdeg : nonclassicalDegree Q = (d : ℕ∞)) (hr : rank Q = (r : ℕ∞))
    (hgt : p + 1 < r) :
    let Q' : (Fin m → ZMod p) → UnitAddCircle := fun y ↦ Q (Fin.snoc y 0)
    nonclassicalDegree Q' = (d : ℕ∞) ∧ ((r - p : ℕ) : ℕ∞) ≤ rank Q' := by
  intro Q'
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hQd : IsNonclassicalPoly d Q := nonclassicalDegree_le_iff.mp (le_of_eq hdeg)
  have hr_poly : polyRank d Q = (r : ℕ∞) := by rw [← rank_eq_polyRank hdeg, hr]
  let embed : (Fin m → ZMod p) →ₗ[ZMod p] (Fin (m + 1) → ZMod p) :=
    { toFun := fun y ↦ Fin.snoc y 0
      map_add' := fun y₁ y₂ ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c y ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
  let proj : (Fin (m + 1) → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := Fin.init
      map_add' := fun x₁ x₂ ↦ by ext j; simp [Fin.init]
      map_smul' := fun c x ↦ by ext j; simp [Fin.init] }
  let projEmbed : (Fin (m + 1) → ZMod p) →ₗ[ZMod p] (Fin (m + 1) → ZMod p) :=
    embed.comp proj
  have hQ'_deg_le : IsNonclassicalPoly d Q' := by
    have hcomp : Q' = Q ∘ embed.toAffineMap := rfl
    rw [hcomp]
    exact isNonclassicalPoly_comp_affine embed.toAffineMap hQd
  let Q'' : (Fin (m + 1) → ZMod p) → UnitAddCircle := fun x ↦ Q x - Q' (Fin.init x)
  have hQ''_deg : IsNonclassicalPoly d Q'' := by
    have hcomp : (fun x ↦ Q' (Fin.init x)) = Q' ∘ proj.toAffineMap := rfl
    exact isNonclassicalPoly_sub hQd
      (hcomp ▸ isNonclassicalPoly_comp_affine proj.toAffineMap hQ'_deg_le)
  let L : (Fin (m + 1) → ZMod p) → UnitAddCircle :=
    fun x ↦ ZMod.toAddCircle (x (Fin.last m))
  have hL_deg : IsNonclassicalPoly (d - 1) L := by
    refine isNonclassicalPoly_mono (by omega : 1 ≤ d - 1) ?_
    refine isClassicalPoly_imp_isNonclassicalPoly
      ((isClassicalPoly_iff 1 L).mpr ⟨MvPolynomial.X (Fin.last m), ?_, fun x ↦ by simp [L]⟩)
    simp [MvPolynomial.X]
  let R : Fin (p - 1) → (Fin (m + 1) → ZMod p) → UnitAddCircle := fun i x ↦
    addDeriv (Pi.single (Fin.last m) (((i.val + 1 : ℕ) : ZMod p))) Q'' (projEmbed x)
  have hR_deg : ∀ i : Fin (p - 1), IsNonclassicalPoly (d - 1) (R i) := by
    intro i
    have hderiv : IsNonclassicalPoly (d - 1)
        (addDeriv (Pi.single (Fin.last m) (((i.val + 1 : ℕ) : ZMod p))) Q'') := by
      have hd' : IsNonclassicalPoly ((d - 1) + 1) Q'' := by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      exact (isNonclassicalPoly_succ_iff (d - 1) Q'').mp hd' _
    have hcomp : R i =
        addDeriv (Pi.single (Fin.last m) (((i.val + 1 : ℕ) : ZMod p))) Q'' ∘
          projEmbed.toAffineMap := rfl
    rw [hcomp]
    exact isNonclassicalPoly_comp_affine projEmbed.toAffineMap hderiv
  have hQ''_projEmbed : ∀ x : Fin (m + 1) → ZMod p, Q'' (projEmbed x) = 0 := by
    intro x
    simp only [Q'', Q', projEmbed, LinearMap.comp_apply, embed, proj, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hinit : Fin.init (Fin.snoc (Fin.init x) (0 : ZMod p)) = Fin.init x := by
      ext j; simp [Fin.init]
    rw [hinit, sub_self]
  have hx_decomp : ∀ x : Fin (m + 1) → ZMod p,
      projEmbed x + Pi.single (Fin.last m) (x (Fin.last m)) = x := by
    intro x
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [projEmbed, embed, proj]
    · simp [projEmbed, embed, proj, Fin.init]
  let Γ₀ : UnitAddCircle → UnitAddCircle → (Fin (p - 1) → UnitAddCircle) → UnitAddCircle :=
    fun t q' rv ↦
      if h : ∃ a : ZMod p, ZMod.toAddCircle a = t then
        let a := Classical.choose h
        if ha : a = 0 then q'
        else q' + rv ⟨a.val - 1, by
          have hlt := ZMod.val_lt a
          have hpos : 0 < a.val := Nat.pos_of_ne_zero fun hv ↦
            ha (by rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero])
          omega⟩
      else 0
  have hΓ₀_eq : ∀ x : Fin (m + 1) → ZMod p,
      Γ₀ (L x) (Q' (Fin.init x)) (fun i ↦ R i x) = Q x := by
    intro x
    have hex : ∃ a : ZMod p, ZMod.toAddCircle a = L x := ⟨x (Fin.last m), rfl⟩
    simp only [Γ₀, hex, ↓reduceDIte]
    have ha_eq : Classical.choose hex = x (Fin.last m) :=
      ZMod.toAddCircle_injective p (Classical.choose_spec hex)
    split_ifs with ha0
    · have hxlast : x (Fin.last m) = 0 := ha_eq ▸ ha0
      have hx_eq : Fin.snoc (Fin.init x) (0 : ZMod p) = x := by
        simpa [projEmbed, embed, proj, hxlast] using hx_decomp x
      simp only [Q', hx_eq]
    · have hval_pos : 0 < (Classical.choose hex).val := Nat.pos_of_ne_zero fun hv ↦
        ha0 (by rw [← ZMod.natCast_zmod_val (Classical.choose hex), hv, Nat.cast_zero])
      have hcast : (((Classical.choose hex).val - 1 + 1 : ℕ) : ZMod p) = x (Fin.last m) := by
        rw [Nat.sub_add_cancel hval_pos, ZMod.natCast_zmod_val, ha_eq]
      simp only [R, addDeriv_apply, hcast, hx_decomp x, hQ''_projEmbed x, sub_zero, Q'']
      abel
  have hQ'_not_lt : ¬ IsNonclassicalPoly (d - 1) Q' := by
    intro hQ'_low
    have hQ'_init_low : IsNonclassicalPoly (d - 1) (fun x ↦ Q' (Fin.init x)) :=
      isNonclassicalPoly_comp_affine proj.toAffineMap hQ'_low
    let F : Fin (p + 1) → (Fin (m + 1) → ZMod p) → UnitAddCircle := fun i ↦
      if h0 : i.val = 0 then L
      else if h1 : i.val = 1 then (fun x ↦ Q' (Fin.init x))
      else R ⟨i.val - 2, by omega⟩
    have hF_deg : ∀ i, IsNonclassicalPoly (d - 1) (F i) := by
      intro i
      dsimp only [F]
      split_ifs
      · exact hL_deg
      · exact hQ'_init_low
      · exact hR_deg _
    let Γ : (Fin (p + 1) → UnitAddCircle) → UnitAddCircle := fun z ↦
      Γ₀ (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (fun i ↦ z ⟨i.val + 2, by omega⟩)
    have hΓ : ∀ x, Γ (fun i ↦ F i x) = Q x := by
      intro x
      have h0 : F ⟨0, by omega⟩ x = L x := by simp [F]
      have h1 : F ⟨1, by omega⟩ x = Q' (Fin.init x) := by simp [F]
      have hR' : (fun i : Fin (p - 1) ↦ F ⟨i.val + 2, by omega⟩ x) = fun i ↦ R i x := by
        ext i; simp [F]
      simpa only [Γ, h0, h1, hR'] using hΓ₀_eq x
    have hle : polyRank d Q ≤ ((p + 1 : ℕ) : ℕ∞) := polyRank_le_of_repr F Γ hF_deg hΓ
    rw [hr_poly] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  have hQ'_deg : nonclassicalDegree Q' = (d : ℕ∞) := by
    rw [nonclassicalDegree_eq_iff]
    refine ⟨hQ'_deg_le, fun k hk hQk ↦ hQ'_not_lt (isNonclassicalPoly_mono (by omega) hQk)⟩
  refine ⟨hQ'_deg, ?_⟩
  rw [rank_eq_polyRank hQ'_deg]
  rcases exists_polyRank_eq_coe hd Q' with ⟨s, hs⟩
  rw [hs]
  rcases exists_repr_of_polyRank_eq_coe hs with ⟨S, Γ', hS_deg, hΓ'⟩
  let F : Fin (p + s) → (Fin (m + 1) → ZMod p) → UnitAddCircle := fun i ↦
    if h0 : i.val = 0 then L
    else if h1 : i.val < p then R ⟨i.val - 1, by omega⟩
    else fun x ↦ S ⟨i.val - p, by omega⟩ (Fin.init x)
  have hF_deg : ∀ i, IsNonclassicalPoly (d - 1) (F i) := by
    intro i
    dsimp only [F]
    split_ifs
    · exact hL_deg
    · exact hR_deg _
    · exact isNonclassicalPoly_comp_affine proj.toAffineMap (hS_deg _)
  let Γ : (Fin (p + s) → UnitAddCircle) → UnitAddCircle := fun z ↦
    Γ₀ (z ⟨0, by omega⟩) (Γ' (fun j ↦ z ⟨p + j.val, by omega⟩))
      (fun i ↦ z ⟨i.val + 1, by omega⟩)
  have hΓ : ∀ x, Γ (fun i ↦ F i x) = Q x := by
    intro x
    have h0 : F ⟨0, by omega⟩ x = L x := by simp [F]
    have hR' : (fun i : Fin (p - 1) ↦ F ⟨i.val + 1, by omega⟩ x) = fun i ↦ R i x := by
      ext i
      have hi2 : i.val + 1 < p := by omega
      simp [F, hi2]
    have hS' : (fun j : Fin s ↦ F ⟨p + j.val, by omega⟩ x) = fun j ↦ S j (Fin.init x) := by
      ext j
      have hj2 : ¬ p + j.val < p := by omega
      simp [F, hp.out.ne_zero, hj2]
    simpa only [Γ, h0, hR', hS', hΓ' (Fin.init x)] using hΓ₀_eq x
  have hle : polyRank d Q ≤ ((p + s : ℕ) : ℕ∞) := polyRank_le_of_repr F Γ hF_deg hΓ
  rw [hr_poly] at hle
  have hle_nat : r ≤ p + s := Nat.cast_le.mp hle
  exact_mod_cast (by omega : r - p ≤ s)

/-- Lemma 3.11 (`lem:restrict_pol_subspace]`, Hatami–Hatami–Lovett Lemma 7.2):
let `P : 𝔽_p^n → 𝕋` be a nonclassical polynomial of degree `d ≥ 2` and rank `r`, and let
`A : 𝔽_p^m →ᵃ 𝔽_p^n` be an injective affine parametrization of a codimension-`k` affine subspace
(`m + k = n`). If `r > p k + 1`, then `P ∘ A` still has degree `d` and `rank(P ∘ A) ≥ r - p k`. -/
theorem restrict_poly_subspace {n m k d r : ℕ} (hmk : m + k = n) (hd : 2 ≤ d)
    {P : (Fin n → ZMod p) → UnitAddCircle}
    (hdeg : nonclassicalDegree P = (d : ℕ∞)) (hr : rank P = (r : ℕ∞))
    (A : (Fin m → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p))
    (hA_inj : Function.Injective A)
    (hgt : p * k + 1 < r) :
    nonclassicalDegree (P ∘ A) = (d : ℕ∞) ∧ ((r - p * k : ℕ) : ℕ∞) ≤ rank (P ∘ A) := by
  induction k generalizing m with
  | zero =>
    have hmn : m = n := by omega
    have hbij : Function.Bijective A := by
      refine (Fintype.bijective_iff_injective_and_card A).mpr ⟨hA_inj, ?_⟩
      simp [hmn]
    let e : (Fin m → ZMod p) ≃ᵃ[ZMod p] (Fin n → ZMod p) :=
      AffineEquiv.ofBijective hbij
    have hcomp : P ∘ A = P ∘ e := rfl
    rw [hcomp, nonclassicalDegree_comp_affineEquiv_general e P, rank_comp_affineEquiv e hdeg,
      hdeg, hr]
    simp
  | succ k ih =>
    have hlin_inj : Function.Injective A.linear := by
      intro u v huv
      have h0 : A (0 + u) = A (0 + v) := by
        have h1 : A (0 + u) = A 0 + A.linear u := by
          simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : Fin m → ZMod p) u
        have h2 : A (0 + v) = A 0 + A.linear v := by
          simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : Fin m → ZMod p) v
        rw [h1, h2, huv]
      simpa using hA_inj h0
    have hrange_ne_top : LinearMap.range A.linear ≠ ⊤ := by
      intro htop
      have hfr : Module.finrank (ZMod p) (LinearMap.range A.linear) =
          Module.finrank (ZMod p) (Fin m → ZMod p) :=
        LinearEquiv.finrank_eq (LinearEquiv.ofInjective A.linear hlin_inj).symm
      rw [htop, finrank_top] at hfr
      simp only [Module.finrank_pi, Fintype.card_fin] at hfr
      omega
    have hex_v : ∃ v : Fin n → ZMod p, v ∉ LinearMap.range A.linear := by
      by_contra hall
      push Not at hall
      exact hrange_ne_top (eq_top_iff.mpr fun v _ ↦ hall v)
    rcases hex_v with ⟨v, hv⟩
    let Lext : (Fin (m + 1) → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
      { toFun := fun y ↦ A.linear (Fin.init y) + (y (Fin.last m)) • v
        map_add' := fun y₁ y₂ ↦ by
          have hinit : Fin.init (y₁ + y₂) = Fin.init y₁ + Fin.init y₂ := by
            ext j; simp [Fin.init]
          rw [hinit, map_add, Pi.add_apply, add_smul]
          abel
        map_smul' := fun c y ↦ by
          have hinit : Fin.init (c • y) = c • Fin.init y := by
            ext j; simp [Fin.init]
          rw [hinit, map_smul, Pi.smul_apply, smul_add, smul_smul]
          rfl }
    let B : (Fin (m + 1) → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p) :=
      { toFun := fun y ↦ A (Fin.init y) + (y (Fin.last m)) • v
        linear := Lext
        map_vadd' := fun y w ↦ by
          change A (Fin.init (w + y)) + (w (Fin.last m) + y (Fin.last m)) • v =
            (A.linear (Fin.init w) + w (Fin.last m) • v) +
              (A (Fin.init y) + y (Fin.last m) • v)
          have hinit : Fin.init (w + y) = Fin.init w + Fin.init y := by
            ext j; simp [Fin.init]
          have hA : A (Fin.init w + Fin.init y) = A.linear (Fin.init w) + A (Fin.init y) := by
            simpa [vadd_eq_add] using A.map_vadd (Fin.init y) (Fin.init w)
          rw [hinit, hA, add_smul]
          abel }
    have hB_inj : Function.Injective B := by
      intro y₁ y₂ h12
      have hdiff : Lext (y₁ - y₂) = 0 := by
        have h1 : B (y₂ + (y₁ - y₂)) = B y₂ + Lext (y₁ - y₂) := by
          simpa [vadd_eq_add, add_comm] using B.map_vadd y₂ (y₁ - y₂)
        rw [add_sub_cancel, h12] at h1
        exact add_left_cancel (a := B y₂) (by simpa using h1.symm)
      have hcoeff : (y₁ - y₂) (Fin.last m) = 0 := by
        by_contra hc
        have hv_mem : v ∈ LinearMap.range A.linear := by
          refine ⟨-((y₁ - y₂) (Fin.last m))⁻¹ • Fin.init (y₁ - y₂), ?_⟩
          rw [map_smul, neg_smul]
          have h1 : ((y₁ - y₂) (Fin.last m)) • v = -A.linear (Fin.init (y₁ - y₂)) :=
            eq_neg_of_add_eq_zero_right hdiff
          calc
            -(((y₁ - y₂) (Fin.last m))⁻¹ • A.linear (Fin.init (y₁ - y₂)))
              = ((y₁ - y₂) (Fin.last m))⁻¹ • (-A.linear (Fin.init (y₁ - y₂))) := by
                  rw [smul_neg]
            _ = ((y₁ - y₂) (Fin.last m))⁻¹ • (((y₁ - y₂) (Fin.last m)) • v) := by rw [← h1]
            _ = v := inv_smul_smul₀ hc v
        exact hv hv_mem
      have hinit0 : Fin.init (y₁ - y₂) = 0 := by
        apply hlin_inj
        simpa [Lext, hcoeff] using hdiff
      apply sub_eq_zero.mp
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact hcoeff
      · exact congrFun hinit0 j
    have hgt_k : p * k + 1 < r := by
      have : p * (k + 1) = p * k + p := by ring
      have hp_pos := hp.out.pos
      omega
    rcases ih (m := m + 1) (by omega) B hB_inj hgt_k with ⟨hB_deg, hB_rank⟩
    rcases exists_polyRank_eq_coe hd (P ∘ B) with ⟨r₁, hr₁⟩
    have hr₁_rank : rank (P ∘ B) = (r₁ : ℕ∞) := by rw [rank_eq_polyRank hB_deg, hr₁]
    rw [hr₁_rank] at hB_rank
    have hr₁_ge : r - p * k ≤ r₁ := Nat.cast_le.mp hB_rank
    have hr₁_gt : p + 1 < r₁ := by
      have : p * (k + 1) = p * k + p := by ring
      omega
    have hPA_eq : P ∘ A = fun y : Fin m → ZMod p ↦ (P ∘ B) (Fin.snoc y 0) := by
      ext y
      have hinit : Fin.init (Fin.snoc (α := fun _ ↦ ZMod p) y (0 : ZMod p)) = y := by
        ext j; simp [Fin.init]
      simp [B, hinit]
    rw [hPA_eq]
    rcases restrict_poly_codim_one hd hB_deg hr₁_rank hr₁_gt with ⟨hdeg', hrank'⟩
    refine ⟨hdeg', le_trans ?_ hrank'⟩
    have hsub : r - p * (k + 1) ≤ r₁ - p := by
      have : p * (k + 1) = p * k + p := by ring
      omega
    exact_mod_cast hsub

end SubspaceRestriction

/-! ### Section 6: Generalized Williams Theorem via Chevalley–Warning -/

section WilliamsTheorem

/-- Generalized Williams theorem (Section 6, `rank'` lower bound):
for `d ≥ 3` (in fact `d ≥ 2`), `n ≤ (d - 1) * rank'_d(NOR)`. -/
theorem williams_nor_classicalPolyRank_mul {n d r : ℕ}
    (hr : classicalPolyRank d (norPoly n) = (r : ℕ∞)) :
    n ≤ r * (d - 1) := by
  rw [classicalPolyRank_eq_sInf] at hr
  set S : Set ℕ∞ := { e : ℕ∞ | ∃ k : ℕ, e = k ∧
    ∃ (Q : Fin k → (Fin n → ZMod 2) → UnitAddCircle)
      (Γ : (Fin k → UnitAddCircle) → UnitAddCircle),
      (∀ i, IsClassicalPoly (d - 1) (Q i)) ∧ ∀ x, Γ (fun i ↦ Q i x) = norPoly n x }
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, sInf_empty] at hr
    exact absurd hr (by simp)
  have hmem : sInf S ∈ S := csInf_mem hne
  rw [hr] at hmem
  rcases hmem with ⟨k, hk, Q, Γ, hQ, hΓ⟩
  have hkr : r = k := Nat.cast_injective hk
  subst hkr
  by_contra hlt
  push Not at hlt
  have hQ' : ∀ i, ∃ f : MvPolynomial (Fin n) (ZMod 2),
      f.totalDegree ≤ d - 1 ∧ ∀ x, Q i x = ZMod.toAddCircle (MvPolynomial.eval x f) :=
    fun i ↦ (isClassicalPoly_iff (d - 1) (Q i)).mp (hQ i)
  choose f hf_deg hf_eq using hQ'
  let g : Fin r → MvPolynomial (Fin n) (ZMod 2) :=
    fun i ↦ f i - MvPolynomial.C (MvPolynomial.eval 0 (f i))
  have hg_deg : ∀ i, (g i).totalDegree ≤ d - 1 := by
    intro i
    refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
    rw [MvPolynomial.totalDegree_C]
    exact max_le (hf_deg i) (Nat.zero_le _)
  have hg_sum : (∑ i : Fin r, (g i).totalDegree) < Fintype.card (Fin n) := by
    calc
      ∑ i : Fin r, (g i).totalDegree ≤ ∑ _i : Fin r, (d - 1) :=
        Finset.sum_le_sum fun i _ ↦ hg_deg i
      _ = r * (d - 1) := by simp
      _ < n := hlt
      _ = Fintype.card (Fin n) := by simp
  have hdvd : 2 ∣ Fintype.card
      { x : Fin n → ZMod 2 // ∀ i : Fin r, MvPolynomial.eval x (g i) = 0 } := by
    convert char_dvd_card_solutions_of_fintype_sum_lt 2 hg_sum
  have h0_sol : ∀ i : Fin r, MvPolynomial.eval (0 : Fin n → ZMod 2) (g i) = 0 := by
    intro i; simp [g]
  have hcard_pos :
      0 < Fintype.card { x : Fin n → ZMod 2 // ∀ i : Fin r, MvPolynomial.eval x (g i) = 0 } :=
    Fintype.card_pos_iff.mpr ⟨⟨0, h0_sol⟩⟩
  have hcard_gt_one :
      1 < Fintype.card { x : Fin n → ZMod 2 // ∀ i : Fin r, MvPolynomial.eval x (g i) = 0 } := by
    rcases hdvd with ⟨m, hm⟩
    omega
  rcases Fintype.one_lt_card_iff.mp hcard_gt_one with ⟨a, b, hab⟩
  have hex_nz : ∃ x : Fin n → ZMod 2, x ≠ 0 ∧ ∀ i : Fin r, MvPolynomial.eval x (g i) = 0 := by
    by_cases ha : a.1 = 0
    · refine ⟨b.1, fun hb ↦ hab (Subtype.ext (ha.trans hb.symm)), b.2⟩
    · exact ⟨a.1, ha, a.2⟩
  rcases hex_nz with ⟨x, hx0, hgx⟩
  have hQx : (fun i : Fin r ↦ Q i x) = fun i : Fin r ↦ Q i 0 := by
    ext i
    rw [hf_eq i x, hf_eq i 0]
    congr 1
    have hi := hgx i
    simp only [g, map_sub, MvPolynomial.eval_C, sub_eq_zero] at hi
    exact hi
  have hnor_eq : norPoly n x = norPoly n 0 := by
    rw [← hΓ x, ← hΓ 0, hQx]
  have hnor_0 : norPoly n 0 = ZMod.toAddCircle (1 : ZMod 2) := by
    rw [norPoly_eq_toAddCircle]
    simp
  have hnor_x : norPoly n x = ZMod.toAddCircle (0 : ZMod 2) := by
    rw [norPoly_eq_toAddCircle]
    have hex_j : ∃ j : Fin n, x j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx0 (funext hall)
    rcases hex_j with ⟨j, hj⟩
    have h1x : 1 + x j = 0 := by
      generalize hv : x j = v at hj
      fin_cases v
      · exact absurd rfl hj
      · decide
    congr 1
    exact Finset.prod_eq_zero (Finset.mem_univ j) h1x
  rw [hnor_x, hnor_0] at hnor_eq
  exact absurd (ZMod.toAddCircle_injective 2 hnor_eq) (by decide)

/-- Generalized Williams theorem (Section 6): for `d ≥ 3`,
`rank'_d(NOR) ≥ n / (d - 1)` (and `rank'_d(NOR)` is finite). -/
theorem williams_nor_classicalPolyRank {n d : ℕ} (hd : 3 ≤ d) :
    classicalPolyRank d (norPoly n) ≠ ⊤ ∧
      (n : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ ((classicalPolyRank d (norPoly n)).toNat : ℝ) := by
  have hne : classicalPolyRank d (norPoly n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (classicalPolyRank_le_n (by omega) (norPoly n))
  refine ⟨hne, ?_⟩
  have hcoe : classicalPolyRank d (norPoly n) = ((classicalPolyRank d (norPoly n)).toNat : ℕ∞) :=
    (ENat.natCast_toNat hne).symm
  have hmul : n ≤ (classicalPolyRank d (norPoly n)).toNat * (d - 1) :=
    williams_nor_classicalPolyRank_mul hcoe
  have hd_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hd_pos]
  exact_mod_cast hmul

/-- Generalized Williams theorem (Section 6, Theorem): for `d ≥ 3`,
`frank'_d(e(NOR)) ≥ n / (d - 1)` (and `frank'_d(e(NOR))` is finite). -/
theorem williams_nor_classicalFourierRank {n d : ℕ} (hd : 3 ≤ d) :
    classicalFourierRank d (phase ∘ norPoly n) ≠ ⊤ ∧
      (n : ℝ) / ((d - 1 : ℕ) : ℝ) ≤
        ((classicalFourierRank d (phase ∘ norPoly n)).toNat : ℝ) := by
  have hne : classicalFourierRank d (phase ∘ norPoly n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (2 ^ n))
      (classicalFourierRank_le_pow (by omega) (phase ∘ norPoly n))
  refine ⟨hne, ?_⟩
  rcases williams_nor_classicalPolyRank (n := n) hd with ⟨hne_p, hle_p⟩
  have hle_rank : classicalPolyRank d (norPoly n) ≤ classicalFourierRank d (phase ∘ norPoly n) :=
    classicalPolyRank_le_classicalFourierRank (norPoly n)
  have htoNat : (classicalPolyRank d (norPoly n)).toNat ≤
      (classicalFourierRank d (phase ∘ norPoly n)).toNat :=
    ENat.toNat_le_toNat hle_rank hne
  exact le_trans hle_p (Nat.cast_le.mpr htoNat)

/-- Section 6 corollary for the Boolean AND function: `frank'_d(e(AND)) ≥ n / (d - 1)`
for `d ≥ 3`, deduced from NOR by the affine basis shift `x ↦ x + 1`. -/
theorem williams_and_classicalFourierRank {n d : ℕ} (hd : 3 ≤ d) :
    classicalFourierRank d (phase ∘ andPoly n) ≠ ⊤ ∧
      (n : ℝ) / ((d - 1 : ℕ) : ℝ) ≤
        ((classicalFourierRank d (phase ∘ andPoly n)).toNat : ℝ) := by
  have hne : classicalFourierRank d (phase ∘ andPoly n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (2 ^ n))
      (classicalFourierRank_le_pow (by omega) (phase ∘ andPoly n))
  refine ⟨hne, ?_⟩
  have hshift_eq : classicalFourierRank d (phase ∘ norPoly n) ≤
      classicalFourierRank d (phase ∘ andPoly n) := by
    rw [classicalFourierRank_eq_sInf (f := phase ∘ andPoly n)]
    refine le_sInf ?_
    rintro e ⟨k, rfl, c, Q, hQ, hf⟩
    let Q' : Fin k → (Fin n → ZMod 2) → UnitAddCircle := fun i x ↦ Q i (fun j ↦ 1 + x j)
    have hQ' : ∀ i, IsClassicalPoly (d - 1) (Q' i) := by
      intro i
      rcases (isClassicalPoly_iff (d - 1) (Q i)).mp (hQ i) with ⟨f, hf_deg, hf_eq⟩
      let g : MvPolynomial (Fin n) (ZMod 2) :=
        MvPolynomial.aeval (fun j ↦ MvPolynomial.C (1 : ZMod 2) + MvPolynomial.X j) f
      refine (isClassicalPoly_iff (d - 1) (Q' i)).mpr ⟨g, ?_, fun x ↦ ?_⟩
      · have hdeg_aeval : g.totalDegree ≤ f.totalDegree := by
          dsimp only [g]
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
          refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
          refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
          have hlin : ∀ j : Fin n,
              ((MvPolynomial.C (1 : ZMod 2) + MvPolynomial.X j :
                MvPolynomial (Fin n) (ZMod 2)) ^ s j).totalDegree ≤ s j := by
            intro j
            refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
            have h1 : (MvPolynomial.C (1 : ZMod 2) + MvPolynomial.X j :
                MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := by
              refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
              rw [MvPolynomial.totalDegree_C]
              have hX : (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := by
                simp [MvPolynomial.X]
              omega
            exact le_trans (Nat.mul_le_mul_left _ h1) (by omega)
          refine le_trans (Finset.sum_le_sum fun j _ ↦ hlin j) ?_
          rw [← Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)]
          exact Finset.le_sup (f := fun t : Fin n →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
        exact le_trans hdeg_aeval hf_deg
      · simp only [Q', hf_eq]
        congr 1
        dsimp only [g]
        clear hf_deg hf_eq g
        induction f using MvPolynomial.induction_on with
        | C a => simp
        | add a b iha ihb => simp [iha, ihb]
        | mul_X a j iha => simp [iha]
    refine classicalFourierRank_le_of_repr c Q' hQ' fun x ↦ ?_
    have hnor : norPoly n x = andPoly n (fun j ↦ 1 + x j) := by
      rw [norPoly_eq_toAddCircle, andPoly_eq_toAddCircle]
    simp only [Function.comp_apply, hnor]
    exact hf (fun j ↦ 1 + x j)
  rcases williams_nor_classicalFourierRank (n := n) hd with ⟨_, hnor_le⟩
  have htoNat : (classicalFourierRank d (phase ∘ norPoly n)).toNat ≤
      (classicalFourierRank d (phase ∘ andPoly n)).toNat :=
    ENat.toNat_le_toNat hshift_eq hne
  exact le_trans hnor_le (Nat.cast_le.mpr htoNat)

end WilliamsTheorem

end Papers.arxiv_2107_10551

end
