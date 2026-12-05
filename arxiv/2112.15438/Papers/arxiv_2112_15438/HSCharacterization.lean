module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups",
   arXiv:2112.15438, https://arxiv.org/abs/2112.15438, DOI:
   https://doi.org/10.1016/j.laa.2022.03.008. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15438.Sufficiency

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Characterization of HS-Integral Oriented and Mixed Abelian Cayley Graphs

Formalizes Section 4 (and the Section 2 `ℤ₁₂` separation witness) of Monu Kadyan and Bikash
Bhattacharjya, *HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups*
(`arXiv:2112.15438`, `main.tex` L224, L393–712), under standard Lean axioms.

## Main declarations

- **Section 2 separation witness (L224)**:
  `sameCyclicSubgroup_five_seven_and_not_orientedCyclicRel_zmod12`.
- **Fourier character matrix and oriented class vectors (L395–400)**: `fourierMatrix`,
  `fourierMatrix_mul_conjTranspose`, `conjTranspose_mul_fourierMatrix`, `orientedClassVec`,
  `fourierMatrix_mulVec_orientedClassVec`,
  `fourierMatrix_mulVec_orientedClassVec_mem_range_intCast`.
- **Necessary coordinate condition and oriented HS-integrality (`\label{Ori4Nec}`,
  `\label{neccori}`, `\label{ex1}`)**:
  `eq_of_fourierMatrix_mulVec_mem_range_ratCast`,
  `isHSIntegral_addCayley_iff_mem_orientedEisensteinAlgebra_of_disjoint`,
  `orientedCayley_zmod_three_sq_ex1`.
- **Imaginary `i t √3` sum criteria and mixed HS-integrality (`\label{CharaNewIntegSum}`,
  `\label{Sqrt3NecessIntSum}`, `\label{SeperatIntegMixedGraph}`, `\label{CharaHSintMixed}`,
  `\label{ex2}`)**:
  `mem_orientedEisensteinAlgebra_of_forall_sum_mul_sqrt_three_int`,
  `forall_sum_union_neg_mem_range_intCast_of_sum_mul_sqrt_three_int`,
  `isHSIntegral_addCayley_iff_sdiff_and_skewPart`,
  `isHSIntegral_addCayley_iff_simple_and_skewPart`,
  `isHSIntegral_addCayley_iff_mem_algebras`,
  `mixedCayley_zmod_three_sq_ex2`.

## Source correspondence

- `main.tex` (`arXiv:2112.15438`): `ℤ₁₂` separation example (L224),
  definitions of `E` and `v_{⟨⟨x⟩⟩}` (L395–400), `\label{Ori4Nec}` (L403),
  `\label{neccori}` (L435), `\label{ex1}` (L454), `\label{CharaNewIntegSum}` (L665),
  `\label{Sqrt3NecessIntSum}` (L677), `\label{SeperatIntegMixedGraph}` (L685),
  `\label{CharaHSintMixed}` (L700), and `\label{ex2}` (L709). Note that
  `\label{SeperatIntegMixedGraph}` and `\label{CharaHSintMixed}` hold unconditionally on
  `Digraph.addCayley Γ S` without restricting `(0 : Γ) ∉ S`.
-/

public section

namespace Papers.arxiv_2112_15438

open scoped BigOperators Matrix Polynomial Pointwise

private lemma omegaSix_mul_omegaThree_pow (k : ℕ) :
    Complex.omegaSix * Complex.omegaThree ^ (k % 3) +
      Complex.omegaSix ^ 5 * Complex.omegaThree ^ ((2 * k) % 3) =
      if k % 3 = 1 then (-2 : ℂ) else (1 : ℂ) := by
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk3 with h | h | h
  · have h2 : (2 * k) % 3 = 0 := by omega
    rw [h, h2, pow_zero, mul_one, mul_one, Complex.omegaSix_pow_five,
      Complex.omegaSix_add_star]
    norm_num
  · have h2 : (2 * k) % 3 = 2 := by omega
    rw [h, h2, pow_one, ← Complex.omegaSix_sq]
    simp only [↓reduceIte]
    calc Complex.omegaSix * Complex.omegaSix ^ 2 +
          Complex.omegaSix ^ 5 * (Complex.omegaSix ^ 2) ^ 2
        = Complex.omegaSix ^ 3 + Complex.omegaSix ^ 6 * Complex.omegaSix ^ 3 := by ring
      _ = -2 := by rw [Complex.omegaSix_pow_six, Complex.omegaSix_pow_three]; norm_num
  · have h2 : (2 * k) % 3 = 1 := by omega
    rw [h, h2, pow_one, ← Complex.omegaSix_sq]
    have hne : (2 : ℕ) ≠ 1 := by decide
    simp only [hne, ↓reduceIte]
    calc Complex.omegaSix * (Complex.omegaSix ^ 2) ^ 2 +
          Complex.omegaSix ^ 5 * Complex.omegaSix ^ 2
        = Complex.omegaSix ^ 5 + Complex.omegaSix ^ 6 * Complex.omegaSix := by ring
      _ = 1 := by
        rw [Complex.omegaSix_pow_five, Complex.omegaSix_pow_six, one_mul, add_comm,
          Complex.omegaSix_add_star]

section OpenAddCommGroup_1
open AddCommGroup

/-! ### 0. Concrete Separation Witness for `~` vs `≈` in `ZMod 12` -/

/-- In `ZMod 12`, both `5` and `7` lie in `gammaThree (ZMod 12)` and satisfy
`sameCyclicSubgroup 5 7`, yet `¬ orientedCyclicRel 5 7`. -/
theorem sameCyclicSubgroup_five_seven_and_not_orientedCyclicRel_zmod12 :
    (5 : ZMod 12) ∈ gammaThree (ZMod 12) ∧
    (7 : ZMod 12) ∈ gammaThree (ZMod 12) ∧
    sameCyclicSubgroup (5 : ZMod 12) (7 : ZMod 12) ∧
    ¬ orientedCyclicRel (5 : ZMod 12) (7 : ZMod 12) := by
  have hord5 : addOrderOf (5 : ZMod 12) = 12 := by
    rw [addOrderOf_eq_iff (by decide : 0 < 12)]
    exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩
  have hord7 : addOrderOf (7 : ZMod 12) = 12 := by
    rw [addOrderOf_eq_iff (by decide : 0 < 12)]
    exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩
  have h5_mem : (5 : ZMod 12) ∈ gammaThree (ZMod 12) := by rw [mem_gammaThree, hord5]; decide
  have h7_mem : (7 : ZMod 12) ∈ gammaThree (ZMod 12) := by rw [mem_gammaThree, hord7]; decide
  have h7_eq_neg : (7 : ZMod 12) = -(5 : ZMod 12) := by decide
  have hsame : sameCyclicSubgroup (5 : ZMod 12) (7 : ZMod 12) := by
    rw [sameCyclicSubgroup_def, h7_eq_neg, AddSubgroup.zmultiples_neg]
  have hnrel : ¬ orientedCyclicRel (5 : ZMod 12) (7 : ZMod 12) := by
    intro hrel
    have h7_neg : (7 : ZMod 12) ∈ orientedCyclicClass (-(5 : ZMod 12)) := by
      rw [h7_eq_neg]
      exact self_mem_orientedCyclicClass (neg_mem_gammaThree_iff.mpr h5_mem)
    exact Set.disjoint_left.mp (disjoint_orientedCyclicClass_neg (5 : ZMod 12))
      (mem_orientedCyclicClass.mpr hrel) h7_neg
  exact ⟨h5_mem, h7_mem, hsame, hnrel⟩

/-! ### 1. Fourier Matrix `E` and Oriented Class Vectors `v_{⟨⟨x⟩⟩}` -/

section FourierMatrix

/-- The character Fourier matrix `E_{x,y} = ψ_x(y)` of a finite abelian group `Γ`. -/
noncomputable def fourierMatrix (Γ : Type*) [AddCommGroup Γ] [Finite Γ] : Matrix Γ Γ ℂ :=
  Matrix.of fun x y ↦ symmIsoAddChar Γ x y

/-- Definitional expansion of `fourierMatrix`. -/
lemma fourierMatrix_def (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    fourierMatrix Γ = Matrix.of fun x y ↦ symmIsoAddChar Γ x y := by rfl

/-- Entry evaluation of `fourierMatrix`. -/
@[simp, grind =] theorem fourierMatrix_apply {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (x y : Γ) : fourierMatrix Γ x y = symmIsoAddChar Γ x y := by rfl

/-- Orthogonality relation `E * Eᴴ = n • 1` for `fourierMatrix`. -/
theorem fourierMatrix_mul_conjTranspose (Γ : Type*) [AddCommGroup Γ] [Fintype Γ]
    [DecidableEq Γ] : fourierMatrix Γ * (fourierMatrix Γ)ᴴ = (Fintype.card Γ : ℂ) • 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix_apply,
    ← symmIsoAddChar_neg_right]
  have hterm : ∀ z : Γ, symmIsoAddChar Γ x z * symmIsoAddChar Γ y (-z) =
      symmIsoAddChar Γ z (x - y) := fun z ↦ by
    rw [symmIsoAddChar_neg_right, ← symmIsoAddChar_neg_left,
      ← symmIsoAddChar_apply_comm z x, ← symmIsoAddChar_apply_comm z (-y),
      ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  have hsum : (∑ z : Γ, symmIsoAddChar Γ z (x - y)) = ∑ ψ : AddChar Γ ℂ, ψ (x - y) :=
    Fintype.sum_equiv (symmIsoAddChar Γ).toEquiv (fun z ↦ symmIsoAddChar Γ z (x - y))
      (fun ψ : AddChar Γ ℂ ↦ ψ (x - y)) fun _ ↦ rfl
  rw [Finset.sum_congr rfl (fun z _ ↦ hterm z), hsum, AddChar.sum_apply_eq_ite (x - y)]
  simp only [sub_eq_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Conjugate orthogonality relation `Eᴴ * E = n • 1` for `fourierMatrix`. -/
theorem conjTranspose_mul_fourierMatrix (Γ : Type*) [AddCommGroup Γ] [Fintype Γ]
    [DecidableEq Γ] : (fourierMatrix Γ)ᴴ * fourierMatrix Γ = (Fintype.card Γ : ℂ) • 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix_apply,
    ← symmIsoAddChar_neg_right]
  have hterm : ∀ z : Γ, symmIsoAddChar Γ z (-x) * symmIsoAddChar Γ z y =
      symmIsoAddChar Γ z (y - x) := fun z ↦ by
    rw [← AddChar.map_add_eq_mul, sub_eq_neg_add]
  have hsum : (∑ z : Γ, symmIsoAddChar Γ z (y - x)) = ∑ ψ : AddChar Γ ℂ, ψ (y - x) :=
    Fintype.sum_equiv (symmIsoAddChar Γ).toEquiv (fun z ↦ symmIsoAddChar Γ z (y - x))
      (fun ψ : AddChar Γ ℂ ↦ ψ (y - x)) fun _ ↦ rfl
  rw [Finset.sum_congr rfl (fun z _ ↦ hterm z), hsum, AddChar.sum_apply_eq_ite (y - x)]
  simp only [sub_eq_zero, eq_comm, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma fourierMatrix_mulVec_skewVec {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {S : Set Γ} [Fintype S] (hS : Disjoint S (-S)) (c₁ c₂ : ℂ) (v : Γ → ℂ)
    (hv₁ : ∀ a ∈ S, v a = c₁) (hv₂ : ∀ a, -a ∈ S → v a = c₂)
    (hv₀ : ∀ a, a ∉ S → -a ∉ S → v a = 0) (α : Γ) :
    (fourierMatrix Γ *ᵥ v) α =
      ∑ s ∈ S.toFinset, (c₁ * symmIsoAddChar Γ α s + c₂ * symmIsoAddChar Γ α (-s)) := by
  classical
  have hite : ∀ a : Γ, fourierMatrix Γ α a * v a =
      (if a ∈ S then c₁ * symmIsoAddChar Γ α a else 0) +
        (if -a ∈ S then c₂ * symmIsoAddChar Γ α a else 0) := by
    intro a
    rw [fourierMatrix_apply]
    by_cases ha : a ∈ S <;> by_cases hna : -a ∈ S
    · exact False.elim (Set.disjoint_left.mp hS ha (by simpa using hna))
    · simp [hv₁ a ha, ha, hna, mul_comm]
    · simp [hv₂ a hna, ha, hna, mul_comm]
    · simp [hv₀ a ha hna, ha, hna]
  have hfilt : Finset.univ.filter (fun a : Γ ↦ a ∈ S) = S.toFinset := by ext s; simp
  calc (fourierMatrix Γ *ᵥ v) α
      = ∑ a : Γ, fourierMatrix Γ α a * v a := by rfl
    _ = (∑ a : Γ, if a ∈ S then c₁ * symmIsoAddChar Γ α a else 0) +
        ∑ a : Γ, if -a ∈ S then c₂ * symmIsoAddChar Γ α a else 0 := by
        simp_rw [hite, Finset.sum_add_distrib]
    _ = (∑ s ∈ S.toFinset, c₁ * symmIsoAddChar Γ α s) +
        ∑ s ∈ S.toFinset, c₂ * symmIsoAddChar Γ α (-s) := by
        congr 1
        · rw [← Finset.sum_filter, hfilt]
        · rw [← Equiv.sum_comp (Equiv.neg Γ)]
          simp only [Equiv.neg_apply, neg_neg]
          rw [← Finset.sum_filter, hfilt]
    _ = ∑ s ∈ S.toFinset, (c₁ * symmIsoAddChar Γ α s + c₂ * symmIsoAddChar Γ α (-s)) := by
        rw [← Finset.sum_add_distrib]

/-- The oriented class indicator vector `v_{⟨⟨x⟩⟩} : Γ → ℂ` taking value `ω₆` on `⟨⟨x⟩⟩`,
`ω₆^5` on `⟨⟨-x⟩⟩`, and `0` elsewhere. -/
noncomputable def orientedClassVec {Γ : Type*} [AddCommGroup Γ] (x a : Γ) : ℂ := by
  classical
  exact if a ∈ orientedCyclicClass x then Complex.omegaSix
    else if a ∈ orientedCyclicClass (-x) then Complex.omegaSix ^ 5
    else 0

/-- Definitional expansion of `orientedClassVec`. -/
lemma orientedClassVec_def {Γ : Type*} [AddCommGroup Γ] (x a : Γ) :
    orientedClassVec x a = by
      classical
      exact if a ∈ orientedCyclicClass x then Complex.omegaSix
        else if a ∈ orientedCyclicClass (-x) then Complex.omegaSix ^ 5
        else 0 := by rfl

/-- Every coordinate of `orientedClassVec x` lies in `ℚ(ω₃)`. -/
theorem orientedClassVec_mem_adjoin_omegaThree {Γ : Type*} [AddCommGroup Γ] (x a : Γ) :
    orientedClassVec x a ∈ IntermediateField.adjoin ℚ {Complex.omegaThree} := by
  classical
  rw [orientedClassVec_def]
  split_ifs
  · exact omegaSix_mem_adjoin_omegaThree
  · exact pow_mem omegaSix_mem_adjoin_omegaThree 5
  · exact zero_mem _

/-- Multiplying `fourierMatrix Γ` by `orientedClassVec x` evaluates to
`zClassSum x (symmIsoAddChar Γ α)`. -/
theorem fourierMatrix_mulVec_orientedClassVec {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (x α : Γ) :
    (fourierMatrix Γ *ᵥ orientedClassVec x) α = zClassSum x (symmIsoAddChar Γ α) := by
  classical
  have _ : Fintype (orientedCyclicClass x) := Fintype.ofFinite _
  by_cases hx : x ∈ gammaThree Γ
  · have hdisj : Disjoint (orientedCyclicClass x) (-orientedCyclicClass x) := by
      rw [neg_orientedCyclicClass]
      exact disjoint_orientedCyclicClass_neg x
    have hv₁ : ∀ a ∈ orientedCyclicClass x, orientedClassVec x a = Complex.omegaSix :=
      fun a ha ↦ by rw [orientedClassVec_def]; simp [ha]
    have hv₂ : ∀ a, -a ∈ orientedCyclicClass x →
        orientedClassVec x a = Complex.omegaSix ^ 5 := fun a hna ↦ by
      have hna' : a ∈ orientedCyclicClass (-x) := by rwa [← neg_orientedCyclicClass]
      have ha : a ∉ orientedCyclicClass x :=
        fun h ↦ Set.disjoint_left.mp (disjoint_orientedCyclicClass_neg x) h hna'
      rw [orientedClassVec_def]; simp [ha, hna']
    have hv₀ : ∀ a, a ∉ orientedCyclicClass x → -a ∉ orientedCyclicClass x →
        orientedClassVec x a = 0 := fun a ha hna ↦ by
      have hna' : a ∉ orientedCyclicClass (-x) := by
        simpa only [← neg_orientedCyclicClass, Set.mem_neg] using hna
      rw [orientedClassVec_def]; simp [ha, hna']
    rw [fourierMatrix_mulVec_skewVec hdisj Complex.omegaSix (Complex.omegaSix ^ 5)
      (orientedClassVec x) hv₁ hv₂ hv₀ α, zClassSum_def]
  · have hvec : ∀ a : Γ, orientedClassVec x a = 0 := fun a ↦ by
      rw [orientedClassVec_def]
      have h1 : a ∉ orientedCyclicClass x := fun h ↦
        hx (orientedCyclicRel_iff.mp (mem_orientedCyclicClass.mp h)).1
      have h2 : a ∉ orientedCyclicClass (-x) := fun h ↦
        hx (neg_mem_gammaThree_iff.mp
          (orientedCyclicRel_iff.mp (mem_orientedCyclicClass.mp h)).1)
      simp [h1, h2]
    rw [zClassSum_of_notMem_gammaThree hx]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hvec a, mul_zero]

/-- Each entry of `(fourierMatrix Γ) *ᵥ orientedClassVec x` is an integer. -/
theorem fourierMatrix_mulVec_orientedClassVec_mem_range_intCast {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] (x α : Γ) :
    ∃ k : ℤ, (fourierMatrix Γ *ᵥ orientedClassVec x) α = (k : ℂ) := by
  rw [fourierMatrix_mulVec_orientedClassVec]
  by_cases hx : x ∈ gammaThree Γ
  · exact zClassSum_mem_range_intCast hx (symmIsoAddChar Γ α)
  · exact ⟨0, by rw [zClassSum_of_notMem_gammaThree hx, Int.cast_zero]⟩

end FourierMatrix

/-! ### 2. Necessary Coordinate Conditions -/

section NecessaryLemma

/-- Necessary coordinate conditions for Fourier integrality: if `v : Γ → ℂ` takes values in
`ℚ(ω₃)` and `(fourierMatrix Γ) *ᵥ v` is rational, then (i) `star (v x) = v (-x)` for all `x`,
(ii) `v x = v y` whenever `x ≈ y`, and (iii) `(v x).re = (v (-x)).re` and
`(v x).im = (v (-x)).im = 0` for all `x ∉ Γ(3)`. -/
theorem eq_of_fourierMatrix_mulVec_mem_range_ratCast {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {v : Γ → ℂ} (hv : ∀ x : Γ, v x ∈ IntermediateField.adjoin ℚ {Complex.omegaThree})
    (hEv : ∀ α : Γ, (fourierMatrix Γ *ᵥ v) α ∈ Set.range (Rat.cast : ℚ → ℂ)) :
    (∀ x : Γ, star (v x) = v (-x)) ∧
    (∀ ⦃x y : Γ⦄, orientedCyclicRel x y → v x = v y) ∧
    (∀ x : Γ, x ∉ gammaThree Γ →
      (v x).re = (v (-x)).re ∧ (v x).im = 0 ∧ (v (-x)).im = 0) := by
  classical
  let n : ℕ := Fintype.card Γ
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  choose q hq using hEv
  have hmul : (n : ℂ) • v = (fourierMatrix Γ)ᴴ *ᵥ (fun α ↦ (q α : ℂ)) := by
    have hq_vec : (fun α ↦ (q α : ℂ)) = fourierMatrix Γ *ᵥ v := funext hq
    rw [hq_vec, Matrix.mulVec_mulVec, conjTranspose_mul_fourierMatrix, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hnv : ∀ x : Γ, (n : ℂ) * v x = ∑ α : Γ, (q α : ℂ) * symmIsoAddChar Γ α (-x) := by
    intro x
    have hx := congrFun hmul x
    simpa only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, fourierMatrix_apply, starRingEnd_apply,
      ← symmIsoAddChar_neg_right, mul_comm] using hx
  have hpart1 : ∀ x : Γ, star (v x) = v (-x) := by
    intro x
    apply mul_left_cancel₀ hn_ne
    have hstar : star ((n : ℂ) * v x) = (n : ℂ) * star (v x) := by simp
    rw [← hstar, hnv x, hnv (-x), star_sum, neg_neg]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [symmIsoAddChar_neg_right]
  refine ⟨hpart1, ?_, ?_⟩
  · intro x y hxy
    rcases orientedCyclicRel_iff.mp hxy with ⟨hx, k, hk, rfl⟩
    let m : ℕ := addOrderOf x
    have hm0 : 0 < m := addOrderOf_pos x
    have : NeZero m := ⟨hm0.ne'⟩
    have hm3 : 3 ∣ m := mem_gammaThree.mp hx
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm0.ne'
    have hpow_m : ∀ α : Γ, (symmIsoAddChar Γ α (-x)) ^ m = 1 := fun α ↦ by
      rw [symmIsoAddChar_neg_right, ← star_pow,
        show (symmIsoAddChar Γ α x) ^ m = 1 from symmIsoAddChar_pow_addOrderOf_right α x, star_one]
    choose j _ hj using fun α : Γ ↦ hζ.eq_pow_of_pow_eq_one (hpow_m α)
    let E := IntermediateField.adjoin ℚ {Complex.omegaThree}
    let vxE : E := ⟨v x, hv x⟩
    let P : E[X] :=
      (∑ α : Γ, Polynomial.C ((q α : ℚ) : E) * Polynomial.X ^ (j α)) -
        Polynomial.C ((n : E) * vxE)
    have haeval_ζ : Polynomial.aeval ζ P = 0 := by
      simp only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        map_ratCast, map_natCast, hj, show algebraMap E ℂ vxE = v x from rfl, ← hnv x, sub_self]
    have haeval_k : Polynomial.aeval (ζ ^ k) P = 0 :=
      aeval_pow_eq_zero_of_mem_coprimeModThree_one_omegaThree hm0 hm3 hζ haeval_ζ hk
    have hpow_k : ∀ α : Γ, (ζ ^ k) ^ (j α) = symmIsoAddChar Γ α (-(k • x)) := fun α ↦ by
      rw [← pow_mul, mul_comm k (j α), pow_mul, hj α, ← AddChar.map_nsmul_eq_pow, ← smul_neg]
    have hnv_k : (n : ℂ) * v (k • x) = (n : ℂ) * v x := by
      rw [hnv (k • x)]
      have hev : (∑ α : Γ, (q α : ℂ) * symmIsoAddChar Γ α (-(k • x))) - (n : ℂ) * v x = 0 := by
        simpa only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          map_ratCast, map_natCast, hpow_k, show algebraMap E ℂ vxE = v x from rfl] using haeval_k
      exact eq_of_sub_eq_zero hev
    exact (mul_left_cancel₀ hn_ne hnv_k).symm
  · intro x hx
    let r : ℕ := addOrderOf x
    have hr0 : 0 < r := addOrderOf_pos x
    have : NeZero r := ⟨hr0.ne'⟩
    have hr3 : ¬ 3 ∣ r := fun h ↦ hx (mem_gammaThree.mpr h)
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
    have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr0.ne'
    have hpow_r : ∀ α : Γ, (symmIsoAddChar Γ α (-x)) ^ r = 1 := fun α ↦ by
      rw [symmIsoAddChar_neg_right, ← star_pow,
        show (symmIsoAddChar Γ α x) ^ r = 1 from symmIsoAddChar_pow_addOrderOf_right α x, star_one]
    choose j _ hj using fun α : Γ ↦ hζ.eq_pow_of_pow_eq_one (hpow_r α)
    let E := IntermediateField.adjoin ℚ {Complex.omegaThree}
    let vxE : E := ⟨v x, hv x⟩
    let P : E[X] :=
      (∑ α : Γ, Polynomial.C ((q α : ℚ) : E) * Polynomial.X ^ (j α)) -
        Polynomial.C ((n : E) * vxE)
    have haeval_ζ : Polynomial.aeval ζ P = 0 := by
      simp only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        map_ratCast, map_natCast, hj, show algebraMap E ℂ vxE = v x from rfl, ← hnv x, sub_self]
    have haeval_inv : Polynomial.aeval ζ⁻¹ P = 0 :=
      aeval_inv_eq_zero_of_not_three_dvd_omegaThree hr3 hζ haeval_ζ
    have hpow_inv : ∀ α : Γ, (ζ⁻¹) ^ (j α) = symmIsoAddChar Γ α (-(-x)) := fun α ↦ by
      rw [inv_pow, hj α, neg_neg]
      exact inv_eq_of_mul_eq_one_right (by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one])
    have hveq : v x = v (-x) := by
      apply mul_left_cancel₀ hn_ne
      rw [hnv (-x)]
      have hev : (∑ α : Γ, (q α : ℂ) * symmIsoAddChar Γ α (-(-x))) - (n : ℂ) * v x = 0 := by
        simpa only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          map_ratCast, map_natCast, hpow_inv, show algebraMap E ℂ vxE = v x from rfl] using
          haeval_inv
      exact (sub_eq_zero.mp hev).symm
    have hstar : star (v x) = v x := (hpart1 x).trans hveq.symm
    have him0 : (v x).im = 0 := by
      have him := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hneg_im0 : (v (-x)).im = 0 := by rw [← hveq, him0]
    exact ⟨congrArg Complex.re hveq, him0, hneg_im0⟩

end NecessaryLemma

end OpenAddCommGroup_1

section OpenDigraph_2
open Digraph

/-! ### 3. Characterization of HS-Integral Oriented Cayley Digraphs -/

section OrientedCharacterization

private lemma hsMixedCharEig_eq_sum_of_disjoint {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {S : Set Γ} [Fintype S] (hS : Disjoint S (-S)) (ψ : AddChar Γ ℂ) :
    AddCommGroup.hsMixedCharEig Γ S ψ =
      ∑ s ∈ S.toFinset, (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)) := by
  classical
  have hskew : skewPart S = S := skewPart_eq_self_of_disjoint hS
  rw [hsMixedCharEig_eq_skewPart,
    (by simp [hskew] : (S \ skewPart S).toFinset = ∅), Finset.sum_empty, zero_add]
  exact Finset.sum_congr (by ext s; simp [hskew]) fun _ _ ↦ rfl

/-- An oriented Cayley digraph `Digraph.addCayley Γ S` (`Disjoint S (-S)`) is HS-integral if
and only if `S ∈ orientedEisensteinAlgebra Γ`. -/
theorem isHSIntegral_addCayley_iff_mem_orientedEisensteinAlgebra_of_disjoint {Γ : Type*}
    [AddCommGroup Γ] [Fintype Γ] {S : Set Γ} (hS : Disjoint S (-S)) :
    (addCayley Γ S).IsHSIntegral ↔ S ∈ orientedEisensteinAlgebra Γ := by
  classical
  refine ⟨fun hint ↦ ?_, isHSIntegral_addCayley_of_mem_orientedEisensteinAlgebra⟩
  rw [isHSIntegral_addCayley_iff] at hint
  let v : Γ → ℂ := fun x ↦
    if x ∈ S then Complex.omegaSix else if -x ∈ S then Complex.omegaSix ^ 5 else 0
  have hv : ∀ x : Γ, v x ∈ IntermediateField.adjoin ℚ {Complex.omegaThree} := fun x ↦ by
    dsimp [v]
    split_ifs
    · exact omegaSix_mem_adjoin_omegaThree
    · exact pow_mem omegaSix_mem_adjoin_omegaThree 5
    · exact zero_mem _
  have hEv : ∀ α : Γ, (fourierMatrix Γ *ᵥ v) α ∈ Set.range (Rat.cast : ℚ → ℂ) := by
    intro α
    obtain ⟨k, hk⟩ := hint (symmIsoAddChar Γ α)
    refine ⟨(k : ℚ), ?_⟩
    have hv₁ : ∀ a ∈ S, v a = Complex.omegaSix := fun a ha ↦ by simp [v, ha]
    have hv₂ : ∀ a, -a ∈ S → v a = Complex.omegaSix ^ 5 := fun a hna ↦ by
      have ha : a ∉ S := fun h ↦ Set.disjoint_left.mp hS h (by simpa using hna)
      simp [v, ha, hna]
    have hv₀ : ∀ a, a ∉ S → -a ∉ S → v a = 0 := fun a ha hna ↦ by simp [v, ha, hna]
    rw [Rat.cast_intCast, ← hk, hsMixedCharEig_eq_sum_of_disjoint hS,
      fourierMatrix_mulVec_skewVec hS Complex.omegaSix (Complex.omegaSix ^ 5) v
        hv₁ hv₂ hv₀ α]
  obtain ⟨_, hrel, hnot3⟩ :=
    eq_of_fourierMatrix_mulVec_mem_range_ratCast hv hEv
  have him_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsub3 : S ⊆ gammaThree Γ := by
    intro x hx
    by_contra hx3
    have him := (hnot3 x hx3).2.1
    have hvx : v x = Complex.omegaSix := by simp [v, hx]
    rw [hvx, Complex.omegaSix_im] at him
    linarith
  have hcls : ∀ x ∈ S, orientedCyclicClass x ⊆ S := by
    intro x hx y hyx
    have hv_eq : v y = v x := (hrel (mem_orientedCyclicClass.mp hyx)).symm
    have hvx : v x = Complex.omegaSix := by simp [v, hx]
    rw [hvx] at hv_eq
    by_contra hyS
    have hvy_im : (v y).im ≤ 0 := by
      dsimp [v]
      split_ifs with h1 h2
      · exact False.elim (hyS h1)
      · rw [Complex.omegaSix_pow_five, Complex.star_def, Complex.conj_im, Complex.omegaSix_im]
        linarith
      · simp
    have him_eq := congrArg Complex.im hv_eq
    rw [Complex.omegaSix_im] at him_eq
    linarith
  exact mem_orientedEisensteinAlgebra_iff_subset_gammaThree_and_orientedCyclicClass.mpr
    ⟨hS, hsub3, hcls⟩

private lemma prodChar_zmod3_apply (a b x y : ZMod 3) :
    (prodEquiv (AddChar.zmodAddEquiv a, AddChar.zmodAddEquiv b)) (x, y) =
      Complex.omegaThree ^ (a.val * x.val) * Complex.omegaThree ^ (b.val * y.val) := by
  simp only [prodEquiv_apply, zmodAddEquiv_apply_eq_exp, Nat.cast_ofNat,
    ← Complex.omegaThree_eq_exp]

private lemma hs_prodChar_zmod3_pair (a b x y : ZMod 3) :
    Complex.omegaSix * (prodEquiv (AddChar.zmodAddEquiv a, AddChar.zmodAddEquiv b))
        (x, y) +
      Complex.omegaSix ^ 5 * (prodEquiv (AddChar.zmodAddEquiv a, AddChar.zmodAddEquiv b))
        (-(x, y)) =
      if (a.val * x.val + b.val * y.val) % 3 = 1 then (-2 : ℂ) else (1 : ℂ) := by
  have h3 : Complex.omegaThree ^ 3 = 1 := Complex.omegaThree_pow_three
  have hmod : ∀ n : ℕ, Complex.omegaThree ^ n = Complex.omegaThree ^ (n % 3) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, h3, one_pow, one_mul]
  have hneg : ∀ z : ZMod 3, (-z).val % 3 = (2 * z.val) % 3 := fun z ↦ by
    fin_cases z <;> decide
  rw [prodChar_zmod3_apply, Prod.neg_mk, prodChar_zmod3_apply, ← pow_add, ← pow_add,
    hmod (a.val * x.val + b.val * y.val), hmod (a.val * (-x).val + b.val * (-y).val)]
  have hexp : (a.val * (-x).val + b.val * (-y).val) % 3 =
      (2 * (a.val * x.val + b.val * y.val)) % 3 := calc
    (a.val * (-x).val + b.val * (-y).val) % 3
        = ((a.val % 3) * ((-x).val % 3) % 3 + (b.val % 3) * ((-y).val % 3) % 3) % 3 := by
          rw [Nat.add_mod, Nat.mul_mod a.val, Nat.mul_mod b.val]
      _ = ((a.val % 3) * ((2 * x.val) % 3) % 3 + (b.val % 3) * ((2 * y.val) % 3) % 3) % 3 := by
          rw [hneg x, hneg y]
      _ = ((a.val * (2 * x.val)) % 3 + (b.val * (2 * y.val)) % 3) % 3 := by
          simp only [← Nat.mul_mod]
      _ = (2 * (a.val * x.val + b.val * y.val)) % 3 := by
          rw [← Nat.add_mod]; congr 1; ring
  rw [hexp]
  exact omegaSix_mul_omegaThree_pow (a.val * x.val + b.val * y.val)

private lemma addOrderOf_zmod3_pair_eq_three {p : ZMod 3 × ZMod 3} (hp : p ≠ 0) :
    addOrderOf p = 3 := by
  rw [addOrderOf_eq_iff (by decide : 0 < 3)]
  refine ⟨by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide, fun m hm hm0 ↦ ?_⟩
  rcases p with ⟨a, b⟩
  interval_cases m <;> fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hp | decide

/-- On `ZMod 3 × ZMod 3` with `S = {(0, 1), (2, 0)}`, both oriented cyclic classes are singletons,
`S ∈ 𝔼(ZMod 3 × ZMod 3)`, `Digraph.addCayley (ZMod 3 × ZMod 3) S` is HS-integral, and its 9
HS-eigenvalues match `2, -1, 2, 2, -1, 2, -1, -4, -1`. -/
theorem orientedCayley_zmod_three_sq_ex1 :
    let S : Set (ZMod 3 × ZMod 3) := {(0, 1), (2, 0)}
    let ψ : ZMod 3 × ZMod 3 → AddChar (ZMod 3 × ZMod 3) ℂ :=
      fun α ↦ prodEquiv (AddChar.zmodAddEquiv α.1, AddChar.zmodAddEquiv α.2)
    Disjoint S (-S) ∧
    orientedCyclicClass ((0 : ZMod 3), (1 : ZMod 3)) = {(0, 1)} ∧
    orientedCyclicClass ((2 : ZMod 3), (0 : ZMod 3)) = {(2, 0)} ∧
    S ∈ orientedEisensteinAlgebra (ZMod 3 × ZMod 3) ∧
    (addCayley (ZMod 3 × ZMod 3) S).IsHSIntegral ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (0, 0)) = 2 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (0, 1)) = -1 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (0, 2)) = 2 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (1, 0)) = 2 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (1, 1)) = -1 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (1, 2)) = 2 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (2, 0)) = -1 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (2, 1)) = -4 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (2, 2)) = -1 := by
  intro S ψ
  have hdisj : Disjoint S (-S) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_neg, Prod.neg_mk] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with h2 | h2 <;> revert h2 <;> decide
  have hord01 : addOrderOf ((0 : ZMod 3), (1 : ZMod 3)) = 3 :=
    addOrderOf_zmod3_pair_eq_three (by decide)
  have hord20 : addOrderOf ((2 : ZMod 3), (0 : ZMod 3)) = 3 :=
    addOrderOf_zmod3_pair_eq_three (by decide)
  have hγ01 : ((0 : ZMod 3), (1 : ZMod 3)) ∈ gammaThree (ZMod 3 × ZMod 3) := by
    rw [mem_gammaThree, hord01]
  have hγ20 : ((2 : ZMod 3), (0 : ZMod 3)) ∈ gammaThree (ZMod 3 × ZMod 3) := by
    rw [mem_gammaThree, hord20]
  have hcls01 : orientedCyclicClass ((0 : ZMod 3), (1 : ZMod 3)) = {(0, 1)} := by
    rw [orientedCyclicClass_eq_setOf_coprimeModThree_one hγ01, hord01,
      show Nat.coprimeModThree 3 1 = {1} by decide]
    ext y; simp
  have hcls20 : orientedCyclicClass ((2 : ZMod 3), (0 : ZMod 3)) = {(2, 0)} := by
    rw [orientedCyclicClass_eq_setOf_coprimeModThree_one hγ20, hord20,
      show Nat.coprimeModThree 3 1 = {1} by decide]
    ext y; simp
  have hSmem : S ∈ orientedEisensteinAlgebra (ZMod 3 × ZMod 3) := by
    rw [mem_orientedEisensteinAlgebra]
    refine ⟨hdisj, {(0, 1), (2, 0)}, ?_, ?_⟩
    · rintro y hy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    · ext y
      simp only [S, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨(0, 1), Or.inl rfl, hcls01 ▸ Set.mem_singleton _⟩
        · exact ⟨(2, 0), Or.inr rfl, hcls20 ▸ Set.mem_singleton _⟩
      · rintro ⟨x, rfl | rfl, hy⟩
        · rw [hcls01] at hy; exact Or.inl hy
        · rw [hcls20] at hy; exact Or.inr hy
  have hHS : (addCayley (ZMod 3 × ZMod 3) S).IsHSIntegral :=
    isHSIntegral_addCayley_of_mem_orientedEisensteinAlgebra hSmem
  have hv0 : (0 : ZMod 3).val = 0 := by decide
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  have hv2 : (2 : ZMod 3).val = 2 := by decide
  have heig : ∀ a b : ZMod 3, AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (a, b)) =
      (if (a.val * 0 + b.val * 1) % 3 = 1 then (-2 : ℂ) else (1 : ℂ)) +
        (if (a.val * 2 + b.val * 0) % 3 = 1 then (-2 : ℂ) else (1 : ℂ)) := by
    intro a b
    classical
    have hψ : ∀ u v : ZMod 3,
        ψ (u, v) = prodEquiv (AddChar.zmodAddEquiv u, AddChar.zmodAddEquiv v) :=
      fun _ _ ↦ rfl
    have hsum := hsMixedCharEig_eq_sum_of_disjoint hdisj (ψ (a, b))
    have hpair : S.toFinset = {((0 : ZMod 3), (1 : ZMod 3)), ((2 : ZMod 3), (0 : ZMod 3))} := by
      ext ⟨u, v⟩; simp [S]
    rw [hsum, Finset.sum_congr hpair (fun _ _ ↦ rfl),
      Finset.sum_pair (by decide : ((0 : ZMod 3), (1 : ZMod 3)) ≠ (2, 0)),
      hψ a b, hs_prodChar_zmod3_pair a b 0 1, hs_prodChar_zmod3_pair a b 2 0, hv0, hv1, hv2]
  refine ⟨hdisj, hcls01, hcls20, hSmem, hHS, ?_⟩
  simp only [heig, hv0, hv1, hv2]
  norm_num

end OrientedCharacterization

end OpenDigraph_2

/-! ### 4. Purely Imaginary `i t √3` Criteria and Mixed HS-Integrality Characterization -/

section OpenAddCommGroup_3
open AddCommGroup

section ImagSqrt3Criteria

/-- For skew-symmetric `S` and nonzero `t ∈ ℚ`, if `∑ s ∈ S, i t √3 (ψ_α(s) - ψ_α(-s))` is an
integer for every `α : Γ`, then `S ∈ 𝔼(Γ)`. -/
theorem mem_orientedEisensteinAlgebra_of_forall_sum_mul_sqrt_three_int {Γ : Type*}
    [AddCommGroup Γ] [Finite Γ] {S : Set Γ} [Fintype S] (hS : Disjoint S (-S))
    {t : ℚ} (ht : t ≠ 0)
    (hint : ∀ α : Γ, ∃ k : ℤ, ∑ s ∈ S.toFinset,
      Complex.I * (t : ℂ) * Real.sqrt 3 * (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s)) =
      (k : ℂ)) :
    S ∈ orientedEisensteinAlgebra Γ := by
  classical
  have _ := Fintype.ofFinite Γ
  let c : ℂ := Complex.I * (t : ℂ) * Real.sqrt 3
  let v : Γ → ℂ := fun x ↦ if x ∈ S then c else if -x ∈ S then -c else 0
  have hc_mem : c ∈ IntermediateField.adjoin ℚ {Complex.omegaThree} := by
    have hceq : c = (t : ℂ) * (Complex.I * Real.sqrt 3) := by ring
    rw [hceq]
    exact mul_mem (SubfieldClass.ratCast_mem _ t) I_mul_sqrt_three_mem_adjoin_omegaThree
  have hv : ∀ x : Γ, v x ∈ IntermediateField.adjoin ℚ {Complex.omegaThree} := fun x ↦ by
    dsimp [v]
    split_ifs
    · exact hc_mem
    · exact neg_mem hc_mem
    · exact zero_mem _
  have hEv : ∀ α : Γ, (fourierMatrix Γ *ᵥ v) α ∈ Set.range (Rat.cast : ℚ → ℂ) := by
    intro α
    obtain ⟨k, hk⟩ := hint α
    refine ⟨(k : ℚ), ?_⟩
    have hv₁ : ∀ a ∈ S, v a = c := fun a ha ↦ by simp [v, ha]
    have hv₂ : ∀ a, -a ∈ S → v a = -c := fun a hna ↦ by
      have ha : a ∉ S := fun h ↦ Set.disjoint_left.mp hS h (by simpa using hna)
      simp [v, ha, hna]
    have hv₀ : ∀ a, a ∉ S → -a ∉ S → v a = 0 := fun a ha hna ↦ by simp [v, ha, hna]
    rw [Rat.cast_intCast, ← hk, fourierMatrix_mulVec_skewVec hS c (-c) v hv₁ hv₂ hv₀ α]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp [c]
    ring
  obtain ⟨_, hrel, hnot3⟩ := eq_of_fourierMatrix_mulVec_mem_range_ratCast hv hEv
  have hcim : c.im = (t : ℝ) * Real.sqrt 3 := by simp [c]
  have hcim_ne : c.im ≠ 0 := by
    rw [hcim]
    exact mul_ne_zero (Rat.cast_ne_zero.mpr ht) (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hc_ne : c ≠ 0 := fun h0 ↦ hcim_ne (by rw [h0, Complex.zero_im])
  have hc_ne_neg : c ≠ -c := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.neg_im] at him
    exact hcim_ne (by linarith)
  have hsub3 : S ⊆ gammaThree Γ := by
    intro x hx
    by_contra hx3
    have him := (hnot3 x hx3).2.1
    have hvx : v x = c := by simp [v, hx]
    rw [hvx] at him
    exact hcim_ne him
  have hcls : ∀ x ∈ S, orientedCyclicClass x ⊆ S := by
    intro x hx y hyx
    have hv_eq : v y = v x := (hrel (mem_orientedCyclicClass.mp hyx)).symm
    have hvx : v x = c := by simp [v, hx]
    rw [hvx] at hv_eq
    by_contra hyS
    dsimp [v] at hv_eq
    split_ifs at hv_eq
    · exact hyS ‹_›
    · exact hc_ne_neg hv_eq.symm
    · exact hc_ne hv_eq.symm
  exact mem_orientedEisensteinAlgebra_iff_subset_gammaThree_and_orientedCyclicClass.mpr
    ⟨hS, hsub3, hcls⟩

/-- For skew-symmetric `S` and nonzero `t ∈ ℚ`, if `∑ s ∈ S, i t √3 (ψ_α(s) - ψ_α(-s))` is an
integer for every `α : Γ`, then `∑ s ∈ S ∪ (-S), ψ_α(s)` is an integer for every `α : Γ`. -/
theorem forall_sum_union_neg_mem_range_intCast_of_sum_mul_sqrt_three_int {Γ : Type*}
    [AddCommGroup Γ] [Finite Γ] {S : Set Γ} [Fintype S] [Fintype ↑(S ∪ -S)]
    (hS : Disjoint S (-S)) {t : ℚ} (ht : t ≠ 0)
    (hint : ∀ α : Γ, ∃ k : ℤ, ∑ s ∈ S.toFinset,
      Complex.I * (t : ℂ) * Real.sqrt 3 * (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s)) =
      (k : ℂ)) :
    ∀ α : Γ, ∃ k : ℤ, (∑ s ∈ (S ∪ -S).toFinset, symmIsoAddChar Γ α s) = (k : ℂ) := by
  classical
  have _ := Fintype.ofFinite Γ
  have hE : S ∈ orientedEisensteinAlgebra Γ :=
    mem_orientedEisensteinAlgebra_of_forall_sum_mul_sqrt_three_int hS ht hint
  have hB : S ∪ -S ∈ subgroupBooleanAlgebra Γ :=
    union_neg_mem_subgroupBooleanAlgebra_of_mem_orientedEisensteinAlgebra hE
  have hsymm : ∀ s ∈ S ∪ -S, -s ∈ S ∪ -S := by
    rintro s (hs | hs)
    · exact Or.inr (by simpa using hs)
    · exact Or.inl hs
  have h0 : (0 : Γ) ∉ S ∪ -S := by
    rintro (h0 | h0)
    · exact notMem_zero_of_mem_orientedEisensteinAlgebra hE h0
    · exact notMem_zero_of_mem_orientedEisensteinAlgebra hE (by simpa using h0)
  have hintG : (SimpleGraph.addCayley (S ∪ -S)).IsIntegral :=
    SimpleGraph.isIntegral_addCayley_of_mem_subgroupBooleanAlgebra hB
  have hchar := (SimpleGraph.isIntegral_addCayley_iff_forall_addChar hsymm h0).mp hintG
  intro α
  obtain ⟨k, hk⟩ := hchar (symmIsoAddChar Γ α)
  exact ⟨k, hk⟩

end ImagSqrt3Criteria

end OpenAddCommGroup_3

section OpenDigraph_4
open Digraph

section MixedCharacterization

private lemma hsMixedCharEig_neg_sdiff {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (S : Set Γ) (α : Γ) :
    AddCommGroup.hsMixedCharEig Γ (S \ skewPart S)
        (symmIsoAddChar Γ (-α)) =
      AddCommGroup.hsMixedCharEig Γ (S \ skewPart S)
        (symmIsoAddChar Γ α) := by
  classical
  let T : Set Γ := S \ skewPart S
  have hTsymm : -T = T := by
    ext x
    simp only [T, Set.mem_neg, Set.mem_sdiff, mem_skewPart, neg_neg, not_and,
      not_not]
    tauto
  rw [hsMixedCharEig_eq_skewPart T, hsMixedCharEig_eq_skewPart T,
    skewPart_eq_empty_of_symm hTsymm]
  simp only [Set.sdiff_empty, Set.toFinset_empty, Finset.sum_empty, add_zero]
  have hneg : ∀ s : Γ, symmIsoAddChar Γ (-α) s =
      symmIsoAddChar Γ α (-s) := fun s ↦ by
    rw [symmIsoAddChar_neg_left, symmIsoAddChar_neg_right]
  simp_rw [hneg]
  refine Finset.sum_bij (fun s _ ↦ -s)
    (fun s hs ↦ Set.mem_toFinset.mpr (by rw [← hTsymm]; simpa using Set.mem_toFinset.mp hs))
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun s hs ↦ ⟨-s, Set.mem_toFinset.mpr (by rw [← hTsymm]; simpa using Set.mem_toFinset.mp hs),
      neg_neg s⟩)
    (fun _ _ ↦ rfl)

/-- `Digraph.addCayley Γ S` is HS-integral iff both its symmetric part
`Digraph.addCayley Γ (S \ skewPart S)` and its oriented part `Digraph.addCayley Γ (skewPart S)` are
HS-integral. -/
theorem isHSIntegral_addCayley_iff_sdiff_and_skewPart {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (S : Set Γ) :
    (addCayley Γ S).IsHSIntegral ↔
      (addCayley Γ (S \ skewPart S)).IsHSIntegral ∧
      (addCayley Γ (skewPart S)).IsHSIntegral := by
  classical
  let T : Set Γ := S \ skewPart S
  let O : Set Γ := skewPart S
  have hTsymm : -T = T := by
    ext x
    simp only [T, Set.mem_neg, Set.mem_sdiff, mem_skewPart, neg_neg, not_and,
      not_not]
    tauto
  have hOdisj : Disjoint O (-O) := disjoint_skewPart_neg S
  have hsplit : ∀ ψ : AddChar Γ ℂ,
      AddCommGroup.hsMixedCharEig Γ S ψ =
        AddCommGroup.hsMixedCharEig Γ T ψ + AddCommGroup.hsMixedCharEig Γ O ψ := by
    intro ψ
    rw [hsMixedCharEig_eq_skewPart S ψ,
      hsMixedCharEig_eq_skewPart T ψ,
      hsMixedCharEig_eq_skewPart O ψ,
      skewPart_eq_empty_of_symm hTsymm,
      skewPart_eq_self_of_disjoint hOdisj]
    simp only [Set.sdiff_empty, Set.sdiff_self, Set.toFinset_empty, Finset.sum_empty, add_zero,
      zero_add]
    rfl
  constructor
  · intro hint
    rw [isHSIntegral_addCayley_iff] at hint
    have hdiff : ∀ α : Γ, ∃ k : ℤ, ∑ s ∈ O.toFinset,
        Complex.I * ((1 : ℚ) : ℂ) * Real.sqrt 3 *
          (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s)) = (k : ℂ) := by
      intro α
      obtain ⟨k₁, hk₁⟩ := hint (symmIsoAddChar Γ α)
      obtain ⟨k₂, hk₂⟩ := hint (symmIsoAddChar Γ (-α))
      refine ⟨k₁ - k₂, ?_⟩
      have hO_diff : AddCommGroup.hsMixedCharEig Γ O (symmIsoAddChar Γ α) -
          AddCommGroup.hsMixedCharEig Γ O (symmIsoAddChar Γ (-α)) =
          ∑ s ∈ O.toFinset, Complex.I * ((1 : ℚ) : ℂ) * Real.sqrt 3 *
            (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s)) := by
        rw [hsMixedCharEig_eq_sum_of_disjoint hOdisj,
          hsMixedCharEig_eq_sum_of_disjoint hOdisj, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have h1 : symmIsoAddChar Γ (-α) s = symmIsoAddChar Γ α (-s) := by
          rw [symmIsoAddChar_neg_left, symmIsoAddChar_neg_right]
        have h2 : symmIsoAddChar Γ (-α) (-s) = symmIsoAddChar Γ α s := by
          rw [symmIsoAddChar_neg_left, symmIsoAddChar_neg_right,
            star_star]
        rw [h1, h2, Rat.cast_one, mul_one, Complex.omegaSix_pow_five,
          ← Complex.omegaSix_sub_star]
        ring
      have hS_diff : AddCommGroup.hsMixedCharEig Γ S (symmIsoAddChar Γ α) -
          AddCommGroup.hsMixedCharEig Γ S (symmIsoAddChar Γ (-α)) =
          AddCommGroup.hsMixedCharEig Γ O (symmIsoAddChar Γ α) -
            AddCommGroup.hsMixedCharEig Γ O (symmIsoAddChar Γ (-α)) := by
        rw [hsplit, hsplit, hsMixedCharEig_neg_sdiff S α]; ring
      rw [← hO_diff, ← hS_diff, hk₁, hk₂, Int.cast_sub]
    have hOmem : O ∈ orientedEisensteinAlgebra Γ :=
      mem_orientedEisensteinAlgebra_of_forall_sum_mul_sqrt_three_int hOdisj one_ne_zero
        hdiff
    have hOint : (addCayley Γ O).IsHSIntegral :=
      isHSIntegral_addCayley_of_mem_orientedEisensteinAlgebra hOmem
    refine ⟨?_, hOint⟩
    rw [isHSIntegral_addCayley_iff]
    intro ψ
    obtain ⟨k, hk⟩ := hint ψ
    obtain ⟨m, hm⟩ := (isHSIntegral_addCayley_iff O).mp hOint ψ
    refine ⟨k - m, ?_⟩
    push_cast
    rw [← hk, ← hm, hsplit ψ]
    ring
  · rintro ⟨hT, hO⟩
    rw [isHSIntegral_addCayley_iff] at hT hO ⊢
    intro ψ
    obtain ⟨k₁, hk₁⟩ := hT ψ
    obtain ⟨k₂, hk₂⟩ := hO ψ
    refine ⟨k₁ + k₂, ?_⟩
    rw [hsplit ψ, hk₁, hk₂, Int.cast_add]

/-- Simple-graph separation form: `Digraph.addCayley Γ S` is HS-integral iff
`SimpleGraph.addCayley (S \ skewPart S)` is integral and `Digraph.addCayley Γ (skewPart S)` is
HS-integral. -/
theorem isHSIntegral_addCayley_iff_simple_and_skewPart {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    [DecidableEq Γ] (S : Set Γ)
    [DecidableRel (SimpleGraph.addCayley (S \ skewPart S)).Adj] :
    (addCayley Γ S).IsHSIntegral ↔
      (SimpleGraph.addCayley (S \ skewPart S)).IsIntegral ∧
      (addCayley Γ (skewPart S)).IsHSIntegral := by
  have hTsymm : -(S \ skewPart S) = S \ skewPart S := by
    ext x
    simp only [Set.mem_neg, Set.mem_sdiff, mem_skewPart, neg_neg, not_and, not_not]
    tauto
  have hTsymm' : ∀ s ∈ S \ skewPart S, -s ∈ S \ skewPart S :=
    fun s hs ↦ by rw [← hTsymm]; simpa using hs
  rw [isHSIntegral_addCayley_iff_sdiff_and_skewPart S,
    isHSIntegral_symm_addCayley_iff_mem_subgroupBooleanAlgebra hTsymm,
    SimpleGraph.isIntegral_addCayley_iff_mem_subgroupBooleanAlgebra hTsymm']

/-- For any finite abelian group `Γ` and subset `S : Set Γ`, `Digraph.addCayley Γ S` is
HS-integral iff `S \ skewPart S ∈ subgroupBooleanAlgebra Γ` and
`skewPart S ∈ orientedEisensteinAlgebra Γ`. -/
theorem isHSIntegral_addCayley_iff_mem_algebras {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (S : Set Γ) :
    (addCayley Γ S).IsHSIntegral ↔
      S \ skewPart S ∈ AddCommGroup.subgroupBooleanAlgebra Γ ∧
      skewPart S ∈ orientedEisensteinAlgebra Γ := by
  have hTsymm : -(S \ skewPart S) = S \ skewPart S := by
    ext x
    simp only [Set.mem_neg, Set.mem_sdiff, mem_skewPart, neg_neg, not_and, not_not]
    tauto
  rw [isHSIntegral_addCayley_iff_sdiff_and_skewPart S,
    isHSIntegral_symm_addCayley_iff_mem_subgroupBooleanAlgebra hTsymm,
    isHSIntegral_addCayley_iff_mem_orientedEisensteinAlgebra_of_disjoint
      (disjoint_skewPart_neg S)]

/-- On `ZMod 3 × ZMod 3` with `S = {(0, 1), (1, 0), (2, 0)}`, we have
`skewPart S = {(0, 1)} ∈ 𝔼(Γ)`, `S \ skewPart S = {(1, 0), (2, 0)} ∈ 𝔹(Γ)`, HS-integrality of
`Digraph.addCayley (ZMod 3 × ZMod 3) S`, and the 9 HS-eigenvalues
`3, 0, 3, 0, -3, 0, 0, -3, 0`. -/
theorem mixedCayley_zmod_three_sq_ex2 :
    let S : Set (ZMod 3 × ZMod 3) := {(0, 1), (1, 0), (2, 0)}
    let ψ : ZMod 3 × ZMod 3 → AddChar (ZMod 3 × ZMod 3) ℂ :=
      fun α ↦ prodEquiv (AddChar.zmodAddEquiv α.1, AddChar.zmodAddEquiv α.2)
    skewPart S = {((0 : ZMod 3), (1 : ZMod 3))} ∧
    S \ skewPart S = {((1 : ZMod 3), (0 : ZMod 3)), (2, 0)} ∧
    skewPart S ∈ orientedEisensteinAlgebra (ZMod 3 × ZMod 3) ∧
    S \ skewPart S ∈ AddCommGroup.subgroupBooleanAlgebra (ZMod 3 × ZMod 3) ∧
    (addCayley (ZMod 3 × ZMod 3) S).IsHSIntegral ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (0, 0)) = 3 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (0, 1)) = 0 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (0, 2)) = 3 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (1, 0)) = 0 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (1, 1)) = -3 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (1, 2)) = 0 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (2, 0)) = 0 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (2, 1)) = -3 ∧
    AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (2, 2)) = 0 := by
  intro S ψ
  classical
  have hskew : skewPart S = {((0 : ZMod 3), (1 : ZMod 3))} := by
    ext ⟨a, b⟩
    simp only [S, mem_skewPart, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.neg_mk]
    fin_cases a <;> fin_cases b <;> decide
  have hsdiff : S \ skewPart S = {((1 : ZMod 3), (0 : ZMod 3)), (2, 0)} := by
    rw [hskew]
    ext ⟨a, b⟩
    simp only [S, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases a <;> fin_cases b <;> decide
  have hord01 : addOrderOf ((0 : ZMod 3), (1 : ZMod 3)) = 3 :=
    addOrderOf_zmod3_pair_eq_three (by decide)
  have hγ01 : ((0 : ZMod 3), (1 : ZMod 3)) ∈ gammaThree (ZMod 3 × ZMod 3) := by
    rw [mem_gammaThree, hord01]
  have hcls01 : orientedCyclicClass ((0 : ZMod 3), (1 : ZMod 3)) = {(0, 1)} := by
    rw [orientedCyclicClass_eq_setOf_coprimeModThree_one hγ01, hord01,
      show Nat.coprimeModThree 3 1 = {1} by decide]
    ext y; simp
  have hE : skewPart S ∈ orientedEisensteinAlgebra (ZMod 3 × ZMod 3) := by
    rw [hskew, ← hcls01]
    exact orientedCyclicClass_mem_orientedEisensteinAlgebra hγ01
  have hcyc10 : AddCommGroup.cyclicClass ((1 : ZMod 3), (0 : ZMod 3)) = {(1, 0), (2, 0)} := by
    have hord10 : addOrderOf ((1 : ZMod 3), (0 : ZMod 3)) = 3 :=
      addOrderOf_zmod3_pair_eq_three (by decide)
    ext ⟨a, b⟩
    rw [AddCommGroup.mem_cyclicClass_iff_exists_mem_filter_coprime, hord10,
      show (Finset.Icc 1 3).filter (·.Coprime 3) = {1, 2} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, one_nsmul]
    fin_cases a <;> fin_cases b <;> decide
  have hB :
      S \ skewPart S ∈ AddCommGroup.subgroupBooleanAlgebra (ZMod 3 × ZMod 3) := by
    rw [hsdiff, ← hcyc10]
    exact AddCommGroup.cyclicClass_mem_subgroupBooleanAlgebra ((1 : ZMod 3), (0 : ZMod 3))
  have hHS : (addCayley (ZMod 3 × ZMod 3) S).IsHSIntegral :=
    (isHSIntegral_addCayley_iff_mem_algebras S).mpr ⟨hB, hE⟩
  have hv0 : (0 : ZMod 3).val = 0 := by decide
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  have hv2 : (2 : ZMod 3).val = 2 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have heig : ∀ a b : ZMod 3, AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (a, b)) =
      (Complex.omegaThree ^ a.val + Complex.omegaThree ^ (2 * a.val)) +
        (if (b.val * 1) % 3 = 1 then (-2 : ℂ) else (1 : ℂ)) := by
    intro a b
    have hψ : ∀ u v : ZMod 3,
        ψ (u, v) = prodEquiv (AddChar.zmodAddEquiv u, AddChar.zmodAddEquiv v) :=
      fun _ _ ↦ rfl
    rw [hsMixedCharEig_eq_skewPart]
    have htf1 : (S \ skewPart S).toFinset =
        {((1 : ZMod 3), (0 : ZMod 3)), (2, 0)} := by
      ext ⟨u, v⟩; simp [hsdiff]
    have htf2 : (skewPart S).toFinset = {((0 : ZMod 3), (1 : ZMod 3))} := by
      ext ⟨u, v⟩; simp [hskew]
    rw [Finset.sum_congr htf1 (fun _ _ ↦ rfl), Finset.sum_congr htf2 (fun _ _ ↦ rfl),
      Finset.sum_pair (by decide : ((1 : ZMod 3), (0 : ZMod 3)) ≠ (2, 0)),
      Finset.sum_singleton, hψ a b, hs_prodChar_zmod3_pair a b 0 1,
      prodChar_zmod3_apply a b 1 0, prodChar_zmod3_apply a b 2 0]
    simp only [hv0, hv1, hv2, mul_zero, pow_zero, mul_one, zero_add]
    rw [mul_comm a.val 2]
  have hω_sum : ∀ a : ZMod 3, Complex.omegaThree ^ a.val + Complex.omegaThree ^ (2 * a.val) =
      if a = 0 then (2 : ℂ) else (-1 : ℂ) := fun a ↦ by
    have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by
      fin_cases a <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    rcases ha3 with rfl | rfl | rfl
    · simp only [hv0, mul_zero, pow_zero, ↓reduceIte]; norm_num
    · simp only [hv1, h10, mul_one, pow_one, ↓reduceIte]
      linear_combination Complex.omegaThree_sq_add_omegaThree_add_one
    · have h4 : Complex.omegaThree ^ 4 = Complex.omegaThree := by
        calc Complex.omegaThree ^ 4 = Complex.omegaThree ^ 3 * Complex.omegaThree := by ring
          _ = Complex.omegaThree := by rw [Complex.omegaThree_pow_three, one_mul]
      simp only [hv2, h20, ↓reduceIte]
      norm_num
      rw [h4]
      linear_combination Complex.omegaThree_sq_add_omegaThree_add_one
  have hev : ∀ a b : ZMod 3, AddCommGroup.hsMixedCharEig (ZMod 3 × ZMod 3) S (ψ (a, b)) =
      (if a = 0 then (2 : ℂ) else (-1 : ℂ)) +
        (if (b.val * 1) % 3 = 1 then (-2 : ℂ) else (1 : ℂ)) := fun a b ↦ by
    rw [heig a b, hω_sum a]
  refine ⟨hskew, hsdiff, hE, hB, hHS, ?_⟩
  simp only [hev, hv0, hv1, hv2, h10, h20, mul_one]
  norm_num

end MixedCharacterization

end OpenDigraph_4

end Papers.arxiv_2112_15438
