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

public import Papers.arxiv_2112_15438.OrientedClasses

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sufficiency Criterion for HS-Integrality of Oriented Abelian Cayley Graphs

Formalizes Section 3 (together with part (ii) of the unlabelled `M_r(x)` lemma from Section 2) of
Monu Kadyan and Bikash Bhattacharjya, *HS-integral and Eisenstein integral mixed Cayley graphs over
abelian groups* (`arXiv:2112.15438`, `main.tex` L201(ii), L290–388), under standard Lean axioms.

## Main declarations

- **Skew-symmetry of `M_1(x)` and `M_2(x)`**: `disjoint_modThreeMultiples_one_neg`,
  `disjoint_modThreeMultiples_two_neg`.
- **Groups with `Γ(3) = ∅` (`\label{AbelianSqrt3ZeroSum}`, `\label{ori4}`)**:
  `gammaThree_eq_empty_iff_not_three_dvd_card`,
  `skewSymmetric_eq_empty_of_forall_sum_sqrt_three_eq_zero`,
  `isHSIntegral_oriented_addCayley_iff_eq_empty_of_gammaThree_eq_empty`.
- **Integrality of `M_1(x)` and `⟨⟨x⟩⟩` character sums (`\label{imcgoa11}`,
  `\label{integerEigenvalue}`)**:
  `sum_modThreeMultiplesFinset_one_hs_mem_range_intCast`, `zClassSum`,
  `zClassSum_mem_range_intCast`.
- **Oriented Eisenstein algebra `𝔼(Γ)` and sufficiency (`\label{OrientedChara}`)**:
  `orientedEisensteinAlgebra`,
  `mem_orientedEisensteinAlgebra_iff_subset_gammaThree_and_orientedCyclicClass`,
  `union_neg_mem_subgroupBooleanAlgebra_of_mem_orientedEisensteinAlgebra`,
  `isHSIntegral_addCayley_of_mem_orientedEisensteinAlgebra`.

## Source correspondence

- `main.tex` (`arXiv:2112.15438`): unlabelled `M_r(x)` lemma
  part (ii) (L204), `\label{AbelianSqrt3ZeroSum}` (L294), `\label{ori4}` (L306),
  `\label{imcgoa11}` (L321), definition of `Z_x(α)` (L351), `\label{integerEigenvalue}`
  (L354), definition of `𝔼(Γ)` (L374), and `\label{OrientedChara}` (L376). Note that
  `\label{imcgoa11}` explicitly covers all three cube roots of unity
  `ψ_α(x) ∈ {1, ω₃, ω₃^2}` satisfying `(ψ_α(x))^3 = 1`.
-/

public section

namespace Papers.arxiv_2112_15438

open scoped BigOperators Matrix Polynomial Pointwise

private lemma pow_three_eq_one_cases {z : ℂ} (hz : z ^ 3 = 1) :
    z = 1 ∨ z = Complex.omegaThree ∨ z = Complex.omegaThree ^ 2 := by
  obtain ⟨i, hi3, hi⟩ := Complex.isPrimitiveRoot_omegaThree.eq_pow_of_pow_eq_one hz
  interval_cases i
  · exact Or.inl (by simpa using hi.symm)
  · exact Or.inr (Or.inl (by simpa using hi.symm))
  · exact Or.inr (Or.inr hi.symm)

private lemma omegaSix_sub_omegaSix_pow_five :
    Complex.omegaSix - Complex.omegaSix ^ 5 = Complex.I * Real.sqrt 3 := by
  rw [Complex.omegaSix_pow_five, Complex.omegaSix_sub_star]

private lemma omegaSix_mul_omegaThree_add :
    Complex.omegaSix * Complex.omegaThree + Complex.omegaSix ^ 5 * Complex.omegaThree ^ 2 = -2 := by
  rw [← Complex.omegaSix_sq]
  calc Complex.omegaSix * Complex.omegaSix ^ 2 +
        Complex.omegaSix ^ 5 * (Complex.omegaSix ^ 2) ^ 2
      = Complex.omegaSix ^ 3 + Complex.omegaSix ^ 6 * Complex.omegaSix ^ 3 := by ring
    _ = -2 := by rw [Complex.omegaSix_pow_six, Complex.omegaSix_pow_three]; norm_num

private lemma omegaSix_mul_omegaThree_sq_add :
    Complex.omegaSix * Complex.omegaThree ^ 2 +
      Complex.omegaSix ^ 5 * (Complex.omegaThree ^ 2) ^ 2 = 1 := by
  rw [← Complex.omegaSix_sq]
  calc Complex.omegaSix * (Complex.omegaSix ^ 2) ^ 2 +
        Complex.omegaSix ^ 5 * ((Complex.omegaSix ^ 2) ^ 2) ^ 2
      = Complex.omegaSix ^ 5 + (Complex.omegaSix ^ 6) ^ 2 * Complex.omegaSix := by ring
    _ = 1 := by
      rw [Complex.omegaSix_pow_six, one_pow, one_mul, Complex.omegaSix_pow_five, add_comm,
        Complex.omegaSix_add_star]

section OpenAddCommGroup_1
open AddCommGroup

/-! ### 1. Skew-Symmetry of `M_1(x)` and `M_2(x)` -/

section ModThreeSkew

variable {G : Type*} [AddCommGroup G]

/-- Skew-symmetry of `M_1(x)` (`Disjoint (modThreeMultiples 1 x) (-modThreeMultiples 1 x)`)
for every `x ∈ gammaThree G`. -/
theorem disjoint_modThreeMultiples_one_neg {x : G} (hx : x ∈ gammaThree G) :
    Disjoint (modThreeMultiples 1 x) (-modThreeMultiples 1 x) := by
  rw [neg_modThreeMultiples_one hx]
  exact disjoint_modThreeMultiples (by decide) x

/-- Skew-symmetry of `M_2(x)` (`Disjoint (modThreeMultiples 2 x) (-modThreeMultiples 2 x)`)
for every `x ∈ gammaThree G`. -/
theorem disjoint_modThreeMultiples_two_neg {x : G} (hx : x ∈ gammaThree G) :
    Disjoint (modThreeMultiples 2 x) (-modThreeMultiples 2 x) := by
  rw [neg_modThreeMultiples_two hx]
  exact disjoint_modThreeMultiples (by decide) x

end ModThreeSkew

/-! ### 2. Trivial Oriented Case When `Γ(3) = ∅` -/

section EmptyGammaThree

/-- A finite abelian group `Γ` has `gammaThree Γ = ∅` if and only if `¬ 3 ∣ Fintype.card Γ`. -/
theorem gammaThree_eq_empty_iff_not_three_dvd_card (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] :
    gammaThree Γ = ∅ ↔ ¬ 3 ∣ Fintype.card Γ := by
  constructor
  · intro h hdvd
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := Γ) 3 hdvd
    have hx_mem : x ∈ gammaThree Γ := mem_gammaThree.mpr (by rw [hx])
    rw [h] at hx_mem
    exact hx_mem
  · intro hndvd
    ext x
    simp only [mem_gammaThree, Set.mem_empty_iff_false, iff_false]
    exact fun hx ↦ hndvd (hx.trans addOrderOf_dvd_card)

/-- If `S` is a skew-symmetric subset of a finite abelian group `Γ` and
`∑ s ∈ S.toFinset, i √3 * (ψ_α(s) - ψ_α(-s)) = 0` for all `α : Γ`, then `S = ∅`. -/
theorem skewSymmetric_eq_empty_of_forall_sum_sqrt_three_eq_zero {Γ : Type*} [AddCommGroup Γ]
    [Finite Γ] {S : Set Γ} [Fintype S] (hS : Disjoint S (-S))
    (hzero : ∀ α : Γ, ∑ s ∈ S.toFinset,
      Complex.I * Real.sqrt 3 * (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s)) = 0) :
    S = ∅ := by
  classical
  have _ := Fintype.ofFinite Γ
  let f : Γ → ℂ := fun y ↦
    if y ∈ S then Complex.I * Real.sqrt 3
    else if -y ∈ S then -(Complex.I * Real.sqrt 3)
    else 0
  let A : Matrix Γ Γ ℂ := cayleyColorMatrix Γ f
  have hf_sum : ∀ α : Γ, ∑ y : Γ, f y * symmIsoAddChar Γ α y = 0 := by
    intro α
    have hsplit : ∑ y : Γ, f y * symmIsoAddChar Γ α y =
        (∑ s ∈ S.toFinset, Complex.I * Real.sqrt 3 * symmIsoAddChar Γ α s) +
          ∑ s ∈ S.toFinset, -(Complex.I * Real.sqrt 3) * symmIsoAddChar Γ α (-s) := by
      have hite : ∀ y : Γ, f y * symmIsoAddChar Γ α y =
          (if y ∈ S then Complex.I * Real.sqrt 3 * symmIsoAddChar Γ α y else 0) +
            (if -y ∈ S then -(Complex.I * Real.sqrt 3) * symmIsoAddChar Γ α y else 0) := by
        intro y
        by_cases hy : y ∈ S <;> by_cases hny : -y ∈ S
        · exact False.elim (Set.disjoint_left.mp hS hy (by simpa using hny))
        · simp [f, hy, hny]
        · simp [f, hy, hny]
        · simp [f, hy, hny]
      have hfilt : Finset.univ.filter (fun x : Γ ↦ x ∈ S) = S.toFinset := by ext s; simp
      simp_rw [hite, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter, hfilt]
      · rw [← Equiv.sum_comp (Equiv.neg Γ)]
        simp only [Equiv.neg_apply, neg_neg]
        rw [← Finset.sum_filter, hfilt]
    rw [hsplit, ← Finset.sum_add_distrib]
    calc ∑ s ∈ S.toFinset, (Complex.I * Real.sqrt 3 * symmIsoAddChar Γ α s +
          -(Complex.I * Real.sqrt 3) * symmIsoAddChar Γ α (-s))
        = ∑ s ∈ S.toFinset, Complex.I * Real.sqrt 3 *
            (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s)) := by
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = 0 := hzero α
  have hAψ : ∀ ψ : AddChar Γ ℂ, A *ᵥ ⇑ψ = 0 := by
    intro ψ
    obtain ⟨α, rfl⟩ := (symmIsoAddChar Γ).surjective ψ
    rw [cayleyColorMatrix_mulVec_addChar Γ f (symmIsoAddChar Γ α), hf_sum α, zero_smul]
  have hAe : ∀ x : Γ, A *ᵥ (Pi.single x (1 : ℂ)) = 0 := by
    intro x
    let B := AddChar.complexBasis Γ
    have hrepr : (Pi.single x (1 : ℂ) : Γ → ℂ) =
        ∑ ψ : AddChar Γ ℂ, B.repr (Pi.single x 1) ψ • ⇑ψ := by
      simpa [B] using (B.sum_repr (Pi.single x (1 : ℂ))).symm
    rw [hrepr, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun ψ _ ↦ by rw [Matrix.mulVec_smul, hAψ ψ, smul_zero]
  ext s
  refine ⟨fun hs ↦ False.elim ?_, fun hs ↦ False.elim hs⟩
  have hcol := congrFun (hAe s) 0
  simp only [A, Matrix.mulVec, dotProduct, cayleyColorMatrix_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_zero, zero_add] at hcol
  have hfs : f s = Complex.I * Real.sqrt 3 := by simp [f, hs]
  rw [hfs] at hcol
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have him := congrArg Complex.im hcol
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add] at him
  exact hsqrt him

end EmptyGammaThree

end OpenAddCommGroup_1

section OpenDigraph_2
open Digraph

section EmptyGammaThreeTheorem

/-- When `gammaThree Γ = ∅`, an oriented Cayley digraph `Digraph.addCayley Γ S`
(`Disjoint S (-S)`) is HS-integral if and only if `S = ∅`. -/
theorem isHSIntegral_oriented_addCayley_iff_eq_empty_of_gammaThree_eq_empty {Γ : Type*}
    [AddCommGroup Γ] [Fintype Γ] (hΓ : gammaThree Γ = ∅) {S : Set Γ}
    (hS : Disjoint S (-S)) :
    (addCayley Γ S).IsHSIntegral ↔ S = ∅ := by
  classical
  constructor
  · intro hint
    rw [isHSIntegral_addCayley_iff] at hint
    have hn3 : ¬ 3 ∣ Fintype.card Γ :=
      (gammaThree_eq_empty_iff_not_three_dvd_card Γ).mp hΓ
    let n : ℕ := Fintype.card Γ
    have hn_pos : 0 < n := Fintype.card_pos
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
    let E := IntermediateField.adjoin ℚ {Complex.omegaThree}
    let ω₆E : E := ⟨Complex.omegaSix, omegaSix_mem_adjoin_omegaThree⟩
    have hskew : skewPart S = S := skewPart_eq_self_of_disjoint hS
    have hsdiff : (S \ skewPart S).toFinset = ∅ := by simp [hskew]
    have hzero : ∀ α : Γ, ∑ s ∈ S.toFinset, Complex.I * Real.sqrt 3 *
        (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s)) = 0 := by
      intro α
      let ψ := symmIsoAddChar Γ α
      have hpow_n : ∀ s : Γ, (ψ s) ^ n = 1 := fun s ↦ by
        rw [← ψ.map_nsmul_eq_pow, card_nsmul_eq_zero, ψ.map_zero_eq_one]
      have hneg_eq : ∀ s : Γ, ψ (-s) = (ψ s) ^ (n - 1) := fun s ↦ by
        have hns : -s = (n - 1) • s := neg_eq_of_add_eq_zero_right <| by
          conv_lhs => left; rw [← one_nsmul s]
          rw [← add_nsmul, Nat.add_sub_cancel' hn_pos, card_nsmul_eq_zero]
        rw [hns, ψ.map_nsmul_eq_pow]
      choose j _ hj using fun s : Γ ↦ hζ.eq_pow_of_pow_eq_one (hpow_n s)
      obtain ⟨k, hk⟩ := hint ψ
      have hμ : ∑ s ∈ S.toFinset, (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)) =
          (k : ℂ) := by
        have hhs := hsMixedCharEig_eq_skewPart S ψ
        rw [hsdiff, Finset.sum_empty, zero_add] at hhs
        have hsum_eq : ∑ s ∈ (skewPart S).toFinset,
            (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)) =
            ∑ s ∈ S.toFinset, (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)) :=
          Finset.sum_congr (by ext s; simp [hskew]) fun _ _ ↦ rfl
        rw [← hsum_eq, ← hhs]; exact hk
      let P : E[X] := (∑ s ∈ S.toFinset, (Polynomial.C ω₆E * Polynomial.X ^ (j s) +
          Polynomial.C (ω₆E ^ 5) * Polynomial.X ^ ((n - 1) * j s))) -
        Polynomial.C (k : E)
      have haeval_ζ : Polynomial.aeval ζ P = 0 := by
        simp only [P, map_sub, map_sum, map_add, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X]
        have hsumP : ∑ s ∈ S.toFinset, (algebraMap E ℂ ω₆E * ζ ^ j s +
              algebraMap E ℂ ω₆E ^ 5 * ζ ^ ((n - 1) * j s)) =
            ∑ s ∈ S.toFinset, (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [show algebraMap E ℂ ω₆E = Complex.omegaSix from rfl,
            hj s, mul_comm (n - 1) (j s), pow_mul, hj s, ← hneg_eq s]
        rw [hsumP, hμ, map_intCast, sub_self]
      have haeval_inv : Polynomial.aeval ζ⁻¹ P = 0 :=
        aeval_inv_eq_zero_of_not_three_dvd_omegaThree hn3 hζ haeval_ζ
      have hζ_inv : ∀ s : Γ, (ζ⁻¹) ^ (j s) = ψ (-s) := fun s ↦ by
        rw [inv_pow, hj s]
        exact inv_eq_of_mul_eq_one_right
          (by rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one])
      have hζ_inv_neg : ∀ s : Γ, (ζ⁻¹) ^ ((n - 1) * j s) = ψ s := fun s ↦ by
        rw [mul_comm (n - 1) (j s), pow_mul, hζ_inv s, ← hneg_eq (-s), neg_neg]
      have hμ_neg : ∑ s ∈ S.toFinset, (Complex.omegaSix * ψ (-s) + Complex.omegaSix ^ 5 * ψ s) =
          (k : ℂ) := by
        have haeval' : (∑ s ∈ S.toFinset, (Complex.omegaSix * ψ (-s) +
            Complex.omegaSix ^ 5 * ψ s)) - (k : ℂ) = 0 := by
          simpa only [P, map_sub, map_sum, map_add, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, show algebraMap E ℂ ω₆E = Complex.omegaSix from rfl,
            map_intCast, hζ_inv, hζ_inv_neg] using haeval_inv
        exact sub_eq_zero.mp haeval'
      calc ∑ s ∈ S.toFinset, Complex.I * Real.sqrt 3 * (ψ s - ψ (-s))
          = ∑ s ∈ S.toFinset, ((Complex.omegaSix - Complex.omegaSix ^ 5) * ψ s +
              (Complex.omegaSix ^ 5 - Complex.omegaSix) * ψ (-s)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← omegaSix_sub_omegaSix_pow_five]; ring
        _ = (∑ s ∈ S.toFinset, (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s))) -
              ∑ s ∈ S.toFinset, (Complex.omegaSix * ψ (-s) + Complex.omegaSix ^ 5 * ψ s) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ = (k : ℂ) - (k : ℂ) := by rw [hμ, hμ_neg]
        _ = 0 := sub_self _
    exact skewSymmetric_eq_empty_of_forall_sum_sqrt_three_eq_zero hS hzero
  · rintro rfl
    rw [isHSIntegral_addCayley_iff]
    intro ψ
    refine ⟨0, ?_⟩
    rw [hsMixedCharEig_eq_skewPart, skewPart_eq_self_of_disjoint hS]
    simp

end EmptyGammaThreeTheorem

end OpenDigraph_2

/-! ### 3. Integrality of `M_1(x)` and Oriented Class Sums `Z_x(ψ)` -/

section OpenAddCommGroup_3
open AddCommGroup

section OrientedClassSums

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- For `x ∈ gammaThree G` and every `ψ : AddChar G ℂ`, the oriented HS-sum over `M_1(x)` is an
integer (covering all cube roots of unity `ψ x`, including `ψ x = 1`). -/
theorem sum_modThreeMultiplesFinset_one_hs_mem_range_intCast [DecidableEq G] {x : G}
    (hx : x ∈ gammaThree G) (ψ : AddChar G ℂ) :
    ∃ k : ℤ, ∑ s ∈ modThreeMultiplesFinset 1 x,
      (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)) = (k : ℂ) := by
  let μ : ℂ := ∑ s ∈ modThreeMultiplesFinset 1 x,
    (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s))
  change ∃ k : ℤ, μ = (k : ℂ)
  have hμ_split : μ = Complex.omegaSix * (∑ s ∈ modThreeMultiplesFinset 1 x, ψ s) +
      Complex.omegaSix ^ 5 * (∑ s ∈ modThreeMultiplesFinset 2 x, ψ s) := by
    simp only [μ, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [← image_neg_modThreeMultiplesFinset_one hx,
      Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]
  by_cases hcase : ∃ a ∈ modThreeMultiples 0 x, ψ a ≠ 1
  · obtain ⟨a, ha, hψa⟩ := hcase
    have hshift : μ = ψ a * μ := by
      have h1 := image_add_modThreeMultiplesFinset_one hx ha
      have h2 := image_add_modThreeMultiplesFinset_two hx ha
      calc μ = Complex.omegaSix * (∑ s ∈ (modThreeMultiplesFinset 1 x).image (a + ·), ψ s) +
              Complex.omegaSix ^ 5 * (∑ s ∈ (modThreeMultiplesFinset 2 x).image (a + ·), ψ s) := by
            rw [h1, h2, hμ_split]
        _ = Complex.omegaSix * (∑ s ∈ modThreeMultiplesFinset 1 x, ψ (a + s)) +
              Complex.omegaSix ^ 5 * (∑ s ∈ modThreeMultiplesFinset 2 x, ψ (a + s)) := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h),
              Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
        _ = ψ a * μ := by
            have hadd : ∀ r : ℕ, ∑ s ∈ modThreeMultiplesFinset r x, ψ (a + s) =
                ψ a * ∑ s ∈ modThreeMultiplesFinset r x, ψ s := fun r ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ ↦ ψ.map_add_eq_mul a s
            rw [hadd 1, hadd 2, hμ_split]; ring
    have hmul0 : (1 - ψ a) * μ = 0 := by linear_combination hshift
    have hμ0 : μ = 0 := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hψa.symm)
    exact ⟨0, by rw [hμ0]; norm_num⟩
  · push Not at hcase
    have h3x : (3 : ℕ) • x ∈ modThreeMultiples 0 x :=
      mem_modThreeMultiples.mpr ⟨3, Finset.mem_Icc.mpr ⟨by decide,
        three_le_addOrderOf_of_mem_gammaThree hx⟩, rfl, rfl⟩
    have hψ3 : (ψ x) ^ 3 = 1 := by rw [← ψ.map_nsmul_eq_pow]; exact hcase _ h3x
    have hconst : ∀ {r : ℕ} {s : G}, s ∈ modThreeMultiplesFinset r x →
        ψ s = (ψ x) ^ r := fun {r s} hs ↦ by
      obtain ⟨k, _, hkr, rfl⟩ := mem_modThreeMultiplesFinset.mp hs
      rw [ψ.map_nsmul_eq_pow, ← Nat.div_add_mod k 3, hkr, pow_add, pow_mul, hψ3, one_pow, one_mul]
    have hcard : (modThreeMultiplesFinset 2 x).card = (modThreeMultiplesFinset 1 x).card := by
      rw [card_modThreeMultiplesFinset hx (by decide), card_modThreeMultiplesFinset hx (by decide)]
    have hμ_val : μ = ((modThreeMultiplesFinset 1 x).card : ℂ) *
        (Complex.omegaSix * ψ x + Complex.omegaSix ^ 5 * (ψ x) ^ 2) := by
      rw [hμ_split, Finset.sum_congr rfl (fun _ hs ↦ hconst hs),
        Finset.sum_congr rfl (fun _ hs ↦ hconst hs), Finset.sum_const, Finset.sum_const,
        hcard, nsmul_eq_mul, nsmul_eq_mul, pow_one]
      ring
    rcases pow_three_eq_one_cases hψ3 with hψx | hψx | hψx
    · refine ⟨((modThreeMultiplesFinset 1 x).card : ℤ), ?_⟩
      rw [hμ_val, hψx, one_pow, mul_one, mul_one, Complex.omegaSix_pow_five,
        Complex.omegaSix_add_star, mul_one, Int.cast_natCast]
    · refine ⟨-2 * ((modThreeMultiplesFinset 1 x).card : ℤ), ?_⟩
      rw [hμ_val, hψx, omegaSix_mul_omegaThree_add]; push_cast; ring
    · refine ⟨((modThreeMultiplesFinset 1 x).card : ℤ), ?_⟩
      rw [hμ_val, hψx, omegaSix_mul_omegaThree_sq_add, mul_one, Int.cast_natCast]

/-- The oriented HS-character sum over the equivalence class `⟨⟨x⟩⟩`:
`Z_x(ψ) = ∑ s ∈ ⟨⟨x⟩⟩, (ω_6 ψ(s) + ω_6^5 ψ(-s))`. -/
noncomputable def zClassSum (x : G) (ψ : AddChar G ℂ) : ℂ := by
  classical
  have _ : Fintype (orientedCyclicClass x) := Fintype.ofFinite _
  exact ∑ s ∈ (orientedCyclicClass x).toFinset,
    (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s))

/-- Definitional expansion of `zClassSum`. -/
lemma zClassSum_def (x : G) [Fintype (orientedCyclicClass x)] (ψ : AddChar G ℂ) :
    zClassSum x ψ = ∑ s ∈ (orientedCyclicClass x).toFinset,
      (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)) := by
  rw [zClassSum]
  exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl

/-- Outside `gammaThree G`, `orientedCyclicClass x = ∅`, so `zClassSum x ψ = 0`. -/
@[simp] theorem zClassSum_of_notMem_gammaThree {x : G} (hx : x ∉ gammaThree G)
    (ψ : AddChar G ℂ) : zClassSum x ψ = 0 := by
  classical
  have _ : Fintype (orientedCyclicClass x) := Fintype.ofFinite _
  have hemp : (orientedCyclicClass x).toFinset = ∅ := by
    ext y; simp [mem_orientedCyclicClass, orientedCyclicRel_iff, hx]
  rw [zClassSum_def, hemp, Finset.sum_empty]

/-- Elements in the same oriented cyclic class yield equal `zClassSum`. -/
theorem zClassSum_eq_of_orientedCyclicRel {x y : G} (hxy : orientedCyclicRel x y)
    (ψ : AddChar G ℂ) : zClassSum x ψ = zClassSum y ψ := by
  classical
  have _ : Fintype (orientedCyclicClass x) := Fintype.ofFinite _
  have _ : Fintype (orientedCyclicClass y) := Fintype.ofFinite _
  have hcls : orientedCyclicClass x = orientedCyclicClass y :=
    (orientedCyclicClass_eq_iff (orientedCyclicRel_iff.mp hxy).1 y).mpr hxy
  rw [zClassSum_def, zClassSum_def]
  exact Finset.sum_congr (by ext s; simp [hcls]) fun _ _ ↦ rfl

private lemma zClassSum_mem_range_intCast_aux (n : ℕ) :
    ∀ {x : G}, x ∈ gammaThree G → addOrderOf x = n →
      ∀ ψ : AddChar G ℂ, ∃ k : ℤ, zClassSum x ψ = (k : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hord ψ
    classical
    have _ : ∀ y : G, Fintype (orientedCyclicClass y) := fun _ ↦ Fintype.ofFinite _
    let f : G → ℂ := fun s ↦ Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)
    have hsplit := sum_modThreeMultiplesFinset_one hx f
    obtain ⟨K, hK⟩ := sum_modThreeMultiplesFinset_one_hs_mem_range_intCast hx ψ
    have hK' : ∑ s ∈ modThreeMultiplesFinset 1 x, f s = (K : ℂ) := hK
    have ih₁ : ∀ h ∈ (divisorsModThree 1 (addOrderOf x / 3)).erase 1,
        ∃ k : ℤ, zClassSum (h • x) ψ = (k : ℂ) := by
      intro h hh
      have hh_not : h ∈ divisorsNotModThree (addOrderOf x / 3) := by
        rw [divisorsNotModThree_eq_union, Finset.mem_union]
        exact Or.inl (Finset.mem_of_mem_erase hh)
      have hh_lt := addOrderOf_nsmul_lt_of_mem_divisorsNotModThree hx hh_not
        (one_lt_of_mem_divisorsModThree_one_erase hh)
      exact ih (addOrderOf (h • x)) (by rw [← hord]; exact hh_lt)
        (nsmul_mem_gammaThree_of_mem_divisorsNotModThree hx hh_not) rfl ψ
    have ih₂ : ∀ h ∈ divisorsModThree 2 (addOrderOf x / 3),
        ∃ k : ℤ, zClassSum (-(h • x)) ψ = (k : ℂ) := by
      intro h hh
      have hh_not : h ∈ divisorsNotModThree (addOrderOf x / 3) := by
        rw [divisorsNotModThree_eq_union, Finset.mem_union]
        exact Or.inr hh
      have hh_lt := addOrderOf_nsmul_lt_of_mem_divisorsNotModThree hx hh_not
        (one_lt_of_mem_divisorsModThree_two hh)
      exact ih (addOrderOf (-(h • x))) (by rw [addOrderOf_neg, ← hord]; exact hh_lt)
        (neg_mem_gammaThree_iff.mpr (nsmul_mem_gammaThree_of_mem_divisorsNotModThree hx hh_not))
        rfl ψ
    choose k₁ hk₁ using fun h (hh : h ∈ (divisorsModThree 1 (addOrderOf x / 3)).erase 1) ↦
      ih₁ h hh
    choose k₂ hk₂ using fun h (hh : h ∈ divisorsModThree 2 (addOrderOf x / 3)) ↦ ih₂ h hh
    let S₁ : ℤ := ∑ h : (divisorsModThree 1 (addOrderOf x / 3)).erase 1, k₁ h.1 h.2
    let S₂ : ℤ := ∑ h : divisorsModThree 2 (addOrderOf x / 3), k₂ h.1 h.2
    refine ⟨K - S₁ - S₂, ?_⟩
    have hsum₁ : (∑ h ∈ (divisorsModThree 1 (addOrderOf x / 3)).erase 1,
        ∑ s ∈ (orientedCyclicClass (h • x)).toFinset, f s) = (S₁ : ℂ) := by
      rw [← Finset.sum_coe_sort ((divisorsModThree 1 (addOrderOf x / 3)).erase 1)]
      simp only [S₁, Int.cast_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← zClassSum_def (h.1 • x) ψ]; exact hk₁ h.1 h.2
    have hsum₂ : (∑ h ∈ divisorsModThree 2 (addOrderOf x / 3),
        ∑ s ∈ (orientedCyclicClass (-(h • x))).toFinset, f s) = (S₂ : ℂ) := by
      rw [← Finset.sum_coe_sort (divisorsModThree 2 (addOrderOf x / 3))]
      simp only [S₂, Int.cast_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← zClassSum_def (-(h.1 • x)) ψ]; exact hk₂ h.1 h.2
    rw [← zClassSum_def x ψ, hsum₁, hsum₂, hK'] at hsplit
    push_cast
    linear_combination -hsplit

/-- For every `x ∈ gammaThree G` and every character `ψ : AddChar G ℂ`,
`zClassSum x ψ` is an integer. -/
theorem zClassSum_mem_range_intCast {x : G} (hx : x ∈ gammaThree G) (ψ : AddChar G ℂ) :
    ∃ k : ℤ, zClassSum x ψ = (k : ℂ) :=
  zClassSum_mem_range_intCast_aux (addOrderOf x) hx rfl ψ

end OrientedClassSums

/-! ### 4. The Oriented Eisenstein Algebra `𝔼(Γ)` and Sufficiency -/

section OrientedEisensteinAlgebra

/-- The collection `𝔼(Γ)` of skew-symmetric finite unions of oriented cyclic classes
`⟨⟨x⟩⟩` for `x ∈ Γ(3)` (equivalently `{∅}` when `Γ(3) = ∅`). -/
def orientedEisensteinAlgebra (G : Type*) [AddCommGroup G] : Set (Set G) :=
  {S : Set G | Disjoint S (-S) ∧
    ∃ T : Finset G, (T : Set G) ⊆ gammaThree G ∧ S = ⋃ x ∈ T, orientedCyclicClass x}

/-- Definitional expansion of `orientedEisensteinAlgebra`. -/
lemma orientedEisensteinAlgebra_def (G : Type*) [AddCommGroup G] :
    orientedEisensteinAlgebra G = {S : Set G | Disjoint S (-S) ∧
      ∃ T : Finset G, (T : Set G) ⊆ gammaThree G ∧ S = ⋃ x ∈ T, orientedCyclicClass x} := by rfl

/-- Membership characterization for `orientedEisensteinAlgebra`. -/
@[simp, grind =] theorem mem_orientedEisensteinAlgebra {G : Type*} [AddCommGroup G] {S : Set G} :
    S ∈ orientedEisensteinAlgebra G ↔ Disjoint S (-S) ∧
      ∃ T : Finset G, (T : Set G) ⊆ gammaThree G ∧ S = ⋃ x ∈ T, orientedCyclicClass x := by rfl

/-- `∅ ∈ orientedEisensteinAlgebra G` for every abelian group `G`. -/
theorem empty_mem_orientedEisensteinAlgebra (G : Type*) [AddCommGroup G] :
    (∅ : Set G) ∈ orientedEisensteinAlgebra G :=
  ⟨Set.empty_disjoint _, ∅, by simp, by simp⟩

/-- Every `S ∈ orientedEisensteinAlgebra G` is skew-symmetric (`Disjoint S (-S)`). -/
theorem disjoint_neg_of_mem_orientedEisensteinAlgebra {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : S ∈ orientedEisensteinAlgebra G) : Disjoint S (-S) :=
  hS.1

/-- Every `S ∈ orientedEisensteinAlgebra G` is contained in `gammaThree G`. -/
theorem subset_gammaThree_of_mem_orientedEisensteinAlgebra {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : S ∈ orientedEisensteinAlgebra G) : S ⊆ gammaThree G := by
  rcases hS with ⟨_, T, _, rfl⟩
  intro y hy
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨x, _, hyx⟩ := hy
  exact orientedCyclicClass_subset_gammaThree x hyx

/-- `0 ∉ S` for every `S ∈ orientedEisensteinAlgebra G`. -/
theorem notMem_zero_of_mem_orientedEisensteinAlgebra {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : S ∈ orientedEisensteinAlgebra G) : (0 : G) ∉ S := fun h0 ↦
  zero_notMem_gammaThree G (subset_gammaThree_of_mem_orientedEisensteinAlgebra hS h0)

/-- When `gammaThree G = ∅`, `orientedEisensteinAlgebra G = {∅}`. -/
theorem orientedEisensteinAlgebra_eq_singleton_empty_of_gammaThree_eq_empty {G : Type*}
    [AddCommGroup G] (hΓ : gammaThree G = ∅) : orientedEisensteinAlgebra G = {∅} := by
  ext S
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hS ↦ Set.eq_empty_of_subset (subset_gammaThree_of_mem_orientedEisensteinAlgebra hS) hΓ,
    fun h ↦ h ▸ empty_mem_orientedEisensteinAlgebra G⟩

/-- Each single oriented cyclic class `⟨⟨x⟩⟩` for `x ∈ gammaThree G` belongs to `𝔼(G)`. -/
theorem orientedCyclicClass_mem_orientedEisensteinAlgebra {G : Type*} [AddCommGroup G] {x : G}
    (hx : x ∈ gammaThree G) : orientedCyclicClass x ∈ orientedEisensteinAlgebra G := by
  refine ⟨?_, {x}, by simp [hx], by simp⟩
  rw [neg_orientedCyclicClass]
  exact disjoint_orientedCyclicClass_neg x

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- On a finite abelian group `G`, `S ∈ 𝔼(G)` iff `S` is skew-symmetric, contained in `Γ(3)`,
and closed under `orientedCyclicClass`. -/
theorem mem_orientedEisensteinAlgebra_iff_subset_gammaThree_and_orientedCyclicClass {S : Set G} :
    S ∈ orientedEisensteinAlgebra G ↔
      Disjoint S (-S) ∧ S ⊆ gammaThree G ∧ ∀ x ∈ S, orientedCyclicClass x ⊆ S := by
  classical
  have _ := Fintype.ofFinite G
  constructor
  · intro hS
    refine ⟨hS.1, subset_gammaThree_of_mem_orientedEisensteinAlgebra hS, fun x hxS y hyx ↦ ?_⟩
    obtain ⟨_, T, _, rfl⟩ := hS
    simp only [Set.mem_iUnion, exists_prop] at hxS ⊢
    obtain ⟨t, ht, hxt⟩ := hxS
    refine ⟨t, ht, ?_⟩
    have hrel : orientedCyclicRel t x := mem_orientedCyclicClass.mp hxt
    have ht_cls : orientedCyclicClass t = orientedCyclicClass x :=
      (orientedCyclicClass_eq_iff (orientedCyclicRel_iff.mp hrel).1 x).mpr hrel
    rwa [ht_cls]
  · rintro ⟨hdisj, hsub, hcls⟩
    refine ⟨hdisj, S.toFinset, fun x hx ↦ hsub (Set.mem_toFinset.mp hx), ?_⟩
    ext y
    simp only [Set.mem_iUnion, Set.mem_toFinset, exists_prop]
    exact ⟨fun hy ↦ ⟨y, hy, self_mem_orientedCyclicClass (hsub hy)⟩,
      fun ⟨x, hxS, hyx⟩ ↦ hcls x hxS hyx⟩

/-- If `S ∈ 𝔼(G)`, then `S ∪ (-S) ∈ subgroupBooleanAlgebra G`. -/
theorem union_neg_mem_subgroupBooleanAlgebra_of_mem_orientedEisensteinAlgebra {S : Set G}
    (hS : S ∈ orientedEisensteinAlgebra G) :
    S ∪ (-S) ∈ subgroupBooleanAlgebra G := by
  rw [mem_subgroupBooleanAlgebra_iff_forall_cyclicClass_subset]
  obtain ⟨_, hsub, hcls⟩ :=
    mem_orientedEisensteinAlgebra_iff_subset_gammaThree_and_orientedCyclicClass.mp hS
  intro x hx y hyx
  rcases hx with hxS | hxneg
  · have hcyc := cyclicClass_eq_orientedCyclicClass_union_neg (hsub hxS)
    rw [hcyc] at hyx
    rcases hyx with hy1 | hy2
    · exact Or.inl (hcls x hxS hy1)
    · refine Or.inr ?_
      change -y ∈ S
      rw [← neg_orientedCyclicClass] at hy2
      exact hcls x hxS hy2
  · have hnxS : -x ∈ S := hxneg
    have hcyc := cyclicClass_eq_orientedCyclicClass_union_neg (hsub hnxS)
    rw [← cyclicClass_neg x, hcyc] at hyx
    rcases hyx with hy1 | hy2
    · exact Or.inl (hcls (-x) hnxS hy1)
    · rw [neg_neg] at hy2
      refine Or.inr ?_
      change -y ∈ S
      exact hcls (-x) hnxS (by rw [← neg_orientedCyclicClass]; simpa using hy2)

end OrientedEisensteinAlgebra

end OpenAddCommGroup_3

section OpenDigraph_4
open Digraph

section SufficiencyTheorem

/-- If `S ∈ orientedEisensteinAlgebra Γ`, then the oriented Cayley digraph
`Digraph.addCayley Γ S` is HS-integral. -/
theorem isHSIntegral_addCayley_of_mem_orientedEisensteinAlgebra {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] {S : Set Γ} (hS : S ∈ orientedEisensteinAlgebra Γ) :
    (addCayley Γ S).IsHSIntegral := by
  classical
  have _ : ∀ y : Γ, Fintype (orientedCyclicClass y) := fun _ ↦ Fintype.ofFinite _
  obtain ⟨hdisj, hsub, hcls⟩ :=
    mem_orientedEisensteinAlgebra_iff_subset_gammaThree_and_orientedCyclicClass.mp hS
  have hskew : skewPart S = S := skewPart_eq_self_of_disjoint hdisj
  let C : Finset (Set Γ) := S.toFinset.image orientedCyclicClass
  have hdisjC : (C : Set (Set Γ)).PairwiseDisjoint id := by
    rintro A hA B hB hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨y, _, rfl⟩
    exact (orientedCyclicClass_eq_or_disjoint x y).resolve_left hne
  have hpart : S.toFinset = C.biUnion fun A ↦ A.toFinset := by
    ext s
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_image, C]
    exact ⟨fun hs ↦ ⟨orientedCyclicClass s, ⟨s, hs, rfl⟩,
        self_mem_orientedCyclicClass (hsub hs)⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hsx⟩ ↦ hcls x hx hsx⟩
  rw [isHSIntegral_addCayley_iff]
  intro ψ
  let f : Γ → ℂ := fun s ↦ Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)
  have hhs : AddCommGroup.hsMixedCharEig Γ S ψ = ∑ s ∈ S.toFinset, f s := by
    rw [hsMixedCharEig_eq_skewPart S ψ,
      (by simp [hskew] : (S \ skewPart S).toFinset = ∅),
      Finset.sum_empty, zero_add]
    exact Finset.sum_congr (by ext s; simp [hskew]) fun _ _ ↦ rfl
  have hsum_part : ∑ s ∈ S.toFinset, f s = ∑ A ∈ C, ∑ s ∈ A.toFinset, f s := by
    rw [hpart, Finset.sum_biUnion]
    intro A hA B hB hne
    have hdisjAB : Disjoint A B :=
      hdisjC (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) hne
    exact Finset.disjoint_coe.mp (by simpa only [Set.coe_toFinset] using hdisjAB)
  have hclass_int : ∀ A ∈ C, ∃ k : ℤ, ∑ s ∈ A.toFinset, f s = (k : ℂ) := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ :=
      zClassSum_mem_range_intCast (hsub (Set.mem_toFinset.mp hx)) ψ
    refine ⟨k, ?_⟩
    rw [← hk, zClassSum_def x ψ]
    exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl
  choose k hk using fun A (hA : A ∈ C) ↦ hclass_int A hA
  refine ⟨∑ A : C, k A.1 A.2, ?_⟩
  rw [hhs, hsum_part, ← Finset.sum_coe_sort C, Int.cast_sum]
  exact Finset.sum_congr rfl fun A _ ↦ hk A.1 A.2

end SufficiencyTheorem

end OpenDigraph_4

end Papers.arxiv_2112_15438
