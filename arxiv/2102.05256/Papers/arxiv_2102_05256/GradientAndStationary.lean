module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Satoshi Takabe, "Proximal
   Decoding for LDPC-coded Massive MIMO Channels", arXiv:2102.05256 (v1),
   https://arxiv.org/abs/2102.05256. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2102_05256.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Gradient, Stationary Points, and Pull-In Convergence

Explicit gradient formulas, stationary-point characterizations, and local pull-in convergence for
Wadayama and Takabe's code-constraint polynomial `codeConstraintPoly H` (`arXiv:2102.05256v1`).

## Main results

- `Papers.«arxiv-2102.05256».hasGradientAt_codeConstraintPoly`, `gradient_codeConstraintPoly`,
  `gradient_codeConstraintPoly_apply_ne_zero`: exact Fréchet derivative and gradient formulas.
- `Papers.«arxiv-2102.05256».gradient_codeConstraintPoly_eq_zero_of_mem`,
  `codeProxOp_eq_self_of_mem`, `gradient_codeConstraintPoly_ne_zero_of_bipolar_not_mem`:
  codewords are stationary fixed points of `codeProxOp`, while non-codeword bipolar vectors are not.
- `Papers.«arxiv-2102.05256».gradient_codeConstraintPoly_zero_iff`,
  `exists_weight_one_parity_gradient_zero_ne_zero`: `0` is stationary iff `H` has no weight-1
  parity-check row, with an explicit weight-1 counterexample.
- `Papers.«arxiv-2102.05256».gradient_rep2ParityCheck_eq_zero_iff`,
  `rep2SaddlePos_is_stationary_and_distinct`, `isStrictLocalMin_rep2One`,
  `isStrictLocalMin_rep2NegOne`, `isStrictLocalMax_rep2_zero`, `isSaddle_rep2SaddlePos`:
  classification of the 5 stationary points and local extrema for the length-2 repetition code.
- `Papers.«arxiv-2102.05256».quadratic_lower_bound_codeConstraintPoly`,
  `codeProxOp_contraction_of_mem`, `pull_in_gradient_descent`,
  `tendsto_iterate_codeProxOp_of_mem`: quadratic growth `(9/4) ‖x - c‖^2 ≤ h(x)` on `‖x - c‖ ≤ 1/2`
  and local geometric pull-in convergence to any codeword `c ∈ bipolarCode H`.

## Source correspondence

- `arXiv.tex` (`arXiv:2102.05256v1`), Sections 2.3–2.4 and 4.1.

## Formalization notes

See `README.md#formalization-notes` for Sections 2.3 and 2.4.
-/

public section

namespace Papers.arxiv_2102_05256

noncomputable section

open Finset Matrix

section Gradient

private theorem hasFDerivAt_parityTerm {ρ ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) (i : ρ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (parityProd H i y - 1) ^ 2)
      ((2 * (parityProd H i x - 1)) • ∑ j ∈ rowSupport H i,
        (∏ k ∈ (rowSupport H i).erase j, x k) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ parityProd H i y)
      (∑ j ∈ rowSupport H i,
        (∏ k ∈ (rowSupport H i).erase j, x k) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
    rw [funext (parityProd_def H i)]
    exact HasFDerivAt.finsetProd fun j _ ↦ PiLp.hasFDerivAt_apply 2 x j
  refine ((hprod.sub_const (1 : ℝ)).pow 2).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Exact Fréchet gradient of `codeConstraintPoly H` at `x : EuclideanSpace ℝ ι`. -/
theorem hasGradientAt_codeConstraintPoly {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (codeConstraintPoly H) (codeConstraintGrad H x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, funext (codeConstraintPoly_def H)]
  have hbipolar : ∀ j : ι, HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (y j ^ 2 - 1) ^ 2)
      ((4 * (x j ^ 2 - 1) * x j) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
    intro j
    have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∏ _ : Fin 2, y j)
        (∑ k ∈ (Finset.univ : Finset (Fin 2)),
          (∏ _ ∈ (Finset.univ : Finset (Fin 2)).erase k, x j) • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      HasFDerivAt.finsetProd fun _ _ ↦ PiLp.hasFDerivAt_apply 2 x j
    have hprod_eq : (fun y : EuclideanSpace ℝ ι ↦ ∏ _ : Fin 2, y j) = fun y ↦ y j ^ 2 :=
      funext fun y ↦ by simp [sq]
    rw [hprod_eq] at hprod
    refine ((hprod.sub_const (1 : ℝ)).pow 2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, PiLp.proj_apply, Fin.sum_univ_two,
      Finset.prod_const, Finset.card_erase_of_mem, Finset.mem_univ, Finset.card_univ,
      Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∑ j, (y j ^ 2 - 1) ^ 2)
      (∑ j : ι, (4 * (x j ^ 2 - 1) * x j) • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hbipolar j
  have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i, (parityProd H i y - 1) ^ 2)
      (∑ i : ρ, (2 * (parityProd H i x - 1)) • ∑ j ∈ rowSupport H i,
        (∏ k ∈ (rowSupport H i).erase j, x k) • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hasFDerivAt_parityTerm H x i
  refine (hf1.add hf2).congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [add_apply, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, Real.inner_apply,
    codeConstraintGrad_apply, codeConstraintGradCoord_def]
  have hswap :
      ∑ i : ρ, (2 * (parityProd H i x - 1)) *
        ∑ j ∈ rowSupport H i, (∏ k ∈ (rowSupport H i).erase j, x k) * v j =
      ∑ j : ι, v j * (2 * ∑ i ∈ colSupport H j,
        (parityProd H i x - 1) * ∏ k ∈ (rowSupport H i).erase j, x k) := by
    simp only [Finset.mul_sum]
    have hfilter :
        ∑ i : ρ, ∑ j ∈ rowSupport H i,
          2 * (parityProd H i x - 1) * ((∏ k ∈ (rowSupport H i).erase j, x k) * v j) =
        ∑ i : ρ, ∑ j : ι, if j ∈ rowSupport H i then
          2 * (parityProd H i x - 1) * ((∏ k ∈ (rowSupport H i).erase j, x k) * v j) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hfilter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : ∑ i : ρ, (if j ∈ rowSupport H i then
          2 * (parityProd H i x - 1) * ((∏ k ∈ (rowSupport H i).erase j, x k) * v j) else 0) =
        ∑ i ∈ colSupport H j,
          2 * (parityProd H i x - 1) * ((∏ k ∈ (rowSupport H i).erase j, x k) * v j) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    rw [hcol]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Mathlib gradient of `codeConstraintPoly H` equals `codeConstraintGrad H`. -/
theorem gradient_codeConstraintPoly {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) :
    gradient (codeConstraintPoly H) x = codeConstraintGrad H x :=
  (hasGradientAt_codeConstraintPoly H x).gradient

/-- Paper Eq. (2): coordinate formula for `∇h(x)` at any nonzero coordinate `x k ≠ 0`. -/
theorem gradient_codeConstraintPoly_apply_ne_zero {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) (k : ι) (hxk : x k ≠ 0) :
    gradient (codeConstraintPoly H) x k =
      4 * (x k ^ 2 - 1) * x k +
        (2 / x k) * ∑ i ∈ colSupport H k, (parityProd H i x ^ 2 - parityProd H i x) := by
  classical
  rw [gradient_codeConstraintPoly, codeConstraintGrad_apply, codeConstraintGradCoord_def]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hkA : k ∈ rowSupport H i := mem_colSupport_iff_mem_rowSupport.mp hi
  have hprod : x k * ∏ j ∈ (rowSupport H i).erase k, x j = parityProd H i x := by
    rw [parityProd_def]; exact Finset.mul_prod_erase (rowSupport H i) x hkA
  have herase : ∏ j ∈ (rowSupport H i).erase k, x j = parityProd H i x / x k :=
    eq_div_of_mul_eq hxk (by rw [mul_comm, hprod])
  rw [herase]
  field_simp [hxk]

end Gradient

section StationaryPoints

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

/-- Every bipolar codeword `x ∈ bipolarCode H` is a stationary point of `codeConstraintPoly H`. -/
theorem gradient_codeConstraintPoly_eq_zero_of_mem {H : Matrix ρ ι (ZMod 2)}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ bipolarCode H) :
    gradient (codeConstraintPoly H) x = 0 := by
  classical
  rw [gradient_codeConstraintPoly]
  ext k
  rw [codeConstraintGrad_apply, codeConstraintGradCoord_def, PiLp.zero_apply]
  simp [sq_eq_one_of_mem_bipolarCode hx k, parityProd_sub_one_eq_zero_of_mem hx]

/-- Every codeword `x ∈ bipolarCode H` is a fixed point of `codeProxOp H γ`. -/
theorem codeProxOp_eq_self_of_mem {H : Matrix ρ ι (ZMod 2)} (γ : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ bipolarCode H) :
    codeProxOp H γ x = x := by
  rw [codeProxOp_def, gradient_codeConstraintPoly_eq_zero_of_mem hx, smul_zero, sub_zero]

/-- A non-codeword bipolar vector `x ∈ {1, -1}^ι \ bipolarCode H` is never a stationary point. -/
theorem gradient_codeConstraintPoly_ne_zero_of_bipolar_not_mem {H : Matrix ρ ι (ZMod 2)}
    {x : EuclideanSpace ℝ ι} (hbip : ∀ j, x j = 1 ∨ x j = -1) (hnot : x ∉ bipolarCode H) :
    gradient (codeConstraintPoly H) x ≠ 0 := by
  have hsq : ∀ j, x j ^ 2 = 1 := fun j ↦ by rcases hbip j with h | h <;> simp [h]
  choose u hu using fun j ↦ exists_bipolar_eq_of_sq_eq_one (hsq j)
  have hvec : bipolarVec u = x := by ext j; simp [hu j]
  have hnotQ : ¬ ∀ i, parityProd H i x = 1 := by
    intro hall; apply hnot
    rw [← hvec, bipolarVec_mem_bipolarCode_iff]
    exact fun i ↦ by simpa [hvec] using hall i
  push Not at hnotQ
  rcases hnotQ with ⟨i, hi_ne⟩
  have hQsq : ∀ i' : ρ, parityProd H i' x ^ 2 = 1 := fun i' ↦ by
    rw [parityProd_def, ← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ ↦ hsq j
  have hQ_neg : parityProd H i x = -1 := (sq_eq_one_iff.mp (hQsq i)).resolve_left hi_ne
  have hne : (rowSupport H i).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    linarith [show parityProd H i x = 1 by rw [parityProd_def, hempty, Finset.prod_empty]]
  rcases hne with ⟨k, hk⟩
  have hik : i ∈ colSupport H k := mem_colSupport_iff_mem_rowSupport.mpr hk
  have hxk_ne : x k ≠ 0 := by rcases hbip k with h | h <;> simp [h]
  have hgradk : gradient (codeConstraintPoly H) x k =
      (2 / x k) * ∑ i' ∈ colSupport H k, (parityProd H i' x ^ 2 - parityProd H i' x) := by
    rw [gradient_codeConstraintPoly_apply_ne_zero H x k hxk_ne, hsq k]; ring
  have hnonneg : ∀ i' ∈ colSupport H k, 0 ≤ parityProd H i' x ^ 2 - parityProd H i' x := by
    intro i' _; rcases sq_eq_one_iff.mp (hQsq i') with h1 | hm1 <;> linarith [hQsq i']
  have hterm_i : parityProd H i x ^ 2 - parityProd H i x = 2 := by rw [hQ_neg]; ring
  have hsum_pos : 0 < ∑ i' ∈ colSupport H k, (parityProd H i' x ^ 2 - parityProd H i' x) := by
    linarith [Finset.single_le_sum hnonneg hik]
  intro hzero
  have hnz : gradient (codeConstraintPoly H) x k ≠ 0 := by
    rw [hgradk]; exact mul_ne_zero (div_ne_zero two_ne_zero hxk_ne) (ne_of_gt hsum_pos)
  exact hnz (by simp [hzero])

/-- `0` is a stationary point of `codeConstraintPoly H` iff no parity-check row has weight `1`. -/
theorem gradient_codeConstraintPoly_zero_iff (H : Matrix ρ ι (ZMod 2)) :
    gradient (codeConstraintPoly H) (0 : EuclideanSpace ℝ ι) = 0 ↔
      ∀ i : ρ, (rowSupport H i).card ≠ 1 := by
  classical
  have hcoord : ∀ k : ι, gradient (codeConstraintPoly H) (0 : EuclideanSpace ℝ ι) k =
      -2 * ∑ i ∈ colSupport H k, if (rowSupport H i).card = 1 then (1 : ℝ) else 0 := by
    intro k
    rw [gradient_codeConstraintPoly, codeConstraintGrad_apply, codeConstraintGradCoord_def]
    have h0k : (0 : EuclideanSpace ℝ ι) k = 0 := by simp
    have hsum : ∑ i ∈ colSupport H k,
        (parityProd H i (0 : EuclideanSpace ℝ ι) - 1) *
          ∏ j ∈ (rowSupport H i).erase k, (0 : EuclideanSpace ℝ ι) j =
        ∑ i ∈ colSupport H k, if (rowSupport H i).card = 1 then (-1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hk : k ∈ rowSupport H i := mem_colSupport_iff_mem_rowSupport.mp hi
      have hQ0 : parityProd H i (0 : EuclideanSpace ℝ ι) = 0 := by
        rw [parityProd_def]; exact Finset.prod_eq_zero hk h0k
      rw [hQ0, zero_sub]
      by_cases hcard : (rowSupport H i).card = 1
      · have he : (rowSupport H i).erase k = ∅ :=
          Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hk, hcard])
        simp [hcard, he]
      · have hpos : 0 < (rowSupport H i).card := Finset.card_pos.mpr ⟨k, hk⟩
        have hne : ((rowSupport H i).erase k).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk]; omega)
        rcases hne with ⟨j, hj⟩
        have hp0 : (∏ j' ∈ (rowSupport H i).erase k, (0 : EuclideanSpace ℝ ι) j') = 0 :=
          Finset.prod_eq_zero hj (by simp)
        rw [hp0, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hcard]
    rw [hsum, h0k, zero_pow (by decide), zero_sub, mul_zero, zero_add,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  constructor
  · intro hzero i hcard
    have hpos : 0 < (rowSupport H i).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
    have hik : i ∈ colSupport H k := mem_colSupport_iff_mem_rowSupport.mpr hk
    have hk0 : gradient (codeConstraintPoly H) (0 : EuclideanSpace ℝ ι) k = 0 := by simp [hzero]
    rw [hcoord k] at hk0
    have hsum0 : (∑ i' ∈ colSupport H k,
        if (rowSupport H i').card = 1 then (1 : ℝ) else 0) = 0 := by linarith
    have hle := Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num :
      ∀ i' ∈ colSupport H k, (0 : ℝ) ≤ if (rowSupport H i').card = 1 then 1 else 0) hik
    rw [hsum0] at hle
    simp [hcard] at hle
    linarith
  · intro hno1
    ext k
    rw [PiLp.zero_apply, hcoord k, Finset.sum_eq_zero fun i _ ↦ by simp [hno1 i], mul_zero]

/-- If every parity-check row of `H` has weight at least `2`, then `0` is a stationary point. -/
theorem gradient_codeConstraintPoly_zero_eq_zero_of_two_le {H : Matrix ρ ι (ZMod 2)}
    (hH : ∀ i : ρ, 2 ≤ (rowSupport H i).card) :
    gradient (codeConstraintPoly H) (0 : EuclideanSpace ℝ ι) = 0 :=
  (gradient_codeConstraintPoly_zero_iff H).mpr fun i ↦ by have := hH i; omega

/-- Exact gradient value `-2` at `0` for the single-row weight-1 parity-check matrix `H = [1]`. -/
theorem weight_one_parity_gradient_zero_apply :
    let H : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1
    gradient (codeConstraintPoly H) 0 0 = -2 := by
  intro H
  rw [gradient_codeConstraintPoly, codeConstraintGrad_apply, codeConstraintGradCoord_def]
  have hrow : rowSupport H 0 = Finset.univ := by ext j; simp [H, Subsingleton.elim j 0]
  have hcol : colSupport H 0 = Finset.univ := by ext i; simp [H, Subsingleton.elim i 0]
  have hQ : parityProd H 0 (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [parityProd_def, hrow, Fin.prod_univ_one]; simp
  simp [hcol, hrow, hQ]

/-- Counterexample to the paper's general claim in Sec. 2.3: for `H = [1]`, `∇h(0) ≠ 0`. -/
theorem exists_weight_one_parity_gradient_zero_ne_zero :
    let H : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1
    gradient (codeConstraintPoly H) 0 ≠ 0 := by
  intro H hzero
  have hval := weight_one_parity_gradient_zero_apply
  have h0 : gradient (codeConstraintPoly H) 0 0 = 0 := by simp [hzero]
  linarith

end StationaryPoints

section RepetitionCode

/-- Explicit formula (Eq. 4) for `codeConstraintPoly rep2ParityCheck`. -/
theorem codeConstraintPoly_rep2ParityCheck (x : EuclideanSpace ℝ (Fin 2)) :
    codeConstraintPoly rep2ParityCheck x =
      (x 0 ^ 2 - 1) ^ 2 + (x 1 ^ 2 - 1) ^ 2 + (x 0 * x 1 - 1) ^ 2 := by
  rw [codeConstraintPoly_def, Fin.sum_univ_two, Fin.sum_univ_one]
  have hrow : rowSupport rep2ParityCheck 0 = Finset.univ := by
    ext j; simp [rep2ParityCheck_apply]
  rw [parityProd_def, hrow, Fin.prod_univ_two]

/-- First coordinate of `∇h(x)` for `rep2ParityCheck` (Eq. 4). -/
theorem gradient_rep2ParityCheck_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (codeConstraintPoly rep2ParityCheck) x 0 =
      4 * (x 0 ^ 2 - 1) * x 0 + 2 * (x 0 * x 1 - 1) * x 1 := by
  rw [gradient_codeConstraintPoly, codeConstraintGrad_apply, codeConstraintGradCoord_def]
  have hcol : colSupport rep2ParityCheck 0 = Finset.univ := by
    ext i; simp [rep2ParityCheck_apply, Subsingleton.elim i 0]
  have hrow : rowSupport rep2ParityCheck 0 = Finset.univ := by
    ext j; simp [rep2ParityCheck_apply]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [hcol, Fin.sum_univ_one, parityProd_def, hrow, herase, Fin.prod_univ_two,
    Finset.prod_singleton]
  ring

/-- Second coordinate of `∇h(x)` for `rep2ParityCheck` (Eq. 4). -/
theorem gradient_rep2ParityCheck_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (codeConstraintPoly rep2ParityCheck) x 1 =
      4 * (x 1 ^ 2 - 1) * x 1 + 2 * (x 0 * x 1 - 1) * x 0 := by
  rw [gradient_codeConstraintPoly, codeConstraintGrad_apply, codeConstraintGradCoord_def]
  have hcol : colSupport rep2ParityCheck 1 = Finset.univ := by
    ext i; simp [rep2ParityCheck_apply, Subsingleton.elim i 0]
  have hrow : rowSupport rep2ParityCheck 0 = Finset.univ := by
    ext j; simp [rep2ParityCheck_apply]
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [hcol, Fin.sum_univ_one, parityProd_def, hrow, herase, Fin.prod_univ_two,
    Finset.prod_singleton]
  ring

/-- The all-ones codeword `(1, 1)` for `rep2ParityCheck`. -/
def rep2One : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)

/-- Unfolding lemma for `rep2One`. -/
theorem rep2One_def : rep2One = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

@[simp]
theorem rep2One_apply (j : Fin 2) : rep2One j = 1 := by rfl

/-- The all-minus-ones codeword `(-1, -1)` for `rep2ParityCheck`. -/
def rep2NegOne : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ -1)

/-- Unfolding lemma for `rep2NegOne`. -/
theorem rep2NegOne_def : rep2NegOne = WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) := by rfl

@[simp]
theorem rep2NegOne_apply (j : Fin 2) : rep2NegOne j = -1 := by rfl

/-- The saddle stationary point `(1/√3, -1/√3)` for `rep2ParityCheck`. -/
def rep2SaddlePos : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 1 / Real.sqrt 3 else -1 / Real.sqrt 3)

/-- Unfolding lemma for `rep2SaddlePos`. -/
theorem rep2SaddlePos_def :
    rep2SaddlePos =
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 1 / Real.sqrt 3 else -1 / Real.sqrt 3) := by
  rfl

@[simp]
theorem rep2SaddlePos_zero : rep2SaddlePos 0 = 1 / Real.sqrt 3 := by simp [rep2SaddlePos_def]

@[simp]
theorem rep2SaddlePos_one : rep2SaddlePos 1 = -1 / Real.sqrt 3 := by simp [rep2SaddlePos_def]

/-- The saddle stationary point `(-1/√3, 1/√3)` for `rep2ParityCheck`. -/
def rep2SaddleNeg : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then -1 / Real.sqrt 3 else 1 / Real.sqrt 3)

/-- Unfolding lemma for `rep2SaddleNeg`. -/
theorem rep2SaddleNeg_def :
    rep2SaddleNeg =
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then -1 / Real.sqrt 3 else 1 / Real.sqrt 3) := by
  rfl

@[simp]
theorem rep2SaddleNeg_zero : rep2SaddleNeg 0 = -1 / Real.sqrt 3 := by simp [rep2SaddleNeg_def]

@[simp]
theorem rep2SaddleNeg_one : rep2SaddleNeg 1 = 1 / Real.sqrt 3 := by simp [rep2SaddleNeg_def]

/-- `rep2One` belongs to `bipolarCode rep2ParityCheck`. -/
theorem rep2One_mem_bipolarCode : rep2One ∈ bipolarCode rep2ParityCheck := by
  simpa [rep2One_def] using ones_mem_bipolarCode rep2ParityCheck

/-- `rep2NegOne` belongs to `bipolarCode rep2ParityCheck`. -/
theorem rep2NegOne_mem_bipolarCode : rep2NegOne ∈ bipolarCode rep2ParityCheck := by
  refine mem_bipolarCode_iff.mpr ⟨fun _ ↦ 1, ?_, ?_⟩
  · ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Matrix.mulVec, dotProduct, rep2ParityCheck_apply, Fin.sum_univ_two,
      mul_one, Pi.zero_apply]
    decide
  · ext j; simp

private theorem fin2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · exact h0
  · have hk : k = 0 := Subsingleton.elim k 0; subst hk; exact h1

/-- Complete classification of all 5 stationary points of `codeConstraintPoly rep2ParityCheck`. -/
theorem gradient_rep2ParityCheck_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (codeConstraintPoly rep2ParityCheck) x = 0 ↔
      x = rep2One ∨ x = rep2NegOne ∨ x = 0 ∨ x = rep2SaddlePos ∨ x = rep2SaddleNeg := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hgrad
    have h0 : 4 * (x 0 ^ 2 - 1) * x 0 + 2 * (x 0 * x 1 - 1) * x 1 = 0 := by
      rw [← gradient_rep2ParityCheck_zero x, hgrad, PiLp.zero_apply]
    have h1 : 4 * (x 1 ^ 2 - 1) * x 1 + 2 * (x 0 * x 1 - 1) * x 0 = 0 := by
      rw [← gradient_rep2ParityCheck_one x, hgrad, PiLp.zero_apply]
    have hfactor : 4 * (x 0 ^ 2 - x 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 - 1) = 0 := by
      linear_combination x 0 * h0 - x 1 * h1
    rcases mul_eq_zero.mp hfactor with hdiff | hcircle
    · rcases mul_eq_zero.mp (by linear_combination hdiff / 4 : (x 0 - x 1) * (x 0 + x 1) = 0) with
        heq | hneg
      · have hx1 : x 1 = x 0 := by linarith
        rw [hx1] at h0
        have hcubic : 6 * x 0 * (x 0 - 1) * (x 0 + 1) = 0 := by linear_combination h0
        rcases mul_eq_zero.mp hcubic with h01 | hx0p1
        · rcases mul_eq_zero.mp h01 with h6x | hx0m1
          · have hx0 : x 0 = 0 := by linarith
            right; right; left; exact fin2_ext hx0 (by simp [hx1, hx0])
          · have hx0 : x 0 = 1 := by linarith
            left; exact fin2_ext (by simp [hx0]) (by simp [hx1, hx0])
        · have hx0 : x 0 = -1 := by linarith
          right; left; exact fin2_ext (by simp [hx0]) (by simp [hx1, hx0])
      · have hx1 : x 1 = -x 0 := by linarith
        rw [hx1] at h0
        have hcubic : 2 * x 0 * (3 * x 0 ^ 2 - 1) = 0 := by linear_combination h0
        rcases mul_eq_zero.mp hcubic with h2x | h3x
        · have hx0 : x 0 = 0 := by linarith
          right; right; left; exact fin2_ext hx0 (by simp [hx1, hx0])
        · have hdiffsq : (x 0 - 1 / Real.sqrt 3) * (x 0 + 1 / Real.sqrt 3) = 0 := by
            have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hsqrt3_sq]
            linear_combination h3x / 3 - h13
          rcases mul_eq_zero.mp hdiffsq with hp | hm
          · have hx0 : x 0 = 1 / Real.sqrt 3 := by linarith
            right; right; right; left
            exact fin2_ext (by simp [hx0]) (by simp [hx1, hx0]; ring)
          · have hx0 : x 0 = -1 / Real.sqrt 3 := by rw [neg_div]; linarith
            right; right; right; right
            exact fin2_ext (by simp [hx0]) (by simp [hx1, hx0]; ring)
    · have hc0 : -2 * x 1 * (x 0 * x 1 + 1) = 0 := by linear_combination h0 - 4 * x 0 * hcircle
      have hc1 : -2 * x 0 * (x 0 * x 1 + 1) = 0 := by linear_combination h1 - 4 * x 1 * hcircle
      by_cases huv : x 0 * x 1 + 1 = 0
      · have hneg_sq : (x 0 + x 1) ^ 2 = -1 := by linear_combination hcircle + 2 * huv
        nlinarith [sq_nonneg (x 0 + x 1)]
      · have hx0 : x 0 = 0 := (mul_eq_zero.mp hc1).elim (fun h ↦ by linarith) (fun h ↦ absurd h huv)
        have hx1 : x 1 = 0 := (mul_eq_zero.mp hc0).elim (fun h ↦ by linarith) (fun h ↦ absurd h huv)
        nlinarith [hcircle]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact gradient_codeConstraintPoly_eq_zero_of_mem rep2One_mem_bipolarCode
    · exact gradient_codeConstraintPoly_eq_zero_of_mem rep2NegOne_mem_bipolarCode
    · exact fin2_ext (by rw [gradient_rep2ParityCheck_zero]; simp)
        (by rw [gradient_rep2ParityCheck_one]; simp)
    · refine fin2_ext ?_ ?_
      · rw [gradient_rep2ParityCheck_zero, rep2SaddlePos_zero, rep2SaddlePos_one, PiLp.zero_apply]
        field_simp [hsqrt3_pos.ne']; nlinarith [hsqrt3_sq]
      · rw [gradient_rep2ParityCheck_one, rep2SaddlePos_zero, rep2SaddlePos_one, PiLp.zero_apply]
        field_simp [hsqrt3_pos.ne']; nlinarith [hsqrt3_sq]
    · refine fin2_ext ?_ ?_
      · rw [gradient_rep2ParityCheck_zero, rep2SaddleNeg_zero, rep2SaddleNeg_one, PiLp.zero_apply]
        field_simp [hsqrt3_pos.ne']; nlinarith [hsqrt3_sq]
      · rw [gradient_rep2ParityCheck_one, rep2SaddleNeg_zero, rep2SaddleNeg_one, PiLp.zero_apply]
        field_simp [hsqrt3_pos.ne']; nlinarith [hsqrt3_sq]

/-- Counterexample to the paper's claim of 3 stationary points in Sec. 2.4:
`rep2SaddlePos = (1/√3, -1/√3)` is stationary and distinct from `(1, 1)`, `(-1, -1)`, and `0`. -/
theorem rep2SaddlePos_is_stationary_and_distinct :
    gradient (codeConstraintPoly rep2ParityCheck) rep2SaddlePos = 0 ∧
      rep2SaddlePos ≠ rep2One ∧ rep2SaddlePos ≠ rep2NegOne ∧ rep2SaddlePos ≠ 0 := by
  have hstat : gradient (codeConstraintPoly rep2ParityCheck) rep2SaddlePos = 0 :=
    (gradient_rep2ParityCheck_eq_zero_iff rep2SaddlePos).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < rep2SaddlePos 0 := by rw [rep2SaddlePos_zero]; exact div_pos one_pos (by linarith)
  have hlt1 : rep2SaddlePos 0 < 1 := by
    rw [rep2SaddlePos_zero]; exact (div_lt_one (by linarith)).mpr hsqrt3_gt1
  refine ⟨hstat, ?_, ?_, ?_⟩
  · intro h; have h0 : rep2SaddlePos 0 = rep2One 0 := by simp [h]
    rw [rep2One_apply] at h0; linarith
  · intro h; have h0 : rep2SaddlePos 0 = rep2NegOne 0 := by simp [h]
    rw [rep2NegOne_apply] at h0; linarith
  · intro h; have h0 : rep2SaddlePos 0 = 0 := by simp [h]
    linarith

/-- `(0, 0)` is a strict local maximum of `codeConstraintPoly rep2ParityCheck` on `0 < ‖x‖ < 1`. -/
theorem isStrictLocalMax_rep2_zero {x : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < ‖x‖)
    (hlt : ‖x‖ < 1) :
    codeConstraintPoly rep2ParityCheck x < codeConstraintPoly rep2ParityCheck 0 := by
  rw [codeConstraintPoly_rep2ParityCheck x, codeConstraintPoly_rep2ParityCheck 0]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_sub, neg_sq, mul_zero]
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hid :
      (x 0 ^ 2 - 1) ^ 2 + (x 1 ^ 2 - 1) ^ 2 + (x 0 * x 1 - 1) ^ 2 =
        3 + (x 0 ^ 2 + x 1 ^ 2) ^ 2 - (x 0 ^ 2 + x 1 ^ 2) -
          x 0 ^ 2 * x 1 ^ 2 - (x 0 + x 1) ^ 2 := by ring
  rw [hid, ← hnorm_sq]
  have hr2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hpos
  have hr2_lt : ‖x‖ ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg (x 0 * x 1), sq_nonneg (x 0 + x 1)]

private theorem rep2_saddle_down_ident (s t : ℝ) (hs : s ^ 2 = 1 / 3) :
    ((s + t) ^ 2 - 1) ^ 2 + ((-s + t) ^ 2 - 1) ^ 2 + ((s + t) * (-s + t) - 1) ^ 2 =
      8 / 3 - t ^ 2 * (8 / 3 - 3 * t ^ 2) := by
  linear_combination (3 * s ^ 2 - 1 + 10 * t ^ 2) * hs

/-- `rep2SaddlePos = (1/√3, -1/√3)` is a strict saddle point of `codeConstraintPoly rep2ParityCheck`
with both strictly lower and strictly higher values in every neighborhood. -/
theorem isSaddle_rep2SaddlePos :
    ∀ δ > 0,
      (∃ y ∈ Metric.ball rep2SaddlePos δ,
        codeConstraintPoly rep2ParityCheck y <
          codeConstraintPoly rep2ParityCheck rep2SaddlePos) ∧
      (∃ z ∈ Metric.ball rep2SaddlePos δ,
        codeConstraintPoly rep2ParityCheck rep2SaddlePos <
          codeConstraintPoly rep2ParityCheck z) := by
  intro δ hδ
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < 1 / Real.sqrt 3 := div_pos one_pos hsqrt3_pos
  have hs_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hval : codeConstraintPoly rep2ParityCheck rep2SaddlePos = 8 / 3 := by
    rw [codeConstraintPoly_rep2ParityCheck, rep2SaddlePos_zero, rep2SaddlePos_one,
      show (-1 / Real.sqrt 3 : ℝ) = -(1 / Real.sqrt 3) by ring]
    simpa using rep2_saddle_down_ident (1 / Real.sqrt 3) 0 hs_sq
  set t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have ht_le_half_delta : t ≤ δ / 2 := min_le_left _ _
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  let y : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 1 / Real.sqrt 3 + t else -1 / Real.sqrt 3 + t)
  let z : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 1 / Real.sqrt 3 + t else -(1 / Real.sqrt 3 + t))
  have hy0 : y 0 = 1 / Real.sqrt 3 + t := rfl
  have hy1 : y 1 = -1 / Real.sqrt 3 + t := rfl
  have hz0 : z 0 = 1 / Real.sqrt 3 + t := rfl
  have hz1 : z 1 = -(1 / Real.sqrt 3 + t) := rfl
  refine ⟨⟨y, ?_, ?_⟩, ⟨z, ?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hnsq : ‖y - rep2SaddlePos‖ ^ 2 = 2 * t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hy0, hy1, Real.norm_eq_abs, sq_abs]; ring
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by nlinarith)
  · rw [hval, codeConstraintPoly_rep2ParityCheck, hy0, hy1,
      show -1 / Real.sqrt 3 + t = -(1 / Real.sqrt 3) + t by ring,
      rep2_saddle_down_ident (1 / Real.sqrt 3) t hs_sq]
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hcoeff : 0 < 8 / 3 - 3 * t ^ 2 := by nlinarith
    nlinarith
  · rw [Metric.mem_ball, dist_eq_norm]
    have hnsq : ‖z - rep2SaddlePos‖ ^ 2 = 2 * t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hz0, hz1, Real.norm_eq_abs, sq_abs]; ring
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by nlinarith)
  · rw [hval, codeConstraintPoly_rep2ParityCheck, hz0, hz1,
      show ((1 / Real.sqrt 3 + t) ^ 2 - 1) ^ 2 + ((-(1 / Real.sqrt 3 + t)) ^ 2 - 1) ^ 2 +
        ((1 / Real.sqrt 3 + t) * -(1 / Real.sqrt 3 + t) - 1) ^ 2 =
        8 / 3 + 3 * ((1 / Real.sqrt 3 + t) ^ 2 - 1 / 3) ^ 2 by ring]
    linarith [sq_pos_of_pos (sub_pos.mpr (by nlinarith : 1 / 3 < (1 / Real.sqrt 3 + t) ^ 2))]

end RepetitionCode

section PullIn

private def onesVec (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))

private theorem onesVec_apply {ι : Type*} (j : ι) : onesVec ι j = 1 := rfl

private def hadamardMul {ι : Type*} (c x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ c j * x j)

private theorem hadamardMul_def {ι : Type*} (c x : EuclideanSpace ℝ ι) :
    hadamardMul c x = WithLp.toLp 2 (fun j ↦ c j * x j) := rfl

private theorem hadamardMul_apply {ι : Type*} (c x : EuclideanSpace ℝ ι) (j : ι) :
    hadamardMul c x j = c j * x j := rfl

private theorem hadamardMul_sub {ι : Type*} (c x y : EuclideanSpace ℝ ι) :
    hadamardMul c (x - y) = hadamardMul c x - hadamardMul c y := by
  ext j; simp [hadamardMul_apply, mul_sub]

private theorem norm_hadamardMul_eq {ρ ι : Type*} [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {c : EuclideanSpace ℝ ι} (hc : c ∈ bipolarCode H) (x : EuclideanSpace ℝ ι) :
    ‖hadamardMul c x‖ = ‖x‖ := by
  have hsq : ‖hadamardMul c x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hadamardMul_apply, Real.norm_eq_abs, sq_abs, mul_pow,
      sq_eq_one_of_mem_bipolarCode hc j]
  nlinarith [norm_nonneg (hadamardMul c x), norm_nonneg x]

private theorem hadamardMul_self_eq_onesVec {ρ ι : Type*} [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {c : EuclideanSpace ℝ ι} (hc : c ∈ bipolarCode H) :
    hadamardMul c c = onesVec ι := by
  ext j
  simp only [hadamardMul_apply, onesVec_apply]
  rw [← sq]
  exact sq_eq_one_of_mem_bipolarCode hc j

private theorem gradient_hadamardMul {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    {H : Matrix ρ ι (ZMod 2)} {c : EuclideanSpace ℝ ι} (hc : c ∈ bipolarCode H)
    (x : EuclideanSpace ℝ ι) :
    gradient (codeConstraintPoly H) (hadamardMul c x) =
      hadamardMul c (gradient (codeConstraintPoly H) x) := by
  classical
  ext k
  simp only [hadamardMul_apply, gradient_codeConstraintPoly, codeConstraintGrad_apply,
    codeConstraintGradCoord_def]
  have hck2 : c k ^ 2 = 1 := sq_eq_one_of_mem_bipolarCode hc k
  have hterm1 : 4 * ((c k * x k) ^ 2 - 1) * (c k * x k) = c k * (4 * (x k ^ 2 - 1) * x k) := by
    rw [mul_pow, hck2, one_mul]; ring
  have hterm2 :
      2 * ∑ i ∈ colSupport H k, (parityProd H i (hadamardMul c x) - 1) *
          ∏ j ∈ (rowSupport H i).erase k, (c j * x j) =
      c k * (2 * ∑ i ∈ colSupport H k,
        (parityProd H i x - 1) * ∏ j ∈ (rowSupport H i).erase k, x j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hkA : k ∈ rowSupport H i := mem_colSupport_iff_mem_rowSupport.mp hi
    have hQc : parityProd H i c = 1 := sub_eq_zero.mp (parityProd_sub_one_eq_zero_of_mem hc i)
    have hQcx : parityProd H i (hadamardMul c x) = parityProd H i x := by
      simp only [parityProd_def, hadamardMul_apply]
      rw [Finset.prod_mul_distrib (f := fun j ↦ c j) (g := fun j ↦ x j),
        ← parityProd_def, ← parityProd_def, hQc, one_mul]
    have herase_c : ∏ j ∈ (rowSupport H i).erase k, c j = c k := by
      have hmul : c k * ∏ j ∈ (rowSupport H i).erase k, c j = 1 := by
        rw [Finset.mul_prod_erase (rowSupport H i) c hkA, ← parityProd_def, hQc]
      calc
        ∏ j ∈ (rowSupport H i).erase k, c j
            = c k * (c k * ∏ j ∈ (rowSupport H i).erase k, c j) := by
                rw [← mul_assoc, ← sq, hck2, one_mul]
        _ = c k := by rw [hmul, mul_one]
    have hprod_cx : ∏ j ∈ (rowSupport H i).erase k, (c j * x j) =
        (∏ j ∈ (rowSupport H i).erase k, c j) * ∏ j ∈ (rowSupport H i).erase k, x j :=
      Finset.prod_mul_distrib
    rw [hQcx, hprod_cx, herase_c]; ring
  rw [hterm1, hterm2, ← mul_add]

private theorem codeProxOp_hadamardMul {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    {H : Matrix ρ ι (ZMod 2)} {c : EuclideanSpace ℝ ι} (hc : c ∈ bipolarCode H) (η : ℝ)
    (x : EuclideanSpace ℝ ι) :
    codeProxOp H η (hadamardMul c x) = hadamardMul c (codeProxOp H η x) := by
  ext k; simp [codeProxOp_def, gradient_hadamardMul hc x, hadamardMul_apply]; ring

private theorem quadratic_lower_bound_onesVec {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) {w : EuclideanSpace ℝ ι} (hw : ‖w - onesVec ι‖ ≤ 1 / 2) :
    (9 / 4 : ℝ) * ‖w - onesVec ι‖ ^ 2 ≤ codeConstraintPoly H w := by
  rw [codeConstraintPoly_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have hsum_nonneg : 0 ≤ ∑ i : ρ, (parityProd H i w - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm : ∀ j : ι, (9 / 4 : ℝ) * ‖(w - onesVec ι) j‖ ^ 2 ≤ (w j ^ 2 - 1) ^ 2 := fun j ↦ by
    have hcoord : |w j - 1| ≤ 1 / 2 := by
      simpa [Real.norm_eq_abs, onesVec_apply] using (PiLp.norm_apply_le (w - onesVec ι) j).trans hw
    have hwj_ge : (1 / 2 : ℝ) ≤ w j := by linarith [abs_le.mp hcoord]
    have h94 : (9 / 4 : ℝ) ≤ (w j + 1) ^ 2 := by nlinarith
    have hsq_eq : ‖(w - onesVec ι) j‖ ^ 2 = (w j - 1) ^ 2 := by
      simp [Real.norm_eq_abs, sq_abs, onesVec_apply]
    rw [hsq_eq, show (w j ^ 2 - 1) ^ 2 = (w j - 1) ^ 2 * (w j + 1) ^ 2 by ring,
      mul_comm (9 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left h94 (sq_nonneg _)
  linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j]

/-- Quadratic lower bound around every codeword `c ∈ bipolarCode H`:
for `‖x - c‖ ≤ 1/2`, `(9/4) ‖x - c‖^2 ≤ codeConstraintPoly H x`. -/
theorem quadratic_lower_bound_codeConstraintPoly {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    {H : Matrix ρ ι (ZMod 2)} {c : EuclideanSpace ℝ ι} (hc : c ∈ bipolarCode H)
    {x : EuclideanSpace ℝ ι} (hx : ‖x - c‖ ≤ 1 / 2) :
    (9 / 4 : ℝ) * ‖x - c‖ ^ 2 ≤ codeConstraintPoly H x := by
  have hnorm : ‖hadamardMul c x - onesVec ι‖ = ‖x - c‖ := by
    rw [← hadamardMul_self_eq_onesVec hc, ← hadamardMul_sub, norm_hadamardMul_eq hc]
  have hlb := quadratic_lower_bound_onesVec H (hnorm.le.trans hx)
  rwa [hnorm, hadamardMul_def, codeConstraintPoly_hadamard_eq hc] at hlb

/-- Local strict-minimum property at `rep2One` for `codeConstraintPoly rep2ParityCheck`. -/
theorem isStrictLocalMin_rep2One {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x - rep2One‖ ≤ 1 / 2) :
    (9 / 4 : ℝ) * ‖x - rep2One‖ ^ 2 ≤ codeConstraintPoly rep2ParityCheck x :=
  quadratic_lower_bound_codeConstraintPoly rep2One_mem_bipolarCode hx

/-- Local strict-minimum property at `rep2NegOne` for `codeConstraintPoly rep2ParityCheck`. -/
theorem isStrictLocalMin_rep2NegOne {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - rep2NegOne‖ ≤ 1 / 2) :
    (9 / 4 : ℝ) * ‖x - rep2NegOne‖ ^ 2 ≤ codeConstraintPoly rep2ParityCheck x :=
  quadratic_lower_bound_codeConstraintPoly rep2NegOne_mem_bipolarCode hx

private theorem abs_sum_le_card_mul {κ : Type*} (s : Finset κ) (f : κ → ℝ) {B : ℝ}
    (hf : ∀ i ∈ s, |f i| ≤ B) : |∑ i ∈ s, f i| ≤ (s.card : ℝ) * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum hf).trans_eq (by simp)

private theorem norm_sq_le_of_coord_abs_le {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι}
    {C : ℝ} (hx : ∀ k, |x k| ≤ C) : ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ k ∈ (Finset.univ : Finset ι), ‖x k‖ ^ 2 ≤ C ^ 2 := fun k _ ↦ by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx k) 2
  exact (Finset.sum_le_sum hterm).trans_eq (by simp)

private def linearPart {ρ ι : Type*} [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k ↦ 8 * u k + 2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j

private theorem linearPart_apply {ρ ι : Type*} [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    (u : EuclideanSpace ℝ ι) (k : ι) :
    linearPart H u k = 8 * u k + 2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j := rfl

private theorem inner_self_linearPart {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) (u : EuclideanSpace ℝ ι) :
    8 * ‖u‖ ^ 2 ≤ inner ℝ u (linearPart H u) := by
  classical
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
  simp only [Real.inner_apply, linearPart_apply, Real.norm_eq_abs, sq_abs]
  have hswap :
      ∑ k : ι, u k * (2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j) =
      2 * ∑ i : ρ, (∑ j ∈ rowSupport H i, u j) ^ 2 := by
    have h1 :
        ∑ k : ι, u k * (2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j) =
        2 * ∑ k : ι, ∑ i : ρ,
          if k ∈ rowSupport H i then u k * ∑ j ∈ rowSupport H i, u j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    rw [h1, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter,
      show Finset.univ.filter (fun k ↦ k ∈ rowSupport H i) = rowSupport H i by ext k; simp,
      ← Finset.sum_mul, sq]
  have hmain :
      ∑ k : ι, u k * (8 * u k + 2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j) =
      8 * (∑ k : ι, u k ^ 2) + 2 * ∑ i : ρ, (∑ j ∈ rowSupport H i, u j) ^ 2 := by
    calc
      ∑ k : ι, u k * (8 * u k + 2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j)
          = ∑ k : ι, (8 * u k ^ 2 +
              u k * (2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j)) :=
              Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 8 * (∑ k : ι, u k ^ 2) +
            ∑ k : ι, u k * (2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 8 * (∑ k : ι, u k ^ 2) + 2 * ∑ i : ρ, (∑ j ∈ rowSupport H i, u j) ^ 2 := by rw [hswap]
  rw [hmain, Finset.mul_sum]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (∑ j ∈ rowSupport H i, u j)]

private theorem norm_sq_linearPart_le {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) (u : EuclideanSpace ℝ ι) :
    ‖linearPart H u‖ ^ 2 ≤
      ((Fintype.card ι : ℝ) * (8 + 2 * (Fintype.card ρ : ℝ) * (Fintype.card ι : ℝ)) ^ 2) *
        ‖u‖ ^ 2 := by
  set B : ℝ := 8 + 2 * (Fintype.card ρ : ℝ) * (Fintype.card ι : ℝ)
  have hcoord : ∀ k : ι, |linearPart H u k| ≤ B * ‖u‖ := fun k ↦ by
    rw [linearPart_apply]
    have hdu : ∀ j : ι, |u j| ≤ ‖u‖ := fun j ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
    have hsum_j : ∀ i : ρ, |∑ j ∈ rowSupport H i, u j| ≤ (Fintype.card ι : ℝ) * ‖u‖ := fun i ↦
      (abs_sum_le_card_mul _ _ fun j _ ↦ hdu j).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (norm_nonneg u))
    have hsum_i : |∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j| ≤
        (Fintype.card ρ : ℝ) * ((Fintype.card ι : ℝ) * ‖u‖) :=
      (abs_sum_le_card_mul _ _ fun i _ ↦ hsum_j i).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity))
    calc
      |8 * u k + 2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j|
          ≤ 8 * |u k| + 2 * |∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j| := by
              simpa [abs_mul] using
                abs_add_le (8 * u k) (2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j)
      _ ≤ 8 * ‖u‖ + 2 * ((Fintype.card ρ : ℝ) * ((Fintype.card ι : ℝ) * ‖u‖)) := by
            gcongr; exact hdu k
      _ = B * ‖u‖ := by dsimp [B]; ring
  exact (norm_sq_le_of_coord_abs_le hcoord).trans_eq (by ring)

private theorem abs_prod_one_add_le {ι : Type*} (s : Finset ι) {u : ι → ℝ} {r : ℝ}
    (hr1 : r ≤ 1) (hu : ∀ j ∈ s, |u j| ≤ r) : |∏ j ∈ s, (1 + u j)| ≤ (2 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ', abs_mul]
    have htri : |1 + u a| ≤ |1| + |u a| := abs_add_le (1 : ℝ) (u a)
    have hua : |u a| ≤ r := hu a (Finset.mem_insert_self a s)
    have ha_le : |1 + u a| ≤ 2 := by rw [abs_one] at htri; linarith
    exact mul_le_mul ha_le (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
      (abs_nonneg _) (by norm_num)

private theorem abs_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) {u : ι → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu : ∀ j ∈ s, |u j| ≤ r) :
    |∏ j ∈ s, (1 + u j) - 1| ≤ (2 : ℝ) ^ s.card * r := by
  classical
  induction s using Finset.induction with
  | empty => simp [hr0]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hs : ∀ j ∈ s, |u j| ≤ r := fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    have hP := abs_prod_one_add_le s hr1 hs
    have hPm1 := ih hs
    have ha_le := hu a (Finset.mem_insert_self a s)
    rw [show (1 + u a) * (∏ j ∈ s, (1 + u j)) - 1 =
      u a * (∏ j ∈ s, (1 + u j)) + (∏ j ∈ s, (1 + u j) - 1) by ring]
    calc
      |u a * (∏ j ∈ s, (1 + u j)) + (∏ j ∈ s, (1 + u j) - 1)|
          ≤ |u a| * |∏ j ∈ s, (1 + u j)| + |∏ j ∈ s, (1 + u j) - 1| := by
              simpa [abs_mul] using abs_add_le (u a * ∏ j ∈ s, (1 + u j)) _
      _ ≤ r * (2 : ℝ) ^ s.card + (2 : ℝ) ^ s.card * r := by gcongr
      _ = (2 * (2 : ℝ) ^ s.card) * r := by ring

private theorem abs_prod_one_add_sub_linear_le {ι : Type*} (s : Finset ι) {u : ι → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu : ∀ j ∈ s, |u j| ≤ r) :
    |∏ j ∈ s, (1 + u j) - 1 - ∑ j ∈ s, u j| ≤ (2 : ℝ) ^ s.card * r ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [prod_empty, sub_self, sum_empty, abs_zero, card_empty, pow_zero, one_mul]
    exact sq_nonneg r
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hs : ∀ j ∈ s, |u j| ≤ r := fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    have hPm1 := abs_prod_one_add_sub_one_le s hr0 hr1 hs
    have hquad := ih hs
    have ha_le := hu a (Finset.mem_insert_self a s)
    rw [show (1 + u a) * (∏ j ∈ s, (1 + u j)) - 1 - (u a + ∑ j ∈ s, u j) =
      u a * (∏ j ∈ s, (1 + u j) - 1) + (∏ j ∈ s, (1 + u j) - 1 - ∑ j ∈ s, u j) by ring]
    calc
      |u a * (∏ j ∈ s, (1 + u j) - 1) + (∏ j ∈ s, (1 + u j) - 1 - ∑ j ∈ s, u j)|
          ≤ |u a| * |∏ j ∈ s, (1 + u j) - 1| + |∏ j ∈ s, (1 + u j) - 1 - ∑ j ∈ s, u j| := by
              simpa [abs_mul] using abs_add_le (u a * (∏ j ∈ s, (1 + u j) - 1)) _
      _ ≤ r * ((2 : ℝ) ^ s.card * r) + (2 : ℝ) ^ s.card * r ^ 2 := by gcongr
      _ = (2 * (2 : ℝ) ^ s.card) * r ^ 2 := by ring

private theorem norm_grad_sub_linearPart_le {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) {u : EuclideanSpace ℝ ι} (hu1 : ‖u‖ ≤ 1) :
    ‖gradient (codeConstraintPoly H) (onesVec ι + u) - linearPart H u‖ ≤
      ((Fintype.card ι : ℝ) * (16 + 2 * (Fintype.card ρ : ℝ) *
        ((4 : ℝ) ^ Fintype.card ι + (Fintype.card ι : ℝ) * (2 : ℝ) ^ Fintype.card ι))) *
        ‖u‖ ^ 2 := by
  classical
  set n : ℕ := Fintype.card ι
  set m : ℕ := Fintype.card ρ
  set K : ℝ := 16 + 2 * (m : ℝ) * ((4 : ℝ) ^ n + (n : ℝ) * (2 : ℝ) ^ n)
  have hdu : ∀ j : ι, |u j| ≤ ‖u‖ := fun j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
  have hcoord : ∀ k : ι,
      |(gradient (codeConstraintPoly H) (onesVec ι + u) - linearPart H u) k| ≤ K * ‖u‖ ^ 2 := by
    intro k
    rw [PiLp.sub_apply, gradient_codeConstraintPoly, codeConstraintGrad_apply,
      codeConstraintGradCoord_def, linearPart_apply]
    have h1uk : (onesVec ι + u) k = 1 + u k := by simp [onesVec_apply]
    have hsum_sub :
        2 * ∑ i ∈ colSupport H k, (parityProd H i (onesVec ι + u) - 1) *
            ∏ j ∈ (rowSupport H i).erase k, (onesVec ι + u) j -
          2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j =
        2 * ∑ i ∈ colSupport H k, ((parityProd H i (onesVec ι + u) - 1) *
            ∏ j ∈ (rowSupport H i).erase k, (onesVec ι + u) j - ∑ j ∈ rowSupport H i, u j) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsplit :
        4 * ((onesVec ι + u) k ^ 2 - 1) * (onesVec ι + u) k +
          2 * ∑ i ∈ colSupport H k, (parityProd H i (onesVec ι + u) - 1) *
            ∏ j ∈ (rowSupport H i).erase k, (onesVec ι + u) j -
          (8 * u k + 2 * ∑ i ∈ colSupport H k, ∑ j ∈ rowSupport H i, u j) =
        (12 * u k ^ 2 + 4 * u k ^ 3) +
          2 * ∑ i ∈ colSupport H k, ((parityProd H i (onesVec ι + u) - 1) *
            ∏ j ∈ (rowSupport H i).erase k, (onesVec ι + u) j - ∑ j ∈ rowSupport H i, u j) := by
      rw [h1uk]; linarith [hsum_sub]
    rw [hsplit]
    have hpiece1 : |12 * u k ^ 2 + 4 * u k ^ 3| ≤ 16 * ‖u‖ ^ 2 := by
      have huk_le : |u k| ≤ ‖u‖ := hdu k
      have htri : |12 * u k ^ 2 + 4 * u k ^ 3| ≤ 12 * |u k| ^ 2 + 4 * |u k| ^ 3 := by
        calc
          |12 * u k ^ 2 + 4 * u k ^ 3| ≤ |12 * u k ^ 2| + |4 * u k ^ 3| := abs_add_le _ _
          _ = 12 * |u k| ^ 2 + 4 * |u k| ^ 3 := by simp [abs_mul, abs_pow]
      have hpow : 12 * |u k| ^ 2 + 4 * |u k| ^ 3 ≤ 12 * ‖u‖ ^ 2 + 4 * ‖u‖ ^ 3 := by gcongr
      nlinarith [sq_nonneg ‖u‖, hu1]
    have hpiece2_term : ∀ i ∈ colSupport H k,
        |(parityProd H i (onesVec ι + u) - 1) *
            ∏ j ∈ (rowSupport H i).erase k, (onesVec ι + u) j - ∑ j ∈ rowSupport H i, u j| ≤
          ((4 : ℝ) ^ n + (n : ℝ) * (2 : ℝ) ^ n) * ‖u‖ ^ 2 := by
      intro i _
      set s := rowSupport H i
      set s' := s.erase k
      have hPs : parityProd H i (onesVec ι + u) = ∏ j ∈ s, (1 + u j) := by
        rw [parityProd_def]; exact Finset.prod_congr rfl fun j _ ↦ by simp [onesVec_apply]
      have hPs' : ∏ j ∈ s', (onesVec ι + u) j = ∏ j ∈ s', (1 + u j) :=
        Finset.prod_congr rfl fun j _ ↦ by simp [onesVec_apply]
      rw [hPs, hPs']
      set P := ∏ j ∈ s, (1 + u j)
      set P' := ∏ j ∈ s', (1 + u j)
      set S := ∑ j ∈ s, u j
      rw [show (P - 1) * P' - S = (P - 1 - S) * P' + S * (P' - 1) by ring]
      have h2s : (2 : ℝ) ^ s.card ≤ (2 : ℝ) ^ n := by
        gcongr; exacts [by norm_num, Finset.card_le_univ s]
      have h2s' : (2 : ℝ) ^ s'.card ≤ (2 : ℝ) ^ n := by
        gcongr; exacts [by norm_num, Finset.card_le_univ s']
      have hquad : |P - 1 - S| ≤ (2 : ℝ) ^ n * ‖u‖ ^ 2 :=
        (abs_prod_one_add_sub_linear_le s (norm_nonneg u) hu1 fun j _ ↦ hdu j).trans
          (mul_le_mul_of_nonneg_right h2s (sq_nonneg _))
      have hP'b : |P'| ≤ (2 : ℝ) ^ n :=
        (abs_prod_one_add_le s' hu1 fun j _ ↦ hdu j).trans h2s'
      have hP'm1 : |P' - 1| ≤ (2 : ℝ) ^ n * ‖u‖ :=
        (abs_prod_one_add_sub_one_le s' (norm_nonneg u) hu1 fun j _ ↦ hdu j).trans
          (mul_le_mul_of_nonneg_right h2s' (norm_nonneg _))
      have hSb : |S| ≤ (n : ℝ) * ‖u‖ :=
        (abs_sum_le_card_mul s u fun j _ ↦ hdu j).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ s)) (norm_nonneg u))
      have h22 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      calc
        |(P - 1 - S) * P' + S * (P' - 1)|
            ≤ |P - 1 - S| * |P'| + |S| * |P' - 1| := by
                simpa [abs_mul] using abs_add_le ((P - 1 - S) * P') (S * (P' - 1))
        _ ≤ ((2 : ℝ) ^ n * ‖u‖ ^ 2) * (2 : ℝ) ^ n + ((n : ℝ) * ‖u‖) * ((2 : ℝ) ^ n * ‖u‖) := by
              gcongr
        _ = ((4 : ℝ) ^ n + (n : ℝ) * (2 : ℝ) ^ n) * ‖u‖ ^ 2 := by rw [← h22]; ring
    have hsum_abs :=
      (abs_sum_le_card_mul (colSupport H k) _ hpiece2_term).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ (colSupport H k)))
          (by positivity))
    set Rk : ℝ := ∑ i ∈ colSupport H k, ((parityProd H i (onesVec ι + u) - 1) *
      ∏ j ∈ (rowSupport H i).erase k, (onesVec ι + u) j - ∑ j ∈ rowSupport H i, u j)
    have htri2 : |(12 * u k ^ 2 + 4 * u k ^ 3) + 2 * Rk| ≤
        |12 * u k ^ 2 + 4 * u k ^ 3| + 2 * |Rk| := by
      simpa [abs_mul] using abs_add_le (12 * u k ^ 2 + 4 * u k ^ 3) (2 * Rk)
    have hsum_abs' : |Rk| ≤ (m : ℝ) * (((4 : ℝ) ^ n + (n : ℝ) * (2 : ℝ) ^ n) * ‖u‖ ^ 2) :=
      hsum_abs
    linarith [show 16 * ‖u‖ ^ 2 +
      2 * ((m : ℝ) * (((4 : ℝ) ^ n + (n : ℝ) * (2 : ℝ) ^ n) * ‖u‖ ^ 2)) = K * ‖u‖ ^ 2 by
      dsimp [K]; ring]
  have hsq : ‖gradient (codeConstraintPoly H) (onesVec ι + u) - linearPart H u‖ ^ 2 ≤
      ((n : ℝ) * K * ‖u‖ ^ 2) ^ 2 := by
    have h1 := norm_sq_le_of_coord_abs_le hcoord
    have hcard : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) n
    have hK : 0 ≤ K := by positivity
    nlinarith [sq_nonneg K, sq_nonneg (‖u‖ ^ 2)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Uniform local contraction of `codeProxOp H η` around every codeword `c ∈ bipolarCode H`. -/
theorem codeProxOp_contraction_of_mem {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) :
    ∃ δ > 0, ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀, ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ c ∈ bipolarCode H, ∀ x ∈ Metric.closedBall c δ,
        ‖codeProxOp H η x - c‖ ≤ r * ‖x - c‖ := by
  set n : ℕ := Fintype.card ι
  set m : ℕ := Fintype.card ρ
  set C_L : ℝ := max 1 ((n : ℝ) * (8 + 2 * (m : ℝ) * (n : ℝ)) ^ 2)
  set K_R : ℝ := (n : ℝ) * (16 + 2 * (m : ℝ) * ((4 : ℝ) ^ n + (n : ℝ) * (2 : ℝ) ^ n))
  have hCL_pos : 0 < C_L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKR_nonneg : 0 ≤ K_R := by positivity
  refine ⟨min 1 (2 / (K_R + 1)), lt_min one_pos (div_pos two_pos (by linarith)),
    min (8 / C_L) (1 / 4), lt_min (div_pos (by norm_num) hCL_pos) (by norm_num), ?_⟩
  intro η ⟨hη_pos, hη_lt⟩
  refine ⟨1 - 2 * η, ⟨by linarith [le_trans hη_lt.le (min_le_right _ _)], by linarith⟩, ?_⟩
  intro c hc x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  set w : EuclideanSpace ℝ ι := hadamardMul c x
  set u : EuclideanSpace ℝ ι := w - onesVec ι
  have hxw : ‖x - c‖ = ‖u‖ := by
    dsimp [u, w]; rw [← hadamardMul_self_eq_onesVec hc, ← hadamardMul_sub, norm_hadamardMul_eq hc]
  have hu_le_δ : ‖u‖ ≤ min 1 (2 / (K_R + 1)) := hxw ▸ hx
  have hu1 : ‖u‖ ≤ 1 := hu_le_δ.trans (min_le_left _ _)
  have hu_KR : K_R * ‖u‖ ≤ 2 := by
    have h1 : ‖u‖ ≤ 2 / (K_R + 1) := hu_le_δ.trans (min_le_right _ _)
    have h2 : K_R * (2 / (K_R + 1)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hKR_nonneg).trans h2
  have hw_eq : w = onesVec ι + u := by dsimp [u]; abel
  have hprox_norm : ‖codeProxOp H η x - c‖ = ‖codeProxOp H η w - onesVec ι‖ := by
    calc
      ‖codeProxOp H η x - c‖ = ‖hadamardMul c (codeProxOp H η x - c)‖ :=
          (norm_hadamardMul_eq hc _).symm
      _ = ‖codeProxOp H η w - onesVec ι‖ := by
          rw [hadamardMul_sub, codeProxOp_hadamardMul hc, hadamardMul_self_eq_onesVec hc]
  have hprox_u : codeProxOp H η w - onesVec ι =
      (u - η • linearPart H u) - η • (gradient (codeConstraintPoly H) w - linearPart H u) := by
    rw [codeProxOp_def, hw_eq]; ext k; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hlin : ‖u - η • linearPart H u‖ ≤ (1 - 4 * η) * ‖u‖ := by
    have hη_CL : η * C_L ≤ 8 := (le_div_iff₀ hCL_pos).mp (hη_lt.le.trans (min_le_left _ _))
    have hinner := inner_self_linearPart H u
    have hL2 : ‖linearPart H u‖ ^ 2 ≤ C_L * ‖u‖ ^ 2 :=
      (norm_sq_linearPart_le H u).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have hsq_exp : ‖u - η • linearPart H u‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * η * inner ℝ u (linearPart H u) + η ^ 2 * ‖linearPart H u‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_pos.le]; ring
    have hsq_bound : ‖u - η • linearPart H u‖ ^ 2 ≤ ((1 - 4 * η) * ‖u‖) ^ 2 := by
      rw [hsq_exp]
      have h2 : η ^ 2 * ‖linearPart H u‖ ^ 2 ≤ 8 * η * ‖u‖ ^ 2 := by
        calc
          η ^ 2 * ‖linearPart H u‖ ^ 2 ≤ η ^ 2 * (C_L * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hL2 (sq_nonneg η)
          _ = (η * C_L) * (η * ‖u‖ ^ 2) := by ring
          _ ≤ 8 * (η * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hη_CL (by positivity)
          _ = 8 * η * ‖u‖ ^ 2 := by ring
      have h3 : 2 * η * (8 * ‖u‖ ^ 2) ≤ 2 * η * inner ℝ u (linearPart H u) :=
        mul_le_mul_of_nonneg_left hinner (by linarith)
      nlinarith [sq_nonneg (η * ‖u‖)]
    exact le_of_sq_le_sq hsq_bound
      (mul_nonneg (by linarith [le_trans hη_lt.le (min_le_right _ _)]) (norm_nonneg u))
  have hrem : ‖gradient (codeConstraintPoly H) w - linearPart H u‖ ≤ 2 * ‖u‖ := by
    rw [hw_eq]
    exact (norm_grad_sub_linearPart_le H hu1).trans <|
      (show K_R * ‖u‖ ^ 2 = (K_R * ‖u‖) * ‖u‖ by ring) ▸
        mul_le_mul_of_nonneg_right hu_KR (norm_nonneg u)
  have htri : ‖(u - η • linearPart H u) -
      η • (gradient (codeConstraintPoly H) w - linearPart H u)‖ ≤
      ‖u - η • linearPart H u‖ + η * ‖gradient (codeConstraintPoly H) w - linearPart H u‖ := by
    simpa [norm_smul, Real.norm_of_nonneg hη_pos.le] using
      norm_sub_le (u - η • linearPart H u)
        (η • (gradient (codeConstraintPoly H) w - linearPart H u))
  rw [hprox_norm, hprox_u]
  calc
    ‖(u - η • linearPart H u) - η • (gradient (codeConstraintPoly H) w - linearPart H u)‖
        ≤ ‖u - η • linearPart H u‖ + η * ‖gradient (codeConstraintPoly H) w - linearPart H u‖ :=
          htri
    _ ≤ (1 - 4 * η) * ‖u‖ + η * (2 * ‖u‖) := by gcongr
    _ = (1 - 2 * η) * ‖x - c‖ := by rw [hxw]; ring

/-- Pull-in property (Sec. 2.4 & 4.1): around any codeword `c ∈ bipolarCode H`, gradient descent
with sufficiently small step size `η` is a contraction on `Metric.closedBall c δ` and converges
geometrically to `c`. -/
theorem pull_in_gradient_descent {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) {c : EuclideanSpace ℝ ι} (hc : c ∈ bipolarCode H) :
    ∃ δ > 0, ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
      (∃ r ∈ Set.Ico (0 : ℝ) 1,
        ∀ x ∈ Metric.closedBall c δ, ‖codeProxOp H η x - c‖ ≤ r * ‖x - c‖) ∧
      (∀ x₀ ∈ Metric.closedBall c δ,
        Filter.Tendsto (fun t ↦ (codeProxOp H η)^[t] x₀) Filter.atTop (nhds c)) := by
  rcases codeProxOp_contraction_of_mem H with ⟨δ, hδ, η₀, hη₀, hcontr⟩
  refine ⟨δ, hδ, η₀, hη₀, fun η hη ↦ ?_⟩
  rcases hcontr η hη with ⟨r, ⟨hr0, hr1⟩, hrate⟩
  refine ⟨⟨r, ⟨hr0, hr1⟩, fun x hx ↦ hrate c hc x hx⟩, fun x₀ hx₀ ↦ ?_⟩
  have hiter : ∀ t : ℕ, (codeProxOp H η)^[t] x₀ ∈ Metric.closedBall c δ ∧
      ‖(codeProxOp H η)^[t] x₀ - c‖ ≤ r ^ t * ‖x₀ - c‖ := by
    intro t
    induction t with
    | zero => simpa using hx₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hstep := hrate c hc _ ih.1
      have hball : ‖(codeProxOp H η)^[t] x₀ - c‖ ≤ δ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using ih.1
      exact ⟨by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hstep.trans <| (mul_le_mul hr1.le hball (norm_nonneg _) zero_le_one).trans_eq
          (one_mul δ),
        hstep.trans <| (mul_le_mul_of_nonneg_left ih.2 hr0).trans_eq (by rw [pow_succ']; ring)⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ by simpa [dist_eq_norm] using (hiter t).2)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖x₀ - c‖)

/-- Geometric convergence of `codeProxOp H η` iterates to any codeword `c ∈ bipolarCode H`. -/
theorem tendsto_iterate_codeProxOp_of_mem {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) {c : EuclideanSpace ℝ ι} (hc : c ∈ bipolarCode H) :
    ∃ δ > 0, ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀, ∀ x₀ ∈ Metric.closedBall c δ,
      Filter.Tendsto (fun t ↦ (codeProxOp H η)^[t] x₀) Filter.atTop (nhds c) := by
  rcases pull_in_gradient_descent H hc with ⟨δ, hδ, η₀, hη₀, h⟩
  exact ⟨δ, hδ, η₀, hη₀, fun η hη ↦ (h η hη).2⟩

end PullIn

end

end Papers.arxiv_2102_05256
