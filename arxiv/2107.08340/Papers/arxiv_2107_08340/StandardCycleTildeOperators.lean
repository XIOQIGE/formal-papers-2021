module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_08340.StandardCycleOperators

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Auxiliary Series `P`, Tilde Operators `∂̃`, Swapped Series `F`, and Braid Reduction

Following Subsection 3.1 (lines 851–1192) of Guccione, Guccione, and Valqui (`arXiv:2107.08340v1`),
this module defines `P(x, y)` with `P(x, f(y) - 1) = G̅(x, y)`, constructs `∂̃_x^v`, `∂̃_y^u`,
`∂̃^k` with their recurrences, commutativity, binomial formulas (`opBinom`), and `∂`-to-`∂̃`
expansions, introduces `F(x, y) = G(y, x)`, proves `R(i, v₀, k) = R(i, k, v₀)`, and reduces
`SatisfiesBraidPolyEq (sccCoeff f v₀)` to the key `F`-identity of Remark 3.23.

## Main declarations

* `Papers.arxiv_2107_08340.sccPSeq`, `Papers.arxiv_2107_08340.sccBigP`,
  `Papers.arxiv_2107_08340.sccSmallG_mul_pderiv_x_sccBigP_add_X`,
  `Papers.arxiv_2107_08340.bivarSubstY_sccBigP`: `P_v(x)`, `P(x, y)`, PDE, and `P(x, f-1) = G̅`.
* `Papers.arxiv_2107_08340.sccTildePartialX1`, `Papers.arxiv_2107_08340.sccTildePartialX`,
  `Papers.arxiv_2107_08340.sccTildePartialY`, `Papers.arxiv_2107_08340.sccTildePartial`,
  `Papers.arxiv_2107_08340.opBinom`: tilde operators, recurrences, commutativity, `∂`-to-`∂̃`
  expansions, and generalized binomial formulas.
* `Papers.arxiv_2107_08340.sccBigF`, `Papers.arxiv_2107_08340.sccOverF`,
  `Papers.arxiv_2107_08340.sccPartialY_self_sccBigG`,
  `Papers.arxiv_2107_08340.sccPartialX_self_sccBigF`,
  `Papers.arxiv_2107_08340.sccTildePartial_one_sccBigF`,
  `Papers.arxiv_2107_08340.sccCoeff_eq_bivarCoeff_sccBigF_pow`,
  `Papers.arxiv_2107_08340.braidSumR_sccCoeff_self_mid`,
  `Papers.arxiv_2107_08340.bivarYCoeff_sccPartial_sccBigG`,
  `Papers.arxiv_2107_08340.satisfiesBraidPolyEq_of_sccTildePartial_sccBigF_eq`:
  swapped series `F`, `∂̃^1 F = f^{v₀} ∂̃_y^1 F`, `R(i, v₀, k) = R(i, k, v₀)`,
  `\mathfrak{p}_{ja}^h = (F^h)_{aj}`, and Remark 3.23 reduction.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Subsection 3.1,
  lines 851–1192): ``, ``, ``,
  ``, ``,
  ``, ``,
  ``, ``,
  ``, ``,
  ``, ``,
  ``, ``,
  ``, ``,
  ``, ``, ``.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries

section InternalHelpers

private lemma linearMap_sum_comp {K M N P : Type*} [CommSemiring K] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module K M] [Module K N] [Module K P] {ι : Type*}
    (s : Finset ι) (f : ι → N →ₗ[K] P) (g : M →ₗ[K] N) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by ext x; simp [LinearMap.sum_apply]

private lemma linearMap_comp_sum {K M N P : Type*} [CommSemiring K] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module K M] [Module K N] [Module K P] {ι : Type*}
    (s : Finset ι) (f : N →ₗ[K] P) (g : ι → M →ₗ[K] N) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by ext x; simp [LinearMap.sum_apply, map_sum]

private lemma coeff_zero_sub_one {K : Type*} [Field K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : coeff 0 (f - 1) = 0 := by
  rw [map_sub, hf.coeff_zero, coeff_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_self]

private lemma constantCoeff_sub_one_of_std {K : Type*} [Field K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : constantCoeff (f - 1) = 0 := by
  rw [map_sub, hf.constantCoeff, map_one, sub_self]

private lemma sum_range_succ_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] (n : ℕ) {g : ℕ → M}
    (hg0 : g 0 = 0) : ∑ i ∈ Finset.range (n + 1), g i = ∑ i ∈ Finset.Icc 1 n, g i := by
  rw [Finset.sum_range_succ', hg0, add_zero, sum_Icc_one_eq_sum_range]

end InternalHelpers

/-! ### 1. Auxiliary Series `P(x, y)` and `G̅(x, y) = P(x, f(y) - 1)` -/

section SeriesP

variable {K : Type*} [Field K]

/-- Recursive sequence `P_v(x) ∈ K⟦x⟧` with `P_0 = 0`, `P_1 = g`, and
`(v + 1) P_{v+1} = g P_v' - v P_v` for `v ≥ 1`. -/
def sccPSeq (f : PowerSeries K) (v₀ : ℕ) : ℕ → PowerSeries K
  | 0 => 0
  | 1 => sccSmallG f v₀
  | v + 2 =>
    ((v + 2 : ℕ) : K)⁻¹ •
      (sccSmallG f v₀ * derivative (sccPSeq f v₀ (v + 1)) -
        ((v + 1 : ℕ) : K) • sccPSeq f v₀ (v + 1))

@[simp] theorem sccPSeq_zero (f : PowerSeries K) (v₀ : ℕ) : sccPSeq f v₀ 0 = 0 := by rw [sccPSeq]
@[simp] theorem sccPSeq_one (f : PowerSeries K) (v₀ : ℕ) :
    sccPSeq f v₀ 1 = sccSmallG f v₀ := by rw [sccPSeq]
theorem sccPSeq_succ_succ (f : PowerSeries K) (v₀ v : ℕ) :
    sccPSeq f v₀ (v + 2) =
      ((v + 2 : ℕ) : K)⁻¹ •
        (sccSmallG f v₀ * derivative (sccPSeq f v₀ (v + 1)) -
          ((v + 1 : ℕ) : K) • sccPSeq f v₀ (v + 1)) := by rw [sccPSeq]
@[simp] theorem constantCoeff_sccPSeq (f : PowerSeries K) (v₀ v : ℕ) :
    constantCoeff (sccPSeq f v₀ v) = 0 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rcases v with _ | v
    · simp
    · rw [sccPSeq_succ_succ, constantCoeff_smul, map_sub, map_mul, constantCoeff_sccSmallG,
        zero_mul, zero_sub, constantCoeff_smul, ih, smul_zero, neg_zero, smul_zero]

/-- Auxiliary bivariate series `P(x, y) = ∑_{v ≥ 1} P_v(x) y^v ∈ MvPowerSeries (Fin 2) K`. -/
def sccBigP (f : PowerSeries K) (v₀ : ℕ) : MvPowerSeries (Fin 2) K := bivarMkY (sccPSeq f v₀)

theorem sccBigP_def (f : PowerSeries K) (v₀ : ℕ) : sccBigP f v₀ = bivarMkY (sccPSeq f v₀) := by rfl
@[simp, grind =] theorem bivarYCoeff_sccBigP (f : PowerSeries K) (v₀ v : ℕ) :
    bivarYCoeff v (sccBigP f v₀) = sccPSeq f v₀ v := by simp [sccBigP_def]
@[simp, grind =] theorem bivarCoeff_sccBigP (f : PowerSeries K) (v₀ u v : ℕ) :
    bivarCoeff u v (sccBigP f v₀) = coeff u (sccPSeq f v₀ v) := by simp [sccBigP_def]
/-- Vanishing of the degree-zero `y`-coefficient `P_0(x) = 0`. -/
theorem bivarYCoeff_zero_sccBigP (f : PowerSeries K) (v₀ : ℕ) :
    bivarYCoeff 0 (sccBigP f v₀) = 0 := by simp
@[simp] theorem constantCoeff_sccBigP (f : PowerSeries K) (v₀ : ℕ) :
    MvPowerSeries.constantCoeff (sccBigP f v₀) = 0 := by
  rw [constantCoeff_bivar, bivarCoeff_sccBigP, sccPSeq_zero, map_zero]

variable [CharZero K]

/-- Unscaled recurrence `(v + 1) P_{v+1} = g P_v' - v P_v` for `v ≥ 1`. -/
theorem nsmul_sccPSeq_succ (f : PowerSeries K) (v₀ : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    ((v + 1 : ℕ) : K) • sccPSeq f v₀ (v + 1) =
      sccSmallG f v₀ * derivative (sccPSeq f v₀ v) - (v : K) • sccPSeq f v₀ v := by
  obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
  rw [sccPSeq_succ_succ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Differential identity `g(x) (P + x)_x = (y + 1) P_y` in `K⟦x, y⟧`. -/
theorem sccSmallG_mul_pderiv_x_sccBigP_add_X (f : PowerSeries K) (v₀ : ℕ) :
    bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 (sccBigP f v₀ + MvPowerSeries.X 0) =
      (MvPowerSeries.X 1 + 1) * MvPowerSeries.pderiv 1 (sccBigP f v₀) := by
  refine bivar_ext_yCoeff fun v ↦ ?_
  rw [bivarYCoeff_bivarOfX_mul, bivarYCoeff_pderiv_zero, map_add, bivarYCoeff_sccBigP,
    ← bivarOfX_X, bivarYCoeff_bivarOfX, add_mul, one_mul, map_add]
  rcases v with _ | v
  · simp [bivarYCoeff_pderiv_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero v)), map_zero, add_zero,
      map_add (bivarYCoeff (v + 1)), bivarYCoeff_X_one_mul, bivarYCoeff_pderiv_one,
      bivarYCoeff_pderiv_one, bivarYCoeff_sccBigP, bivarYCoeff_sccBigP]
    have hrec := nsmul_sccPSeq_succ f v₀ (Nat.succ_le_succ (Nat.zero_le v))
    have h1 : (v : K) + 1 = ((v + 1 : ℕ) : K) := by push_cast; rfl
    have h2 : ((v + 1 : ℕ) : K) + 1 = ((v + 1 + 1 : ℕ) : K) := by push_cast; rfl
    rw [h1, h2]; linear_combination -hrec

/-- Substitution representation `P(x, f(y) - 1) = G̅(x, y)`. -/
theorem bivarSubstY_sccBigP {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀) :
    bivarSubstY (show constantCoeff (f - 1) = 0 by
        rw [map_sub, hf.constantCoeff, map_one, sub_self]) (sccBigP f v₀) =
      sccOverG f v₀ := by
  have hf1 := constantCoeff_sub_one_of_std hf
  have hf0 := coeff_zero_sub_one hf
  set R : MvPowerSeries (Fin 2) K := bivarSubstY hf1 (sccBigP f v₀) + MvPowerSeries.X 0
  have hR0 : bivarYCoeff 0 R = X := by
    rw [map_add, ← bivarOfX_X, bivarYCoeff_bivarOfX, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      bivarYCoeff_bivarSubstY hf1,
      finsum_eq_zero_of_forall_eq_zero fun k ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [coeff_pow_eq_zero_of_lt hf0 hk, zero_smul], zero_add]
  have hpde : bivarOfY f * MvPowerSeries.pderiv 1 R =
      bivarOfX (sccSmallG f v₀) * bivarOfY (derivative f) * MvPowerSeries.pderiv 0 R := by
    have hsub := congrArg (bivarSubstY hf1) (sccSmallG_mul_pderiv_x_sccBigP_add_X f v₀)
    rw [map_mul, map_mul, bivarSubstY_bivarOfX, ← pderiv_zero_bivarSubstY hf1,
      map_add (bivarSubstY hf1) (sccBigP f v₀), bivarSubstY_X_zero,
      map_add (bivarSubstY hf1) (MvPowerSeries.X 1), bivarSubstY_X_one, map_one,
      show bivarOfY (f - 1) + 1 = bivarOfY f by rw [map_sub, map_one, sub_add_cancel]] at hsub
    have hp1 : MvPowerSeries.pderiv 1 R =
        bivarOfY (derivative f) * bivarSubstY hf1 (MvPowerSeries.pderiv 1 (sccBigP f v₀)) := by
      have hd : derivative (f - 1) = derivative f := by simp
      rw [show R = bivarSubstY hf1 (sccBigP f v₀) + bivarOfX X by simp [R],
        map_add, pderiv_one_bivarSubstY hf1, pderiv_one_bivarOfX, add_zero, hd]
    rw [hp1]; linear_combination -bivarOfY (derivative f) * hsub
  have hRG : R = sccBigG f v₀ := eq_sccBigG_of_pderiv_eq hf.coeff_zero hR0 hpde
  rw [sccOverG_def, ← hRG]; simp [R]

end SeriesP

/-! ### 2. Tilde Differential Operators `∂̃_x^v`, `∂̃_y^u`, `∂̃^k` and Commutativity -/

section TildeOperators

variable {K : Type*} [Field K]

/-- Univariate tilde differential operator `∂̃_x^v : K⟦x⟧ →ₗ[K] K⟦x⟧` given by
`∂̃_x^v h = h(P + x)_v`. -/
def sccTildePartialX1 (f : PowerSeries K) (v₀ v : ℕ) : PowerSeries K →ₗ[K] PowerSeries K :=
  (bivarYCoeff v).comp
    (substAlgHom (HasSubst.of_constantCoeff_zero
      (show MvPowerSeries.constantCoeff (MvPowerSeries.X 0 + sccBigP f v₀) = 0 by
        simp))).toLinearMap

theorem sccTildePartialX1_def (f : PowerSeries K) (v₀ v : ℕ) (h : PowerSeries K) :
    sccTildePartialX1 f v₀ v h = bivarYCoeff v (subst (MvPowerSeries.X 0 + sccBigP f v₀) h) := by
  rw [sccTildePartialX1, LinearMap.comp_apply, AlgHom.toLinearMap_apply, coe_substAlgHom]

@[simp] theorem sccTildePartialX1_zero (f : PowerSeries K) (v₀ : ℕ) :
    sccTildePartialX1 f v₀ 0 = LinearMap.id := by
  ext h : 1
  rw [sccTildePartialX1_def,
    bivarYCoeff_zero_subst_X_add (bivarYCoeff_zero_sccBigP f v₀) (constantCoeff_sccBigP f v₀),
    LinearMap.id_apply]
@[simp] theorem sccTildePartialX1_X (f : PowerSeries K) (v₀ v : ℕ) :
    sccTildePartialX1 f v₀ v X = if v = 0 then X else sccPSeq f v₀ v := by
  rw [sccTildePartialX1_def, subst_X (HasSubst.of_constantCoeff_zero (by simp)), map_add,
    ← bivarOfX_X, bivarYCoeff_bivarOfX, bivarYCoeff_sccBigP]
  split_ifs with hv <;> simp [hv]
/-- Evaluation `∂̃_x^v x = P_v` for `v > 0`. -/
theorem sccTildePartialX1_X_of_pos (f : PowerSeries K) (v₀ : ℕ) {v : ℕ} (hv : 0 < v) :
    sccTildePartialX1 f v₀ v X = sccPSeq f v₀ v := by
  rw [sccTildePartialX1_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hv))]

/-- Extension of `∂̃_x^v` to `MvPowerSeries (Fin 2) K` acting coefficientwise in `y`. -/
def sccTildePartialX (f : PowerSeries K) (v₀ v : ℕ) :
    MvPowerSeries (Fin 2) K →ₗ[K] MvPowerSeries (Fin 2) K := bivarMapX (sccTildePartialX1 f v₀ v)
/-- Extension of `∂̃_y^u` to `MvPowerSeries (Fin 2) K` acting along `y`. -/
def sccTildePartialY (f : PowerSeries K) (v₀ u : ℕ) :
    MvPowerSeries (Fin 2) K →ₗ[K] MvPowerSeries (Fin 2) K := bivarMapY (sccTildePartialX1 f v₀ u)
/-- Global tilde differential operator `∂̃^u = ∑_{a + b = u} ∂̃_x^a ∘ ∂̃_y^b` on `K⟦x, y⟧`. -/
def sccTildePartial (f : PowerSeries K) (v₀ u : ℕ) :
    MvPowerSeries (Fin 2) K →ₗ[K] MvPowerSeries (Fin 2) K :=
  ∑ ab ∈ Finset.antidiagonal u, (sccTildePartialX f v₀ ab.1).comp (sccTildePartialY f v₀ ab.2)

theorem sccTildePartialX_def (f : PowerSeries K) (v₀ v : ℕ) :
    sccTildePartialX f v₀ v = bivarMapX (sccTildePartialX1 f v₀ v) := by rfl
theorem sccTildePartialY_def (f : PowerSeries K) (v₀ u : ℕ) :
    sccTildePartialY f v₀ u = bivarMapY (sccTildePartialX1 f v₀ u) := by rfl
theorem sccTildePartial_def (f : PowerSeries K) (v₀ u : ℕ) :
    sccTildePartial f v₀ u =
      ∑ ab ∈ Finset.antidiagonal u,
        (sccTildePartialX f v₀ ab.1).comp (sccTildePartialY f v₀ ab.2) := by rfl
theorem sccTildePartial_apply (f : PowerSeries K) (v₀ u : ℕ) (H : MvPowerSeries (Fin 2) K) :
    sccTildePartial f v₀ u H =
      ∑ ab ∈ Finset.antidiagonal u,
        sccTildePartialX f v₀ ab.1 (sccTildePartialY f v₀ ab.2 H) := by
  rw [sccTildePartial_def, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
@[simp] theorem bivarYCoeff_sccTildePartialX (f : PowerSeries K) (v₀ v k : ℕ)
    (H : MvPowerSeries (Fin 2) K) :
    bivarYCoeff k (sccTildePartialX f v₀ v H) = sccTildePartialX1 f v₀ v (bivarYCoeff k H) := by
  rw [sccTildePartialX_def, bivarYCoeff_bivarMapX]
@[simp] theorem sccTildePartialX_zero (f : PowerSeries K) (v₀ : ℕ) :
    sccTildePartialX f v₀ 0 = LinearMap.id := by
  rw [sccTildePartialX_def, sccTildePartialX1_zero, bivarMapX_id]
@[simp] theorem sccTildePartialY_zero (f : PowerSeries K) (v₀ : ℕ) :
    sccTildePartialY f v₀ 0 = LinearMap.id := by
  rw [sccTildePartialY_def, sccTildePartialX1_zero, bivarMapY_id]
@[simp] theorem sccTildePartial_zero (f : PowerSeries K) (v₀ : ℕ) :
    sccTildePartial f v₀ 0 = LinearMap.id := by
  rw [sccTildePartial_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    sccTildePartialX_zero, sccTildePartialY_zero, LinearMap.comp_id]
@[simp] theorem bivarSwap_sccTildePartialX (f : PowerSeries K) (v₀ v : ℕ)
    (H : MvPowerSeries (Fin 2) K) :
    bivarSwap (sccTildePartialX f v₀ v H) = sccTildePartialY f v₀ v (bivarSwap H) := by
  rw [sccTildePartialX_def, sccTildePartialY_def, bivarMapY_bivarSwap]
@[simp] theorem bivarSwap_sccTildePartialY (f : PowerSeries K) (v₀ u : ℕ)
    (H : MvPowerSeries (Fin 2) K) :
    bivarSwap (sccTildePartialY f v₀ u H) = sccTildePartialX f v₀ u (bivarSwap H) := by
  rw [sccTildePartialX_def, sccTildePartialY_def, bivarSwap_bivarMapY]
/-- Decomposition `∂̃^1 = ∂̃_x^1 + ∂̃_y^1`. -/
theorem sccTildePartial_one (f : PowerSeries K) (v₀ : ℕ) :
    sccTildePartial f v₀ 1 = sccTildePartialX f v₀ 1 + sccTildePartialY f v₀ 1 := by
  ext H : 1
  rw [sccTildePartial_apply, sum_antidiagonal_eq_sum_range_sub, Finset.sum_range_succ,
    Finset.sum_range_one]; simp [add_comm]

variable [CharZero K]

/-- Finite differential expansion `∂̃_x^v h = ∑_{k=1}^v (k!)⁻¹ (P^k)_v h^{(k)}` for `v > 0`. -/
theorem sccTildePartialX1_eq_sum_deriv (f : PowerSeries K) (v₀ : ℕ) {v : ℕ} (hv : 0 < v)
    (h : PowerSeries K) :
    sccTildePartialX1 f v₀ v h =
      ∑ k ∈ Finset.Icc 1 v,
        ((k.factorial : K)⁻¹) • (bivarYCoeff v (sccBigP f v₀ ^ k) * derivative^[k] h) := by
  rw [sccTildePartialX1_def]
  exact bivarYCoeff_pos_subst_X_add (bivarYCoeff_zero_sccBigP f v₀)
    (constantCoeff_sccBigP f v₀) hv h
/-- First-order derivation formula `∂̃_x^1 h = g h'`. -/
theorem sccTildePartialX1_one (f : PowerSeries K) (v₀ : ℕ) (h : PowerSeries K) :
    sccTildePartialX1 f v₀ 1 h = sccSmallG f v₀ * derivative h := by
  rw [sccTildePartialX1_eq_sum_deriv f v₀ Nat.one_pos]; simp
/-- Identification `∂̃_x^1 = ∂_x^{v₀}` under `IsStandardParamSeries f v₀`. -/
theorem sccTildePartialX1_one_eq_sccPartialX1_self {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : sccTildePartialX1 f v₀ 1 = sccPartialX1 f v₀ v₀ := by
  ext h : 1; rw [sccTildePartialX1_one, sccPartialX1_self hf]
/-- Every `∂̃_x^v` has locally finite coefficients (`(X)`-adic continuity). -/
theorem isCoeffLocallyFinite_sccTildePartialX1 (f : PowerSeries K) (v₀ v : ℕ) :
    IsCoeffLocallyFinite (sccTildePartialX1 f v₀ v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [sccTildePartialX1_zero]; exact IsCoeffLocallyFinite.id
  · rw [isCoeffLocallyFinite_iff]; intro u; refine ⟨u + v + 1, fun h hh ↦ ?_⟩
    rw [sccTildePartialX1_eq_sum_deriv f v₀ hv, map_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [coeff_smul, coeff_mul]
    suffices hs : ∑ ab ∈ Finset.antidiagonal u,
        coeff ab.1 (bivarYCoeff v (sccBigP f v₀ ^ k)) * coeff ab.2 (derivative^[k] h) = 0 by
      rw [hs, smul_zero]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_iterate_derivative, hh (ab.2 + k) (by omega), mul_zero, mul_zero]
/-- Commutativity `∂̃_x^v (∂̃_y^u H) = ∂̃_y^u (∂̃_x^v H)` on `K⟦x, y⟧`. -/
theorem sccTildePartialX_comm_sccTildePartialY (f : PowerSeries K) (v₀ v u : ℕ)
    (H : MvPowerSeries (Fin 2) K) :
    sccTildePartialX f v₀ v (sccTildePartialY f v₀ u H) =
      sccTildePartialY f v₀ u (sccTildePartialX f v₀ v H) :=
  bivarMapX_comm_bivarMapY (isCoeffLocallyFinite_sccTildePartialX1 f v₀ v) H
/-- Equivariance of `∂̃^u` under `bivarSwap`. -/
theorem bivarSwap_sccTildePartial (f : PowerSeries K) (v₀ u : ℕ) (H : MvPowerSeries (Fin 2) K) :
    bivarSwap (sccTildePartial f v₀ u H) = sccTildePartial f v₀ u (bivarSwap H) := by
  rw [sccTildePartial_apply, map_sum, sccTildePartial_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [bivarSwap_sccTildePartialX, bivarSwap_sccTildePartialY,
    sccTildePartialX_comm_sccTildePartialY]; rfl
/-- Action `∂̃_x^1 H = g(x) H_x`. -/
theorem sccTildePartialX_one (f : PowerSeries K) (v₀ : ℕ) (H : MvPowerSeries (Fin 2) K) :
    sccTildePartialX f v₀ 1 H = bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 H := by
  refine bivar_ext_yCoeff fun k ↦ ?_
  rw [bivarYCoeff_sccTildePartialX, sccTildePartialX1_one, bivarYCoeff_bivarOfX_mul,
    bivarYCoeff_pderiv_zero]
/-- Action `∂̃_y^1 H = g(y) H_y`. -/
theorem sccTildePartialY_one (f : PowerSeries K) (v₀ : ℕ) (H : MvPowerSeries (Fin 2) K) :
    sccTildePartialY f v₀ 1 H = bivarOfY (sccSmallG f v₀) * MvPowerSeries.pderiv 1 H := by
  rw [sccTildePartialY_def, bivarMapY_def, ← sccTildePartialX_def, sccTildePartialX_one, map_mul,
    bivarSwap_bivarOfX, pderiv_zero_bivarSwap, bivarSwap_bivarSwap]
/-- Identification `∂̃_x^1 = ∂_x^{v₀}` on `K⟦x, y⟧`. -/
theorem sccTildePartialX_one_eq_sccPartialX_self {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : sccTildePartialX f v₀ 1 = sccPartialX f v₀ v₀ := by
  rw [sccTildePartialX_def, sccPartialX_def, sccTildePartialX1_one_eq_sccPartialX1_self hf]
/-- Identification `∂̃_y^1 = ∂_y^{v₀}` on `K⟦x, y⟧`. -/
theorem sccTildePartialY_one_eq_sccPartialY_self {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : sccTildePartialY f v₀ 1 = sccPartialY f v₀ v₀ := by
  rw [sccTildePartialY_def, sccPartialY_def, sccTildePartialX1_one_eq_sccPartialX1_self hf]

/-- Recurrence `(v + 1) ∂̃_x^{v+1} = ∂̃_x^1 ∘ ∂̃_x^v - v ∂̃_x^v` for all `v ≥ 0`. -/
theorem nsmul_sccTildePartialX1_succ (f : PowerSeries K) (v₀ v : ℕ) :
    ((v + 1 : ℕ) : K) • sccTildePartialX1 f v₀ (v + 1) =
      (sccTildePartialX1 f v₀ 1).comp (sccTildePartialX1 f v₀ v) -
        (v : K) • sccTildePartialX1 f v₀ v := by
  ext h : 1; simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  set A : MvPowerSeries (Fin 2) K := MvPowerSeries.X 0 + sccBigP f v₀
  have hAc : MvPowerSeries.constantCoeff A = 0 := by simp [A]
  set H : MvPowerSeries (Fin 2) K := subst A h
  have hpde : bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 H =
      (MvPowerSeries.X 1 + 1) * MvPowerSeries.pderiv 1 H := by
    have hPA : MvPowerSeries.pderiv 1 A = MvPowerSeries.pderiv 1 (sccBigP f v₀) := by
      rw [show A = bivarOfX X + sccBigP f v₀ by simp [A], map_add, pderiv_one_bivarOfX, zero_add]
    have hrel := sccSmallG_mul_pderiv_x_sccBigP_add_X f v₀
    rw [add_comm (sccBigP f v₀) (MvPowerSeries.X 0)] at hrel
    rw [pderiv_subst_bivar 0 hAc h, pderiv_subst_bivar 1 hAc h, hPA]
    linear_combination subst A (derivative h) * hrel
  have hc := congrArg (bivarYCoeff v) hpde
  rw [bivarYCoeff_bivarOfX_mul, bivarYCoeff_pderiv_zero, add_mul, one_mul, map_add,
    bivarYCoeff_pderiv_one] at hc
  have hterm : bivarYCoeff v (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H) =
      (v : K) • bivarYCoeff v H := by
    rcases v with _ | v
    · simp
    · rw [bivarYCoeff_X_one_mul, bivarYCoeff_pderiv_one, show (v : K) + 1 = ((v + 1 : ℕ) : K) by
        push_cast; rfl]
  rw [hterm, show (v : K) + 1 = ((v + 1 : ℕ) : K) by push_cast; rfl] at hc
  rw [sccTildePartialX1_one, sccTildePartialX1_def, sccTildePartialX1_def]
  change ((v + 1 : ℕ) : K) • bivarYCoeff (v + 1) H =
    sccSmallG f v₀ * derivative (bivarYCoeff v H) - (v : K) • bivarYCoeff v H
  linear_combination -hc
/-- Bivariate `x`-recurrence `(v + 1) ∂̃_x^{v+1} = ∂̃_x^1 ∘ ∂̃_x^v - v ∂̃_x^v`. -/
theorem nsmul_sccTildePartialX_succ (f : PowerSeries K) (v₀ v : ℕ) :
    ((v + 1 : ℕ) : K) • sccTildePartialX f v₀ (v + 1) =
      (sccTildePartialX f v₀ 1).comp (sccTildePartialX f v₀ v) -
        (v : K) • sccTildePartialX f v₀ v := by
  ext H : 1; refine bivar_ext_yCoeff fun k ↦ ?_
  simpa [sccTildePartialX_def] using
    congrArg (fun L : PowerSeries K →ₗ[K] PowerSeries K ↦ L (bivarYCoeff k H))
      (nsmul_sccTildePartialX1_succ f v₀ v)
/-- Bivariate `y`-recurrence `(v + 1) ∂̃_y^{v+1} = ∂̃_y^1 ∘ ∂̃_y^v - v ∂̃_y^v`. -/
theorem nsmul_sccTildePartialY_succ (f : PowerSeries K) (v₀ v : ℕ) :
    ((v + 1 : ℕ) : K) • sccTildePartialY f v₀ (v + 1) =
      (sccTildePartialY f v₀ 1).comp (sccTildePartialY f v₀ v) -
        (v : K) • sccTildePartialY f v₀ v := by
  ext H : 1
  have hc := congrArg (fun L ↦ bivarSwap (L (bivarSwap H))) (nsmul_sccTildePartialX_succ f v₀ v)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub,
    bivarSwap_sccTildePartialX, bivarSwap_bivarSwap] at hc
  exact hc

private lemma sccTildePartialX1_one_comm (f : PowerSeries K) (v₀ v : ℕ) :
    (sccTildePartialX1 f v₀ 1).comp (sccTildePartialX1 f v₀ v) =
      (sccTildePartialX1 f v₀ v).comp (sccTildePartialX1 f v₀ 1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hv : ((v + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
    refine smul_right_injective (M := PowerSeries K →ₗ[K] PowerSeries K) hv ?_
    dsimp only; rw [← LinearMap.comp_smul, ← LinearMap.smul_comp, nsmul_sccTildePartialX1_succ]
    simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      LinearMap.comp_assoc, ih]
    rw [← LinearMap.comp_assoc (sccTildePartialX1 f v₀ 1), ih, LinearMap.comp_assoc]
/-- Commutativity `∂̃_x^u ∘ ∂̃_x^v = ∂̃_x^v ∘ ∂̃_x^u` for all `u, v ≥ 0`. -/
theorem sccTildePartialX1_comm (f : PowerSeries K) (v₀ u v : ℕ) :
    (sccTildePartialX1 f v₀ u).comp (sccTildePartialX1 f v₀ v) =
      (sccTildePartialX1 f v₀ v).comp (sccTildePartialX1 f v₀ u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hu : ((u + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u)
    refine smul_right_injective (M := PowerSeries K →ₗ[K] PowerSeries K) hu ?_
    dsimp only; rw [← LinearMap.smul_comp, ← LinearMap.comp_smul, nsmul_sccTildePartialX1_succ]
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.comp_assoc, ih]
    congr 1; rw [← LinearMap.comp_assoc, sccTildePartialX1_one_comm f v₀ v, LinearMap.comp_assoc]
/-- Bivariate `x`-commutativity `∂̃_x^u ∘ ∂̃_x^v = ∂̃_x^v ∘ ∂̃_x^u`. -/
theorem sccTildePartialX_comm (f : PowerSeries K) (v₀ u v : ℕ) :
    (sccTildePartialX f v₀ u).comp (sccTildePartialX f v₀ v) =
      (sccTildePartialX f v₀ v).comp (sccTildePartialX f v₀ u) := by
  rw [sccTildePartialX_def, sccTildePartialX_def, ← bivarMapX_comp, ← bivarMapX_comp,
    sccTildePartialX1_comm]
/-- Bivariate `y`-commutativity `∂̃_y^u ∘ ∂̃_y^v = ∂̃_y^v ∘ ∂̃_y^u`. -/
theorem sccTildePartialY_comm (f : PowerSeries K) (v₀ u v : ℕ) :
    (sccTildePartialY f v₀ u).comp (sccTildePartialY f v₀ v) =
      (sccTildePartialY f v₀ v).comp (sccTildePartialY f v₀ u) := by
  rw [sccTildePartialY_def, sccTildePartialY_def, ← bivarMapY_comp, ← bivarMapY_comp,
    sccTildePartialX1_comm]
/-- Symmetry `(∂̃_x^u P)_v = (∂̃_x^v P)_u` for all `u, v > 0`. -/
theorem bivarYCoeff_sccTildePartialX_sccBigP_symm (f : PowerSeries K) (v₀ : ℕ)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    bivarYCoeff v (sccTildePartialX f v₀ u (sccBigP f v₀)) =
      bivarYCoeff u (sccTildePartialX f v₀ v (sccBigP f v₀)) := by
  rw [bivarYCoeff_sccTildePartialX, bivarYCoeff_sccTildePartialX, bivarYCoeff_sccBigP,
    bivarYCoeff_sccBigP, ← sccTildePartialX1_X_of_pos f v₀ hv, ← sccTildePartialX1_X_of_pos f v₀ hu]
  exact congrArg (fun L : PowerSeries K →ₗ[K] PowerSeries K ↦ L X)
    (sccTildePartialX1_comm f v₀ u v)

end TildeOperators

/-! ### 3. Expanding `∂` in Terms of `∂̃`, Global Recurrence, and Binomial Operators -/

section PartialViaTilde

variable {K : Type*} [Field K] [CharZero K]

/-- Power substitution identity `P(x, f(y) - 1)^u = G̅(x, y)^u`. -/
theorem bivarSubstY_sccBigP_pow {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (u : ℕ) :
    bivarSubstY (show constantCoeff (f - 1) = 0 by
        rw [map_sub, hf.constantCoeff, map_one, sub_self]) (sccBigP f v₀ ^ u) =
      sccOverG f v₀ ^ u := by rw [map_pow, bivarSubstY_sccBigP hf]
/-- Coefficient expansion `(G̅^u)_v = ∑_{l=u}^v ((f - 1)^l)_v • (P^u)_l`. -/
theorem bivarYCoeff_sccOverG_pow {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (u v : ℕ) :
    bivarYCoeff v (sccOverG f v₀ ^ u) =
      ∑ l ∈ Finset.Icc u v, (coeff v ((f - 1) ^ l)) • bivarYCoeff l (sccBigP f v₀ ^ u) := by
  rw [← bivarSubstY_sccBigP_pow hf u, bivarYCoeff_bivarSubstY (constantCoeff_sub_one_of_std hf)]
  refine finsum_eq_sum_of_support_subset _ fun l hl ↦ ?_
  rw [Function.mem_support] at hl; rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot; apply hl
  by_cases hlu : l < u
  · rw [bivarYCoeff_pow_eq_zero_of_lt (bivarYCoeff_zero_sccBigP f v₀) hlu, smul_zero]
  · rw [coeff_pow_eq_zero_of_lt (coeff_zero_sub_one hf) (by omega), zero_smul]
/-- Expansion `∂_x^v = ∑_{l=0}^v ((f - 1)^l)_v • ∂̃_x^l` on `K⟦x⟧`. -/
theorem sccPartialX1_eq_sum_sccTildePartialX1 {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (v : ℕ) :
    sccPartialX1 f v₀ v =
      ∑ l ∈ Finset.range (v + 1), (coeff v ((f - 1) ^ l)) • sccTildePartialX1 f v₀ l := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · ext h : 1
    rw [LinearMap.sum_apply, sccPartialX1_eq_sum_deriv f v₀ hv, sum_range_succ_eq_sum_Icc_one v
      (by rw [pow_zero, coeff_one, ite_eq_right_iff.mpr (by omega), zero_smul,
        LinearMap.zero_apply])]
    trans ∑ u ∈ Finset.Icc 1 v, ∑ l ∈ Finset.Icc 1 v,
        if u ≤ l then (coeff v ((f - 1) ^ l)) • (((u.factorial : K)⁻¹) •
          (bivarYCoeff l (sccBigP f v₀ ^ u) * derivative^[u] h)) else 0
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_Icc] at hu
      rw [bivarYCoeff_sccOverG_pow hf u v, Finset.sum_mul, Finset.smul_sum]
      trans ∑ l ∈ Finset.Icc u v, if u ≤ l then (coeff v ((f - 1) ^ l)) •
          (((u.factorial : K)⁻¹) • (bivarYCoeff l (sccBigP f v₀ ^ u) * derivative^[u] h)) else 0
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Icc] at hl
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hl.1 h'), Algebra.smul_mul_assoc, smul_comm]
      · refine Finset.sum_subset (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; omega) fun l hl hn ↦ ?_
        rw [Finset.mem_Icc] at hl hn; exact ite_eq_right_iff.mpr (fun hle ↦ absurd ⟨hle, hl.2⟩ hn)
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [LinearMap.smul_apply, sccTildePartialX1_eq_sum_deriv f v₀ hl.1, Finset.smul_sum]; symm
      trans ∑ u ∈ Finset.Icc 1 l, if u ≤ l then (coeff v ((f - 1) ^ l)) •
          (((u.factorial : K)⁻¹) • (bivarYCoeff l (sccBigP f v₀ ^ u) * derivative^[u] h)) else 0
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_Icc] at hu; exact (ite_eq_left_iff.mpr (fun h' ↦ absurd hu.2 h')).symm
      · refine Finset.sum_subset (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega) fun u hu hn ↦ ?_
        rw [Finset.mem_Icc] at hu hn; exact ite_eq_right_iff.mpr (fun hle ↦ absurd ⟨hu.1, hle⟩ hn)

/-- Expansion `∂_x^v = ∑_{l=0}^v ((f - 1)^l)_v • ∂̃_x^l` on `K⟦x, y⟧`. -/
theorem sccPartialX_eq_sum_sccTildePartialX {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (v : ℕ) :
    sccPartialX f v₀ v =
      ∑ l ∈ Finset.range (v + 1), (coeff v ((f - 1) ^ l)) • sccTildePartialX f v₀ l := by
  ext H : 1; refine bivar_ext_yCoeff fun k ↦ ?_
  rw [bivarYCoeff_sccPartialX, sccPartialX1_eq_sum_sccTildePartialX1 hf v, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, bivarYCoeff_sccTildePartialX]
/-- Commutativity `∂_x^u ∘ ∂_x^v = ∂_x^v ∘ ∂_x^u` on `K⟦x⟧`. -/
theorem sccPartialX1_comm {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀)
    (u v : ℕ) :
    (sccPartialX1 f v₀ u).comp (sccPartialX1 f v₀ v) =
      (sccPartialX1 f v₀ v).comp (sccPartialX1 f v₀ u) := by
  rw [sccPartialX1_eq_sum_sccTildePartialX1 hf u, sccPartialX1_eq_sum_sccTildePartialX1 hf v,
    linearMap_sum_comp, linearMap_sum_comp]
  simp_rw [LinearMap.smul_comp, linearMap_comp_sum, LinearMap.comp_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [smul_comm, sccTildePartialX1_comm]
/-- Commutativity `∂_x^u ∘ ∂_x^v = ∂_x^v ∘ ∂_x^u` on `K⟦x, y⟧`. -/
theorem sccPartialX_comm {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀)
    (u v : ℕ) :
    (sccPartialX f v₀ u).comp (sccPartialX f v₀ v) =
      (sccPartialX f v₀ v).comp (sccPartialX f v₀ u) := by
  rw [sccPartialX_def, sccPartialX_def, ← bivarMapX_comp, ← bivarMapX_comp, sccPartialX1_comm hf]
/-- Symmetry `(∂_x^u G)_v = (∂_x^v G)_u` for all `u, v ≥ 0`. -/
theorem bivarYCoeff_sccPartialX_sccBigG_symm {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (u v : ℕ) :
    bivarYCoeff v (sccPartialX f v₀ u (sccBigG f v₀)) =
      bivarYCoeff u (sccPartialX f v₀ v (sccBigG f v₀)) := by
  rw [bivarYCoeff_sccPartialX, bivarYCoeff_sccPartialX, bivarYCoeff_sccBigG, bivarYCoeff_sccBigG,
    ← sccPartialX1_X f v₀ v, ← sccPartialX1_X f v₀ u]
  exact congrArg (fun L : PowerSeries K →ₗ[K] PowerSeries K ↦ L X) (sccPartialX1_comm hf u v)
/-- Identity `∂_x^d g = (∂_x^{v₀} G)_d` for all `d ≥ 0`. -/
theorem sccPartialX1_sccSmallG {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (d : ℕ) :
    sccPartialX1 f v₀ d (sccSmallG f v₀) =
      bivarYCoeff d (sccPartialX f v₀ v₀ (sccBigG f v₀)) := by
  rw [← hf.sccGSeq_self, ← bivarYCoeff_sccBigG, ← bivarYCoeff_sccPartialX,
    bivarYCoeff_sccPartialX_sccBigG_symm hf]
/-- Expansion `∂_y^v = ∑_{l=0}^v ((f - 1)^l)_v • ∂̃_y^l` on `K⟦x, y⟧`. -/
theorem sccPartialY_eq_sum_sccTildePartialY {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (v : ℕ) :
    sccPartialY f v₀ v =
      ∑ l ∈ Finset.range (v + 1), (coeff v ((f - 1) ^ l)) • sccTildePartialY f v₀ l := by
  ext H : 1
  have hc := congrArg (fun L ↦ bivarSwap (L (bivarSwap H)))
    (sccPartialX_eq_sum_sccTildePartialX hf v)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    bivarSwap_sccPartialX, bivarSwap_sccTildePartialX, bivarSwap_bivarSwap] at hc
  rw [LinearMap.sum_apply]; simpa only [LinearMap.smul_apply] using hc

/-- Expansion `∂^v = ∑_{u=0}^v ((f - 1)^u)_v • ∂̃^u` on `K⟦x, y⟧`. -/
theorem sccPartial_eq_sum_sccTildePartial {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (v : ℕ) :
    sccPartial f v₀ v =
      ∑ u ∈ Finset.range (v + 1), (coeff v ((f - 1) ^ u)) • sccTildePartial f v₀ u := by
  have hf0 := coeff_zero_sub_one hf
  rw [sccPartial_def]
  have hexp : ∑ ab ∈ Finset.antidiagonal v,
        (sccPartialX f v₀ ab.1).comp (sccPartialY f v₀ ab.2) =
      ∑ ab ∈ Finset.antidiagonal v,
        (∑ l ∈ Finset.range (v + 1), (coeff ab.1 ((f - 1) ^ l)) • sccTildePartialX f v₀ l).comp
        (∑ n ∈ Finset.range (v + 1), (coeff ab.2 ((f - 1) ^ n)) • sccTildePartialY f v₀ n) := by
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [sccPartialX_eq_sum_sccTildePartialX hf ab.1, sccPartialY_eq_sum_sccTildePartialY hf ab.2]
    congr 1
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot; rw [coeff_pow_eq_zero_of_lt hf0 (by omega), zero_smul]
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot; rw [coeff_pow_eq_zero_of_lt hf0 (by omega), zero_smul]
  rw [hexp]
  simp_rw [linearMap_sum_comp, LinearMap.smul_comp, linearMap_comp_sum, LinearMap.comp_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hpow : ∑ l ∈ Finset.range (v + 1), ∑ ab ∈ Finset.antidiagonal v,
        ∑ n ∈ Finset.range (v + 1),
          (coeff ab.1 ((f - 1) ^ l) * coeff ab.2 ((f - 1) ^ n)) •
            (sccTildePartialX f v₀ l).comp (sccTildePartialY f v₀ n) =
      ∑ l ∈ Finset.range (v + 1), ∑ n ∈ Finset.range (v + 1),
        (coeff v ((f - 1) ^ (l + n))) •
          (sccTildePartialX f v₀ l).comp (sccTildePartialY f v₀ n) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← Finset.sum_smul, ← coeff_mul, ← pow_add]
  rw [hpow, ← Finset.sum_product']; symm
  trans ∑ u ∈ Finset.range (v + 1), ∑ ab ∈ Finset.antidiagonal u,
      (coeff v ((f - 1) ^ u)) • (sccTildePartialX f v₀ ab.1).comp (sccTildePartialY f v₀ ab.2)
  · exact Finset.sum_congr rfl fun u _ ↦ by rw [sccTildePartial_def, Finset.smul_sum]
  · rw [Finset.sum_sigma']
    refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p.2) (fun p hp _ ↦ ?_)
      (fun p₁ hp₁ _ p₂ hp₂ _ heq ↦ ?_) (fun ln hln hne ↦ ?_) (fun p hp _ ↦ ?_)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    · rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hp₁ hp₂
      rcases p₁ with ⟨u₁, b₁⟩; rcases p₂ with ⟨u₂, b₂⟩
      dsimp only at hp₁ hp₂ heq ⊢; subst heq; congr; omega
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hln
      have hle : ln.1 + ln.2 ≤ v := by
        by_contra! hgt; exact hne (by rw [coeff_pow_eq_zero_of_lt hf0 hgt, zero_smul])
      refine ⟨⟨ln.1 + ln.2, ln⟩, ?_, hne, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨Nat.lt_succ_of_le hle, rfl⟩
    · rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hp; rw [hp.2]

/-- Global recurrence `(v + 1) ∂̃^{v+1} = ∂̃^1 ∘ ∂̃^v - v ∂̃^v` on `K⟦x, y⟧`. -/
theorem nsmul_sccTildePartial_succ (f : PowerSeries K) (v₀ v : ℕ) :
    ((v + 1 : ℕ) : K) • sccTildePartial f v₀ (v + 1) =
      (sccTildePartial f v₀ 1).comp (sccTildePartial f v₀ v) -
        (v : K) • sccTildePartial f v₀ v := by
  have hxy (a b : ℕ) : (sccTildePartialX f v₀ a).comp (sccTildePartialY f v₀ b) =
      (sccTildePartialY f v₀ b).comp (sccTildePartialX f v₀ a) :=
    LinearMap.ext fun H ↦ sccTildePartialX_comm_sccTildePartialY f v₀ a b H
  let P (a b : ℕ) := (sccTildePartialX f v₀ a).comp (sccTildePartialY f v₀ b)
  have h1 : (sccTildePartial f v₀ 1).comp (sccTildePartial f v₀ v) =
      (∑ l ∈ Finset.range (v + 1), (((l + 1 : ℕ) : K) • P (l + 1) (v - l) + (l : K) • P l (v - l)))
      + (∑ l ∈ Finset.range (v + 1),
          (((v - l + 1 : ℕ) : K) • P l (v - l + 1) + ((v - l : ℕ) : K) • P l (v - l))) := by
    rw [sccTildePartial_one, sccTildePartial_def, sum_antidiagonal_eq_sum_range_sub,
      LinearMap.add_comp, linearMap_comp_sum, linearMap_comp_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← LinearMap.comp_assoc, show (sccTildePartialX f v₀ 1).comp (sccTildePartialX f v₀ l) =
        ((l + 1 : ℕ) : K) • sccTildePartialX f v₀ (l + 1) + (l : K) • sccTildePartialX f v₀ l by
          rw [nsmul_sccTildePartialX_succ, sub_add_cancel],
        LinearMap.add_comp, LinearMap.smul_comp, LinearMap.smul_comp]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← LinearMap.comp_assoc, ← hxy, LinearMap.comp_assoc,
        show (sccTildePartialY f v₀ 1).comp (sccTildePartialY f v₀ (v - l)) =
          ((v - l + 1 : ℕ) : K) • sccTildePartialY f v₀ (v - l + 1) +
            ((v - l : ℕ) : K) • sccTildePartialY f v₀ (v - l) by
          rw [nsmul_sccTildePartialY_succ, sub_add_cancel],
        LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_smul]
  have hx : ∑ l ∈ Finset.range (v + 1), ((l + 1 : ℕ) : K) • P (l + 1) (v - l) =
      ∑ l ∈ Finset.range (v + 2), (l : K) • P l (v + 1 - l) := by
    symm; rw [Finset.sum_range_succ', Nat.cast_zero, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Nat.succ_sub_succ]
  have hy : ∑ l ∈ Finset.range (v + 1), ((v - l + 1 : ℕ) : K) • P l (v - l + 1) =
      ∑ l ∈ Finset.range (v + 2), ((v + 1 - l : ℕ) : K) • P l (v + 1 - l) := by
    symm; rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl; rw [show v - l + 1 = v + 1 - l by omega]
  have hcomb (n : ℕ) : (∑ l ∈ Finset.range (n + 1), (l : K) • P l (n - l)) +
      (∑ l ∈ Finset.range (n + 1), ((n - l : ℕ) : K) • P l (n - l)) =
      (n : K) • sccTildePartial f v₀ n := by
    rw [← Finset.sum_add_distrib, sccTildePartial_def, sum_antidiagonal_eq_sum_range_sub,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl; rw [← add_smul, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
  have hmain : (sccTildePartial f v₀ 1).comp (sccTildePartial f v₀ v) =
      ((v + 1 : ℕ) : K) • sccTildePartial f v₀ (v + 1) + (v : K) • sccTildePartial f v₀ v := by
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hx, hy, ← hcomb (v + 1), ← hcomb v]
    abel
  rw [hmain, add_sub_cancel_right]

omit [CharZero K] in
/-- Generalized binomial operator `binom(L, v) = (v!)⁻¹ L (L - 1) ⋯ (L - v + 1)`. -/
def opBinom {M : Type*} [AddCommGroup M] [Module K M] (L : M →ₗ[K] M) : ℕ → (M →ₗ[K] M)
  | 0 => LinearMap.id
  | v + 1 => ((v + 1 : ℕ) : K)⁻¹ • ((L - (v : K) • LinearMap.id).comp (opBinom L v))

omit [CharZero K] in
@[simp] theorem opBinom_zero {M : Type*} [AddCommGroup M] [Module K M] (L : M →ₗ[K] M) :
    opBinom L 0 = LinearMap.id := by rw [opBinom]
omit [CharZero K] in
@[simp] theorem opBinom_one {M : Type*} [AddCommGroup M] [Module K M] (L : M →ₗ[K] M) :
    opBinom L 1 = L := by rw [opBinom]; simp

/-- Recurrence `(v + 1) binom(L, v + 1) = L ∘ binom(L, v) - v binom(L, v)`. -/
theorem nsmul_opBinom_succ {M : Type*} [AddCommGroup M] [Module K M] (L : M →ₗ[K] M) (v : ℕ) :
    ((v + 1 : ℕ) : K) • opBinom L (v + 1) = L.comp (opBinom L v) - (v : K) • opBinom L v := by
  rw [opBinom, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)), LinearMap.sub_comp,
    LinearMap.smul_comp, LinearMap.id_comp]

private lemma eq_opBinom_of_recurrence {M : Type*} [AddCommGroup M] [Module K M]
    (T : ℕ → M →ₗ[K] M) (h0 : T 0 = LinearMap.id)
    (hrec : ∀ v, ((v + 1 : ℕ) : K) • T (v + 1) = (T 1).comp (T v) - (v : K) • T v) (v : ℕ) :
    T v = opBinom (T 1) v := by
  induction v with
  | zero => rw [h0, opBinom_zero]
  | succ v ih =>
    have hv : ((v + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
    refine smul_right_injective (M := M →ₗ[K] M) hv ?_
    dsimp only; rw [hrec v, nsmul_opBinom_succ, ih]

/-- Generalized binomial formula `∂̃_x^v = binom(∂̃_x^1, v)` on `K⟦x⟧`. -/
theorem sccTildePartialX1_eq_opBinom (f : PowerSeries K) (v₀ v : ℕ) :
    sccTildePartialX1 f v₀ v = opBinom (sccTildePartialX1 f v₀ 1) v :=
  eq_opBinom_of_recurrence _ (sccTildePartialX1_zero f v₀) (nsmul_sccTildePartialX1_succ f v₀) v
/-- Generalized binomial formula `∂̃_x^v = binom(∂̃_x^1, v)` on `K⟦x, y⟧`. -/
theorem sccTildePartialX_eq_opBinom (f : PowerSeries K) (v₀ v : ℕ) :
    sccTildePartialX f v₀ v = opBinom (sccTildePartialX f v₀ 1) v :=
  eq_opBinom_of_recurrence _ (sccTildePartialX_zero f v₀) (nsmul_sccTildePartialX_succ f v₀) v
/-- Generalized binomial formula `∂̃_y^v = binom(∂̃_y^1, v)` on `K⟦x, y⟧`. -/
theorem sccTildePartialY_eq_opBinom (f : PowerSeries K) (v₀ v : ℕ) :
    sccTildePartialY f v₀ v = opBinom (sccTildePartialY f v₀ 1) v :=
  eq_opBinom_of_recurrence _ (sccTildePartialY_zero f v₀) (nsmul_sccTildePartialY_succ f v₀) v
/-- Generalized binomial formula `∂̃^v = binom(∂̃^1, v)` on `K⟦x, y⟧`. -/
theorem sccTildePartial_eq_opBinom (f : PowerSeries K) (v₀ v : ℕ) :
    sccTildePartial f v₀ v = opBinom (sccTildePartial f v₀ 1) v :=
  eq_opBinom_of_recurrence _ (sccTildePartial_zero f v₀) (nsmul_sccTildePartial_succ f v₀) v

end PartialViaTilde

/-! ### 4. Swapped Series `F(x, y)`, Base Case `R(i, v₀, k)`, and Remark 3.23 Reduction -/

section SeriesFAndReduction

variable {K : Type*} [Field K]

/-- Swapped generating series `F(x, y) = G(y, x) = ∑_{i, j} \mathfrak{p}_{ij}^1 x^j y^i`. -/
def sccBigF (f : PowerSeries K) (v₀ : ℕ) : MvPowerSeries (Fin 2) K := bivarSwap (sccBigG f v₀)
/-- Swapped reduced series `F̅(x, y) = G̅(y, x) = F(x, y) - y`. -/
def sccOverF (f : PowerSeries K) (v₀ : ℕ) : MvPowerSeries (Fin 2) K := bivarSwap (sccOverG f v₀)

theorem sccBigF_def (f : PowerSeries K) (v₀ : ℕ) : sccBigF f v₀ = bivarSwap (sccBigG f v₀) := by rfl
theorem sccOverF_def (f : PowerSeries K) (v₀ : ℕ) :
    sccOverF f v₀ = bivarSwap (sccOverG f v₀) := by rfl
@[simp] theorem bivarSwap_sccBigF (f : PowerSeries K) (v₀ : ℕ) :
    bivarSwap (sccBigF f v₀) = sccBigG f v₀ := by simp [sccBigF_def]
@[simp, grind =] theorem bivarCoeff_sccBigF (f : PowerSeries K) (v₀ u v : ℕ) :
    bivarCoeff u v (sccBigF f v₀) = bivarCoeff v u (sccBigG f v₀) := by
  rw [sccBigF_def, bivarCoeff_bivarSwap]
/-- Decomposition `F(x, y) = F̅(x, y) + y`. -/
theorem sccBigF_eq_sccOverF_add_Y (f : PowerSeries K) (v₀ : ℕ) :
    sccBigF f v₀ = sccOverF f v₀ + MvPowerSeries.X 1 := by
  rw [sccBigF_def, sccOverF_def, sccBigG_eq_X_add_sccOverG, map_add, bivarSwap_X_zero, add_comm]
/-- Symmetry of powers `(G̅^l)_{jk} = (F̅^l)_{kj}`. -/
theorem bivarCoeff_sccOverG_pow_eq_sccOverF_pow (f : PowerSeries K) (v₀ l j k : ℕ) :
    bivarCoeff j k (sccOverG f v₀ ^ l) = bivarCoeff k j (sccOverF f v₀ ^ l) := by
  rw [sccOverF_def, ← map_pow, bivarCoeff_bivarSwap]
/-- Identification `\mathfrak{p}_{ja}^h = (F^h)_{aj}` for all `j, a, h ≥ 0`. -/
theorem sccCoeff_eq_bivarCoeff_sccBigF_pow (f : PowerSeries K) (v₀ j a h : ℕ) :
    sccCoeff f v₀ j a h = bivarCoeff a j (sccBigF f v₀ ^ h) := by
  rw [sccCoeff_eq_bivarCoeff_pow, sccBigF_def, ← map_pow, bivarCoeff_bivarSwap]

private lemma bivarYCoeff_pow_self_of_zero {A : MvPowerSeries (Fin 2) K}
    (hA0 : bivarYCoeff 0 A = 0) (w : ℕ) : bivarYCoeff w (A ^ w) = (bivarYCoeff 1 A) ^ w := by
  induction w with
  | zero =>
    have h1 : (1 : MvPowerSeries (Fin 2) K) = bivarOfX 1 := by simp
    rw [pow_zero, pow_zero, h1, bivarYCoeff_bivarOfX]; simp
  | succ w ih =>
    rw [pow_succ, bivarYCoeff_mul, Finset.sum_eq_single (w, 1)]
    · rw [ih, pow_succ]
    · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
      rcases Nat.eq_zero_or_pos ab.2 with h2 | h2
      · rw [h2, hA0, mul_zero]
      · have h1 : ab.1 < w := by
          have : ab.2 ≠ 1 := fun h' ↦ hne (by ext <;> omega)
          omega
        rw [bivarYCoeff_pow_eq_zero_of_lt hA0 h1, zero_mul]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (rfl : w + 1 = w + 1)) hmem

variable [CharZero K]

@[simp] theorem bivarYCoeff_zero_sccBigF (f : PowerSeries K) (v₀ : ℕ) :
    bivarYCoeff 0 (sccBigF f v₀) = 0 := by
  ext u; rw [coeff_bivarYCoeff, bivarCoeff_sccBigF, bivarCoeff_zero_sccBigG, map_zero]
/-- Linear `y`-coefficient `F_1(x) = f(x)` under `IsStandardParamSeries f v₀`. -/
theorem bivarYCoeff_one_sccBigF {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀) :
    bivarYCoeff 1 (sccBigF f v₀) = f := by
  ext u; rw [coeff_bivarYCoeff, bivarCoeff_sccBigF, ← sccCoeff_one, hf.sccCoeff_one_one]
@[simp] theorem constantCoeff_sccBigF (f : PowerSeries K) (v₀ : ℕ) :
    MvPowerSeries.constantCoeff (sccBigF f v₀) = 0 := by
  rw [constantCoeff_bivar, bivarCoeff_sccBigF, bivarCoeff_zero_sccBigG]

/-- Differential identity `∂_y^{v₀} G = (f(y)^{v₀} - 1) ∂_x^{v₀} G`. -/
theorem sccPartialY_self_sccBigG {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀) :
    sccPartialY f v₀ v₀ (sccBigG f v₀) =
      bivarOfY (f ^ v₀ - 1) * sccPartialX f v₀ v₀ (sccBigG f v₀) := by
  rw [sccPartialY_self hf, sccPartialX_self hf, ← mul_assoc]
  exact hf.sccSmallG_y_mul_pderiv_y_sccBigG
/-- Swapped differential identity `∂_x^{v₀} F = (f(x)^{v₀} - 1) ∂_y^{v₀} F`. -/
theorem sccPartialX_self_sccBigF {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀) :
    sccPartialX f v₀ v₀ (sccBigF f v₀) =
      bivarOfX (f ^ v₀ - 1) * sccPartialY f v₀ v₀ (sccBigF f v₀) := by
  simpa [sccBigF_def, map_mul] using congrArg bivarSwap (sccPartialY_self_sccBigG hf)
/-- First-order identity `∂̃^1 F = f(x)^{v₀} ∂̃_y^1 F`. -/
theorem sccTildePartial_one_sccBigF {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    sccTildePartial f v₀ 1 (sccBigF f v₀) =
      bivarOfX (f ^ v₀) * sccTildePartialY f v₀ 1 (sccBigF f v₀) := by
  rw [sccTildePartial_one, LinearMap.add_apply, sccTildePartialX_one_eq_sccPartialX_self hf,
    sccTildePartialY_one_eq_sccPartialY_self hf, sccPartialX_self_sccBigF hf, map_sub, map_one]
  ring
private lemma sccCoeff_self_self {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (d : ℕ) : sccCoeff f v₀ v₀ d v₀ = coeff d (f ^ v₀) := by
  rw [sccCoeff_eq_bivarCoeff_sccBigF_pow, ← coeff_bivarYCoeff,
    bivarYCoeff_pow_self_of_zero (bivarYCoeff_zero_sccBigF f v₀), bivarYCoeff_one_sccBigF hf]

/-- Base case `R(i, v₀, k) = R(i, k, v₀)` for all `i, k ≥ 0`. -/
theorem braidSumR_sccCoeff_self_mid {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (i k : ℕ) :
    braidSumR (sccCoeff f v₀) i v₀ k = braidSumR (sccCoeff f v₀) i k v₀ := by
  by_cases h0 : i = 0 ∨ k = 0
  · rcases h0 with rfl | rfl
    · simp
    · exact braidSumR_sccCoeff_eq_of_zero_right f v₀ rfl
  · push Not at h0
    have hi : 0 < i := Nat.pos_of_ne_zero h0.1
    have hk : 0 < k := Nat.pos_of_ne_zero h0.2
    have hv₀ : 0 < v₀ := hf.one_le
    rw [← bivarCoeff_sccPartial_sccBigG f v₀ hi hk v₀,
      ← bivarCoeff_sccPartial_sccBigG f v₀ hi hv₀ k, ← coeff_bivarYCoeff, ← coeff_bivarYCoeff]
    congr 1; rw [bivarYCoeff_sccPartial_sccBigG_eq f v₀ k hv₀]
    have hmul : bivarYCoeff k (bivarOfY (f ^ v₀) * sccPartialX f v₀ v₀ (sccBigG f v₀)) =
        ∑ cd ∈ Finset.antidiagonal k, ∑ l ∈ Finset.Icc 1 v₀,
          (sccCoeff f v₀ v₀ cd.2 l) • sccPartialX1 f v₀ cd.1 (sccGSeq f v₀ l) := by
      rw [bivarYCoeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun cd _ ↦ ?_
      rw [Finset.sum_eq_single v₀]
      · rw [bivarYCoeff_bivarOfY, smul_eq_C_mul, hf.sccGSeq_self, sccCoeff_self_self hf,
          sccPartialX1_sccSmallG hf]; rfl
      · intro l hl hlv; rw [Finset.mem_Icc] at hl
        rw [hf.sccGSeq_eq_zero_of_lt hl.1 (by omega), map_zero, smul_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hf.one_le, le_rfl⟩) hnot
    rw [← hmul, sccPartial_self hf, sccPartialY_self_sccBigG hf]
    congr 1; rw [map_sub, map_one]; ring

/-- Formula `(∂^i G)_j = ∑_{h=1}^j ((F^h)_j(y) ∂_x^h G)_i` for `j > 0`. -/
theorem bivarYCoeff_sccPartial_sccBigG {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {i j : ℕ} (hj : 0 < j) :
    bivarYCoeff j (sccPartial f v₀ i (sccBigG f v₀)) =
      ∑ h ∈ Finset.Icc 1 j,
        bivarYCoeff i
          (bivarOfY (bivarYCoeff j (sccBigF f v₀ ^ h)) * sccPartialX f v₀ h (sccBigG f v₀)) := by
  rw [bivarYCoeff_sccPartial_sccBigG_eq f v₀ i hj, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [bivarYCoeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [bivarYCoeff_bivarOfY, coeff_bivarYCoeff, ← sccCoeff_eq_bivarCoeff_sccBigF_pow,
    ← smul_eq_C_mul]
  congr 1
  rw [← bivarYCoeff_sccBigG, ← bivarYCoeff_sccPartialX, bivarYCoeff_sccPartialX_sccBigG_symm hf]
  rfl

/-- Equivalence of `∂^j F = ∑_{h=1}^j (F^h)_j ∂_y^h F` with the tilde-operator identity on `F`
for `j > 0`. -/
theorem sccPartial_sccBigF_eq_iff {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {j : ℕ} (hj : 0 < j) :
    sccPartial f v₀ j (sccBigF f v₀) =
        ∑ h ∈ Finset.Icc 1 j,
          bivarOfX (bivarYCoeff j (sccBigF f v₀ ^ h)) * sccPartialY f v₀ h (sccBigF f v₀) ↔
      ∑ i ∈ Finset.Icc 1 j,
          (coeff j ((f - 1) ^ i)) • sccTildePartial f v₀ i (sccBigF f v₀) =
        ∑ i ∈ Finset.Icc 1 j,
          bivarOfX (bivarYCoeff j (subst (sccBigF f v₀) (f - 1) ^ i)) *
            sccTildePartialY f v₀ i (sccBigF f v₀) := by
  have hf0 := coeff_zero_sub_one hf
  have hFs : HasSubst (sccBigF f v₀) := HasSubst.of_constantCoeff_zero (constantCoeff_sccBigF f v₀)
  have hlhs : sccPartial f v₀ j (sccBigF f v₀) =
      ∑ i ∈ Finset.Icc 1 j, (coeff j ((f - 1) ^ i)) • sccTildePartial f v₀ i (sccBigF f v₀) := by
    rw [sccPartial_eq_sum_sccTildePartial hf j, LinearMap.sum_apply,
      sum_range_succ_eq_sum_Icc_one j (by rw [pow_zero, coeff_one,
        ite_eq_right_iff.mpr (by omega), zero_smul, LinearMap.zero_apply])]
    rfl
  have hrhs : ∑ h ∈ Finset.Icc 1 j,
        bivarOfX (bivarYCoeff j (sccBigF f v₀ ^ h)) * sccPartialY f v₀ h (sccBigF f v₀) =
      ∑ i ∈ Finset.Icc 1 j,
        bivarOfX (bivarYCoeff j (subst (sccBigF f v₀) (f - 1) ^ i)) *
          sccTildePartialY f v₀ i (sccBigF f v₀) := by
    trans ∑ h ∈ Finset.Icc 1 j, ∑ i ∈ Finset.Icc 1 j,
        (coeff h ((f - 1) ^ i)) •
          (bivarOfX (bivarYCoeff j (sccBigF f v₀ ^ h)) * sccTildePartialY f v₀ i (sccBigF f v₀))
    · refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [Finset.mem_Icc] at hh
      rw [sccPartialY_eq_sum_sccTildePartialY hf h, LinearMap.sum_apply, Finset.mul_sum,
        sum_range_succ_eq_sum_Icc_one h (by rw [pow_zero, coeff_one,
          ite_eq_right_iff.mpr (by omega), zero_smul, LinearMap.zero_apply, mul_zero])]
      trans ∑ i ∈ Finset.Icc 1 h, (coeff h ((f - 1) ^ i)) •
          (bivarOfX (bivarYCoeff j (sccBigF f v₀ ^ h)) * sccTildePartialY f v₀ i (sccBigF f v₀))
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.smul_apply, mul_smul_comm]
      · refine Finset.sum_subset (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) fun i hi hn ↦ ?_
        rw [Finset.mem_Icc] at hi hn; rw [coeff_pow_eq_zero_of_lt hf0 (by omega), zero_smul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [← subst_pow hFs, bivarYCoeff_subst_of_yCoeff_zero (bivarYCoeff_zero_sccBigF f v₀),
        map_sum, Finset.sum_mul, sum_range_succ_eq_sum_Icc_one j (by
          rw [coeff_pow_eq_zero_of_lt hf0 hi.1, zero_smul, map_zero, zero_mul])]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [map_smul, smul_mul_assoc]
  rw [hlhs, hrhs]

/-- Reduction of `SatisfiesBraidPolyEq (sccCoeff f v₀)` to the key tilde-operator identity on `F`
for all `j > 0`. -/
theorem satisfiesBraidPolyEq_of_sccTildePartial_sccBigF_eq {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀)
    (hF : ∀ j : ℕ, 0 < j →
      ∑ i ∈ Finset.Icc 1 j,
          (coeff j ((f - 1) ^ i)) • sccTildePartial f v₀ i (sccBigF f v₀) =
        ∑ i ∈ Finset.Icc 1 j,
          bivarOfX (bivarYCoeff j (subst (sccBigF f v₀) (f - 1) ^ i)) *
            sccTildePartialY f v₀ i (sccBigF f v₀)) :
    SatisfiesBraidPolyEq (sccCoeff f v₀) := by
  refine satisfiesBraidPolyEq_of_bivarCoeff_sccPartial_symm f v₀ fun i j k _ hj hk ↦ ?_
  rw [← coeff_bivarYCoeff, ← coeff_bivarYCoeff]; congr 1
  have hGk : sccPartial f v₀ k (sccBigG f v₀) =
      ∑ h ∈ Finset.Icc 1 k,
        bivarOfY (bivarYCoeff k (sccBigF f v₀ ^ h)) * sccPartialX f v₀ h (sccBigG f v₀) := by
    have hsw := congrArg bivarSwap ((sccPartial_sccBigF_eq_iff hf hk).mpr (hF k hk))
    rw [bivarSwap_sccPartial, bivarSwap_sccBigF, map_sum] at hsw; rw [hsw]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [map_mul, bivarSwap_bivarOfX, bivarSwap_sccPartialY, bivarSwap_sccBigF]
  rw [hGk, map_sum, ← bivarYCoeff_sccPartial_sccBigG hf hk]

end SeriesFAndReduction

end Papers.arxiv_2107_08340

end

end
