/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13024.BerryCurvature
public import Papers.arxiv_2110_13024.Defs
public import Papers.arxiv_2110_13024.DegreeAndWeyl
public import Papers.arxiv_2110_13024.SpinAndBerry
public import TauCeti.Geometry.Manifold.DeRham.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Calculus.DifferentialForm.Plane
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Global section obstruction, Stokes Chern computation, and spin-`S` Berry curvature

This module formalizes the topological obstruction to a global continuous or smooth spin-`1/2`
eigenstate section on `S²`, explicit spherical spin-`1/2` Berry connections and curvatures,
patched Stokes computation of the spin-`1/2` monopole Chern numbers `±1` via transition-function
winding, and the general spin-`S` Berry curvature `F_{m_S} = -m_S sin θ dθ ∧ dφ` and monopole
Chern number `C_{m_S} = -2 m_S` from Pierre Delplace, *Berry-Chern monopoles and spectral flows*
(`arXiv:2110.13024v1`, CC BY 4.0) under standard Lean axioms.

## Source correspondence

* Sections 2.3.3–2.3.4 (`eq:gauge_S`, `eq:gauge_N`, `eq:gaugeSN`, `eq:paradox`–`eq:chern_gauge`,
  `eq:transition_function`) and Section 3.1.1 (`eq:1040`–`eq:1056`, `eq:curvature_spin`,
  `eq:chern_berry_mon`) of `Berry-Chern_monopoles.tex` (`arXiv:2110.13024v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2110_13024

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix.Norms.Operator Real

/-! ### Section 2.3.3: No global continuous or smooth spin-`1/2` section on `S²` -/

private theorem unitSphereVec_norm_sq (θ φ : ℝ) : ∑ i : Fin 3, ‖unitSphereVec θ φ i‖ ^ 2 = 1 := by
  simp only [Fin.sum_univ_three, Fin.isValue, unitSphereVec_zero, unitSphereVec_one,
    unitSphereVec_two, Real.norm_eq_abs, sq_abs]
  linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq θ

/-- The spherical parameterization point `n(θ, φ)` on the unit two-sphere `S² ⊂ ℝ³`. -/
def nSphere (θ φ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 (unitSphereVec θ φ), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, one_pow]; exact unitSphereVec_norm_sq θ φ⟩
theorem nSphere_def (θ φ : ℝ) :
    (nSphere θ φ : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 (unitSphereVec θ φ) := (rfl)
@[simp] theorem coe_nSphere (θ φ : ℝ) :
    WithLp.ofLp (nSphere θ φ : EuclideanSpace ℝ (Fin 3)) = unitSphereVec θ φ := (rfl)

private theorem continuous_nSphere : Continuous (fun p : ℝ × ℝ ↦ nSphere p.1 p.2) := by
  refine continuous_induced_rng.2
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_))
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    unitSphereVec_zero, unitSphereVec_one, unitSphereVec_two] <;> fun_prop

private theorem orthonormal_two_parseval {e₀ e₁ v : Fin 2 → ℂ}
    (h00 : dotProduct (star e₀) e₀ = 1) (h11 : dotProduct (star e₁) e₁ = 1)
    (h01 : dotProduct (star e₀) e₁ = 0) :
    star (dotProduct (star e₀) v) * dotProduct (star e₀) v +
        star (dotProduct (star e₁) v) * dotProduct (star e₁) v = dotProduct (star v) v := by
  have h10 : dotProduct (star e₁) e₀ = 0 := by
    simpa [dotProduct, star_mul, mul_comm] using congrArg star h01
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def] at h00 h11 h01 h10
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![e₀ 0, e₁ 0; e₀ 1, e₁ 1]
  have hU1 : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, h00, h01, h10, h11]
  simpa [dotProduct, Fin.sum_univ_two, Matrix.mulVec, U, Matrix.conjTranspose_apply] using
    show dotProduct (star (Uᴴ *ᵥ v)) (Uᴴ *ᵥ v) = dotProduct (star v) v by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, _root_.mul_eq_one_comm.mp hU1, Matrix.vecMul_one]

private theorem continuousOn_int_const_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hint : ∀ x ∈ Icc a b, ∃ k : ℤ, g x = (k : ℝ)) :
    g b = g a := by
  by_contra hne
  obtain ⟨k₀, hk₀⟩ := hint a ⟨le_rfl, hab⟩; obtain ⟨k₁, hk₁⟩ := hint b ⟨hab, le_rfl⟩
  have hk : min k₀ k₁ + 1 ≤ max k₀ k₁ := by
    have : k₀ ≠ k₁ := fun h ↦ hne (by rw [hk₀, hk₁, h]); omega
  have h1 : ((min k₀ k₁ : ℤ) : ℝ) + 1 ≤ ((max k₀ k₁ : ℤ) : ℝ) := by exact_mod_cast hk
  have hm : (((min k₀ k₁ : ℤ) : ℝ) + 1 / 2) ∈ Set.uIcc (g a) (g b) := by
    rw [hk₀, hk₁]; exact ⟨by push_cast; linarith, by push_cast at h1 ⊢; linarith⟩
  obtain ⟨c, hc, hgc⟩ := intermediate_value_uIcc (by rwa [Set.uIcc_of_le hab]) hm
  obtain ⟨k, hk2⟩ := hint c (by rwa [Set.uIcc_of_le hab] at hc)
  have : (2 : ℤ) * k = 2 * min k₀ k₁ + 1 := by
    exact_mod_cast show (2 : ℝ) * k = 2 * ((min k₀ k₁ : ℤ) : ℝ) + 1 by linarith
  omega

private theorem continuousOn_sum_range {α : Type*} [TopologicalSpace α] (K : ℕ)
    (f : ℕ → α → ℝ) (s : Set α) (hf : ∀ k < K, ContinuousOn (f k) s) :
    ContinuousOn (fun x ↦ ∑ k ∈ Finset.range K, f k x) s := by
  induction K with | zero => simpa using continuousOn_const | succ n ih =>
    simp_rw [Finset.sum_range_succ]; exact (ih fun k hk ↦ hf k (by omega)).add (hf n (by omega))

private theorem prod_range_div_complex {f : ℕ → ℂ} (hf : ∀ i, f i ≠ 0) (n : ℕ) :
    ∏ i ∈ Finset.range n, f (i + 1) / f i = f n / f 0 := by
  induction n with | zero => simp [div_self (hf 0)] | succ k ih =>
    rw [Finset.prod_range_succ, ih]; field_simp [hf k, hf 0]

/-- No continuous unit `+1`-eigenstate section `ψ : S² → ℂ²` of `n · σ` exists globally on `S²`
(Section 2.3.3). -/
theorem no_global_continuous_spinHalf_section
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Fin 2 → ℂ) (hcont : Continuous ψ)
    (hspec : ∀ p,
      dotProduct (star (ψ p)) (ψ p) = 1 ∧ TauCeti.pauli (WithLp.ofLp p.1) *ᵥ ψ p = ψ p) :
    False := by
  let u : ℝ → ℝ → ℂ := fun θ φ ↦ dotProduct (star (spinHalfSouthSpinor θ φ)) (ψ (nSphere θ φ))
  have hψ := hcont.comp continuous_nSphere
  have hu_cont : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
    simp only [u, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
      spinHalfSouthSpinor_zero, spinHalfSouthSpinor_one]
    exact (((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_fst.div_const 2))).mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_snd)))).star.mul ((continuous_apply 0).comp
      hψ)).add ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_fst.div_const 2))).star.mul ((continuous_apply 1).comp hψ))
  have hu_ortho (θ φ : ℝ) :
      dotProduct (star (spinHalfMinusSouthSpinor θ φ)) (ψ (nSphere θ φ)) = 0 := by
    let P := TauCeti.pauli (unitSphereVec θ φ)
    have hP : P.IsHermitian := TauCeti.isHermitian_pauli _
    have h1 := congrArg (dotProduct (star (spinHalfMinusSouthSpinor θ φ))) (hspec (nSphere θ φ)).2
    have h2 : dotProduct (star (spinHalfMinusSouthSpinor θ φ)) (P *ᵥ ψ (nSphere θ φ)) =
        -dotProduct (star (spinHalfMinusSouthSpinor θ φ)) (ψ (nSphere θ φ)) := by
      rw [Matrix.dotProduct_mulVec, ← hP.eq, ← Matrix.star_mulVec,
        pauli_unitSphereVec_mulVec_minusSouth]; simp [dotProduct, Fin.sum_univ_two]
    have h2' : dotProduct (star (spinHalfMinusSouthSpinor θ φ))
        (TauCeti.pauli (WithLp.ofLp (nSphere θ φ).1) *ᵥ ψ (nSphere θ φ)) =
        -dotProduct (star (spinHalfMinusSouthSpinor θ φ)) (ψ (nSphere θ φ)) := h2
    exact (mul_eq_zero.mp (by linear_combination h2' - h1 : (2 : ℂ) * _ = 0)).resolve_left
      (by norm_num)
  have hu_unit (θ φ : ℝ) : star (u θ φ) * u θ φ = 1 := by
    have hp := orthonormal_two_parseval (spinHalfSouthSpinor_norm_sq θ φ)
      (spinHalfMinusSouthSpinor_norm_sq θ φ) (spinHalfSouthSpinor_dot_minus θ φ)
      (v := ψ (nSphere θ φ))
    rwa [hu_ortho, star_zero, zero_mul, add_zero, (hspec (nSphere θ φ)).1] at hp
  have hu_norm (θ φ : ℝ) : ‖u θ φ‖ = 1 := by
    have hsq : (‖u θ φ‖ ^ 2 : ℂ) = 1 := by
      simpa [Complex.normSq_eq_norm_sq, Complex.mul_conj', mul_comm] using hu_unit θ φ
    nlinarith [norm_nonneg (u θ φ), show ‖u θ φ‖ ^ 2 = 1 by exact_mod_cast hsq]
  have hu_ne (θ φ : ℝ) : u θ φ ≠ 0 := fun h0 ↦ by have := hu_norm θ φ; simp [h0] at this
  have hu_per (θ : ℝ) : u θ (2 * Real.pi) = u θ 0 := by
    have hn : nSphere θ (2 * Real.pi) = nSphere θ 0 := Subtype.ext (by ext i; fin_cases i <;> simp)
    have hs : spinHalfSouthSpinor θ (2 * Real.pi) = spinHalfSouthSpinor θ 0 := by
      ext i; fin_cases i
      · change spinHalfSouthSpinor θ (2 * Real.pi) 0 = spinHalfSouthSpinor θ 0 0
        simp [spinHalfSouthSpinor_zero, Complex.exp_neg, mul_comm Complex.I]
      · change spinHalfSouthSpinor θ (2 * Real.pi) 1 = spinHalfSouthSpinor θ 0 1
        simp [spinHalfSouthSpinor_one]
    simp only [u, hn, hs]
  have hu_north (φ : ℝ) : u 0 φ = Complex.exp (Complex.I * (φ : ℂ)) * u 0 0 := by
    have hn : nSphere 0 φ = nSphere 0 0 := Subtype.ext (by ext i; fin_cases i <;> simp)
    simp [u, hn, dotProduct, Fin.sum_univ_two, spinHalfSouthSpinor_zero, spinHalfSouthSpinor_one,
      ← Complex.exp_conj]
  have hu_south (φ : ℝ) : u Real.pi φ = u Real.pi 0 := by
    have hn : nSphere Real.pi φ = nSphere Real.pi 0 := Subtype.ext (by ext i; fin_cases i <;> simp)
    simp [u, hn, dotProduct, Fin.sum_univ_two, spinHalfSouthSpinor_zero, spinHalfSouthSpinor_one]
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    hu_cont.continuousOn (s := Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc 1 zero_lt_one
  obtain ⟨K0, hK0⟩ := exists_nat_gt (2 * Real.pi / δ)
  let K : ℕ := max K0 3; have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hstep_lt_δ : 2 * Real.pi / (K : ℝ) < δ := (div_lt_iff₀ hK_pos).2 (((div_lt_iff₀ hδ_pos).1
    (lt_of_lt_of_le hK0 (Nat.cast_le.mpr (le_max_left _ _)))).trans_eq (mul_comm _ _))
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * (2 * Real.pi / (K : ℝ))
  let r : ℝ → ℕ → ℂ := fun θ k ↦ u θ (t (k + 1)) / u θ (t k)
  have ht_mem {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) {k : ℕ} (hk : k ≤ K) :
      (θ, t k) ∈ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨hθ, mul_nonneg (Nat.cast_nonneg k) (by positivity), (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk) (by positivity)).trans_eq (mul_div_cancel₀ _ hK_pos.ne')⟩
  have hratio_re {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) {k : ℕ} (hk : k < K) : 0 < (r θ k).re := by
    have hdist : dist (θ, t (k + 1)) (θ, t k) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, show t (k + 1) - t k =
        2 * Real.pi / (K : ℝ) by dsimp [t]; push_cast; ring, abs_of_pos (by positivity)]
      exact hstep_lt_δ
    have hnorm_sub : ‖1 - r θ k‖ < 1 := by
      rw [norm_sub_rev, show r θ k - 1 = (u θ (t (k + 1)) - u θ (t k)) / u θ (t k) by
        dsimp [r]; field_simp [hu_ne θ (t k)], norm_div, hu_norm, div_one]
      simpa [dist_eq_norm] using hδ (θ, t (k + 1)) (ht_mem hθ (by omega)) (θ, t k)
        (ht_mem hθ hk.le) hdist
    have hre := (le_abs_self (1 - r θ k).re).trans (Complex.abs_re_le_norm _)
    simp only [Complex.sub_re, Complex.one_re] at hre; linarith
  let W : ℝ → ℝ := fun θ ↦ ∑ k ∈ Finset.range K, Complex.arg (r θ k)
  have hW_cont : ContinuousOn W (Icc (0 : ℝ) Real.pi) := continuousOn_sum_range K
    (fun k θ ↦ Complex.arg (r θ k)) _ fun k hk θ hθ ↦ (ContinuousAt.comp (f := fun y : ℝ ↦ r y k)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hratio_re hθ hk))))
      ((hu_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.div
        (hu_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
        (hu_ne θ (t k)))).continuousWithinAt
  have hW_int (θ : ℝ) : ∃ n : ℤ, W θ / (2 * Real.pi) = (n : ℝ) := by
    have hexp_W : Complex.exp ((W θ : ℂ) * Complex.I) = 1 := by
      rw [show (W θ : ℂ) * Complex.I = ∑ k ∈ Finset.range K, (Complex.arg (r θ k) : ℂ) * Complex.I
        by simp only [W, Complex.ofReal_sum, Finset.sum_mul], Complex.exp_sum]
      simp_rw [fun k ↦ show Complex.exp ((Complex.arg (r θ k) : ℂ) * Complex.I) = r θ k by
        simpa [r, norm_div, hu_norm] using Complex.norm_mul_exp_arg_mul_I (r θ k)]
      rw [prod_range_div_complex (fun k ↦ hu_ne θ (t k)) K, show t 0 = 0 by simp [t],
        show t K = 2 * Real.pi by dsimp [t]; exact mul_div_cancel₀ _ hK_pos.ne', hu_per,
        div_self (hu_ne θ 0)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp_W
    exact ⟨n, by rw [show W θ = (n : ℝ) * (2 * Real.pi) by simpa using congrArg Complex.im hn,
      mul_div_cancel_right₀ _ (by positivity)]⟩
  have hW_eq : W Real.pi = W 0 := (div_left_inj₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)).1
    (continuousOn_int_const_Icc Real.pi_pos.le (hW_cont.div_const _) fun θ _ ↦ hW_int θ)
  have hW_pi : W Real.pi = 0 := by simp [W, r, hu_south, div_self (hu_ne Real.pi 0)]
  have hW_zero : W 0 = 2 * Real.pi := by
    have hratio0 (k : ℕ) : r 0 k = Complex.exp (((2 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp [r]; rw [hu_north (t (k + 1)), hu_north (t k), mul_div_mul_right _ _ (hu_ne 0 0),
        ← Complex.exp_sub, show Complex.I * (t (k + 1) : ℂ) - Complex.I * (t k : ℂ) =
          ((2 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I by dsimp [t]; push_cast; ring]
    have harg0 (k : ℕ) : Complex.arg (r 0 k) = 2 * Real.pi / (K : ℝ) := by
      have hlt : 2 * Real.pi / (K : ℝ) < Real.pi := (div_lt_div_of_pos_left (by positivity)
        (by norm_num) (by exact_mod_cast (by omega : 2 < K) : (2 : ℝ) < K)).trans_eq (by ring)
      rw [hratio0 k, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
      exact ⟨by linarith [Real.pi_pos, div_pos Real.two_pi_pos hK_pos], by linarith⟩
    simp [W, harg0, mul_div_cancel₀ _ hK_pos.ne']
  linarith [Real.pi_pos, hW_eq, hW_pi, hW_zero]

/-- No smooth (`C^∞`) unit `+1`-eigenstate section `ψ : S² → ℂ²` of `n · σ` exists globally on
`S²` (Section 2.3.3). -/
theorem no_global_smooth_spinHalf_section
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Fin 2 → ℂ)
    (hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ) (hspec : ∀ p,
      dotProduct (star (ψ p)) (ψ p) = 1 ∧ TauCeti.pauli (WithLp.ofLp p.1) *ᵥ ψ p = ψ p) :
    False := no_global_continuous_spinHalf_section ψ hsmooth.continuous hspec

/-! ### Section 2.3.3–2.3.4: Spherical spin-`1/2` Berry connections and curvatures -/

/-- Spherical-coordinate south-gauge spin-`1/2` upper eigenstate `x ↦ |ψ_+^S(x₀, x₁)⟩`. -/
def spinHalfSouthSph (x : Fin 2 → ℝ) : Fin 2 → ℂ := spinHalfSouthSpinor (x 0) (x 1)
theorem spinHalfSouthSph_def (x : Fin 2 → ℝ) :
    spinHalfSouthSph x = spinHalfSouthSpinor (x 0) (x 1) := (rfl)
@[simp] theorem spinHalfSouthSph_apply (x : Fin 2 → ℝ) :
    spinHalfSouthSph x = spinHalfSouthSpinor (x 0) (x 1) := (rfl)

/-- Spherical-coordinate north-gauge spin-`1/2` upper eigenstate `x ↦ |ψ_+^N(x₀, x₁)⟩`. -/
def spinHalfNorthSph (x : Fin 2 → ℝ) : Fin 2 → ℂ := spinHalfNorthSpinor (x 0) (x 1)
theorem spinHalfNorthSph_def (x : Fin 2 → ℝ) :
    spinHalfNorthSph x = spinHalfNorthSpinor (x 0) (x 1) := (rfl)
@[simp] theorem spinHalfNorthSph_apply (x : Fin 2 → ℝ) :
    spinHalfNorthSph x = spinHalfNorthSpinor (x 0) (x 1) := (rfl)

/-- Spherical-coordinate south-gauge spin-`1/2` lower eigenstate `x ↦ |ψ_-(x₀, x₁)⟩`. -/
def spinHalfMinusSouthSph (x : Fin 2 → ℝ) : Fin 2 → ℂ := spinHalfMinusSouthSpinor (x 0) (x 1)
theorem spinHalfMinusSouthSph_def (x : Fin 2 → ℝ) :
    spinHalfMinusSouthSph x = spinHalfMinusSouthSpinor (x 0) (x 1) := (rfl)
@[simp] theorem spinHalfMinusSouthSph_apply (x : Fin 2 → ℝ) :
    spinHalfMinusSouthSph x = spinHalfMinusSouthSpinor (x 0) (x 1) := (rfl)

private noncomputable def proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
private noncomputable def proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1

private theorem berryConnCoeff_uSpinor (a b : ℝ → ℝ) {x : Fin 2 → ℝ} {a' b' : ℝ}
    (ha : HasDerivAt a a' (x 0)) (hb : HasDerivAt b b' (x 0))
    (horth : a (x 0) * a' + b (x 0) * b' = 0) :
    let ψ : (Fin 2 → ℝ) → Fin 2 → ℂ := fun y ↦
      ![(a (y 0) : ℂ) * Complex.exp (-Complex.I * (y 1 : ℂ)), (b (y 0) : ℂ)]
    berryConnCoeff ψ 0 x = 0 ∧ berryConnCoeff ψ 1 x = a (x 0) ^ 2 := by
  intro ψ
  have hr {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (x 0)) : HasFDerivAt (fun y : Fin 2 → ℝ ↦
      (g (y 0) : ℂ)) ((g' : ℂ) • (Complex.ofRealCLM.comp proj0)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (hg.comp_hasFDerivAt x proj0.hasFDerivAt)).congr_fderiv
      (by ext w; simp [proj0])
  have heC : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Complex.exp (-Complex.I * (y 1 : ℂ)))
      ((-Complex.I * Complex.exp (-Complex.I * (x 1 : ℂ))) • (Complex.ofRealCLM.comp proj1)) x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x proj1.hasFDerivAt).const_smul
      (-Complex.I)).cexp.congr_fderiv (by ext w; simp [proj1, smul_eq_mul]; ring)
  let e := Complex.exp (-Complex.I * (x 1 : ℂ))
  have hpi : HasFDerivAt ψ (ContinuousLinearMap.pi ![
      ((a (x 0) : ℂ) • ((-Complex.I * e) • (Complex.ofRealCLM.comp proj1)) +
        e • ((a' : ℂ) • (Complex.ofRealCLM.comp proj0))),
      ((b' : ℂ) • (Complex.ofRealCLM.comp proj0))]) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> [exact (hr ha).fun_mul heC; exact hr hb]
  have hexp : star e * e = 1 := by
    change star (Complex.exp (-Complex.I * (x 1 : ℂ))) * Complex.exp (-Complex.I * (x 1 : ℂ)) = 1
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
  have horthC : (a (x 0) : ℂ) * (a' : ℂ) + (b (x 0) : ℂ) * (b' : ℂ) = 0 := by exact_mod_cast horth
  rw [berryConnCoeff_def, berryConnCoeff_def, hpi.fderiv]
  simp only [ψ, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
    ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, proj0, proj1,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
    Pi.single_eq_of_ne zero_ne_one, Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul,
    mul_zero, add_zero, zero_add, mul_one, Complex.star_def, map_mul, Complex.conj_ofReal]
  constructor
  · have hdp : (a (x 0) : ℂ) * star e * (e * (a' : ℂ)) + (b (x 0) : ℂ) * (b' : ℂ) = 0 := by
      linear_combination (a (x 0) : ℂ) * (a' : ℂ) * hexp + horthC
    rw [← Complex.star_def]
    change (Complex.I * ((a (x 0) : ℂ) * star e * (e * (a' : ℂ)) +
      (b (x 0) : ℂ) * (b' : ℂ))).re = 0; rw [hdp, mul_zero, Complex.zero_re]
  · have hval : Complex.I * ((a (x 0) : ℂ) * star e * ((a (x 0) : ℂ) * (-Complex.I * e))) =
        ((a (x 0) ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination (a (x 0) : ℂ) ^ 2 * (-Complex.I ^ 2 * hexp - Complex.I_sq)
    have hre := congrArg Complex.re hval; rw [Complex.ofReal_re] at hre
    simpa [e, Complex.star_def, mul_assoc, mul_left_comm, mul_comm] using hre

private theorem hasDerivAt_cos_half (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-Real.sin (t / 2) / 2) t := by
  have hc := (Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
  exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private theorem hasDerivAt_sin_half (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) (Real.cos (t / 2) / 2) t := by
  have hs := (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
  exact (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private theorem contDiff_spinHalfSouthSph : ContDiff ℝ ∞ spinHalfSouthSph := by
  rw [contDiff_pi]; intro i; fin_cases i <;> simp only [spinHalfSouthSph_apply, Fin.zero_eta,
    Fin.mk_one, spinHalfSouthSpinor_zero, spinHalfSouthSpinor_one, ← Complex.ofRealCLM_apply] <;>
    fun_prop

private theorem berryConnCoeff_spinHalfSouthSph_vec (x : Fin 2 → ℝ) :
    berryConnCoeff spinHalfSouthSph 0 x = 0 ∧
      berryConnCoeff spinHalfSouthSph 1 x = Real.cos (x 0 / 2) ^ 2 := by
  rw [show spinHalfSouthSph = fun y : Fin 2 → ℝ ↦
      ![(Real.cos (y 0 / 2) : ℂ) * Complex.exp (-Complex.I * (y 1 : ℂ)),
        (Real.sin (y 0 / 2) : ℂ)] from funext fun y ↦ spinHalfSouthSpinor_def (y 0) (y 1)]
  exact berryConnCoeff_uSpinor (fun t ↦ Real.cos (t / 2)) (fun t ↦ Real.sin (t / 2))
    (hasDerivAt_cos_half (x 0)) (hasDerivAt_sin_half (x 0)) (by ring)

/-- Explicit south-gauge spin-`1/2` Berry connection (`eq:gauge_S`):
`A_θ^S = 0` and `A_φ^S = cos²(θ / 2)`. -/
theorem berryConnCoeff_spinHalfSouthSph (θ φ : ℝ) :
    berryConnCoeff spinHalfSouthSph 0 ![θ, φ] = 0 ∧
      berryConnCoeff spinHalfSouthSph 1 ![θ, φ] = Real.cos (θ / 2) ^ 2 :=
  berryConnCoeff_spinHalfSouthSph_vec ![θ, φ]

private theorem berryConnCoeff_spinHalfNorthSph_vec (x : Fin 2 → ℝ) :
    berryConnCoeff spinHalfNorthSph 0 x = 0 ∧
      berryConnCoeff spinHalfNorthSph 1 x = -(Real.sin (x 0 / 2) ^ 2) := by
  rw [show spinHalfNorthSph = fun y : Fin 2 → ℝ ↦
      Complex.exp (Complex.I * (y 1 : ℂ)) • spinHalfSouthSph y from
    funext fun y ↦ spinHalfNorthSpinor_eq_exp_smul_south (y 0) (y 1)]
  have hS := berryConnCoeff_spinHalfSouthSph_vec x
  have hgt (j : Fin 2) := berryConnCoeff_gauge_transform (ψ := spinHalfSouthSph)
    (χ := fun y : Fin 2 → ℝ ↦ y 1) j x (contDiff_spinHalfSouthSph.differentiable (by simp) x)
    proj1.differentiableAt (spinHalfSouthSpinor_norm_sq (x 0) (x 1))
  have h0 := hgt 0; have h1 := hgt 1
  simp only [show fderiv ℝ (fun y : Fin 2 → ℝ ↦ y 1) x = proj1 from proj1.hasFDerivAt.fderiv,
    proj1, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne one_ne_zero, Pi.single_eq_same,
    hS.1, hS.2, sub_zero] at h0 h1
  exact ⟨h0, h1.trans (by linarith [Real.sin_sq_add_cos_sq (x 0 / 2)])⟩

/-- Explicit north-gauge spin-`1/2` Berry connection (`eq:gauge_N`):
`A_θ^N = 0` and `A_φ^N = -sin²(θ / 2)`. -/
theorem berryConnCoeff_spinHalfNorthSph (θ φ : ℝ) :
    berryConnCoeff spinHalfNorthSph 0 ![θ, φ] = 0 ∧
      berryConnCoeff spinHalfNorthSph 1 ![θ, φ] = -(Real.sin (θ / 2) ^ 2) :=
  berryConnCoeff_spinHalfNorthSph_vec ![θ, φ]

/-- Gauge difference `A_φ^N - A_φ^S = -1` between north and south spin-`1/2` gauges (`eq:gaugeSN`).
-/
theorem berryConnCoeff_spinHalfNorth_sub_south (θ φ : ℝ) :
    berryConnCoeff spinHalfNorthSph 1 ![θ, φ] - berryConnCoeff spinHalfSouthSph 1 ![θ, φ] = -1 := by
  rw [(berryConnCoeff_spinHalfNorthSph θ φ).2, (berryConnCoeff_spinHalfSouthSph θ φ).2]
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private theorem berryCurvCoeff_sq_zero {ψ : (Fin 2 → ℝ) → Fin 2 → ℂ} {c : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    (h0 : ∀ y, berryConnCoeff ψ 0 y = 0) (h1 : ∀ y, berryConnCoeff ψ 1 y = c * f (y 0) ^ 2)
    {θ φ : ℝ} (hf : HasDerivAt f f' θ) : berryCurvCoeff ψ 0 1 ![θ, φ] = c * (2 * f θ * f') := by
  have h1d : HasDerivAt (fun t ↦ c * f t ^ 2) (c * (2 * f θ * f')) θ := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using ((hf.pow 2).const_mul c)
  have hd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ c * f (y 0) ^ 2)
      ((c * (2 * f θ * f')) • proj0) ![θ, φ] :=
    (h1d.comp_hasFDerivAt ![θ, φ] proj0.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [berryCurvCoeff_def, show berryConnCoeff ψ 0 = fun _ ↦ 0 from funext h0,
    show berryConnCoeff ψ 1 = fun y ↦ c * f (y 0) ^ 2 from funext h1, hd.fderiv]
  simp [proj0, mul_comm, mul_left_comm]

/-- Berry curvature of the south-gauge spin-`1/2` eigenstate (`eq:curvature_spin` for `S = 1/2`):
`F_{θφ} = -(1 / 2) sin θ`. -/
theorem berryCurvCoeff_spinHalfSouthSph (θ φ : ℝ) :
    berryCurvCoeff spinHalfSouthSph 0 1 ![θ, φ] = -(1 / 2) * Real.sin θ := by
  rw [berryCurvCoeff_sq_zero (c := 1) (fun y ↦ (berryConnCoeff_spinHalfSouthSph_vec y).1)
    (fun y ↦ by rw [(berryConnCoeff_spinHalfSouthSph_vec y).2, one_mul]) (hasDerivAt_cos_half θ)]
  have h2 := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2; linarith

/-- Berry curvature of the north-gauge spin-`1/2` eigenstate: `F_{θφ} = -(1 / 2) sin θ`. -/
theorem berryCurvCoeff_spinHalfNorthSph (θ φ : ℝ) :
    berryCurvCoeff spinHalfNorthSph 0 1 ![θ, φ] = -(1 / 2) * Real.sin θ := by
  rw [berryCurvCoeff_sq_zero (c := -1) (fun y ↦ (berryConnCoeff_spinHalfNorthSph_vec y).1)
    (fun y ↦ by rw [(berryConnCoeff_spinHalfNorthSph_vec y).2]; ring) (hasDerivAt_sin_half θ)]
  have h2 := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2; linarith

private theorem berryConnCoeff_spinHalfMinusSouthSph_vec (x : Fin 2 → ℝ) :
    berryConnCoeff spinHalfMinusSouthSph 0 x = 0 ∧
      berryConnCoeff spinHalfMinusSouthSph 1 x = Real.sin (x 0 / 2) ^ 2 := by
  rw [show spinHalfMinusSouthSph = fun y : Fin 2 → ℝ ↦
      ![(Real.sin (y 0 / 2) : ℂ) * Complex.exp (-Complex.I * (y 1 : ℂ)),
        ((-Real.cos (y 0 / 2) : ℝ) : ℂ)] from funext fun y ↦ by
      rw [spinHalfMinusSouthSph_apply, spinHalfMinusSouthSpinor_def, Complex.ofReal_neg]]
  exact berryConnCoeff_uSpinor (fun t ↦ Real.sin (t / 2)) (fun t ↦ -Real.cos (t / 2))
    (hasDerivAt_sin_half (x 0)) (hasDerivAt_cos_half (x 0)).neg (by ring)

/-- Berry curvature of the south-gauge lower spin-`1/2` eigenstate:
`F_{θφ}^- = (1 / 2) sin θ`. -/
theorem berryCurvCoeff_spinHalfMinusSouthSph (θ φ : ℝ) :
    berryCurvCoeff spinHalfMinusSouthSph 0 1 ![θ, φ] = (1 / 2) * Real.sin θ := by
  rw [berryCurvCoeff_sq_zero (c := 1) (fun y ↦ (berryConnCoeff_spinHalfMinusSouthSph_vec y).1)
    (fun y ↦ by rw [(berryConnCoeff_spinHalfMinusSouthSph_vec y).2, one_mul])
    (hasDerivAt_sin_half θ)]
  have h2 := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2; linarith

/-! ### Section 2.3.4: Stokes theorem hemisphere Chern computation and transition winding -/

private theorem sphere_sin_integral_norm (c : ℝ) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), c * Real.sin θ) =
      2 * c := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  field_simp [hpi]; ring

private theorem integral2_berryCurvCoeff_eq_boundary {m : ℕ}
    {ψ : (Fin 2 → ℝ) → Fin m → ℂ} (hψ : ContDiff ℝ 2 ψ) (a₁ a₂ b₁ b₂ : ℝ) :
    (∫ θ in a₁..b₁, ∫ φ in a₂..b₂, berryCurvCoeff ψ 0 1 ![θ, φ]) =
      ((∫ φ in a₂..b₂, berryConnCoeff ψ 1 ![b₁, φ]) -
        ∫ φ in a₂..b₂, berryConnCoeff ψ 1 ![a₁, φ]) -
      ((∫ θ in a₁..b₁, berryConnCoeff ψ 0 ![θ, b₂]) -
        ∫ θ in a₁..b₁, berryConnCoeff ψ 0 ![θ, a₂]) := by
  let e : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![
    ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]
  have he (z : ℝ × ℝ) : e z = ![z.1, z.2] := by ext i; fin_cases i <;> simp [e]
  let eta : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦
    berryConnCoeff ψ 0 (e z) • Prod.realPlaneDx z + berryConnCoeff ψ 1 (e z) • Prod.realPlaneDy z
  have heta (z : ℝ × ℝ) : ContDiffAt ℝ 1 eta z :=
    (((contDiff_berryConnCoeff 0 hψ).comp e.contDiff).contDiffAt.smul
      Prod.contDiff_realPlaneDx.contDiffAt).add
      (((contDiff_berryConnCoeff 1 hψ).comp e.contDiff).contDiffAt.smul
        Prod.contDiff_realPlaneDy.contDiffAt)
  have hstokes := TauCeti.integral2_extDeriv (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
    fun z _ ↦ heta z
  have hcurv (s t : ℝ) : extDeriv eta (s, t) ![(1, 0), (0, 1)] = berryCurvCoeff ψ 0 1 ![s, t] := by
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt
      ((heta (s, t)).differentiableAt one_ne_zero)]
    have hf (c : Fin 2) : fderiv ℝ (fun y ↦ berryConnCoeff ψ c (e y)) (s, t) =
        (fderiv ℝ (berryConnCoeff ψ c) ![s, t]).comp e := by
      have hc := ((contDiffAt_berryConnCoeff c (e (s, t)) hψ.contDiffAt).differentiableAt
        one_ne_zero).hasFDerivAt.comp (s, t) e.hasFDerivAt
      rw [show (fun y ↦ berryConnCoeff ψ c (e y)) = berryConnCoeff ψ c ∘ e from rfl, hc.fderiv, he]
    rw [show (fun y ↦ eta y (fun _ ↦ (0, 1))) = fun y ↦ berryConnCoeff ψ 1 (e y) from
        funext fun y ↦ by simp [eta, Prod.realPlaneDx_apply, Prod.realPlaneDy_apply],
      show (fun y ↦ eta y (fun _ ↦ (1, 0))) = fun y ↦ berryConnCoeff ψ 0 (e y) from
        funext fun y ↦ by simp [eta, Prod.realPlaneDx_apply, Prod.realPlaneDy_apply],
      hf 1, hf 0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, he, he,
      show (![1, 0] : Fin 2 → ℝ) = Pi.single 0 1 by ext i; fin_cases i <;> simp,
      show (![0, 1] : Fin 2 → ℝ) = Pi.single 1 1 by ext i; fin_cases i <;> simp, berryCurvCoeff_def]
  simp_rw [hcurv, eta, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    Prod.realPlaneDx_apply, Prod.realPlaneDy_apply, he, smul_eq_mul, mul_one, mul_zero, zero_add,
    add_zero] at hstokes; exact hstokes

/-- Patched Stokes theorem computation of the spin-`1/2` upper-band Chern number `C_+ = -1`,
via north/south hemispheres (`eq:paradox`–`eq:chern_gauge`), equator gauge difference, direct
spherical coordinate integration, and transition-function winding (`eq:transition_function`). -/
theorem stokes_spinHalf_chern_eq_neg_one :
    (2 * Real.pi)⁻¹ * ((∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            berryCurvCoeff spinHalfNorthSph 0 1 ![θ, φ]) +
          (∫ θ in (Real.pi / 2)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            berryCurvCoeff spinHalfSouthSph 0 1 ![θ, φ])) = -1 ∧
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (berryConnCoeff spinHalfNorthSph 1 ![Real.pi / 2, φ] -
            berryConnCoeff spinHalfSouthSph 1 ![Real.pi / 2, φ]) = -1 ∧
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          berryCurvCoeff spinHalfSouthSph 0 1 ![θ, φ] = -1 ∧
      -(2 * Real.pi * Complex.I)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (φ : ℂ)) *
            deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) φ = -1 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hN_smooth : ContDiff ℝ 2 spinHalfNorthSph := by
    rw [show spinHalfNorthSph = fun y : Fin 2 → ℝ ↦
        Complex.exp (Complex.I * (y 1 : ℂ)) • spinHalfSouthSph y from
      funext fun y ↦ spinHalfNorthSpinor_eq_exp_smul_south (y 0) (y 1)]
    exact (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp proj1.contDiff)).cexp).smul
      contDiff_spinHalfSouthSph).of_le (by simp)
  have hNH := integral2_berryCurvCoeff_eq_boundary hN_smooth 0 0 (Real.pi / 2) (2 * Real.pi)
  have hSH := integral2_berryCurvCoeff_eq_boundary
    (contDiff_spinHalfSouthSph.of_le (by simp)) (Real.pi / 2) 0 Real.pi (2 * Real.pi)
  have hNH_z : ∫ φ in (0 : ℝ)..(2 * Real.pi), berryConnCoeff spinHalfNorthSph 1 ![0, φ] = 0 := by
    simp_rw [fun φ ↦ (berryConnCoeff_spinHalfNorthSph 0 φ).2]; simp
  have hSH_z : ∫ φ in (0 : ℝ)..(2 * Real.pi), berryConnCoeff spinHalfSouthSph 1 ![Real.pi, φ] =
      0 := by simp_rw [fun φ ↦ (berryConnCoeff_spinHalfSouthSph Real.pi φ).2]; simp
  have hNH_s (φ₀ : ℝ) : ∫ θ in (0 : ℝ)..(Real.pi / 2), berryConnCoeff spinHalfNorthSph 0 ![θ, φ₀] =
      0 := by simp_rw [fun θ ↦ (berryConnCoeff_spinHalfNorthSph θ φ₀).1]; simp
  have hSH_s (φ₀ : ℝ) : ∫ θ in (Real.pi / 2)..Real.pi, berryConnCoeff spinHalfSouthSph 0 ![θ, φ₀] =
      0 := by simp_rw [fun θ ↦ (berryConnCoeff_spinHalfSouthSph θ φ₀).1]; simp
  rw [hNH_z, sub_zero, hNH_s (2 * Real.pi), hNH_s 0, sub_self, sub_zero] at hNH
  rw [hSH_z, zero_sub, hSH_s (2 * Real.pi), hSH_s 0, sub_self, sub_zero] at hSH
  have heq_int : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (berryConnCoeff spinHalfNorthSph 1 ![Real.pi / 2, φ] -
        berryConnCoeff spinHalfSouthSph 1 ![Real.pi / 2, φ]) = -1 := by
    simp_rw [berryConnCoeff_spinHalfNorth_sub_south, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]; field_simp [hpi]
  have hpatches : (2 * Real.pi)⁻¹ * ((∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          berryCurvCoeff spinHalfNorthSph 0 1 ![θ, φ]) + (∫ θ in (Real.pi / 2)..Real.pi,
          ∫ φ in (0 : ℝ)..(2 * Real.pi), berryCurvCoeff spinHalfSouthSph 0 1 ![θ, φ])) = -1 := by
    rw [hNH, hSH, ← heq_int]; congr 1; rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub]
    · exact intervalIntegrable_const.congr fun φ _ ↦
        (berryConnCoeff_spinHalfNorthSph (Real.pi / 2) φ).2.symm
    · exact intervalIntegrable_const.congr fun φ _ ↦
        (berryConnCoeff_spinHalfSouthSph (Real.pi / 2) φ).2.symm
  have hdirect : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      berryCurvCoeff spinHalfSouthSph 0 1 ![θ, φ] = -1 := by
    simp_rw [berryCurvCoeff_spinHalfSouthSph]; rw [sphere_sin_integral_norm]; norm_num
  have hwinding : -(2 * Real.pi * Complex.I)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (φ : ℂ)) *
        deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) φ = -1 := by
    have hint (φ : ℝ) : Complex.exp (-Complex.I * (φ : ℂ)) *
        deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) φ = Complex.I := by
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ
        (hasDerivAt_id φ)).const_mul Complex.I
      rw [show deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) φ =
          Complex.I * Complex.exp (Complex.I * (φ : ℂ)) by simpa [mul_comm] using hc.cexp.deriv,
        mul_left_comm, ← Complex.exp_add,
        show -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
    simp_rw [hint, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    have hpiC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [hpiC]; push_cast; rfl
  exact ⟨hpatches, heq_int, hdirect, hwinding⟩

/-- The lower spin-`1/2` band Chern number equals `+1`, satisfying the topological charge sum rule
`(-1 : ℝ) + 1 = 0` (`eq:chern_constraint`). -/
theorem stokes_spinHalf_minus_chern_eq_pos_one :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        berryCurvCoeff spinHalfMinusSouthSph 0 1 ![θ, φ]) = 1 ∧
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          berryCurvCoeff spinHalfSouthSph 0 1 ![θ, φ]) +
        (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          berryCurvCoeff spinHalfMinusSouthSph 0 1 ![θ, φ]) = 0 := by
  have hpos : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      berryCurvCoeff spinHalfMinusSouthSph 0 1 ![θ, φ]) = 1 := by
    simp_rw [berryCurvCoeff_spinHalfMinusSouthSph]; rw [sphere_sin_integral_norm]; norm_num
  exact ⟨hpos, by rw [stokes_spinHalf_chern_eq_neg_one.2.2.1, hpos]; ring⟩

/-! ### Section 3.1.1: General spin-`S` Berry curvature and monopole Chern number -/

/-- The Euler-rotated spin-`S` eigenstate `V(θ, φ) |m_S, e_z⟩` where
`V(θ, φ) = exp(-i φ S_z) exp(-i θ S_y)`. -/
def spinRotatedEulerState (N : ℕ) (m : Fin (N + 1)) (θ φ : ℝ) : Fin (N + 1) → ℂ :=
  (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) *ᵥ Pi.single m 1
theorem spinRotatedEulerState_def (N : ℕ) (m : Fin (N + 1)) (θ φ : ℝ) :
    spinRotatedEulerState N m θ φ =
      (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) *ᵥ Pi.single m 1 := (rfl)
@[simp] theorem spinRotatedEulerState_apply (N : ℕ) (m : Fin (N + 1)) (θ φ : ℝ)
    (i : Fin (N + 1)) : spinRotatedEulerState N m θ φ i =
      (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i m := by
  simp [spinRotatedEulerState_def, Matrix.mulVec_single]

private theorem contDiff_exp_neg_I_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ ∞ fun t : ℝ ↦ NormedSpace.exp ((Complex.I * (-t : ℂ)) • A) :=
  (contDiff_iff_contDiffAt.2 fun M ↦ (NormedSpace.exp_analytic M).contDiffAt).comp
    ((contDiff_const.mul Complex.ofRealCLM.contDiff.neg).smul contDiff_const)

/-- Smoothness of `spinRotatedEulerState N m` as a function of spherical angles `(θ, φ)`. -/
theorem contDiff_spinRotatedEulerState (N : ℕ) (m : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ spinRotatedEulerState N m (x 0) (x 1)) := by
  rw [contDiff_pi]; intro i
  rw [show (fun x : Fin 2 → ℝ ↦ spinRotatedEulerState N m (x 0) (x 1) i) = fun x : Fin 2 → ℝ ↦
      (NormedSpace.exp ((Complex.I * (-x 1 : ℂ)) • spinZ N) *
        NormedSpace.exp ((Complex.I * (-x 0 : ℂ)) • spinY N)) i m from
    funext fun x ↦ by simp [coe_spinRotUEuler]]
  let entryCLM : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ →L[ℝ] ℂ := LinearMap.mkContinuous
    { toFun := fun M ↦ M i m, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun M ↦ by
      dsimp; rw [one_mul, Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.single_le_sum (f := fun k : Fin (N + 1) ↦ ‖M i k‖₊)
        (fun _ _ ↦ bot_le) (Finset.mem_univ m)).trans
        (Finset.le_sup (f := fun r ↦ ∑ k : Fin (N + 1), ‖M r k‖₊) (Finset.mem_univ i))
  exact entryCLM.contDiff.comp (((contDiff_exp_neg_I_smul (spinZ N)).comp proj1.contDiff).mul
    ((contDiff_exp_neg_I_smul (spinY N)).comp proj0.contDiff))

/-- Orthonormality of the Euler-rotated spin-`S` eigenbasis `{V(θ, φ) |m_S, e_z⟩}`. -/
theorem spinRotatedEulerState_orthonormal (N : ℕ) (θ φ : ℝ) (m p : Fin (N + 1)) :
    dotProduct (star (spinRotatedEulerState N m θ φ)) (spinRotatedEulerState N p θ φ) =
      if m = p then 1 else 0 := by
  let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := spinRotUEuler N θ φ
  have hV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp (spinRotUEuler N θ φ).2
  rw [spinRotatedEulerState_def, spinRotatedEulerState_def]
  change dotProduct (star (V *ᵥ Pi.single m 1)) (V *ᵥ Pi.single p 1) = _
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV, Matrix.vecMul_one]
  by_cases h : m = p <;> simp [h]

/-- `n(θ, φ) · Ŝ (V(θ, φ) |m_S, e_z⟩) = m_S (V(θ, φ) |m_S, e_z⟩)`. -/
theorem spinDot_unitSphereVec_mulVec_spinRotatedEulerState (N : ℕ) (m : Fin (N + 1)) (θ φ : ℝ) :
    spinDot N (unitSphereVec θ φ) *ᵥ spinRotatedEulerState N m θ φ =
      (spinProj N m : ℂ) • spinRotatedEulerState N m θ φ := by
  have hV : star (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) *
      (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (spinRotUEuler N θ φ).2
  rw [spinRotatedEulerState_def, ← spinRotUEuler_conj_spinZ N θ φ, Matrix.mulVec_mulVec,
    mul_assoc (_ * spinZ N), hV, mul_one, ← Matrix.mulVec_mulVec, spinZ_mulVec_single,
    Matrix.mulVec_smul]

private theorem exp_I_conj_add {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℂ) (a b c d : ℝ) :
    NormedSpace.exp ((Complex.I * (a : ℂ)) • A) *
        (NormedSpace.exp ((Complex.I * (b : ℂ)) • A) * M *
          NormedSpace.exp ((Complex.I * (c : ℂ)) • A)) *
        NormedSpace.exp ((Complex.I * (d : ℂ)) • A) =
      NormedSpace.exp ((Complex.I * ((a + b : ℝ) : ℂ)) • A) * M *
        NormedSpace.exp ((Complex.I * ((c + d : ℝ) : ℂ)) • A) := by
  have had (x y : ℝ) : NormedSpace.exp ((Complex.I * (x : ℂ)) • A) *
      NormedSpace.exp ((Complex.I * (y : ℂ)) • A) =
      NormedSpace.exp ((Complex.I * ((x + y : ℝ) : ℂ)) • A) := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _), ← add_smul,
      show Complex.I * (x : ℂ) + Complex.I * (y : ℂ) = Complex.I * ((x + y : ℝ) : ℂ) by
        push_cast; ring]
  simp only [mul_assoc]; rw [had, ← mul_assoc (NormedSpace.exp ((Complex.I * (a : ℂ)) • A)), had,
    ← mul_assoc]

private theorem star_exp_neg_I_herm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (t : ℝ) :
    star (NormedSpace.exp ((Complex.I * (-t : ℂ)) • A)) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • A) := by
  change (NormedSpace.exp ((Complex.I * (-t : ℂ)) • A))ᴴ = _
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq,
    show star (Complex.I * (-t : ℂ)) = Complex.I * (t : ℂ) by simp]

private theorem spinRotUEuler_conj_eq (N : ℕ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (θ φ : ℝ) :
    (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * M *
        star (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
      NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) *
        (NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N) * M *
          NormedSpace.exp ((Complex.I * (θ : ℂ)) • spinY N)) *
        NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) := by
  rw [coe_spinRotUEuler, star_mul, star_exp_neg_I_herm (spinZ_isHermitian N),
    star_exp_neg_I_herm (spinY_isHermitian N)]; simp only [mul_assoc]

private theorem hasFDerivAt_spinDot_unitSphereVec (N : ℕ) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ spinDot N (unitSphereVec (y 0) (y 1)))
      (proj0.smulRight (spinDot N ![Real.cos (x 0) * Real.cos (x 1),
          Real.cos (x 0) * Real.sin (x 1), -Real.sin (x 0)]) +
        proj1.smulRight ((Real.sin (x 0) : ℂ) • spinDot N ![-Real.sin (x 1), Real.cos (x 1), 0]))
      x := by
  let P (j : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j
  have dC {g : ℝ → ℝ} {g' : ℝ} (i : Fin 2) (hg : HasDerivAt g g' (x i)) :
      HasFDerivAt (fun y : Fin 2 → ℝ ↦ (g (y i) : ℂ))
        ((g' : ℂ) • (Complex.ofRealCLM.comp (P i))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (hg.comp_hasFDerivAt x (P i).hasFDerivAt)).congr_fderiv
      (by ext v; simp [P, Complex.real_smul])
  have hs0 := dC 0 (Real.hasDerivAt_sin (x 0))
  have hc0 := dC 0 (Real.hasDerivAt_cos (x 0))
  have hs1 := dC 1 (Real.hasDerivAt_sin (x 1))
  have hc1 := dC 1 (Real.hasDerivAt_cos (x 1))
  have hent (i j : Fin (N + 1)) :
      HasFDerivAt (fun y : Fin 2 → ℝ ↦ spinDot N (unitSphereVec (y 0) (y 1)) i j)
        ((((Real.cos (x 0) * Real.cos (x 1) : ℝ) : ℂ) * spinX N i j) •
            (Complex.ofRealCLM.comp (P 0)) +
          (((Real.sin (x 0) * (-Real.sin (x 1)) : ℝ) : ℂ) * spinX N i j) •
            (Complex.ofRealCLM.comp (P 1)) +
          ((((Real.cos (x 0) * Real.sin (x 1) : ℝ) : ℂ) * spinY N i j) •
            (Complex.ofRealCLM.comp (P 0)) +
          (((Real.sin (x 0) * Real.cos (x 1) : ℝ) : ℂ) * spinY N i j) •
            (Complex.ofRealCLM.comp (P 1))) +
          (((-Real.sin (x 0) : ℝ) : ℂ) * spinZ N i j) •
            (Complex.ofRealCLM.comp (P 0))) x := by
    have hxy := (((hs0.mul hc1).const_mul (spinX N i j)).add
      ((hs0.mul hs1).const_mul (spinY N i j))).add (hc0.const_mul (spinZ N i j))
    refine (hxy.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [spinDot_apply, unitSphereVec_zero, unitSphereVec_one, unitSphereVec_two]; ring)
      ).congr_fderiv ?_
    ext v
    simp only [P, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_neg]
    ring
  refine ((hasFDerivAt_pi (φ := fun i (y : Fin 2 → ℝ) ↦ spinDot N (unitSphereVec (y 0) (y 1)) i)
    (x := x)).2 fun i ↦ (hasFDerivAt_pi (φ := fun j (y : Fin 2 → ℝ) ↦
      spinDot N (unitSphereVec (y 0) (y 1)) i j) (x := x)).2 fun j ↦ hent i j).congr_fderiv ?_
  ext v i j
  change (((((Real.cos (x 0) * Real.cos (x 1) : ℝ) : ℂ) * spinX N i j) •
        (Complex.ofRealCLM.comp (P 0)) +
      (((Real.sin (x 0) * (-Real.sin (x 1)) : ℝ) : ℂ) * spinX N i j) •
        (Complex.ofRealCLM.comp (P 1)) +
      ((((Real.cos (x 0) * Real.sin (x 1) : ℝ) : ℂ) * spinY N i j) •
        (Complex.ofRealCLM.comp (P 0)) +
      (((Real.sin (x 0) * Real.cos (x 1) : ℝ) : ℂ) * spinY N i j) •
        (Complex.ofRealCLM.comp (P 1))) +
      (((-Real.sin (x 0) : ℝ) : ℂ) * spinZ N i j) •
        (Complex.ofRealCLM.comp (P 0))) v) =
    (proj0 v : ℂ) * spinDot N ![Real.cos (x 0) * Real.cos (x 1),
        Real.cos (x 0) * Real.sin (x 1), -Real.sin (x 0)] i j +
      (proj1 v : ℂ) * ((Real.sin (x 0) : ℂ) * spinDot N ![-Real.sin (x 1), Real.cos (x 1), 0] i j)
  simp only [P, add_apply, smul_apply, proj0, proj1, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, spinDot_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero]
  ring

private theorem fderiv_spinDot_unitSphereVec_zero (N : ℕ) (θ φ : ℝ) :
    fderiv ℝ (fun x : Fin 2 → ℝ ↦ spinDot N (unitSphereVec (x 0) (x 1))) ![θ, φ] (Pi.single 0 1) =
      (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * spinX N *
        star (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
  rw [(hasFDerivAt_spinDot_unitSphereVec N ![θ, φ]).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, proj0, proj1,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero]
  have hX : spinX N = NormedSpace.exp ((Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) • spinY N) *
      spinZ N * NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • spinY N) := by
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_neg] using
      (exp_neg_I_smul_spinY_conj_spinZ N (Real.pi / 2)).symm
  rw [spinRotUEuler_conj_eq]; conv_rhs => rw [hX]
  rw [show (-θ : ℂ) = ((-θ : ℝ) : ℂ) from (Complex.ofReal_neg θ).symm, exp_I_conj_add,
    show -θ + -(Real.pi / 2) = -(θ + Real.pi / 2) by ring, show Real.pi / 2 + θ = θ + Real.pi / 2
      by ring, Complex.ofReal_neg, ← spinRotUEuler_conj_eq, spinRotUEuler_conj_spinZ]
  simp [unitSphereVec_def, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]

private theorem fderiv_spinDot_unitSphereVec_one (N : ℕ) (θ φ : ℝ) :
    fderiv ℝ (fun x : Fin 2 → ℝ ↦ spinDot N (unitSphereVec (x 0) (x 1))) ![θ, φ] (Pi.single 1 1) =
      (Real.sin θ : ℂ) • ((spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * spinY N *
        star (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) := by
  rw [(hasFDerivAt_spinDot_unitSphereVec N ![θ, φ]).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, proj0, proj1,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne zero_ne_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, zero_add]
  have hYconst : NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N) * spinY N *
      NormedSpace.exp ((Complex.I * (θ : ℂ)) • spinY N) = spinY N := by
    rw [(((Commute.refl (spinY N)).smul_left _).exp_left).eq, mul_assoc, show (Complex.I * (-θ : ℂ))
      • spinY N = -((Complex.I * (θ : ℂ)) • spinY N) by simp [neg_smul], Matrix.exp_neg_mul_exp,
      mul_one]
  have hY : spinY N = NormedSpace.exp ((Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) • spinZ N) *
      ((Real.cos (Real.pi / 2) : ℂ) • spinZ N + (Real.sin (Real.pi / 2) : ℂ) • spinX N) *
      NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • spinZ N) := by
    simpa [unitSphereVec_def, spinDot_def, Complex.ofReal_neg] using
      (exp_neg_I_smul_spinZ_conj N (Real.pi / 2) (Real.pi / 2)).symm
  rw [spinRotUEuler_conj_eq, hYconst]; conv_rhs => rw [hY]
  rw [show (-φ : ℂ) = ((-φ : ℝ) : ℂ) from (Complex.ofReal_neg φ).symm, exp_I_conj_add,
    show -φ + -(Real.pi / 2) = -(φ + Real.pi / 2) by ring, Complex.ofReal_neg,
    show Real.pi / 2 + φ = φ + Real.pi / 2 by ring, exp_neg_I_smul_spinZ_conj]
  simp [unitSphereVec_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private theorem dotProduct_star_unitary_conj_mulVec {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (u w : Fin n → ℂ) :
    dotProduct (star ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ u)) (((U : Matrix (Fin n) (Fin n) ℂ) * M *
        star (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w)) =
      dotProduct (star u) (M *ᵥ w) := by
  have hU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU' : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [Matrix.mulVec_mulVec, mul_assoc ((U : _) * M), hU, mul_one, ← Matrix.mulVec_mulVec,
    Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU', Matrix.vecMul_one]

/-- Derivative matrix-element identities (`eq:1040`–`eq:1041`) for the Euler-rotated spin-`S`
eigenstates: `⟨m, n| ∂_θ(n · Ŝ) |p, n⟩ = ⟨m, e_z| S_x |p, e_z⟩` and
`⟨p, n| ∂_φ(n · Ŝ) |m, n⟩ = sin θ ⟨p, e_z| S_y |m, e_z⟩`. -/
theorem spinRotatedEulerState_matrixElement_deriv (N : ℕ) (m p : Fin (N + 1)) (θ φ : ℝ) :
    dotProduct (star (spinRotatedEulerState N m θ φ))
        (fderiv ℝ (fun x : Fin 2 → ℝ ↦ spinDot N (unitSphereVec (x 0) (x 1))) ![θ, φ]
            (Pi.single 0 1) *ᵥ spinRotatedEulerState N p θ φ) =
        dotProduct (star (Pi.single m 1)) (spinX N *ᵥ Pi.single p 1) ∧
      dotProduct (star (spinRotatedEulerState N p θ φ))
          (fderiv ℝ (fun x : Fin 2 → ℝ ↦ spinDot N (unitSphereVec (x 0) (x 1))) ![θ, φ]
              (Pi.single 1 1) *ᵥ spinRotatedEulerState N m θ φ) =
        (Real.sin θ : ℂ) * dotProduct (star (Pi.single p 1)) (spinY N *ᵥ Pi.single m 1) := by
  constructor
  · rw [fderiv_spinDot_unitSphereVec_zero, spinRotatedEulerState_def, spinRotatedEulerState_def]
    exact dotProduct_star_unitary_conj_mulVec (spinRotUEuler N θ φ) (spinX N)
      (Pi.single m 1) (Pi.single p 1)
  · rw [fderiv_spinDot_unitSphereVec_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      spinRotatedEulerState_def, spinRotatedEulerState_def, dotProduct_star_unitary_conj_mulVec
        (spinRotUEuler N θ φ) (spinY N) (Pi.single p 1) (Pi.single m 1)]

private theorem dotProduct_single_mulVec_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n) : dotProduct (star (Pi.single a 1)) (M *ᵥ Pi.single b 1) = M a b := by
  simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]

private theorem spin_offdiag_denom_eq (N : ℕ) (m p : Fin (N + 1)) :
    (spinX N m p * spinY N p m - spinY N m p * spinX N p m) /
        ((spinProj N m - spinProj N p : ℝ) : ℂ) ^ 2 =
      spinX N m p * spinY N p m - spinY N m p * spinX N p m := by
  by_cases h1 : (m : ℕ) + 1 = (p : ℕ)
  · have hd : ((spinProj N m - spinProj N p : ℝ) : ℂ) = 1 := by
      simp only [spinProj_def]; rw [show (p : ℝ) = (m : ℝ) + 1 by exact_mod_cast h1.symm]
      push_cast; ring
    rw [hd, one_pow, div_one]
  · by_cases h2 : (p : ℕ) + 1 = (m : ℕ)
    · have hd : ((spinProj N m - spinProj N p : ℝ) : ℂ) = -1 := by
        simp only [spinProj_def]; rw [show (m : ℝ) = (p : ℝ) + 1 by exact_mod_cast h2.symm]
        push_cast; ring
      rw [hd, neg_one_sq, div_one]
    · simp [spinX_apply, spinY_apply, spinPlus_apply, spinMinus_apply, h1, h2]

/-- General spin-`S` Berry curvature (`eq:curvature_spin`):
`F_{θφ}^{(m_S)} = -m_S sin θ`. -/
theorem spinRotatedEulerState_berryCurvCoeff (N : ℕ) (m : Fin (N + 1)) (θ φ : ℝ) :
    berryCurvCoeff (fun x : Fin 2 → ℝ ↦ spinRotatedEulerState N m (x 0) (x 1)) 0 1 ![θ, φ] =
      -spinProj N m * Real.sin θ := by
  let H : (Fin 2 → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun x ↦ spinDot N (unitSphereVec (x 0) (x 1))
  let ψ : Fin (N + 1) → (Fin 2 → ℝ) → Fin (N + 1) → ℂ :=
    fun p x ↦ spinRotatedEulerState N p (x 0) (x 1)
  let E : Fin (N + 1) → (Fin 2 → ℝ) → ℝ := fun p _ ↦ spinProj N p
  have hgap : ∀ p : Fin (N + 1), p ≠ m → E p ![θ, φ] ≠ E m ![θ, φ] := fun p hp heq ↦ hp <| Fin.ext
    (Nat.cast_injective (R := ℝ) (by dsimp [E] at heq; rw [spinProj_def, spinProj_def] at heq
                                     linarith))
  have hψm : ContDiffAt ℝ 2 (ψ m) ![θ, φ] :=
    ((contDiff_spinRotatedEulerState N m).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hHF := hellmann_feynman_berryCurvCoeff H ψ E m 0 1 ![θ, φ]
    (Eventually.of_forall fun y ↦ spinDot_isHermitian N _)
    (hasFDerivAt_spinDot_unitSphereVec N ![θ, φ]).differentiableAt hψm
    (differentiableAt_const (spinProj N m)) (Eventually.of_forall fun y ↦ by
      simpa using spinRotatedEulerState_orthonormal N (y 0) (y 1) m m) (Eventually.of_forall fun y ↦
      spinDot_unitSphereVec_mulVec_spinRotatedEulerState N m (y 0) (y 1))
    (fun p q ↦ spinRotatedEulerState_orthonormal N θ φ p q)
    (fun p ↦ spinDot_unitSphereVec_mulVec_spinRotatedEulerState N p θ φ) hgap
  have hterm (p : Fin (N + 1)) :
      (dotProduct (star (ψ m ![θ, φ])) (fderiv ℝ H ![θ, φ] (Pi.single 0 1) *ᵥ ψ p ![θ, φ]) *
        dotProduct (star (ψ p ![θ, φ])) (fderiv ℝ H ![θ, φ] (Pi.single 1 1) *ᵥ ψ m ![θ, φ]) -
       dotProduct (star (ψ m ![θ, φ])) (fderiv ℝ H ![θ, φ] (Pi.single 1 1) *ᵥ ψ p ![θ, φ]) *
        dotProduct (star (ψ p ![θ, φ])) (fderiv ℝ H ![θ, φ] (Pi.single 0 1) *ᵥ ψ m ![θ, φ])) /
        ((E m ![θ, φ] - E p ![θ, φ] : ℝ) : ℂ) ^ 2 =
      (Real.sin θ : ℂ) * (spinX N m p * spinY N p m - spinY N m p * spinX N p m) := by
    have hmp := spinRotatedEulerState_matrixElement_deriv N m p θ φ
    have hpm := spinRotatedEulerState_matrixElement_deriv N p m θ φ
    simp only [ψ, H, E, Matrix.cons_val_zero, Matrix.cons_val_one] at hmp hpm ⊢
    simp only [hmp.1, hmp.2, hpm.1, hpm.2, dotProduct_single_mulVec_single]
    rw [show (spinX N m p * ((Real.sin θ : ℂ) * spinY N p m) - (Real.sin θ : ℂ) * spinY N m p *
        spinX N p m) / ((spinProj N m - spinProj N p : ℝ) : ℂ) ^ 2 = (Real.sin θ : ℂ) *
        ((spinX N m p * spinY N p m - spinY N m p * spinX N p m) /
        ((spinProj N m - spinProj N p : ℝ) : ℂ) ^ 2) by ring, spin_offdiag_denom_eq]
  have hsum_erase : ∑ p ∈ Finset.univ.erase m,
      (spinX N m p * spinY N p m - spinY N m p * spinX N p m) = Complex.I * (spinProj N m : ℂ) := by
    have hsum_univ := Finset.add_sum_erase Finset.univ
      (fun p : Fin (N + 1) ↦ spinX N m p * spinY N p m - spinY N m p * spinX N p m)
      (Finset.mem_univ m)
    have hmat : (∑ p : Fin (N + 1), (spinX N m p * spinY N p m - spinY N m p * spinX N p m)) =
        (spinX N * spinY N - spinY N * spinX N) m m := by rw [Finset.sum_sub_distrib]; rfl
    rw [show spinX N m m * spinY N m m - spinY N m m * spinX N m m = 0 by ring, zero_add]
      at hsum_univ
    rw [hsum_univ, hmat, spinX_mul_spinY_sub]; simp
  rw [hHF]; simp_rw [hterm, ← Finset.mul_sum, hsum_erase]
  have hI : Complex.I * ((Real.sin θ : ℂ) * (Complex.I * (spinProj N m : ℂ))) =
      ((-spinProj N m * Real.sin θ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (Real.sin θ : ℂ) * (spinProj N m : ℂ) * Complex.I_sq
  rw [hI, Complex.ofReal_re]

/-- General spin-`S` monopole Chern number (`eq:chern_berry_mon`):
`C_{m_S} = -2 m_S = sphereChernNumber (spinTargetBerryCurv m_S)`. -/
theorem spinRotatedEulerState_chernNumber_eq (N : ℕ) (m : Fin (N + 1)) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        berryCurvCoeff (fun x : Fin 2 → ℝ ↦ spinRotatedEulerState N m (x 0) (x 1)) 0 1 ![θ, φ]) =
        -2 * spinProj N m ∧
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        berryCurvCoeff (fun x : Fin 2 → ℝ ↦ spinRotatedEulerState N m (x 0) (x 1)) 0 1 ![θ, φ]) =
        sphereChernNumber (spinTargetBerryCurv (spinProj N m)) := by
  have hval : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      berryCurvCoeff (fun x : Fin 2 → ℝ ↦ spinRotatedEulerState N m (x 0) (x 1)) 0 1 ![θ, φ]) =
      -2 * spinProj N m := by
    simp_rw [spinRotatedEulerState_berryCurvCoeff]; rw [sphere_sin_integral_norm]; ring
  exact ⟨hval, hval.trans (spinTarget_chernNumber_eq (spinProj N m)).symm⟩

end Papers.arxiv_2110_13024
end
