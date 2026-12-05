module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.KeplerConformal

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Instances.Matrix

/-!
# Quartic Integrals and Maximal Superintegrability of `H_{Kμ}` (Proposition 8)

Formalization under standard Lean axioms of the quartic first integrals $(K_{4x\mu}, K_{4y\mu},
K_{4z\mu})$ and maximal superintegrability theorem (Proposition 8) from Section 4.2 of
J. F. Cariñena, M. F. Rañada, and M. Santander, *Superintegrability of 3-dimensional Hamiltonian
systems with conformally Euclidean metrics. Oscillator-related and Kepler-related systems*
(`arXiv:2109.04937v1`).

## Main declarations

- **Quartic integrals**: `k4KeplerMu`, `k4xKeplerMu`, `k4yKeplerMu`, `k4zKeplerMu`,
  `k4KeplerMu_eq_normSq_mKeplerMu`, `contDiffOn_k4KeplerMu`, `k4KeplerMu_signReflect`,
  `isFirstIntegral_k4KeplerMu`, `isFirstIntegral_k4xKeplerMu`, `isFirstIntegral_k4yKeplerMu`,
  `isFirstIntegral_k4zKeplerMu`, `hasFDerivAt_k4KeplerMu`.
- **Proposition 8 (`H_{Kμ}`)**: `keplerConfLeadMatrix`, `keplerConfLeadMatrix_zero`,
  `keplerMuAdditionalIntegrals`, `prop8_isMaximallySuperintegrable`.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### Quartic Integrals `K_{4aμ}` and Proposition 8 -/

section QuarticAndProposition8

private lemma contDiff_qCoord_ks (i : Fin 3) : ContDiff ℝ ω (fun z : Phase3 ↦ z.1 i) := by
  rw [show (fun z : Phase3 ↦ z.1 i) = qProj i from funext fun z ↦ (qProj_apply i z).symm]
  exact (qProj i).contDiff

private lemma diffAt_of_cd_ks {Ω : TopologicalSpace.Opens Phase3} {F : Phase3 → ℝ}
    (hcd : ContDiffOn ℝ ω F Ω) {z : Phase3} (hz : z ∈ Ω) : DifferentiableAt ℝ F z :=
  ((hcd.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
    (Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)

private lemma contDiffOn_kj1_ks (κ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (kj1 k₃ k₄) (keplerPhaseDomain κ) :=
  (contDiffOn_kj1_kepler k₃ k₄).mono fun _ hz ↦ keplerPhaseDomain_mem_octant hz

private lemma contDiffOn_kj2_ks (κ k₂ k₄ : ℝ) :
    ContDiffOn ℝ ω (kj2 k₂ k₄) (keplerPhaseDomain κ) :=
  (contDiffOn_kj2_kepler k₂ k₄).mono fun _ hz ↦ keplerPhaseDomain_mem_octant hz

private lemma contDiffOn_kj3_ks (κ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ω (kj3 k₂ k₃) (keplerPhaseDomain κ) :=
  (contDiffOn_kj3_kepler k₂ k₃).mono fun _ hz ↦ keplerPhaseDomain_mem_octant hz

private lemma norm_smul_q0_ks {s : ℝ} (hs : 0 < s) : ‖s • (!₂[(1 : ℝ), 2, 2] : E3)‖ = 3 * s := by
  have hq0 : ‖(!₂[(1 : ℝ), 2, 2] : E3)‖ = 3 := by
    have hsq : ‖(!₂[(1 : ℝ), 2, 2] : E3)‖ ^ 2 = 3 ^ 2 := by
      rw [norm_sq_eq_coords]; simp; norm_num
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 2, 2] : E3)]
  rw [norm_smul, Real.norm_of_nonneg hs.le, hq0]; ring

private lemma fderiv_kj1_snd_ks {s : ℝ} (hs : s ≠ 0) (k₃ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj1 k₃ k₄) (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (s ^ 2 * ![(0 : ℝ), -16, 16] j) * Polynomial.X) := by
  rw [funext (kj1_eq_centrifugalAng k₃ k₄),
    fderiv_centrifugalAng_snd_ray 1 2 k₃ k₄ _ (by simp [hs]) (by simp [hs]) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, e3_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ↓reduceIte, Fin.reduceEq]; ring

private lemma fderiv_kj2_snd_ks {s : ℝ} (hs : s ≠ 0) (k₂ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj2 k₂ k₄) (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (s ^ 2 * ![(-12 : ℝ), 0, 6] j) * Polynomial.X) := by
  rw [funext (kj2_eq_centrifugalAng k₂ k₄),
    fderiv_centrifugalAng_snd_ray 0 2 k₂ k₄ _ (by simp [hs]) (by simp [hs]) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, e3_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ↓reduceIte, Fin.reduceEq]; ring

private lemma fderiv_kj3_snd_ks {s : ℝ} (hs : s ≠ 0) (k₂ k₃ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj3 k₂ k₃) (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (s ^ 2 * ![(-4 : ℝ), 2, 0] j) * Polynomial.X) := by
  rw [funext (kj3_eq_centrifugalAng k₂ k₃),
    fderiv_centrifugalAng_snd_ray 0 1 k₂ k₃ _ (by simp [hs]) (by simp [hs]) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, e3_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ↓reduceIte, Fin.reduceEq]; ring

/-- Indexed `κ`-dependent quartic integral `K_{4aμ} = W_a^2 + (2 k_j / q_a^2) (q · p)^2`
(Section 4.2). -/
def k4KeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : Phase3) : ℝ :=
  keplerW κ k₁ k₂ k₃ k₄ a z ^ 2 + 2 * keplerCoeff k₂ k₃ k₄ a / z.1 a ^ 2 * keplerDot z ^ 2

/-- Quartic integral `K_{4xμ}` (Section 4.2). -/
def k4xKeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ := k4KeplerMu κ k₁ k₂ k₃ k₄ 0 z
/-- Quartic integral `K_{4yμ}` (Section 4.2). -/
def k4yKeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ := k4KeplerMu κ k₁ k₂ k₃ k₄ 1 z
/-- Quartic integral `K_{4zμ}` (Section 4.2). -/
def k4zKeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ := k4KeplerMu κ k₁ k₂ k₃ k₄ 2 z

/-- For `0 ≤ keplerCoeff k₂ k₃ k₄ a`, `K_{4aμ} = |M_{aμ}|^2` on `keplerPhaseDomain κ`. -/
theorem k4KeplerMu_eq_normSq_mKeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    (hk : 0 ≤ keplerCoeff k₂ k₃ k₄ a) (z : keplerPhaseDomain κ) :
    k4KeplerMu κ k₁ k₂ k₃ k₄ a z.1 = Complex.normSq (mKeplerMu κ k₁ k₂ k₃ k₄ a z) := by
  simp only [k4KeplerMu, Complex.normSq_apply, mKeplerMu_re, mKeplerMu_im, keplerDotDiv_def]
  have hsq : Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) =
      2 * keplerCoeff k₂ k₃ k₄ a := Real.mul_self_sqrt (by linarith)
  have ha : z.1.1 a ≠ 0 := keplerOctantDomain_coord_ne_zero (keplerPhaseDomain_mem_octant z.2) a
  rw [sq]; field_simp [ha]; nlinarith [hsq]

/-- `k4KeplerMu κ k₁ k₂ k₃ k₄ a` is real-analytic (`C^ω`) on `keplerPhaseDomain κ`. -/
theorem contDiffOn_k4KeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    ContDiffOn ℝ ω (k4KeplerMu κ k₁ k₂ k₃ k₄ a) (keplerPhaseDomain κ) :=
  ((contDiffOn_keplerW κ k₁ k₂ k₃ k₄ a).pow 2).add
    ((contDiffOn_const.div ((contDiff_qCoord_ks a).contDiffOn.pow 2)
      fun _ hz ↦ pow_ne_zero 2
        (keplerOctantDomain_coord_ne_zero (keplerPhaseDomain_mem_octant hz) a)).mul
      (contDiff_keplerDot.contDiffOn.pow 2))

/-- `k4KeplerMu` is invariant under coordinate sign reflections `signReflect b`. -/
theorem k4KeplerMu_signReflect (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (b : Fin 3 → Bool) (z : Phase3) :
    k4KeplerMu κ k₁ k₂ k₃ k₄ a (signReflect b z) = k4KeplerMu κ k₁ k₂ k₃ k₄ a z := by
  simp only [k4KeplerMu, keplerW_signReflect, signReflect_fst, keplerDot_signReflect,
    mul_pow, signCoord_sq, one_mul]

/-- Each quartic observable `K_{4aμ}` (`a = 0, 1, 2`) is a first integral of `H_{Kμ}` on
`keplerPhaseDomain κ` for **all** real parameters `κ, k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k4KeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄) (fun z ↦ k4KeplerMu κ k₁ k₂ k₃ k₄ a z.1) := by
  have heq : (fun z : keplerPhaseDomain κ ↦ k4KeplerMu κ k₁ k₂ k₃ k₄ a z.1) =
      fun z ↦ keplerW κ k₁ k₂ k₃ k₄ a z.1 ^ 2 +
        (2 * keplerCoeff k₂ k₃ k₄ a) * keplerDotDiv a z.1 ^ 2 := by
    ext z; simp only [k4KeplerMu, keplerDotDiv_def, div_pow]; ring
  rw [heq]
  exact Dynamics.isFirstIntegral_sq_add_mul_sq (2 * keplerCoeff k₂ k₃ k₄ a)
    (contMDiff_on_open (contDiffOn_keplerW κ k₁ k₂ k₃ k₄ a))
    (contMDiff_on_open ((contDiffOn_keplerDotDiv a).mono
      fun _ hz ↦ keplerPhaseDomain_mem_octant hz))
    (poissonBracket_keplerW_hamKMu κ k₁ k₂ k₃ k₄ a)
    (poissonBracket_keplerDotDiv_hamKMu κ k₁ k₂ k₃ k₄ a)

/-- `K_{4xμ}` is a first integral of `H_{Kμ}` for all `κ, k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k4xKeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄) (fun z ↦ k4xKeplerMu κ k₁ k₂ k₃ k₄ z.1) :=
  isFirstIntegral_k4KeplerMu κ k₁ k₂ k₃ k₄ 0
/-- `K_{4yμ}` is a first integral of `H_{Kμ}` for all `κ, k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k4yKeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄) (fun z ↦ k4yKeplerMu κ k₁ k₂ k₃ k₄ z.1) :=
  isFirstIntegral_k4KeplerMu κ k₁ k₂ k₃ k₄ 1
/-- `K_{4zμ}` is a first integral of `H_{Kμ}` for all `κ, k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k4zKeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄) (fun z ↦ k4zKeplerMu κ k₁ k₂ k₃ k₄ z.1) :=
  isFirstIntegral_k4KeplerMu κ k₁ k₂ k₃ k₄ 2

/-- Fréchet derivative of `k4KeplerMu κ k₁ k₂ k₃ k₄ a` at any point of `keplerPhaseDomain κ`. -/
theorem hasFDerivAt_k4KeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {z : Phase3}
    (hz : z ∈ keplerPhaseDomain κ) :
    let c := 2 * keplerCoeff k₂ k₃ k₄ a
    HasFDerivAt (k4KeplerMu κ k₁ k₂ k₃ k₄ a)
      ((innerSL ℝ ((2 * keplerW κ k₁ k₂ k₃ k₄ a z) • keplerWGradQ κ k₁ k₂ k₃ k₄ a z +
          (2 * c * keplerDotDiv a z / z.1 a) • z.2 +
          (-(2 * c * keplerDotDiv a z * keplerDot z / z.1 a ^ 2)) • e3 a)).coprod
       (innerSL ℝ ((2 * keplerW κ k₁ k₂ k₃ k₄ a z) • keplerWGradP κ a z +
          (2 * c * keplerDotDiv a z / z.1 a) • z.1))) z := by
  intro c
  have hfun : k4KeplerMu κ k₁ k₂ k₃ k₄ a =
      fun y ↦ keplerW κ k₁ k₂ k₃ k₄ a y ^ 2 + c * keplerDotDiv a y ^ 2 := by
    ext y; simp only [k4KeplerMu, keplerDotDiv_def, div_pow, c]; ring
  rw [hfun]
  have h1 := (hasFDerivAt_keplerW κ k₁ k₂ k₃ k₄ a hz).pow 2
  have h2 := ((hasFDerivAt_keplerDotDiv a
    (keplerOctantDomain_coord_ne_zero (keplerPhaseDomain_mem_octant hz) a)).pow 2).const_mul c
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
  ring

/-- Normalized leading 5×5 Jacobian matrix for `(H_{Kμ}, K_{J1}+K_{J2}+K_{J3}, K_{J1}, K_{J2},
K_{4aμ})` at `q = s • (1, 2, 2)`, `p = t • (1, 3, 5)` as a function of the dimensionless ratio
`u = κ / s` (for `u < 3`). At `u = 0` it reduces identically to `keplerEucLeadMatrix a`. -/
def keplerConfLeadMatrix (a : Fin 3) (u : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let q₀ : E3 := !₂[(1 : ℝ), 2, 2]
  let p₀ : E3 := !₂[(1 : ℝ), 3, 5]
  let μu : ℝ := 3 / (3 - u)
  let g0 : ℝ := -u / (3 * (3 - u) ^ 2)
  let wL : ℝ := p₀ a * 17 - (1 + μu) * q₀ a * (35 / 2)
  let wp (j : Fin 3) : ℝ := 17 * e3 a j + p₀ a * q₀ j - (1 + μu) * q₀ a * p₀ j
  let wqL (j : Fin 3) : ℝ :=
    p₀ a * p₀ j - (1 + μu) * (35 / 2) * e3 a j - (35 / 2) * q₀ a * g0 * q₀ j
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => μu * 1
    | 0, 1 => μu * 3
    | 0, 2 => μu * 5
    | 0, 3 => (35 / 2) * g0 * 1
    | 0, 4 => (35 / 2) * g0 * 2
    | 1, 0 => -16 | 1, 1 => -14 | 1, 2 => 22 | 1, 3 => 36 | 1, 4 => 38
    | 2, 0 => 0   | 2, 1 => -16 | 2, 2 => 16 | 2, 3 => 0  | 2, 4 => 40
    | 3, 0 => -12 | 3, 1 => 0   | 3, 2 => 6  | 3, 3 => 30 | 3, 4 => 0
    | 4, 0 => 2 * wL * wp 0
    | 4, 1 => 2 * wL * wp 1
    | 4, 2 => 2 * wL * wp 2
    | 4, 3 => 2 * wL * wqL 0
    | 4, 4 => 2 * wL * wqL 1

/-- At `u = 0`, `keplerConfLeadMatrix a 0` equals the nonsingular Euclidean leading matrix
`keplerEucLeadMatrix a`. -/
theorem keplerConfLeadMatrix_zero (a : Fin 3) :
    keplerConfLeadMatrix a 0 = keplerEucLeadMatrix a := by
  rw [keplerEucLeadMatrix_def]; ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 => simp [keplerConfLeadMatrix]
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
    fin_cases a <;>
      simp [keplerConfLeadMatrix, e3_apply] <;> norm_num

/-- Continuity of `u ↦ (keplerConfLeadMatrix a u).det` at `u = 0`. -/
private lemma continuousAt_keplerConfLeadMatrix_det_zero (a : Fin 3) :
    ContinuousAt (fun u ↦ (keplerConfLeadMatrix a u).det) 0 := by
  have hμ : ContinuousAt (fun u : ℝ ↦ 3 / (3 - u)) 0 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hg : ContinuousAt (fun u : ℝ ↦ -u / (3 * (3 - u) ^ 2)) 0 :=
    continuousAt_id.neg.div
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)) (by norm_num)
  have hL : ContinuousAt (fun u : ℝ ↦
      !₂[(1 : ℝ), 3, 5] a * 17 - (1 + 3 / (3 - u)) * !₂[(1 : ℝ), 2, 2] a * (35 / 2)) 0 :=
    continuousAt_const.sub (((continuousAt_const.add hμ).mul continuousAt_const).mul
      continuousAt_const)
  have hentry : ∀ i j : Fin 5, ContinuousAt (fun u ↦ keplerConfLeadMatrix a u i j) 0 := by
    intro i j; match i, j with
    | 0, 0 | 0, 1 | 0, 2 => exact hμ.mul continuousAt_const
    | 0, 3 | 0, 4 => exact (continuousAt_const.mul hg).mul continuousAt_const
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 => exact continuousAt_const
    | 4, 0 | 4, 1 | 4, 2 =>
      exact (continuousAt_const.mul hL).mul
        (continuousAt_const.sub (((continuousAt_const.add hμ).mul continuousAt_const).mul
          continuousAt_const))
    | 4, 3 | 4, 4 =>
      exact (continuousAt_const.mul hL).mul
        ((continuousAt_const.sub (((continuousAt_const.add hμ).mul continuousAt_const).mul
          continuousAt_const)).sub ((continuousAt_const.mul hg).mul continuousAt_const))
  have hmat : ContinuousAt (keplerConfLeadMatrix a) 0 :=
    continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ hentry i j
  have hdet : Continuous (fun A : Matrix (Fin 5) (Fin 5) ℝ ↦ A.det) := continuous_id.matrix_det
  exact hdet.continuousAt.comp hmat

private lemma exists_scale_keplerConfLeadMatrix_det_ne_zero (κ : ℝ) (a : Fin 3) :
    ∃ s : ℝ, 0 < s ∧ κ < 3 * s ∧ (keplerConfLeadMatrix a (κ / s)).det ≠ 0 := by
  have h0 : (keplerConfLeadMatrix a 0).det ≠ 0 := by
    rw [keplerConfLeadMatrix_zero]; exact keplerEucLeadMatrix_det_ne_zero a
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((continuousAt_keplerConfLeadMatrix_det_zero a).eventually_ne h0)
  let s : ℝ := max (2 * |κ| / δ) (|κ| + 1)
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hκ_lt : κ < 3 * s := by
    have h1 : |κ| + 1 ≤ s := le_max_right _ _; linarith [le_abs_self κ]
  have hdist : dist (κ / s) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs_pos]
    have hmul : 2 * |κ| ≤ s * δ := by
      have := mul_le_mul_of_nonneg_right (le_max_left (2 * |κ| / δ) (|κ| + 1)) hδ.le
      rwa [div_mul_cancel₀ _ hδ.ne'] at this
    rw [div_lt_iff₀ hs_pos]; nlinarith [abs_nonneg κ]
  exact ⟨s, hs_pos, hκ_lt, hball hdist⟩

private lemma coeff_lin_c (c : ℝ) (k : ℕ) :
    (Polynomial.C c * Polynomial.X).coeff k = if k = 1 then c else 0 := by
  rw [Polynomial.coeff_C_mul_X]
private lemma coeff_quad_c (a b : ℝ) (k : ℕ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).coeff k =
      (if k = 2 then a else 0) + (if k = 0 then b else 0) := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
private lemma coeff_cubic_c (a b : ℝ) (k : ℕ) :
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X).coeff k =
      (if k = 3 then a else 0) + (if k = 1 then b else 0) := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
private lemma coeff_quartic_c (a b c : ℝ) (k : ℕ) :
    (Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c).coeff k =
      (if k = 4 then a else 0) + (if k = 2 then b else 0) + (if k = 0 then c else 0) := by
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]

private def angConstS (s : ℝ) (u v : Fin 3) (cu cv : ℝ) (j : Fin 3) : ℝ :=
  let q : E3 := s • !₂[(1 : ℝ), 2, 2]
  (-4 * cu * q v ^ 2 / q u ^ 3 + 4 * cv * q u / q v ^ 2) * e3 u j +
    (4 * cu * q v / q u ^ 2 - 4 * cv * q u ^ 2 / q v ^ 3) * e3 v j

private lemma fderiv_kj_fst_sq0 {s : ℝ} (hs : s ≠ 0) (u v : Fin 3) (cu cv : ℝ)
    (lead : Fin 3 → ℝ)
    (hlead : ∀ j : Fin 3, lead j =
      (!₂[(1 : ℝ), 2, 2] u * !₂[(1 : ℝ), 3, 5] v - !₂[(1 : ℝ), 2, 2] v * !₂[(1 : ℝ), 3, 5] u) *
        (2 * !₂[(1 : ℝ), 3, 5] v * e3 u j - 2 * !₂[(1 : ℝ), 3, 5] u * e3 v j))
    (t : ℝ) (j : Fin 3) :
    fderiv ℝ (centrifugalAng u v cu cv)
      (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (e3 j, 0) =
      Polynomial.eval t (Polynomial.C (s * lead j) * Polynomial.X ^ 2 +
        Polynomial.C (angConstS s u v cu cv j)) := by
  rw [fderiv_centrifugalAng_fst_ray u v cu cv _ (by fin_cases u <;> simp [hs])
    (by fin_cases v <;> simp [hs]) t j, hlead j]
  simp only [angConstS, PiLp.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
private lemma fderiv_kj1_fst_sq0 {s : ℝ} (hs : s ≠ 0) (k₃ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj1 k₃ k₄) (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (e3 j, 0) =
      Polynomial.eval t (Polynomial.C (s * ![(0 : ℝ), 40, -24] j) * Polynomial.X ^ 2 +
        Polynomial.C (angConstS s 1 2 k₃ k₄ j)) := by
  rw [funext (kj1_eq_centrifugalAng k₃ k₄)]
  exact fderiv_kj_fst_sq0 hs 1 2 k₃ k₄ _
    (fun k ↦ by fin_cases k <;> simp [e3_apply] <;> norm_num) t j
private lemma fderiv_kj2_fst_sq0 {s : ℝ} (hs : s ≠ 0) (k₂ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj2 k₂ k₄) (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (e3 j, 0) =
      Polynomial.eval t (Polynomial.C (s * ![(30 : ℝ), 0, -6] j) * Polynomial.X ^ 2 +
        Polynomial.C (angConstS s 0 2 k₂ k₄ j)) := by
  rw [funext (kj2_eq_centrifugalAng k₂ k₄)]
  exact fderiv_kj_fst_sq0 hs 0 2 k₂ k₄ _
    (fun k ↦ by fin_cases k <;> simp [e3_apply] <;> norm_num) t j
private lemma fderiv_kj3_fst_sq0 {s : ℝ} (hs : s ≠ 0) (k₂ k₃ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj3 k₂ k₃) (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (e3 j, 0) =
      Polynomial.eval t (Polynomial.C (s * ![(6 : ℝ), -2, 0] j) * Polynomial.X ^ 2 +
        Polynomial.C (angConstS s 0 1 k₂ k₃ j)) := by
  rw [funext (kj3_eq_centrifugalAng k₂ k₃)]
  exact fderiv_kj_fst_sq0 hs 0 1 k₂ k₃ _
    (fun k ↦ by fin_cases k <;> simp [e3_apply] <;> norm_num) t j

private lemma keplerMu_smul_q0 {s : ℝ} (hs : 0 < s) (κ : ℝ) :
    keplerMu κ (s • !₂[(1 : ℝ), 2, 2]) = 3 / (3 - κ / s) := by
  rw [keplerMu_def, norm_smul_q0_ks hs]; have hs_ne : s ≠ 0 := hs.ne'
  by_cases h : 3 - κ / s = 0
  · have h' : 3 * s - κ = 0 := by field_simp [hs_ne] at h; linarith
    simp [h, h']
  · field_simp [hs_ne, h]
private lemma keplerMuGradQ_smul_q0 {s : ℝ} (hs : 0 < s) (κ : ℝ) (p : E3) (j : Fin 3) :
    keplerMuGradQ κ (s • !₂[(1 : ℝ), 2, 2], p) j =
      (-(κ / s) / (3 * (3 - κ / s) ^ 2)) * (!₂[(1 : ℝ), 2, 2] : E3) j * s⁻¹ := by
  simp only [keplerMuGradQ_def, norm_smul_q0_ks hs, PiLp.smul_apply, smul_eq_mul]
  have hs_ne : s ≠ 0 := hs.ne'
  by_cases h : 3 - κ / s = 0
  · have h' : 3 * s - κ = 0 := by field_simp [hs_ne] at h; linarith
    simp [h, h']
  · field_simp [hs_ne, h]

private lemma keplerConf_lead_row_snd (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {s : ℝ}
    (hs : 0 < s) (hκ : κ < 3 * s) (t : ℝ) (j : Fin 3) :
    let q₀ : E3 := !₂[(1 : ℝ), 2, 2]; let p₀ : E3 := !₂[(1 : ℝ), 3, 5]
    let u := κ / s; let μu := 3 / (3 - u)
    let wL := p₀ a * 17 - (1 + μu) * q₀ a * (35 / 2)
    let wC := -(1 + μu) * (s * q₀ a) * potK234 k₁ k₂ k₃ k₄ (s • q₀) + k₁ * (s * q₀ a) / (3 * s)
    let wp := 17 * e3 a j + p₀ a * q₀ j - (1 + μu) * q₀ a * p₀ j
    fderiv ℝ (k4KeplerMu κ k₁ k₂ k₃ k₄ a) (s • q₀, t • p₀) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (s ^ 2 * (2 * wL * wp)) * Polynomial.X ^ 3 +
        Polynomial.C (2 * wC * (s * wp) +
          4 * keplerCoeff k₂ k₃ k₄ a * (17 / q₀ a ^ 2) * q₀ j) * Polynomial.X) := by
  intro q₀ p₀ u μu wL wC wp; have hs_ne : s ≠ 0 := hs.ne'
  have hnorm : ‖s • q₀‖ = 3 * s := norm_smul_q0_ks hs
  have hz : (s • q₀, t • p₀) ∈ keplerPhaseDomain κ :=
    (mem_keplerPhaseDomain_iff κ _).2
      ⟨by simp [q₀, hs_ne], by simp [q₀, hs_ne], by simp [q₀, hs_ne], by rw [hnorm]; exact hκ⟩
  have hq0a : q₀ a ≠ 0 := by fin_cases a <;> simp [q₀]
  have hdot0 : ⟪q₀, p₀⟫ = 17 := by rw [e3_inner_eq]; simp [q₀, p₀]; norm_num
  have hnormp : ‖p₀‖ ^ 2 = 35 := by rw [norm_sq_eq_coords]; simp [p₀]; norm_num
  have hμ : keplerMu κ (s • q₀) = μu := keplerMu_smul_q0 hs κ
  have hW : keplerW κ k₁ k₂ k₃ k₄ a (s • q₀, t • p₀) = (s * wL) * t ^ 2 + wC := by
    rw [keplerW_eq_expanded κ k₁ k₂ k₃ k₄ a (keplerPhaseDomain_sub_ne_zero hz), hμ, hnorm,
      hamK234Kepler_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, keplerDot_def, inner_smul_left, inner_smul_right,
      conj_trivial, hdot0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnormp, wL, wC]; ring
  have hdot : keplerDot (s • q₀, t • p₀) = s * 17 * t := by
    simp only [keplerDot_def, inner_smul_left, inner_smul_right, conj_trivial, hdot0]; ring
  rw [(hasFDerivAt_k4KeplerMu κ k₁ k₂ k₃ k₄ a hz).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, zero_add,
    inner_add_left, inner_smul_left, keplerWGradP_def, inner_e3_right, e3_apply, PiLp.smul_apply,
    smul_eq_mul, conj_trivial, keplerDotDiv_def, hW, hdot, hμ, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, wp]
  field_simp [hs_ne, hq0a]; ring

private lemma keplerConf_lead_row_fst (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {s : ℝ}
    (hs : 0 < s) (hκ : κ < 3 * s) (t : ℝ) (j : Fin 3) :
    let q₀ : E3 := !₂[(1 : ℝ), 2, 2]; let p₀ : E3 := !₂[(1 : ℝ), 3, 5]
    let u := κ / s; let μu := 3 / (3 - u); let g0 := -u / (3 * (3 - u) ^ 2)
    let wL := p₀ a * 17 - (1 + μu) * q₀ a * (35 / 2)
    let wC := -(1 + μu) * (s * q₀ a) * potK234 k₁ k₂ k₃ k₄ (s • q₀) + k₁ * (s * q₀ a) / (3 * s)
    let wqL := p₀ a * p₀ j - (1 + μu) * (35 / 2) * e3 a j - (35 / 2) * q₀ a * g0 * q₀ j
    let wqC := (-(1 + μu) * potK234 k₁ k₂ k₃ k₄ (s • q₀) + k₁ / (3 * s)) * e3 a j -
      (1 + μu) * (s * q₀ a) * keplerHamK234GradQ k₁ k₂ k₃ k₄ (s • q₀, 0) j -
      (s * q₀ a) * potK234 k₁ k₂ k₃ k₄ (s • q₀) * (g0 * q₀ j * s⁻¹) -
      k₁ * (s * q₀ a) / (3 * s) ^ 3 * (s * q₀ j)
    let dC := 4 * keplerCoeff k₂ k₃ k₄ a * (17 / (s * q₀ a ^ 2)) * p₀ j -
      4 * keplerCoeff k₂ k₃ k₄ a * (17 ^ 2 / (s * q₀ a ^ 3)) * e3 a j
    fderiv ℝ (k4KeplerMu κ k₁ k₂ k₃ k₄ a) (s • q₀, t • p₀) (e3 j, 0) =
      Polynomial.eval t (Polynomial.C (s * (2 * wL * wqL)) * Polynomial.X ^ 4 +
        Polynomial.C (2 * (s * wL) * wqC + 2 * wC * wqL + dC) * Polynomial.X ^ 2 +
        Polynomial.C (2 * wC * wqC)) := by
  intro q₀ p₀ u μu g0 wL wC wqL wqC dC; have hs_ne : s ≠ 0 := hs.ne'
  have hnorm : ‖s • q₀‖ = 3 * s := norm_smul_q0_ks hs
  have hz : (s • q₀, t • p₀) ∈ keplerPhaseDomain κ :=
    (mem_keplerPhaseDomain_iff κ _).2
      ⟨by simp [q₀, hs_ne], by simp [q₀, hs_ne], by simp [q₀, hs_ne], by rw [hnorm]; exact hκ⟩
  have hq0a : q₀ a ≠ 0 := by fin_cases a <;> simp [q₀]
  have hdot0 : ⟪q₀, p₀⟫ = 17 := by rw [e3_inner_eq]; simp [q₀, p₀]; norm_num
  have hnormp : ‖p₀‖ ^ 2 = 35 := by rw [norm_sq_eq_coords]; simp [p₀]; norm_num
  have hμ : keplerMu κ (s • q₀) = μu := keplerMu_smul_q0 hs κ
  have hμG : keplerMuGradQ κ (s • q₀, t • p₀) j = g0 * q₀ j * s⁻¹ :=
    keplerMuGradQ_smul_q0 hs κ (t • p₀) j
  have hW : keplerW κ k₁ k₂ k₃ k₄ a (s • q₀, t • p₀) = (s * wL) * t ^ 2 + wC := by
    rw [keplerW_eq_expanded κ k₁ k₂ k₃ k₄ a (keplerPhaseDomain_sub_ne_zero hz), hμ, hnorm,
      hamK234Kepler_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, keplerDot_def, inner_smul_left, inner_smul_right,
      conj_trivial, hdot0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnormp, wL, wC]; ring
  have hdot : keplerDot (s • q₀, t • p₀) = s * 17 * t := by
    simp only [keplerDot_def, inner_smul_left, inner_smul_right, conj_trivial, hdot0]; ring
  have hham : hamK234Kepler k₁ k₂ k₃ k₄ (s • q₀, t • p₀) =
      (35 / 2 : ℝ) * t ^ 2 + potK234 k₁ k₂ k₃ k₄ (s • q₀) := by
    rw [hamK234Kepler_eq]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnormp]; ring
  have hgrad : keplerHamK234GradQ k₁ k₂ k₃ k₄ (s • q₀, t • p₀) =
      keplerHamK234GradQ k₁ k₂ k₃ k₄ (s • q₀, 0) :=
    keplerHamK234GradQ_snd_indep k₁ k₂ k₃ k₄ (s • q₀) (t • p₀) 0
  rw [(hasFDerivAt_k4KeplerMu κ k₁ k₂ k₃ k₄ a hz).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, add_zero,
    inner_add_left, inner_smul_left, keplerWGradQ_def, inner_e3_right, e3_apply, PiLp.smul_apply,
    smul_eq_mul, conj_trivial, keplerDotDiv_def, hW, hdot, hμ, hμG, hnorm, hgrad, hham,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, wqL, wqC, dC]
  field_simp [hs_ne, hq0a]; ring

/-- Additional pair of first integrals `(K_{J2}, K_{4aμ})` for maximal superintegrability of
`H_{Kμ}` (Proposition 8). -/
def keplerMuAdditionalIntegrals (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerPhaseDomain κ) :
    Fin 2 → ℝ :=
  ![kj2 k₂ k₄ z.1, k4KeplerMu κ k₁ k₂ k₃ k₄ a z.1]

private lemma kepler_conf_exists_det_ne_zero (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    let F₅₀ : Phase3 → Fin 5 → ℝ := fun z ↦
      ![hamKMu κ k₁ k₂ k₃ k₄ z, kj1 k₃ k₄ z + kj2 k₂ k₄ z + kj3 k₂ k₃ z,
        kj1 k₃ k₄ z, kj2 k₂ k₄ z, k4KeplerMu κ k₁ k₂ k₃ k₄ a z]
    let w : Fin 5 → Phase3 := ![(0, e3 0), (0, e3 1), (0, e3 2), (e3 0, 0), (e3 1, 0)]
    ∃ s > 0, κ < 3 * s ∧ ∃ t : ℝ, Matrix.det (fun i j : Fin 5 ↦
      fderiv ℝ F₅₀ (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (w j) i) ≠ 0 := by
  intro F₅₀ w; obtain ⟨s, hs, hκ, hdet_u⟩ := exists_scale_keplerConfLeadMatrix_det_ne_zero κ a
  refine ⟨s, hs, hκ, ?_⟩; have hs_ne : s ≠ 0 := hs.ne'
  let q₀ : E3 := !₂[(1 : ℝ), 2, 2]; let p₀ : E3 := !₂[(1 : ℝ), 3, 5]
  let u := κ / s; let μu := 3 / (3 - u); let g0 := -u / (3 * (3 - u) ^ 2)
  let h0C (j : Fin 3) := μu * keplerHamK234GradQ k₁ k₂ k₃ k₄ (s • q₀, 0) j +
    potK234 k₁ k₂ k₃ k₄ (s • q₀) * (g0 * q₀ j * s⁻¹)
  let wL := p₀ a * 17 - (1 + μu) * q₀ a * (35 / 2)
  let wC := -(1 + μu) * (s * q₀ a) * potK234 k₁ k₂ k₃ k₄ (s • q₀) + k₁ * (s * q₀ a) / (3 * s)
  let wp (j : Fin 3) := 17 * e3 a j + p₀ a * q₀ j - (1 + μu) * q₀ a * p₀ j
  let wqL (j : Fin 3) := p₀ a * p₀ j - (1 + μu) * (35 / 2) * e3 a j - (35 / 2) * q₀ a * g0 * q₀ j
  let wqC (j : Fin 3) := (-(1 + μu) * potK234 k₁ k₂ k₃ k₄ (s • q₀) + k₁ / (3 * s)) * e3 a j -
    (1 + μu) * (s * q₀ a) * keplerHamK234GradQ k₁ k₂ k₃ k₄ (s • q₀, 0) j -
    (s * q₀ a) * potK234 k₁ k₂ k₃ k₄ (s • q₀) * (g0 * q₀ j * s⁻¹) -
    k₁ * (s * q₀ a) / (3 * s) ^ 3 * (s * q₀ j)
  let dC (j : Fin 3) := 4 * keplerCoeff k₂ k₃ k₄ a * (17 / (s * q₀ a ^ 2)) * p₀ j -
    4 * keplerCoeff k₂ k₃ k₄ a * (17 ^ 2 / (s * q₀ a ^ 3)) * e3 a j
  let pSnd (j : Fin 3) := Polynomial.C (s ^ 2 * (2 * wL * wp j)) * Polynomial.X ^ 3 +
    Polynomial.C (2 * wC * (s * wp j) + 4 * keplerCoeff k₂ k₃ k₄ a * (17 / q₀ a ^ 2) * q₀ j) *
      Polynomial.X
  let pFst (j : Fin 3) := Polynomial.C (s * (2 * wL * wqL j)) * Polynomial.X ^ 4 +
    Polynomial.C (2 * (s * wL) * wqC j + 2 * wC * wqL j + dC j) * Polynomial.X ^ 2 +
    Polynomial.C (2 * wC * wqC j)
  let M : Matrix (Fin 5) (Fin 5) (Polynomial ℝ) := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Polynomial.C (μu * 1) * Polynomial.X
    | 0, 1 => Polynomial.C (μu * 3) * Polynomial.X
    | 0, 2 => Polynomial.C (μu * 5) * Polynomial.X
    | 0, 3 => Polynomial.C ((35 / 2) * g0 * 1 * s⁻¹) * Polynomial.X ^ 2 + Polynomial.C (h0C 0)
    | 0, 4 => Polynomial.C ((35 / 2) * g0 * 2 * s⁻¹) * Polynomial.X ^ 2 + Polynomial.C (h0C 1)
    | 1, 0 => Polynomial.C (s ^ 2 * (-16)) * Polynomial.X
    | 1, 1 => Polynomial.C (s ^ 2 * (-14)) * Polynomial.X
    | 1, 2 => Polynomial.C (s ^ 2 * 22) * Polynomial.X
    | 1, 3 => Polynomial.C (s * 36) * Polynomial.X ^ 2 +
        Polynomial.C (angConstS s 1 2 k₃ k₄ 0 + angConstS s 0 2 k₂ k₄ 0 + angConstS s 0 1 k₂ k₃ 0)
    | 1, 4 => Polynomial.C (s * 38) * Polynomial.X ^ 2 +
        Polynomial.C (angConstS s 1 2 k₃ k₄ 1 + angConstS s 0 2 k₂ k₄ 1 + angConstS s 0 1 k₂ k₃ 1)
    | 2, 0 => Polynomial.C (s ^ 2 * 0) * Polynomial.X
    | 2, 1 => Polynomial.C (s ^ 2 * (-16)) * Polynomial.X
    | 2, 2 => Polynomial.C (s ^ 2 * 16) * Polynomial.X
    | 2, 3 => Polynomial.C (s * 0) * Polynomial.X ^ 2 + Polynomial.C (angConstS s 1 2 k₃ k₄ 0)
    | 2, 4 => Polynomial.C (s * 40) * Polynomial.X ^ 2 + Polynomial.C (angConstS s 1 2 k₃ k₄ 1)
    | 3, 0 => Polynomial.C (s ^ 2 * (-12)) * Polynomial.X
    | 3, 1 => Polynomial.C (s ^ 2 * 0) * Polynomial.X
    | 3, 2 => Polynomial.C (s ^ 2 * 6) * Polynomial.X
    | 3, 3 => Polynomial.C (s * 30) * Polynomial.X ^ 2 + Polynomial.C (angConstS s 0 2 k₂ k₄ 0)
    | 3, 4 => Polynomial.C (s * 0) * Polynomial.X ^ 2 + Polynomial.C (angConstS s 0 2 k₂ k₄ 1)
    | 4, 0 => pSnd 0
    | 4, 1 => pSnd 1
    | 4, 2 => pSnd 2
    | 4, 3 => pFst 0
    | 4, 4 => pFst 1
  let rW : Fin 5 → ℕ := fun i ↦ match i with | 0 | 1 | 2 | 3 => 1 | 4 => 3
  let cW : Fin 5 → ℕ := fun j ↦ match j with | 0 | 1 | 2 => 0 | 3 | 4 => 1
  let rS : Fin 5 → ℝ := fun i ↦ match i with | 0 => 1 | 1 | 2 | 3 | 4 => s ^ 2
  let cS : Fin 5 → ℝ := fun j ↦ match j with | 0 | 1 | 2 => 1 | 3 | 4 => s⁻¹
  have hdeg : ∀ (i j : Fin 5) (k : ℕ), rW i + cW j < k → (M i j).coeff k = 0 := by
    intro i j k hk; match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 =>
      dsimp only [M, Matrix.of_apply]
      rw [coeff_lin_c, ite_eq_right_iff.2 (fun h ↦ by dsimp [rW, cW] at hk; omega)]
    | 0, 3 | 0, 4 | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 3 | 3, 4 =>
      dsimp only [M, Matrix.of_apply]
      rw [coeff_quad_c, ite_eq_right_iff.2 (fun h ↦ by dsimp [rW, cW] at hk; omega),
        ite_eq_right_iff.2 (fun h ↦ by dsimp [rW, cW] at hk; omega), add_zero]
    | 4, 0 | 4, 1 | 4, 2 =>
      dsimp only [M, pSnd, Matrix.of_apply]
      rw [coeff_cubic_c, ite_eq_right_iff.2 (fun h ↦ by dsimp [rW, cW] at hk; omega),
        ite_eq_right_iff.2 (fun h ↦ by dsimp [rW, cW] at hk; omega), add_zero]
    | 4, 3 | 4, 4 =>
      dsimp only [M, pFst, Matrix.of_apply]
      rw [coeff_quartic_c, ite_eq_right_iff.2 (fun h ↦ by dsimp [rW, cW] at hk; omega),
        ite_eq_right_iff.2 (fun h ↦ by dsimp [rW, cW] at hk; omega),
        ite_eq_right_iff.2 (fun h ↦ by dsimp [rW, cW] at hk; omega), add_zero, add_zero]
  have hlead_eq : (Matrix.of fun i j : Fin 5 ↦ (M i j).coeff (rW i + cW j)) =
      Matrix.of fun i j : Fin 5 ↦ rS i * cS j * keplerConfLeadMatrix a u i j := by
    ext i j; match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 =>
      dsimp only [M, rW, cW, rS, cS, Matrix.of_apply]
      rw [coeff_lin_c]; simp [keplerConfLeadMatrix, μu, u]
    | 0, 3 | 0, 4 =>
      dsimp only [M, rW, cW, rS, cS, Matrix.of_apply]
      rw [coeff_quad_c]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Matrix.of_apply, keplerConfLeadMatrix, g0, u,
        add_zero]; ring
    | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 3 | 3, 4 =>
      dsimp only [M, rW, cW, rS, cS, Matrix.of_apply]
      rw [coeff_quad_c]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Matrix.of_apply, keplerConfLeadMatrix, add_zero]
      field_simp [hs_ne]
    | 4, 0 | 4, 1 | 4, 2 =>
      dsimp only [M, pSnd, rW, cW, rS, cS, Matrix.of_apply]
      rw [coeff_cubic_c]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Matrix.of_apply, keplerConfLeadMatrix, wL, wp, μu,
        u, q₀, p₀, add_zero]; ring
    | 4, 3 | 4, 4 =>
      dsimp only [M, pFst, rW, cW, rS, cS, Matrix.of_apply]
      rw [coeff_quartic_c]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Matrix.of_apply, keplerConfLeadMatrix, wL, wqL, g0,
        μu, u, q₀, p₀, add_zero]
      field_simp [hs_ne]
  have hdet_lead : (Matrix.of fun i j : Fin 5 ↦ (M i j).coeff (rW i + cW j)).det ≠ 0 := by
    rw [hlead_eq, det_mul_row_col]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hdet_u
    · exact Finset.prod_ne_zero_iff.2 fun i _ ↦ by
        fin_cases i <;> simp [rS, hs_ne]
    · exact Finset.prod_ne_zero_iff.2 fun j _ ↦ by
        fin_cases j <;> simp [cS, hs_ne]
  obtain ⟨t, ht⟩ := Dynamics.exists_eval_det_ne_zero_of_weighted_lead_det_ne_zero 5
    rW cW M hdeg hdet_lead
  refine ⟨t, ?_⟩
  have hz : (s • q₀, t • p₀) ∈ keplerPhaseDomain κ :=
    (mem_keplerPhaseDomain_iff κ _).2
      ⟨by simp [q₀, hs_ne], by simp [q₀, hs_ne], by simp [q₀, hs_ne],
        by rw [norm_smul_q0_ks hs]; exact hκ⟩
  have hdH := (hasFDerivAt_hamKMu κ k₁ k₂ k₃ k₄ hz).differentiableAt
  have hd1 := diffAt_of_cd_ks (contDiffOn_kj1_ks κ k₃ k₄) hz
  have hd2 := diffAt_of_cd_ks (contDiffOn_kj2_ks κ k₂ k₄) hz
  have hd3 := diffAt_of_cd_ks (contDiffOn_kj3_ks κ k₂ k₃) hz
  have hd4 := (hasFDerivAt_k4KeplerMu κ k₁ k₂ k₃ k₄ a hz).differentiableAt
  have hdF : ∀ i : Fin 5, DifferentiableAt ℝ (fun y ↦ F₅₀ y i) (s • q₀, t • p₀) := by
    intro i; match i with
    | 0 => exact hdH | 1 => exact (hd1.fun_add hd2).fun_add hd3
    | 2 => exact hd1 | 3 => exact hd2 | 4 => exact hd4
  have hnormp : ‖p₀‖ ^ 2 = 35 := by rw [norm_sq_eq_coords]; simp [p₀]; norm_num
  have hμs : keplerMu κ (s • q₀) = μu := keplerMu_smul_q0 hs κ
  have hmat : (fun i j : Fin 5 ↦ fderiv ℝ F₅₀ (s • q₀, t • p₀) (w j) i) =
      M.map (Polynomial.evalRingHom t) := by
    ext i j; rw [fderiv_pi hdF, ContinuousLinearMap.pi_apply]
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 =>
      change fderiv ℝ (hamKMu κ k₁ k₂ k₃ k₄) (s • q₀, t • p₀) (0, e3 _) = _
      rw [(hasFDerivAt_hamKMu κ k₁ k₂ k₃ k₄ hz).fderiv]
      simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, zero_add,
        inner_smul_left, inner_e3_right, conj_trivial, hμs, p₀, M, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    | 0, 3 | 0, 4 =>
      change fderiv ℝ (hamKMu κ k₁ k₂ k₃ k₄) (s • q₀, t • p₀) (e3 _, 0) = _
      rw [(hasFDerivAt_hamKMu κ k₁ k₂ k₃ k₄ hz).fderiv]
      have hham : hamK234Kepler k₁ k₂ k₃ k₄ (s • q₀, t • p₀) =
          (35 / 2 : ℝ) * t ^ 2 + potK234 k₁ k₂ k₃ k₄ (s • q₀) := by
        rw [hamK234Kepler_eq]
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnormp]; ring
      have hgrad : keplerHamK234GradQ k₁ k₂ k₃ k₄ (s • q₀, t • p₀) =
          keplerHamK234GradQ k₁ k₂ k₃ k₄ (s • q₀, 0) :=
        keplerHamK234GradQ_snd_indep k₁ k₂ k₃ k₄ (s • q₀) (t • p₀) 0
      simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, add_zero,
        hamKMuGradQ_def, inner_add_left, inner_smul_left, inner_e3_right, conj_trivial,
        hμs, keplerMuGradQ_smul_q0 hs κ, hham, hgrad, h0C, M, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, g0, μu, u, q₀]; ring
    | 1, 0 | 1, 1 | 1, 2 =>
      change fderiv ℝ (fun y ↦ kj1 k₃ k₄ y + kj2 k₂ k₄ y + kj3 k₂ k₃ y) (s • q₀, t • p₀)
        (0, e3 _) = _
      rw [fderiv_fun_add (hd1.fun_add hd2) hd3, fderiv_fun_add hd1 hd2, add_apply, add_apply,
        fderiv_kj1_snd_ks hs_ne, fderiv_kj2_snd_ks hs_ne, fderiv_kj3_snd_ks hs_ne]
      simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; ring
    | 1, 3 | 1, 4 =>
      change fderiv ℝ (fun y ↦ kj1 k₃ k₄ y + kj2 k₂ k₄ y + kj3 k₂ k₃ y) (s • q₀, t • p₀)
        (e3 _, 0) = _
      rw [fderiv_fun_add (hd1.fun_add hd2) hd3, fderiv_fun_add hd1 hd2, add_apply, add_apply,
        fderiv_kj1_fst_sq0 hs_ne, fderiv_kj2_fst_sq0 hs_ne, fderiv_kj3_fst_sq0 hs_ne]
      simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
    | 2, 0 | 2, 1 | 2, 2 => exact fderiv_kj1_snd_ks hs_ne k₃ k₄ t _
    | 2, 3 | 2, 4 => exact fderiv_kj1_fst_sq0 hs_ne k₃ k₄ t _
    | 3, 0 | 3, 1 | 3, 2 => exact fderiv_kj2_snd_ks hs_ne k₂ k₄ t _
    | 3, 3 | 3, 4 => exact fderiv_kj2_fst_sq0 hs_ne k₂ k₄ t _
    | 4, 0 | 4, 1 | 4, 2 => exact keplerConf_lead_row_snd κ k₁ k₂ k₃ k₄ a hs hκ t _
    | 4, 3 | 4, 4 => exact keplerConf_lead_row_fst κ k₁ k₂ k₃ k₄ a hs hκ t _
  rw [hmat]; exact ht

/-- **Proposition 8 (maximal superintegrability of `H_{Kμ}`).** For all real parameters
`κ, k₁, k₂, k₃, k₄ : ℝ` and every choice `a ∈ {0, 1, 2}` of `κ`-dependent quartic integral
`K_{4aμ}`, the conformally Euclidean Kepler-related Hamiltonian `H_{Kμ}` is maximally
superintegrable on `keplerPhaseDomain κ` with base involutive triple
`(H_{Kμ}, K_{J1} + K_{J2} + K_{J3}, K_{J1})` and additional integrals `(K_{J2}, K_{4aμ})`. -/
theorem prop8_isMaximallySuperintegrable (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ))
      (hamKMuOn κ k₁ k₂ k₃ k₄)
      (keplerMuInvolutiveIntegrals κ k₁ k₂ k₃ k₄)
      (keplerMuAdditionalIntegrals κ k₁ k₂ k₃ k₄ a) := by
  let F₅₀ : Phase3 → Fin 5 → ℝ := fun z ↦
    ![hamKMu κ k₁ k₂ k₃ k₄ z, kj1 k₃ k₄ z + kj2 k₂ k₄ z + kj3 k₂ k₃ z,
      kj1 k₃ k₄ z, kj2 k₂ k₄ z, k4KeplerMu κ k₁ k₂ k₃ k₄ a z]
  have hF₅₀_cd : ContDiffOn ℝ ω F₅₀ (keplerPhaseDomain κ) := by
    refine contDiffOn_pi.2 fun i ↦ ?_; match i with
    | 0 => exact contDiffOn_hamKMu κ k₁ k₂ k₃ k₄
    | 1 =>
      exact ((contDiffOn_kj1_ks κ k₃ k₄).add (contDiffOn_kj2_ks κ k₂ k₄)).add
        (contDiffOn_kj3_ks κ k₂ k₃)
    | 2 => exact contDiffOn_kj1_ks κ k₃ k₄
    | 3 => exact contDiffOn_kj2_ks κ k₂ k₄
    | 4 => exact contDiffOn_k4KeplerMu κ k₁ k₂ k₃ k₄ a
  let w : Fin 5 → Phase3 := ![(0, e3 0), (0, e3 1), (0, e3 2), (e3 0, 0), (e3 1, 0)]
  obtain ⟨s, hs, hκ, t, ht⟩ := kepler_conf_exists_det_ne_zero κ k₁ k₂ k₃ k₄ a
  have hzt : (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) ∈
      octantPhaseSet (fun _ ↦ true) (fun q ↦ κ < ‖q‖) :=
    mem_octantPhaseSet_iff.mpr ⟨fun i ↦ by
      fin_cases i
      · simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
          Matrix.cons_val_zero, mul_one]; exact hs
      · simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
      · simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; positivity,
      by rw [norm_smul_q0_ks hs]; exact hκ⟩
  have hdet_all_set : ∀ b : Fin 3 → Bool, ∃ z ∈ octantPhaseSet b (fun q ↦ κ < ‖q‖),
      Matrix.det (fun i j : Fin 5 ↦ fderiv ℝ F₅₀ z (w j) i) ≠ 0 := by
    refine signReflect_fderiv_det_ne_zero (Ω := keplerPhaseDomain κ) (P := fun q ↦ κ < ‖q‖)
      F₅₀ hF₅₀_cd (fun b ↦ by rw [← keplerConfOctant_def]; exact keplerConfOctant_subset κ b)
      (fun b z hz ↦ by simpa only [signReflect_norm_fst] using (mem_octantPhaseSet_iff.mp hz).2)
      (fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero) ?_ w
      (fun b col ↦ ![signCoord b 0, signCoord b 1, signCoord b 2,
        signCoord b 0, signCoord b 1] col) ?_ ?_ hzt ht
    · intro b z r; match r with
      | 0 => simp [F₅₀, hamKMu_signReflect]
      | 1 => simp [F₅₀, kj1_eq_centrifugalAng, kj2_eq_centrifugalAng, kj3_eq_centrifugalAng,
          centrifugalAng_signReflect]
      | 2 => simp [F₅₀, kj1_eq_centrifugalAng, centrifugalAng_signReflect]
      | 3 => simp [F₅₀, kj2_eq_centrifugalAng, centrifugalAng_signReflect]
      | 4 => simp [F₅₀, k4KeplerMu_signReflect]
    · intro b col; match col with
      | 0 => exact signReflect_snd_e3 b 0 | 1 => exact signReflect_snd_e3 b 1
      | 2 => exact signReflect_snd_e3 b 2 | 3 => exact signReflect_fst_e3 b 0
      | 4 => exact signReflect_fst_e3 b 1
    · intro b col; match col with | 0 | 1 | 2 | 3 | 4 => exact signCoord_ne_zero b _
  have hdet_all : ∀ b : Fin 3 → Bool, ∃ z ∈ keplerConfOctant κ b,
      Matrix.det (fun i j : Fin 5 ↦ fderiv ℝ F₅₀ z (w j) i) ≠ 0 := fun b ↦ by
    rw [keplerConfOctant_def]; exact hdet_all_set b
  have hF₅_dense := Dynamics.dense_setOf_isRegularPoint_of_analytic (keplerPhaseDomain κ) F₅₀
    hF₅₀_cd (fun z : keplerPhaseDomain κ ↦ F₅₀ z.1) (fun _ ↦ rfl) w (keplerConfOctant κ)
    (isOpen_keplerConfOctant κ) (isPreconnected_keplerConfOctant κ)
    (keplerConfOctant_subset κ) (keplerPhaseDomain_subset_iUnion κ) hdet_all
  exact {
    integrable := isIntegrableSystem_keplerMu κ k₁ k₂ k₃ k₄
    contMDiff_hamiltonian := contMDiff_hamKMuOn κ k₁ k₂ k₃ k₄
    isFirstIntegral_involutive := fun i ↦ by
      match i with
      | 0 =>
        have h0 : (fun x : keplerPhaseDomain κ ↦ keplerMuInvolutiveIntegrals κ k₁ k₂ k₃ k₄ x 0) =
            hamKMuOn κ k₁ k₂ k₃ k₄ := by
          ext x; simp [keplerMuInvolutiveIntegrals_def, hamKMuOn_def]
        rw [h0, TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro z
        exact (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket_self _ z
      | 1 =>
        have h1 : (fun x : keplerPhaseDomain κ ↦ keplerMuInvolutiveIntegrals κ k₁ k₂ k₃ k₄ x 1) =
            fun z : keplerPhaseDomain κ ↦ kj1 k₃ k₄ z.1 + kj2 k₂ k₄ z.1 + kj3 k₂ k₃ z.1 := by
          ext x; simp [keplerMuInvolutiveIntegrals_def]
        rw [h1]; exact isFirstIntegral_kjSum_keplerMu κ k₁ k₂ k₃ k₄
      | 2 =>
        have h2 : (fun x : keplerPhaseDomain κ ↦ keplerMuInvolutiveIntegrals κ k₁ k₂ k₃ k₄ x 2) =
            fun z : keplerPhaseDomain κ ↦ kj1 k₃ k₄ z.1 := by
          ext x; simp [keplerMuInvolutiveIntegrals_def]
        rw [h2]; exact isFirstIntegral_kj1_keplerMu κ k₁ k₂ k₃ k₄
    contMDiff_additional := contMDiff_on_open
      (F := fun z : Phase3 ↦ ![kj2 k₂ k₄ z, k4KeplerMu κ k₁ k₂ k₃ k₄ a z])
      (contDiffOn_pi.2 fun j ↦ by match j with
        | 0 => exact contDiffOn_kj2_ks κ k₂ k₄
        | 1 => exact contDiffOn_k4KeplerMu κ k₁ k₂ k₃ k₄ a)
    isFirstIntegral_additional := fun j ↦ by match j with
      | 0 => exact isFirstIntegral_kj2_keplerMu κ k₁ k₂ k₃ k₄
      | 1 => exact isFirstIntegral_k4KeplerMu κ k₁ k₂ k₃ k₄ a
    dense_setOf_isRegularPoint := dense_joinIntegrals_of_fin5 hF₅₀_cd
      (fun z ↦ ⟨fun i ↦ by
          match i with
          | 0 | 1 | 2 => rw [keplerMuInvolutiveIntegrals_def]; rfl,
        fun j ↦ by match j with | 0 | 1 => rfl⟩)
      hF₅_dense
    card_additional_pos := by simp
    card_sum_eq := by simp }

end QuarticAndProposition8

end Papers.arxiv_2109_04937

end
