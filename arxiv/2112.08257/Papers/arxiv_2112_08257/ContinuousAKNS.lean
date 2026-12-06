module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2112_08257.SU2Blocks

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Continuous AKNS-ZS Propagator, $L\mathrm{SU}(2)$, and Piecewise-Constant Propagation

Carathéodory well-posedness, $\mathrm{SU}(2)$ invariance, $L\mathrm{SU}(2)$ regularity, and
piecewise-constant matrix-exponential propagation for the continuous AKNS-ZS nonlinear Fourier
transform on $[0, 1]$ studied in Pavle Saksida, *Discrete nonlinear Fourier transforms and their
inverses*, `arXiv:2112.08257` (`main.tex`), proved under standard
Lean axioms.

## Main declarations

- **Propagator and transform**: `aknsPropagator`, `aknsTransform`, `MemLSU2`, `aknsTransformLp`,
  `memLSU2_aknsTransform`, `memLSU2_aknsTransformLp`.
- **Well-posedness and $\mathrm{SU}(2)$ structure**: `continuousOn_aknsPropagator`,
  `aknsPropagator_eq_one_add_integral`, `absolutelyContinuousOnInterval_aknsPropagator`,
  `ae_hasDerivAt_aknsPropagator`, `eqOn_aknsPropagator_of_eq_one_add_integral`,
  `aknsPropagator_mem_specialUnitaryGroup`, `aknsTransform_mem_specialUnitaryGroup`.
- **Piecewise-constant propagation**: `aknsPropagator_eq_exp_mul_of_eqOn_Ioo`,
  `aknsTransform_const`, `aknsTransform_zero`.

## Source correspondence

- Section 2, $L\mathrm{SU}(2)$ target space and AKNS-ZS initial value problem (lines 244--273).
- Section 3, exact piecewise-constant step propagation (lines 409--418).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Interval Matrix Matrix.Norms.L2Operator Real Topology

namespace Papers.arxiv_2112_08257

section ContinuousAKNS

private noncomputable def offDiagCLM : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := offDiagMatrix
      map_add' := offDiagMatrix_add
      map_smul' := fun r u ↦ by rw [← offDiagMatrix_real_smul]; rfl }

private lemma offDiagCLM_apply (u : ℂ) : offDiagCLM u = offDiagMatrix u := rfl

private noncomputable def qsuConjCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.of fun i j ↦ match i, j with
        | 0, 0 => star (M 1 1)
        | 0, 1 => -star (M 1 0)
        | 1, 0 => -star (M 0 1)
        | 1, 1 => star (M 0 0)
      map_add' := fun M N ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_smul' := fun r M ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] }

private lemma qsuConjCLM_eq_self_iff {M : Matrix (Fin 2) (Fin 2) ℂ} :
    qsuConjCLM M = M ↔ M ∈ qsuSubalgebra := by
  rw [mem_qsuSubalgebra_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h11, h10⟩ ↦ ?_⟩
  · have h00 : star (M 1 1) = M 0 0 := by simpa [qsuConjCLM] using congrArg (fun X ↦ X 0 0) h
    have h01 : -star (M 1 0) = M 0 1 := by simpa [qsuConjCLM] using congrArg (fun X ↦ X 0 1) h
    exact ⟨by simpa using congrArg star h00, by simpa using congrArg (fun z : ℂ ↦ -star z) h01⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [qsuConjCLM, h11, h10]

private lemma qsuConjCLM_one : qsuConjCLM 1 = 1 := qsuConjCLM_eq_self_iff.mpr qsuSubalgebra.one_mem

private lemma qsuConjCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    qsuConjCLM (A * B) = qsuConjCLM A * qsuConjCLM B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qsuConjCLM, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)
private lemma clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
private lemma clamp01_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp [clamp01, min_eq_right hx.2, max_eq_right hx.1]
private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma integrableOn_aknsLax {a b : ℝ} {u : ℝ → ℂ} (hu : IntegrableOn u (Icc a b))
    (z : ℝ) : IntegrableOn (fun t ↦ aknsLax (u t) z) (Icc a b) := by
  have heq : (fun t ↦ aknsLax (u t) z) = fun t ↦ aknsLax 0 z + offDiagCLM (u t) :=
    funext fun t ↦ aknsLax_eq_add_offDiag (u t) z
  rw [heq]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (offDiagCLM.integrable_comp hu)

private lemma isCaratheodoryLipschitzOn_mulLeft {a b : ℝ} (hab : a ≤ b)
    (L : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hL : IntegrableOn L (Icc a b)) :
    ODE.IsCaratheodoryLipschitzOn (fun t M ↦ L t * M) a b
      (fun t ↦ ‖ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (L t)‖) := by
  have hA : IntegrableOn
      (fun t ↦ ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (L t)) (Icc a b) :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).integrable_comp hL
  simpa only [ContinuousLinearMap.mul_apply', add_zero] using
    ODE.isCaratheodoryLipschitzOn_linear hab hA.aestronglyMeasurable hA.norm integrableOn_zero

/-- Every `u ∈ L²([0, 1], ℂ)` is Lebesgue integrable on `[0, 1]`. -/
theorem integrableOn_Icc_of_memLp_two {u : ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Icc 0 1))) : IntegrableOn u (Icc 0 1) :=
  hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- The continuous AKNS-ZS propagator `Φ[u](x; z)` solving `Φ_x = L(u(x), z) Φ` on `[0, 1]` with
`Φ(0; z) = 1` for `u ∈ L¹[0, 1]` (clamped outside `[0, 1]`, and `1` if `u ∉ L¹[0, 1]`). -/
noncomputable def aknsPropagator (u : ℝ → ℂ) (z x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := by
  classical
  exact if hu : IntegrableOn u (Icc 0 1) then
    (isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsLax (u t) z)
      (integrableOn_aknsLax hu z)).forwardSol 1 (clamp01 x)
  else 1

/-- The continuous AKNS-ZS nonlinear Fourier transform `𝓕[u](z) = Φ[u](1; z)` on `[0, 1]`. -/
noncomputable def aknsTransform (u : ℝ → ℂ) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  aknsPropagator u z 1

theorem aknsTransform_def (u : ℝ → ℂ) (z : ℝ) : aknsTransform u z = aknsPropagator u z 1 := by rfl

private lemma aknsPropagator_pos {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z x : ℝ) :
    aknsPropagator u z x =
      (isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsLax (u t) z)
        (integrableOn_aknsLax hu z)).forwardSol 1 (clamp01 x) := by
  simp only [aknsPropagator, hu, ↓reduceDIte]
private lemma aknsPropagator_neg {u : ℝ → ℂ} (hu : ¬ IntegrableOn u (Icc 0 1)) (z x : ℝ) :
    aknsPropagator u z x = 1 := by simp only [aknsPropagator, hu, ↓reduceDIte]
private lemma aknsPropagator_eq_forwardSol {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    aknsPropagator u z x =
      (isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsLax (u t) z)
        (integrableOn_aknsLax hu z)).forwardSol 1 x := by
  rw [aknsPropagator_pos hu, clamp01_of_mem hx]
@[simp] theorem aknsPropagator_zero (u : ℝ → ℂ) (z : ℝ) : aknsPropagator u z 0 = 1 := by
  by_cases hu : IntegrableOn u (Icc 0 1)
  · rw [aknsPropagator_eq_forwardSol hu z (left_mem_Icc.mpr zero_le_one),
      ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]
  · exact aknsPropagator_neg hu z 0

/-- Continuity of `x ↦ aknsPropagator u z x` on `[0, 1]`. -/
theorem continuousOn_aknsPropagator (u : ℝ → ℂ) (z : ℝ) :
    ContinuousOn (aknsPropagator u z) (Icc 0 1) := by
  by_cases hu : IntegrableOn u (Icc 0 1)
  · have hcont := (isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsLax (u t) z)
      (integrableOn_aknsLax hu z)).continuousOn_forwardSol 1
    exact ((hcont.comp_continuous continuous_clamp01 clamp01_mem_Icc).congr fun x ↦
      (aknsPropagator_pos hu z x).symm).continuousOn
  · exact continuousOn_const.congr fun x _ ↦ aknsPropagator_neg hu z x

/-- Integral equation `Φ(x; z) = 1 + ∫₀ˣ L(u(s), z) Φ(s; z) ds` on `[0, 1]`. -/
theorem aknsPropagator_eq_one_add_integral {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    aknsPropagator u z x = 1 + ∫ s in (0 : ℝ)..x, aknsLax (u s) z * aknsPropagator u z s := by
  let hf := isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsLax (u t) z)
    (integrableOn_aknsLax hu z)
  rw [aknsPropagator_eq_forwardSol hu z hx, hf.forwardSol_eq_add_intervalIntegral 1 x hx]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hx.1] at hs
  rw [aknsPropagator_eq_forwardSol hu z ⟨hs.1, hs.2.trans hx.2⟩]

/-- Absolute continuity of `x ↦ aknsPropagator u z x` on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_aknsPropagator (u : ℝ → ℂ) (z : ℝ) :
    AbsolutelyContinuousOnInterval (aknsPropagator u z) 0 1 := by
  by_cases hu : IntegrableOn u (Icc 0 1)
  · refine ((isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsLax (u t) z)
      (integrableOn_aknsLax hu z)).absolutelyContinuousOnInterval_forwardSol 1).congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact (aknsPropagator_eq_forwardSol hu z hx).symm
  · exact ((LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval).congr
      fun x _ ↦ (aknsPropagator_neg hu z x).symm

private lemma integrableOn_aknsLax_mul_continuousOn {a b : ℝ} {u : ℝ → ℂ}
    (hu : IntegrableOn u (Icc a b)) (z : ℝ) {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : ContinuousOn Φ (Icc a b)) (hab : a ≤ b) :
    IntegrableOn (fun s ↦ aknsLax (u s) z * Φ s) (Icc a b) :=
  (isCaratheodoryLipschitzOn_mulLeft hab (fun s ↦ aknsLax (u s) z)
    (integrableOn_aknsLax hu z)).integrableOn_comp hΦ

/-- Almost-everywhere differential equation `Φ_x(x; z) = L(u(x), z) Φ(x; z)` on `[0, 1]`. -/
theorem ae_hasDerivAt_aknsPropagator {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z : ℝ) :
    ∀ᵐ x ∂volume.restrict (Icc 0 1),
      HasDerivAt (aknsPropagator u z) (aknsLax (u x) z * aknsPropagator u z x) x :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral zero_le_one
    (integrableOn_aknsLax_mul_continuousOn hu z (continuousOn_aknsPropagator u z) zero_le_one)).mpr
      fun x hx ↦ by rw [aknsPropagator_zero]; exact aknsPropagator_eq_one_add_integral hu z hx).2

/-- Uniqueness of continuous solutions to `Φ(x) = 1 + ∫₀ˣ L(u(s), z) Φ(s) ds` on `[0, 1]`. -/
theorem eqOn_aknsPropagator_of_eq_one_add_integral {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1))
    (z : ℝ) {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hΦ : ContinuousOn Φ (Icc 0 1))
    (hsol : ∀ x ∈ Icc (0 : ℝ) 1, Φ x = 1 + ∫ s in (0 : ℝ)..x, aknsLax (u s) z * Φ s) :
    EqOn Φ (aknsPropagator u z) (Icc 0 1) := fun x hx ↦ by
  rw [aknsPropagator_eq_forwardSol hu z hx]
  exact (isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsLax (u t) z)
    (integrableOn_aknsLax hu z)).eqOn_forwardSol_of_eq_add_intervalIntegral hΦ hsol hx

/-- Almost-everywhere congruence of `aknsPropagator` on `[0, 1]`. -/
theorem aknsPropagator_congr_ae {u v : ℝ → ℂ} (huv : u =ᵐ[volume.restrict (Icc 0 1)] v)
    (z x : ℝ) : aknsPropagator u z x = aknsPropagator v z x := by
  have hint_iff : IntegrableOn u (Icc 0 1) ↔ IntegrableOn v (Icc 0 1) :=
    integrableOn_congr_fun_ae huv
  by_cases hu : IntegrableOn u (Icc 0 1)
  · have hv : IntegrableOn v (Icc 0 1) := hint_iff.mp hu
    have hsol : ∀ t ∈ Icc (0 : ℝ) 1,
        aknsPropagator v z t = 1 + ∫ s in (0 : ℝ)..t, aknsLax (u s) z * aknsPropagator v z s := by
      intro t ht; rw [aknsPropagator_eq_one_add_integral hv z ht]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp huv] with s hs hst
      rw [uIoc_of_le ht.1] at hst; rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩]
    have heq := eqOn_aknsPropagator_of_eq_one_add_integral hu z
      (continuousOn_aknsPropagator v z) hsol (clamp01_mem_Icc x)
    rw [aknsPropagator_pos hu, aknsPropagator_pos hv, ← aknsPropagator_eq_forwardSol hu z
      (clamp01_mem_Icc x), ← aknsPropagator_eq_forwardSol hv z (clamp01_mem_Icc x), heq]
  · rw [aknsPropagator_neg hu, aknsPropagator_neg (mt hint_iff.mpr hu)]

/-- Almost-everywhere congruence of `aknsTransform` on `[0, 1]`. -/
theorem aknsTransform_congr_ae {u v : ℝ → ℂ} (huv : u =ᵐ[volume.restrict (Icc 0 1)] v) (z : ℝ) :
    aknsTransform u z = aknsTransform v z :=
  aknsPropagator_congr_ae huv z 1

/-- `aknsPropagator u z x` takes values in `qsuSubalgebra` for all `u`, `z`, and `x`. -/
theorem aknsPropagator_mem_qsuSubalgebra (u : ℝ → ℂ) (z x : ℝ) :
    aknsPropagator u z x ∈ qsuSubalgebra := by
  by_cases hu : IntegrableOn u (Icc 0 1)
  · suffices hmem : ∀ t ∈ Icc (0 : ℝ) 1, aknsPropagator u z t ∈ qsuSubalgebra by
      have h := hmem (clamp01 x) (clamp01_mem_Icc x)
      rwa [aknsPropagator_eq_forwardSol hu z (clamp01_mem_Icc x), ← aknsPropagator_pos hu] at h
    intro t ht; rw [← qsuConjCLM_eq_self_iff]
    refine eqOn_aknsPropagator_of_eq_one_add_integral hu z
      (qsuConjCLM.continuous.comp_continuousOn (continuousOn_aknsPropagator u z)) (fun r hr ↦ ?_) ht
    have hint : IntervalIntegrable (fun s ↦ aknsLax (u s) z * aknsPropagator u z s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((integrableOn_aknsLax_mul_continuousOn hu z (continuousOn_aknsPropagator u z)
          zero_le_one).mono_set (Icc_subset_Icc_right hr.2))
    have happ := congrArg qsuConjCLM (aknsPropagator_eq_one_add_integral hu z hr)
    rw [map_add, qsuConjCLM_one, ← qsuConjCLM.intervalIntegral_comp_comm hint] at happ
    refine happ.trans (congrArg (1 + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_))
    change qsuConjCLM (aknsLax (u s) z * aknsPropagator u z s) =
      aknsLax (u s) z * qsuConjCLM (aknsPropagator u z s)
    rw [qsuConjCLM_mul, qsuConjCLM_eq_self_iff.mpr (aknsLax_mem_qsuSubalgebra (u s) z)]
  · rw [aknsPropagator_neg hu]; exact qsuSubalgebra.one_mem

private noncomputable def conjTransposeCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] }

private lemma absolutelyContinuousOnInterval_matrix_mul
    {F G : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hG : AbsolutelyContinuousOnInterval G a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ F t * G t) a b :=
  (hF.prodMk hG).comp_of_contDiffAt fun _ _ ↦
    ((ContinuousLinearMap.mul ℝ
      (Matrix (Fin 2) (Fin 2) ℂ)).isBoundedBilinearMap.contDiff (n := 1)).contDiffAt

/-- `aknsPropagator u z x` belongs to `SU(2)` for all `u`, `z`, and `x`. -/
@[simp]
theorem aknsPropagator_mem_specialUnitaryGroup (u : ℝ → ℂ) (z x : ℝ) :
    aknsPropagator u z x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  by_cases hu : IntegrableOn u (Icc 0 1)
  · suffices hsu : ∀ t ∈ Icc (0 : ℝ) 1,
        aknsPropagator u z t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ by
      have h := hsu (clamp01 x) (clamp01_mem_Icc x)
      rwa [aknsPropagator_eq_forwardSol hu z (clamp01_mem_Icc x), ← aknsPropagator_pos hu] at h
    let Φ := aknsPropagator u z
    let ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦ (Φ r)ᴴ * Φ r
    have hΦ_ac := absolutelyContinuousOnInterval_aknsPropagator u z
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 :=
      absolutelyContinuousOnInterval_matrix_mul
        (conjTransposeCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hΦ_ac) hΦ_ac
    have hψ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 1), HasDerivAt ψ 0 s := by
      filter_upwards [ae_hasDerivAt_aknsPropagator hu z] with s hs
      have hsH : HasDerivAt (fun r ↦ (Φ r)ᴴ) ((aknsLax (u s) z * Φ s)ᴴ) s :=
        conjTransposeCLM.hasFDerivAt.comp_hasDerivAt s hs
      refine (hsH.mul hs).congr_deriv ?_
      rw [Matrix.conjTranspose_mul, conjTranspose_aknsLax]; noncomm_ring
    have hψ_eq : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = 1 := fun t ht ↦ by
      have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one integrableOn_zero).mp ⟨hψ_ac, hψ_deriv⟩ t ht
      simpa [ψ, Φ] using h
    intro t ht
    have hmem := aknsPropagator_mem_qsuSubalgebra u z t
    rw [eq_qsuMatrix_of_mem_qsuSubalgebra hmem, qsuMatrix_mem_specialUnitaryGroup_iff]
    have h1 : (qsuMatrix (Φ t 0 0) (Φ t 0 1))ᴴ * qsuMatrix (Φ t 0 0) (Φ t 0 1) = 1 := by
      rw [← eq_qsuMatrix_of_mem_qsuSubalgebra hmem]; exact hψ_eq t ht
    rw [conjTranspose_mul_qsuMatrix] at h1
    exact Complex.ofReal_inj.mp (by simpa [Complex.real_smul] using congrArg (fun M ↦ M 0 0) h1)
  · rw [aknsPropagator_neg hu]; exact Submonoid.one_mem _

/-- `aknsTransform u z` belongs to `SU(2)` for every `u` and `z`. -/
@[simp]
theorem aknsTransform_mem_specialUnitaryGroup (u : ℝ → ℂ) (z : ℝ) :
    aknsTransform u z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  aknsPropagator_mem_specialUnitaryGroup u z 1

private lemma norm_le_one_of_mem_specialUnitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : ‖M‖ ≤ 1 := by
  have hunit : Mᴴ * M = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hM).1.1
  have hsq : ‖M‖ * ‖M‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hunit]
    change ‖Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℂ))‖ = 1
    simp
  nlinarith [norm_nonneg M]

/-- The spectral transform `z ↦ aknsTransform u z` is continuous on `ℝ`. -/
theorem continuous_aknsTransform (u : ℝ → ℂ) : Continuous (aknsTransform u) := by
  by_cases hu : IntegrableOn u (Icc 0 1)
  · refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
    let hf₀ := isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun s ↦ aknsLax (u s) z₀)
      (integrableOn_aknsLax hu z₀)
    let K₀ := Real.exp (∫ s in (0 : ℝ)..1,
      ‖ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (aknsLax (u s) z₀)‖)
    let C := ‖qsuMatrix (Real.pi * Complex.I) 0‖ * K₀
    have hlip : ∀ z : ℝ, ‖aknsTransform u z - aknsTransform u z₀‖ ≤ C * |z - z₀| := by
      intro z
      have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₀
        (continuousOn_aknsPropagator u z₀) (continuousOn_aknsPropagator u z)
        (integrableOn_aknsLax_mul_continuousOn hu z (continuousOn_aknsPropagator u z) zero_le_one)
        (fun t ht ↦ by rw [aknsPropagator_zero]; exact aknsPropagator_eq_one_add_integral hu z₀ ht)
        (fun t ht ↦ by rw [aknsPropagator_zero]; exact aknsPropagator_eq_one_add_integral hu z ht)
        1 (right_mem_Icc.mpr zero_le_one)
      have hdiff_le : ∀ s : ℝ,
          ‖aknsLax (u s) z₀ * aknsPropagator u z s - aknsLax (u s) z * aknsPropagator u z s‖ ≤
            |z - z₀| * ‖qsuMatrix (Real.pi * Complex.I) 0‖ := by
        intro s
        have hsub : aknsLax (u s) z₀ - aknsLax (u s) z =
            (z₀ - z) • qsuMatrix (Real.pi * Complex.I) 0 := by
          rw [aknsLax_def, aknsLax_def, qsuMatrix_sub, qsuMatrix_real_smul, sub_self]
          congr 1
          · simp [Complex.real_smul]; ring
          · simp
        calc ‖aknsLax (u s) z₀ * aknsPropagator u z s - aknsLax (u s) z * aknsPropagator u z s‖
          _ = ‖(aknsLax (u s) z₀ - aknsLax (u s) z) * aknsPropagator u z s‖ := by rw [sub_mul]
          _ ≤ ‖aknsLax (u s) z₀ - aknsLax (u s) z‖ * ‖aknsPropagator u z s‖ := norm_mul_le _ _
          _ = (|z - z₀| * ‖qsuMatrix (Real.pi * Complex.I) 0‖) * ‖aknsPropagator u z s‖ := by
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]
          _ ≤ (|z - z₀| * ‖qsuMatrix (Real.pi * Complex.I) 0‖) * 1 :=
              mul_le_mul_of_nonneg_left
                (norm_le_one_of_mem_specialUnitaryGroup
                  (aknsPropagator_mem_specialUnitaryGroup u z s)) (by positivity)
          _ = |z - z₀| * ‖qsuMatrix (Real.pi * Complex.I) 0‖ := mul_one _
      have hint_diff : IntervalIntegrable
          (fun s ↦ ‖aknsLax (u s) z₀ * aknsPropagator u z s -
            aknsLax (u s) z * aknsPropagator u z s‖) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (((integrableOn_aknsLax_mul_continuousOn hu z₀ (continuousOn_aknsPropagator u z)
            zero_le_one).sub (integrableOn_aknsLax_mul_continuousOn hu z
              (continuousOn_aknsPropagator u z) zero_le_one)).norm)
      have hint_le : (∫ s in (0 : ℝ)..1,
          ‖aknsLax (u s) z₀ * aknsPropagator u z s - aknsLax (u s) z * aknsPropagator u z s‖) ≤
            |z - z₀| * ‖qsuMatrix (Real.pi * Complex.I) 0‖ :=
        (intervalIntegral.integral_mono_on zero_le_one hint_diff intervalIntegrable_const
          fun s _ ↦ hdiff_le s).trans_eq (by simp)
      simp only [aknsPropagator_zero, sub_self, norm_zero, zero_add] at hbnd
      rw [norm_sub_rev]
      exact (hbnd.trans (mul_le_mul_of_nonneg_right hint_le (Real.exp_nonneg _))).trans_eq
        (by dsimp [C]; ring)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun z : ℝ ↦ C * |z - z₀|) (𝓝 z₀) (𝓝 0) := by
      simpa [Real.norm_eq_abs] using
        (((continuous_id.sub (continuous_const (y := z₀))).norm).const_mul C).tendsto z₀
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hlip hzero
  · exact continuous_const.congr fun z ↦ (aknsPropagator_neg hu z 1).symm

/-- Membership in `LSU(2)`: a spectral matrix function `Φ : ℝ → M₂(ℂ)` takes values in `SU(2)`
everywhere and its top-row entries `(Φ · 0 0)` and `(Φ · 0 1)` belong to `L²[0, 1]`. -/
def MemLSU2 (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ z : ℝ, Φ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    MemLp (fun z ↦ Φ z 0 0) 2 (volume.restrict (Icc 0 1)) ∧
    MemLp (fun z ↦ Φ z 0 1) 2 (volume.restrict (Icc 0 1))

theorem memLSU2_def (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    MemLSU2 Φ = ((∀ z : ℝ, Φ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      MemLp (fun z ↦ Φ z 0 0) 2 (volume.restrict (Icc 0 1)) ∧
      MemLp (fun z ↦ Φ z 0 1) 2 (volume.restrict (Icc 0 1))) := by rfl
@[simp, grind =] theorem memLSU2_iff {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} :
    MemLSU2 Φ ↔ (∀ z : ℝ, Φ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      MemLp (fun z ↦ Φ z 0 0) 2 (volume.restrict (Icc 0 1)) ∧
      MemLp (fun z ↦ Φ z 0 1) 2 (volume.restrict (Icc 0 1)) := Iff.rfl

/-- `aknsTransform u` belongs to `LSU(2)`. -/
theorem memLSU2_aknsTransform (u : ℝ → ℂ) : MemLSU2 (aknsTransform u) := by
  have hcont := continuous_aknsTransform u
  refine ⟨aknsTransform_mem_specialUnitaryGroup u, ?_, ?_⟩
  · refine MemLp.of_bound
      (((continuous_apply 0).comp ((continuous_apply 0).comp hcont)).aestronglyMeasurable) 1
      (Eventually.of_forall fun z ↦ ?_)
    have h1 := norm_sq_add_norm_sq_eq_one_of_mem_specialUnitaryGroup
      (aknsTransform_mem_specialUnitaryGroup u z)
    nlinarith [norm_nonneg (aknsTransform u z 0 0), sq_nonneg ‖aknsTransform u z 0 1‖]
  · refine MemLp.of_bound
      (((continuous_apply 1).comp ((continuous_apply 0).comp hcont)).aestronglyMeasurable) 1
      (Eventually.of_forall fun z ↦ ?_)
    have h1 := norm_sq_add_norm_sq_eq_one_of_mem_specialUnitaryGroup
      (aknsTransform_mem_specialUnitaryGroup u z)
    nlinarith [norm_nonneg (aknsTransform u z 0 1), sq_nonneg ‖aknsTransform u z 0 0‖]

/-- Canonical `L²[0, 1]` AKNS-ZS nonlinear Fourier transform on
`Lp ℂ 2 (volume.restrict (Icc 0 1))`, well-defined up to almost-everywhere equality. -/
noncomputable def aknsTransformLp
    (u : Lp ℂ 2 (volume.restrict (Icc (0 : ℝ) 1))) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  aknsTransform u z

theorem aknsTransformLp_def (u : Lp ℂ 2 (volume.restrict (Icc (0 : ℝ) 1))) (z : ℝ) :
    aknsTransformLp u z = aknsTransform u z := by rfl
theorem aknsTransformLp_toLp {u : ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1))) (z : ℝ) :
    aknsTransformLp (hu.toLp u) z = aknsTransform u z :=
  aknsTransform_congr_ae (MemLp.coeFn_toLp hu) z
/-- `aknsTransformLp u` maps every `u ∈ L²[0, 1]` into `LSU(2)`. -/
theorem memLSU2_aknsTransformLp (u : Lp ℂ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    MemLSU2 (aknsTransformLp u) := memLSU2_aknsTransform u

/-! #### Piecewise-Constant Propagation -/

/-- **Piecewise-constant AKNS propagation.** If `u ∈ L¹[0, 1]` equals a constant `c` on `(a, b)`
with `0 ≤ a ≤ b ≤ 1`, then `Φ(b; z) = exp ((b - a) • L(c, z)) * Φ(a; z)`. -/
theorem aknsPropagator_eq_exp_mul_of_eqOn_Ioo {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {c : ℂ}
    (hc : ∀ x ∈ Ioo a b, u x = c) (z : ℝ) :
    aknsPropagator u z b = NormedSpace.exp ((b - a) • aknsLax c z) * aknsPropagator u z a := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  let Γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ↦ NormedSpace.exp ((t - a) • aknsLax c z) * aknsPropagator u z a
  have hint_all := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).mpr
    (integrableOn_aknsLax_mul_continuousOn hu z (continuousOn_aknsPropagator u z) h01)
  have hΦ_sol : ∀ t ∈ Icc a b,
      aknsPropagator u z t = aknsPropagator u z a +
        ∫ s in a..t, aknsLax c z * aknsPropagator u z s := by
    intro t ht
    have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := hsub ht
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le h01 ▸ ha01)))
      (hint_all.mono_set (uIcc_subset_uIcc (uIcc_of_le h01 ▸ ha01) (uIcc_of_le h01 ▸ ht01)))
    have h1 : aknsPropagator u z t = aknsPropagator u z a +
        ∫ s in a..t, aknsLax (u s) z * aknsPropagator u z s := by
      rw [aknsPropagator_eq_one_add_integral hu z ht01,
        aknsPropagator_eq_one_add_integral hu z ha01, ← hsplit, add_assoc]
    rw [h1]; congr 1
    have hne_t : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_t] with s hst hs
    rw [uIoc_of_le ht.1] at hs
    rw [hc s ⟨hs.1, (lt_of_le_of_ne hs.2 hst).trans_le ht.2⟩]
  have hΓ_eq : ∀ r : ℝ, Γ r =
      NormedSpace.exp (r • aknsLax c z) *
        (NormedSpace.exp ((-a) • aknsLax c z) * aknsPropagator u z a) := fun r ↦ by
    let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℝ _
    have hcomm : Commute (r • aknsLax c z) ((-a) • aknsLax c z) :=
      ((Commute.refl (aknsLax c z)).smul_left r).smul_right (-a)
    dsimp only [Γ]
    rw [sub_eq_add_neg, add_smul, NormedSpace.exp_add_of_commute hcomm, mul_assoc]
  have hΓ_deriv : ∀ s : ℝ, HasDerivAt Γ (aknsLax c z * Γ s) s := fun s ↦ by
    have hd := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (aknsLax c z) s).mul_const
      (NormedSpace.exp ((-a) • aknsLax c z) * aknsPropagator u z a)
    rw [← funext hΓ_eq, mul_assoc, ← hΓ_eq s] at hd
    exact hd
  have hΓ_cont : Continuous Γ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hΓ_deriv s).continuousAt
  have hΓ_sol : ∀ t ∈ Icc a b, Γ t = aknsPropagator u z a + ∫ s in a..t, aknsLax c z * Γ s :=
    fun t _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΓ_deriv s)
        ((continuous_const.mul hΓ_cont).intervalIntegrable a t),
        show Γ a = aknsPropagator u z a by simp [Γ], add_sub_cancel]
  have hcara := isCaratheodoryLipschitzOn_mulLeft hab (fun _ ↦ aknsLax c z)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
  exact (hcara.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((continuousOn_aknsPropagator u z).mono hsub) hΦ_sol (right_mem_Icc.mpr hab)).trans
    (hcara.eqOn_forwardSol_of_eq_add_intervalIntegral
      hΓ_cont.continuousOn hΓ_sol (right_mem_Icc.mpr hab)).symm

/-- Closed-form AKNS nonlinear Fourier transform `𝓕[c](z) = exp (L(c, z))` of a constant potential
`x ↦ c` on `[0, 1]`. -/
theorem aknsTransform_const (c : ℂ) (z : ℝ) :
    aknsTransform (fun _ ↦ c) z = NormedSpace.exp (aknsLax c z) := by
  rw [aknsTransform_def, aknsPropagator_eq_exp_mul_of_eqOn_Ioo
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) le_rfl zero_le_one le_rfl
    (c := c) (fun _ _ ↦ rfl) z, sub_zero, one_smul, aknsPropagator_zero, mul_one]

/-- Free AKNS nonlinear Fourier transform `𝓕[0](z) = E(1, z)`. -/
@[simp] theorem aknsTransform_zero (z : ℝ) : aknsTransform 0 z = phaseMatrix 1 z := by
  change aknsTransform (fun _ ↦ 0) z = _
  rw [aknsTransform_const, ← one_smul ℝ (aknsLax 0 z), exp_smul_aknsLax_zero]


/-- When `u` is not integrable on `[0, 1]`, `aknsPropagator u z x = 1`. -/
theorem aknsPropagator_of_not_integrableOn {u : ℝ → ℂ} (hu : ¬ IntegrableOn u (Icc 0 1))
    (z x : ℝ) : aknsPropagator u z x = 1 :=
  aknsPropagator_neg hu z x

end ContinuousAKNS

end Papers.arxiv_2112_08257

end
