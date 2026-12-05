module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10178.Model
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Gaussian SK Disorder Law, Stein Integration by Parts, and Row-Wise Interpolation

This file builds the finite-dimensional Gaussian probability infrastructure used in the dynamical
proof of the Sherrington–Kirkpatrick (SK) correlation decay and TAP equations.

## Main declarations

- **Canonical SK law transfer and witness**: `Papers.arxiv_2102_10178.skStdMeasure`,
  `Papers.arxiv_2102_10178.skScaledMatrix`, `Papers.arxiv_2102_10178.hasLaw_skMatrix`,
  `Papers.arxiv_2102_10178.exists_nontrivial_skMatrix_hasLaw`,
  `Papers.arxiv_2102_10178.integral_sk_eq_std`,
  `Papers.arxiv_2102_10178.integral_sk_eq_std_of_continuous`.
- **Moments and polynomial integrability**:
  `Papers.arxiv_2102_10178.hasLaw_eval_skStdMeasure`,
  `Papers.arxiv_2102_10178.memLp_eval_skStdMeasure`,
  `Papers.arxiv_2102_10178.integral_eval_pow_two_mul_skStdMeasure`,
  `Papers.arxiv_2102_10178.integrable_of_abs_le_const_add_norm_pow`,
  `Papers.arxiv_2102_10178.norm_skScaledMatrix_le`.
- **Gaussian integration by parts**: `Papers.arxiv_2102_10178.skBondOfNe`,
  `Papers.arxiv_2102_10178.integral_eval_mul_eq_integral_deriv_update_skStdMeasure`,
  `Papers.arxiv_2102_10178.integral_skScaledMatrix_entry_mul`.
- **Row-wise scale interpolation and Gronwall bound**:
  `Papers.arxiv_2102_10178.skRowScale`, `Papers.arxiv_2102_10178.skRowScaledMatrix`,
  `Papers.arxiv_2102_10178.skRowMulScale`, `Papers.arxiv_2102_10178.skRowScaledMatrix_zero`,
  `Papers.arxiv_2102_10178.skRowScaledMatrix_one`,
  `Papers.arxiv_2102_10178.skRowScaledMatrix_eq_skScaledMatrix`,
  `Papers.arxiv_2102_10178.integral_skRowScaledMatrix_hasDerivAt`,
  `Papers.arxiv_2102_10178.gronwall_sq_Icc_zero_one`.
- **Gaussian linear combinations and product-space splitting**:
  `Papers.arxiv_2102_10178.integral_pi_fin_sum_comp_eq_sqrt`,
  `Papers.arxiv_2102_10178.integral_fintype_sum_comp_eq_sqrt`,
  `Papers.arxiv_2102_10178.integral_pi_gaussian_split`.

## Source correspondence

In `main.tex`:
- Section 1 (`g_{ij} \sim \mathcal{N}(0, t/N)`): `skStdMeasure`, `skScaledMatrix`,
  `hasLaw_skMatrix`, `integral_sk_eq_std`.
- Section 3 (`g_{il}(s)` Brownian-motion interpolation formulated via Gaussian row-wise scaling):
  `skRowScale`, `skRowScaledMatrix`, `integral_skRowScaledMatrix_hasDerivAt`,
  `gronwall_sq_Icc_zero_one`.
- Sections 5–6 (Gaussian integration by parts and cavity-field Gaussian conditional laws):
  `integral_skScaledMatrix_entry_mul`, `integral_fintype_sum_comp_eq_sqrt`,
  `integral_pi_gaussian_split`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset
open scoped NNReal ENNReal

section StandardSKMeasure

/-- Canonical product standard normal measure on unordered SK bonds `SKBond N → ℝ`. -/
noncomputable def skStdMeasure (N : ℕ) : Measure (SKBond N → ℝ) :=
  Measure.pi fun _ : SKBond N ↦ gaussianReal 0 1

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skStdMeasure`. -/
theorem skStdMeasure_def (N : ℕ) :
    skStdMeasure N = Measure.pi fun _ : SKBond N ↦ gaussianReal 0 1 := rfl

/-- `skStdMeasure N` is a probability measure for every `N`. -/
noncomputable instance instIsProbabilityMeasureSkStdMeasure (N : ℕ) :
    IsProbabilityMeasure (skStdMeasure N) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : SKBond N ↦ gaussianReal 0 1))

/-- Symmetric zero-diagonal coupling matrix generated from standard Gaussian bond weights `w` with
edge variances `s e / N`. -/
noncomputable def skScaledMatrix {N : ℕ} (s : SKBond N → ℝ) (w : SKBond N → ℝ) :
    Fin N → Fin N → ℝ :=
  skSymMatrix fun e ↦ √(s e / N) * w e

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skScaledMatrix`. -/
theorem skScaledMatrix_def {N : ℕ} (s : SKBond N → ℝ) (w : SKBond N → ℝ) :
    skScaledMatrix s w = skSymMatrix fun e ↦ √(s e / N) * w e := rfl

/-- `skScaledMatrix s w` is symmetric in its site indices. -/
theorem skScaledMatrix_symm {N : ℕ} (s : SKBond N → ℝ) (w : SKBond N → ℝ) (a b : Fin N) :
    skScaledMatrix s w b a = skScaledMatrix s w a b :=
  skSymMatrix_symm _ a b

/-- Diagonal entries of `skScaledMatrix s w` vanish identically. -/
@[simp]
theorem skScaledMatrix_diag {N : ℕ} (s : SKBond N → ℝ) (w : SKBond N → ℝ) (a : Fin N) :
    skScaledMatrix s w a a = 0 :=
  skSymMatrix_self _ a

/-- `skSymMatrix` is continuous on `(SKBond N → ℝ)`. -/
theorem continuous_skSymMatrix (N : ℕ) :
    Continuous (skSymMatrix : (SKBond N → ℝ) → Fin N → Fin N → ℝ) := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  rcases lt_trichotomy a b with hab | rfl | hba
  · simpa only [skSymMatrix_lt _ hab] using continuous_apply (⟨(a, b), hab⟩ : SKBond N)
  · simpa only [skSymMatrix_self] using continuous_const
  · simpa only [skSymMatrix_gt _ hba] using continuous_apply (⟨(b, a), hba⟩ : SKBond N)

/-- `skSymMatrix` is measurable on `(SKBond N → ℝ)`. -/
theorem measurable_skSymMatrix (N : ℕ) :
    Measurable (skSymMatrix : (SKBond N → ℝ) → Fin N → Fin N → ℝ) :=
  (continuous_skSymMatrix N).measurable

/-- `skScaledMatrix s` is continuous on `(SKBond N → ℝ)` for every variance profile `s`. -/
theorem continuous_skScaledMatrix {N : ℕ} (s : SKBond N → ℝ) :
    Continuous (skScaledMatrix s) :=
  (continuous_skSymMatrix N).comp
    (continuous_pi fun e ↦ continuous_const.mul (continuous_apply e))

/-- `skScaledMatrix s` is measurable on `(SKBond N → ℝ)` for every variance profile `s`. -/
theorem measurable_skScaledMatrix {N : ℕ} (s : SKBond N → ℝ) :
    Measurable (skScaledMatrix s) :=
  (continuous_skScaledMatrix s).measurable

/-- Any symmetric zero-diagonal matrix of independent $\mathcal{N}(0, t/N)$ off-diagonal bonds
has the law of `skScaledMatrix (fun _ ↦ t)` under `skStdMeasure N`. -/
theorem hasLaw_skMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {g : Ω → Fin N → Fin N → ℝ}
    (hsym : ∀ ω a b, g ω b a = g ω a b)
    (hdiag : ∀ ω a, g ω a a = 0)
    (hindep : iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P)
    (hlaw : ∀ e : SKBond N,
      HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
        (gaussianReal 0 ⟨t / N, div_nonneg ht (Nat.cast_nonneg N)⟩) P) :
    HasLaw g ((skStdMeasure N).map (skScaledMatrix (fun _ ↦ t))) P := by
  let v₀ : ℝ≥0 := ⟨t / N, div_nonneg ht (Nat.cast_nonneg N)⟩
  let G : Ω → SKBond N → ℝ := fun ω e ↦ g ω e.1.1 e.1.2
  have hg_eq : g = fun ω ↦ skSymMatrix (G ω) := by
    funext ω a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [skSymMatrix_lt _ hab]
    · rw [skSymMatrix_self, hdiag ω a]
    · rw [skSymMatrix_gt _ hba, hsym ω b a]
  have hG : HasLaw G (Measure.pi fun _ : SKBond N ↦ gaussianReal 0 v₀) P :=
    hindep.hasLaw_pi hlaw
  let sfun : SKBond N → ℝ → ℝ := fun _ x ↦ √(t / N) * x
  have hm_sfun : ∀ e : SKBond N, AEMeasurable (sfun e) (gaussianReal 0 1) := fun _ ↦
    (measurable_const.mul measurable_id).aemeasurable
  have hmap_scale :
      (skStdMeasure N).map (fun w (e : SKBond N) ↦ √(t / N) * w e) =
        Measure.pi fun _ : SKBond N ↦ gaussianReal 0 v₀ := by
    rw [skStdMeasure_def]
    change (Measure.pi fun _ : SKBond N ↦ gaussianReal 0 1).map (fun w e ↦ sfun e (w e)) = _
    rw [Measure.pi_map_pi hm_sfun]
    congr 1; funext e
    have haff := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 √(t / N)
    simp only [mul_zero, add_zero, mul_one] at haff
    change (gaussianReal 0 1).map (fun x : ℝ ↦ √(t / N) * x) = gaussianReal 0 v₀
    rw [show (fun x : ℝ ↦ √(t / N) * x) = fun x ↦ 0 + √(t / N) * x by ext x; ring, haff]
    congr 1
    apply NNReal.coe_injective
    exact Real.sq_sqrt (div_nonneg ht (Nat.cast_nonneg N))
  have hm_scale : Measurable (fun (w : SKBond N → ℝ) (e : SKBond N) ↦ √(t / N) * w e) :=
    measurable_pi_iff.mpr fun e ↦ measurable_const.mul (measurable_pi_apply e)
  have hlaw_sym : HasLaw (fun ω ↦ skSymMatrix (G ω))
      ((Measure.pi fun _ : SKBond N ↦ gaussianReal 0 v₀).map skSymMatrix) P :=
    (hasLaw_map (measurable_skSymMatrix N).aemeasurable).fun_comp hG
  rw [← hg_eq] at hlaw_sym
  have hmap_eq :
      (skStdMeasure N).map (skScaledMatrix (fun _ ↦ t)) =
        (Measure.pi fun _ : SKBond N ↦ gaussianReal 0 v₀).map skSymMatrix := by
    rw [← hmap_scale, Measure.map_map (measurable_skSymMatrix N) hm_scale]
    rfl
  rwa [← hmap_eq] at hlaw_sym

/-- Transfer of expectations of measurable observables `Φ(g)` from an arbitrary probability space
`(Ω, P)` with independent $\mathcal{N}(0, t/N)$ off-diagonal bonds to `skStdMeasure N`. -/
theorem integral_sk_eq_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {g : Ω → Fin N → Fin N → ℝ}
    (hsym : ∀ ω a b, g ω b a = g ω a b)
    (hdiag : ∀ ω a, g ω a a = 0)
    (hindep : iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P)
    (hlaw : ∀ e : SKBond N,
      HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
        (gaussianReal 0 ⟨t / N, div_nonneg ht (Nat.cast_nonneg N)⟩) P)
    {Φ : (Fin N → Fin N → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ ω, Φ (g ω) ∂P = ∫ w, Φ (skScaledMatrix (fun _ ↦ t) w) ∂skStdMeasure N := by
  have hG := hasLaw_skMatrix ht hsym hdiag hindep hlaw
  rw [show (fun ω ↦ Φ (g ω)) = Φ ∘ g from rfl,
    hG.integral_comp hΦ.aestronglyMeasurable,
    integral_map (measurable_skScaledMatrix _).aemeasurable hΦ.aestronglyMeasurable]

/-- Continuous-observable version of `integral_sk_eq_std`. -/
theorem integral_sk_eq_std_of_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {g : Ω → Fin N → Fin N → ℝ}
    (hsym : ∀ ω a b, g ω b a = g ω a b)
    (hdiag : ∀ ω a, g ω a a = 0)
    (hindep : iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P)
    (hlaw : ∀ e : SKBond N,
      HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
        (gaussianReal 0 ⟨t / N, div_nonneg ht (Nat.cast_nonneg N)⟩) P)
    {Φ : (Fin N → Fin N → ℝ) → ℝ} (hΦ : Continuous Φ) :
    ∫ ω, Φ (g ω) ∂P = ∫ w, Φ (skScaledMatrix (fun _ ↦ t) w) ∂skStdMeasure N :=
  integral_sk_eq_std ht hsym hdiag hindep hlaw hΦ.measurable

/-- Each bond coordinate `w e` under `skStdMeasure N` has the standard normal law
`gaussianReal 0 1`. -/
theorem hasLaw_eval_skStdMeasure {N : ℕ} (e : SKBond N) :
    HasLaw (fun w : SKBond N → ℝ ↦ w e) (gaussianReal 0 1) (skStdMeasure N) :=
  (measurePreserving_eval (fun _ : SKBond N ↦ gaussianReal 0 1) e).hasLaw

/-- Every bond coordinate `w e` lies in `L^p(skStdMeasure N)` for all finite `p : ℝ≥0`. -/
theorem memLp_eval_skStdMeasure {N : ℕ} (e : SKBond N) (p : ℝ≥0) :
    MemLp (fun w : SKBond N → ℝ ↦ w e) p (skStdMeasure N) :=
  (hasLaw_eval_skStdMeasure e).memLp (memLp_id_gaussianReal p)

/-- Even moments of a single standard bond weight:
$\mathbb{E}[w_e^{2n}] = (2n - 1)!!$. -/
theorem integral_eval_pow_two_mul_skStdMeasure {N : ℕ} (e : SKBond N) (n : ℕ) :
    ∫ w : SKBond N → ℝ, (w e) ^ (2 * n) ∂skStdMeasure N =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (2 * n)) (gaussianReal 0 1) := by fun_prop
  have h := (hasLaw_eval_skStdMeasure e).integral_comp hf
  dsimp only [Function.comp_def] at h
  rw [h]
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n

/-- Any measurable function on `SKBond N → ℝ` with polynomial growth in `‖w‖` is integrable under
`skStdMeasure N`. -/
theorem integrable_of_abs_le_const_add_norm_pow {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (skStdMeasure N)) (C : ℝ) (m : ℕ)
    (hbd : ∀ w, |f w| ≤ C * (1 + ‖w‖) ^ m) :
    Integrable f (skStdMeasure N) := by
  let g : (SKBond N → ℝ) → ℝ := fun w ↦ 1 + ∑ e : SKBond N, |w e|
  have hg_nonneg (w : SKBond N → ℝ) : 0 ≤ g w :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hnorm_le (w : SKBond N → ℝ) : 1 + ‖w‖ ≤ g w := by
    have hw : ‖w‖ ≤ ∑ e : SKBond N, |w e| := by
      refine (pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun e ↦ ?_
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (fun e' _ ↦ abs_nonneg (w e')) (Finset.mem_univ e)
    linarith
  have hg_memLp (p : ℝ≥0) (hp : 1 ≤ (p : ℝ≥0∞)) : MemLp g p (skStdMeasure N) := by
    refine (memLp_const 1).add ?_
    induction (Finset.univ : Finset (SKBond N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (memLp_eval_skStdMeasure a p).norm.add ih
  have hg_pow_int : Integrable (fun w ↦ C * (g w) ^ m) (skStdMeasure N) := by
    cases m with
    | zero =>
      simp only [pow_zero, mul_one]
      exact integrable_const C
    | succ k =>
      have hm1 : (1 : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have hprod : MemLp (fun w ↦ ∏ _ : Fin (k + 1), g w)
          (∑ _ : Fin (k + 1), (((k + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹ (skStdMeasure N) :=
        MemLp.fun_prod (s := (Finset.univ : Finset (Fin (k + 1))))
          (f := fun _ ↦ g) (p := fun _ ↦ ((k + 1 : ℕ) : ℝ≥0∞))
          fun _ _ ↦ hg_memLp (k + 1 : ℕ) hm1
      have hexp : (∑ _ : Fin (k + 1), (((k + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
            (ENNReal.natCast_ne_top (k + 1)),
          inv_one]
      rw [hexp] at hprod
      have hpow_int : Integrable (fun w ↦ (g w) ^ (k + 1)) (skStdMeasure N) := by
        simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          memLp_one_iff_integrable.mp hprod
      exact hpow_int.const_mul C
  refine hg_pow_int.mono' hf (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hC : 0 ≤ C
  · exact (hbd w).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hnorm_le w) m) hC)
  · exfalso
    have hCneg : C < 0 := not_le.mp hC
    have hpow_pos : (0 : ℝ) < (1 + ‖w‖) ^ m := by positivity
    linarith [abs_nonneg (f w), hbd w, mul_neg_of_neg_of_pos hCneg hpow_pos]

/-- Uniform entrywise sup-norm bound on `skSymMatrix u`: `‖skSymMatrix u‖ ≤ ‖u‖`. -/
theorem norm_skSymMatrix_le {N : ℕ} (u : SKBond N → ℝ) :
    ‖skSymMatrix u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun a ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun b ↦ ?_
  rw [Real.norm_eq_abs]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [skSymMatrix_lt _ hab]
    exact norm_le_pi_norm u ⟨(a, b), hab⟩
  · simp [norm_nonneg u]
  · rw [skSymMatrix_gt _ hba]
    exact norm_le_pi_norm u ⟨(b, a), hba⟩

/-- Uniform norm bound on `skScaledMatrix s w` when `0 ≤ s e ≤ t` for all bonds `e`. -/
theorem norm_skScaledMatrix_le {N : ℕ} {t : ℝ} (ht : 0 ≤ t) {s : SKBond N → ℝ}
    (hs0 : ∀ e, 0 ≤ s e) (hst : ∀ e, s e ≤ t) (w : SKBond N → ℝ) :
    ‖skScaledMatrix s w‖ ≤ √t * ‖w‖ := by
  refine (norm_skSymMatrix_le _).trans ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg t) (norm_nonneg w))).2 fun e ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hse_le : s e / N ≤ t := by
    cases N with
    | zero => simp [ht]
    | succ n =>
      exact (div_le_self (hs0 e)
        (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))).trans (hst e)
  exact mul_le_mul (Real.sqrt_le_sqrt hse_le) (norm_le_pi_norm w e)
    (abs_nonneg _) (Real.sqrt_nonneg t)

end StandardSKMeasure

section GaussianIntegrationByParts

/-- Canonical `SKBond N` corresponding to an unordered pair `{i, k}` with `k ≠ i`. -/
def skBondOfNe {N : ℕ} {i k : Fin N} (hki : k ≠ i) : SKBond N :=
  if hik : i < k then ⟨(i, k), hik⟩ else ⟨(k, i), lt_of_le_of_ne (not_lt.mp hik) hki⟩

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skBondOfNe`. -/
theorem skBondOfNe_def {N : ℕ} {i k : Fin N} (hki : k ≠ i) :
    skBondOfNe hki =
      if hik : i < k then ⟨(i, k), hik⟩ else ⟨(k, i), lt_of_le_of_ne (not_lt.mp hik) hki⟩ := rfl

/-- Evaluating `skSymMatrix w i k` at `k ≠ i` yields `w (skBondOfNe hki)`. -/
@[simp]
theorem skSymMatrix_skBondOfNe {N : ℕ} (w : SKBond N → ℝ) {i k : Fin N} (hki : k ≠ i) :
    skSymMatrix w i k = w (skBondOfNe hki) := by
  rw [skBondOfNe_def]
  split_ifs with hik
  · exact skSymMatrix_lt w hik
  · exact skSymMatrix_gt w (lt_of_le_of_ne (not_lt.mp hik) hki)

/-- Symmetry of `skBondUpdate` in the bond endpoints `i` and `k`. -/
theorem skBondUpdate_swap {N : ℕ} (g : Fin N → Fin N → ℝ) (i k : Fin N) (x : ℝ) :
    skBondUpdate g k i x = skBondUpdate g i k x := by
  ext a b; simp only [skBondUpdate_def, or_comm]

/-- Updating `skBondUpdate g` along the canonical bond `e = skBondOfNe hki` agrees with
`skBondUpdate g i k x`. -/
@[simp]
theorem skBondUpdate_skBondOfNe {N : ℕ} (g : Fin N → Fin N → ℝ) {i k : Fin N} (hki : k ≠ i)
    (x : ℝ) :
    skBondUpdate g (skBondOfNe hki).1.1 (skBondOfNe hki).1.2 x = skBondUpdate g i k x := by
  rw [skBondOfNe_def]
  split_ifs with hik
  · rfl
  · exact skBondUpdate_swap g i k x

/-- Either the left or right endpoint of `skBondOfNe hki` equals `i`. -/
theorem skBondOfNe_touches {N : ℕ} {i k : Fin N} (hki : k ≠ i) :
    (skBondOfNe hki).1.1 = i ∨ (skBondOfNe hki).1.2 = i := by
  rw [skBondOfNe_def]; split_ifs <;> simp

/-- Any bond touching `i` equals `skBondOfNe` of its opposite endpoint. -/
theorem skBondOfNe_other_eq {N : ℕ} {i : Fin N} (e : SKBond N)
    (he : e.1.1 = i ∨ e.1.2 = i) :
    ∃ (k : Fin N) (hki : k ≠ i), skBondOfNe hki = e := by
  rcases he with h1 | h2
  · have hne : e.1.2 ≠ i := by rw [← h1]; exact e.2.ne'
    refine ⟨e.1.2, hne, ?_⟩
    have hlt : i < e.1.2 := h1 ▸ e.2
    simp only [skBondOfNe_def, hlt, ↓reduceDIte]
    exact Subtype.ext (Prod.ext h1.symm rfl)
  · have hne : e.1.1 ≠ i := by rw [← h2]; exact e.2.ne
    refine ⟨e.1.1, hne, ?_⟩
    have hnlt : ¬(i < e.1.1) := by rw [← h2]; exact e.2.asymm
    simp only [skBondOfNe_def, hnlt, ↓reduceDIte]
    exact Subtype.ext (Prod.ext rfl h2.symm)

/-- Injectivity of `k ↦ skBondOfNe hki` on `k ≠ i`. -/
theorem skBondOfNe_injective {N : ℕ} {i k₁ k₂ : Fin N} (h₁ : k₁ ≠ i) (h₂ : k₂ ≠ i)
    (heq : skBondOfNe h₁ = skBondOfNe h₂) : k₁ = k₂ := by
  rw [skBondOfNe_def, skBondOfNe_def] at heq
  split_ifs at heq with hk₁ hk₂ hk₂
  · exact congrArg (fun x : SKBond N ↦ x.1.2) heq
  · have h1 := congrArg (fun x : SKBond N ↦ x.1.1) heq
    exact absurd h1 h₂.symm
  · have h1 := congrArg (fun x : SKBond N ↦ x.1.1) heq
    exact absurd h1 h₁
  · exact congrArg (fun x : SKBond N ↦ x.1.1) heq

/-- Stein's Gaussian integration by parts in one bond coordinate `e : SKBond N` under
`skStdMeasure N`. -/
theorem integral_eval_mul_eq_integral_deriv_update_skStdMeasure {N : ℕ} (e : SKBond N)
    {f : (SKBond N → ℝ) → ℝ}
    (hdiff : ∀ w, Differentiable ℝ (fun y ↦ f (Function.update w e y)))
    (hxf : Integrable (fun w ↦ w e * f w) (skStdMeasure N))
    (hdf : Integrable (fun w ↦ deriv (fun y ↦ f (Function.update w e y)) (w e))
      (skStdMeasure N)) :
    ∫ w, w e * f w ∂skStdMeasure N =
      ∫ w, deriv (fun y ↦ f (Function.update w e y)) (w e) ∂skStdMeasure N := by
  let μ : SKBond N → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hpi : skStdMeasure N = Measure.pi μ := rfl
  have hmp := TauCeti.measurePreserving_update_prod_pi μ e
  have hxf_prod :
      Integrable (fun p : (SKBond N → ℝ) × ℝ ↦ p.2 * f (Function.update p.1 e p.2))
        ((Measure.pi μ).prod (μ e)) := by
    have hcomp := hmp.integrable_comp_of_integrable (hpi ▸ hxf)
    simpa [Function.comp_def, Function.update_self] using hcomp
  have hdf_prod :
      Integrable (fun p : (SKBond N → ℝ) × ℝ ↦ deriv (fun y ↦ f (Function.update p.1 e y)) p.2)
        ((Measure.pi μ).prod (μ e)) := by
    have hcomp := hmp.integrable_comp_of_integrable (hpi ▸ hdf)
    refine hcomp.congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_def]
    simp_rw [Function.update_idem, Function.update_self]
  have hae_x : ∀ᵐ w ∂Measure.pi μ,
      Integrable (fun y ↦ y * f (Function.update w e y)) (μ e) :=
    hxf_prod.prod_right_ae
  have hae_d : ∀ᵐ w ∂Measure.pi μ,
      Integrable (deriv (fun y ↦ f (Function.update w e y))) (μ e) :=
    hdf_prod.prod_right_ae
  have hlhs :
      ∫ w, w e * f w ∂skStdMeasure N =
        ∫ w, ∫ y, Function.update w e y e * f (Function.update w e y) ∂μ e ∂Measure.pi μ :=
    (TauCeti.integral_integral_update_pi μ e (hpi ▸ hxf)).symm
  have hrhs :
      ∫ w, deriv (fun y ↦ f (Function.update w e y)) (w e) ∂skStdMeasure N =
        ∫ w, ∫ y, deriv (fun y' ↦ f (Function.update (Function.update w e y) e y'))
          (Function.update w e y e) ∂μ e ∂Measure.pi μ :=
    (TauCeti.integral_integral_update_pi μ e (hpi ▸ hdf)).symm
  rw [hlhs, hrhs]
  refine integral_congr_ae ?_
  filter_upwards [hae_x, hae_d] with w hwx hwd
  simp only [Function.update_self]
  have hid := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun y ↦ f (Function.update w e y)) (hdiff w) hwx hwd
  rw [hid]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp_rw [Function.update_idem]

/-- Gaussian integration by parts directly for a symmetric coupling matrix entry
`g i k = skScaledMatrix s w i k`:
$\mathbb{E}[g_{ik} F(g)] = \frac{s_{ik}}{N} \mathbb{E}[\partial_{ik} F(g)]$. -/
theorem integral_skScaledMatrix_entry_mul {N : ℕ} {s : SKBond N → ℝ} (hs : ∀ e, 0 ≤ s e)
    {i k : Fin N} (hik : k ≠ i) {F : (Fin N → Fin N → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hmul : Integrable (fun w ↦ skScaledMatrix s w i k * F (skScaledMatrix s w))
      (skStdMeasure N))
    (hderiv : Integrable (fun w ↦
      deriv (fun y ↦ F (skBondUpdate (skScaledMatrix s w) i k y)) (skScaledMatrix s w i k))
      (skStdMeasure N)) :
    ∫ w, skScaledMatrix s w i k * F (skScaledMatrix s w) ∂skStdMeasure N =
      (skSymMatrix s i k / N) *
        ∫ w, deriv (fun y ↦ F (skBondUpdate (skScaledMatrix s w) i k y))
          (skScaledMatrix s w i k) ∂skStdMeasure N := by
  let e : SKBond N := skBondOfNe hik
  let c : ℝ := √(s e / N)
  have hse_nonneg : 0 ≤ s e / N := div_nonneg (hs e) (Nat.cast_nonneg N)
  have hc_sq : c * c = skSymMatrix s i k / N := by
    rw [show skSymMatrix s i k = s e from skSymMatrix_skBondOfNe s hik]
    exact Real.mul_self_sqrt hse_nonneg
  have hentry (w : SKBond N → ℝ) : skScaledMatrix s w i k = c * w e := by
    rw [skScaledMatrix_def, skSymMatrix_skBondOfNe]
  have hupdate (w : SKBond N → ℝ) (y : ℝ) :
      skScaledMatrix s (Function.update w e y) = skBondUpdate (skScaledMatrix s w) i k (c * y) := by
    conv_lhs => rw [skScaledMatrix_def]
    rw [show (fun e' ↦ √(s e' / N) * Function.update w e y e') =
        Function.update (fun e' ↦ √(s e' / N) * w e') e (c * y) from by
        ext e'; by_cases he : e' = e <;> simp [he, c],
      skSymMatrix_update, skBondUpdate_skBondOfNe]
    rfl
  have hdiff_y (w : SKBond N → ℝ) (z : ℝ) :
      DifferentiableAt ℝ (fun x ↦ F (skBondUpdate (skScaledMatrix s w) i k x)) z := by
    have hcd : ContDiff ℝ 1 (fun x ↦ skBondUpdate (skScaledMatrix s w) i k x) :=
      contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun b ↦ by
        simp only [skBondUpdate_def]; split_ifs <;> [exact contDiff_id; exact contDiff_const]
    exact (hF.comp hcd).differentiable one_ne_zero z
  have hderiv_chain (w : SKBond N → ℝ) (y : ℝ) :
      HasDerivAt (fun y' ↦ F (skScaledMatrix s (Function.update w e y')))
        (deriv (fun z ↦ F (skBondUpdate (skScaledMatrix s w) i k z)) (c * y) * c) y := by
    simp_rw [hupdate]
    exact (hdiff_y w (c * y)).hasDerivAt.comp y (by simpa using (hasDerivAt_id y).const_mul c)
  have hderiv_eq (w : SKBond N → ℝ) :
      deriv (fun y' ↦ F (skScaledMatrix s (Function.update w e y'))) (w e) =
        c * deriv (fun z ↦ F (skBondUpdate (skScaledMatrix s w) i k z))
          (skScaledMatrix s w i k) := by
    rw [(hderiv_chain w (w e)).deriv, hentry w, mul_comm]
  rcases eq_or_ne c 0 with hc0 | hc0
  · have hs0 : skSymMatrix s i k / N = 0 := by rw [← hc_sq, hc0, mul_zero]
    simp_rw [hentry, hc0, zero_mul, integral_zero]
    rw [hs0, zero_mul]
  · have hxf' : Integrable (fun w ↦ w e * F (skScaledMatrix s w)) (skStdMeasure N) := by
      refine (hmul.const_mul c⁻¹).congr (ae_of_all _ fun w ↦ ?_)
      dsimp only
      rw [hentry w]; field_simp [hc0]
    have hdf' : Integrable
        (fun w ↦ deriv (fun y ↦ F (skScaledMatrix s (Function.update w e y))) (w e))
        (skStdMeasure N) := by
      refine (hderiv.const_mul c).congr (ae_of_all _ fun w ↦ ?_)
      exact (hderiv_eq w).symm
    have hibp := integral_eval_mul_eq_integral_deriv_update_skStdMeasure e
      (fun w y ↦ (hderiv_chain w y).differentiableAt) hxf' hdf'
    calc
      ∫ w, skScaledMatrix s w i k * F (skScaledMatrix s w) ∂skStdMeasure N
          = c * ∫ w, w e * F (skScaledMatrix s w) ∂skStdMeasure N := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [hentry w, mul_assoc])
      _ = c * ∫ w, deriv (fun y ↦ F (skScaledMatrix s (Function.update w e y))) (w e)
            ∂skStdMeasure N := by rw [hibp]
      _ = c * (c * ∫ w, deriv (fun z ↦ F (skBondUpdate (skScaledMatrix s w) i k z))
            (skScaledMatrix s w i k) ∂skStdMeasure N) := by
            congr 1
            rw [integral_congr_ae (ae_of_all _ fun w ↦ hderiv_eq w), integral_const_mul]
      _ = (skSymMatrix s i k / N) *
            ∫ w, deriv (fun z ↦ F (skBondUpdate (skScaledMatrix s w) i k z))
              (skScaledMatrix s w i k) ∂skStdMeasure N := by
            rw [← mul_assoc, hc_sq]

end GaussianIntegrationByParts

section RowInterpolation

/-- Scaling factor applied to row `i` at interpolation parameter `r : ℝ`. -/
noncomputable def skRowScale {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (e : SKBond N) : ℝ :=
  if e.1.1 = i ∨ e.1.2 = i then r * √(s e / N) else √(s e / N)

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skRowScale`. -/
theorem skRowScale_def {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ) (e : SKBond N) :
    skRowScale i s r e =
      if e.1.1 = i ∨ e.1.2 = i then r * √(s e / N) else √(s e / N) := rfl

/-- Coupling matrix obtained by scaling all bonds touching spin `i` by `r : ℝ`. -/
noncomputable def skRowScaledMatrix {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (w : SKBond N → ℝ) : Fin N → Fin N → ℝ :=
  skSymMatrix fun e ↦ skRowScale i s r e * w e

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skRowScaledMatrix`. -/
theorem skRowScaledMatrix_def {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (w : SKBond N → ℝ) :
    skRowScaledMatrix i s r w = skSymMatrix fun e ↦ skRowScale i s r e * w e := rfl

/-- Rescaled variance profile corresponding to multiplying row `i` couplings by `r`. -/
def skRowMulScale {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ) (e : SKBond N) : ℝ :=
  if e.1.1 = i ∨ e.1.2 = i then r ^ 2 * s e else s e

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skRowMulScale`. -/
theorem skRowMulScale_def {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ) (e : SKBond N) :
    skRowMulScale i s r e = if e.1.1 = i ∨ e.1.2 = i then r ^ 2 * s e else s e := rfl

/-- At `r = 0`, `skRowScaledMatrix i s 0 w` decouples spin `i` via `skZeroRow`. -/
@[simp]
theorem skRowScaledMatrix_zero {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (w : SKBond N → ℝ) :
    skRowScaledMatrix i s 0 w = skZeroRow (skScaledMatrix s w) i := by
  ext a b
  rw [skRowScaledMatrix_def, skZeroRow_def, skScaledMatrix_def]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [skSymMatrix_lt _ hab, skSymMatrix_lt _ hab, skRowScale_def]
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
  · simp
  · rw [skSymMatrix_gt _ hba, skSymMatrix_gt _ hba, skRowScale_def]
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]

/-- At `r = 1`, `skRowScaledMatrix i s 1 w` recovers `skScaledMatrix s w`. -/
@[simp]
theorem skRowScaledMatrix_one {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (w : SKBond N → ℝ) :
    skRowScaledMatrix i s 1 w = skScaledMatrix s w := by
  rw [skRowScaledMatrix_def, skScaledMatrix_def]
  congr 1; funext e
  rw [skRowScale_def]; split_ifs <;> simp

/-- For `0 ≤ r`, `skRowScaledMatrix i s r w` equals
`skScaledMatrix (skRowMulScale i s r) w`. -/
theorem skRowScaledMatrix_eq_skScaledMatrix {N : ℕ} (i : Fin N) (s : SKBond N → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (w : SKBond N → ℝ) :
    skRowScaledMatrix i s r w = skScaledMatrix (skRowMulScale i s r) w := by
  rw [skRowScaledMatrix_def, skScaledMatrix_def]
  congr 1; funext e
  rw [skRowScale_def, skRowMulScale_def]
  split_ifs with h
  · rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  · rfl

/-- Row rescaling by `r ∈ [0, 1]` preserves entrywise bounds `s e ∈ [0, t]`. -/
theorem skRowMulScale_mem_Icc {N : ℕ} (i : Fin N) {s : SKBond N → ℝ} {t : ℝ}
    (hs : ∀ e, s e ∈ Set.Icc (0 : ℝ) t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (e : SKBond N) :
    skRowMulScale i s r e ∈ Set.Icc (0 : ℝ) t := by
  rw [skRowMulScale_def]
  split_ifs
  · have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    exact ⟨mul_nonneg (sq_nonneg r) (hs e).1,
      (mul_le_of_le_one_left (hs e).1 hr2).trans (hs e).2⟩
  · exact hs e

/-- `skRowScaledMatrix i s r w` is symmetric. -/
theorem skRowScaledMatrix_symm {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (w : SKBond N → ℝ) (a b : Fin N) :
    skRowScaledMatrix i s r w b a = skRowScaledMatrix i s r w a b :=
  skSymMatrix_symm _ a b

/-- Diagonal entries of `skRowScaledMatrix i s r w` vanish. -/
@[simp]
theorem skRowScaledMatrix_diag {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (w : SKBond N → ℝ) (a : Fin N) :
    skRowScaledMatrix i s r w a a = 0 :=
  skSymMatrix_self _ a

/-- `skRowScaledMatrix i s r` is continuous in `w` for fixed `r`. -/
theorem continuous_skRowScaledMatrix {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ) :
    Continuous (skRowScaledMatrix i s r) :=
  (continuous_skSymMatrix N).comp
    (continuous_pi fun e ↦ continuous_const.mul (continuous_apply e))

/-- Elementary symmetric basis matrix for a single bond `e : SKBond N`. -/
def skBasisSym {N : ℕ} (e : SKBond N) : Fin N → Fin N → ℝ :=
  skSymMatrix (Pi.single e 1)

/-- Updating bond `e` of `skSymMatrix u` by `δ` adds `δ • skBasisSym e`. -/
theorem skBondUpdate_skSymMatrix_eq_add_smul {N : ℕ} (u : SKBond N → ℝ) (e : SKBond N)
    (δ : ℝ) :
    skBondUpdate (skSymMatrix u) e.1.1 e.1.2 (u e + δ) = skSymMatrix u + δ • skBasisSym e := by
  have hupd : Function.update u e (u e + δ) = u + δ • Pi.single e 1 := by
    ext e'; by_cases he : e' = e <;> simp [he]
  rw [← skSymMatrix_update u e (u e + δ), hupd]
  ext a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, skSymMatrix_lt _ hab, skBasisSym]
  · simp [skBasisSym]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, skSymMatrix_gt _ hba, skBasisSym]

private lemma skRowScaledMatrix_line_decomp {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (w : SKBond N → ℝ) :
    skRowScaledMatrix i s r w =
      skZeroRow (skScaledMatrix s w) i +
        r • ∑ e : SKBond N,
          ((if e.1.1 = i ∨ e.1.2 = i then √(s e / N) * w e else 0) • skBasisSym e) := by
  classical
  ext a b
  have hsum_apply (c : SKBond N → ℝ) (x y : Fin N) :
      (∑ e : SKBond N, c e • skBasisSym e) x y = skSymMatrix c x y := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, skBasisSym]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [skSymMatrix_lt _ hxy]
      refine (Finset.sum_eq_single (⟨(x, y), hxy⟩ : SKBond N) ?_ ?_).trans ?_
      · intro e _ he
        rw [skSymMatrix_lt _ hxy, Pi.single_eq_of_ne (Ne.symm he), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [skSymMatrix_lt _ hxy, Pi.single_eq_same, mul_one]
    · simp
    · rw [skSymMatrix_gt _ hyx]
      refine (Finset.sum_eq_single (⟨(y, x), hyx⟩ : SKBond N) ?_ ?_).trans ?_
      · intro e _ he
        rw [skSymMatrix_gt _ hyx, Pi.single_eq_of_ne (Ne.symm he), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [skSymMatrix_gt _ hyx, Pi.single_eq_same, mul_one]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum_apply]
  rw [skRowScaledMatrix_def, skZeroRow_def, skScaledMatrix_def]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [skSymMatrix_lt _ hab, skSymMatrix_lt _ hab, skSymMatrix_lt _ hab, skRowScale_def]
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb] <;> ring
  · simp
  · rw [skSymMatrix_gt _ hba, skSymMatrix_gt _ hba, skSymMatrix_gt _ hba, skRowScale_def]
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb] <;> ring

private lemma skRowScaledMatrix_update_decomp {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (w : SKBond N → ℝ) (e : SKBond N) (y : ℝ) :
    skRowScaledMatrix i s r (Function.update w e y) =
      skRowScaledMatrix i s r w + (skRowScale i s r e * (y - w e)) • skBasisSym e := by
  have h1 := skBondUpdate_skSymMatrix_eq_add_smul (fun e' ↦ skRowScale i s r e' * w e') e
    (skRowScale i s r e * (y - w e))
  have hmul : skRowScale i s r e * w e + skRowScale i s r e * (y - w e) =
      skRowScale i s r e * y := by ring
  rw [hmul, ← skSymMatrix_update (fun e' ↦ skRowScale i s r e' * w e') e (skRowScale i s r e * y)]
    at h1
  have hfn : Function.update (fun e' ↦ skRowScale i s r e' * w e') e (skRowScale i s r e * y) =
      fun e' ↦ skRowScale i s r e' * Function.update w e y e' := by
    ext e'; by_cases he : e' = e <;> simp [he]
  rw [hfn] at h1
  simpa only [skRowScaledMatrix_def] using h1

private lemma deriv_deriv_bondUpdate_eq_fderiv_fderiv {N : ℕ} {Φ : (Fin N → Fin N → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (u : SKBond N → ℝ) {i k : Fin N} (hik : k ≠ i) :
    deriv (deriv (fun y ↦ Φ (skBondUpdate (skSymMatrix u) i k y))) (skSymMatrix u i k) =
      fderiv ℝ (fderiv ℝ Φ) (skSymMatrix u)
        (skBasisSym (skBondOfNe hik)) (skBasisSym (skBondOfNe hik)) := by
  let e := skBondOfNe hik
  have hline (y : ℝ) : skBondUpdate (skSymMatrix u) i k y =
      (skSymMatrix u - u e • skBasisSym e) + y • skBasisSym e := by
    have hupd := skBondUpdate_skSymMatrix_eq_add_smul u e (y - u e)
    rw [skBondUpdate_skBondOfNe] at hupd
    have hadd : u e + (y - u e) = y := by ring
    rw [hadd] at hupd
    rw [hupd, sub_smul]
    abel
  simp_rw [hline, skSymMatrix_skBondOfNe u hik]
  have hcancel : (skSymMatrix u - u e • skBasisSym e) + u e • skBasisSym e = skSymMatrix u :=
    sub_add_cancel _ _
  have hΦ_at : ContDiffAt ℝ 2 Φ ((skSymMatrix u - u e • skBasisSym e) + u e • skBasisSym e) := by
    rw [hcancel]; exact hΦ.contDiffAt
  have key := hΦ_at.deriv_deriv_comp_add_smul
  rwa [hcancel] at key

/-- **Row-wise Gaussian interpolation derivative identity** (Gaussian row-wise scaling
replacement for Itô's lemma on row `i`): for any `C²` observable `Φ` with polynomially bounded
`Φ`, `DΦ`, and `D²Φ`, and any nonnegative bond scales `s`,
$$\frac{d}{dr} \mathbb{E}\bigl[\Phi(g_i(r))\bigr] = r \sum_{k \neq i} \frac{s_{ik}}{N}
\mathbb{E}\bigl[\partial_{ik}^2 \Phi(g_i(r))\bigr].$$ -/
theorem integral_skRowScaledMatrix_hasDerivAt {N : ℕ} (i : Fin N) {s : SKBond N → ℝ}
    (hs : ∀ e, 0 ≤ s e) {Φ : (Fin N → Fin N → ℝ) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hpoly : ∃ K : ℝ, ∃ m : ℕ, 0 ≤ K ∧
      ∀ g : Fin N → Fin N → ℝ,
        |Φ g| ≤ K * (1 + ‖g‖) ^ m ∧
        ‖fderiv ℝ Φ g‖ ≤ K * (1 + ‖g‖) ^ m ∧
        ‖fderiv ℝ (fderiv ℝ Φ) g‖ ≤ K * (1 + ‖g‖) ^ m)
    (r : ℝ) :
    HasDerivAt (fun r' ↦ ∫ w, Φ (skRowScaledMatrix i s r' w) ∂skStdMeasure N)
      (r * ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
        ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
          (skRowScaledMatrix i s r w i k) ∂skStdMeasure N) r := by
  classical
  rcases hpoly with ⟨K, m, hK, hbd⟩
  let v₀ : (SKBond N → ℝ) → Fin N → Fin N → ℝ := fun w ↦
    ∑ e : SKBond N, (if e.1.1 = i ∨ e.1.2 = i then √(s e / N) * w e else 0) • skBasisSym e
  let M_s : ℝ := ∑ e : SKBond N, √(s e / N)
  have hMs_nonneg : 0 ≤ M_s := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hsqrt_le (e : SKBond N) : √(s e / N) ≤ M_s :=
    Finset.single_le_sum (f := fun e' ↦ √(s e' / N))
      (fun e' _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ e)
  have hv₀_cont : Continuous v₀ :=
    continuous_finsetSum _ fun e _ ↦ by
      by_cases h : e.1.1 = i ∨ e.1.2 = i <;> simp only [h, ↓reduceIte] <;> fun_prop
  have hv₀_norm (w : SKBond N → ℝ) : ‖v₀ w‖ ≤ M_s * ‖w‖ := by
    have hcoeff (e : SKBond N) :
        |if e.1.1 = i ∨ e.1.2 = i then √(s e / N) * w e else 0| ≤ M_s * ‖w‖ := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul (hsqrt_le e) (norm_le_pi_norm w e) (abs_nonneg _) hMs_nonneg
      · simpa using mul_nonneg hMs_nonneg (norm_nonneg w)
    have hsym_eq : v₀ w = skSymMatrix fun e ↦
        if e.1.1 = i ∨ e.1.2 = i then √(s e / N) * w e else 0 := by
      have hg := skRowScaledMatrix_line_decomp i s 1 w
      have h0 := skRowScaledMatrix_line_decomp i s 0 w
      simp only [zero_smul, add_zero] at h0
      have hsub : skRowScaledMatrix i s 1 w - skRowScaledMatrix i s 0 w = v₀ w := by
        rw [hg, h0]; simp [v₀]
      rw [← hsub, h0, skRowScaledMatrix_one]
      ext a b
      simp only [Pi.sub_apply, skScaledMatrix_def, skZeroRow_def]
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [skSymMatrix_lt _ hab, skSymMatrix_lt _ hab]
        by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
      · simp
      · rw [skSymMatrix_gt _ hba, skSymMatrix_gt _ hba]
        by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
    rw [hsym_eq]
    refine (norm_skSymMatrix_le _).trans ?_
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hMs_nonneg (norm_nonneg w))).2 fun e ↦ hcoeff e
  have hnorm_r' {r' : ℝ} (hr' : r' ∈ Metric.ball r 1) (w : SKBond N → ℝ) :
      ‖skRowScaledMatrix i s r' w‖ ≤ (|r| + 2) * M_s * ‖w‖ := by
    have hr'_abs : |r'| ≤ |r| + 2 := by
      have h := Metric.mem_ball.mp hr'
      rw [Real.dist_eq] at h
      linarith [abs_sub_abs_le_abs_sub r' r]
    refine (norm_skSymMatrix_le _).trans ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hMs_nonneg)
      (norm_nonneg w))).2 fun e ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hrs : |skRowScale i s r' e| ≤ (|r| + 2) * M_s := by
      rw [skRowScale_def]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul hr'_abs (hsqrt_le e) (Real.sqrt_nonneg _) (by positivity)
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        calc
          √(s e / N) ≤ M_s := hsqrt_le e
          _ = 1 * M_s := (one_mul _).symm
          _ ≤ (|r| + 2) * M_s := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg r]) hMs_nonneg
    exact mul_le_mul hrs (norm_le_pi_norm w e) (abs_nonneg _) (by positivity)
  have hdiff_r' (w : SKBond N → ℝ) (r' : ℝ) :
      HasDerivAt (fun r'' ↦ Φ (skRowScaledMatrix i s r'' w))
        (fderiv ℝ Φ (skRowScaledMatrix i s r' w) (v₀ w)) r' := by
    have hline (r'' : ℝ) : skRowScaledMatrix i s r'' w =
        skZeroRow (skScaledMatrix s w) i + r'' • v₀ w :=
      skRowScaledMatrix_line_decomp i s r'' w
    simp_rw [hline]
    have hΦ_diff := (hΦ.differentiable two_ne_zero (skZeroRow (skScaledMatrix s w) i +
      r' • v₀ w)).hasFDerivAt
    have hline_deriv : HasDerivAt (fun r'' ↦ skZeroRow (skScaledMatrix s w) i + r'' • v₀ w)
        (v₀ w) r' := by
      simpa using ((hasDerivAt_id r').smul_const (v₀ w)).const_add
        (skZeroRow (skScaledMatrix s w) i)
    exact hΦ_diff.comp_hasDerivAt r' hline_deriv
  let C_s : ℝ := (|r| + 2) * M_s
  have hCs_nonneg : 0 ≤ C_s := mul_nonneg (by positivity) hMs_nonneg
  let bound : (SKBond N → ℝ) → ℝ := fun w ↦
    K * (1 + C_s) ^ m * (1 + M_s) * (1 + ‖w‖) ^ (m + 1)
  have hbound_int : Integrable bound (skStdMeasure N) :=
    integrable_of_abs_le_const_add_norm_pow
      ((continuous_const.mul ((continuous_const.add continuous_norm).pow
        (m + 1))).measurable.aestronglyMeasurable)
      (K * (1 + C_s) ^ m * (1 + M_s)) (m + 1) fun w ↦ by
        rw [abs_of_nonneg (by positivity)]
  have hF0_int : Integrable (fun w ↦ Φ (skRowScaledMatrix i s r w)) (skStdMeasure N) :=
    integrable_of_abs_le_const_add_norm_pow
      ((hΦ.continuous.comp (continuous_skRowScaledMatrix i s r)).measurable.aestronglyMeasurable)
      (K * (1 + C_s) ^ m) m fun w ↦ by
        have hr_in : r ∈ Metric.ball r 1 := Metric.mem_ball_self zero_lt_one
        have h1 : 1 + ‖skRowScaledMatrix i s r w‖ ≤ (1 + C_s) * (1 + ‖w‖) := by
          have := hnorm_r' hr_in w
          nlinarith [norm_nonneg w]
        refine (hbd _).1.trans ?_
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) hK
  have hF'_meas : AEStronglyMeasurable (fun w ↦ fderiv ℝ Φ (skRowScaledMatrix i s r w) (v₀ w))
      (skStdMeasure N) :=
    (((hΦ.continuous_fderiv two_ne_zero).comp (continuous_skRowScaledMatrix i s r)).clm_apply
      hv₀_cont).measurable.aestronglyMeasurable
  have hF_meas : ∀ᶠ r' in nhds r,
      AEStronglyMeasurable (fun w ↦ Φ (skRowScaledMatrix i s r' w)) (skStdMeasure N) :=
    Filter.Eventually.of_forall fun r' ↦
      (hΦ.continuous.comp (continuous_skRowScaledMatrix i s r')).measurable.aestronglyMeasurable
  have hdom : ∀ᵐ w ∂skStdMeasure N, ∀ r' ∈ Metric.ball r 1,
      ‖fderiv ℝ Φ (skRowScaledMatrix i s r' w) (v₀ w)‖ ≤ bound w :=
    Filter.Eventually.of_forall fun w r' hr' ↦ by
      have h1 : 1 + ‖skRowScaledMatrix i s r' w‖ ≤ (1 + C_s) * (1 + ‖w‖) := by
        have := hnorm_r' hr' w
        nlinarith [norm_nonneg w]
      have h2 : ‖v₀ w‖ ≤ (1 + M_s) * (1 + ‖w‖) := by
        have := hv₀_norm w
        nlinarith [norm_nonneg w]
      calc
        ‖fderiv ℝ Φ (skRowScaledMatrix i s r' w) (v₀ w)‖
            ≤ ‖fderiv ℝ Φ (skRowScaledMatrix i s r' w)‖ * ‖v₀ w‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * (1 + ‖skRowScaledMatrix i s r' w‖) ^ m) * ((1 + M_s) * (1 + ‖w‖)) :=
              mul_le_mul (hbd _).2.1 h2 (norm_nonneg _) (by positivity)
        _ ≤ (K * ((1 + C_s) * (1 + ‖w‖)) ^ m) * ((1 + M_s) * (1 + ‖w‖)) := by
              gcongr
        _ = bound w := by
              simp only [bound, mul_pow, pow_succ]; ring
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r one_pos) hF_meas hF0_int hF'_meas hdom hbound_int
    (Filter.Eventually.of_forall fun w r' _ ↦ hdiff_r' w r')).2
  -- Expand `∫ w, fderiv ℝ Φ (skRowScaledMatrix i s r w) (v₀ w)` and apply IBP coordinatewise.
  have hsummand_int (e : SKBond N) :
      Integrable (fun w ↦ w e * fderiv ℝ Φ (skRowScaledMatrix i s r w) (skBasisSym e))
        (skStdMeasure N) :=
    integrable_of_abs_le_const_add_norm_pow
      (((continuous_apply e).mul (((hΦ.continuous_fderiv two_ne_zero).comp
        (continuous_skRowScaledMatrix i s r)).clm_apply
        continuous_const)).measurable.aestronglyMeasurable)
      (K * (1 + C_s) ^ m * ‖skBasisSym e‖) (m + 1) fun w ↦ by
        have h1 : 1 + ‖skRowScaledMatrix i s r w‖ ≤ (1 + C_s) * (1 + ‖w‖) := by
          have := hnorm_r' (Metric.mem_ball_self zero_lt_one) w
          nlinarith [norm_nonneg w]
        have hw_e : |w e| ≤ 1 + ‖w‖ := by
          have := norm_le_pi_norm w e
          rw [Real.norm_eq_abs] at this
          linarith
        have hDf_bd : |fderiv ℝ Φ (skRowScaledMatrix i s r w) (skBasisSym e)| ≤
            ‖fderiv ℝ Φ (skRowScaledMatrix i s r w)‖ * ‖skBasisSym e‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousLinearMap.le_opNorm (fderiv ℝ Φ (skRowScaledMatrix i s r w)) (skBasisSym e)
        rw [abs_mul]
        calc
          |w e| * |fderiv ℝ Φ (skRowScaledMatrix i s r w) (skBasisSym e)|
              ≤ (1 + ‖w‖) * (‖fderiv ℝ Φ (skRowScaledMatrix i s r w)‖ * ‖skBasisSym e‖) :=
                mul_le_mul hw_e hDf_bd (abs_nonneg _) (by positivity)
          _ ≤ (1 + ‖w‖) * (K * ((1 + C_s) * (1 + ‖w‖)) ^ m * ‖skBasisSym e‖) := by
                gcongr
                refine (hbd _).2.1.trans ?_
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) hK
          _ = K * (1 + C_s) ^ m * ‖skBasisSym e‖ * (1 + ‖w‖) ^ (m + 1) := by
                rw [mul_pow, pow_succ]; ring
  have hpt (e : SKBond N) (w : SKBond N → ℝ) (y : ℝ) :
      HasDerivAt (fun y' ↦
          fderiv ℝ Φ (skRowScaledMatrix i s r (Function.update w e y')) (skBasisSym e))
        (skRowScale i s r e *
          fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r (Function.update w e y))
          (skBasisSym e) (skBasisSym e)) y := by
    have hupd (y' : ℝ) :
        skRowScaledMatrix i s r (Function.update w e y') =
          skRowScaledMatrix i s r w + (skRowScale i s r e * (y' - w e)) • skBasisSym e :=
      skRowScaledMatrix_update_decomp i s r w e y'
    have hDf : HasFDerivAt (fun g ↦ fderiv ℝ Φ g (skBasisSym e))
        ((fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r (Function.update w e y))).flip
          (skBasisSym e))
        (skRowScaledMatrix i s r (Function.update w e y)) :=
      (hΦ.contDiffAt).hasFDerivAt_fderiv_apply le_rfl (skBasisSym e)
    have hline : HasDerivAt
        (fun y' : ℝ ↦ skRowScaledMatrix i s r (Function.update w e y'))
        (skRowScale i s r e • skBasisSym e) y := by
      simp_rw [hupd]
      have hd0 : HasDerivAt (fun y' : ℝ ↦ skRowScale i s r e * (y' - w e))
          (skRowScale i s r e) y := by
        simpa using ((hasDerivAt_id y).sub_const (w e)).const_mul (skRowScale i s r e)
      exact (hd0.smul_const (skBasisSym e)).const_add (skRowScaledMatrix i s r w)
    exact (hDf.comp_hasDerivAt y hline).congr_deriv (by
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.flip_apply, smul_eq_mul])
  have hderiv_update_int (e : SKBond N) :
      Integrable (fun w ↦ deriv (fun y ↦
        fderiv ℝ Φ (skRowScaledMatrix i s r (Function.update w e y)) (skBasisSym e)) (w e))
        (skStdMeasure N) := by
    have heq (w : SKBond N → ℝ) :
        deriv (fun y' ↦
          fderiv ℝ Φ (skRowScaledMatrix i s r (Function.update w e y')) (skBasisSym e)) (w e) =
        skRowScale i s r e * fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r w)
          (skBasisSym e) (skBasisSym e) := by
      have h0 := (hpt e w (w e)).deriv
      simpa [Function.update_eq_self] using h0
    simp_rw [heq]
    have hD2_cont : Continuous (fun g ↦ fderiv ℝ (fderiv ℝ Φ) g) :=
      (hΦ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    exact integrable_of_abs_le_const_add_norm_pow
      ((continuous_const.mul (((hD2_cont.comp (continuous_skRowScaledMatrix i s r)).clm_apply
        continuous_const).clm_apply continuous_const)).measurable.aestronglyMeasurable)
      (|skRowScale i s r e| * K * (1 + C_s) ^ m * ‖skBasisSym e‖ * ‖skBasisSym e‖) m fun w ↦ by
        have h1 : 1 + ‖skRowScaledMatrix i s r w‖ ≤ (1 + C_s) * (1 + ‖w‖) := by
          have := hnorm_r' (Metric.mem_ball_self zero_lt_one) w
          nlinarith [norm_nonneg w]
        have hD2_bd :
            |fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r w) (skBasisSym e) (skBasisSym e)| ≤
              ‖fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r w)‖ *
                ‖skBasisSym e‖ * ‖skBasisSym e‖ := by
          simpa [Real.norm_eq_abs, mul_assoc] using ContinuousLinearMap.le_opNorm₂
            (fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r w)) (skBasisSym e) (skBasisSym e)
        rw [abs_mul]
        calc
          |skRowScale i s r e| *
              |fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r w) (skBasisSym e) (skBasisSym e)|
              ≤ |skRowScale i s r e| *
                  (‖fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r w)‖ *
                    ‖skBasisSym e‖ * ‖skBasisSym e‖) :=
                  mul_le_mul_of_nonneg_left hD2_bd (abs_nonneg _)
          _ ≤ |skRowScale i s r e| *
                (K * ((1 + C_s) * (1 + ‖w‖)) ^ m * ‖skBasisSym e‖ * ‖skBasisSym e‖) := by
                  gcongr
                  refine (hbd _).2.2.trans ?_
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) hK
          _ = |skRowScale i s r e| * K * (1 + C_s) ^ m * ‖skBasisSym e‖ * ‖skBasisSym e‖ *
                (1 + ‖w‖) ^ m := by
                  rw [mul_pow]; ring
  have hexpand :
      ∫ w, fderiv ℝ Φ (skRowScaledMatrix i s r w) (v₀ w) ∂skStdMeasure N =
        r * ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
          ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
            (skRowScaledMatrix i s r w i k) ∂skStdMeasure N := by
    have hlin (w : SKBond N → ℝ) :
        fderiv ℝ Φ (skRowScaledMatrix i s r w) (v₀ w) =
          ∑ e : SKBond N,
            (if e.1.1 = i ∨ e.1.2 = i
             then √(s e / N) * (w e * fderiv ℝ Φ (skRowScaledMatrix i s r w) (skBasisSym e))
             else 0) := by
      simp only [v₀, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hlin]
    rw [integral_finsetSum _ fun e _ ↦ by
      split_ifs
      · exact (hsummand_int e).const_mul _
      · exact integrable_zero _ _ _]
    have hibp_term (e : SKBond N) (he : e.1.1 = i ∨ e.1.2 = i) :
        ∫ w, √(s e / N) * (w e * fderiv ℝ Φ (skRowScaledMatrix i s r w) (skBasisSym e))
          ∂skStdMeasure N =
          r * ((s e / N) * ∫ w,
            fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r w) (skBasisSym e) (skBasisSym e)
            ∂skStdMeasure N) := by
      have hdiff_w (w : SKBond N → ℝ) : Differentiable ℝ
          (fun y ↦
            fderiv ℝ Φ (skRowScaledMatrix i s r (Function.update w e y)) (skBasisSym e)) :=
        fun y ↦ (hpt e w y).differentiableAt
      have heq_deriv (w : SKBond N → ℝ) :
          deriv (fun y ↦
            fderiv ℝ Φ (skRowScaledMatrix i s r (Function.update w e y)) (skBasisSym e)) (w e) =
            (r * √(s e / N)) * fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r w)
              (skBasisSym e) (skBasisSym e) := by
        have h0 := (hpt e w (w e)).deriv
        simp only [Function.update_eq_self] at h0
        rw [h0, skRowScale_def]
        simp only [he, ↓reduceIte]
      rw [integral_const_mul,
        integral_eval_mul_eq_integral_deriv_update_skStdMeasure e hdiff_w
          (hsummand_int e) (hderiv_update_int e)]
      simp_rw [heq_deriv, integral_const_mul]
      have hsq : √(s e / N) * (r * √(s e / N)) = r * (s e / N) := by
        rw [mul_left_comm, Real.mul_self_sqrt (div_nonneg (hs e) (Nat.cast_nonneg N))]
      rw [← mul_assoc, hsq, mul_assoc]
    have hsum_step :
        (∑ e : SKBond N,
          ∫ w, (if e.1.1 = i ∨ e.1.2 = i
            then √(s e / N) * (w e * fderiv ℝ Φ (skRowScaledMatrix i s r w) (skBasisSym e))
            else 0) ∂skStdMeasure N) =
        r * ∑ e : SKBond N,
          if e.1.1 = i ∨ e.1.2 = i
          then (s e / N) * ∫ w,
            fderiv ℝ (fderiv ℝ Φ) (skRowScaledMatrix i s r w) (skBasisSym e) (skBasisSym e)
            ∂skStdMeasure N
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.1.1 = i ∨ e.1.2 = i
      · simp only [he, ↓reduceIte]
        exact hibp_term e he
      · simp [he]
    rw [hsum_step]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun e he ↦ if e.1.1 = i then e.1.2 else e.1.1)
      (fun k hk ↦ skBondOfNe (Finset.ne_of_mem_erase hk))
      ?_ ?_ ?_ ?_ ?_
    · intro e he
      have htouch : e.1.1 = i ∨ e.1.2 = i := (Finset.mem_filter.mp he).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      split_ifs with h1
      · rw [← h1]; exact e.2.ne'
      · exact (htouch.resolve_left h1 |> fun h2 ↦ (h2 ▸ e.2.ne))
    · intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        skBondOfNe_touches (Finset.ne_of_mem_erase hk)⟩
    · intro e he
      have htouch : e.1.1 = i ∨ e.1.2 = i := (Finset.mem_filter.mp he).2
      split_ifs with h1
      · have hlt : i < e.1.2 := h1 ▸ e.2
        simp only [skBondOfNe_def, hlt, ↓reduceDIte]
        exact Subtype.ext (Prod.ext h1.symm rfl)
      · have h2 : e.1.2 = i := htouch.resolve_left h1
        have hnlt : ¬(i < e.1.1) := h2 ▸ e.2.asymm
        simp only [skBondOfNe_def, hnlt, ↓reduceDIte]
        exact Subtype.ext (Prod.ext rfl h2.symm)
    · intro k hk
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rw [skBondOfNe_def]
      by_cases hik : i < k
      · simp [hik]
      · simp [hik, hki]
    · intro e he
      have htouch : e.1.1 = i ∨ e.1.2 = i := (Finset.mem_filter.mp he).2
      set k : Fin N := if e.1.1 = i then e.1.2 else e.1.1
      have hki : k ≠ i := by
        dsimp only [k]; split_ifs with h1
        · exact (h1 ▸ e.2.ne')
        · exact ((htouch.resolve_left h1) ▸ e.2.ne)
      have he_eq : skBondOfNe hki = e := by
        dsimp only [k]; split_ifs with h1
        · have hlt : i < e.1.2 := h1 ▸ e.2
          simp only [skBondOfNe_def, hlt, ↓reduceDIte]
          exact Subtype.ext (Prod.ext h1.symm rfl)
        · have h2 := htouch.resolve_left h1
          have hnlt : ¬(i < e.1.1) := h2 ▸ e.2.asymm
          simp only [skBondOfNe_def, hnlt, ↓reduceDIte]
          exact Subtype.ext (Prod.ext rfl h2.symm)
      rw [← he_eq, skSymMatrix_skBondOfNe s hki]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only
      rw [skRowScaledMatrix_def]
      exact (deriv_deriv_bondUpdate_eq_fderiv_fderiv hΦ _ hki).symm
  rwa [hexpand] at hderiv_int

end RowInterpolation

section GronwallAndGaussianLinearCombinations

/-- Gronwall's inequality in quadratic-time parametrization on `[0, 1]`: if
`φ' r ≤ 2 * r * (α * φ r + β)` on `[0, 1]` with `α > 0`, then
$\varphi(1) \le e^\alpha \varphi(0) + (e^\alpha - 1) \frac{\beta}{\alpha}$. -/
theorem gronwall_sq_Icc_zero_one {φ φ' : ℝ → ℝ} {α β : ℝ} (hα : 0 < α)
    (hderiv : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' r) r)
    (hbd : ∀ r ∈ Set.Icc (0 : ℝ) 1, φ' r ≤ 2 * r * (α * φ r + β)) :
    φ 1 ≤ Real.exp α * φ 0 + (Real.exp α - 1) * (β / α) := by
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (-α * r ^ 2) * (φ r + β / α)
  have hψ_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ (Real.exp (-α * r ^ 2) * (φ' r - 2 * r * (α * φ r + β))) r := fun r hr ↦ by
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x ^ 2))
        (Real.exp (-α * r ^ 2) * (-α * (2 * r))) r := by
      have hp : HasDerivAt (fun x : ℝ ↦ -α * x ^ 2) (-α * (2 * r)) r := by
        simpa using (((hasDerivAt_id r).pow 2).const_mul (-α))
      exact hp.exp
    have hadd_d : HasDerivAt (fun x : ℝ ↦ φ x + β / α) (φ' r) r := (hderiv r hr).add_const _
    convert hexp_d.mul hadd_d using 1
    field_simp [hα.ne']; ring
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := fun r hr ↦
    (hψ_deriv r hr).continuousAt.continuousWithinAt
  have hψ_diff : DifferentiableOn ℝ ψ (Set.Ioo 0 1) := fun r hr ↦
    (hψ_deriv r (Set.Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
  have hψ_nonpos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv ψ r ≤ 0 := fun r hr ↦ by
    have hrIcc := Set.Ioo_subset_Icc_self hr
    rw [(hψ_deriv r hrIcc).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hbd r hrIcc))
  have hψ_diff' : DifferentiableOn ℝ ψ (interior (Set.Icc (0 : ℝ) 1)) := by rwa [interior_Icc]
  have hψ_nonpos' : ∀ r ∈ interior (Set.Icc (0 : ℝ) 1), deriv ψ r ≤ 0 := fun r hr ↦
    hψ_nonpos r (by rwa [interior_Icc] at hr)
  have hanti : ψ 1 ≤ ψ 0 :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hψ_cont hψ_diff' hψ_nonpos'
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [ψ, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, Real.exp_zero] at hanti
  have hexp_mul := mul_le_mul_of_nonneg_left hanti (Real.exp_pos α).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hexp_mul
  linarith

/-- Rotational invariance of finite standard Gaussian linear combinations on `Fin n → ℝ`:
$$\mathbb{E}\Bigl[\psi\Bigl(\sum_{k=0}^{n-1} c_k w_k\Bigr)\Bigr] =
\mathbb{E}\Bigl[\psi\Bigl(\sqrt{\sum_{k=0}^{n-1} c_k^2}\, Z\Bigr)\Bigr]$$
for every bounded measurable `ψ : ℝ → ℝ` (requiring no division by the variance). -/
theorem integral_pi_fin_sum_comp_eq_sqrt (n : ℕ) (c : Fin n → ℝ)
    {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψb : ∃ M : ℝ, ∀ x, |ψ x| ≤ M) :
    ∫ w : Fin n → ℝ, ψ (∑ k, c k * w k) ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) =
      ∫ z : ℝ, ψ (√(∑ k, c k ^ 2) * z) ∂gaussianReal 0 1 := by
  rcases hψb with ⟨M, hM⟩
  induction n generalizing ψ with
  | zero =>
    simp [measureReal_def]
  | succ n ih =>
    let γ : Measure ℝ := gaussianReal 0 1
    let S : ℝ := ∑ k : Fin n, c k.succ ^ 2
    let R : ℝ := √(c 0 ^ 2 + S)
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hsum_sq : (∑ k : Fin (n + 1), c k ^ 2) = c 0 ^ 2 + S := Fin.sum_univ_succ _
    have hF_meas : Measurable fun w : Fin (n + 1) → ℝ ↦ ψ (∑ k, c k * w k) :=
      hψm.comp (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k))
    have hF_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        ψ (∑ k : Fin (n + 1), c k * (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) k))
        (γ.prod (Measure.pi fun _ : Fin n ↦ γ)) := by
      change Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          (fun w : Fin (n + 1) → ℝ ↦ ψ (∑ k, c k * w k)) (Fin.cons p.1 p.2))
        (γ.prod (Measure.pi fun _ : Fin n ↦ γ))
      exact Measure.integrable_comp_finCons_of_abs_le γ hF_meas (fun w ↦ hM _)
    rw [Measure.integral_pi_fin_succ_eq_integral_integral_finCons γ _ hF_int]
    have hcons_eq (w : Fin n → ℝ) (a : ℝ) :
        (∑ k : Fin (n + 1), c k * (Fin.cons a w : Fin (n + 1) → ℝ) k) =
          c 0 * a + ∑ k : Fin n, c k.succ * w k := by
      rw [Fin.sum_univ_succ]; simp
    simp_rw [hcons_eq]
    have hswap :
        (∫ w : Fin n → ℝ, ∫ a : ℝ, ψ (c 0 * a + ∑ k : Fin n, c k.succ * w k) ∂γ
          ∂Measure.pi (fun _ : Fin n ↦ γ)) =
        ∫ a : ℝ, ∫ w : Fin n → ℝ, ψ (c 0 * a + ∑ k : Fin n, c k.succ * w k)
          ∂Measure.pi (fun _ : Fin n ↦ γ) ∂γ := by
      refine integral_integral_swap ?_
      refine (integrable_const M).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · exact (hψm.comp ((measurable_const.mul measurable_snd).add (Finset.measurable_sum _
          fun k _ ↦ measurable_const.mul
            ((measurable_pi_apply k).comp measurable_fst)))).aestronglyMeasurable
      · dsimp only [Function.uncurry]; simpa using hM _
    rw [hswap]
    have hinner (a : ℝ) :
        (∫ w : Fin n → ℝ, ψ (c 0 * a + ∑ k : Fin n, c k.succ * w k)
          ∂Measure.pi (fun _ : Fin n ↦ γ)) =
        ∫ z : ℝ, ψ (c 0 * a + √S * z) ∂γ :=
      ih (fun k ↦ c k.succ) (ψ := fun y ↦ ψ (c 0 * a + y))
        (hψm.comp (measurable_const.add measurable_id)) fun y ↦ hM _
    simp_rw [hinner]
    have hprod_meas : Measurable fun p : ℝ × ℝ ↦ ψ (c 0 * p.1 + √S * p.2) :=
      hψm.comp ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ψ (c 0 * p.1 + √S * p.2)) (γ.prod γ) :=
      (integrable_const M).mono' hprod_meas.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by simpa using hM _)
    rw [← integral_prod _ hprod_int, hsum_sq]
    change ∫ p : ℝ × ℝ, ψ (c 0 * p.1 + √S * p.2) ∂(γ.prod γ) = ∫ z : ℝ, ψ (R * z) ∂γ
    rcases eq_or_ne R 0 with hR0 | hR0
    · have hcS0 : c 0 ^ 2 + S = 0 := by
        have hsq : R ^ 2 = c 0 ^ 2 + S := Real.sq_sqrt (by positivity)
        rw [hR0, zero_pow two_ne_zero] at hsq
        exact hsq.symm
      have hc0 : c 0 = 0 := by nlinarith
      have hS0 : S = 0 := by nlinarith
      simp only [hc0, hS0, Real.sqrt_zero, zero_mul, add_zero, hR0]
      simp [measureReal_def]
    · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) hR0.symm
      let α : ℝ := c 0 / R
      let β : ℝ := √S / R
      have hαβ : α ^ 2 + β ^ 2 = 1 := by
        have hsq : R ^ 2 = c 0 ^ 2 + S := Real.sq_sqrt (by positivity)
        have hSsq : √S ^ 2 = S := Real.sq_sqrt hS_nonneg
        rw [div_pow, div_pow, ← add_div, hSsq, ← hsq, div_self (pow_ne_zero 2 hRpos.ne')]
      have hlaw_lin := TauCeti.Probability.gaussianReal_map_linear_combination α β hαβ
      have hm_lin : Measurable fun p : ℝ × ℝ ↦ α * p.1 + β * p.2 :=
        (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
      have hlin_id (p : ℝ × ℝ) : R * (α * p.1 + β * p.2) = c 0 * p.1 + √S * p.2 := by
        dsimp only [α, β]; field_simp [hRpos.ne']
      calc
        ∫ p : ℝ × ℝ, ψ (c 0 * p.1 + √S * p.2) ∂(γ.prod γ)
            = ∫ p : ℝ × ℝ, ψ (R * (α * p.1 + β * p.2)) ∂(γ.prod γ) := by
                refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only; rw [hlin_id p]
        _ = ∫ z : ℝ, ψ (R * z) ∂((γ.prod γ).map (fun p : ℝ × ℝ ↦ α * p.1 + β * p.2)) :=
            (integral_map hm_lin.aemeasurable
              (hψm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).symm
        _ = ∫ z : ℝ, ψ (R * z) ∂γ := by rw [hlaw_lin]

/-- General finite-index version of `integral_pi_fin_sum_comp_eq_sqrt`. -/
theorem integral_fintype_sum_comp_eq_sqrt {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψb : ∃ M : ℝ, ∀ x, |ψ x| ≤ M) :
    ∫ w : ι → ℝ, ψ (∑ k, c k * w k) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      ∫ z : ℝ, ψ (√(∑ k, c k ^ 2) * z) ∂gaussianReal 0 1 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 1) e
  rw [← hmp.integral_comp']
  have heq : (fun w : Fin (Fintype.card ι) → ℝ ↦
      ψ (∑ k, c k * MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w k)) =
      fun w ↦ ψ (∑ j : Fin (Fintype.card ι), c (e j) * w j) := by
    ext w; congr 1
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [MeasurableEquiv.piCongrLeft_apply_apply]
  have hsq : ∑ k : ι, c k ^ 2 = ∑ j : Fin (Fintype.card ι), c (e j) ^ 2 :=
    (e.sum_comp fun k ↦ c k ^ 2).symm
  rw [heq, hsq]
  exact integral_pi_fin_sum_comp_eq_sqrt (Fintype.card ι) (fun j ↦ c (e j)) hψm hψb

/-- Splitting a finite product of standard Gaussian measures along a predicate `p : ι → Prop`. -/
theorem integral_pi_gaussian_split {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] {F : (ι → ℝ) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    ∫ w : ι → ℝ, F w ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      ∫ w₂ : ({i : ι // ¬ p i} → ℝ),
        ∫ w₁ : ({i : ι // p i} → ℝ),
          F (fun i ↦ if hi : p i then w₁ ⟨i, hi⟩ else w₂ ⟨i, hi⟩)
        ∂Measure.pi (fun _ : {i : ι // p i} ↦ gaussianReal 0 1)
      ∂Measure.pi (fun _ : {i : ι // ¬ p i} ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ gaussianReal 0 1) p
  have hsymm := hmp.symm
  have hint_prod :
      Integrable (fun q : ({i : ι // p i} → ℝ) × ({i : ι // ¬ p i} → ℝ) ↦
          F ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p).symm q))
        ((Measure.pi fun _ : {i : ι // p i} ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : {i : ι // ¬ p i} ↦ gaussianReal 0 1)) :=
    hsymm.integrable_comp_of_integrable hF
  rw [← hsymm.integral_comp', integral_prod_symm _ hint_prod]
  rfl

/-- Unconditional non-degenerate witness showing that the joint high-temperature Sherrington–
Kirkpatrick disorder hypotheses (`0 ≤ t < log 2`, `N = 2`, distinct sites `0 ≠ 1`, symmetric
zero-diagonal couplings, and independent $\mathcal{N}(0, t / N)$ off-diagonal bonds) are
simultaneously satisfied on `skStdMeasure 2`. -/
theorem exists_nontrivial_skMatrix_hasLaw :
    ∃ (N : ℕ) (t : ℝ) (g : (SKBond N → ℝ) → Fin N → Fin N → ℝ) (i j : Fin N),
      2 ≤ N ∧ 0 < t ∧ t < Real.log 2 ∧ i ≠ j ∧
      (∀ w a b, g w b a = g w a b) ∧
      (∀ w a, g w a a = 0) ∧
      iIndepFun (fun (e : SKBond N) w ↦ g w e.1.1 e.1.2) (skStdMeasure N) ∧
      (∀ e : SKBond N,
        HasLaw (fun w ↦ g w e.1.1 e.1.2)
          (gaussianReal 0 (Real.toNNReal (t / N))) (skStdMeasure N)) := by
  let N : ℕ := 2
  let t : ℝ := 1 / 4
  let g : (SKBond N → ℝ) → Fin N → Fin N → ℝ := skScaledMatrix (fun _ ↦ t)
  have ht_pos : 0 < t := by norm_num
  have ht_lt : t < Real.log 2 := by
    have hexp_neg : (3 / 4 : ℝ) < Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 4 : ℝ)) ≠ 0)]
    have hexp_lt : Real.exp (1 / 4 : ℝ) < 2 := by
      rw [show (1 / 4 : ℝ) = -(-(1 / 4 : ℝ)) by norm_num, Real.exp_neg]
      rw [inv_lt_comm₀ (by positivity) zero_lt_two]
      linarith
    have hlog := (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp_lt
    dsimp [t]
    exact hlog
  have hindep_base :
      iIndepFun (fun (e : SKBond N) (w : SKBond N → ℝ) ↦ w e) (skStdMeasure N) :=
    iIndepFun_pi fun _ ↦ (measurable_id).aemeasurable
  have hindep :
      iIndepFun (fun (e : SKBond N) w ↦ g w e.1.1 e.1.2) (skStdMeasure N) := by
    have heq : (fun (e : SKBond N) w ↦ g w e.1.1 e.1.2) =
        fun (e : SKBond N) w ↦ √(t / N) * w e := by
      funext e w
      simp [g, skScaledMatrix_def, skSymMatrix_lt _ e.2]
    rw [heq]
    exact hindep_base.comp (fun _ x ↦ √(t / N) * x) fun _ ↦ measurable_const.mul measurable_id
  have hlaw : ∀ e : SKBond N,
      HasLaw (fun w ↦ g w e.1.1 e.1.2)
        (gaussianReal 0 (Real.toNNReal (t / N))) (skStdMeasure N) := by
    intro e
    have heq : (fun w ↦ g w e.1.1 e.1.2) = fun w ↦ 0 + √(t / N) * w e := by
      funext w
      simp [g, skScaledMatrix_def, skSymMatrix_lt _ e.2]
    rw [heq]
    have hmap := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 √(t / N)
    simp only [mul_zero, add_zero, mul_one] at hmap
    have hcomp : HasLaw (fun w ↦ 0 + √(t / N) * w e)
        ((gaussianReal 0 1).map (fun x : ℝ ↦ 0 + √(t / N) * x)) (skStdMeasure N) :=
      (hasLaw_map (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable).fun_comp
        (hasLaw_eval_skStdMeasure e)
    rw [hmap] at hcomp
    convert hcomp using 2
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (div_nonneg ht_pos.le (Nat.cast_nonneg N))]
    exact (Real.sq_sqrt (div_nonneg ht_pos.le (Nat.cast_nonneg N))).symm
  exact ⟨N, t, g, ⟨0, by decide⟩, ⟨1, by decide⟩, le_rfl, ht_pos, ht_lt,
    by decide, fun w a b ↦ skScaledMatrix_symm _ w a b,
    fun w a ↦ skScaledMatrix_diag _ w a, hindep, hlaw⟩

end GronwallAndGaussianLinearCombinations

end Papers.arxiv_2102_10178
