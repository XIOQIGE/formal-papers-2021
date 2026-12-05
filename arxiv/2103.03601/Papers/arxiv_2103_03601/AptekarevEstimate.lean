module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huili Han, Hua Liu, Yufeng Wang, "The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial", arXiv:2103.03601 (2021-03-05), https://arxiv.org/abs/2103.03601.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, repaired where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.PeriodicCauchy.Basic
public import PaperLib.Analysis.Complex.PeriodicCauchy.RHP
public import Papers.arxiv_2103_03601.ModelRHP
public import Papers.arxiv_2103_03601.SteepestDescentR

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Cauchy Integral Representation, Aptekarev Estimate, and Section 4 Notes

Formalization of the Cauchy integral representation `(4.13)`, the repaired constructive
Aptekarev-type estimate (Theorem 4.2, `(4.5)`), and explicit genuine-carrier
refutations of the literal printed Lemma 4.1 (`k = -(1/2) I`) and Theorem 4.2 (`-(1/2) I` shift)
from Section 4 (`lines 982-1214`) of *The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial* (`main.tex`, `arXiv:2103.03601`).
Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `modelRHP_cauchy_rep`: Eq. `(4.13)` Cauchy integral representation on `{z : ℂ | |z.im| ≠ r}`.
* `norm_ROut_le_of_im_le`, `norm_ROut_le_of_im_ge`,
  `norm_le_sSup_abs_im_eq_of_analyticOnNhd_periodic`: half-plane bounds for `ROut` and strip
  maximum modulus for `RIn`.
* `aptekarev_modelRHP_bound`, `aptekarev_modelRHP_bound_lt`: repaired Aptekarev-type estimate
  (Theorem 4.2) in `≤` and strict `<` forms.
* `not_lemma_4_1_as_printed`, `not_theorem_4_2_as_printed_le`, `not_theorem_4_2_as_printed`:
  genuine `(3.36)` model-problem refutations (`w = 1`, `ρ = 1`, `r = 1/2`, `ε = 1/4`, `n ≥ 2`).

## Source correspondence & formalization notes

* Eq. `(4.13)` (`lines 1127-1135`): `modelRHP_cauchy_rep` (with repaired constant `1 + k`).
* Theorem 4.2 (`lines 1054-1214`): `aptekarev_modelRHP_bound`, `aptekarev_modelRHP_bound_lt`.
  Repairs: (1) `(4.5)` and `(4.11)` subtract `(1/2) I` instead of `I` (inherited from the Lemma 4.1
  erratum `k = -(1/2) I`); (2) step `(4.19)` claims `‖R⁻‖_{Γ_♯} ≥ ‖R⁻‖_{Γ_♯^ε}`, which fails on
  `Im z = r + ε/2` and is repaired via `e^{iz} ROut(z)` with factor `exp (ε / 2)`. The strict `<`
  bound `aptekarev_modelRHP_bound_lt` holds whenever `0 < ‖G - I‖_{Ω_ε}` (which holds for every
  `(3.36)` jump `otpModelJumpG`), while `aptekarev_modelRHP_bound` holds with `≤` for general `G`.
* Lemma 4.1 (`lines 986-1049`) and Theorem 4.2 (`(4.5)`): literal printed forms refuted on
  `otpModelJumpG` / `otpCanonModelSol` (`w = 1`) by `not_lemma_4_1_as_printed`,
  `not_theorem_4_2_as_printed_le`, and `not_theorem_4_2_as_printed`.
-/

public section

namespace Papers.arxiv_2103_03601

open Filter Finset MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Topology

/-! ### 1. Matrix Utilities and Cauchy Integral Representation (`(4.13)`) -/

private lemma matrix_norm_eq_max (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ = max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := by
  rw [Matrix.linfty_opNorm_def]; refine le_antisymm ?_ (max_le ?_ ?_)
  · let m : NNReal := ⟨max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖), by positivity⟩
    change ((Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊ : NNReal) : ℝ) ≤ m
    rw [NNReal.coe_le_coe]; refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]; dsimp [m]
    simp only [Fin.sum_univ_two, NNReal.coe_add, coe_nnNorm]
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  · simpa [Fin.sum_univ_two] using NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊) (Finset.mem_univ (0 : Fin 2)))
  · simpa [Fin.sum_univ_two] using NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊) (Finset.mem_univ (1 : Fin 2)))

private lemma matrix_norm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  rw [matrix_norm_eq_max]; simp

private lemma matrix_tendsto_iff {α : Type*} {l : Filter α}
    {f : α → Matrix (Fin 2) (Fin 2) ℂ} {L : Matrix (Fin 2) (Fin 2) ℂ} :
    Tendsto f l (𝓝 L) ↔ ∀ i j, Tendsto (fun a ↦ f a i j) l (𝓝 (L i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma matrix_tendsto_iff_norm_sub {α : Type*} {l : Filter α}
    {f : α → Matrix (Fin 2) (Fin 2) ℂ} {L : Matrix (Fin 2) (Fin 2) ℂ} :
    Tendsto f l (𝓝 L) ↔ Tendsto (fun a ↦ ‖f a - L‖) l (𝓝 0) := by
  rw [matrix_tendsto_iff]; refine ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · have hij (i j : Fin 2) := tendsto_iff_norm_sub_tendsto_zero.mp (h i j)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
      (by simpa using ((hij 0 0).add (hij 0 1)).add ((hij 1 0).add (hij 1 1)))
    simp only [matrix_norm_eq_max, Matrix.sub_apply]; exact max_le
      (by linarith [norm_nonneg (f a 1 0 - L 1 0), norm_nonneg (f a 1 1 - L 1 1)])
      (by linarith [norm_nonneg (f a 0 0 - L 0 0), norm_nonneg (f a 0 1 - L 0 1)])
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun a ↦ by simpa using Matrix.norm_apply_le_linfty_opNorm (f a - L) i j) h

private lemma matrix_differentiableOn_iff {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℂ} :
    DifferentiableOn ℂ f s ↔ ∀ i j, DifferentiableOn ℂ (fun z ↦ f z i j) s := by
  refine ⟨fun h i j z hz ↦ (LinearMap.mkContinuous
      { toFun := fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i j
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun A ↦ (Matrix.norm_apply_le_linfty_opNorm A i j).trans_eq
        (one_mul _).symm).differentiableAt.comp_differentiableWithinAt z (h z hz), fun h ↦ ?_⟩
  rw [show f = fun z ↦
      (f z 0 0 • Matrix.single 0 0 (1 : ℂ) + f z 0 1 • Matrix.single 0 1 (1 : ℂ)) +
      (f z 1 0 • Matrix.single 1 0 (1 : ℂ) + f z 1 1 • Matrix.single 1 1 (1 : ℂ)) by
    ext z i j; fin_cases i <;> fin_cases j <;> simp]
  exact (((h 0 0).smul_const _).add ((h 0 1).smul_const _)).add
    (((h 1 0).smul_const _).add ((h 1 1).smul_const _))

private lemma intervalIntegrable_horiz_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {s : Set ℂ} {y : ℝ} (hF : DifferentiableOn ℂ F s)
    (hs : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ∈ s) :
    IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
  (hF.continuousOn.comp (by fun_prop) fun x _ ↦ hs x).intervalIntegrable

private lemma intervalIntegrable_horiz_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {s : Set ℂ} {y : ℝ} (hF : DifferentiableOn ℂ F s)
    (hs : ∀ x : ℝ, (x : ℂ) - (y : ℂ) * Complex.I ∈ s) :
    IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (y : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
  (hF.continuousOn.comp (by fun_prop) fun x _ ↦ hs x).intervalIntegrable

private lemma exists_periodic_shift_Ico {E : Type*} {f : ℂ → E}
    (hper : Function.Periodic f (2 * Real.pi)) (z : ℂ) :
    ∃ w : ℂ, w.re ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ w.im = z.im ∧ f w = f z := by
  let k : ℤ := ⌊z.re / (2 * Real.pi)⌋
  have hlo := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (z.re / (2 * Real.pi)))
  have hhi := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (z.re / (2 * Real.pi)))
  refine ⟨z - (k : ℂ) * (2 * (Real.pi : ℂ)), ⟨?_, ?_⟩, by simp, ?_⟩
  · simp [Complex.sub_re, Complex.mul_re]; linarith
  · simp [Complex.sub_re, Complex.mul_re]; linarith
  · rw [show z - (k : ℂ) * (2 * (Real.pi : ℂ)) =
        z + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by push_cast; ring]
    simpa [zsmul_eq_mul] using hper.int_mul (-k) z

private lemma exp_int_mul_periodic (k : ℤ) :
    Function.Periodic (fun z : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * z)) (2 * Real.pi) :=
  fun z ↦ by
    dsimp only
    have heq : Complex.I * (k : ℂ) * (z + 2 * (Real.pi : ℂ)) =
        Complex.I * (k : ℂ) * z + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_neg_I_smul_periodic (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Complex.exp (-Complex.I * (z + 2 * (Real.pi : ℂ))) • M = Complex.exp (-Complex.I * z) • M := by
  have hp := exp_int_mul_periodic (-1) z
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hp; rw [hp]

private lemma exp_I_smul_periodic (f : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hper : Function.Periodic f (2 * Real.pi)) (z : ℂ) :
    Complex.exp (Complex.I * (z + 2 * (Real.pi : ℂ))) • f (z + 2 * (Real.pi : ℂ)) =
      Complex.exp (Complex.I * z) • f z := by
  have hp := exp_int_mul_periodic 1 z
  simp only [Int.cast_one, mul_one] at hp; rw [hp, hper z]

private lemma tendsto_exp_neg_I_mul_smul_atBot (MInv : Matrix (Fin 2) (Fin 2) ℂ) :
    Tendsto (fun z : ℂ ↦ Complex.exp (-Complex.I * z) • MInv)
      (Filter.comap Complex.im Filter.atBot) (𝓝 0) := by
  rw [matrix_tendsto_iff_norm_sub]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
    (by simpa using
      (Real.tendsto_exp_atBot.comp (tendsto_comap (f := Complex.im))).mul_const ‖MInv‖)
  rw [sub_zero, norm_smul, Complex.norm_exp,
    show (-Complex.I * z).re = z.im by simp [Complex.mul_re]]

private lemma real_inv_four_pi_smul_eq (v : Matrix (Fin 2) (Fin 2) ℂ) :
    (4 * Real.pi)⁻¹ • v = (4 * Real.pi : ℂ)⁻¹ • v := by
  rw [← algebraMap_smul ℂ (4 * Real.pi)⁻¹ v]
  congr 1; push_cast; rfl

private lemma boundedAtFilter_of_tendsto {l : Filter ℂ}
    {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {c : Matrix (Fin 2) (Fin 2) ℂ}
    (hlim : Tendsto f l (𝓝 c)) : BoundedAtFilter l f := by
  rw [BoundedAtFilter, Asymptotics.isBigO_iff]; refine ⟨‖c‖ + 1, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp hlim) 1 one_pos] with z hz
  have h1 : ‖f z‖ ≤ ‖f z - c‖ + ‖c‖ := by simpa using norm_add_le (f z - c) c
  have h2 : ‖f z - c‖ < 1 := by simpa [dist_eq_norm] using hz
  simpa using by linarith

/-- **Cauchy integral representation** (`(4.13)`) for the model `2π`-periodic matrix RHP
solution `R` off the contour `{z : ℂ | |z.im| = r}`. -/
theorem modelRHP_cauchy_rep {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r)
    {MInv : Matrix (Fin 2) (Fin 2) ℂ} {G R RIn ROut : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hRHP : IsModelPeriodicRHP r MInv G R)
    (hG_per : Function.Periodic G (2 * Real.pi))
    (hG_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) (annularStrip r ε))
    (hRIn_an : AnalyticOnNhd ℂ RIn {z : ℂ | |z.im| < r + ε})
    (hROut_an : AnalyticOnNhd ℂ ROut {z : ℂ | r - ε < |z.im|})
    (hRIn_per : Function.Periodic RIn (2 * Real.pi))
    (hROut_per : Function.Periodic ROut (2 * Real.pi))
    (hRIn_in : ∀ z : ℂ, |z.im| < r → RIn z = R z)
    (hROut_out : ∀ z : ℂ, r < |z.im| → ROut z = R z)
    (hRIn_eq : ∀ z ∈ annularStrip r ε, RIn z = ROut z * G z)
    {z : ℂ} (hz : |z.im| ≠ r) :
    R z = Complex.exp (-Complex.I * z) • MInv + (1 + modelRHPLimitK r ROut G) +
      Complex.stripBoundaryCauchy r (fun τ ↦ ROut τ * (G τ - 1)) z := by
  let _ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.completeSpace ℂ _
  have hr : 0 < r := hε.trans hεr
  let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun τ ↦ ROut τ * (G τ - 1)
  have hF_per : Function.Periodic F (2 * Real.pi) := fun τ ↦ by
    dsimp [F]; rw [hROut_per τ, hG_per τ]
  have hF_diff : DifferentiableOn ℂ F (annularStrip r ε) :=
    (hROut_an.differentiableOn.mono fun _ hw ↦ (mem_annularStrip.mp hw).1).mul
      ((matrix_differentiableOn_iff.mpr hG_diff).sub (differentiableOn_const 1))
  obtain ⟨S_in, S_out, hSin_an, hSout_an, hSin_per, hSout_per, hSin_in, hSout_out, hS_jump, _⟩ :=
    Complex.stripBoundaryCauchy_analytic_jump (r₀ := r - ε) (r := r) (r₁ := r + ε)
      (by linarith) hr (by linarith) hF_per hF_diff
  obtain ⟨A, hA⟩ := exists_cusp_limit_of_isModelPeriodicRHP hr hRHP
  let D : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦
    if |w.im| < r then RIn w - Complex.exp (-Complex.I * w) • MInv - S_in w
    else ROut w - Complex.exp (-Complex.I * w) • MInv - S_out w
  have hD_agree : ∀ w ∈ annularStrip r ε,
      RIn w - Complex.exp (-Complex.I * w) • MInv - S_in w =
        ROut w - Complex.exp (-Complex.I * w) • MInv - S_out w := fun w hw ↦ by
    have h1 : RIn w - ROut w = F w := by
      rw [hRIn_eq w hw]; dsimp [F]; noncomm_ring
    have h2 : S_in w - S_out w = F w :=
      hS_jump w (mem_annularStrip.mp hw).1 (mem_annularStrip.mp hw).2
    linear_combination (norm := abel) h1 - h2
  have hD_in (w : ℂ) (hw : |w.im| < r + ε) :
      D w = RIn w - Complex.exp (-Complex.I * w) • MInv - S_in w := by
    dsimp [D]; split_ifs with hlt
    · rfl
    · exact (hD_agree w ⟨by linarith [not_lt.mp hlt], hw⟩).symm
  have hD_out (w : ℂ) (hw : r - ε < |w.im|) :
      D w = ROut w - Complex.exp (-Complex.I * w) • MInv - S_out w := by
    dsimp [D]; split_ifs with hlt
    · exact hD_agree w ⟨hw, by linarith⟩
    · rfl
  have hexp_diff : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (-Complex.I * w) • MInv) :=
    (Complex.differentiable_exp.comp (by fun_prop)).smul_const MInv
  have hD_diff : Differentiable ℂ D := fun w ↦ by
    rcases lt_or_ge |w.im| (r + ε) with hlt | hge
    · have ho : {u : ℂ | |u.im| < r + ε} ∈ 𝓝 w :=
        (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hlt
      exact (((hRIn_an w hlt).differentiableAt.sub (hexp_diff w)).sub
        (hSin_an w hlt).differentiableAt).congr_of_eventuallyEq
        (Eventually.mono ho fun u hu ↦ hD_in u hu)
    · have hgt : r - ε < |w.im| := by linarith
      have ho : {u : ℂ | r - ε < |u.im|} ∈ 𝓝 w :=
        (isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hgt
      exact (((hROut_an w hgt).differentiableAt.sub (hexp_diff w)).sub
        (hSout_an w hgt).differentiableAt).congr_of_eventuallyEq
        (Eventually.mono ho fun u hu ↦ hD_out u hu)
  have hD_per : Function.Periodic D (2 * Real.pi) := fun w ↦ by
    have him : (w + 2 * (Real.pi : ℂ)).im = w.im := by simp
    simp only [D, him]; split_ifs
    · rw [hRIn_per w, exp_neg_I_smul_periodic, hSin_per w]
    · rw [hROut_per w, exp_neg_I_smul_periodic, hSout_per w]
  have hbot_int := intervalIntegrable_horiz_sub (y := r) hF_diff fun x ↦ by
    have him : ((x : ℂ) - (r : ℂ) * Complex.I).im = -r := by simp
    rw [mem_annularStrip, him, abs_neg, abs_of_pos hr]; exact ⟨by linarith, by linarith⟩
  have htop_int := intervalIntegrable_horiz_add (y := r) hF_diff fun x ↦ by
    have him : ((x : ℂ) + (r : ℂ) * Complex.I).im = r := by simp
    rw [mem_annularStrip, him, abs_of_pos hr]; exact ⟨by linarith, by linarith⟩
  have hD_top : BoundedAtFilter (Filter.comap Complex.im Filter.atTop) D := by
    have hlim : Tendsto D (Filter.comap Complex.im Filter.atTop)
        (𝓝 (A - modelRHPLimitK r ROut G)) := by
      have ht := hA.sub (Complex.tendsto_stripBoundaryCauchy_im_atTop hbot_int htop_int)
      rw [real_inv_four_pi_smul_eq, ← modelRHPLimitK_def] at ht
      refine ht.congr' (Eventually.mono (preimage_mem_comap (Ioi_mem_atTop r)) fun w hw ↦ ?_)
      have hwr : r < |w.im| := lt_of_lt_of_le hw (le_abs_self _)
      rw [hD_out w (by linarith), hROut_out w hwr, hSout_out w hwr]
    exact boundedAtFilter_of_tendsto hlim
  have hD_bot : Tendsto D (Filter.comap Complex.im Filter.atBot)
      (𝓝 (1 + modelRHPLimitK r ROut G)) := by
    have ht := (hRHP.2.2.2.2.sub (tendsto_exp_neg_I_mul_smul_atBot MInv)).sub
      (Complex.tendsto_stripBoundaryCauchy_im_atBot hbot_int htop_int)
    rw [sub_zero, neg_smul, real_inv_four_pi_smul_eq, ← modelRHPLimitK_def, sub_neg_eq_add] at ht
    refine ht.congr' (Eventually.mono (preimage_mem_comap (Iio_mem_atBot (-r))) fun w hw ↦ ?_)
    have hwr : r < |w.im| := lt_of_lt_of_le (by linarith [show w.im < -r from hw]) (neg_le_abs _)
    rw [hD_out w (by linarith), hROut_out w hwr, hSout_out w hwr]
  have hconst := Complex.eq_const_of_differentiable_periodic_tendsto_im_atBot
    hD_diff hD_per hD_top hD_bot z
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [hD_in z (hlt.trans (by linarith)), hRIn_in z hlt, hSin_in z hlt] at hconst
    linear_combination (norm := abel) hconst
  · rw [hD_out z (by linarith), hROut_out z hgt, hSout_out z hgt] at hconst
    linear_combination (norm := abel) hconst

/-! ### 2. Half-Plane Bounds, Strip Maximum Modulus, and Theorem 4.2 -/

private lemma bddAbove_abs_im_eq_norm {r : ℝ} (hr : 0 < r)
    {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hcont : ContinuousOn f {z : ℂ | |z.im| = r}) :
    BddAbove ((fun z : ℂ ↦ ‖f z‖) '' {z : ℂ | |z.im| = r}) := by
  let K : Set ℂ := Set.Icc (0 : ℝ) (2 * Real.pi) ×ℂ ({r} ∪ {-r})
  have hK_sub : K ⊆ {z : ℂ | |z.im| = r} := by
    rintro z hz; change |z.im| = r
    rcases (Complex.mem_reProdIm.mp hz).2 with (h | h) <;>
      [rw [Set.mem_singleton_iff.mp h, abs_of_pos hr];
       rw [Set.mem_singleton_iff.mp h, abs_neg, abs_of_pos hr]]
  have hK_cpct : IsCompact K :=
    isCompact_Icc.reProdIm (isCompact_singleton.union isCompact_singleton)
  obtain ⟨C, hC⟩ := (hK_cpct.image_of_continuousOn (hcont.mono hK_sub).norm).bddAbove
  refine ⟨C, ?_⟩; rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hwre, hwim, hfw⟩ := exists_periodic_shift_Ico hper z
  have hwim_abs : |w.im| = r := by change |z.im| = r at hz; rw [hwim, hz]
  dsimp only; rw [← hfw]
  refine hC ⟨w, Complex.mem_reProdIm.mpr ⟨Set.Ico_subset_Icc_self hwre, ?_⟩, rfl⟩
  rcases (abs_eq hr.le).mp hwim_abs with h | h <;> simp [h]

private lemma norm_le_sSup_bdy {r : ℝ} {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hbdd : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' {z : ℂ | |z.im| = r}))
    {z : ℂ} (hz : |z.im| = r) :
    ‖f z‖ ≤ sSup ((fun w : ℂ ↦ ‖f w‖) '' {w : ℂ | |w.im| = r}) :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- Lower half-plane maximum modulus bound for `ROut` on `{z : ℂ | z.im ≤ -r}`. -/
theorem norm_ROut_le_of_im_le {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {MInv : Matrix (Fin 2) (Fin 2) ℂ} {G R ROut : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hRHP : IsModelPeriodicRHP r MInv G R)
    (hROut_an : AnalyticOnNhd ℂ ROut {z : ℂ | r - ε < |z.im|})
    (hROut_per : Function.Periodic ROut (2 * Real.pi))
    (hROut_out : ∀ z : ℂ, r < |z.im| → ROut z = R z)
    {z : ℂ} (hz : z.im ≤ -r) :
    ‖ROut z‖ ≤ sSup ((fun w : ℂ ↦ ‖ROut w‖) '' {w : ℂ | |w.im| = r}) := by
  have hbdd := bddAbove_abs_im_eq_norm hr hROut_per
    (hROut_an.continuousOn.mono fun w (hw : |w.im| = r) ↦ by change r - ε < |w.im|; linarith)
  have hbot : BoundedAtFilter (Filter.comap Complex.im Filter.atBot) ROut :=
    boundedAtFilter_of_tendsto <| hRHP.2.2.2.2.congr'
      (Eventually.mono (preimage_mem_comap (Iio_mem_atBot (-r))) fun w (hw : w.im < -r) ↦
        (hROut_out w (lt_of_lt_of_le (by linarith) (neg_le_abs _))).symm)
  exact Complex.norm_le_of_differentiableOn_periodic_im_le hROut_per
    (hROut_an.continuousOn.mono fun w (hw : w.im ≤ -r) ↦ by
      change r - ε < |w.im|; rw [abs_of_neg (by linarith)]; linarith)
    (hROut_an.differentiableOn.mono fun w (hw : w.im < -r) ↦ by
      change r - ε < |w.im|; rw [abs_of_neg (by linarith)]; linarith)
    hbot (fun x _ ↦ norm_le_sSup_bdy hbdd (by simp [abs_of_pos hr])) hz

/-- Upper half-plane exponential-growth bound for `ROut` on `{z : ℂ | r ≤ z.im}`. -/
theorem norm_ROut_le_of_im_ge {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {MInv : Matrix (Fin 2) (Fin 2) ℂ} {G R ROut : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hRHP : IsModelPeriodicRHP r MInv G R)
    (hROut_an : AnalyticOnNhd ℂ ROut {z : ℂ | r - ε < |z.im|})
    (hROut_per : Function.Periodic ROut (2 * Real.pi))
    (hROut_out : ∀ z : ℂ, r < |z.im| → ROut z = R z)
    {z : ℂ} (hz : r ≤ z.im) :
    ‖ROut z‖ ≤ Real.exp (z.im - r) *
      sSup ((fun w : ℂ ↦ ‖ROut w‖) '' {w : ℂ | |w.im| = r}) := by
  let M_bdy : ℝ := sSup ((fun w : ℂ ↦ ‖ROut w‖) '' {w : ℂ | |w.im| = r})
  have hbdd := bddAbove_abs_im_eq_norm hr hROut_per
    (hROut_an.continuousOn.mono fun w (hw : |w.im| = r) ↦ by change r - ε < |w.im|; linarith)
  let g : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ Complex.exp (Complex.I * w) • ROut w
  have hg_per : Function.Periodic g (2 * Real.pi) := exp_I_smul_periodic ROut hROut_per
  have hg_cont : ContinuousOn g {w : ℂ | r ≤ w.im} :=
    (Complex.continuous_exp.comp (by fun_prop)).continuousOn.smul
      (hROut_an.continuousOn.mono fun w (hw : r ≤ w.im) ↦ by
        change r - ε < |w.im|; rw [abs_of_pos (hr.trans_le hw)]; linarith)
  have hg_diff : DifferentiableOn ℂ g {w : ℂ | r < w.im} :=
    (Complex.differentiable_exp.comp (by fun_prop)).differentiableOn.smul
      (hROut_an.differentiableOn.mono fun w (hw : r < w.im) ↦ by
        change r - ε < |w.im|; rw [abs_of_pos (hr.trans hw)]; linarith)
  have hg_top : BoundedAtFilter (Filter.comap Complex.im Filter.atTop) g := by
    have hlim : Tendsto (fun w ↦ Complex.exp (Complex.I * w) • R w)
        (Filter.comap Complex.im Filter.atTop) (𝓝 MInv) := by
      simpa using hRHP.2.2.2.1.add (tendsto_const_nhds (x := MInv))
    exact boundedAtFilter_of_tendsto <| hlim.congr'
      (Eventually.mono (preimage_mem_comap (Ioi_mem_atTop r)) fun w (hw : r < w.im) ↦ by
        dsimp [g]; rw [hROut_out w (lt_of_lt_of_le hw (le_abs_self _))])
  have hg_bdy : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖g ((x : ℂ) + (r : ℂ) * Complex.I)‖ ≤ Real.exp (-r) * M_bdy := fun x _ ↦ by
    dsimp [g]; rw [norm_smul, Complex.norm_exp,
      show (Complex.I * ((x : ℂ) + (r : ℂ) * Complex.I)).re = -r by simp [Complex.mul_re]]
    exact mul_le_mul_of_nonneg_left (norm_le_sSup_bdy hbdd (by simp [abs_of_pos hr]))
      (Real.exp_pos _).le
  have hle := Complex.norm_le_of_differentiableOn_periodic_im_ge hg_per hg_cont hg_diff hg_top
    hg_bdy hz
  dsimp [g] at hle
  rw [norm_smul, Complex.norm_exp, show (Complex.I * z).re = -z.im by simp [Complex.mul_re]] at hle
  calc ‖ROut z‖ = Real.exp z.im * (Real.exp (-z.im) * ‖ROut z‖) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp z.im * (Real.exp (-r) * M_bdy) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (z.im - r) * M_bdy := by
        rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg]

/-- Strip interior maximum modulus principle on `{z : ℂ | |z.im| ≤ r}` for `2π`-periodic
matrix-valued functions analytic on `{z : ℂ | |z.im| < r + ε}`. -/
theorem norm_le_sSup_abs_im_eq_of_analyticOnNhd_periodic {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf_an : AnalyticOnNhd ℂ f {w : ℂ | |w.im| < r + ε})
    (hf_per : Function.Periodic f (2 * Real.pi))
    {z : ℂ} (hz : |z.im| ≤ r) :
    ‖f z‖ ≤ sSup ((fun w : ℂ ↦ ‖f w‖) '' {w : ℂ | |w.im| = r}) := by
  let S_bdy : Set ℂ := {w : ℂ | |w.im| = r}
  have hbdd : BddAbove ((fun w : ℂ ↦ ‖f w‖) '' S_bdy) :=
    bddAbove_abs_im_eq_norm hr hf_per
      (hf_an.continuousOn.mono fun w (hw : |w.im| = r) ↦ by change |w.im| < r + ε; linarith)
  let K : Set ℂ := Set.Icc (0 : ℝ) (2 * Real.pi) ×ℂ Set.Icc (-r) r
  have hK_sub : K ⊆ {w : ℂ | |w.im| ≤ r} := fun w hw ↦
    abs_le.mpr (Complex.mem_reProdIm.mp hw).2
  have hK_ne : K.Nonempty := ⟨(0 : ℂ), Complex.mem_reProdIm.mpr
    ⟨⟨le_rfl, Real.two_pi_pos.le⟩, ⟨by simp; linarith, by simp [hr.le]⟩⟩⟩
  obtain ⟨w₀, hw₀K, hw₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn hK_ne
    (hf_an.continuousOn.mono fun w hw ↦ by
      change |w.im| < r + ε; exact lt_of_le_of_lt (hK_sub hw) (by linarith)).norm
  have hle_w₀ : ∀ w : ℂ, |w.im| ≤ r → ‖f w‖ ≤ ‖f w₀‖ := fun w hw ↦ by
    obtain ⟨w', hw're, hw'im, hfw'⟩ := exists_periodic_shift_Ico hf_per w
    rw [← hfw']
    exact hw₀ ⟨Set.Ico_subset_Icc_self hw're, abs_le.mp (by rw [hw'im]; exact hw)⟩
  have hzw₀ : ‖f z‖ ≤ ‖f w₀‖ := hle_w₀ z hz
  have hw₀_abs : |w₀.im| ≤ r := hK_sub hw₀K
  rcases hw₀_abs.eq_or_lt with hw₀_eq | hw₀_lt
  · exact hzw₀.trans (norm_le_sSup_bdy hbdd hw₀_eq)
  · let U : Set ℂ := {w : ℂ | |w.im| < r}
    have hU_eq : U = {w : ℂ | -r < w.im} ∩ {w : ℂ | w.im < r} := by
      ext w; simp [U, abs_lt]
    have hU_pre : IsPreconnected U := by
      rw [hU_eq]
      exact ((convex_halfSpace_im_gt (-r)).inter (convex_halfSpace_im_lt r)).isPreconnected
    have hU_open : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
    have hcl_sub : closure U ⊆ {w : ℂ | |w.im| ≤ r} :=
      (isClosed_le Complex.continuous_im.abs continuous_const).closure_subset_iff.mpr
        fun _ hw ↦ hw.le
    have hU_dc : DiffContOnCl ℂ f U :=
      ⟨hf_an.differentiableOn.mono fun w (hw : |w.im| < r) ↦ by
          change |w.im| < r + ε; linarith,
       hf_an.continuousOn.mono fun w hw ↦ by
          change |w.im| < r + ε; exact lt_of_le_of_lt (hcl_sub hw) (by linarith)⟩
    have hrI_cl : (r : ℂ) * Complex.I ∈ closure U :=
      Metric.mem_closure_iff.mpr fun η hη ↦ by
        let t : ℝ := min (r / 2) (η / 2)
        have ht : 0 < t := lt_min (half_pos hr) (half_pos hη)
        refine ⟨((r - t : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
        · change |(((r - t : ℝ) : ℂ) * Complex.I).im| < r
          have hrt : 0 < r - t := by linarith [min_le_left (r / 2) (η / 2)]
          simp [abs_of_pos hrt, ht]
        · rw [dist_eq_norm, show (r : ℂ) * Complex.I - ((r - t : ℝ) : ℂ) * Complex.I =
              (t : ℂ) * Complex.I by push_cast; ring,
            norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg ht.le]
          exact (min_le_right _ _).trans_lt (half_lt_self hη)
    have heq := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn hU_pre hU_open hU_dc
      hw₀_lt (fun u hu ↦ hle_w₀ u (le_of_lt hu)) hrI_cl
    change ‖f ((r : ℂ) * Complex.I)‖ = ‖f w₀‖ at heq
    exact hzw₀.trans <| heq.symm.trans_le <| norm_le_sSup_bdy hbdd (by simp [abs_of_pos hr])

private lemma norm_modelRHPLimitK_le {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) {Δ : ℝ}
    {ROut G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) (annularStrip r ε))
    (hROut_an : AnalyticOnNhd ℂ ROut {z : ℂ | r - ε < |z.im|})
    (hΔ_bdy : ∀ z : ℂ, |z.im| = r → ‖G z - 1‖ ≤ Δ)
    {M_bdy : ℝ} (hM_bdy : ∀ z : ℂ, |z.im| = r → ‖ROut z‖ ≤ M_bdy) (hM_nn : 0 ≤ M_bdy) :
    ‖modelRHPLimitK r ROut G‖ ≤ M_bdy * Δ := by
  let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun τ ↦ ROut τ * (G τ - 1)
  have hF_diff : DifferentiableOn ℂ F (annularStrip r ε) :=
    (hROut_an.differentiableOn.mono fun _ hw ↦ (mem_annularStrip.mp hw).1).mul
      ((matrix_differentiableOn_iff.mpr hG_diff).sub (differentiableOn_const 1))
  have hbot_int := intervalIntegrable_horiz_sub (y := r) hF_diff fun x ↦ by
    have him : ((x : ℂ) - (r : ℂ) * Complex.I).im = -r := by simp
    rw [mem_annularStrip, him, abs_neg, abs_of_pos hr]; exact ⟨by linarith, by linarith⟩
  have htop_int := intervalIntegrable_horiz_add (y := r) hF_diff fun x ↦ by
    have him : ((x : ℂ) + (r : ℂ) * Complex.I).im = r := by simp
    rw [mem_annularStrip, him, abs_of_pos hr]; exact ⟨by linarith, by linarith⟩
  have hF_bdy (τ : ℂ) (hτ : |τ.im| = r) : ‖F τ‖ ≤ M_bdy * Δ :=
    (norm_mul_le _ _).trans (mul_le_mul (hM_bdy τ hτ) (hΔ_bdy τ hτ) (norm_nonneg _) hM_nn)
  have hbot_le : ‖∫ x in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) - r * Complex.I)‖ ≤
      2 * Real.pi * (M_bdy * Δ) := by
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le hbot_int.norm
      intervalIntegrable_const fun x _ ↦ hF_bdy _ (by simp [abs_of_pos hr])).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have htop_le : ‖∫ x in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) + r * Complex.I)‖ ≤
      2 * Real.pi * (M_bdy * Δ) := by
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le htop_int.norm
      intervalIntegrable_const fun x _ ↦ hF_bdy _ (by simp [abs_of_pos hr])).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hnorm_c : ‖(4 * Real.pi : ℂ)⁻¹‖ = (4 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [modelRHPLimitK_def, norm_smul, hnorm_c, Complex.stripBoundaryIntegral_def]
  have hint_le : ‖(∫ x in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) - r * Complex.I)) -
      (∫ x in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) + r * Complex.I))‖ ≤
      4 * Real.pi * (M_bdy * Δ) := by
    calc ‖_ - _‖ ≤ ‖∫ x in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) - r * Complex.I)‖ +
          ‖∫ x in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) + r * Complex.I)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.pi * (M_bdy * Δ) + 2 * Real.pi * (M_bdy * Δ) := add_le_add hbot_le htop_le
      _ = 4 * Real.pi * (M_bdy * Δ) := by ring
  calc (4 * Real.pi)⁻¹ * ‖_‖
      ≤ (4 * Real.pi)⁻¹ * (4 * Real.pi * (M_bdy * Δ)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M_bdy * Δ := by field_simp [Real.pi_ne_zero]

/-- **Repaired Aptekarev-type estimate (Theorem 4.2, `(4.5)`)**: for `0 < ε < r`
and `MInv`, there exist `η > 0` and `δ ∈ (0, 1)` such that whenever `G` is `2π`-periodic and
holomorphic on `annularStrip r ε` with `stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < δ`,
any solution `R` of `IsModelPeriodicRHP r MInv G R` satisfies
`‖R z - exp (-I * z) • MInv - 1‖ ≤ η * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1)` for all
`|z.im| ≠ r`. -/
theorem aptekarev_modelRHP_bound {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (MInv : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ η > 0, ∃ δ > 0, δ < 1 ∧
      ∀ {G R : ℂ → Matrix (Fin 2) (Fin 2) ℂ},
        Function.Periodic G (2 * Real.pi) →
        (∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) (annularStrip r ε)) →
        BddAbove ((fun z ↦ ‖G z - 1‖) '' omegaStrip r ε) →
        stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < δ →
        IsModelPeriodicRHP r MInv G R →
        ∀ z : ℂ, |z.im| ≠ r →
          ‖R z - Complex.exp (-Complex.I * z) • MInv - 1‖ ≤
            η * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) := by
  have hr : 0 < r := hε.trans hεr
  let Cε : ℝ := (1 + Real.exp (-(ε / 2) / 2)) / (1 - Real.exp (-(ε / 2) / 2))
  have hexp_lt : Real.exp (-(ε / 2) / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCε_pos : 0 < Cε := div_pos (by positivity) (sub_pos.mpr hexp_lt)
  let d₀ : ℝ := Real.exp r * ‖MInv‖ + 1
  have hd₀_pos : 0 < d₀ := by positivity
  let K_out : ℝ := 1 + Cε * Real.exp (ε / 2)
  have hK_out_gt : 1 < K_out := by dsimp [K_out]; linarith [mul_pos hCε_pos (Real.exp_pos (ε / 2))]
  let δ : ℝ := (4 * K_out)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_quarter : δ < 1 / 4 := by
    dsimp [δ]; rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ_lt_half : δ < 1 / 2 := hδ_lt_quarter.trans (by norm_num)
  have hδ_lt : δ < 1 := hδ_lt_half.trans (by norm_num)
  let η : ℝ := (1 + 3 * Cε * Real.exp (ε / 2)) * (4 * d₀)
  have hη_pos : 0 < η := by positivity
  refine ⟨η, hη_pos, δ, hδ_pos, hδ_lt, ?_⟩
  intro G R hG_per hG_diff hG_bdd hΔ_lt hRHP z hz_ne
  let Δ : ℝ := stripSupNorm (omegaStrip r ε) (fun w ↦ G w - 1)
  have hΔ_nn : 0 ≤ Δ := stripSupNorm_nonneg _ _
  have hΔ_lt_half : Δ < 1 / 2 := hΔ_lt.trans hδ_lt_half
  have hΔ_lt_one : Δ < 1 := hΔ_lt.trans hδ_lt
  have hGm1_per : Function.Periodic (fun w ↦ G w - 1) (2 * Real.pi) := fun w ↦ by
    simp [hG_per w]
  have hGm1_diff : DifferentiableOn ℂ (fun w ↦ G w - 1) (annularStrip r ε) :=
    (matrix_differentiableOn_iff.mpr hG_diff).sub (differentiableOn_const 1)
  have hΔ_ann (w : ℂ) (hw : w ∈ annularStrip r ε) : ‖G w - 1‖ ≤ Δ :=
    norm_le_stripSupNorm_omegaStrip_of_continuousOn hGm1_per hGm1_diff.continuousOn hG_bdd hw
  have hG_unit (w : ℂ) (hw : w ∈ annularStrip r ε) : IsUnit (G w) := by
    have hlt : ‖G w - 1‖ < 1 := (hΔ_ann w hw).trans_lt hΔ_lt_one
    simpa [add_sub_cancel] using (norm_one_add_inv_le_of_norm_lt_one hlt).1
  have hG_norm (w : ℂ) (hw : w ∈ annularStrip r ε) : ‖G w‖ ≤ 1 + Δ := by
    have heq : G w = 1 + (G w - 1) := (add_sub_cancel 1 (G w)).symm
    rw [heq]; exact (norm_add_le _ _).trans (by rw [matrix_norm_one]; linarith [hΔ_ann w hw])
  have hGinv_norm (w : ℂ) (hw : w ∈ annularStrip r ε) : ‖(G w)⁻¹‖ ≤ (1 - Δ)⁻¹ := by
    have hlt : ‖G w - 1‖ < 1 := (hΔ_ann w hw).trans_lt hΔ_lt_one
    have h1 := norm_inv_one_add_le_of_norm_lt_one hlt
    rw [add_sub_cancel] at h1
    exact h1.trans (inv_anti₀ (sub_pos.mpr hΔ_lt_one) (sub_le_sub_left (hΔ_ann w hw) 1))
  obtain ⟨RIn, ROut, hRIn_an, hROut_an, hRIn_per, hROut_per, hRIn_in, _, hROut_out, _,
      hRIn_eq, _⟩ := exists_analytic_extensions_of_isModelPeriodicRHP hε hεr hRHP hG_per
    hG_diff hG_unit
  let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun τ ↦ ROut τ * (G τ - 1)
  have hF_per : Function.Periodic F (2 * Real.pi) := fun τ ↦ by
    dsimp [F]; rw [hROut_per τ, hG_per τ]
  have hF_diff : DifferentiableOn ℂ F (annularStrip r ε) :=
    (hROut_an.differentiableOn.mono fun _ hw ↦ (mem_annularStrip.mp hw).1).mul hGm1_diff
  let M_bdy : ℝ := sSup ((fun w : ℂ ↦ ‖ROut w‖) '' {w : ℂ | |w.im| = r})
  have hROut_bdd : BddAbove ((fun w : ℂ ↦ ‖ROut w‖) '' {w : ℂ | |w.im| = r}) :=
    bddAbove_abs_im_eq_norm hr hROut_per
      (hROut_an.continuousOn.mono fun w (hw : |w.im| = r) ↦ by change r - ε < |w.im|; linarith)
  have hM_nn : 0 ≤ M_bdy :=
    (norm_nonneg (ROut ((r : ℂ) * Complex.I))).trans
      (norm_le_sSup_bdy hROut_bdd (by simp [abs_of_pos hr]))
  have hk_le : ‖modelRHPLimitK r ROut G‖ ≤ M_bdy * Δ :=
    norm_modelRHPLimitK_le hr hε hG_diff hROut_an
      (fun w hw ↦ hΔ_ann w (by rw [mem_annularStrip, hw]; exact ⟨by linarith, by linarith⟩))
      (fun w hw ↦ norm_le_sSup_bdy hROut_bdd hw) hM_nn
  have hcauchy_in_le (w : ℂ) (hw : |w.im| < r) :
      ‖Complex.stripBoundaryCauchy r F w‖ ≤ Cε * Real.exp (ε / 2) * M_bdy * Δ := by
    rw [Complex.stripBoundaryCauchy_eq_of_analytic_outward (r₀ := r - ε) (r' := r + ε / 2)
      (r₁ := r + ε) (by linarith) (by linarith) (by linarith) hF_per hF_diff hw]
    have hw_abs := abs_lt.mp hw
    have hbot_int := intervalIntegrable_horiz_sub (y := r + ε / 2) hF_diff fun x ↦ by
      have him : ((x : ℂ) - ((r + ε / 2 : ℝ) : ℂ) * Complex.I).im = -(r + ε / 2) := by simp
      rw [mem_annularStrip, him, abs_neg, abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith⟩
    have htop_int := intervalIntegrable_horiz_add (y := r + ε / 2) hF_diff fun x ↦ by
      have him : ((x : ℂ) + ((r + ε / 2 : ℝ) : ℂ) * Complex.I).im = r + ε / 2 := by simp
      rw [mem_annularStrip, him, abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith⟩
    have hexp_ge : 1 ≤ Real.exp (ε / 2) := Real.one_le_exp (by linarith)
    have hbot_bd : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖F ((x : ℂ) - ((r + ε / 2 : ℝ) : ℂ) * Complex.I)‖ ≤
          Real.exp (ε / 2) * M_bdy * Δ := fun x _ ↦ by
      let τ : ℂ := (x : ℂ) - ((r + ε / 2 : ℝ) : ℂ) * Complex.I
      have hτ_im : τ.im = -(r + ε / 2) := by simp [τ]
      have hτ_ann : τ ∈ annularStrip r ε := by
        rw [mem_annularStrip, hτ_im, abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      have hR_le : ‖ROut τ‖ ≤ Real.exp (ε / 2) * M_bdy :=
        (norm_ROut_le_of_im_le hr hε hRHP hROut_an hROut_per hROut_out
          (by rw [hτ_im]; linarith)).trans (le_mul_of_one_le_left hM_nn hexp_ge)
      exact (norm_mul_le _ _).trans (mul_le_mul hR_le (hΔ_ann τ hτ_ann) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le hM_nn))
    have htop_bd : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖F ((x : ℂ) + ((r + ε / 2 : ℝ) : ℂ) * Complex.I)‖ ≤
          Real.exp (ε / 2) * M_bdy * Δ := fun x _ ↦ by
      let τ : ℂ := (x : ℂ) + ((r + ε / 2 : ℝ) : ℂ) * Complex.I
      have hτ_im : τ.im = r + ε / 2 := by simp [τ]
      have hτ_ann : τ ∈ annularStrip r ε := by
        rw [mem_annularStrip, hτ_im, abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
      have hR_le : ‖ROut τ‖ ≤ Real.exp (ε / 2) * M_bdy := by
        have h := norm_ROut_le_of_im_ge hr hε hRHP hROut_an hROut_per hROut_out
          (by rw [hτ_im]; linarith)
        change ‖ROut τ‖ ≤ Real.exp (τ.im - r) * M_bdy at h
        rw [hτ_im, add_sub_cancel_left] at h
        exact h
      exact (norm_mul_le _ _).trans (mul_le_mul hR_le (hΔ_ann τ hτ_ann) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le hM_nn))
    have hdist_bot : ε / 2 ≤ |-(r + ε / 2) - w.im| := by
      rw [abs_of_neg (by linarith [hw_abs.1])]; linarith [hw_abs.1]
    have hdist_top : ε / 2 ≤ |(r + ε / 2) - w.im| := by
      rw [abs_of_pos (by linarith [hw_abs.2])]; linarith [hw_abs.2]
    exact (Complex.norm_stripBoundaryCauchy_le (half_pos hε) hdist_bot hdist_top hbot_int htop_int
      hbot_bd htop_bd).trans_eq (by dsimp [Cε]; ring)
  have hRIn_in_le (w : ℂ) (hw : |w.im| < r) : ‖RIn w‖ ≤ d₀ + K_out * M_bdy * Δ := by
    have hrep := modelRHP_cauchy_rep hε hεr hRHP hG_per hG_diff hRIn_an hROut_an hRIn_per
      hROut_per hRIn_in hROut_out hRIn_eq hw.ne
    rw [← hRIn_in w hw] at hrep
    have hexp_le : ‖Complex.exp (-Complex.I * w) • MInv + 1‖ ≤ d₀ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_exp, show (-Complex.I * w).re = w.im by simp [Complex.mul_re],
        matrix_norm_one]
      have hw_im_le : Real.exp w.im ≤ Real.exp r :=
        Real.exp_le_exp.mpr ((le_abs_self w.im).trans hw.le)
      dsimp [d₀]; linarith [mul_le_mul_of_nonneg_right hw_im_le (norm_nonneg MInv)]
    calc ‖RIn w‖
        = ‖(Complex.exp (-Complex.I * w) • MInv + 1) + modelRHPLimitK r ROut G +
            Complex.stripBoundaryCauchy r F w‖ := by
          rw [hrep]; congr 1; abel
      _ ≤ ‖Complex.exp (-Complex.I * w) • MInv + 1‖ + ‖modelRHPLimitK r ROut G‖ +
            ‖Complex.stripBoundaryCauchy r F w‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ d₀ + M_bdy * Δ + Cε * Real.exp (ε / 2) * M_bdy * Δ :=
          add_le_add (add_le_add hexp_le hk_le) (hcauchy_in_le w hw)
      _ = d₀ + K_out * M_bdy * Δ := by dsimp [K_out]; ring
  have hRIn_bdy_le (w : ℂ) (hw : |w.im| = r) : ‖RIn w‖ ≤ d₀ + K_out * M_bdy * Δ := by
    have hcont : ContinuousAt (fun u : ℂ ↦ ‖RIn u‖) w :=
      ((hRIn_an w (by change |w.im| < r + ε; linarith)).continuousAt).norm
    rcases (abs_eq hr.le).mp hw with him | him
    · have h0 : Tendsto (fun t : ℝ ↦ w - (t : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
        simpa using
          ((by fun_prop : ContinuousAt (fun t : ℝ ↦ w - (t : ℂ) * Complex.I) 0).tendsto.mono_left
            nhdsWithin_le_nhds)
      have hlim : Tendsto (fun t : ℝ ↦ ‖RIn (w - (t : ℂ) * Complex.I)‖) (𝓝[>] 0) (𝓝 ‖RIn w‖) :=
        hcont.tendsto.comp h0
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with t ht1 ht2
      exact hRIn_in_le _ (by
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, him]
        rw [abs_of_pos (by linarith [Set.mem_Iio.mp ht2])]; linarith [Set.mem_Ioi.mp ht1])
    · have h0 : Tendsto (fun t : ℝ ↦ w + (t : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
        simpa using
          ((by fun_prop : ContinuousAt (fun t : ℝ ↦ w + (t : ℂ) * Complex.I) 0).tendsto.mono_left
            nhdsWithin_le_nhds)
      have hlim : Tendsto (fun t : ℝ ↦ ‖RIn (w + (t : ℂ) * Complex.I)‖) (𝓝[>] 0) (𝓝 ‖RIn w‖) :=
        hcont.tendsto.comp h0
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with t ht1 ht2
      exact hRIn_in_le _ (by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, him]
        rw [abs_of_neg (by linarith [Set.mem_Iio.mp ht2])]; linarith [Set.mem_Ioi.mp ht1])
  have hROut_eq_RIn_mul_inv (w : ℂ) (hw : w ∈ annularStrip r ε) : ROut w = RIn w * (G w)⁻¹ := by
    rw [hRIn_eq w hw, mul_assoc, Matrix.mul_nonsing_inv (G w)
      ((Matrix.isUnit_iff_isUnit_det (G w)).mp (hG_unit w hw)), mul_one]
  have hM_bdy_le : M_bdy ≤ 4 * d₀ := by
    have hinv_le : (1 - Δ)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hΔ_lt_one)]; linarith
    have hcoeff_le : K_out * Δ * (1 - Δ)⁻¹ ≤ 1 / 2 := by
      have h1 : K_out * Δ ≤ 1 / 4 := by
        calc K_out * Δ ≤ K_out * δ := mul_le_mul_of_nonneg_left hΔ_lt.le (by linarith)
          _ = 1 / 4 := by dsimp [δ]; field_simp [show K_out ≠ 0 by linarith]
      calc K_out * Δ * (1 - Δ)⁻¹ ≤ (1 / 4) * 2 :=
            mul_le_mul h1 hinv_le (by positivity) (by norm_num)
        _ = 1 / 2 := by norm_num
    have hbdy_pt : ∀ w : ℂ, |w.im| = r → ‖ROut w‖ ≤ 2 * d₀ + (1 / 2) * M_bdy := fun w hw ↦ by
      have hw_ann : w ∈ annularStrip r ε := by
        rw [mem_annularStrip, hw]; exact ⟨by linarith, by linarith⟩
      calc ‖ROut w‖
          = ‖RIn w * (G w)⁻¹‖ := by rw [hROut_eq_RIn_mul_inv w hw_ann]
        _ ≤ ‖RIn w‖ * ‖(G w)⁻¹‖ := norm_mul_le _ _
        _ ≤ (d₀ + K_out * M_bdy * Δ) * (1 - Δ)⁻¹ :=
            mul_le_mul (hRIn_bdy_le w hw) (hGinv_norm w hw_ann) (norm_nonneg _)
              (by positivity)
        _ = d₀ * (1 - Δ)⁻¹ + (K_out * Δ * (1 - Δ)⁻¹) * M_bdy := by ring
        _ ≤ d₀ * 2 + (1 / 2) * M_bdy :=
            add_le_add (mul_le_mul_of_nonneg_left hinv_le hd₀_pos.le)
              (mul_le_mul_of_nonneg_right hcoeff_le hM_nn)
        _ = 2 * d₀ + (1 / 2) * M_bdy := by ring
    have hne : ((fun w : ℂ ↦ ‖ROut w‖) '' {w : ℂ | |w.im| = r}).Nonempty :=
      ⟨‖ROut ((r : ℂ) * Complex.I)‖, (r : ℂ) * Complex.I, by simp [abs_of_pos hr], rfl⟩
    have hM_self : M_bdy ≤ 2 * d₀ + (1 / 2) * M_bdy := by
      refine csSup_le hne ?_; rintro _ ⟨w, hw, rfl⟩; exact hbdy_pt w hw
    linarith
  have hrep_z := modelRHP_cauchy_rep hε hεr hRHP hG_per hG_diff hRIn_an hROut_an hRIn_per
    hROut_per hRIn_in hROut_out hRIn_eq hz_ne
  have hdiff_eq : R z - Complex.exp (-Complex.I * z) • MInv - 1 =
      modelRHPLimitK r ROut G + Complex.stripBoundaryCauchy r F z := by
    rw [hrep_z]; abel
  rw [hdiff_eq]
  refine (norm_add_le _ _).trans ?_
  rcases lt_or_gt_of_ne hz_ne with hz_lt | hz_gt
  · have h1 : M_bdy * Δ + Cε * Real.exp (ε / 2) * M_bdy * Δ =
        (1 + Cε * Real.exp (ε / 2)) * M_bdy * Δ := by ring
    calc ‖modelRHPLimitK r ROut G‖ + ‖Complex.stripBoundaryCauchy r F z‖
        ≤ M_bdy * Δ + Cε * Real.exp (ε / 2) * M_bdy * Δ := add_le_add hk_le (hcauchy_in_le z hz_lt)
      _ = (1 + Cε * Real.exp (ε / 2)) * M_bdy * Δ := h1
      _ ≤ (1 + 3 * Cε * Real.exp (ε / 2)) * (4 * d₀) * Δ := by
          refine mul_le_mul_of_nonneg_right ?_ hΔ_nn
          exact mul_le_mul (by linarith [mul_pos hCε_pos (Real.exp_pos (ε / 2))]) hM_bdy_le hM_nn
            (by positivity)
      _ = η * Δ := rfl
  · have hcauchy_out_le : ‖Complex.stripBoundaryCauchy r F z‖ ≤ Cε * (3 * M_bdy * Δ) := by
      rw [Complex.stripBoundaryCauchy_eq_of_analytic_inward (r₀ := r - ε) (r'' := r - ε / 2)
        (r₁ := r + ε) (by linarith) (by linarith) (by linarith) (by linarith) hF_per hF_diff hz_gt]
      have hbot_int := intervalIntegrable_horiz_sub (y := r - ε / 2) hF_diff fun x ↦ by
        have him : ((x : ℂ) - ((r - ε / 2 : ℝ) : ℂ) * Complex.I).im = -(r - ε / 2) := by simp
        rw [mem_annularStrip, him, abs_neg, abs_of_pos (by linarith)]
        exact ⟨by linarith, by linarith⟩
      have htop_int := intervalIntegrable_horiz_add (y := r - ε / 2) hF_diff fun x ↦ by
        have him : ((x : ℂ) + ((r - ε / 2 : ℝ) : ℂ) * Complex.I).im = r - ε / 2 := by simp
        rw [mem_annularStrip, him, abs_of_pos (by linarith)]
        exact ⟨by linarith, by linarith⟩
      have hRIn_bd_top : sSup ((fun w : ℂ ↦ ‖RIn w‖) '' {w : ℂ | |w.im| = r}) ≤
          M_bdy * (1 + Δ) := by
        have hne : ((fun w : ℂ ↦ ‖RIn w‖) '' {w : ℂ | |w.im| = r}).Nonempty :=
          ⟨‖RIn ((r : ℂ) * Complex.I)‖, (r : ℂ) * Complex.I, by simp [abs_of_pos hr], rfl⟩
        refine csSup_le hne ?_; rintro _ ⟨w, hw, rfl⟩
        have hw_ann : w ∈ annularStrip r ε := by
          rw [mem_annularStrip, hw]; exact ⟨by linarith, by linarith⟩
        dsimp only; rw [hRIn_eq w hw_ann]
        exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_sSup_bdy hROut_bdd hw)
          (hG_norm w hw_ann) (norm_nonneg _) hM_nn)
      have hratio_le : (1 + Δ) * (1 - Δ)⁻¹ ≤ 3 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr hΔ_lt_one)]; linarith
      have hROut_in_bd (τ : ℂ) (hτ_ann : τ ∈ annularStrip r ε) (hτ_r : |τ.im| ≤ r) :
          ‖ROut τ‖ ≤ 3 * M_bdy := by
        have hRIn_τ : ‖RIn τ‖ ≤ M_bdy * (1 + Δ) :=
          (norm_le_sSup_abs_im_eq_of_analyticOnNhd_periodic hr hε hRIn_an hRIn_per hτ_r).trans
            hRIn_bd_top
        calc ‖ROut τ‖
            = ‖RIn τ * (G τ)⁻¹‖ := by rw [hROut_eq_RIn_mul_inv τ hτ_ann]
          _ ≤ ‖RIn τ‖ * ‖(G τ)⁻¹‖ := norm_mul_le _ _
          _ ≤ (M_bdy * (1 + Δ)) * (1 - Δ)⁻¹ :=
              mul_le_mul hRIn_τ (hGinv_norm τ hτ_ann) (norm_nonneg _) (by positivity)
          _ = M_bdy * ((1 + Δ) * (1 - Δ)⁻¹) := by ring
          _ ≤ M_bdy * 3 := mul_le_mul_of_nonneg_left hratio_le hM_nn
          _ = 3 * M_bdy := by ring
      have hbot_bd : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ‖F ((x : ℂ) - ((r - ε / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 3 * M_bdy * Δ := fun x _ ↦ by
        let τ : ℂ := (x : ℂ) - ((r - ε / 2 : ℝ) : ℂ) * Complex.I
        have hτ_abs : |τ.im| = r - ε / 2 := by
          have hτ_im : τ.im = -(r - ε / 2) := by simp [τ]
          rw [hτ_im, abs_neg, abs_of_pos (by linarith)]
        have hτ_ann : τ ∈ annularStrip r ε := by
          rw [mem_annularStrip, hτ_abs]; exact ⟨by linarith, by linarith⟩
        exact (norm_mul_le _ _).trans (mul_le_mul (hROut_in_bd τ hτ_ann (by linarith))
          (hΔ_ann τ hτ_ann) (norm_nonneg _) (by positivity))
      have htop_bd : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ‖F ((x : ℂ) + ((r - ε / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 3 * M_bdy * Δ := fun x _ ↦ by
        let τ : ℂ := (x : ℂ) + ((r - ε / 2 : ℝ) : ℂ) * Complex.I
        have hτ_abs : |τ.im| = r - ε / 2 := by simp [τ, abs_of_pos (by linarith : 0 < r - ε / 2)]
        have hτ_ann : τ ∈ annularStrip r ε := by
          rw [mem_annularStrip, hτ_abs]; exact ⟨by linarith, by linarith⟩
        exact (norm_mul_le _ _).trans (mul_le_mul (hROut_in_bd τ hτ_ann (by linarith))
          (hΔ_ann τ hτ_ann) (norm_nonneg _) (by positivity))
      have hdist_bot : ε / 2 ≤ |-(r - ε / 2) - z.im| := by
        rcases lt_abs.mp hz_gt with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hdist_top : ε / 2 ≤ |(r - ε / 2) - z.im| := by
        rcases lt_abs.mp hz_gt with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact (Complex.norm_stripBoundaryCauchy_le (half_pos hε) hdist_bot hdist_top hbot_int
        htop_int hbot_bd htop_bd).trans_eq rfl
    have hexp_ge : 1 ≤ Real.exp (ε / 2) := Real.one_le_exp (by linarith)
    calc ‖modelRHPLimitK r ROut G‖ + ‖Complex.stripBoundaryCauchy r F z‖
        ≤ M_bdy * Δ + Cε * (3 * M_bdy * Δ) := add_le_add hk_le hcauchy_out_le
      _ = (1 + 3 * Cε) * M_bdy * Δ := by ring
      _ ≤ (1 + 3 * Cε * Real.exp (ε / 2)) * (4 * d₀) * Δ := by
          refine mul_le_mul_of_nonneg_right ?_ hΔ_nn
          exact mul_le_mul (by nlinarith [hCε_pos]) hM_bdy_le hM_nn (by positivity)
      _ = η * Δ := rfl

/-- Strict inequality form of `aptekarev_modelRHP_bound` when
`0 < stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1)`. -/
theorem aptekarev_modelRHP_bound_lt {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (MInv : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ η > 0, ∃ δ > 0, δ < 1 ∧
      ∀ {G R : ℂ → Matrix (Fin 2) (Fin 2) ℂ},
        Function.Periodic G (2 * Real.pi) →
        (∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) (annularStrip r ε)) →
        BddAbove ((fun z ↦ ‖G z - 1‖) '' omegaStrip r ε) →
        0 < stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) →
        stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < δ →
        IsModelPeriodicRHP r MInv G R →
        ∀ z : ℂ, |z.im| ≠ r →
          ‖R z - Complex.exp (-Complex.I * z) • MInv - 1‖ <
            η * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) := by
  obtain ⟨η, hη, δ, hδ0, hδ1, hbd⟩ := aptekarev_modelRHP_bound hε hεr MInv
  refine ⟨η + 1, by linarith, δ, hδ0, hδ1,
    fun hper hdiff hbdd hpos hlt hRHP z hz ↦ ?_⟩
  have hle := hbd hper hdiff hbdd hlt hRHP z hz
  exact hle.trans_lt (by nlinarith)

/-! ### 3. Genuine-Carrier Section 4 Errata Witnesses (`Lemma 4.1` and `Theorem 4.2`) -/

private lemma nhdsWithin_im_gt_neBot_est (y₀ x : ℝ) :
    Filter.NeBot (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun η hη ↦
    ⟨(x : ℂ) + ((y₀ + η / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hη], by
      rw [dist_eq_norm, show ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
          ((x : ℂ) + ((y₀ + η / 2 : ℝ) : ℂ) * Complex.I) = -((η / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hη).le]
      linarith⟩

private lemma nhdsWithin_im_lt_neBot_est (y₀ x : ℝ) :
    Filter.NeBot (𝓝[{z : ℂ | z.im < y₀}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun η hη ↦
    ⟨(x : ℂ) + ((y₀ - η / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hη], by
      rw [dist_eq_norm, show ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
          ((x : ℂ) + ((y₀ - η / 2 : ℝ) : ℂ) * Complex.I) = ((η / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hη).le]
      linarith⟩

private lemma norm_otpModelJumpG_one_sub_one_le {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ omegaStrip (1 / 2) (1 / 4)) :
    ‖otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z - 1‖ ≤
      2 * Real.exp (-(2 * (n : ℝ) - 1) * (1 / 4)) := by
  let w₁ : ℂ → ℂ := fun _ ↦ (1 : ℂ)
  have h2n : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; ring
  have hpos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hC1 : szegoConst (fun x : ℝ ↦ (w₁ x).re) = 0 := szegoConst_one
  rcases hz with hz_up | hz_lo
  · have hz_im := (mem_rectStrip.mp hz_up).2
    have hznn : 0 ≤ z.im := by linarith [hz_im.1]
    have hDp : szegoDExtPlus w₁ 1 z = 1 := szegoDExtPlus_one (by linarith [hz_im.1])
    have hnorm : ‖otpModelJumpG w₁ 1 (1 / 2) n z - 1‖ =
        (1 / 2 : ℝ) * Real.exp (-(2 * (n : ℝ) - 1) * z.im) := by
      rw [matrix_norm_eq_max, otpModelJumpG_def, ite_eq_left hznn, hC1, hDp]
      simp only [w₁, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_pow, inv_one,
        Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, sub_self, sub_zero, norm_zero, zero_add, add_zero,
        norm_mul, (by norm_num : ‖(1 / 2 : ℂ)‖ = 1 / 2), Complex.norm_exp,
        show (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z).re =
          -((2 * n - 1 : ℕ) : ℝ) * z.im by simp [Complex.mul_re], h2n]
      rw [max_eq_left (by positivity)]
    rw [hnorm]
    exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by nlinarith [hz_im.1]))
      (Real.exp_pos _).le (by norm_num)
  · have hz_im := (mem_rectStrip.mp hz_lo).2
    have hzneg : z.im < 0 := by linarith [hz_im.2]
    have hDm : szegoDExtMinus w₁ 1 z = 1 := szegoDExtMinus_one (by linarith [hz_im.2])
    have hnorm : ‖otpModelJumpG w₁ 1 (1 / 2) n z - 1‖ =
        2 * Real.exp ((2 * (n : ℝ) - 1) * z.im) := by
      rw [matrix_norm_eq_max, otpModelJumpG_def,
        ite_eq_right_iff.mpr fun (h : 0 ≤ z.im) ↦ absurd hzneg h.not_gt, hDm]
      simp only [w₁, one_pow, inv_one, mul_one, Matrix.sub_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, sub_self,
        sub_zero, norm_zero, add_zero, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_exp,
        show (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z).re =
          ((2 * n - 1 : ℕ) : ℝ) * z.im by simp [Complex.mul_re], h2n]
      rw [max_eq_right (by positivity)]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hz_im.2])) (by norm_num)

private lemma bddAbove_omegaStrip_otpModelJumpG_one {n : ℕ} (hn : 1 ≤ n) :
    BddAbove ((fun z ↦ ‖otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z - 1‖) ''
      omegaStrip (1 / 2) (1 / 4)) :=
  ⟨2 * Real.exp (-(2 * (n : ℝ) - 1) * (1 / 4)), fun _ ⟨_, hz, h⟩ ↦
    h ▸ norm_otpModelJumpG_one_sub_one_le hn hz⟩

private lemma stripSupNorm_otpModelJumpG_one_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < stripSupNorm (omegaStrip (1 / 2) (1 / 4))
      (fun z ↦ otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z - 1) := by
  let w₁ : ℂ → ℂ := fun _ ↦ (1 : ℂ)
  let z₀ : ℂ := (Real.pi : ℂ) + (1 / 2 : ℝ) * Complex.I
  have hz₀_re : z₀.re ∈ Set.Ioo 0 (2 * Real.pi) := by
    simp only [z₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero]
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hz₀_im : z₀.im ∈ Set.Ioo ((1 / 2 : ℝ) - 1 / 4) (1 / 2 + 1 / 4) := by simp [z₀]
  have hz₀_mem : z₀ ∈ omegaStrip (1 / 2) (1 / 4) :=
    Or.inl (mem_rectStrip.mpr ⟨hz₀_re, hz₀_im⟩)
  have hDp : szegoDExtPlus w₁ 1 z₀ = 1 := szegoDExtPlus_one (by simp [z₀]; norm_num)
  have hC1 : szegoConst (fun x : ℝ ↦ (w₁ x).re) = 0 := szegoConst_one
  have h01_ne : (otpModelJumpG w₁ 1 (1 / 2) n z₀ - 1) 0 1 ≠ 0 := by
    rw [Matrix.sub_apply, otpModelJumpG_def, ite_eq_left (by simp [z₀]), hC1, hDp]
    simp only [w₁, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_pow, inv_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, sub_zero]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hpos : 0 < ‖otpModelJumpG w₁ 1 (1 / 2) n z₀ - 1‖ :=
    (norm_pos_iff.mpr h01_ne).trans_le (Matrix.norm_apply_le_linfty_opNorm _ 0 1)
  exact hpos.trans_le (le_csSup (bddAbove_omegaStrip_otpModelJumpG_one hn) ⟨z₀, hz₀_mem, rfl⟩)

private lemma stripSupNorm_otpModelJumpG_one_le {n : ℕ} (hn : 1 ≤ n) :
    stripSupNorm (omegaStrip (1 / 2) (1 / 4))
      (fun z ↦ otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z - 1) ≤
      2 * Real.exp (-(2 * (n : ℝ) - 1) * (1 / 4)) := by
  let z₀ : ℂ := (Real.pi : ℂ) + (1 / 2 : ℝ) * Complex.I
  have hz₀_mem : z₀ ∈ omegaStrip (1 / 2) (1 / 4) := Or.inl (mem_rectStrip.mpr
    ⟨by simp only [z₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero]
        exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩,
     by simp [z₀]⟩)
  exact csSup_le ⟨_, z₀, hz₀_mem, rfl⟩ fun _ ⟨_, hz, h⟩ ↦
    h ▸ norm_otpModelJumpG_one_sub_one_le hn hz

private lemma tendsto_stripSupNorm_otpModelJumpG_one :
    Tendsto (fun n : ℕ ↦ stripSupNorm (omegaStrip (1 / 2) (1 / 4))
        (fun z ↦ otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z - 1))
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun n : ℕ ↦ -(2 * (n : ℝ) - 1) * (1 / 4 : ℝ)) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ ↦ (-1 / 2 : ℝ) * (n : ℝ) + 1 / 4) atTop atBot :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (by norm_num)).atBot_add tendsto_const_nhds
    exact h1.congr fun n ↦ by ring
  have hexp : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(2 * (n : ℝ) - 1) * (1 / 4))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun n ↦ stripSupNorm_nonneg _ _)
    (Eventually.mono (Ici_mem_atTop 1) fun n hn ↦ stripSupNorm_otpModelJumpG_one_le hn)

private lemma exists_otpModelJumpG_one_small_norm {τ : ℝ} (hτ : 0 < τ) :
    ∃ n : ℕ, 2 ≤ n ∧
      Function.Periodic (otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n) (2 * Real.pi) ∧
      (∀ i j, DifferentiableOn ℂ
        (fun z ↦ otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z i j)
        (annularStrip (1 / 2) (1 / 4))) ∧
      BddAbove ((fun z ↦ ‖otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z - 1‖) ''
        omegaStrip (1 / 2) (1 / 4)) ∧
      (∀ z ∈ annularStrip (1 / 2) (1 / 4),
        IsUnit (otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z)) ∧
      0 < stripSupNorm (omegaStrip (1 / 2) (1 / 4))
        (fun z ↦ otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z - 1) ∧
      stripSupNorm (omegaStrip (1 / 2) (1 / 4))
        (fun z ↦ otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n z - 1) < τ ∧
      IsModelPeriodicRHP (1 / 2) (otpModelConstMInv (fun _ ↦ (1 : ℂ)))
        (otpModelJumpG (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n)
        (otpCanonModelSol (fun _ ↦ (1 : ℂ)) 1 (1 / 2) n) := by
  have hw : IsAnalyticPeriodicWeight (fun _ ↦ (1 : ℂ)) 1 := isAnalyticPeriodicWeight_one
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have hεr : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hrερ : (1 / 2 : ℝ) + 1 / 4 < 1 := by norm_num
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (tendsto_stripSupNorm_otpModelJumpG_one.eventually (Iio_mem_nhds hτ))
  let n : ℕ := max 2 N₀
  have hn2 : 2 ≤ n := le_max_left 2 N₀
  have hn1 : 1 ≤ n := by omega
  exact ⟨n, hn2, periodic_otpModelJumpG hw (1 / 2) n,
    differentiableOn_otpModelJumpG hw hε hεr hrερ n,
    bddAbove_omegaStrip_otpModelJumpG_one hn1,
    fun z hz ↦ isUnit_otpModelJumpG hw hε hεr hrερ n z hz,
    stripSupNorm_otpModelJumpG_one_pos hn1,
    hN₀ n (le_max_right 2 N₀),
    isModelPeriodicRHP_otpCanonModelSol hw (by norm_num) (by norm_num) hn2⟩

/-- Genuine-carrier refutation of Lemma 4.1 (`(4.1)`, `line 990`) as literally printed: on the
analytic periodic weight `w ≡ 1` (`ρ = 1`, `r = 1/2`, `ε = 1/4`), for sufficiently large `n ≥ 2`
the `(3.36)` jump `otpModelJumpG w ρ r n` and canonical model solution `otpCanonModelSol w ρ r n`
satisfy `IsModelPeriodicRHP` with `‖modelRHPLimitK r ROut G‖ ≤ 1/8 < 1/2`, so
`modelRHPLimitK r ROut G ≠ -(1/2) • 1` for every analytic outer extension `ROut`. -/
theorem not_lemma_4_1_as_printed :
    let w : ℂ → ℂ := fun _ ↦ (1 : ℂ)
    let ρ : ℝ := 1
    let r : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    let MInv : Matrix (Fin 2) (Fin 2) ℂ := otpModelConstMInv w
    ∃ n : ℕ, 2 ≤ n ∧
      IsAnalyticPeriodicWeight w ρ ∧ 0 < ε ∧ ε < r ∧ r + ε < ρ ∧
      let G := otpModelJumpG w ρ r n
      let R := otpCanonModelSol w ρ r n
      IsModelPeriodicRHP r MInv G R ∧
      (∃ ROut : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
        AnalyticOnNhd ℂ ROut {z : ℂ | r - ε < |z.im|} ∧
        Function.Periodic ROut (2 * Real.pi) ∧
        (∀ z : ℂ, r < |z.im| → ROut z = R z) ∧
        modelRHPLimitK r ROut G ≠ -(1 / 2 : ℂ) • 1) ∧
      ∀ ROut : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
        AnalyticOnNhd ℂ ROut {z : ℂ | r - ε < |z.im|} →
        Function.Periodic ROut (2 * Real.pi) →
        (∀ z : ℂ, r < |z.im| → ROut z = R z) →
        modelRHPLimitK r ROut G ≠ -(1 / 2 : ℂ) • 1 := by
  let w : ℂ → ℂ := fun _ ↦ (1 : ℂ)
  let ρ : ℝ := 1
  let r : ℝ := 1 / 2
  let ε : ℝ := 1 / 4
  let MInv : Matrix (Fin 2) (Fin 2) ℂ := otpModelConstMInv w
  have hw : IsAnalyticPeriodicWeight w ρ := isAnalyticPeriodicWeight_one
  have hε : 0 < ε := by norm_num
  have hεr : ε < r := by norm_num
  have hrερ : r + ε < ρ := by norm_num
  have hr : 0 < r := by norm_num
  obtain ⟨η₀, hη₀, δ₀, hδ₀, _, hbd⟩ := aptekarev_modelRHP_bound hε hεr MInv
  let τ : ℝ := min δ₀ (1 / (4 * η₀))
  have hτ : 0 < τ := lt_min hδ₀ (by positivity)
  obtain ⟨n, hn2, hG_per, hG_diff, _, hG_unit, _, hΔ_lt, hRHP⟩ :=
    exists_otpModelJumpG_one_small_norm hτ
  let G := otpModelJumpG w ρ r n
  let R := otpCanonModelSol w ρ r n
  have hΔ_δ : stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < δ₀ :=
    hΔ_lt.trans_le (min_le_left _ _)
  have hΔ_η : η₀ * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < 1 / 4 := by
    have hlt := hΔ_lt.trans_le (min_le_right _ _)
    calc η₀ * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < η₀ * (1 / (4 * η₀)) :=
          mul_lt_mul_of_pos_left hlt hη₀
      _ = 1 / 4 := by field_simp
  have hG_bdd : BddAbove ((fun z ↦ ‖G z - 1‖) '' omegaStrip r ε) :=
    bddAbove_omegaStrip_otpModelJumpG_one (by omega)
  obtain ⟨RIn, ROut₀, hRIn_an, hROut₀_an, hRIn_per, hROut₀_per, _, _, hROut₀_out, _,
      hRIn_eq, _⟩ := exists_analytic_extensions_of_isModelPeriodicRHP hε hεr hRHP hG_per
      hG_diff hG_unit
  obtain ⟨A, hA⟩ := exists_cusp_limit_of_isModelPeriodicRHP hr hRHP
  have hk_ne : ∀ ROut : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      AnalyticOnNhd ℂ ROut {z : ℂ | r - ε < |z.im|} →
      Function.Periodic ROut (2 * Real.pi) →
      (∀ z : ℂ, r < |z.im| → ROut z = R z) →
      modelRHPLimitK r ROut G ≠ -(1 / 2 : ℂ) • 1 := by
    intro ROut hROut_an hROut_per hROut_out heq
    have hROut_eq_top (x : ℝ) :
        ROut ((x : ℂ) + (r : ℂ) * Complex.I) = ROut₀ ((x : ℂ) + (r : ℂ) * Complex.I) := by
      have : Filter.NeBot (𝓝[{z : ℂ | r < z.im}] ((x : ℂ) + (r : ℂ) * Complex.I)) :=
        nhdsWithin_im_gt_neBot_est r x
      have hmem : (x : ℂ) + (r : ℂ) * Complex.I ∈ {z : ℂ | r - ε < |z.im|} := by
        simp [abs_of_pos hr, hε]
      have h1 : Tendsto R (𝓝[{z : ℂ | r < z.im}] ((x : ℂ) + (r : ℂ) * Complex.I))
          (𝓝 (ROut ((x : ℂ) + (r : ℂ) * Complex.I))) :=
        ((hROut_an _ hmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Eventually.mono self_mem_nhdsWithin fun z hz ↦
            hROut_out z (lt_of_lt_of_le hz (le_abs_self _)))
      have h2 : Tendsto R (𝓝[{z : ℂ | r < z.im}] ((x : ℂ) + (r : ℂ) * Complex.I))
          (𝓝 (ROut₀ ((x : ℂ) + (r : ℂ) * Complex.I))) :=
        ((hROut₀_an _ hmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Eventually.mono self_mem_nhdsWithin fun z hz ↦
            hROut₀_out z (lt_of_lt_of_le hz (le_abs_self _)))
      exact tendsto_nhds_unique h1 h2
    have hROut_eq_bot (x : ℝ) :
        ROut ((x : ℂ) - (r : ℂ) * Complex.I) = ROut₀ ((x : ℂ) - (r : ℂ) * Complex.I) := by
      have hp : (x : ℂ) - (r : ℂ) * Complex.I = (x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have : Filter.NeBot (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) - (r : ℂ) * Complex.I)) := by
        simpa [hp] using nhdsWithin_im_lt_neBot_est (-r) x
      have hmem : (x : ℂ) - (r : ℂ) * Complex.I ∈ {z : ℂ | r - ε < |z.im|} := by
        simp [abs_of_pos hr, hε]
      have h1 : Tendsto R (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) - (r : ℂ) * Complex.I))
          (𝓝 (ROut ((x : ℂ) - (r : ℂ) * Complex.I))) :=
        ((hROut_an _ hmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Eventually.mono self_mem_nhdsWithin fun z hz ↦
            hROut_out z (lt_of_lt_of_le (by linarith [show z.im < -r from hz]) (neg_le_abs _)))
      have h2 : Tendsto R (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) - (r : ℂ) * Complex.I))
          (𝓝 (ROut₀ ((x : ℂ) - (r : ℂ) * Complex.I))) :=
        ((hROut₀_an _ hmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Eventually.mono self_mem_nhdsWithin fun z hz ↦
            hROut₀_out z (lt_of_lt_of_le (by linarith [show z.im < -r from hz]) (neg_le_abs _)))
      exact tendsto_nhds_unique h1 h2
    have hK_eq : modelRHPLimitK r ROut G = modelRHPLimitK r ROut₀ G := by
      rw [modelRHPLimitK_def, modelRHPLimitK_def, Complex.stripBoundaryIntegral_def,
        Complex.stripBoundaryIntegral_def]
      congr 1; congr 1
      · exact intervalIntegral.integral_congr fun x _ ↦ by rw [hROut_eq_bot x]
      · exact intervalIntegral.integral_congr fun x _ ↦ by rw [hROut_eq_top x]
    have hK_eval := modelRHPLimitK_eq hε hεr hRHP.2.2.2.2 hA hRIn_an hROut₀_an hRIn_per hROut₀_per
      hROut₀_out hRIn_eq
    have hA_bd : ‖A - 1‖ ≤ 1 / 4 := by
      have : Filter.NeBot (Filter.comap Complex.im Filter.atTop) :=
        Filter.comap_neBot fun s hs ↦
          let ⟨y, hy⟩ := Filter.eventually_atTop.mp hs
          ⟨(y : ℂ) * Complex.I, by simpa using hy y le_rfl⟩
      have hlim_norm : Tendsto (fun z : ℂ ↦ ‖R z - Complex.exp (-Complex.I * z) • MInv - 1‖)
          (Filter.comap Complex.im Filter.atTop) (𝓝 ‖A - 1‖) :=
        (hA.sub tendsto_const_nhds).norm
      refine le_of_tendsto hlim_norm ?_
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop r)] with z (hz : r < z.im)
      have hz_ne : |z.im| ≠ r := (lt_of_lt_of_le hz (le_abs_self _)).ne'
      exact (hbd hG_per hG_diff hG_bdd hΔ_δ hRHP z hz_ne).trans hΔ_η.le
    have hk_norm : ‖modelRHPLimitK r ROut G‖ ≤ 1 / 8 := by
      rw [hK_eq, hK_eval, norm_smul, (by norm_num : ‖(1 / 2 : ℂ)‖ = 1 / 2)]
      linarith
    have hhalf_norm : ‖-(1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 / 2 := by
      rw [norm_smul, matrix_norm_one, mul_one, norm_neg, (by norm_num : ‖(1 / 2 : ℂ)‖ = 1 / 2)]
    rw [heq, hhalf_norm] at hk_norm
    norm_num at hk_norm
  exact ⟨n, hn2, hw, hε, hεr, hrερ, hRHP,
    ⟨ROut₀, hROut₀_an, hROut₀_per, hROut₀_out, hk_ne ROut₀ hROut₀_an hROut₀_per hROut₀_out⟩,
    hk_ne⟩

/-- Non-strict (`≤`) genuine-carrier refutation of Theorem 4.2 (`(4.5)`, `line 1064`) as literally
printed: on `w ≡ 1` (`ρ = 1`, `r = 1/2`, `ε = 1/4`), for every `η > 0` and `δ > 0` there exists
`n ≥ 2` such that `G = otpModelJumpG w ρ r n` satisfies `0 < ‖G - 1‖_{Ω_ε} < δ`,
`R = otpCanonModelSol w ρ r n` solves `IsModelPeriodicRHP`, and at `z = 0` (`|z.im| ≠ r`) the
printed `-(1/2) • 1` shift gives `‖R 0 - exp 0 • MInv - (1/2) • 1‖ > 1/4 > η * ‖G - 1‖_{Ω_ε}`.
-/
theorem not_theorem_4_2_as_printed_le :
    let w : ℂ → ℂ := fun _ ↦ (1 : ℂ)
    let ρ : ℝ := 1
    let r : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    let MInv : Matrix (Fin 2) (Fin 2) ℂ := otpModelConstMInv w
    IsAnalyticPeriodicWeight w ρ ∧ 0 < ε ∧ ε < r ∧ r + ε < ρ ∧
      ∀ η > 0, ∀ δ > 0, ∃ n : ℕ, 2 ≤ n ∧
        let G := otpModelJumpG w ρ r n
        let R := otpCanonModelSol w ρ r n
        Function.Periodic G (2 * Real.pi) ∧
        (∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) (annularStrip r ε)) ∧
        BddAbove ((fun z ↦ ‖G z - 1‖) '' omegaStrip r ε) ∧
        0 < stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) ∧
        stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < δ ∧
        IsModelPeriodicRHP r MInv G R ∧
        ∃ z : ℂ, |z.im| ≠ r ∧
          ¬ (‖R z - Complex.exp (-Complex.I * z) • MInv - (1 / 2 : ℂ) • 1‖ ≤
            η * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1)) := by
  let w : ℂ → ℂ := fun _ ↦ (1 : ℂ)
  let ρ : ℝ := 1
  let r : ℝ := 1 / 2
  let ε : ℝ := 1 / 4
  let MInv : Matrix (Fin 2) (Fin 2) ℂ := otpModelConstMInv w
  have hw : IsAnalyticPeriodicWeight w ρ := isAnalyticPeriodicWeight_one
  have hε : 0 < ε := by norm_num
  have hεr : ε < r := by norm_num
  have hrερ : r + ε < ρ := by norm_num
  refine ⟨hw, hε, hεr, hrερ, fun η hη δ hδ ↦ ?_⟩
  obtain ⟨η₀, hη₀, δ₀, hδ₀, _, hbd⟩ := aptekarev_modelRHP_bound hε hεr MInv
  let τ : ℝ := min δ₀ (min δ (min (1 / (4 * η₀)) (1 / (4 * η))))
  have hτ : 0 < τ := lt_min hδ₀ (lt_min hδ (lt_min (by positivity) (by positivity)))
  obtain ⟨n, hn2, hG_per, hG_diff, hG_bdd, _, hG_pos, hΔ_lt, hRHP⟩ :=
    exists_otpModelJumpG_one_small_norm hτ
  let G := otpModelJumpG w ρ r n
  let R := otpCanonModelSol w ρ r n
  have hΔ_δ₀ : stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < δ₀ :=
    hΔ_lt.trans_le (min_le_left _ _)
  have hΔ_δ : stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < δ :=
    hΔ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ_η₀ : η₀ * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < 1 / 4 := by
    have hlt := hΔ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    calc η₀ * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < η₀ * (1 / (4 * η₀)) :=
          mul_lt_mul_of_pos_left hlt hη₀
      _ = 1 / 4 := by field_simp
  have hΔ_η : η * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < 1 / 4 := by
    have hlt := hΔ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
    calc η * stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1) < η * (1 / (4 * η)) :=
          mul_lt_mul_of_pos_left hlt hη
      _ = 1 / 4 := by field_simp
  refine ⟨n, hn2, hG_per, hG_diff, hG_bdd, hG_pos, hΔ_δ, hRHP, 0, by simp, fun hle ↦ ?_⟩
  have h0_bd : ‖R 0 - Complex.exp (-Complex.I * 0) • MInv - 1‖ < 1 / 4 :=
    (hbd hG_per hG_diff hG_bdd hΔ_δ₀ hRHP 0 (by simp [r])).trans_lt hΔ_η₀
  have hdiff_id : (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (R 0 - Complex.exp (-Complex.I * 0) • MInv - (1 / 2 : ℂ) • 1) -
        (R 0 - Complex.exp (-Complex.I * 0) • MInv - 1) := by
    module
  have hhalf_norm : ‖(1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 / 2 := by
    rw [norm_smul, matrix_norm_one, mul_one, (by norm_num : ‖(1 / 2 : ℂ)‖ = 1 / 2)]
  have htri : ‖(1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
      ‖R 0 - Complex.exp (-Complex.I * 0) • MInv - (1 / 2 : ℂ) • 1‖ +
        ‖R 0 - Complex.exp (-Complex.I * 0) • MInv - 1‖ := by
    conv_lhs => rw [hdiff_id]
    exact norm_sub_le (R 0 - Complex.exp (-Complex.I * 0) • MInv - (1 / 2 : ℂ) • 1)
      (R 0 - Complex.exp (-Complex.I * 0) • MInv - 1)
  linarith

/-- Strict (`<`) genuine-carrier refutation of Theorem 4.2 (`(4.5)`, `line 1064`) as literally
printed, retaining `0 < stripSupNorm (omegaStrip r ε) (fun z ↦ G z - 1)`. -/
theorem not_theorem_4_2_as_printed :
    let w : ℂ → ℂ := fun _ ↦ (1 : ℂ)
    IsAnalyticPeriodicWeight w 1 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) + 1 / 4 < 1 ∧
      ∀ η > 0, ∀ δ > 0, ∃ n : ℕ, 2 ≤ n ∧
        let G := otpModelJumpG w 1 (1 / 2) n
        let R := otpCanonModelSol w 1 (1 / 2) n
        Function.Periodic G (2 * Real.pi) ∧
        (∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) (annularStrip (1 / 2) (1 / 4))) ∧
        BddAbove ((fun z ↦ ‖G z - 1‖) '' omegaStrip (1 / 2) (1 / 4)) ∧
        0 < stripSupNorm (omegaStrip (1 / 2) (1 / 4)) (fun z ↦ G z - 1) ∧
        stripSupNorm (omegaStrip (1 / 2) (1 / 4)) (fun z ↦ G z - 1) < δ ∧
        IsModelPeriodicRHP (1 / 2) (otpModelConstMInv w) G R ∧
        ∃ z : ℂ, |z.im| ≠ (1 / 2 : ℝ) ∧
          ¬ (‖R z - Complex.exp (-Complex.I * z) • otpModelConstMInv w - (1 / 2 : ℂ) • 1‖ <
            η * stripSupNorm (omegaStrip (1 / 2) (1 / 4)) (fun z ↦ G z - 1)) := by
  obtain ⟨hw, hε, hεr, hrερ, hmain⟩ := not_theorem_4_2_as_printed_le
  refine ⟨hw, hε, hεr, hrερ, fun η hη δ hδ ↦ ?_⟩
  obtain ⟨n, hn, h1, h2, h3, h4, h5, h6, z, hz1, hz2⟩ := hmain η hη δ hδ
  exact ⟨n, hn, h1, h2, h3, h4, h5, h6, z, hz1, fun hlt ↦ hz2 hlt.le⟩

end Papers.arxiv_2103_03601

end
