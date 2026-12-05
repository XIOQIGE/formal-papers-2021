module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Biswas, Sayantan Maity, Abhijit
   Banerjee, "On transcendental meromorphic solutions of certain types of differential
   equations", arXiv:2103.14893, https://arxiv.org/abs/2103.14893. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14893.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Papers.arxiv_2103_14893.Elimination

/-!
# Rationality Transfer, Finite Order, and Exponential Substitution for `arXiv:2103.14893`

Algebraic rationality preservation for `lhsTerm`, finite Nevanlinna order of meromorphic solutions
with finitely many poles to Equation (2.1), and substitution of the rational-exponential form
`q(z) * exp(Q(z))` into Equation (2.1).

## Main declarations

* `Papers.arxiv_2103_14893.isRationalFunction_evalRatDiffPoly`: rational differential polynomials
  preserve rationality.
* `Papers.arxiv_2103_14893.isRationalFunction_lhsTerm`: `lhsTerm` preserves rationality.
* `Papers.arxiv_2103_14893.isFiniteNevanlinnaOrder_of_satisfiesEq21`: every meromorphic solution
  of Equation (2.1) with finitely many poles and `deg P_d < n` has finite Nevanlinna order.
* `Papers.arxiv_2103_14893.exists_exp_poly_eq_of_eq_evalRatFunc_mul_cexp_poly`: substitution of
  `q * exp ∘ Q` into Equation (2.1).

## Source correspondence

* `main.tex` (`arXiv:2103.14893`):
  - Section 4 (`Case I`, `Case II`): `isRationalFunction_lhsTerm`,
    `isFiniteNevanlinnaOrder_of_satisfiesEq21`.
  - Eq. `(4.23)`, `(4.31)`, `(4.38)`, `(4.50)`:
    `exists_exp_poly_eq_of_eq_evalRatFunc_mul_cexp_poly`.
-/

public noncomputable section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution
open scoped ENNReal

namespace Papers.arxiv_2103_14893

private lemma codiscrete_deriv_eq'' {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    deriv f =ᶠ[codiscrete ℂ] deriv g :=
  mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦
    Filter.EventuallyEq.nhdsNE_deriv (mem_codiscrete_iff_forall_mem_nhdsNE.mp h z)

private lemma codiscrete_iteratedDeriv_eq'' (m : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    iteratedDeriv m f =ᶠ[codiscrete ℂ] iteratedDeriv m g := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact codiscrete_deriv_eq'' ih

private def ratFuncIterDeriv : ℕ → RatFunc ℂ → RatFunc ℂ
  | 0, r => r
  | m + 1, r => ratFuncDeriv (ratFuncIterDeriv m r)

private lemma iteratedDeriv_evalRatFunc_eventuallyEq (m : ℕ) (r : RatFunc ℂ) :
    iteratedDeriv m (evalRatFunc r) =ᶠ[codiscrete ℂ] evalRatFunc (ratFuncIterDeriv m r) := by
  induction m with
  | zero => filter_upwards with z; simp [ratFuncIterDeriv]
  | succ m ih =>
    rw [iteratedDeriv_succ, ratFuncIterDeriv]
    exact (codiscrete_deriv_eq'' ih).trans (evalRatFunc_ratFuncDeriv_eventuallyEq _)

private lemma evalRatFunc_finset_prod' {ι : Type*} (s : Finset ι) (g : ι → RatFunc ℂ) :
    evalRatFunc (∏ i ∈ s, g i) =ᶠ[codiscrete ℂ] fun z ↦ ∏ i ∈ s, evalRatFunc (g i) z := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards with z; simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    filter_upwards [evalRatFunc_mul_eventuallyEq (g a) (∏ i ∈ t, g i), ih] with z h1 h2
    rw [h1, h2, Finset.prod_insert ha]

private lemma evalRatFunc_pow' (r : RatFunc ℂ) (n : ℕ) :
    evalRatFunc (r ^ n) =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc r z ^ n := by
  induction n with
  | zero => filter_upwards with z; simp
  | succ n ih =>
    rw [pow_succ]
    filter_upwards [evalRatFunc_mul_eventuallyEq (r ^ n) r, ih] with z h1 h2
    rw [h1, h2, pow_succ]

private lemma evalRatFunc_finset_sum' {ι : Type*} (s : Finset ι) (g : ι → RatFunc ℂ) :
    evalRatFunc (∑ i ∈ s, g i) =ᶠ[codiscrete ℂ] fun z ↦ ∑ i ∈ s, evalRatFunc (g i) z := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards with z; simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [evalRatFunc_add_eventuallyEq (g a) (∑ i ∈ t, g i), ih] with z h1 h2
    rw [h1, h2, Finset.sum_insert ha]

/-- Evaluating a rational differential polynomial `Q` on a rational function yields a rational
function. -/
theorem isRationalFunction_evalRatDiffPoly (Q : MvPolynomial ℕ (RatFunc ℂ)) {f : ℂ → ℂ}
    (hf : IsRationalFunction f) : IsRationalFunction (evalRatDiffPoly Q f) := by
  rw [isRationalFunction_def] at hf ⊢
  obtain ⟨r, hr⟩ := hf
  let termRat (d : ℕ →₀ ℕ) : RatFunc ℂ :=
    Q.coeff d * ∏ i ∈ d.support, ratFuncIterDeriv i r ^ d i
  refine ⟨∑ d ∈ Q.support, termRat d, ?_⟩
  have hev_it : ∀ i : ℕ, iteratedDeriv i f =ᶠ[codiscrete ℂ] evalRatFunc (ratFuncIterDeriv i r) :=
    fun i ↦ (codiscrete_iteratedDeriv_eq'' i hr).trans (iteratedDeriv_evalRatFunc_eventuallyEq i r)
  have hev_term : ∀ d ∈ Q.support,
      (fun z ↦ evalRatFunc (Q.coeff d) z * ∏ i ∈ d.support, iteratedDeriv i f z ^ d i)
        =ᶠ[codiscrete ℂ] evalRatFunc (termRat d) := fun d _ ↦ by
    filter_upwards [evalRatFunc_mul_eventuallyEq (Q.coeff d)
        (∏ i ∈ d.support, ratFuncIterDeriv i r ^ d i),
      evalRatFunc_finset_prod' d.support (fun i ↦ ratFuncIterDeriv i r ^ d i),
      (eventually_all_finset d.support).mpr fun i _ ↦ hev_it i,
      (eventually_all_finset d.support).mpr fun i _ ↦ evalRatFunc_pow' (ratFuncIterDeriv i r) (d i)]
      with z hmul hprod hit hpow
    rw [hmul, hprod]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hit i hi, ← hpow i hi]
  filter_upwards [evalRatFunc_finset_sum' Q.support termRat,
    (eventually_all_finset Q.support).mpr hev_term] with z hsum ht
  rw [hsum, evalRatDiffPoly_def]
  exact Finset.sum_congr rfl fun d hd ↦ ht d hd

/-- If `f` is a rational function, then `lhsTerm a P n f` is also a rational function. -/
theorem isRationalFunction_lhsTerm (a : ℂ) (P : MvPolynomial ℕ (RatFunc ℂ)) (n : ℕ)
    {f : ℂ → ℂ} (hf : IsRationalFunction f) :
    IsRationalFunction (lhsTerm a P n f) := by
  obtain ⟨r₁, hr₁⟩ := (isRationalFunction_def _).mp
    (isRationalFunction_evalRatDiffPoly (leadingDiffPoly a n) hf)
  obtain ⟨r₂, hr₂⟩ := (isRationalFunction_def _).mp (isRationalFunction_evalRatDiffPoly P hf)
  refine (isRationalFunction_def _).mpr ⟨r₁ + r₂, ?_⟩
  filter_upwards [evalRatDiffPoly_leadingDiffPoly_eventuallyEq a n f, hr₁, hr₂,
    evalRatFunc_add_eventuallyEq r₁ r₂] with z hlead h1 h2 hadd
  rw [lhsTerm_def, ← hlead, h1, h2, ← hadd]

private lemma circleAverage_mono_codiscreteWithin' {f₁ f₂ : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf₁ : CircleIntegrable f₁ 0 r) (hf₂ : CircleIntegrable f₂ 0 r)
    (h : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), f₁ z ≤ f₂ z) :
    circleAverage f₁ 0 r ≤ circleAverage f₂ 0 r := by
  have heq : f₁ =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] fun z ↦ min (f₁ z) (f₂ z) :=
    h.mono fun _ hz ↦ (min_eq_left hz).symm
  rw [circleAverage_congr_codiscreteWithin heq hr]
  exact circleAverage_mono (hf₁.congr_codiscreteWithin heq) hf₂ fun _ _ ↦ min_le_right _ _

private lemma exists_poly_norm_bound (Q : ℂ[X]) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, ‖Q.eval z‖ ≤ C * (1 + ‖z‖ ^ Q.natDegree) := by
  let C : ℝ := ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖ + 1
  refine ⟨C, by positivity, fun z ↦ ?_⟩
  rw [Q.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ‖z‖ ^ Q.natDegree ≤ 1 + ‖z‖ ^ Q.natDegree := le_add_of_nonneg_left zero_le_one
  have hterm : ∀ i ∈ Finset.range (Q.natDegree + 1),
      ‖Q.coeff i * z ^ i‖ ≤ ‖Q.coeff i‖ * (1 + ‖z‖ ^ Q.natDegree) := fun i hi ↦ by
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_or_gt ‖z‖ 1 with hz1 | hz1
    · exact (pow_le_one₀ (norm_nonneg _) hz1).trans
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
    · have hi_le : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (pow_le_pow_right₀ hz1.le hi_le).trans h1
  calc ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖ * (1 + ‖z‖ ^ Q.natDegree) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * (1 + ‖z‖ ^ Q.natDegree) := by
        rw [← Finset.sum_mul]
    _ ≤ C * (1 + ‖z‖ ^ Q.natDegree) := by
        gcongr
        dsimp only [C]
        linarith

private lemma exists_proximity_evalRatFunc_linear_log_bound (r : RatFunc ℂ) :
    ∃ M ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∀ s : ℝ, 1 ≤ s →
      proximity (evalRatFunc r) ⊤ s ≤ M * Real.log s + C₀ := by
  obtain ⟨M, hM_pos, hM⟩ := (isBigO_characteristic_evalRatFunc_log r).exists_pos
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hM.bound
  let R₁ : ℝ := max 1 R₀
  have hR₁1 : 1 ≤ R₁ := le_max_left 1 R₀
  have hR₁R₀ : R₀ ≤ R₁ := le_max_right 1 R₀
  have hM_nn : 0 ≤ M := hM_pos.le
  have hlogR₁_nn : 0 ≤ Real.log R₁ := Real.log_nonneg hR₁1
  refine ⟨M, hM_nn, M * Real.log R₁, mul_nonneg hM_nn hlogR₁_nn, fun s hs ↦ ?_⟩
  have hprox_le_char : proximity (evalRatFunc r) ⊤ s ≤ characteristic (evalRatFunc r) ⊤ s := by
    have hN_nn : 0 ≤ logCounting (evalRatFunc r) ⊤ s := logCounting_nonneg hs
    have hT_def : characteristic (evalRatFunc r) ⊤ s =
        proximity (evalRatFunc r) ⊤ s + logCounting (evalRatFunc r) ⊤ s := rfl
    linarith
  rcases le_or_gt s R₁ with hsR₁ | hR₁s
  · have hmono := characteristic_monotoneOn (meromorphic_evalRatFunc r)
      (zero_lt_one.trans_le hs) (zero_lt_one.trans_le hR₁1) hsR₁
    have hbR₁ := hR₀ R₁ hR₁R₀
    rw [Real.norm_of_nonneg (characteristic_nonneg hR₁1), Real.norm_of_nonneg hlogR₁_nn] at hbR₁
    have hlog_s_nn : 0 ≤ Real.log s := Real.log_nonneg hs
    linarith [mul_nonneg hM_nn hlog_s_nn]
  · have hb_s := hR₀ s (hR₁R₀.trans hR₁s.le)
    rw [Real.norm_of_nonneg (characteristic_nonneg hs),
      Real.norm_of_nonneg (Real.log_nonneg hs)] at hb_s
    linarith [mul_nonneg hM_nn hlogR₁_nn]

private lemma exists_proximity_expRatSum_bound {k : ℕ} (p : Fin k → RatFunc ℂ) (α : Fin k → ℂ[X]) :
    let η : ℕ := max 1 (Finset.univ.sup fun i : Fin k ↦ (α i).natDegree)
    ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ r : ℝ, 1 ≤ r →
      proximity (expRatSum p α) ⊤ r ≤ A * r ^ η + B * Real.log r + B := by
  intro η
  have hη1 : 1 ≤ η := le_max_left 1 _
  have hterm : ∀ i : Fin k, ∃ Aᵢ ≥ (0 : ℝ), ∃ Mᵢ ≥ (0 : ℝ), ∃ Cᵢ₀ ≥ (0 : ℝ),
      ∀ r : ℝ, 1 ≤ r →
        proximity (fun z ↦ evalRatFunc (p i) z * Complex.exp ((α i).eval z)) ⊤ r ≤
          Aᵢ * r ^ η + Mᵢ * Real.log r + Cᵢ₀ := fun i ↦ by
    obtain ⟨Cᵢ, hCᵢ_pos, hCᵢ⟩ := exists_poly_norm_bound (α i)
    obtain ⟨Mᵢ, hMᵢ, Cᵢ₀, hCᵢ₀, hprox_p⟩ := exists_proximity_evalRatFunc_linear_log_bound (p i)
    have hexp_mero : Meromorphic (fun z ↦ Complex.exp ((α i).eval z)) := fun z ↦
      ((Complex.differentiable_exp.comp (α i).differentiable).analyticAt z).meromorphicAt
    refine ⟨2 * Cᵢ, by positivity, Mᵢ, hMᵢ, Cᵢ₀, hCᵢ₀, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hdeg_le : (α i).natDegree ≤ η :=
      (Finset.le_sup (f := fun j : Fin k ↦ (α j).natDegree) (Finset.mem_univ i)).trans
        (le_max_right 1 _)
    have hexp_prox : proximity (fun z ↦ Complex.exp ((α i).eval z)) ⊤ r ≤
        (2 * Cᵢ) * r ^ η := by
      rw [proximity_top]
      refine Real.circleAverage_mono_on_of_le_circle
        hexp_mero.meromorphicOn.circleIntegrable_posLog_norm fun z hz ↦ ?_
      have hzr : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
      rw [Complex.norm_exp]
      rcases le_or_gt ((α i).eval z).re 0 with hre | hre
      · rw [(posLog_eq_zero_iff _).mpr (by
          rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr hre)]
        positivity
      · rw [posLog_eq_log (by
            rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp hre.le),
          Real.log_exp]
        have h1 : ((α i).eval z).re ≤ Cᵢ * (1 + r ^ (α i).natDegree) :=
          (Complex.re_le_norm _).trans ((hCᵢ z).trans_eq (by rw [hzr]))
        have h2 : (1 : ℝ) + r ^ (α i).natDegree ≤ 2 * r ^ η := by
          have hpow1 : (1 : ℝ) ≤ r ^ η := one_le_pow₀ hr
          have hpow2 : r ^ (α i).natDegree ≤ r ^ η := pow_le_pow_right₀ hr hdeg_le
          linarith
        nlinarith [hCᵢ_pos]
    have hmul_le := proximity_mul_top_le (meromorphic_evalRatFunc (p i)) hexp_mero r
    have hp_le := hprox_p r hr
    change proximity (fun z ↦ evalRatFunc (p i) z * Complex.exp ((α i).eval z)) ⊤ r ≤
      proximity (evalRatFunc (p i)) ⊤ r + proximity (fun z ↦ Complex.exp ((α i).eval z)) ⊤ r
      at hmul_le
    linarith
  choose Aᵢ hAᵢ Mᵢ hMᵢ Cᵢ₀ hCᵢ₀ hterm_bd using hterm
  let A : ℝ := ∑ i : Fin k, Aᵢ i
  let B : ℝ := (∑ i : Fin k, Mᵢ i) + (∑ i : Fin k, Cᵢ₀ i) + (k : ℝ)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ hAᵢ i
  have hM_nn : 0 ≤ ∑ i : Fin k, Mᵢ i := Finset.sum_nonneg fun i _ ↦ hMᵢ i
  have hC₀_nn : 0 ≤ ∑ i : Fin k, Cᵢ₀ i := Finset.sum_nonneg fun i _ ↦ hCᵢ₀ i
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨A, hA_nn, B, hB_nn, fun r hr ↦ ?_⟩
  have hsum_fn : expRatSum p α =
      ∑ i : Fin k, fun z ↦ evalRatFunc (p i) z * Complex.exp ((α i).eval z) := by
    ext z
    simp [expRatSum_def]
  have hsum_prox := proximity_sum_top_le Finset.univ
    (fun (i : Fin k) (z : ℂ) ↦ evalRatFunc (p i) z * Complex.exp ((α i).eval z))
    (fun i _ ↦ (meromorphic_evalRatFunc (p i)).mul
      (fun z ↦ ((Complex.differentiable_exp.comp (α i).differentiable).analyticAt
        z).meromorphicAt)) r
  rw [← hsum_fn] at hsum_prox
  simp only [Finset.sum_apply, Pi.add_apply, Finset.card_univ, Fintype.card_fin] at hsum_prox
  have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      linarith [Real.log_le_sub_one_of_pos hk_pos]
  have hsum_bd : ∑ i : Fin k,
      proximity (fun z ↦ evalRatFunc (p i) z * Complex.exp ((α i).eval z)) ⊤ r ≤
        A * r ^ η + (∑ i : Fin k, Mᵢ i) * Real.log r + (∑ i : Fin k, Cᵢ₀ i) := by
    calc ∑ i : Fin k, proximity (fun z ↦ evalRatFunc (p i) z * Complex.exp ((α i).eval z)) ⊤ r
        ≤ ∑ i : Fin k, (Aᵢ i * r ^ η + Mᵢ i * Real.log r + Cᵢ₀ i) :=
          Finset.sum_le_sum fun i _ ↦ hterm_bd i r hr
      _ = A * r ^ η + (∑ i : Fin k, Mᵢ i) * Real.log r + (∑ i : Fin k, Cᵢ₀ i) := by
          simp only [A, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr
  have hMB : (∑ i : Fin k, Mᵢ i) * Real.log r ≤ B * Real.log r := by
    refine mul_le_mul_of_nonneg_right ?_ hlogr_nn
    dsimp only [B]; linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hC₀B : (∑ i : Fin k, Cᵢ₀ i) + (k : ℝ) ≤ B := by
    dsimp only [B]; linarith
  linarith

private lemma prod_iteratedDeriv_pow_eq_pow_mul_div (d : ℕ →₀ ℕ) {f : ℂ → ℂ} {z : ℂ}
    (hfz : f z ≠ 0) :
    ∏ i ∈ d.support, iteratedDeriv i f z ^ d i =
      f z ^ (d.sum fun _ m ↦ m) * ∏ i ∈ d.support, (iteratedDeriv i f z / f z) ^ d i := by
  have h1 : ∏ i ∈ d.support, iteratedDeriv i f z ^ d i =
      ∏ i ∈ d.support, (f z ^ d i * (iteratedDeriv i f z / f z) ^ d i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [← mul_pow, mul_div_cancel₀ _ hfz]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rfl

private lemma proximity_evalRatDiffPoly_le_totalDegree {Q : MvPolynomial ℕ (RatFunc ℂ)}
    {m : ℕ} (hdeg : Q.totalDegree ≤ m) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤) {r : ℝ} (hr : r ≠ 0) :
    proximity (evalRatDiffPoly Q f) ⊤ r ≤
      (m : ℝ) * proximity f ⊤ r + Real.log (max 1 (Q.support.card : ℝ)) +
        ∑ d ∈ Q.support, (proximity (evalRatFunc (Q.coeff d)) ⊤ r +
          ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r) := by
  let C : ℝ := Real.log (max 1 (Q.support.card : ℝ))
  let termQ (d : ℕ →₀ ℕ) (z : ℂ) : ℝ :=
    posLog ‖evalRatFunc (Q.coeff d) z‖ +
      ∑ i ∈ d.support, (d i : ℝ) * posLog ‖iteratedDeriv i f z / f z‖
  let G : ℂ → ℝ :=
    (fun z ↦ (m : ℝ) * posLog ‖f z‖ + C) + fun z ↦ ∑ d ∈ Q.support, termQ d z
  have hint_logd : ∀ i : ℕ, CircleIntegrable (fun z ↦ posLog ‖iteratedDeriv i f z / f z‖) 0 r :=
    fun i ↦ ((meromorphic_iteratedDeriv hf i).fun_div hf).meromorphicOn.circleIntegrable_posLog_norm
  have hint_smul : ∀ (c : ℝ) (i : ℕ),
      CircleIntegrable (fun z ↦ c * posLog ‖iteratedDeriv i f z / f z‖) 0 r := fun c i ↦
    (hint_logd i).const_smul (a := c)
  have hint_term : ∀ d ∈ Q.support, CircleIntegrable (termQ d) 0 r := fun d _ ↦
    (meromorphic_evalRatFunc (Q.coeff d)).meromorphicOn.circleIntegrable_posLog_norm.add <|
      CircleIntegrable.fun_sum d.support fun i _ ↦ hint_smul (d i : ℝ) i
  have hint_sum := CircleIntegrable.fun_sum Q.support hint_term
  have hint_left : CircleIntegrable (fun z ↦ (m : ℝ) * posLog ‖f z‖ + C) 0 r :=
    (hf.meromorphicOn.circleIntegrable_posLog_norm.const_smul (a := (m : ℝ))).add
      (circleIntegrable_const C 0 r)
  have hlog_card : Real.log (Q.support.card : ℝ) ≤ C := by
    rcases eq_or_ne Q.support.card 0 with h0 | hne
    · simp [C, h0]
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (le_max_right 1 _)
  have hpt : ∀ᶠ z in codiscrete ℂ, posLog ‖evalRatDiffPoly Q f z‖ ≤ G z := by
    filter_upwards [hf.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ ↦ hntop z]
      with z hfz
    let S : ℝ := ∑ d ∈ Q.support,
      ‖evalRatFunc (Q.coeff d) z‖ * ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun d _ ↦
      mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ by positivity)
    have hnorm_le : ‖evalRatDiffPoly Q f z‖ ≤ (max 1 ‖f z‖) ^ m * S := by
      rw [evalRatDiffPoly_def]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ d ∈ Q.support,
          ‖evalRatFunc (Q.coeff d) z * ∏ i ∈ d.support, iteratedDeriv i f z ^ d i‖ ≤
            (max 1 ‖f z‖) ^ m * (‖evalRatFunc (Q.coeff d) z‖ *
              ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i) := fun d hd ↦ by
        rw [prod_iteratedDeriv_pow_eq_pow_mul_div d hfz, norm_mul, norm_mul, norm_pow, norm_prod]
        have hdm : d.sum (fun _ k ↦ k) ≤ m := (MvPolynomial.le_totalDegree hd).trans hdeg
        have hpow_f : ‖f z‖ ^ (d.sum fun _ k ↦ k) ≤ (max 1 ‖f z‖) ^ m :=
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
            (pow_le_pow_right₀ (le_max_left 1 _) hdm)
        have hprod_d : ∏ i ∈ d.support, ‖(iteratedDeriv i f z / f z) ^ d i‖ ≤
            ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i := by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) (d i)
        calc ‖evalRatFunc (Q.coeff d) z‖ * (‖f z‖ ^ (d.sum fun _ k ↦ k) *
                ∏ i ∈ d.support, ‖(iteratedDeriv i f z / f z) ^ d i‖)
            ≤ ‖evalRatFunc (Q.coeff d) z‖ * ((max 1 ‖f z‖) ^ m *
                ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hpow_f hprod_d
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = (max 1 ‖f z‖) ^ m * (‖evalRatFunc (Q.coeff d) z‖ *
                ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i) := by ring
      calc ∑ d ∈ Q.support, ‖evalRatFunc (Q.coeff d) z * ∏ i ∈ d.support, iteratedDeriv i f z ^ d i‖
          ≤ ∑ d ∈ Q.support, (max 1 ‖f z‖) ^ m * (‖evalRatFunc (Q.coeff d) z‖ *
              ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i) := Finset.sum_le_sum hterm
        _ = (max 1 ‖f z‖) ^ m * S := by rw [← Finset.mul_sum]
    have hpos_pow : posLog ((max 1 ‖f z‖) ^ m) = (m : ℝ) * posLog ‖f z‖ := by
      have hge1 : 1 ≤ max (1 : ℝ) ‖f z‖ := le_max_left 1 _
      rw [Real.posLog_pow,
        posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hge1)]; exact hge1),
        posLog_eq_log_max_one (norm_nonneg _)]
    have hpos_S : posLog S ≤ C + ∑ d ∈ Q.support, termQ d z := by
      have h1 := Real.posLog_sum Q.support fun d ↦
        ‖evalRatFunc (Q.coeff d) z‖ * ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i
      have h2 : ∑ d ∈ Q.support, posLog (‖evalRatFunc (Q.coeff d) z‖ *
            ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i) ≤
          ∑ d ∈ Q.support, termQ d z := by
        refine Finset.sum_le_sum fun d _ ↦ posLog_mul.trans (add_le_add_right ?_ _)
        refine (Real.posLog_prod d.support fun i ↦
          max 1 ‖iteratedDeriv i f z / f z‖ ^ d i).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have hge1 : 1 ≤ max (1 : ℝ) ‖iteratedDeriv i f z / f z‖ := le_max_left 1 _
        rw [Real.posLog_pow,
          posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hge1)]; exact hge1),
          posLog_eq_log_max_one (norm_nonneg _)]
      dsimp only [S]
      linarith
    have hpos_mul := (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hnorm_le).trans
      posLog_mul
    dsimp only [G, Pi.add_apply]
    linarith
  have havg_le := circleAverage_mono_codiscreteWithin' hr
    (meromorphic_evalRatDiffPoly Q hf).meromorphicOn.circleIntegrable_posLog_norm
    (hint_left.add hint_sum) (hpt.filter_mono (codiscreteWithin_mono (subset_univ _)))
  have havg_term : ∀ d ∈ Q.support, circleAverage (termQ d) 0 r =
      proximity (evalRatFunc (Q.coeff d)) ⊤ r +
        ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r := by
    intro d _
    dsimp only [termQ]
    rw [circleAverage_fun_add
        (meromorphic_evalRatFunc (Q.coeff d)).meromorphicOn.circleIntegrable_posLog_norm
        (CircleIntegrable.fun_sum d.support fun i _ ↦ hint_smul (d i : ℝ) i),
      ← proximity_top, circleAverage_fun_sum fun i _ ↦ hint_smul (d i : ℝ) i]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [smul_eq_mul, proximity_top] using
        circleAverage_fun_smul (a := (d i : ℝ))
          (f := fun z ↦ posLog ‖iteratedDeriv i f z / f z‖) (c := 0) (R := r)
  have hm_int : CircleIntegrable (fun z ↦ (m : ℝ) * posLog ‖f z‖) 0 r := by
    convert hf.meromorphicOn.circleIntegrable_posLog_norm.const_smul (a := (m : ℝ)) using 1
  have hm_avg : circleAverage (fun z ↦ (m : ℝ) * posLog ‖f z‖) 0 r = (m : ℝ) * proximity f ⊤ r := by
    simpa [smul_eq_mul, proximity_top] using
      circleAverage_fun_smul (a := (m : ℝ)) (f := fun z ↦ posLog ‖f z‖) (c := 0) (R := r)
  have hG_avg : circleAverage G 0 r =
      (m : ℝ) * proximity f ⊤ r + C +
        ∑ d ∈ Q.support, (proximity (evalRatFunc (Q.coeff d)) ⊤ r +
          ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r) := by
    dsimp only [G]
    rw [circleAverage_add hint_left hint_sum,
      circleAverage_fun_add hm_int (circleIntegrable_const C 0 r),
      circleAverage_const, hm_avg, circleAverage_fun_sum hint_term,
      Finset.sum_congr rfl havg_term]
  rw [proximity_top]
  exact havg_le.trans_eq hG_avg

private lemma mul_posLog_le_half_add {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    K * posLog x ≤ (1 / 2 : ℝ) * x + (if K = 0 then 0 else K * posLog (2 * K)) := by
  by_cases hK0 : K = 0
  · subst hK0; simp; linarith
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hc_pos : 0 < 2 * K := by positivity
    simp only [hK0, ↓reduceIte]
    have hstep : posLog x ≤ x / (2 * K) + posLog (2 * K) := by
      rcases le_or_gt x 1 with hx1 | hx1
      · rw [(posLog_eq_zero_iff x).mpr (by rw [abs_of_nonneg hx]; exact hx1)]
        exact add_nonneg (div_nonneg hx hc_pos.le) posLog_nonneg
      · have hx_pos : 0 < x := zero_lt_one.trans hx1
        rw [posLog_eq_log (by rw [abs_of_nonneg hx]; exact hx1.le)]
        have hlog_div : Real.log x = Real.log (x / (2 * K)) + Real.log (2 * K) := by
          rw [Real.log_div hx_pos.ne' hc_pos.ne']; ring
        have h1 : Real.log (x / (2 * K)) ≤ x / (2 * K) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hx_pos hc_pos)
        have h2 : Real.log (2 * K) ≤ posLog (2 * K) := le_max_right 0 _
        linarith
    calc K * posLog x ≤ K * (x / (2 * K) + posLog (2 * K)) := mul_le_mul_of_nonneg_left hstep hK
      _ = (1 / 2 : ℝ) * x + K * posLog (2 * K) := by field_simp [hK_pos.ne']

private lemma exists_notMem_Icc_of_volume_le {E : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hE : volume E ≤ ENNReal.ofReal C) (r : ℝ) :
    ∃ R ∈ Icc r (r + (C + 1)), R ∉ E := by
  by_contra hnone
  push Not at hnone
  have hsub : Icc r (r + (C + 1)) ⊆ E := hnone
  have hvol := (measure_mono hsub).trans hE
  rw [Real.volume_Icc, show r + (C + 1) - r = C + 1 by ring,
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at hvol
  linarith

/-- Every meromorphic solution `f` of Equation (2.1) with finitely many poles and `deg P < n`
(together with `2 ≤ n` when `a ≠ 0`) has finite Nevanlinna order. -/
theorem isFiniteNevanlinnaOrder_of_satisfiesEq21 {a : ℂ} {P : MvPolynomial ℕ (RatFunc ℂ)}
    {k : ℕ} {p : Fin k → RatFunc ℂ} {α : Fin k → ℂ[X]} {n : ℕ} {f : ℂ → ℂ}
    (ha0 : a = 0 → P.totalDegree < n) (ha_ne : a ≠ 0 → 2 ≤ n ∧ P.totalDegree < n)
    (hpoles : HasFinitePoles f) (hsat : satisfiesEq21 a P p α n f) :
    IsFiniteNevanlinnaOrder f := by
  classical
  have hf : Meromorphic f := hpoles.meromorphic
  by_cases hrat : IsRationalFunction f
  · rw [← nevanlinnaOrder_lt_top_iff,
      nevanlinnaOrder_eq_zero_of_isBigO_log hrat.isBigO_characteristic_log]
    exact ENNReal.zero_lt_top
  · have hf_trans : IsTranscendental f :=
      isTranscendental_of_finite_poles_not_isRationalFunction hf hpoles.finite_poles hrat
    have hntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
      hf_trans.not_eventuallyEq_codiscrete_const
        ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨z, htop⟩⟩
    have hn1 : 1 ≤ n := by
      by_cases ha : a = 0
      · have := ha0 ha; omega
      · have := (ha_ne ha).1; omega
    let Q : MvPolynomial ℕ (RatFunc ℂ) :=
      (if a = 0 then 0 else
        MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2) * MvPolynomial.X 1) + P
    have hQ_deg : Q.totalDegree ≤ n - 1 := by
      by_cases ha : a = 0
      · have hP := ha0 ha
        simp only [Q, ha, ↓reduceIte, zero_add]
        omega
      · obtain ⟨hn2, hP⟩ := ha_ne ha
        simp only [Q, ha, ↓reduceIte]
        have hX0 : (MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)).totalDegree ≤ 1 := by simp
        have hX1 : (MvPolynomial.X 1 : MvPolynomial ℕ (RatFunc ℂ)).totalDegree ≤ 1 := by simp
        have hC : (MvPolynomial.C (RatFunc.C a) :
            MvPolynomial ℕ (RatFunc ℂ)).totalDegree ≤ 0 := by rw [MvPolynomial.totalDegree_C]
        have hpow : ((MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ (n - 2)).totalDegree ≤
            n - 2 := by
          have h := MvPolynomial.totalDegree_pow
            (MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) (n - 2)
          exact h.trans (by simp)
        have hm1 : (MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2) *
            MvPolynomial.X 1).totalDegree ≤ n - 1 := by
          have h12 : (MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2)).totalDegree ≤
              n - 2 :=
            (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hC hpow).trans_eq (zero_add _))
          exact ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add h12 hX1)).trans (by omega)
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le hm1 (by omega))
    have hsat' : (fun z ↦ f z ^ n + a * f z ^ (n - 2) * deriv f z + evalRatDiffPoly P f z)
        =ᶠ[codiscrete ℂ] expRatSum p α :=
      (satisfiesEq21_iff a P p α n f).mp hsat
    have hfn_eq : (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ]
        fun z ↦ expRatSum p α z - evalRatDiffPoly Q f z := by
      by_cases ha : a = 0
      · have hQ_eq : Q = P := by simp [Q, ha]
        filter_upwards [hsat'] with z hz
        simp only [ha, zero_mul, add_zero, hQ_eq] at hz ⊢
        exact eq_sub_of_add_eq hz
      · have hev_add := evalRatDiffPoly_add_eventuallyEq
          (MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2) * MvPolynomial.X 1) P f
        have hev_mul := evalRatDiffPoly_mul_eventuallyEq
          (MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2)) (MvPolynomial.X 1) f
        have hev_pow : evalRatDiffPoly ((MvPolynomial.X 0 :
            MvPolynomial ℕ (RatFunc ℂ)) ^ (n - 2)) f =ᶠ[codiscrete ℂ] fun z ↦ f z ^ (n - 2) := by
          induction (n - 2) with
          | zero => filter_upwards with z; simp
          | succ m ih =>
            rw [pow_succ]
            filter_upwards [evalRatDiffPoly_mul_eventuallyEq _ (MvPolynomial.X 0) f, ih]
              with z h1 h2
            rw [h1, h2, evalRatDiffPoly_X, iteratedDeriv_zero, pow_succ]
        filter_upwards [hsat', hev_add, hev_mul, hev_pow] with z hz hadd hmul hpow
        have hQ_eq : evalRatDiffPoly Q f z =
            a * f z ^ (n - 2) * deriv f z + evalRatDiffPoly P f z := by
          change evalRatDiffPoly
            ((if a = 0 then 0 else MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2) *
              MvPolynomial.X 1) + P) f z = _
          rw [ite_eq_right ha, hadd, hmul, evalRatDiffPoly_smul, hpow, evalRatDiffPoly_X,
            iteratedDeriv_one]
        rw [hQ_eq]
        linear_combination hz
    have hexp_mero : Meromorphic (expRatSum p α) := fun z ↦ by
      rw [show expRatSum p α = fun w ↦
          ∑ i : Fin k, evalRatFunc (p i) w * Complex.exp ((α i).eval w) from
        funext fun w ↦ by simp [expRatSum_def]]
      exact MeromorphicAt.fun_sum fun i _ ↦
        (meromorphic_evalRatFunc (p i) z).fun_mul
          (((Complex.differentiable_exp.comp (α i).differentiable).analyticAt z).meromorphicAt)
    let η : ℕ := max 1 (Finset.univ.sup fun i : Fin k ↦ (α i).natDegree)
    have hη1 : 1 ≤ η := le_max_left 1 _
    obtain ⟨A, hA_nn, B_rhs, hB_rhs_nn, hexp_bd⟩ := exists_proximity_expRatSum_bound p α
    obtain ⟨C_N, hCN_nn, hCN⟩ := unintegratedCounting_bdd_of_finite hpoles.finite_poles
    have hcoeff_bd : ∀ d ∈ Q.support, ∃ M_d ≥ (0 : ℝ), ∃ C_d ≥ (0 : ℝ), ∀ r : ℝ, 1 ≤ r →
        proximity (evalRatFunc (Q.coeff d)) ⊤ r ≤ M_d * Real.log r + C_d := fun d _ ↦
      exists_proximity_evalRatFunc_linear_log_bound (Q.coeff d)
    choose M_d hMd_nn C_d hCd_nn hcoeff_bd using
      fun d : {d : ℕ →₀ ℕ // d ∈ Q.support} ↦ hcoeff_bd d.1 d.2
    let I_set : Finset ℕ := Q.support.biUnion Finsupp.support
    have hlogd : ∀ i : ℕ, ∃ Eᵢ : Set ℝ, MeasurableSet Eᵢ ∧ volume Eᵢ ≤ 2 ∧
        ∃ Kᵢ ≥ (1 : ℝ), ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ Eᵢ →
          proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r ≤
            Kᵢ * (posLog (characteristic f ⊤ r) + Real.log r + 1) := fun i ↦ by
      obtain ⟨Eᵢ, hEm, hE2, _, Kᵢ, hKᵢ, hEC⟩ :=
        exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf i
      exact ⟨Eᵢ, hEm, hE2, Kᵢ, hKᵢ, fun r hr1 hnE ↦ (hEC hr1 hnE).1⟩
    choose Eᵢ _ hEᵢ_vol Kᵢ hKᵢ_ge1 hlogd_bd using hlogd
    let E : Set ℝ := ⋃ i ∈ I_set, Eᵢ i
    have hE_vol : volume E ≤ ENNReal.ofReal (2 * (I_set.card : ℝ)) := by
      have h1 : volume E ≤ ∑ i ∈ I_set, volume (Eᵢ i) := measure_biUnion_finset_le I_set Eᵢ
      have h2 : ∑ i ∈ I_set, volume (Eᵢ i) ≤ ∑ _i ∈ I_set, (2 : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦ hEᵢ_vol i
      rw [Finset.sum_const, nsmul_eq_mul, show ((I_set.card : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) =
          ENNReal.ofReal (2 * (I_set.card : ℝ)) by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, mul_comm]]
        at h2
      exact h1.trans h2
    let K_log : ℝ := ∑ d ∈ Q.support, ∑ i ∈ d.support, (d i : ℝ) * Kᵢ i
    have hK_log_nn : 0 ≤ K_log := Finset.sum_nonneg fun d _ ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (by linarith [hKᵢ_ge1 i])
    let M_coeff : ℝ := ∑ d : {d : ℕ →₀ ℕ // d ∈ Q.support}, M_d d
    let C_coeff : ℝ := ∑ d : {d : ℕ →₀ ℕ // d ∈ Q.support}, C_d d
    have hMc_nn : 0 ≤ M_coeff := Finset.sum_nonneg fun d _ ↦ hMd_nn d
    have hCc_nn : 0 ≤ C_coeff := Finset.sum_nonneg fun d _ ↦ hCd_nn d
    let B₁ : ℝ := B_rhs + C_N + M_coeff + K_log
    let B₀ : ℝ := B_rhs + |logCounting f ⊤ 1| + Real.log 2 + Real.log (max 1 (Q.support.card : ℝ)) +
      C_coeff + K_log + (if K_log = 0 then 0 else K_log * posLog (2 * K_log))
    have hB₁_nn : 0 ≤ B₁ := by
      dsimp only [B₁]; linarith
    have hB₀_nn : 0 ≤ B₀ := by
      have h1 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have h2 : 0 ≤ Real.log (max 1 (Q.support.card : ℝ)) := Real.log_nonneg (le_max_left 1 _)
      have h3 : 0 ≤ if K_log = 0 then (0 : ℝ) else K_log * posLog (2 * K_log) := by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg hK_log_nn posLog_nonneg
      dsimp only [B₀]; positivity
    have hT_non_exc : ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        characteristic f ⊤ r ≤ 2 * (A * r ^ η + B₁ * Real.log r + B₀) := by
      intro r hr1 hnE
      have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
      have hN_le : logCounting f ⊤ r ≤ |logCounting f ⊤ 1| + C_N * Real.log r := by
        have hsub := logCounting_sub_le_unintegratedCounting_mul_log_div f zero_lt_one hr1
        rw [div_one] at hsub
        have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
        have := mul_le_mul_of_nonneg_right (hCN r) hlogr_nn
        linarith [le_abs_self (logCounting f ⊤ 1)]
      have hprox_sub := proximity_add_top_le hexp_mero (meromorphic_evalRatDiffPoly Q hf).neg r
      have hprox_neg :
          proximity (-evalRatDiffPoly Q f) ⊤ r = proximity (evalRatDiffPoly Q f) ⊤ r := by
        simp only [proximity_top, Pi.neg_apply, norm_neg]
      have hfn_prox : proximity (fun z ↦ f z ^ n) ⊤ r = (n : ℝ) * proximity f ⊤ r := by
        change proximity (f ^ n) ⊤ r = _
        rw [proximity_pow_top, Pi.smul_apply, nsmul_eq_mul]
      have hprox_eq : proximity (fun z ↦ f z ^ n) ⊤ r =
          proximity (expRatSum p α + (-evalRatDiffPoly Q f)) ⊤ r :=
        proximity_congr_codiscrete (hfn_eq.mono fun z hz ↦ by simp [hz, sub_eq_add_neg]) hr0
      have hQ_prox := proximity_evalRatDiffPoly_le_totalDegree hQ_deg hf hntop hr0
      have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
      have hm_le : proximity f ⊤ r ≤
          proximity (expRatSum p α) ⊤ r + Real.log 2 + Real.log (max 1 (Q.support.card : ℝ)) +
            ∑ d ∈ Q.support, (proximity (evalRatFunc (Q.coeff d)) ⊤ r +
              ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r) := by
        dsimp only [Pi.add_apply] at hprox_sub
        rw [hprox_neg] at hprox_sub
        rw [hnm1] at hQ_prox
        linarith
      have hsum_coeff :
          ∑ d ∈ Q.support, proximity (evalRatFunc (Q.coeff d)) ⊤ r ≤
            M_coeff * Real.log r + C_coeff := by
        rw [← Finset.sum_attach Q.support]
        calc ∑ d : {d : ℕ →₀ ℕ // d ∈ Q.support}, proximity (evalRatFunc (Q.coeff d.1)) ⊤ r
            ≤ ∑ d : {d : ℕ →₀ ℕ // d ∈ Q.support}, (M_d d * Real.log r + C_d d) :=
              Finset.sum_le_sum fun d _ ↦ hcoeff_bd d r hr1
          _ = M_coeff * Real.log r + C_coeff := by
              simp only [M_coeff, C_coeff, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hsum_logd :
          ∑ d ∈ Q.support, ∑ i ∈ d.support,
              (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r ≤
            K_log * (posLog (characteristic f ⊤ r) + Real.log r + 1) := by
        have hpt_d : ∀ d ∈ Q.support,
            ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r ≤
              (∑ i ∈ d.support, (d i : ℝ) * Kᵢ i) *
                (posLog (characteristic f ⊤ r) + Real.log r + 1) := fun d hd ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_I : i ∈ I_set := Finset.mem_biUnion.mpr ⟨d, hd, hi⟩
          have hnEi : r ∉ Eᵢ i := fun hmem ↦ hnE (Set.mem_iUnion₂.mpr ⟨i, hi_I, hmem⟩)
          have h1 := hlogd_bd i hr1 hnEi
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        calc ∑ d ∈ Q.support, ∑ i ∈ d.support,
                (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r
            ≤ ∑ d ∈ Q.support, (∑ i ∈ d.support, (d i : ℝ) * Kᵢ i) *
                (posLog (characteristic f ⊤ r) + Real.log r + 1) := Finset.sum_le_sum hpt_d
          _ = K_log * (posLog (characteristic f ⊤ r) + Real.log r + 1) := by
                rw [← Finset.sum_mul]
      have hsum_split :
          ∑ d ∈ Q.support, (proximity (evalRatFunc (Q.coeff d)) ⊤ r +
            ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r) =
            (∑ d ∈ Q.support, proximity (evalRatFunc (Q.coeff d)) ⊤ r) +
              ∑ d ∈ Q.support, ∑ i ∈ d.support,
                (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r :=
        Finset.sum_add_distrib
      rw [hsum_split] at hm_le
      have hexp_r := hexp_bd r hr1
      have hT_def : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
      have hhalf := mul_posLog_le_half_add hK_log_nn
        (characteristic_nonneg (f := f) (a := (⊤ : WithTop ℂ)) hr1)
      have hT_step : characteristic f ⊤ r ≤
          (1 / 2 : ℝ) * characteristic f ⊤ r + (A * r ^ η + B₁ * Real.log r + B₀) := by
        dsimp only [B₁, B₀]
        linarith
      linarith
    set K_bd : ℝ := 2 * (A + B₁ + B₀)
    have hK_bd_nn : 0 ≤ K_bd := by positivity
    have hT_rpow : ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E → characteristic f ⊤ r ≤ K_bd * r ^ η := by
      intro r hr1 hnE
      have hpow1 : (1 : ℝ) ≤ r ^ η := one_le_pow₀ hr1
      have hlogr_le : Real.log r ≤ r ^ η := by
        have h1 : Real.log r ≤ r := by
          linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr1)]
        have h2 : r ^ 1 ≤ r ^ η := pow_le_pow_right₀ hr1 hη1
        rw [pow_one] at h2
        exact h1.trans h2
      have h1 := hT_non_exc hr1 hnE
      have hB1 : B₁ * Real.log r ≤ B₁ * r ^ η := mul_le_mul_of_nonneg_left hlogr_le hB₁_nn
      have hB0 : B₀ ≤ B₀ * r ^ η := le_mul_of_one_le_right hB₀_nn hpow1
      dsimp only [K_bd]
      linarith
    set C_E : ℝ := 2 * (I_set.card : ℝ)
    set L : ℝ := C_E + 1
    have hCE_nn : 0 ≤ C_E := mul_nonneg zero_le_two (Nat.cast_nonneg _)
    have hL_pos : 0 < L := add_pos_of_nonneg_of_pos hCE_nn zero_lt_one
    have hT_all : ∀ r : ℝ, 1 ≤ r → characteristic f ⊤ r ≤ K_bd * (1 + L) ^ η * r ^ η := by
      intro r hr1
      obtain ⟨R, ⟨hrR, _⟩, hnE⟩ := exists_notMem_Icc_of_volume_le hCE_nn hE_vol r
      have hR1 : 1 ≤ R := hr1.trans hrR
      have hmono := characteristic_monotoneOn hf (zero_lt_one.trans_le hr1)
        (zero_lt_one.trans_le hR1) hrR
      have hR_le : R ≤ (1 + L) * r := by
        have h1 : L ≤ L * r := le_mul_of_one_le_right hL_pos.le hr1
        linarith
      have hR_pow : R ^ η ≤ (1 + L) ^ η * r ^ η := by
        calc R ^ η ≤ ((1 + L) * r) ^ η := pow_le_pow_left₀ (by linarith) hR_le η
          _ = (1 + L) ^ η * r ^ η := mul_pow _ _ _
      calc characteristic f ⊤ r ≤ characteristic f ⊤ R := hmono
        _ ≤ K_bd * R ^ η := hT_rpow hR1 hnE
        _ ≤ K_bd * (1 + L) ^ η * r ^ η :=
            (mul_le_mul_of_nonneg_left hR_pow hK_bd_nn).trans_eq (by ring)
    refine ⟨(η : ℝ), Nat.cast_nonneg η, fun σ' hσ' ↦ ?_⟩
    refine IsBigO.of_bound (K_bd * (1 + L) ^ η) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) σ')]
    have hpow_le : (r ^ η : ℝ) ≤ r ^ σ' := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hr1 hσ'.le
    calc characteristic f ⊤ r ≤ K_bd * (1 + L) ^ η * r ^ η := hT_all r hr1
      _ ≤ K_bd * (1 + L) ^ η * r ^ σ' :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hK_bd_nn (pow_nonneg (by linarith) η))

/-- Substitution of the rational-exponential form `f =ᶠ evalRatFunc q * exp ∘ Q` into
Equation (2.1), decomposing `P_d(z, f)` into powers `exp (j * Q)` (`j ≤ d`). -/
theorem exists_exp_poly_eq_of_eq_evalRatFunc_mul_cexp_poly
    {a : ℂ} {P : MvPolynomial ℕ (RatFunc ℂ)} {k : ℕ} {p : Fin k → RatFunc ℂ}
    {α : Fin k → ℂ[X]} {n d : ℕ} {f : ℂ → ℂ} {q : RatFunc ℂ} {Q : ℂ[X]}
    (hn : a ≠ 0 → 2 ≤ n) (hd : P.totalDegree ≤ d)
    (hsat : satisfiesEq21 a P p α n f)
    (hfg : f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) :
    ∃ β : Fin (d + 1) → RatFunc ℂ,
      (evalRatDiffPoly P f =ᶠ[codiscrete ℂ] fun z ↦
        ∑ j : Fin (d + 1), evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z)) ∧
      (fun z ↦
        evalRatFunc (q ^ n) z * Complex.exp (((n : ℂ) • Q).eval z) +
          evalRatFunc (RatFunc.C a * q ^ (n - 2) *
            (ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative)) z *
            Complex.exp ((((n - 1 : ℕ) : ℂ) • Q).eval z) +
          ∑ j : Fin (d + 1),
            evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z)) =ᶠ[codiscrete ℂ]
        expRatSum p α := by
  classical
  let g : ℂ → ℂ := fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)
  obtain ⟨β, hβ⟩ := evalRatDiffPoly_evalRatFunc_mul_cexp_poly q Q P hd
  have hP_fg : evalRatDiffPoly P f =ᶠ[codiscrete ℂ] evalRatDiffPoly P g := by
    filter_upwards [(eventually_all_finset (P.support.biUnion Finsupp.support)).mpr fun i _ ↦
      codiscrete_iteratedDeriv_eq'' i hfg] with z hz
    rw [evalRatDiffPoly_def, evalRatDiffPoly_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hz i (Finset.mem_biUnion.mpr ⟨e, he, hi⟩)]
  have hP_sum : evalRatDiffPoly P f =ᶠ[codiscrete ℂ] fun z ↦
      ∑ j : Fin (d + 1), evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z) := by
    filter_upwards [hP_fg, hβ] with z h1 h2
    rw [h1, h2]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Polynomial.eval_smul]
  refine ⟨β, hP_sum, ?_⟩
  have hfn_eq : (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ]
      fun z ↦ evalRatFunc (q ^ n) z * Complex.exp (((n : ℂ) • Q).eval z) := by
    filter_upwards [hfg, evalRatFunc_pow' q n] with z h1 h2
    rw [h1, mul_pow, h2, ← Complex.exp_nat_mul]
    simp [Polynomial.eval_smul]
  have ha_eq : (fun z ↦ a * f z ^ (n - 2) * deriv f z) =ᶠ[codiscrete ℂ]
      fun z ↦ evalRatFunc (RatFunc.C a * q ^ (n - 2) *
        (ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative)) z *
        Complex.exp ((((n - 1 : ℕ) : ℂ) • Q).eval z) := by
    by_cases ha : a = 0
    · filter_upwards with z
      simp [ha]
    · have hn2 : 2 ≤ n := hn ha
      have hderiv_g := iteratedDeriv_evalRatFunc_mul_cexp_poly_eventuallyEq 1 q Q
      rw [iteratedDeriv_one, wCoeff_succ, wCoeff_zero] at hderiv_g
      set w := ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative
      filter_upwards [hfg, codiscrete_deriv_eq'' hfg, hderiv_g,
        evalRatFunc_mul_eventuallyEq (RatFunc.C a * q ^ (n - 2)) w,
        evalRatFunc_mul_eventuallyEq (RatFunc.C a) (q ^ (n - 2)),
        evalRatFunc_pow' q (n - 2)] with z hz1 hdz hdg hm1 hm2 hp2
      rw [hm1, hm2, evalRatFunc_C, hp2, hz1, hdz, hdg, mul_pow, ← Complex.exp_nat_mul]
      have hexp_sum : Complex.exp (((n - 2 : ℕ) : ℂ) * Q.eval z) * Complex.exp (Q.eval z) =
          Complex.exp ((((n - 1 : ℕ) : ℂ) • Q).eval z) := by
        rw [← Complex.exp_add, Polynomial.eval_smul, smul_eq_mul]
        congr 1
        have hsub_nat : (n - 2) + 1 = n - 1 := by omega
        rw [← hsub_nat, Nat.cast_add, Nat.cast_one]
        ring
      calc a * (evalRatFunc q z ^ (n - 2) * Complex.exp (((n - 2 : ℕ) : ℂ) * Q.eval z)) *
              (evalRatFunc w z * Complex.exp (Q.eval z))
          = a * evalRatFunc q z ^ (n - 2) * evalRatFunc w z *
              (Complex.exp (((n - 2 : ℕ) : ℂ) * Q.eval z) * Complex.exp (Q.eval z)) := by ring
        _ = a * evalRatFunc q z ^ (n - 2) * evalRatFunc w z *
              Complex.exp ((((n - 1 : ℕ) : ℂ) • Q).eval z) := by rw [hexp_sum]
  have hsat' : (fun z ↦ f z ^ n + a * f z ^ (n - 2) * deriv f z + evalRatDiffPoly P f z)
      =ᶠ[codiscrete ℂ] expRatSum p α :=
    (satisfiesEq21_iff a P p α n f).mp hsat
  filter_upwards [hsat', hfn_eq, ha_eq, hP_sum] with z h1 h2 h3 h4
  rw [← h2, ← h3, ← h4]
  exact h1

end Papers.arxiv_2103_14893
