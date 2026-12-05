module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, "Spread of
   Infection over P.A. random graphs with edge insertion", arXiv:2103.16708v1,
   https://arxiv.org/abs/2103.16708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16708.Appendix
public import Papers.arxiv_2103_16708.DegreeTransitions

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Degree Recurrence, Slowly Varying Normalization, and Degree Lower Bound

Formalizes Section 2 (`bound_on_the_degree.tex`) and the degree
lower bound (`intro_nova.tex:73-88`) of Alves and Ribeiro (`arXiv:2103.16708v1`):

1. Conditional expectation recurrence for vertex degrees after birth and the single-vertex
   normalized degree martingale (Lemma 2.1).
2. Slow variation of the continuous extension of `ξ(s, f)` when `f(t) → 0`
   (Lemma 2.2) and the equivalence `φ(t, f) ≍ t ↔ (S)` (`intro_nova.tex:73`).
3. The block martingale `W_{N, s}` for vertices born up to time `N`, Azuma–Hoeffding concentration
   with Karamata tail summation for quadratic increments, and the all-times and almost-sure
   eventual maximum-degree lower bounds (Theorem 1).

## Main declarations

- `Papers.arxiv_2103_16708.condExp_paDegree_inc_ge_birth`,
  `Papers.arxiv_2103_16708.paShiftFiltration`,
  `Papers.arxiv_2103_16708.paDegMartingale`,
  `Papers.arxiv_2103_16708.martingale_paDegMartingale`: degree recurrence and martingale.
- `Papers.arxiv_2103_16708.xiReal`, `Papers.arxiv_2103_16708.isSlowlyVarying_xiReal`,
  `Papers.arxiv_2103_16708.lemma_xi_slowly`,
  `Papers.arxiv_2103_16708.phi_linear_bounds_of_satisfiesCondS`,
  `Papers.arxiv_2103_16708.phi_isTheta_iff_satisfiesCondS`: slow variation and linear growth.
- `Papers.arxiv_2103_16708.paBlockSumDeg`, `Papers.arxiv_2103_16708.paBlockMartingale`,
  `Papers.arxiv_2103_16708.martingale_paBlockMartingale`,
  `Papers.arxiv_2103_16708.karamata_phi_sq_tail_bound`,
  `Papers.arxiv_2103_16708.deg_lower_bound_all_times`,
  `Papers.arxiv_2103_16708.deg_lower_bound_eventually`: quantitative degree lower bounds.

## Source correspondence

- Lemma 2.1 (`bound_on_the_degree.tex:6-42`):
  `condExp_paDegree_inc_ge_birth`, `paDegMartingale`, `martingale_paDegMartingale`.
- Lemma 2.2 (`bound_on_the_degree.tex:44-78`):
  `xiReal`, `isSlowlyVarying_xiReal`, `lemma_xi_slowly`.
- `intro_nova.tex:73`: `phi_linear_bounds_of_satisfiesCondS`, `phi_isTheta_iff_satisfiesCondS`.
- Theorem 1 (`intro_nova.tex:74-88`, `bound_on_the_degree.tex:82-170`):
  `paBlockSumDeg`, `paBlockMartingale`, `martingale_paBlockMartingale`,
  `paBlockMartingale_inc_bound`, `karamata_phi_sq_tail_bound`,
  `deg_lower_bound_all_times`, `deg_lower_bound_eventually`.

## Formalization notes

In `bound_on_the_degree.tex:132-135`, the Theorem 1 proof prints increment bound
`3 / φ(s + 1)` and squared bound `9 φ(s + 1)⁻¹` (missing the exponent `2`);
`paBlockMartingale_inc_bound` proves the sharp bound `|ΔW_{N,s}| ≤ 2 / φ(s + 1)`, giving
`(ΔW_{N,s})² ≤ 4 / φ(s + 1)²`. See also `Appendix.lean`, `Model.lean`, and `README.md`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_16708

/-! ### 1. Degree recurrence and martingale -/

private lemma paDegree_le_two_mul {t i : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    paDegree t i ω ≤ 2 * t := by
  by_cases hi1 : 1 ≤ i
  · by_cases hiV : i ≤ paVertexCount t ω
    · exact (Finset.single_le_sum (f := fun j ↦ paDegree t j ω) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨hi1, hiV⟩)).trans (sum_paDegree_eq ht ω).le
    · rw [paDegree_eq_zero_of_lt ω (Or.inr (lt_of_not_ge hiV))]; exact Nat.zero_le _
  · rw [paDegree_eq_zero_of_lt ω (Or.inl (by omega))]; exact Nat.zero_le _

private lemma paStepProb_sub_one {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s : ℕ} (hs : 1 ≤ s) :
    paStepProb f (s - 1) = f ((s : ℝ) + 1) := by
  rw [paStepProb_eq_of_isEdgeStepFn hf (s - 1), Nat.cast_sub hs, Nat.cast_one]; ring_nf

private lemma phi_inv_mul_factor {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s : ℕ} (hs : 1 ≤ s) :
    (phi f (s + 1))⁻¹ * (1 + 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ))) = (phi f s)⁻¹ := by
  have hphi_succ := phi_pos hf (by omega : 1 ≤ s + 1)
  have hrel := phi_succ f hs
  have hfac : 1 + 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ)) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hrel; linarith
  rw [hrel, mul_inv, mul_assoc, inv_mul_cancel₀ hfac, mul_one]

/-- Conditional expectation of the one-step degree increment after a vertex's birth time. -/
theorem condExp_paDegree_inc_ge_birth {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s i : ℕ}
    (hs : 1 ≤ s) (hi : 1 ≤ i) :
    (paLaw f)[fun ω ↦
        if paBirthTime i ω ≤ (s : ℕ∞) then
          (paDegree (s + 1) i ω : ℝ) - (paDegree s i ω : ℝ)
        else 0 | paFiltration (s - 1)] =ᵐ[paLaw f]
      fun ω ↦
        if paBirthTime i ω ≤ (s : ℕ∞) then
          (1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ))) * (paDegree s i ω : ℝ)
        else 0 := by
  let A : Set PAOmega := {ω | paBirthTime i ω ≤ (s : ℕ∞)} ∩ {ω | i ≤ paVertexCount s ω}
  have hA_meas : MeasurableSet[paFiltration (s - 1)] A :=
    (measurableSet_paBirthTime_le le_rfl hs).inter
      ((measurable_paVertexCount le_rfl) (MeasurableSet.of_discrete (s := {m : ℕ | i ≤ m})))
  have hce := condExp_paDegree_indicator_sub f hs hi hA_meas (fun _ h ↦ h.2)
  have hae_lhs :
      (fun ω ↦ if paBirthTime i ω ≤ (s : ℕ∞) then
        (paDegree (s + 1) i ω : ℝ) - (paDegree s i ω : ℝ) else 0) =ᵐ[paLaw f]
      fun ω ↦ A.indicator (fun ω' ↦ (paDegree (s + 1) i ω' : ℝ) - (paDegree s i ω' : ℝ)) ω := by
    filter_upwards [paLaw_validTraj f] with ω hω
    by_cases hbt : paBirthTime i ω ≤ (s : ℕ∞)
    · have hmem : ω ∈ A := ⟨hbt, (hω.paBirthTime_le_iff hs).mp hbt⟩
      simp [hbt, hmem]
    · have hnot : ω ∉ A := fun h ↦ hbt h.1
      simp [hbt, hnot]
  refine (condExp_congr_ae hae_lhs).trans ?_
  filter_upwards [hce, paLaw_validTraj f] with ω h1 hω
  rw [h1, paStepProb_sub_one hf hs]
  by_cases hbt : paBirthTime i ω ≤ (s : ℕ∞)
  · have hmem : ω ∈ A := ⟨hbt, (hω.paBirthTime_le_iff hs).mp hbt⟩
    simp [hbt, hmem]
  · have hnot : ω ∉ A := fun h ↦ hbt h.1
    simp [hbt, hnot]

/-- Shifted natural filtration indexed from time step `N`. -/
def paShiftFiltration (N : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace PAOmega) where
  seq k := paFiltration (N + k - 1)
  mono' _ _ hij := paFiltration.mono (by omega)
  le' k := paFiltration.le (N + k - 1)

/-- Evaluation of the shifted filtration `paShiftFiltration N` at step `k`. -/
@[simp]
lemma paShiftFiltration_apply (N k : ℕ) :
    paShiftFiltration N k = paFiltration (N + k - 1) := by
  unfold paShiftFiltration; rfl

/-- Single-vertex normalized degree process restricted to the event of birth at `t₀`. -/
def paDegMartingale (f : ℝ → ℝ) (i t₀ k : ℕ) (ω : PAOmega) : ℝ :=
  if paBirthTime i ω = (t₀ : ℕ∞) then
    (paDegree (t₀ + k) i ω : ℝ) / phi f (t₀ + k)
  else 0

/-- Definitional unfolding of `paDegMartingale`. -/
lemma paDegMartingale_def (f : ℝ → ℝ) (i t₀ k : ℕ) (ω : PAOmega) :
    paDegMartingale f i t₀ k ω =
      if paBirthTime i ω = (t₀ : ℕ∞) then
        (paDegree (t₀ + k) i ω : ℝ) / phi f (t₀ + k)
      else 0 := by
  unfold paDegMartingale; rfl

/-- For fixed vertex `i ≥ 1` and arrival time `t₀ ≥ 1`, `k ↦ paDegMartingale f i t₀ k` is a
martingale with respect to `paShiftFiltration t₀` under `paLaw f`. -/
theorem martingale_paDegMartingale {f : ℝ → ℝ} (hf : IsEdgeStepFn f) (i : ℕ) {t₀ : ℕ}
    (hi : 1 ≤ i) (ht₀ : 1 ≤ t₀) :
    Martingale (paDegMartingale f i t₀) (paShiftFiltration t₀) (paLaw f) := by
  have hadp : StronglyAdapted (paShiftFiltration t₀) (paDegMartingale f i t₀) := fun k ↦ by
    rw [paShiftFiltration_apply]
    have hm_bt : MeasurableSet[paFiltration (t₀ + k - 1)]
        {ω : PAOmega | paBirthTime i ω = (t₀ : ℕ∞)} :=
      paFiltration.mono (by omega) _ (measurableSet_paBirthTime_eq le_rfl ht₀)
    have hm_deg : Measurable[paFiltration (t₀ + k - 1)]
        (fun ω ↦ (paDegree (t₀ + k) i ω : ℝ) / phi f (t₀ + k)) :=
      ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
        (measurable_paDegree le_rfl)).div_const _
    have hfn : paDegMartingale f i t₀ k =
        {ω : PAOmega | paBirthTime i ω = (t₀ : ℕ∞)}.indicator
          (fun ω ↦ (paDegree (t₀ + k) i ω : ℝ) / phi f (t₀ + k)) := by
      ext ω; rw [paDegMartingale_def]
      by_cases h : paBirthTime i ω = (t₀ : ℕ∞) <;> simp [h]
    rw [hfn]; exact (hm_deg.indicator hm_bt).stronglyMeasurable
  have hint : ∀ k, Integrable (paDegMartingale f i t₀ k) (paLaw f) := fun k ↦ by
    refine Integrable.of_bound ((hadp k).mono ((paShiftFiltration t₀).le k)).aestronglyMeasurable
      ((2 * ((t₀ + k : ℕ) : ℝ)) / phi f (t₀ + k)) (ae_of_all _ fun ω ↦ ?_)
    have hphi := phi_pos hf (by omega : 1 ≤ t₀ + k)
    rw [Real.norm_eq_abs, paDegMartingale_def]
    split_ifs
    · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hphi.le)]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast paDegree_le_two_mul (by omega : 1 ≤ t₀ + k) ω) hphi.le
    · rw [abs_zero]; exact div_nonneg (by positivity) hphi.le
  refine martingale_nat hadp hint fun k ↦ ?_
  rw [paShiftFiltration_apply]
  let s : ℕ := t₀ + k
  have hs : 1 ≤ s := by omega
  let A : Set PAOmega := {ω | paBirthTime i ω = (t₀ : ℕ∞)} ∩ {ω | i ≤ paVertexCount s ω}
  have hA_meas : MeasurableSet[paFiltration (s - 1)] A :=
    (paFiltration.mono (by omega : t₀ - 1 ≤ s - 1) _
      (measurableSet_paBirthTime_eq le_rfl ht₀)).inter
      ((measurable_paVertexCount le_rfl) (MeasurableSet.of_discrete (s := {m : ℕ | i ≤ m})))
  have hae_eq : paDegMartingale f i t₀ (k + 1) =ᵐ[paLaw f]
      (phi f (s + 1))⁻¹ • A.indicator (fun ω' ↦ (paDegree (s + 1) i ω' : ℝ)) := by
    filter_upwards [paLaw_validTraj f] with ω hω
    rw [paDegMartingale_def, Pi.smul_apply, smul_eq_mul, show t₀ + (k + 1) = s + 1 by omega]
    by_cases hbt : paBirthTime i ω = (t₀ : ℕ∞)
    · have hmem : ω ∈ A :=
        ⟨hbt, (hω.paBirthTime_le_iff hs).mp (hbt ▸ by exact_mod_cast (by omega : t₀ ≤ s))⟩
      simp [hbt, hmem, div_eq_inv_mul]
    · have hnot : ω ∉ A := fun h ↦ hbt h.1
      simp [hbt, hnot]
  have hce := condExp_paDegree_indicator_mul_eq f hs hi hA_meas (fun _ h ↦ h.2)
  have hsmul := condExp_smul (m₀ := inferInstance) (μ := paLaw f) (phi f (s + 1))⁻¹
    (A.indicator (fun ω' ↦ (paDegree (s + 1) i ω' : ℝ))) (paFiltration (s - 1))
  symm
  refine (condExp_congr_ae hae_eq).trans ?_
  filter_upwards [hsmul, hce, paLaw_validTraj f] with ω hsm h1 hω
  rw [hsm, Pi.smul_apply, smul_eq_mul, h1, paStepProb_sub_one hf hs, paDegMartingale_def]
  change _ = if paBirthTime i ω = (t₀ : ℕ∞) then (paDegree s i ω : ℝ) / phi f s else 0
  by_cases hbt : paBirthTime i ω = (t₀ : ℕ∞)
  · have hmem : ω ∈ A :=
      ⟨hbt, (hω.paBirthTime_le_iff hs).mp (hbt ▸ by exact_mod_cast (by omega : t₀ ≤ s))⟩
    rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr (fun h ↦ absurd hbt h),
      ← mul_assoc, phi_inv_mul_factor hf hs, div_eq_inv_mul]
  · have hnot : ω ∉ A := fun h ↦ hbt h.1
    simp [hbt, hnot]

/-! ### 2. Slowly varying `ξ(s, f)` and linear growth of `φ(t, f)` -/

/-- Continuous extension of `ξ(s, f)` to `ℝ` via `max 1 ⌊x⌋₊`. -/
def xiReal (f : ℝ → ℝ) (x : ℝ) : ℝ := xi f (max 1 ⌊x⌋₊)

/-- Definitional unfolding of `xiReal`. -/
lemma xiReal_def (f : ℝ → ℝ) (x : ℝ) : xiReal f x = xi f (max 1 ⌊x⌋₊) := by
  unfold xiReal; rfl

/-- Evaluation of `xiReal` at natural numbers `s ≥ 1`. -/
@[simp]
lemma xiReal_natCast (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) : xiReal f (s : ℝ) = xi f s := by
  rw [xiReal_def, Nat.floor_natCast, max_eq_right hs]

/-- Measurability of `xiReal f` on `ℝ`. -/
lemma measurable_xiReal (f : ℝ → ℝ) : Measurable (xiReal f) := by
  have hfn : xiReal f = fun x ↦ xi f (max 1 ⌊x⌋₊) := funext (xiReal_def f)
  rw [hfn]
  exact (Measurable.of_discrete (f := fun n : ℕ ↦ xi f (max 1 n))).comp Nat.floor_mono.measurable

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1u : 0 < 1 - u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  have hfrac : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [show (1 - u)⁻¹ - 1 = u / (1 - u) by field_simp [h1u.ne']; ring, div_le_iff₀ h1u]
    nlinarith
  rw [Real.log_inv] at hlog
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log h1u)

private lemma exp_neg_sum_le_xi_div_xi {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) :
    Real.exp (-∑ r ∈ Finset.Ico n m, f ((r : ℝ) + 1) / ((r : ℝ) + 1)) ≤ xi f m / xi f n ∧
      xi f m / xi f n ≤ 1 := by
  have hmul : xi f n * ∏ r ∈ Finset.Ico n m, (1 - f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1))) =
      xi f m := by rw [xi_def, xi_def, Finset.prod_Ico_consecutive _ hn hnm]
  rw [← hmul, mul_div_cancel_left₀ _ (xi_pos hf hn).ne']
  have hfac : ∀ r ∈ Finset.Ico n m,
      Real.exp (-(f ((r : ℝ) + 1) / ((r : ℝ) + 1))) ≤
        1 - f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1)) ∧
      1 - f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1)) ≤ 1 := fun r hr ↦ by
    have hr1 : 1 ≤ r := hn.trans (Finset.mem_Ico.mp hr).1
    have hu0 : 0 ≤ f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1)) :=
      div_nonneg (hf.nonneg_nat hr1) (by positivity)
    have hu1 : f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith [hf.le_one_nat hr1]
    have h2u : -2 * (f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1))) =
        -(f ((r : ℝ) + 1) / ((r : ℝ) + 1)) := by
      have : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]
    exact ⟨h2u ▸ exp_neg_two_mul_le_one_sub hu0 hu1, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun r hr ↦ (hfac r hr).1
  · exact (Finset.prod_le_prod₀ (fun r hr ↦ (Real.exp_pos _).le.trans (hfac r hr).1)
      fun r hr ↦ (hfac r hr).2).trans_eq (by simp)

private lemma xi_div_xi_mem_exp_bounds {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let S := ∑ r ∈ Finset.Ico (min n m) (max n m), f ((r : ℝ) + 1) / ((r : ℝ) + 1)
    Real.exp (-S) ≤ xi f m / xi f n ∧ xi f m / xi f n ≤ Real.exp S := by
  intro S
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun r hr ↦
    div_nonneg (hf.nonneg_nat ((le_min hn hm).trans (Finset.mem_Ico.mp hr).1)) (by positivity)
  rcases le_total n m with hnm | hmn
  · have hbd := exp_neg_sum_le_xi_div_xi hf hn hnm
    refine ⟨?_, hbd.2.trans (Real.one_le_exp hS_nn)⟩
    dsimp only [S]; rw [min_eq_left hnm, max_eq_right hnm]; exact hbd.1
  · have hbd := exp_neg_sum_le_xi_div_xi hf hm hmn
    have h1 : 1 ≤ xi f m / xi f n := (one_le_div (xi_pos hf hn)).mpr (xi_antitone hf hm hmn)
    have h2 : xi f m / xi f n ≤ Real.exp S := by
      rw [← inv_div (xi f n) (xi f m), ← neg_neg S, Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ?_
      dsimp only [S]; rw [min_eq_right hmn, max_eq_left hmn]; exact hbd.1
    exact ⟨(Real.exp_le_one_iff.mpr (neg_nonpos.mpr hS_nn)).trans h1, h2⟩

private lemma sum_Ico_one_div_add_one_le_log {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∑ r ∈ Finset.Ico p q, (1 : ℝ) / ((r : ℝ) + 1) ≤ Real.log ((q : ℝ) / (p : ℝ)) := by
  have hsum : ∑ r ∈ Finset.Ico p q, (1 : ℝ) / ((r : ℝ) + 1) ≤ Real.log q - Real.log p := by
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hp.trans hk)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < k + 1))
      rw [Real.log_div hk_pos.ne' (by positivity),
        show (k : ℝ) / (k + 1) - 1 = -(1 / ((k : ℝ) + 1)) by field_simp; ring] at hlog
      push_cast; linarith
  rwa [← Real.log_div (Nat.cast_pos.mpr (hp.trans hpq)).ne' (Nat.cast_pos.mpr hp).ne'] at hsum

/-- `xiReal f` is slowly varying at `+∞` whenever `f` is an edge-step function tending to `0`. -/
theorem isSlowlyVarying_xiReal {f : ℝ → ℝ} (hf : IsEdgeStepFn f)
    (hlim : Tendsto f atTop (𝓝 0)) : IsSlowlyVarying (xiReal f) := by
  refine ⟨Eventually.of_forall fun x ↦ by rw [xiReal_def]; exact xi_pos hf (le_max_left 1 _),
    fun a ha ↦ ?_⟩
  let n : ℝ → ℕ := fun x ↦ max 1 ⌊x⌋₊
  let m : ℝ → ℕ := fun x ↦ max 1 ⌊a * x⌋₊
  let S : ℝ → ℝ := fun x ↦
    ∑ r ∈ Finset.Ico (min (n x) (m x)) (max (n x) (m x)), f ((r : ℝ) + 1) / ((r : ℝ) + 1)
  have hS_lim : Tendsto S atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := Real.log (max (2 * a) (2 * a⁻¹)) + 1
    have hM_pos : 0 < M := by
      have h1 : (1 : ℝ) ≤ max (2 * a) (2 * a⁻¹) := by
        rcases le_or_gt 1 a with ha1 | ha1
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right (by linarith [one_lt_inv₀ ha |>.mpr ha1])
      exact add_pos_of_nonneg_of_pos (Real.log_nonneg h1) one_pos
    let η : ℝ := ε / (2 * M)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hη))
    refine ⟨max 2 (max (2 / a) (max (2 * T) (2 * T / a))), fun x hx ↦ ?_⟩
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hax2 : 2 ≤ a * x := by
      linarith [(div_le_iff₀ ha).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hx)]
    have hxT : 2 * T ≤ x :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
    have haxT : 2 * T ≤ a * x := by
      linarith [(div_le_iff₀ ha).mp
        (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx)]
    have hnx_lo : x / 2 ≤ (n x : ℝ) := by
      have : (⌊x⌋₊ : ℝ) ≤ (n x : ℝ) := by exact_mod_cast le_max_right 1 ⌊x⌋₊
      linarith [Nat.lt_floor_add_one x]
    have hnx_hi : (n x : ℝ) ≤ x := by
      dsimp only [n]; rcases max_choice 1 ⌊x⌋₊ with h | h <;> rw [h]
      exacts [by exact_mod_cast (by linarith : (1 : ℝ) ≤ x), Nat.floor_le (by linarith)]
    have hmx_lo : a * x / 2 ≤ (m x : ℝ) := by
      have : (⌊a * x⌋₊ : ℝ) ≤ (m x : ℝ) := by exact_mod_cast le_max_right 1 ⌊a * x⌋₊
      linarith [Nat.lt_floor_add_one (a * x)]
    have hmx_hi : (m x : ℝ) ≤ a * x := by
      dsimp only [m]; rcases max_choice 1 ⌊a * x⌋₊ with h | h <;> rw [h]
      exacts [by exact_mod_cast (by linarith : (1 : ℝ) ≤ a * x), Nat.floor_le (by linarith)]
    have hp1 : 1 ≤ min (n x) (m x) := le_min (le_max_left 1 _) (le_max_left 1 _)
    have hratio : ((max (n x) (m x) : ℕ) : ℝ) / ((min (n x) (m x) : ℕ) : ℝ) ≤
        max (2 * a) (2 * a⁻¹) := by
      rcases le_total (n x) (m x) with hnm | hmn
      · rw [max_eq_right hnm, min_eq_left hnm]
        exact le_max_of_le_left
          ((div_le_div₀ (by positivity) hmx_hi (by positivity) hnx_lo).trans_eq
            (by field_simp [show (0 : ℝ) < x by linarith]))
      · rw [max_eq_left hmn, min_eq_right hmn]
        exact le_max_of_le_right
          ((div_le_div₀ (by positivity) hnx_hi (by positivity) hmx_lo).trans_eq
            (by field_simp [show (0 : ℝ) < x by linarith, ha.ne']))
    have hS_nn : 0 ≤ S x := Finset.sum_nonneg fun r hr ↦
      div_nonneg (hf.nonneg_nat (hp1.trans (Finset.mem_Ico.mp hr).1)) (by positivity)
    have hS_le : S x ≤ η * M := by
      have hterm : ∀ r ∈ Finset.Ico (min (n x) (m x)) (max (n x) (m x)),
          f ((r : ℝ) + 1) / ((r : ℝ) + 1) ≤ η * (1 / ((r : ℝ) + 1)) := fun r hr ↦ by
        have hr_cast : min (n x : ℝ) (m x : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.mp hr).1
        have hT_min : T ≤ min (n x : ℝ) (m x : ℝ) := le_min (by linarith) (by linarith)
        have hf_bd := hT ((r : ℝ) + 1) (by linarith)
        rw [dist_zero_right, Real.norm_eq_abs] at hf_bd
        exact (div_le_div_of_nonneg_right ((le_abs_self _).trans hf_bd.le) (by positivity)).trans_eq
          (by ring)
      calc S x ≤ ∑ r ∈ Finset.Ico (min (n x) (m x)) (max (n x) (m x)),
              η * ((1 : ℝ) / ((r : ℝ) + 1)) := Finset.sum_le_sum hterm
        _ = η * ∑ r ∈ Finset.Ico (min (n x) (m x)) (max (n x) (m x)),
              (1 : ℝ) / ((r : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ η * Real.log (((max (n x) (m x) : ℕ) : ℝ) /
              ((min (n x) (m x) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Ico_one_div_add_one_le_log hp1 min_le_max) hη.le
        _ ≤ η * M := mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity) hratio).trans
            (by dsimp only [M]; linarith)) hη.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nn]
    have hηM : η * M = ε / 2 := by dsimp only [η]; field_simp [hM_pos.ne']
    linarith
  have hlo : Tendsto (fun x ↦ Real.exp (-S x)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp (by simpa using hS_lim.neg)
    rwa [Real.exp_zero] at h
  have hhi : Tendsto (fun x ↦ Real.exp (S x)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hS_lim
    rwa [Real.exp_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun x ↦ by rw [xiReal_def, xiReal_def]; exact (xi_div_xi_mem_exp_bounds hf
      (le_max_left 1 _) (le_max_left 1 _)).1)
    (fun x ↦ by rw [xiReal_def, xiReal_def]; exact (xi_div_xi_mem_exp_bounds hf
      (le_max_left 1 _) (le_max_left 1 _)).2)

/-- Under `(D₀)`, the continuous extension `xiReal f` is measurable and slowly varying at
`+∞`. -/
theorem lemma_xi_slowly {f : ℝ → ℝ} (hf : IsEdgeStepFn f) (hd0 : DecreasesTo f 0) :
    Measurable (xiReal f) ∧ IsSlowlyVarying (xiReal f) :=
  ⟨measurable_xiReal f, isSlowlyVarying_xiReal hf (decreasesTo_iff.mp hd0).2⟩

/-- Under condition `(S)`, `φ(t, f)` satisfies two-sided linear bounds `C₁ t ≤ φ(t, f) ≤ C₂ t`. -/
theorem phi_linear_bounds_of_satisfiesCondS {f : ℝ → ℝ} (hf : IsEdgeStepFn f)
    (hS : SatisfiesCondS f) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ t : ℕ, 1 ≤ t → C₁ * (t : ℝ) ≤ phi f t ∧ phi f t ≤ C₂ * (t : ℝ) := by
  let S_inf : ℝ := ∑' r : ℕ, f ((r : ℝ) + 1) / ((r : ℝ) + 1)
  refine ⟨Real.exp (-S_inf), 1, Real.exp_pos _, zero_lt_one, fun t ht ↦ ?_⟩
  rw [phi_eq_mul_xi f ht]
  have hterm_nn : ∀ r : ℕ, 0 ≤ f ((r : ℝ) + 1) / ((r : ℝ) + 1) := fun r ↦
    div_nonneg (hf.nonneg (by exact_mod_cast Nat.le_add_left 1 r)) (by positivity)
  have hpartial : ∑ r ∈ Finset.Ico 1 t, f ((r : ℝ) + 1) / ((r : ℝ) + 1) ≤ S_inf :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.Ico_subset_Ico_left (Nat.zero_le 1)).trans (Nat.Ico_zero_eq_range t).subset)
      fun r _ _ ↦ hterm_nn r).trans
      ((satisfiesCondS_iff.mp hS).sum_le_tsum (Finset.range t) fun r _ ↦ hterm_nn r)
  have hbd := (exp_neg_sum_le_xi_div_xi hf le_rfl ht).1
  rw [xi_one, div_one] at hbd
  have hexp_le : Real.exp (-S_inf) ≤ xi f t :=
    (Real.exp_le_exp.mpr (neg_le_neg hpartial)).trans hbd
  exact ⟨(mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg t)).trans_eq (mul_comm _ _),
    (mul_le_mul_of_nonneg_left (xi_le_one hf ht) (Nat.cast_nonneg t)).trans_eq (mul_comm _ _)⟩

/-- Equivalence `φ(t, f) ≍ t ↔ (S)`: `φ` grows linearly if and only if condition `(S)` holds. -/
theorem phi_isTheta_iff_satisfiesCondS {f : ℝ → ℝ} (hf : IsEdgeStepFn f) :
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ t : ℕ, 1 ≤ t → C₁ * (t : ℝ) ≤ phi f t ∧ phi f t ≤ C₂ * (t : ℝ)) ↔
    SatisfiesCondS f := by
  refine ⟨?_, phi_linear_bounds_of_satisfiesCondS hf⟩
  rintro ⟨C₁, _, hC₁, _, hbd⟩
  have hpart : ∀ t : ℕ,
      ∑ r ∈ Finset.range t, f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1)) ≤
        f 1 / 2 + (-Real.log C₁) := fun t ↦ by
    cases t with
    | zero =>
      have h1 : C₁ ≤ 1 := by simpa [phi_one] using (hbd 1 le_rfl).1
      linarith [div_nonneg (hf.nonneg le_rfl) two_pos.le,
        neg_nonneg.mpr (Real.log_nonpos hC₁.le h1)]
    | succ m =>
      have ht1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hxi_ge : C₁ ≤ xi f (m + 1) := by
        have h1 := (hbd (m + 1) ht1).1
        rw [phi_eq_mul_xi f ht1] at h1
        have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr ht1
        nlinarith
      have hxi_le_exp : xi f (m + 1) ≤
          Real.exp (-∑ r ∈ Finset.Ico 1 (m + 1), f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1))) := by
        rw [xi_def, ← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun r hr ↦ ?_) (fun r _ ↦ ?_)
        · have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
          have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [hf.le_one_nat hr1]))
        · linarith [Real.add_one_le_exp (-(f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1))))]
      have hlog := Real.log_le_log hC₁ (hxi_ge.trans hxi_le_exp)
      rw [Real.log_exp] at hlog
      have hsplit : ∑ r ∈ Finset.range (m + 1), f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1)) =
          f 1 / 2 + ∑ r ∈ Finset.Ico 1 (m + 1), f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1)) := by
        rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) ht1,
          Nat.Ico_succ_singleton, Finset.sum_singleton]
        norm_num
      linarith
  have hsum2 : Summable (fun r : ℕ ↦ f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1))) :=
    summable_of_sum_range_le
      (fun r ↦ div_nonneg (hf.nonneg (by exact_mod_cast Nat.le_add_left 1 r)) (by positivity))
      hpart
  rw [satisfiesCondS_iff]
  refine (hsum2.mul_left 2).congr fun r ↦ ?_
  have hrp : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hrp]

/-! ### 3. Block martingale, Karamata quadratic variation bound, and Theorem 1 -/

/-- Sum of degrees at time `s` of all vertices added by time `N`. -/
def paBlockSumDeg (N s : ℕ) (ω : PAOmega) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, (if i ≤ paVertexCount N ω then (paDegree s i ω : ℝ) else 0)

/-- Definitional unfolding of `paBlockSumDeg`. -/
lemma paBlockSumDeg_def (N s : ℕ) (ω : PAOmega) :
    paBlockSumDeg N s ω =
      ∑ i ∈ Finset.Icc 1 N, (if i ≤ paVertexCount N ω then (paDegree s i ω : ℝ) else 0) := by
  unfold paBlockSumDeg; rfl

/-- Normalized total degree process `W_{N, N + k}` for vertices added up to time `N`. -/
def paBlockMartingale (f : ℝ → ℝ) (N k : ℕ) (ω : PAOmega) : ℝ :=
  paBlockSumDeg N (N + k) ω / phi f (N + k)

/-- Definitional unfolding of `paBlockMartingale`. -/
lemma paBlockMartingale_def (f : ℝ → ℝ) (N k : ℕ) (ω : PAOmega) :
    paBlockMartingale f N k ω = paBlockSumDeg N (N + k) ω / phi f (N + k) := by
  unfold paBlockMartingale; rfl

/-- Initial value `W_{N, N} = 2N / φ(N)` everywhere on `PAOmega`. -/
theorem paBlockMartingale_zero (f : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (ω : PAOmega) :
    paBlockMartingale f N 0 ω = 2 * (N : ℝ) / phi f N := by
  rw [paBlockMartingale_def, Nat.add_zero, paBlockSumDeg_def, ← Finset.sum_filter]
  have hflt : (Finset.Icc 1 N).filter (· ≤ paVertexCount N ω) =
      Finset.Icc 1 (paVertexCount N ω) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
    have := paVertexCount_le_of_pos hN ω; omega
  rw [hflt, show ∑ i ∈ Finset.Icc 1 (paVertexCount N ω), (paDegree N i ω : ℝ) = 2 * (N : ℝ) from by
    exact_mod_cast sum_paDegree_eq hN ω]

private lemma condExp_finset_sum_paLaw' {ι : Type*} (f : ℝ → ℝ) (m : MeasurableSpace PAOmega)
    (s : Finset ι) (g : ι → PAOmega → ℝ) (hg : ∀ i ∈ s, Integrable (g i) (paLaw f)) :
    (paLaw f)[fun ω ↦ ∑ i ∈ s, g i ω | m] =ᵐ[paLaw f]
      fun ω ↦ ∑ i ∈ s, (paLaw f)[g i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change (paLaw f)[(0 : PAOmega → ℝ) | m] =ᵐ[paLaw f] 0
    rw [condExp_zero]
  | insert a s ha ih =>
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, g i ω) (paLaw f) := by
      rw [show (fun ω ↦ ∑ i ∈ s, g i ω) = ∑ i ∈ s, g i by ext ω; simp]
      exact integrable_finsetSum' s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd := condExp_add (hg a (Finset.mem_insert_self a s)) hs_int m
    have hih := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [show (fun ω ↦ ∑ i ∈ insert a s, g i ω) = g a + fun ω ↦ ∑ i ∈ s, g i ω by
      ext ω; exact Finset.sum_insert ha]
    filter_upwards [hadd, hih] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- For every `N ≥ 1`, `k ↦ paBlockMartingale f N k` is a martingale with respect to
`paShiftFiltration N` under `paLaw f`. -/
theorem martingale_paBlockMartingale {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {N : ℕ} (hN : 1 ≤ N) :
    Martingale (paBlockMartingale f N) (paShiftFiltration N) (paLaw f) := by
  have hadp : StronglyAdapted (paShiftFiltration N) (paBlockMartingale f N) := fun k ↦ by
    rw [paShiftFiltration_apply]
    have hm_sum : Measurable[paFiltration (N + k - 1)] (paBlockSumDeg N (N + k)) := by
      rw [show paBlockSumDeg N (N + k) = fun ω ↦ ∑ i ∈ Finset.Icc 1 N,
          {ω' : PAOmega | i ≤ paVertexCount N ω'}.indicator
            (fun ω' ↦ (paDegree (N + k) i ω' : ℝ)) ω by
        ext ω; rw [paBlockSumDeg_def]
        exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases h : i ≤ paVertexCount N ω <;> simp [h]]
      refine Finset.measurable_sum (Finset.Icc 1 N) fun i _ ↦ ?_
      have hm_set : MeasurableSet[paFiltration (N + k - 1)]
          {ω : PAOmega | i ≤ paVertexCount N ω} :=
        paFiltration.mono (by omega : N - 1 ≤ N + k - 1) _
          ((measurable_paVertexCount le_rfl) (MeasurableSet.of_discrete (s := {m : ℕ | i ≤ m})))
      exact ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
        (measurable_paDegree le_rfl)).indicator hm_set
    rw [show paBlockMartingale f N k = fun ω ↦ paBlockSumDeg N (N + k) ω / phi f (N + k) from
      funext (paBlockMartingale_def f N k)]
    exact (hm_sum.div_const _).stronglyMeasurable
  have hint : ∀ k, Integrable (paBlockMartingale f N k) (paLaw f) := fun k ↦ by
    have hphi := phi_pos hf (by omega : 1 ≤ N + k)
    refine Integrable.of_bound ((hadp k).mono ((paShiftFiltration N).le k)).aestronglyMeasurable
      ((N : ℝ) * (2 * ((N + k : ℕ) : ℝ)) / phi f (N + k)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, paBlockMartingale_def, abs_of_nonneg (div_nonneg (by
      rw [paBlockSumDeg_def]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      hphi.le)]
    refine div_le_div_of_nonneg_right ?_ hphi.le
    rw [paBlockSumDeg_def]
    calc ∑ i ∈ Finset.Icc 1 N, (if i ≤ paVertexCount N ω then (paDegree (N + k) i ω : ℝ) else 0)
        ≤ ∑ _i ∈ Finset.Icc 1 N, (2 * ((N + k : ℕ) : ℝ)) := Finset.sum_le_sum fun i _ ↦ by
          split_ifs
          · exact_mod_cast paDegree_le_two_mul (by omega : 1 ≤ N + k) ω
          · positivity
      _ = (N : ℝ) * (2 * ((N + k : ℕ) : ℝ)) := by simp [Nat.card_Icc]
  refine martingale_nat hadp hint fun k ↦ ?_
  rw [paShiftFiltration_apply]
  let s : ℕ := N + k
  have hs : 1 ≤ s := by omega
  have hphi_succ := phi_pos hf (by omega : 1 ≤ s + 1)
  let A : ℕ → Set PAOmega := fun i ↦ {ω | i ≤ paVertexCount N ω} ∩ {ω | i ≤ paVertexCount s ω}
  have hA_meas : ∀ i : ℕ, MeasurableSet[paFiltration (s - 1)] (A i) := fun i ↦
    (paFiltration.mono (by omega : N - 1 ≤ s - 1) _
      ((measurable_paVertexCount le_rfl) (MeasurableSet.of_discrete (s := {m : ℕ | i ≤ m})))).inter
      ((measurable_paVertexCount le_rfl) (MeasurableSet.of_discrete (s := {m : ℕ | i ≤ m})))
  let g : ℕ → PAOmega → ℝ := fun i ω ↦
    (phi f (s + 1))⁻¹ * (A i).indicator (fun ω' ↦ (paDegree (s + 1) i ω' : ℝ)) ω
  have hg_int : ∀ i ∈ Finset.Icc 1 N, Integrable (g i) (paLaw f) := fun i _ ↦ by
    have hm_ind : Measurable (fun ω ↦
        (A i).indicator (fun ω' ↦ (paDegree (s + 1) i ω' : ℝ)) ω) :=
      (((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
        (measurable_paDegree le_rfl)).mono (paFiltration.le s) le_rfl).indicator
        ((paFiltration.le (s - 1)) _ (hA_meas i))
    refine Integrable.of_bound (hm_ind.const_mul _).aestronglyMeasurable
      ((phi f (s + 1))⁻¹ * (2 * ((s + 1 : ℕ) : ℝ))) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hphi_succ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hphi_succ).le
    by_cases hmem : ω ∈ A i
    · rw [Set.indicator_of_mem hmem, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast paDegree_le_two_mul (by omega : 1 ≤ s + 1) ω
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      positivity
  have hae_lhs : paBlockMartingale f N (k + 1) =ᵐ[paLaw f]
      fun ω ↦ ∑ i ∈ Finset.Icc 1 N, g i ω := by
    filter_upwards [paLaw_validTraj f] with ω hω
    rw [paBlockMartingale_def, paBlockSumDeg_def, show N + (k + 1) = s + 1 by omega,
      div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    by_cases hmem : i ≤ paVertexCount N ω
    · have hmemA : ω ∈ A i :=
        ⟨hmem, hmem.trans (hω.paVertexCount_mono hN (Nat.le_add_right N k))⟩
      simp [hmem, hmemA]
    · have hnotA : ω ∉ A i := fun h ↦ hmem h.1
      simp [hmem, hnotA]
  have hsum_ce := condExp_finset_sum_paLaw' f (paFiltration (s - 1)) (Finset.Icc 1 N) g hg_int
  have hterm : ∀ i ∈ Finset.Icc 1 N,
      (paLaw f)[g i | paFiltration (s - 1)] =ᵐ[paLaw f] fun ω ↦
        (phi f (s + 1))⁻¹ * (A i).indicator (fun ω' ↦
          (1 + 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ))) * (paDegree s i ω' : ℝ)) ω := by
    intro i hi
    have hce := condExp_paDegree_indicator_mul_eq f hs (Finset.mem_Icc.mp hi).1
      (hA_meas i) (fun _ h ↦ h.2)
    have hsm := condExp_smul (m₀ := inferInstance) (μ := paLaw f) (phi f (s + 1))⁻¹
      ((A i).indicator (fun ω' ↦ (paDegree (s + 1) i ω' : ℝ))) (paFiltration (s - 1))
    filter_upwards [hsm, hce] with ω h1 h2
    change (paLaw f)[(phi f (s + 1))⁻¹ •
      ((A i).indicator (fun ω' ↦ (paDegree (s + 1) i ω' : ℝ))) | paFiltration (s - 1)] ω = _
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, paStepProb_sub_one hf hs]
  have hall := (Filter.eventually_all_finset (Finset.Icc 1 N)).mpr hterm
  symm
  refine (condExp_congr_ae hae_lhs).trans ?_
  filter_upwards [hsum_ce, hall, paLaw_validTraj f] with ω h1 h2 hω
  rw [h1, paBlockMartingale_def, paBlockSumDeg_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h2 i hi]
  by_cases hmem : i ≤ paVertexCount N ω
  · have hmemA : ω ∈ A i :=
      ⟨hmem, hmem.trans (hω.paVertexCount_mono hN (Nat.le_add_right N k))⟩
    rw [Set.indicator_of_mem hmemA, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
      ← mul_assoc, phi_inv_mul_factor hf hs]
  · have hnotA : ω ∉ A i := fun h ↦ hmem h.1
    simp [hmem, hnotA]

/-- Almost-sure increment bound `|W_{N, N+k+1} - W_{N, N+k}| ≤ 2 / φ(N + k + 1)`. -/
theorem paBlockMartingale_inc_bound {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    ∀ᵐ ω ∂(paLaw f),
      |paBlockMartingale f N (k + 1) ω - paBlockMartingale f N k ω| ≤ 2 / phi f (N + k + 1) := by
  filter_upwards [paLaw_validTraj f] with ω hω
  let s : ℕ := N + k
  have hs : 1 ≤ s := by omega
  have hphi_s := phi_pos hf hs
  have hphi_succ := phi_pos hf (by omega : 1 ≤ s + 1)
  let S : Finset ℕ := (Finset.Icc 1 N).filter (· ≤ paVertexCount N ω)
  have hDs : paBlockSumDeg N s ω = ∑ i ∈ S, (paDegree s i ω : ℝ) := by
    rw [paBlockSumDeg_def, ← Finset.sum_filter]
  have hDsucc : paBlockSumDeg N (s + 1) ω = ∑ i ∈ S, (paDegree (s + 1) i ω : ℝ) := by
    rw [paBlockSumDeg_def, ← Finset.sum_filter]
  have hmono_nat : ∑ i ∈ S, paDegree s i ω ≤ ∑ i ∈ S, paDegree (s + 1) i ω :=
    Finset.sum_le_sum fun i _ ↦ hω.paDegree_step_le hs i
  have hA1 : 0 ≤ paBlockSumDeg N (s + 1) ω - paBlockSumDeg N s ω := by
    rw [hDs, hDsucc]; exact sub_nonneg.mpr (by exact_mod_cast hmono_nat)
  have hA2 : paBlockSumDeg N (s + 1) ω - paBlockSumDeg N s ω ≤ 2 := by
    rw [hDs, hDsucc]
    have hcast : ((∑ i ∈ S, paDegree (s + 1) i ω - ∑ i ∈ S, paDegree s i ω : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast hω.sum_paDegree_subset_step_le hs S
    rwa [Nat.cast_sub hmono_nat, Nat.cast_sum, Nat.cast_sum] at hcast
  have hDs_nn : 0 ≤ paBlockSumDeg N s ω := by
    rw [hDs]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hDs_le : paBlockSumDeg N s ω ≤ 2 * (s : ℝ) := by
    rw [hDs]
    have hS_sub : S ⊆ Finset.Icc 1 (paVertexCount s ω) := fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      exact ⟨hi.1.1, hi.2.trans (hω.paVertexCount_mono hN (Nat.le_add_right N k))⟩
    exact_mod_cast (Finset.sum_le_sum_of_subset hS_sub).trans_eq (sum_paDegree_eq hs ω)
  let c : ℝ := 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ))
  have hc0 : 0 ≤ c := by
    dsimp only [c]
    have h1 : f ((s : ℝ) + 1) / (2 * (s : ℝ)) ≤ 1 / (2 * (s : ℝ)) :=
      div_le_div_of_nonneg_right (hf.le_one_nat hs) (by positivity)
    have h2 : 1 / (2 * (s : ℝ)) ≤ 1 / (s : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hs)]; linarith
    linarith
  have hc1 : c ≤ 1 / (s : ℝ) := by
    dsimp only [c]
    linarith [div_nonneg (hf.nonneg_nat hs) (by positivity : (0 : ℝ) ≤ 2 * s)]
  have hB1 : 0 ≤ c * paBlockSumDeg N s ω := mul_nonneg hc0 hDs_nn
  have hB2 : c * paBlockSumDeg N s ω ≤ 2 := by
    calc c * paBlockSumDeg N s ω ≤ (1 / (s : ℝ)) * (2 * (s : ℝ)) :=
          mul_le_mul hc1 hDs_le hDs_nn (by positivity)
      _ = 2 := by field_simp [Nat.cast_ne_zero.mpr (by omega : s ≠ 0)]
  have hdiff_eq : paBlockMartingale f N (k + 1) ω - paBlockMartingale f N k ω =
      ((paBlockSumDeg N (s + 1) ω - paBlockSumDeg N s ω) - c * paBlockSumDeg N s ω) /
        phi f (s + 1) := by
    rw [paBlockMartingale_def, paBlockMartingale_def, show N + (k + 1) = s + 1 by omega]
    change paBlockSumDeg N (s + 1) ω / phi f (s + 1) - paBlockSumDeg N s ω / phi f s = _
    rw [phi_succ f hs, show 1 + 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ)) = 1 + c by
      dsimp only [c]; ring]
    field_simp [hphi_s.ne', (by linarith : 1 + c ≠ 0)]
    ring
  rw [show N + k + 1 = s + 1 by omega, hdiff_eq, abs_div, abs_of_pos hphi_succ]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hphi_succ.le

private lemma integrableOn_Ioi_one_rpow_neg_two_xi {f : ℝ → ℝ} (hf : IsEdgeStepFn f)
    (hlim : Tendsto f atTop (𝓝 0)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ) * (xiReal f t) ^ (-2 : ℝ)) (Ioi 1) volume := by
  let ℓ : ℝ → ℝ := fun t ↦ (xiReal f t) ^ (-2 : ℝ)
  have hℓ_meas : Measurable ℓ := (measurable_xiReal f).pow_const (-2)
  have hℓ_sv : IsSlowlyVarying ℓ := (isSlowlyVarying_xiReal hf hlim).rpow_const (-2)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hℓ_sv.eventually_integrableOn_Ioi_rpow_mul hℓ_meas (by norm_num : (-2 : ℝ) < -1))
  let T : ℝ := max 1 T₁
  let M : ℝ := (xi f (max 1 ⌊T⌋₊)) ^ (-2 : ℝ)
  have hIoc_int : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ) * ℓ t) (Ioc 1 T) volume := by
    refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
      ((measurable_id.pow_const (-2)).mul hℓ_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hxi_ge : xi f (max 1 ⌊T⌋₊) ≤ xiReal f t := by
      rw [xiReal_def]
      exact xi_antitone hf (le_max_left 1 _) (max_le_max le_rfl (Nat.floor_mono ht.2))
    have hℓ_le : ℓ t ≤ M :=
      Real.rpow_le_rpow_of_nonpos (xi_pos hf (le_max_left 1 _)) hxi_ge (by norm_num)
    have hpow_le : t ^ (-2 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg (by linarith [ht.1])]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht.1.le (by norm_num))
    have hℓ_nn : 0 ≤ ℓ t :=
      Real.rpow_nonneg (by rw [xiReal_def]; exact (xi_pos hf (le_max_left 1 _)).le) _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) hℓ_nn)]
    exact (mul_le_mul hpow_le hℓ_le hℓ_nn zero_le_one).trans_eq (one_mul M)
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left 1 T₁)]
  exact hIoc_int.union ((hT₁ T₁ le_rfl).mono_set (Set.Ioi_subset_Ioi (le_max_right 1 T₁)))

/-- Karamata quadratic-increment tail bound: there exists `C_K > 0` depending only on `f` such that
`∑_{k < m} (2 / φ(N + k + 1))² ≤ C_K / (φ(N) ξ(N))` for all `N ≥ 1` and `m : ℕ`. -/
theorem karamata_phi_sq_tail_bound {f : ℝ → ℝ} (hf : IsEdgeStepFn f)
    (hlim : Tendsto f atTop (𝓝 0)) :
    ∃ C_K > 0, ∀ N : ℕ, 1 ≤ N → ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (2 / phi f (N + k + 1)) ^ 2 ≤ C_K / (phi f N * xi f N) := by
  let ℓ : ℝ → ℝ := fun t ↦ (xiReal f t) ^ (-2 : ℝ)
  have hℓ_meas : Measurable ℓ := (measurable_xiReal f).pow_const (-2)
  have hℓ_sv : IsSlowlyVarying ℓ := (isSlowlyVarying_xiReal hf hlim).rpow_const (-2)
  have hIoi1 := integrableOn_Ioi_one_rpow_neg_two_xi hf hlim
  have hℓ_pos : ∀ x : ℝ, 0 < ℓ x := fun _ ↦
    Real.rpow_pos_of_pos (by rw [xiReal_def]; exact xi_pos hf (le_max_left 1 _)) _
  have htail := karamata_integral_tail hℓ_meas hℓ_sv (by norm_num : (-2 : ℝ) < -1)
  have hg_ne : ∀ᶠ x : ℝ in atTop, -(x ^ (1 + (-2 : ℝ)) * ℓ x / (1 + (-2 : ℝ))) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hx _).ne'
      (hℓ_pos x).ne') (by norm_num))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (((isEquivalent_iff_tendsto_one hg_ne).mp htail).eventually
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let N₀ : ℕ := max 1 ⌈X₀⌉₊
  have hN₀ : 1 ≤ N₀ := le_max_left 1 _
  have hIoi_N_ge : ∀ N : ℕ, N₀ ≤ N →
      ∫ t in Ioi (N : ℝ), t ^ (-2 : ℝ) * ℓ t ≤ 2 / (phi f N * xi f N) := fun N hN ↦ by
    have hN1 : 1 ≤ N := hN₀.trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hr := hX₀ (N : ℝ) ((Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right 1 _).trans hN))
    have hg_eq : -((N : ℝ) ^ (1 + (-2 : ℝ)) * ℓ (N : ℝ) / (1 + (-2 : ℝ))) =
        1 / (phi f N * xi f N) := by
      rw [show (1 + (-2 : ℝ)) = -1 by norm_num, div_neg, div_one, neg_neg]
      dsimp only [ℓ]
      rw [xiReal_natCast f hN1, Real.rpow_neg hNpos.le, Real.rpow_one,
        Real.rpow_neg (xi_pos hf hN1).le, Real.rpow_two, phi_eq_mul_xi f hN1]
      field_simp [hNpos.ne', (xi_pos hf hN1).ne']
    rw [Pi.div_apply, hg_eq] at hr
    have hmul := (div_lt_iff₀ (div_pos one_pos (mul_pos (phi_pos hf hN1) (xi_pos hf hN1)))).mp hr
    rw [mul_one_div] at hmul; exact hmul.le
  have hcell : ∀ s : ℕ, 1 ≤ s →
      (2 / phi f (s + 1)) ^ 2 ≤ 16 * ∫ t in (s : ℝ)..((s + 1 : ℕ) : ℝ), t ^ (-2 : ℝ) * ℓ t := by
    intro s hs
    have hle : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ s
    have hint_s :
        IntervalIntegrable (fun t ↦ t ^ (-2 : ℝ) * ℓ t) volume (s : ℝ) ((s + 1 : ℕ) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
        (hIoi1.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by exact_mod_cast hs))))
    have hne_pt : ∀ᵐ t ∂(volume.restrict (Ioc (s : ℝ) ((s + 1 : ℕ) : ℝ))),
        t ≠ ((s + 1 : ℕ) : ℝ) := by
      rw [ae_iff, Measure.restrict_apply₀ (by simp)]
      exact measure_mono_null (fun x hx ↦ by simpa using hx.1) (measure_singleton _)
    have hsub_ae : ∀ᵐ t ∂(volume.restrict (Ioc (s : ℝ) ((s + 1 : ℕ) : ℝ))),
        (2 / phi f (s + 1)) ^ 2 ≤ 16 * (t ^ (-2 : ℝ) * ℓ t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_pt] with t ht hne
      have ht_lt : t < (s : ℝ) + 1 :=
        lt_of_le_of_ne (by exact_mod_cast ht.2) (by exact_mod_cast hne)
      have hfl : ⌊t⌋₊ = s := Nat.floor_eq_iff (by linarith [ht.1]) |>.mpr ⟨ht.1.le, ht_lt⟩
      have hxiReal_t : xiReal f t = xi f s := by rw [xiReal_def, hfl, max_eq_right hs]
      have hxi_succ : xi f s / 2 ≤ xi f (s + 1) := by
        rw [xi_succ f hs]
        have hdiv : f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hf.le_one_nat hs]
        nlinarith [xi_pos hf hs]
      have ht_pos : 0 < t := by linarith [ht.1]
      have ht_pow : ((s : ℝ) + 1) ^ (-2 : ℝ) ≤ t ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ht_pos ht_lt.le (by norm_num)
      have hxi_pow : (xi f (s + 1)) ^ (-2 : ℝ) ≤ 4 * (xi f s) ^ (-2 : ℝ) := by
        have hle2 : (xi f s / 2) ^ (-2 : ℝ) = 4 * (xi f s) ^ (-2 : ℝ) := by
          rw [div_eq_mul_inv, Real.mul_rpow (xi_pos hf hs).le (by norm_num)]; norm_num; ring
        rw [← hle2]
        exact Real.rpow_le_rpow_of_nonpos (half_pos (xi_pos hf hs)) hxi_succ (by norm_num)
      have hsq : (2 / phi f (s + 1)) ^ 2 =
          4 * ((s : ℝ) + 1) ^ (-2 : ℝ) * (xi f (s + 1)) ^ (-2 : ℝ) := by
        rw [phi_eq_mul_xi f (by omega : 1 ≤ s + 1), Nat.cast_add, Nat.cast_one,
          Real.rpow_neg (by positivity), Real.rpow_neg (xi_pos hf (by omega)).le,
          Real.rpow_two, Real.rpow_two]
        field_simp [(by positivity : (s : ℝ) + 1 ≠ 0), (xi_pos hf (by omega)).ne']; norm_num
      have hℓ_eq : ℓ t = (xi f s) ^ (-2 : ℝ) := by dsimp only [ℓ]; rw [hxiReal_t]
      rw [hsq, hℓ_eq]
      have h16 : (4 : ℝ) * ((s : ℝ) + 1) ^ (-2 : ℝ) * (xi f (s + 1)) ^ (-2 : ℝ) ≤
          4 * t ^ (-2 : ℝ) * (4 * (xi f s) ^ (-2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht_pow (by norm_num)) hxi_pow
          (Real.rpow_nonneg (xi_pos hf (by omega)).le _)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _))
      linarith
    have hmono := setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint_s).const_mul 16) hsub_ae
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      show ((s + 1 : ℕ) : ℝ) - (s : ℝ) = 1 by push_cast; ring, ENNReal.toReal_ofReal zero_le_one,
      one_mul] at hmono
    rwa [intervalIntegral.integral_of_le hle, ← integral_const_mul]
  have hsum_Ioi : ∀ N : ℕ, 1 ≤ N → ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (2 / phi f (N + k + 1)) ^ 2 ≤
        16 * ∫ t in Ioi (N : ℝ), t ^ (-2 : ℝ) * ℓ t := fun N hN m ↦ by
    have hsum_adj : ∑ k ∈ Finset.range m,
          ∫ t in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), t ^ (-2 : ℝ) * ℓ t =
        ∫ t in (N : ℝ)..((N + m : ℕ) : ℝ), t ^ (-2 : ℝ) * ℓ t := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show ((N + m + 1 : ℕ) : ℝ) = ((N + (m + 1) : ℕ) : ℝ) by
          push_cast; ring]
        refine intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le
            (by exact_mod_cast Nat.le_add_right N m)).mpr
            (hIoi1.mono_set (Set.Ioc_subset_Ioi_self.trans
              (Set.Ioi_subset_Ioi (by exact_mod_cast hN)))))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le
            (by exact_mod_cast Nat.add_le_add_left (Nat.le_succ m) N)).mpr
            (hIoi1.mono_set (Set.Ioc_subset_Ioi_self.trans
              (Set.Ioi_subset_Ioi (by exact_mod_cast (by omega : 1 ≤ N + m))))))
    have hsum_step : ∑ k ∈ Finset.range m, (2 / phi f (N + k + 1)) ^ 2 ≤
        16 * ∑ k ∈ Finset.range m,
          ∫ t in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), t ^ (-2 : ℝ) * ℓ t := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hcell (N + k) (by omega)
    have hmono_Ioi : ∫ t in (N : ℝ)..((N + m : ℕ) : ℝ), t ^ (-2 : ℝ) * ℓ t ≤
        ∫ t in Ioi (N : ℝ), t ^ (-2 : ℝ) * ℓ t := by
      rw [intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_add_right N m)]
      refine setIntegral_mono_set (hIoi1.mono_set (Set.Ioi_subset_Ioi (by exact_mod_cast hN)))
        ?_ Set.Ioc_subset_Ioi_self.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (lt_of_le_of_lt (Nat.cast_nonneg N) ht).le _)
        (hℓ_pos t).le
    exact hsum_step.trans (mul_le_mul_of_nonneg_left (hsum_adj ▸ hmono_Ioi) (by norm_num))
  let I₁ : ℝ := ∫ t in Ioi (1 : ℝ), t ^ (-2 : ℝ) * ℓ t
  let M_fin : ℝ := (Finset.Icc 1 N₀).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN₀⟩⟩
    (fun j ↦ phi f j * xi f j)
  have hM_fin_pos : 0 < M_fin := (mul_pos (phi_pos hf le_rfl) (xi_pos hf le_rfl)).trans_le
    (Finset.le_sup' (fun j ↦ phi f j * xi f j) (Finset.mem_Icc.mpr ⟨le_rfl, hN₀⟩))
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (hℓ_pos t).le
  refine ⟨max 32 (16 * I₁ * M_fin), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun N hN m ↦ (hsum_Ioi N hN m).trans ?_⟩
  rcases le_or_gt N₀ N with hN_ge | hN_lt
  · calc 16 * ∫ t in Ioi (N : ℝ), t ^ (-2 : ℝ) * ℓ t
        ≤ 16 * (2 / (phi f N * xi f N)) :=
          mul_le_mul_of_nonneg_left (hIoi_N_ge N hN_ge) (by norm_num)
      _ = 32 / (phi f N * xi f N) := by ring
      _ ≤ max 32 (16 * I₁ * M_fin) / (phi f N * xi f N) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (mul_pos (phi_pos hf hN) (xi_pos hf hN)).le
  · have hI_le : ∫ t in Ioi (N : ℝ), t ^ (-2 : ℝ) * ℓ t ≤ I₁ := by
      refine setIntegral_mono_set hIoi1 ?_
        (Set.Ioi_subset_Ioi (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (hℓ_pos t).le
    have hle_M : phi f N * xi f N ≤ M_fin :=
      Finset.le_sup' (fun j ↦ phi f j * xi f j) (Finset.mem_Icc.mpr ⟨hN, hN_lt.le⟩)
    have h16 : 16 * ∫ t in Ioi (N : ℝ), t ^ (-2 : ℝ) * ℓ t ≤
        (16 * I₁ * M_fin) / (phi f N * xi f N) := by
      rw [le_div_iff₀ (mul_pos (phi_pos hf hN) (xi_pos hf hN))]
      calc (16 * ∫ t in Ioi (N : ℝ), t ^ (-2 : ℝ) * ℓ t) * (phi f N * xi f N)
          ≤ (16 * I₁) * M_fin := mul_le_mul (by linarith) hle_M
            (mul_pos (phi_pos hf hN) (xi_pos hf hN)).le (by positivity)
        _ = 16 * I₁ * M_fin := by ring
    exact h16.trans (div_le_div_of_nonneg_right (le_max_right _ _)
      (mul_pos (phi_pos hf hN) (xi_pos hf hN)).le)

private lemma probReal_bad_block_le_exp {f : ℝ → ℝ} (hf : IsEdgeStepFn f)
    {C_K : ℝ} (hCK : 0 < C_K)
    (htail : ∀ N : ℕ, 1 ≤ N → ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (2 / phi f (N + k + 1)) ^ 2 ≤ C_K / (phi f N * xi f N))
    {N : ℕ} (hN : 1 ≤ N) :
    (paLaw f).real {ω | ∃ k : ℕ, paBlockMartingale f N k ω ≤ (N : ℝ) / phi f N} ≤
      Real.exp (-(1 / (2 * C_K)) * (N : ℝ)) := by
  let W : ℕ → PAOmega → ℝ := paBlockMartingale f N
  have hM : Martingale W (paShiftFiltration N) (paLaw f) := martingale_paBlockMartingale hf hN
  let E : ℕ → Set PAOmega := fun M ↦ {ω | ∃ k ≤ M, W k ω ≤ (N : ℝ) / phi f N}
  have hE_mono : Monotone E := fun _ _ hM12 _ ⟨k, hkM, hkW⟩ ↦ ⟨k, hkM.trans hM12, hkW⟩
  have hE_union : {ω | ∃ k : ℕ, W k ω ≤ (N : ℝ) / phi f N} = ⋃ M : ℕ, E M := by
    ext ω; simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  have hM_bound : ∀ M : ℕ, (paLaw f).real (E M) ≤ Real.exp (-(1 / (2 * C_K)) * (N : ℝ)) := by
    intro M
    cases M with
    | zero =>
      have hemp : E 0 = ∅ := by
        ext ω; simp only [E, Set.mem_ofPred_eq, Nat.le_zero, exists_eq_left,
          Set.mem_empty_iff_false, iff_false, not_le]
        change (N : ℝ) / phi f N < paBlockMartingale f N 0 ω
        rw [paBlockMartingale_zero f hN ω]
        exact div_lt_div_of_pos_right (by linarith [(Nat.cast_pos.mpr hN : (0 : ℝ) < N)])
          (phi_pos hf hN)
      rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
    | succ M' =>
      let M : ℕ := M' + 1
      let τ₀ : PAOmega → ℕ := hittingBtwn W (Set.Iic ((N : ℝ) / phi f N)) 0 M
      let τ : PAOmega → ℕ∞ := fun ω ↦ (τ₀ ω : ℕ∞)
      have hτ : IsStoppingTime (paShiftFiltration N) τ :=
        hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Iic
      let Wτ : ℕ → PAOmega → ℝ := stoppedProcess W τ
      have hsub_τ : Submartingale Wτ (paShiftFiltration N) (paLaw f) :=
        hM.submartingale.stoppedProcess hτ
      have hsup_τ : Supermartingale Wτ (paShiftFiltration N) (paLaw f) := by
        have hneg_sub := hM.supermartingale.neg.stoppedProcess hτ
        have hneg_eq : stoppedProcess (-W) τ = -Wτ := rfl
        rw [hneg_eq] at hneg_sub
        exact neg_neg Wτ ▸ hneg_sub.neg
      have hM_τ : Martingale Wτ (paShiftFiltration N) (paLaw f) :=
        martingale_iff.mpr ⟨hsup_τ, hsub_τ⟩
      let a : ℕ → ℝ≥0 := fun k ↦ ⟨2 / phi f (N + k + 1),
        div_nonneg zero_le_two (phi_pos hf (by omega)).le⟩
      have hinc : ∀ k < M, ∀ᵐ ω ∂(paLaw f), |Wτ (k + 1) ω - Wτ k ω| ≤ (a k : ℝ) := fun k _ ↦ by
        filter_upwards [paBlockMartingale_inc_bound hf hN k] with ω hω
        dsimp only [Wτ, a]
        rcases le_or_gt (τ ω) (k : ℕ∞) with hle | hlt
        · have hle1 : τ ω ≤ ((k + 1 : ℕ) : ℕ∞) :=
            hle.trans (show (k : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.le_succ k)
          rw [stoppedProcess_eq_of_ge hle, stoppedProcess_eq_of_ge hle1, sub_self, abs_zero]
          exact div_nonneg zero_le_two (phi_pos hf (by omega)).le
        · have hlt_nat : k < τ₀ ω := by
            change (k : ℕ∞) < (τ₀ ω : ℕ∞) at hlt; exact_mod_cast hlt
          have hle_k1 : ((k + 1 : ℕ) : ℕ∞) ≤ τ ω := by
            change ((k + 1 : ℕ) : ℕ∞) ≤ (τ₀ ω : ℕ∞); exact_mod_cast hlt_nat
          rw [stoppedProcess_eq_of_le hlt.le, stoppedProcess_eq_of_le hle_k1]
          exact hω
      let lam : ℝ := (N : ℝ) / phi f N
      have haz := azuma_hoeffding_one_sided hM_τ M hinc
        (div_nonneg (Nat.cast_nonneg N) (phi_pos hf hN).le)
      have hsub_set : E M ⊆ {ω | Wτ M ω - Wτ 0 ω ≤ -lam} := fun ω ⟨k, hkM, hkW⟩ ↦ by
        have hmem := stoppedValue_hittingBtwn_mem
          (⟨k, ⟨Nat.zero_le k, hkM⟩, hkW⟩ : ∃ j ∈ Set.Icc 0 M, W j ω ∈ Set.Iic lam)
        have hτ_le : τ ω ≤ (M : ℕ∞) := by
          change (τ₀ ω : ℕ∞) ≤ (M : ℕ∞)
          exact_mod_cast hittingBtwn_le (u := W) (s := Set.Iic lam) (n := 0) (m := M) ω
        have h0_le : ((0 : ℕ) : ℕ∞) ≤ τ ω := by
          change ((0 : ℕ) : ℕ∞) ≤ (τ₀ ω : ℕ∞); exact_mod_cast Nat.zero_le (τ₀ ω)
        have hW_M : Wτ M ω ≤ lam := by
          dsimp only [Wτ]; rw [stoppedProcess_eq_of_ge hτ_le]; exact hmem
        have hW_0 : Wτ 0 ω = 2 * lam := by
          dsimp only [Wτ]; rw [stoppedProcess_eq_of_le h0_le]
          change paBlockMartingale f N 0 ω = 2 * ((N : ℝ) / phi f N)
          rw [paBlockMartingale_zero f hN ω]; ring
        simp only [Set.mem_ofPred_eq]; linarith
      have hsum_pos : 0 < ∑ k ∈ Finset.range M, (a k : ℝ) ^ 2 :=
        (sq_pos_of_pos (div_pos two_pos (phi_pos hf (by omega)))).trans_le
          (Finset.single_le_sum (f := fun k ↦ (a k : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_range.mpr (Nat.succ_pos M')))
      have hexp_le : -lam ^ 2 / (2 * ∑ k ∈ Finset.range M, (a k : ℝ) ^ 2) ≤
          -(1 / (2 * C_K)) * (N : ℝ) := by
        have hphi_pos := phi_pos hf hN
        have hxi_pos := xi_pos hf hN
        have hsum_le : ∑ k ∈ Finset.range M, (a k : ℝ) ^ 2 ≤ C_K / (phi f N * xi f N) :=
          htail N hN M
        have hRHS_eq : lam ^ 2 / (2 * (C_K / (phi f N * xi f N))) = (1 / (2 * C_K)) * (N : ℝ) := by
          dsimp only [lam]; rw [phi_eq_mul_xi f hN]
          field_simp [(Nat.cast_pos.mpr hN).ne', hxi_pos.ne', hCK.ne']
        rw [show -(1 / (2 * C_K)) * (N : ℝ) = -((1 / (2 * C_K)) * (N : ℝ)) by ring,
          ← hRHS_eq, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg lam) (mul_pos two_pos hsum_pos)
          (mul_le_mul_of_nonneg_left hsum_le two_pos.le)
      exact (measureReal_mono hsub_set).trans (haz.trans (Real.exp_le_exp.mpr hexp_le))
  rw [hE_union, measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
    (le_of_tendsto (tendsto_measure_iUnion_atTop hE_mono) (Eventually.of_forall fun M ↦ ?_))
  have hM' := hM_bound M
  rw [measureReal_def] at hM'
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr hM'

private lemma measurableSet_degLowerEvent (f : ℝ → ℝ) (N : ℕ) :
    MeasurableSet {ω : PAOmega | ∀ t : ℕ, 1 ≤ t →
      ∃ i ∈ Finset.Icc 1 N, phi f t / phi f N ≤ (paDegree t i ω : ℝ)} := by
  rw [show {ω : PAOmega | ∀ t : ℕ, 1 ≤ t →
        ∃ i ∈ Finset.Icc 1 N, phi f t / phi f N ≤ (paDegree t i ω : ℝ)} =
      ⋂ t ∈ Set.Ici (1 : ℕ), ⋃ i ∈ Finset.Icc 1 N,
        {ω : PAOmega | phi f t / phi f N ≤ (paDegree t i ω : ℝ)} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_Ici, Set.mem_iUnion,
      Finset.mem_Icc, exists_prop]]
  refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
    Finset.measurableSet_biUnion (Finset.Icc 1 N) fun i _ ↦ measurableSet_le measurable_const ?_
  exact ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
    (measurable_paDegree le_rfl)).mono (paFiltration.le (t - 1)) le_rfl

/-- Quantitative all-times lower bound on the maximum degree among the first `N` vertices: if
`f(t) → 0`, there exists `C_f > 0` depending only on `f` such that with probability at least
`1 - exp(-C_f N)`, for every `t ≥ 1` some `i ∈ {1, ..., N}` satisfies
`d_t(i) ≥ φ(t) / φ(N)`. -/
theorem deg_lower_bound_all_times {f : ℝ → ℝ} (hf : IsEdgeStepFn f)
    (hlim : Tendsto f atTop (𝓝 0)) :
    ∃ C_f > 0, ∀ N : ℕ, 1 ≤ N →
      1 - Real.exp (-C_f * (N : ℝ)) ≤
        (paLaw f).real {ω | ∀ t : ℕ, 1 ≤ t →
          ∃ i ∈ Finset.Icc 1 N, phi f t / phi f N ≤ (paDegree t i ω : ℝ)} := by
  obtain ⟨C_K, hCK, htail⟩ := karamata_phi_sq_tail_bound hf hlim
  refine ⟨1 / (2 * C_K), div_pos one_pos (by positivity), fun N hN ↦ ?_⟩
  let G : Set PAOmega := {ω | ∀ t : ℕ, 1 ≤ t →
    ∃ i ∈ Finset.Icc 1 N, phi f t / phi f N ≤ (paDegree t i ω : ℝ)}
  let B : Set PAOmega := {ω | ∃ k : ℕ, paBlockMartingale f N k ω ≤ (N : ℝ) / phi f N}
  have hsub_compl : Gᶜ ⊆ {ω | ¬ IsValidPATraj ω} ∪ B := fun ω hnotG ↦ by
    by_cases hω : IsValidPATraj ω
    · right; by_contra hnotB; apply hnotG; intro t ht
      rcases le_or_gt t N with htN | hNt
      · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, ((div_le_one (phi_pos hf hN)).mpr
          (phi_mono hf ht htN)).trans ?_⟩
        exact_mod_cast hω.one_le_paDegree ht le_rfl (paVertexCount_pos t ω)
      · have hW_gt : (N : ℝ) / phi f N < paBlockMartingale f N (t - N) ω := by
          by_contra hle; push Not at hle; exact hnotB ⟨t - N, hle⟩
        rw [paBlockMartingale_def, show N + (t - N) = t by omega] at hW_gt
        have hphi_t := phi_pos hf ht
        have hphi_N := phi_pos hf hN
        have hsum_gt : (N : ℝ) * (phi f t / phi f N) < paBlockSumDeg N t ω := by
          linarith [(lt_div_iff₀ hphi_t).mp hW_gt,
            show (N : ℝ) / phi f N * phi f t = (N : ℝ) * (phi f t / phi f N) by ring]
        by_contra hnone; push Not at hnone
        have hterm_lt : ∀ i ∈ Finset.Icc 1 N,
            (if i ≤ paVertexCount N ω then (paDegree t i ω : ℝ) else 0) <
              phi f t / phi f N := fun i hi ↦ by
          split_ifs; exacts [hnone i hi, div_pos hphi_t hphi_N]
        have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
          hterm_lt
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ← paBlockSumDeg_def] at hsum_lt
        linarith
    · exact Or.inl hω
  have hnull : (paLaw f).real {ω | ¬ IsValidPATraj ω} = 0 := by
    rw [measureReal_def, ae_iff.mp (paLaw_validTraj f), ENNReal.toReal_zero]
  have hGc_le : (paLaw f).real Gᶜ ≤ Real.exp (-(1 / (2 * C_K)) * (N : ℝ)) :=
    (measureReal_mono hsub_compl).trans ((measureReal_union_le _ _).trans
      (by rw [hnull, zero_add]; exact probReal_bad_block_le_exp hf hCK htail hN))
  have hcompl := measureReal_compl (μ := paLaw f) (measurableSet_degLowerEvent f N)
  rw [probReal_univ] at hcompl
  linarith

/-- Almost sure eventual lower bound on the maximum degree: if `f(t) → 0`, then almost surely
there exists `N₀ ≥ 1` such that for every `t ≥ N₀`, some vertex `i ∈ {1, ..., V_t}` satisfies
`d_t(i) ≥ φ(t) / φ(N₀)`. -/
theorem deg_lower_bound_eventually {f : ℝ → ℝ} (hf : IsEdgeStepFn f)
    (hlim : Tendsto f atTop (𝓝 0)) :
    ∀ᵐ ω ∂(paLaw f), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ t : ℕ, N₀ ≤ t →
        ∃ i ∈ Finset.Icc 1 (paVertexCount t ω),
          phi f t / phi f N₀ ≤ (paDegree t i ω : ℝ) := by
  obtain ⟨C_f, hCf, hbound⟩ := deg_lower_bound_all_times hf hlim
  let G : ℕ → Set PAOmega := fun N ↦ {ω | ∀ t : ℕ, 1 ≤ t →
    ∃ i ∈ Finset.Icc 1 N, phi f t / phi f N ≤ (paDegree t i ω : ℝ)}
  let s : ℕ → Set PAOmega := fun N ↦ (G (N + 1))ᶜ
  have hs_le : ∀ N : ℕ, (paLaw f) (s N) ≤ ENNReal.ofReal (Real.exp (-C_f * ((N + 1 : ℕ) : ℝ))) := by
    intro N
    have hb := hbound (N + 1) (Nat.succ_pos N)
    have hcompl := measureReal_compl (μ := paLaw f) (measurableSet_degLowerEvent f (N + 1))
    rw [probReal_univ] at hcompl
    have hreal : (paLaw f).real (s N) ≤ Real.exp (-C_f * ((N + 1 : ℕ) : ℝ)) := by
      dsimp only [s, G] at hcompl ⊢; linarith
    rw [measureReal_def] at hreal
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr hreal
  have hgeom : Summable (fun N : ℕ ↦ Real.exp (-C_f * ((N + 1 : ℕ) : ℝ))) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hCf))).mul_left (Real.exp (-C_f))).congr
      fun N ↦ by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have htsum_ne_top : ∑' N : ℕ, (paLaw f) (s N) ≠ ∞ := by
    have hfin : ∑' N : ℕ, ENNReal.ofReal (Real.exp (-C_f * ((N + 1 : ℕ) : ℝ))) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hgeom]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin (tsum_le_tsum hs_le)
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  rw [eventually_atTop] at hω
  obtain ⟨N₁, hN₁⟩ := hω
  have hmem : ω ∈ G (N₁ + 1) := by simpa only [s, Set.mem_compl_iff, not_not] using hN₁ N₁ le_rfl
  refine ⟨N₁ + 1, Nat.succ_pos N₁, fun t ht ↦ ?_⟩
  obtain ⟨i, hi_mem, hi_deg⟩ := hmem t ((Nat.succ_le_succ (Nat.zero_le N₁)).trans ht)
  have hphi_ge1 : 1 ≤ phi f t / phi f (N₁ + 1) :=
    (one_le_div (phi_pos hf (Nat.succ_pos N₁))).mpr (phi_mono hf (Nat.succ_pos N₁) ht)
  have hdeg_pos : 0 < paDegree t i ω := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (hphi_ge1.trans hi_deg)
  have hiV : i ≤ paVertexCount t ω := by
    by_contra hnot
    have := paDegree_eq_zero_of_lt ω (Or.inr (lt_of_not_ge hnot))
    omega
  exact ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi_mem).1, hiV⟩, hi_deg⟩

end Papers.arxiv_2103_16708
