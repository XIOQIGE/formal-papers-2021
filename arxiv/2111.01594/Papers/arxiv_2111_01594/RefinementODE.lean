module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2111_01594.FlowSensitivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Refinement ODE System, Integral Representation, and Refinement Kernel Bounds

Formalization of the linear refinement ODE system $(v^{(n)}, w^{(n)})$, its variation-of-constants
integral representation (Lemma E.3), leading-order $O(1/n)$ and $O(c^{k_1}_{k_2})$ scaling bounds,
and first- and second-order spatial partial-derivative bounds for the quadratic refinement kernel
$g_{(k, s)}(\mathbf{y}, u)$ from Section 4.3, Appendix B.2, Appendix C.2, Appendix E.3, and
Appendix E.4 of Allmeier and Gast (`arXiv:2111.01594v1`), proved under standard Lean axioms.

## Main declarations

* `HeterogeneousPopulation.refinementDriftVW`, `HeterogeneousPopulation.refinementVW`,
  `HeterogeneousPopulation.refinementV`, `HeterogeneousPopulation.refinementW`: global linear
  refinement ODE system, componentwise derivatives, and Grönwall uniqueness
  `HeterogeneousPopulation.eq_refinementVW_of_hasDerivAt`.
* `HeterogeneousPopulation.refinementKernel`, `HeterogeneousPopulation.refinementV_eq_integral`,
  `HeterogeneousPopulation.refinementV_eq_integral_sum`,
  `HeterogeneousPopulation.refinementW_eq_integral`,
  `HeterogeneousPopulation.connection_ode_integral_form`: Lemma E.3 integral representations.
* `refinementKernelConst`, `refinementVConst`, `refinementWConst`, `refinementKernelDerivConst1`,
  `refinementKernelDerivConst2`, and uniform scaling bounds `abs_refinementKernel_le`,
  `abs_refinementV_le`, `abs_refinementW_le`, `abs_coordPartial_refinementKernel_le`,
  `abs_coordPartial2_refinementKernel_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

/-! ### 1. Parametric Diagonal-Integral Leibniz Rule and Weight Contractions -/

private theorem continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (hf a).fun_add ih
  exact h Finset.univ

private theorem intervalIntegral_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) (a b : ℝ) :
    ∫ τ in a..b, ∑ i : ι, f i τ = ∑ i : ι, ∫ τ in a..b, f i τ := by
  classical
  have h : ∀ s : Finset ι, ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      have hs : Continuous (fun τ ↦ ∑ j ∈ s, f j τ) := by
        clear ih hi; induction s using Finset.induction with
        | empty => simpa using continuous_const
        | @insert c u hc ihu => simpa only [Finset.sum_insert hc] using (hf c).fun_add ihu
      simp only [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add ((hf i).intervalIntegrable a b)
        (hs.intervalIntegrable a b), ih]
  exact h Finset.univ

private theorem uIoc_abs_sub_le {r t s : ℝ} (hr : r ∈ uIoc t s) : |r - t| ≤ |s - t| := by
  have h := uIoc_subset_uIcc hr
  rcases le_total t s with hts | hts
  · rw [uIcc_of_le hts] at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr hts)]; linarith [h.2]
  · rw [uIcc_of_ge hts] at h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hts)]; linarith [h.1]

private theorem hasDerivAt_diag_integral {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, H (τ, s))
      (H (t, t) + ∫ τ in (0 : ℝ)..t, deriv (fun s ↦ H (τ, s)) t) t := by
  let H₂ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ H q (0, 1)
  have hH_cont : Continuous H := hH.continuous
  have hH₂_cont : Continuous H₂ :=
    ((hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hH_snd (τ r : ℝ) : HasDerivAt (fun s ↦ H (τ, s)) (H₂ (τ, r)) r :=
    (hH.differentiable (by simp) (τ, r)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r τ).prodMk (hasDerivAt_id' r))
  simp_rw [show ∀ τ, deriv (fun s ↦ H (τ, s)) t = H₂ (τ, t) from fun τ ↦ (hH_snd τ t).deriv]
  have hintH (s a b : ℝ) : IntervalIntegrable (fun τ ↦ H (τ, s)) volume a b :=
    (hH_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hintH₂ (a b : ℝ) : IntervalIntegrable (fun τ ↦ H₂ (τ, t)) volume a b :=
    (hH₂_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  let R : ℝ := |t| + 1
  have hK : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let ε : ℝ := c / (2 * (R + 1))
  have hε : 0 < ε := div_pos hc (by dsimp [R]; positivity)
  obtain ⟨δ₁, hδ₁, hunifH⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hH_cont.continuousOn)
      ε hε
  obtain ⟨δ₂, hδ₂, hunifH₂⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hH₂_cont.continuousOn)
      ε hε
  filter_upwards [Metric.ball_mem_nhds t (lt_min zero_lt_one (lt_min hδ₁ hδ₂))] with s hs
  have hst : |s - t| < min 1 (min δ₁ δ₂) := by simpa [Real.dist_eq] using hs
  have htR : t ∈ Icc (-R) R := ⟨by dsimp [R]; linarith [neg_le_abs t],
    by dsimp [R]; linarith [le_abs_self t]⟩
  have h0R : (0 : ℝ) ∈ Icc (-R) R := ⟨by dsimp [R]; linarith [abs_nonneg t],
    by dsimp [R]; linarith [abs_nonneg t]⟩
  obtain ⟨hs1, hs2⟩ := abs_lt.mp (hst.trans_le (min_le_left _ _))
  have hsR : s ∈ Icc (-R) R := ⟨by dsimp [R]; linarith [neg_le_abs t],
    by dsimp [R]; linarith [le_abs_self t]⟩
  have hdecomp : (∫ τ in (0 : ℝ)..s, H (τ, s)) - (∫ τ in (0 : ℝ)..t, H (τ, t)) -
        (s - t) • (H (t, t) + ∫ τ in (0 : ℝ)..t, H₂ (τ, t)) =
      (∫ τ in t..s, (H (τ, s) - H (t, t))) +
        ∫ τ in (0 : ℝ)..t, (H (τ, s) - H (τ, t) - (s - t) * H₂ (τ, t)) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (hintH s 0 t) (hintH s t s)).symm
    have h2 : ∫ τ in t..s, (H (τ, s) - H (t, t)) =
        (∫ τ in t..s, H (τ, s)) - (s - t) * H (t, t) := by
      rw [intervalIntegral.integral_sub (hintH s t s) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    have h3 : ∫ τ in (0 : ℝ)..t, (H (τ, s) - H (τ, t) - (s - t) * H₂ (τ, t)) =
        (∫ τ in (0 : ℝ)..t, H (τ, s)) - (∫ τ in (0 : ℝ)..t, H (τ, t)) -
          (s - t) * ∫ τ in (0 : ℝ)..t, H₂ (τ, t) := by
      rw [intervalIntegral.integral_sub ((hintH s 0 t).sub (hintH t 0 t))
        ((hintH₂ 0 t).const_mul (s - t)),
        intervalIntegral.integral_sub (hintH s 0 t) (hintH t 0 t),
        intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]; rw [h1, h2, h3]; ring
  have hI1 : ‖∫ τ in t..s, (H (τ, s) - H (t, t))‖ ≤ ε * |s - t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      have hτR : τ ∈ Icc (-R) R := uIcc_subset_Icc htR hsR (uIoc_subset_uIcc hτ)
      have hd1 : |s - t| < δ₁ := hst.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hd : dist (τ, s) (t, t) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt ((uIoc_abs_sub_le hτ).trans_lt hd1) hd1
      exact (hunifH (τ, s) ⟨hτR, hsR⟩ (t, t) ⟨htR, htR⟩ hd).le
  have hI2 : ‖∫ τ in (0 : ℝ)..t, (H (τ, s) - H (τ, t) - (s - t) * H₂ (τ, t))‖ ≤
      (ε * |s - t|) * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      have hτR : τ ∈ Icc (-R) R := uIcc_subset_Icc h0R htR (uIoc_subset_uIcc hτ)
      have hftc : H (τ, s) - H (τ, t) - (s - t) * H₂ (τ, t) =
          ∫ r in t..s, (H₂ (τ, r) - H₂ (τ, t)) := by
        have hd : ∀ r ∈ uIcc t s,
            HasDerivAt (fun ξ ↦ H (τ, ξ) - ξ * H₂ (τ, t)) (H₂ (τ, r) - H₂ (τ, t)) r :=
          fun r _ ↦ (hH_snd τ r).fun_sub (by simpa using (hasDerivAt_id' r).mul_const (H₂ (τ, t)))
        have hi : IntervalIntegrable (fun r ↦ H₂ (τ, r) - H₂ (τ, t)) volume t s :=
          ((hH₂_cont.comp (continuous_const.prodMk continuous_id)).fun_sub
            continuous_const).intervalIntegrable t s
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
      rw [hftc]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
        have hrR : r ∈ Icc (-R) R := uIcc_subset_Icc htR hsR (uIoc_subset_uIcc hr)
        have hd2 : |s - t| < δ₂ := hst.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hd : dist (τ, r) (τ, t) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact (uIoc_abs_sub_le hr).trans_lt hd2
        exact (hunifH₂ (τ, r) ⟨hτR, hrR⟩ (τ, t) ⟨hτR, htR⟩ hd).le
  rw [hdecomp, Real.norm_eq_abs (s - t)]; rw [sub_zero] at hI2
  have hR_le : (1 + |t|) * ε ≤ c := by
    have h1 : 1 + |t| ≤ 2 * (R + 1) := by dsimp [R]; linarith [abs_nonneg t]
    exact (mul_le_mul_of_nonneg_right h1 hε.le).trans_eq
      (by dsimp [ε]; field_simp [show R + 1 ≠ 0 by dsimp [R]; positivity])
  exact (norm_add_le _ _).trans ((add_le_add hI1 hI2).trans
    ((by ring : ε * |s - t| + (ε * |s - t|) * |t| = ((1 + |t|) * ε) * |s - t|).le.trans
      (mul_le_mul_of_nonneg_right hR_le (abs_nonneg _))))

private theorem continuous_diag_integral {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    Continuous (fun s ↦ ∫ τ in (0 : ℝ)..s, H (τ, s)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_diag_integral hH t).continuousAt

private theorem sum_interactionWeight_univ_le (n : ℕ) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ ≤ 2 * (n : ℝ) :=
  (Finset.sum_le_sum fun k₁ _ ↦ sum_interactionWeight_le_two k₁).trans_eq (by simp [mul_comm])

private theorem sum_interactionWeight_mul_pair_le {n : ℕ} (k : Fin n) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * (interactionWeight k k₁ + interactionWeight k k₂) ≤ 8 := by
  have hleft : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * interactionWeight k k₁ ≤ 4 := by
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ * interactionWeight k k₁
        = ∑ k₁ : Fin n, (∑ k₂ : Fin n, interactionWeight k₁ k₂) * interactionWeight k k₁ :=
          Finset.sum_congr rfl fun k₁ _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ k₁ : Fin n, 2 * interactionWeight k k₁ := Finset.sum_le_sum fun k₁ _ ↦
          mul_le_mul_of_nonneg_right (sum_interactionWeight_le_two k₁)
            (interactionWeight_nonneg _ _)
      _ = 2 * ∑ k₁ : Fin n, interactionWeight k k₁ := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 := by linarith [sum_interactionWeight_le_two k]
  have hright : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * interactionWeight k k₂ ≤ 4 := by
    rw [Finset.sum_comm]; simpa [interactionWeight_comm] using hleft
  simp only [mul_add, Finset.sum_add_distrib]; linarith

private theorem sum_interactionWeight_conv3_le {n : ℕ} (a b : Fin n) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * interactionWeight a k₁ * interactionWeight b k₂ ≤
      9 * interactionWeight a b := by
  calc ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        interactionWeight k₁ k₂ * interactionWeight a k₁ * interactionWeight b k₂
      = ∑ k₁ : Fin n, interactionWeight a k₁ *
          ∑ k₂ : Fin n, interactionWeight k₁ k₂ * interactionWeight k₂ b :=
        Finset.sum_congr rfl fun k₁ _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k₂ _ ↦ by rw [interactionWeight_comm b k₂]; ring
    _ ≤ ∑ k₁ : Fin n, interactionWeight a k₁ * (3 * interactionWeight k₁ b) :=
        Finset.sum_le_sum fun k₁ _ ↦ mul_le_mul_of_nonneg_left
          (sum_interactionWeight_mul_interactionWeight_le k₁ b) (interactionWeight_nonneg a k₁)
    _ = 3 * ∑ k₁ : Fin n, interactionWeight a k₁ * interactionWeight k₁ b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 9 * interactionWeight a b := by
        linarith [sum_interactionWeight_mul_interactionWeight_le a b]

private theorem sum_interactionWeight_ord3_le {n : ℕ} (k a : Fin n) :
    (1 / (n : ℝ)) * ∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ *
      (interactionWeight k a + interactionWeight k k₁ + interactionWeight k k₂) ≤
      10 * interactionWeight k a := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  have h1 : (1 / (n : ℝ)) * ((∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂) *
      interactionWeight k a) ≤ 2 * interactionWeight k a :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_interactionWeight_univ_le n)
      (interactionWeight_nonneg k a)) (by positivity)).trans_eq (by field_simp [hn.ne'])
  have h2 := (mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_pair_le k)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))).trans
    (by linarith [one_div_le_interactionWeight k a] : _ ≤ 8 * interactionWeight k a)
  have hsplit : (∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ *
        (interactionWeight k a + interactionWeight k k₁ + interactionWeight k k₂)) =
      (∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂) * interactionWeight k a +
      ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        interactionWeight k₁ k₂ * (interactionWeight k k₁ + interactionWeight k k₂) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, mul_add]; linarith

private theorem sum_tripleInteractionWeight_ord3_le {n : ℕ} (k a b : Fin n) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ a *
      (interactionWeight k b + interactionWeight k k₁ + interactionWeight k k₂) ≤
      42 * interactionWeight k a + 14 * interactionWeight k b := by
  have h1 : ∑ k₁ : Fin n, ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ a ≤ 14 :=
    (Finset.sum_le_sum fun k₁ _ ↦ sum_tripleInteractionWeight_middle_le k₁ a).trans
      (by rw [← Finset.mul_sum]; linarith [sum_interactionWeight_left_le_two a])
  have h1b := mul_le_mul_of_nonneg_right h1 (interactionWeight_nonneg k b)
  have hsplit : (∑ k₁ : Fin n, ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ a *
        (interactionWeight k b + interactionWeight k k₁ + interactionWeight k k₂)) =
      (∑ k₁ : Fin n, ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ a) * interactionWeight k b +
      ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        tripleInteractionWeight k₁ k₂ a * (interactionWeight k k₁ + interactionWeight k k₂) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]; linarith [sum_tripleInteractionWeight_mul_le k a]

private theorem sum_interactionWeight_ord4_le {n : ℕ} (k a b : Fin n) :
    (1 / (n : ℝ)) * ∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ *
      (interactionWeight k b + interactionWeight k a +
        interactionWeight k k₁ + interactionWeight k k₂) ≤
      6 * (interactionWeight k a + interactionWeight k b) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  have h1 : (1 / (n : ℝ)) * ((∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂) *
      (interactionWeight k a + interactionWeight k b)) ≤
      2 * (interactionWeight k a + interactionWeight k b) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_interactionWeight_univ_le n)
      (add_nonneg (interactionWeight_nonneg k a) (interactionWeight_nonneg k b)))
      (by positivity)).trans_eq (by field_simp [hn.ne'])
  have h2 := (mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_pair_le k)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))).trans
    (by linarith [one_div_le_interactionWeight k a, one_div_le_interactionWeight k b] :
      _ ≤ 4 * (interactionWeight k a + interactionWeight k b))
  have hsplit : (∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ *
        (interactionWeight k b + interactionWeight k a +
          interactionWeight k k₁ + interactionWeight k k₂)) =
      (∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂) *
        (interactionWeight k a + interactionWeight k b) +
      ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        interactionWeight k₁ k₂ * (interactionWeight k k₁ + interactionWeight k k₂) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, mul_add]; linarith

/-! ### 2. Population-Size-Independent Refinement Scaling Constants -/

/-- Population-size-independent covariance derivative constant parameterized by `cardS : ℕ`. -/
def covConstNat (cardS dMax : ℕ) (rBar : ℝ) (m : ℕ) : ℝ :=
  rBar * (dMax : ℝ) ^ (m + 3) * (cardS : ℝ) ^ (2 * dMax)

theorem covConstNat_def (cardS dMax : ℕ) (rBar : ℝ) (m : ℕ) :
    covConstNat cardS dMax rBar m =
      rBar * (dMax : ℝ) ^ (m + 3) * (cardS : ℝ) ^ (2 * dMax) := by rfl

theorem covConstNat_eq (S : Type*) [Fintype S] (dMax : ℕ) (rBar : ℝ) (m : ℕ) :
    covConstNat (Fintype.card S) dMax rBar m = covDerivConst S dMax rBar m := by
  rw [covConstNat_def, covDerivConst_def]

theorem covConstNat_nonneg {cardS dMax : ℕ} {rBar : ℝ} (hrBar : 0 ≤ rBar) (m : ℕ) :
    0 ≤ covConstNat cardS dMax rBar m := by dsimp [covConstNat]; positivity

/-- Population-size-independent constant bounding $|g_{(k, s)}(\mathbf{y}, u)| \cdot n$. -/
def refinementKernelConst (cardS dMax : ℕ) (rBar u : ℝ) : ℝ :=
  8 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 * phiDerivConst2 cardS dMax rBar u

theorem refinementKernelConst_def (cardS dMax : ℕ) (rBar u : ℝ) :
    refinementKernelConst cardS dMax rBar u =
      8 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
        phiDerivConst2 cardS dMax rBar u := by rfl

theorem refinementKernelConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (u : ℝ) :
    0 ≤ refinementKernelConst cardS dMax rBar u := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst2_nonneg cardS dMax hrBar u; dsimp [refinementKernelConst]; positivity

theorem refinementKernelConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) :
    refinementKernelConst cardS dMax rBar u₁ ≤ refinementKernelConst cardS dMax rBar u₂ := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst2_mono cardS dMax hrBar hu; dsimp [refinementKernelConst]; gcongr

/-- Population-size-independent constant bounding $|v_{(k, s)}(\mathbf{x}, t)| \cdot n$. -/
def refinementVConst (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  4 * max t 0 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 * phiDerivConst2 cardS dMax rBar t

theorem refinementVConst_def (cardS dMax : ℕ) (rBar t : ℝ) :
    refinementVConst cardS dMax rBar t =
      4 * max t 0 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
        phiDerivConst2 cardS dMax rBar t := by rfl

theorem refinementVConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ refinementVConst cardS dMax rBar t := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst2_nonneg cardS dMax hrBar t; dsimp [refinementVConst]; positivity

theorem refinementVConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    refinementVConst cardS dMax rBar t₁ ≤ refinementVConst cardS dMax rBar t₂ := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst2_mono cardS dMax hrBar ht
  have := phiDerivConst2_nonneg cardS dMax hrBar t₁
  have := max_le_max_right 0 ht; dsimp [refinementVConst]; gcongr

/-- Population-size-independent constant bounding $|w_{(k_1, s_1), (k_2, s_2)}(\mathbf{x}, t)|$
relative to `interactionWeight k₁ k₂`. -/
def refinementWConst (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  9 * max t 0 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
    phiDerivConst1 cardS dMax rBar t ^ 2

theorem refinementWConst_def (cardS dMax : ℕ) (rBar t : ℝ) :
    refinementWConst cardS dMax rBar t =
      9 * max t 0 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
        phiDerivConst1 cardS dMax rBar t ^ 2 := by rfl

theorem refinementWConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ refinementWConst cardS dMax rBar t := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst1_nonneg cardS dMax hrBar t; dsimp [refinementWConst]; positivity

theorem refinementWConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    refinementWConst cardS dMax rBar t₁ ≤ refinementWConst cardS dMax rBar t₂ := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst1_mono cardS dMax hrBar ht
  have := phiDerivConst1_nonneg cardS dMax hrBar t₁
  have := max_le_max_right 0 ht; dsimp [refinementWConst]; gcongr

/-- Population-size-independent constant for first spatial partials of `refinementKernel`. -/
def refinementKernelDerivConst1 (cardS dMax : ℕ) (rBar u : ℝ) : ℝ :=
  (cardS : ℝ) ^ 2 *
    (42 * covConstNat cardS dMax rBar 1 * phiDerivConst2 cardS dMax rBar u +
      10 * covConstNat cardS dMax rBar 0 * phiDerivConst3 cardS dMax rBar u)

theorem refinementKernelDerivConst1_def (cardS dMax : ℕ) (rBar u : ℝ) :
    refinementKernelDerivConst1 cardS dMax rBar u =
      (cardS : ℝ) ^ 2 *
        (42 * covConstNat cardS dMax rBar 1 * phiDerivConst2 cardS dMax rBar u +
          10 * covConstNat cardS dMax rBar 0 * phiDerivConst3 cardS dMax rBar u) := by rfl

theorem refinementKernelDerivConst1_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar)
    (u : ℝ) : 0 ≤ refinementKernelDerivConst1 cardS dMax rBar u := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst2_nonneg cardS dMax hrBar u
  have := phiDerivConst3_nonneg cardS dMax hrBar u; dsimp [refinementKernelDerivConst1]; positivity

theorem refinementKernelDerivConst1_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar)
    {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    refinementKernelDerivConst1 cardS dMax rBar u₁ ≤
      refinementKernelDerivConst1 cardS dMax rBar u₂ := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst2_mono cardS dMax hrBar hu
  have := phiDerivConst3_mono cardS dMax hrBar hu; dsimp [refinementKernelDerivConst1]; gcongr

/-- Population-size-independent constant for second spatial partials of `refinementKernel`. -/
def refinementKernelDerivConst2 (cardS dMax : ℕ) (rBar u : ℝ) : ℝ :=
  (cardS : ℝ) ^ 2 *
    (28 * covConstNat cardS dMax rBar 2 * phiDerivConst2 cardS dMax rBar u +
      56 * covConstNat cardS dMax rBar 1 * phiDerivConst3 cardS dMax rBar u +
      6 * covConstNat cardS dMax rBar 0 * phiDerivConst4 cardS dMax rBar u)

theorem refinementKernelDerivConst2_def (cardS dMax : ℕ) (rBar u : ℝ) :
    refinementKernelDerivConst2 cardS dMax rBar u =
      (cardS : ℝ) ^ 2 *
        (28 * covConstNat cardS dMax rBar 2 * phiDerivConst2 cardS dMax rBar u +
          56 * covConstNat cardS dMax rBar 1 * phiDerivConst3 cardS dMax rBar u +
          6 * covConstNat cardS dMax rBar 0 * phiDerivConst4 cardS dMax rBar u) := by rfl

theorem refinementKernelDerivConst2_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar)
    (u : ℝ) : 0 ≤ refinementKernelDerivConst2 cardS dMax rBar u := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst2_nonneg cardS dMax hrBar u
  have := phiDerivConst3_nonneg cardS dMax hrBar u
  have := phiDerivConst4_nonneg cardS dMax hrBar u; dsimp [refinementKernelDerivConst2]; positivity

theorem refinementKernelDerivConst2_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar)
    {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    refinementKernelDerivConst2 cardS dMax rBar u₁ ≤
      refinementKernelDerivConst2 cardS dMax rBar u₂ := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst2_mono cardS dMax hrBar hu
  have := phiDerivConst3_mono cardS dMax hrBar hu
  have := phiDerivConst4_mono cardS dMax hrBar hu; dsimp [refinementKernelDerivConst2]; gcongr

/-! ### 3. Linear Refinement ODE System `(v, w)` via `ODE.nonautFlowGlobal` -/

namespace HeterogeneousPopulation

section RefinementSystem

variable {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- Nonautonomous affine-linear ODE vector field along `M.meanFieldFlow x t` governing `(v, w)` on
`(Fin n × S → ℝ) × ((Fin n × S) × (Fin n × S) → ℝ)` (Appendix B.2, `draft.tex:1087–1090`). -/
def refinementDriftVW (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ)
    (vw : (Fin n × S → ℝ) × ((Fin n × S) × (Fin n × S) → ℝ)) :
    (Fin n × S → ℝ) × ((Fin n × S) × (Fin n × S) → ℝ) :=
  (fun p ↦ (∑ u : Fin n × S, coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x t) * vw.1 u) +
      (1 / 2 : ℝ) * ∑ u : Fin n × S, ∑ l : Fin n × S,
        coordPartial l (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x t) * vw.2 (u, l),
   fun q ↦
    (∑ u : Fin n × S,
      vw.2 (u, q.2) * coordPartial u (fun z ↦ M.drift z q.1) (M.meanFieldFlow x t)) +
    (∑ u : Fin n × S,
      vw.2 (u, q.1) * coordPartial u (fun z ↦ M.drift z q.2) (M.meanFieldFlow x t)) +
    M.covTensor (M.meanFieldFlow x t) q.1 q.2)

theorem refinementDriftVW_def (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ)
    (vw : (Fin n × S → ℝ) × ((Fin n × S) × (Fin n × S) → ℝ)) :
    M.refinementDriftVW x t vw =
      (fun p ↦ (∑ u : Fin n × S,
          coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x t) * vw.1 u) +
        (1 / 2 : ℝ) * ∑ u : Fin n × S, ∑ l : Fin n × S,
          coordPartial l (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x t) * vw.2 (u, l),
       fun q ↦ (∑ u : Fin n × S,
          vw.2 (u, q.2) * coordPartial u (fun z ↦ M.drift z q.1) (M.meanFieldFlow x t)) +
        (∑ u : Fin n × S,
          vw.2 (u, q.1) * coordPartial u (fun z ↦ M.drift z q.2) (M.meanFieldFlow x t)) +
        M.covTensor (M.meanFieldFlow x t) q.1 q.2) := by rfl

@[simp, grind =] theorem refinementDriftVW_fst (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) (t : ℝ)
    (vw : (Fin n × S → ℝ) × ((Fin n × S) × (Fin n × S) → ℝ)) (p : Fin n × S) :
    (M.refinementDriftVW x t vw).1 p =
      (∑ u : Fin n × S, coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x t) * vw.1 u) +
        (1 / 2 : ℝ) * ∑ u : Fin n × S, ∑ l : Fin n × S,
          coordPartial l (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x t) *
            vw.2 (u, l) := by rfl

@[simp, grind =] theorem refinementDriftVW_snd (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) (t : ℝ)
    (vw : (Fin n × S → ℝ) × ((Fin n × S) × (Fin n × S) → ℝ)) (p₁ p₂ : Fin n × S) :
    (M.refinementDriftVW x t vw).2 (p₁, p₂) =
      (∑ u : Fin n × S,
        vw.2 (u, p₂) * coordPartial u (fun z ↦ M.drift z p₁) (M.meanFieldFlow x t)) +
      (∑ u : Fin n × S,
        vw.2 (u, p₁) * coordPartial u (fun z ↦ M.drift z p₂) (M.meanFieldFlow x t)) +
      M.covTensor (M.meanFieldFlow x t) p₁ p₂ := by rfl

private theorem continuous_uncurry_refinementDriftVW (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) : Continuous (uncurry (M.refinementDriftVW x)) := by
  have hflow : Continuous (fun r : ℝ ↦ M.meanFieldFlow x r) :=
    M.continuous_meanFieldFlow.comp (continuous_const.prodMk continuous_id)
  have hd1 (p u) : Continuous (fun r ↦ coordPartial u (fun z ↦ M.drift z p)
      (M.meanFieldFlow x r)) :=
    (ContDiff.coordPartial (M.contDiff_drift_apply p)).continuous.comp hflow
  have hd2 (p u l) : Continuous (fun r ↦ coordPartial l (coordPartial u (fun z ↦ M.drift z p))
      (M.meanFieldFlow x r)) :=
    (ContDiff.coordPartial (ContDiff.coordPartial (M.contDiff_drift_apply p))).continuous.comp hflow
  refine Continuous.prodMk (continuous_pi fun p ↦ ?_) (continuous_pi fun q ↦ ?_)
  · exact (continuous_sum_univ fun u ↦ ((hd1 p u).comp continuous_fst).fun_mul
      ((continuous_apply u).comp (continuous_fst.comp continuous_snd))).fun_add
      (continuous_const.fun_mul (continuous_sum_univ fun u ↦ continuous_sum_univ fun l ↦
        ((hd2 p u l).comp continuous_fst).fun_mul
          ((continuous_apply (u, l)).comp (continuous_snd.comp continuous_snd))))
  · exact ((continuous_sum_univ fun u ↦
      ((continuous_apply (u, q.2)).comp (continuous_snd.comp continuous_snd)).fun_mul
        ((hd1 q.1 u).comp continuous_fst)).fun_add
      (continuous_sum_univ fun u ↦
        ((continuous_apply (u, q.1)).comp (continuous_snd.comp continuous_snd)).fun_mul
          ((hd1 q.2 u).comp continuous_fst))).fun_add
      (((M.contDiff_covTensor q.1 q.2).continuous.comp hflow).comp continuous_fst)

omit [DecidableEq S] in
private theorem abs_sum_mul_sub_le {ι : Type*} [Fintype ι] (c a b : ι → ℝ) {D : ℝ}
    (hab : ∀ i, |a i - b i| ≤ D) : |(∑ i : ι, c i * a i) - ∑ i : ι, c i * b i| ≤
      (∑ i : ι, |c i|) * D := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hab i) (abs_nonneg _)

private theorem exists_lipschitzOn_refinementDriftVW (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc a b, ∀ vw₁ vw₂,
      ‖M.refinementDriftVW x τ vw₁ - M.refinementDriftVW x τ vw₂‖ ≤ K * ‖vw₁ - vw₂‖ := by
  have hflow : Continuous (fun r : ℝ ↦ M.meanFieldFlow x r) :=
    M.continuous_meanFieldFlow.comp (continuous_const.prodMk continuous_id)
  let A₁ (q : Fin n × S) (τ : ℝ) :=
    ∑ u : Fin n × S, |coordPartial u (fun z ↦ M.drift z q) (M.meanFieldFlow x τ)|
  let A₂ (q : Fin n × S) (τ : ℝ) := ∑ u : Fin n × S, ∑ l : Fin n × S,
    |coordPartial l (coordPartial u (fun z ↦ M.drift z q)) (M.meanFieldFlow x τ)|
  let B (τ : ℝ) := 2 * (∑ q, A₁ q τ) + ∑ q, A₂ q τ
  have hB_cont : Continuous B :=
    (continuous_const.fun_mul (continuous_sum_univ fun q ↦ continuous_sum_univ fun u ↦
      ((ContDiff.coordPartial (M.contDiff_drift_apply q)).continuous.comp hflow).abs)).fun_add
      (continuous_sum_univ fun q ↦ continuous_sum_univ fun u ↦ continuous_sum_univ fun l ↦
        ((ContDiff.coordPartial (ContDiff.coordPartial
          (M.contDiff_drift_apply q))).continuous.comp hflow).abs)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont.continuousOn
  refine ⟨max K₀ 0, le_max_right K₀ 0, fun τ hτ vw₁ vw₂ ↦ ?_⟩
  let D : ℝ := ‖vw₁ - vw₂‖; have hD : 0 ≤ D := norm_nonneg _
  have hBK : B τ ≤ max K₀ 0 := (le_abs_self (B τ)).trans ((hK₀ τ hτ).trans (le_max_left K₀ 0))
  have hv_le (u) : |vw₁.1 u - vw₂.1 u| ≤ D :=
    (norm_le_pi_norm (vw₁.1 - vw₂.1) u).trans (norm_fst_le (vw₁ - vw₂))
  have hw_le (q) : |vw₁.2 q - vw₂.2 q| ≤ D :=
    (norm_le_pi_norm (vw₁.2 - vw₂.2) q).trans (norm_snd_le (vw₁ - vw₂))
  have hA1_le (p) : A₁ p τ ≤ ∑ q, A₁ q τ := Finset.single_le_sum
    (f := fun q ↦ A₁ q τ) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
  have hA2_le (p) : A₂ p τ ≤ ∑ q, A₂ q τ := Finset.single_le_sum
    (f := fun q ↦ A₂ q τ) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
  have hS1_nn : 0 ≤ ∑ q, A₁ q τ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS2_nn : 0 ≤ ∑ q, A₂ q τ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Prod.norm_def, max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right K₀ 0) hD)).mpr fun p ↦ ?_,
    (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right K₀ 0) hD)).mpr fun ⟨p₁, p₂⟩ ↦ ?_⟩
  · change |(M.refinementDriftVW x τ vw₁).1 p - (M.refinementDriftVW x τ vw₂).1 p| ≤ _
    rw [refinementDriftVW_fst, refinementDriftVW_fst, add_sub_add_comm, ← mul_sub]
    have hb1 : |(∑ u, coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x τ) * vw₁.1 u) -
        ∑ u, coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x τ) * vw₂.1 u| ≤
        A₁ p τ * D := abs_sum_mul_sub_le _ vw₁.1 vw₂.1 hv_le
    have hb2 : |(∑ u, ∑ l, coordPartial l (coordPartial u (fun z ↦ M.drift z p))
        (M.meanFieldFlow x τ) * vw₁.2 (u, l)) - ∑ u, ∑ l, coordPartial l
          (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x τ) * vw₂.2 (u, l)| ≤
        A₂ p τ * D := by
      simp_rw [← Fintype.sum_prod_type']; dsimp only [A₂]; simp_rw [← Fintype.sum_prod_type']
      exact abs_sum_mul_sub_le _ vw₁.2 vw₂.2 hw_le
    have hbd : A₁ p τ * D + (1 / 2 : ℝ) * (A₂ p τ * D) ≤ B τ * D := by
      dsimp only [B]
      nlinarith [mul_le_mul_of_nonneg_right (hA1_le p) hD, mul_le_mul_of_nonneg_right (hA2_le p) hD]
    refine (abs_add_le _ _).trans ((add_le_add hb1 ?_).trans
      (hbd.trans (mul_le_mul_of_nonneg_right hBK hD)))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left hb2 (by positivity)
  · change |(M.refinementDriftVW x τ vw₁).2 (p₁, p₂) -
      (M.refinementDriftVW x τ vw₂).2 (p₁, p₂)| ≤ _
    rw [refinementDriftVW_snd, refinementDriftVW_snd, add_sub_add_right_eq_sub, add_sub_add_comm]
    simp_rw [mul_comm (vw₁.2 _), mul_comm (vw₂.2 _)]
    have hc1 : |(∑ u, coordPartial u (fun z ↦ M.drift z p₁) (M.meanFieldFlow x τ) *
        vw₁.2 (u, p₂)) - ∑ u, coordPartial u (fun z ↦ M.drift z p₁) (M.meanFieldFlow x τ) *
        vw₂.2 (u, p₂)| ≤ A₁ p₁ τ * D := abs_sum_mul_sub_le _ _ _ fun u ↦ hw_le (u, p₂)
    have hc2 : |(∑ u, coordPartial u (fun z ↦ M.drift z p₂) (M.meanFieldFlow x τ) *
        vw₁.2 (u, p₁)) - ∑ u, coordPartial u (fun z ↦ M.drift z p₂) (M.meanFieldFlow x τ) *
        vw₂.2 (u, p₁)| ≤ A₁ p₂ τ * D := abs_sum_mul_sub_le _ _ _ fun u ↦ hw_le (u, p₁)
    have hbd : A₁ p₁ τ * D + A₁ p₂ τ * D ≤ B τ * D := by
      dsimp only [B]
      nlinarith [mul_le_mul_of_nonneg_right (hA1_le p₁) hD,
        mul_le_mul_of_nonneg_right (hA1_le p₂) hD]
    exact (abs_add_le _ _).trans ((add_le_add hc1 hc2).trans
      (hbd.trans (mul_le_mul_of_nonneg_right hBK hD)))

/-- Global solution `(v(x, t), w(x, t))` of the linear refinement ODE system with zero initial
data at `t = 0`, defined via `ODE.nonautFlowGlobal`. -/
def refinementVW (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ) :
    (Fin n × S → ℝ) × ((Fin n × S) × (Fin n × S) → ℝ) :=
  ODE.nonautFlowGlobal (M.refinementDriftVW x) 0 0 t

theorem refinementVW_def (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ) :
    M.refinementVW x t = ODE.nonautFlowGlobal (M.refinementDriftVW x) 0 0 t := by rfl

@[simp, grind =] theorem refinementVW_zero (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) : M.refinementVW x 0 = 0 := by
  exact ODE.nonautFlowGlobal_init (M.refinementDriftVW x) 0 0

/-- First-moment refinement vector $v^{(n)}(\mathbf{x}, t)$. -/
def refinementV (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ) :
    Fin n × S → ℝ := (M.refinementVW x t).1

theorem refinementV_def (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ) :
    M.refinementV x t = (M.refinementVW x t).1 := by rfl

@[simp, grind =] theorem refinementV_zero (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) : M.refinementV x 0 = 0 := by simp [refinementV_def]

/-- Covariance refinement tensor $w^{(n)}_{p_1, p_2}(\mathbf{x}, t)$. -/
def refinementW (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ)
    (p₁ p₂ : Fin n × S) : ℝ := (M.refinementVW x t).2 (p₁, p₂)

theorem refinementW_def (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (t : ℝ)
    (p₁ p₂ : Fin n × S) : M.refinementW x t p₁ p₂ = (M.refinementVW x t).2 (p₁, p₂) := by rfl

@[simp, grind =] theorem refinementW_zero (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) (p₁ p₂ : Fin n × S) : M.refinementW x 0 p₁ p₂ = 0 := by
  simp [refinementW_def]

private theorem refinementVW_eq_pair (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) (t : ℝ) :
    M.refinementVW x t = (M.refinementV x t, fun q ↦ M.refinementW x t q.1 q.2) :=
  Prod.ext rfl (funext fun ⟨_, _⟩ ↦ rfl)

/-- Global time derivative of `M.refinementVW x` on `ℝ`. -/
theorem hasDerivAt_refinementVW (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) (t : ℝ) :
    HasDerivAt (M.refinementVW x) (M.refinementDriftVW x t (M.refinementVW x t)) t := by
  let a : ℝ := min 0 t - 1; let b : ℝ := max 0 t + 1
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨by dsimp [a]; linarith [min_le_left 0 t],
    by dsimp [b]; linarith [le_max_left 0 t]⟩
  have ht : t ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_right 0 t],
    by dsimp [b]; linarith [le_max_right 0 t]⟩
  obtain ⟨K, _, hK⟩ := M.exists_lipschitzOn_refinementDriftVW x a b
  have heq (s) (hs : s ∈ Icc a b) :
      M.refinementVW x s = ODE.nonautFlow (M.refinementDriftVW x) a b 0 0 s :=
    ODE.nonautFlowGlobal_eq_nonautFlow h0 hs
      (M.continuous_uncurry_refinementDriftVW x).continuousOn hK 0
  rw [heq t (Ioo_subset_Icc_self ht)]
  refine (ODE.hasDerivAt_nonautFlow h0
    (M.continuous_uncurry_refinementDriftVW x).continuousOn hK 0 ht).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using heq s hs

/-- Componentwise differential equation for `M.refinementV x t p`. -/
theorem hasDerivAt_refinementV (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) (t : ℝ) (p : Fin n × S) :
    HasDerivAt (fun r ↦ M.refinementV x r p)
      ((∑ u : Fin n × S,
        coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x t) * M.refinementV x t u) +
      (1 / 2 : ℝ) * ∑ u : Fin n × S, ∑ l : Fin n × S,
        coordPartial l (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x t) *
          M.refinementW x t u l) t := by
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × S ↦ ℝ) p).comp
    (ContinuousLinearMap.fst ℝ (Fin n × S → ℝ)
      ((Fin n × S) × (Fin n × S) → ℝ))).hasFDerivAt.comp_hasDerivAt
    t (M.hasDerivAt_refinementVW x t)

/-- Componentwise differential equation for `M.refinementW x t p₁ p₂`. -/
theorem hasDerivAt_refinementW (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) (t : ℝ) (p₁ p₂ : Fin n × S) :
    HasDerivAt (fun r ↦ M.refinementW x r p₁ p₂)
      ((∑ u : Fin n × S,
        M.refinementW x t u p₂ * coordPartial u (fun z ↦ M.drift z p₁) (M.meanFieldFlow x t)) +
      (∑ u : Fin n × S,
        M.refinementW x t u p₁ * coordPartial u (fun z ↦ M.drift z p₂) (M.meanFieldFlow x t)) +
      M.covTensor (M.meanFieldFlow x t) p₁ p₂) t := by
  exact ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : (Fin n × S) × (Fin n × S) ↦ ℝ) (p₁, p₂)).comp
    (ContinuousLinearMap.snd ℝ (Fin n × S → ℝ)
      ((Fin n × S) × (Fin n × S) → ℝ))).hasFDerivAt.comp_hasDerivAt
    t (M.hasDerivAt_refinementVW x t)

/-- Continuity of `t ↦ M.refinementVW x t`. -/
theorem continuous_refinementVW (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) :
    Continuous (M.refinementVW x) := by
  exact continuous_iff_continuousAt.mpr fun t ↦ (M.hasDerivAt_refinementVW x t).continuousAt

/-- Continuity of `t ↦ M.refinementV x t p`. -/
theorem continuous_refinementV (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ)
    (p : Fin n × S) : Continuous (fun t ↦ M.refinementV x t p) := by
  exact continuous_iff_continuousAt.mpr fun t ↦ (M.hasDerivAt_refinementV x t p).continuousAt

/-- Continuity of `t ↦ M.refinementW x t p₁ p₂`. -/
theorem continuous_refinementW (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ)
    (p₁ p₂ : Fin n × S) : Continuous (fun t ↦ M.refinementW x t p₁ p₂) := by
  exact continuous_iff_continuousAt.mpr fun t ↦ (M.hasDerivAt_refinementW x t p₁ p₂).continuousAt

/-- Uniqueness for the linear refinement ODE system on `[0, T]` (`0 ≤ T`). -/
theorem eq_refinementVW_of_hasDerivAt (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {v : ℝ → Fin n × S → ℝ} {w : ℝ → (Fin n × S) × (Fin n × S) → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T)) (hw_cont : ContinuousOn w (Icc 0 T))
    (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hv_deriv : ∀ t ∈ Ioo 0 T, ∀ p : Fin n × S, HasDerivAt (fun r ↦ v r p)
      ((∑ u : Fin n × S, coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x t) * v t u) +
        (1 / 2 : ℝ) * ∑ u : Fin n × S, ∑ l : Fin n × S,
          coordPartial l (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x t) *
            w t (u, l)) t)
    (hw_deriv : ∀ t ∈ Ioo 0 T, ∀ p₁ p₂ : Fin n × S, HasDerivAt (fun r ↦ w r (p₁, p₂))
      ((∑ u : Fin n × S,
          w t (u, p₂) * coordPartial u (fun z ↦ M.drift z p₁) (M.meanFieldFlow x t)) +
        (∑ u : Fin n × S,
          w t (u, p₁) * coordPartial u (fun z ↦ M.drift z p₂) (M.meanFieldFlow x t)) +
        M.covTensor (M.meanFieldFlow x t) p₁ p₂) t) :
    ∀ t ∈ Icc 0 T, (v t, w t) = (M.refinementV x t, fun q ↦ M.refinementW x t q.1 q.2) := by
  obtain ⟨K, _, hK⟩ := M.exists_lipschitzOn_refinementDriftVW x 0 T
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  intro t ht
  rw [← M.refinementVW_eq_pair x t, refinementVW_def,
    ODE.nonautFlowGlobal_eq_nonautFlow h0 ht
      (M.continuous_uncurry_refinementDriftVW x).continuousOn hK 0]
  refine ODE.eq_nonautFlow_of_hasDerivAt h0
    (M.continuous_uncurry_refinementDriftVW x).continuousOn hK (hv_cont.prodMk hw_cont)
    (Prod.ext hv0 hw0) (fun s hs ↦ ?_) ht
  exact HasDerivAt.prodMk (hasDerivAt_pi.mpr fun p ↦ hv_deriv s hs p)
    (hasDerivAt_pi.mpr fun ⟨p₁, p₂⟩ ↦ hw_deriv s hs p₁ p₂)

/-! ### 4. Quadratic Refinement Kernel and Integral Representation (Lemma E.3) -/

/-- Quadratic refinement kernel
$g_p(\mathbf{y}, u) = \sum_{i, j \in \mathcal{I}} Q_{i, j}(\mathbf{y})\,
\frac{\partial^2 \phi_p}{\partial x_i \partial x_j}(\mathbf{y}, u)$. -/
def refinementKernel (M : HeterogeneousPopulation n S dMax) (y : Fin n × S → ℝ) (u : ℝ)
    (p : Fin n × S) : ℝ :=
  ∑ i : Fin n × S, ∑ j : Fin n × S,
    M.covTensor y i j * coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z u p)) y

theorem refinementKernel_def (M : HeterogeneousPopulation n S dMax) (y : Fin n × S → ℝ) (u : ℝ)
    (p : Fin n × S) :
    M.refinementKernel y u p = ∑ i : Fin n × S, ∑ j : Fin n × S,
      M.covTensor y i j * coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z u p)) y := by
  rfl

@[simp, grind =] theorem refinementKernel_zero (M : HeterogeneousPopulation n S dMax)
    (y : Fin n × S → ℝ) (p : Fin n × S) : M.refinementKernel y 0 p = 0 := by
  rw [refinementKernel_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 := M.iteratedCoordPartial_meanFieldFlow_zero_of_two_le (is := [i, j]) le_rfl p y
  simp only [iteratedCoordPartial_cons, iteratedCoordPartial_nil] at h0
  rw [h0, mul_zero]

/-- Smoothness (`C^∞`) of `y ↦ M.refinementKernel y u p`. -/
theorem contDiff_refinementKernel (M : HeterogeneousPopulation n S dMax) (u : ℝ)
    (p : Fin n × S) : ContDiff ℝ ∞ (fun y ↦ M.refinementKernel y u p) := by
  rw [funext fun y ↦ M.refinementKernel_def y u p]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (M.contDiff_covTensor i j).mul
      (ContDiff.coordPartial (ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply u p)))

private theorem contDiff_iteratedFlow_lag (M : HeterogeneousPopulation n S dMax)
    (x : Fin n × S → ℝ) (is : List (Fin n × S)) (p : Fin n × S) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ iteratedCoordPartial is
      (fun z ↦ M.meanFieldFlow z (q.2 - q.1) p) (M.meanFieldFlow x q.1)) :=
  (ContDiff.iteratedCoordPartial_fst (is := is) (Φ := fun y r ↦ M.meanFieldFlow y r p)
    (M.contDiff_meanFieldFlow_apply_uncurry p)).comp
    ((M.contDiff_meanFieldFlow_uncurry.comp (contDiff_const.prodMk contDiff_fst)).prodMk
      (contDiff_snd.sub contDiff_fst))

omit [DecidableEq S] in
private theorem sum3_cycle {α : Type*} [Fintype α] (f : α → α → α → ℝ) :
    (∑ i : α, ∑ j : α, ∑ u : α, f i j u) = ∑ u : α, ∑ i : α, ∑ j : α, f i j u :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

omit [DecidableEq S] in
private theorem sum4_swap {α : Type*} [Fintype α] (g : α → α → α → α → ℝ) :
    (∑ i : α, ∑ j : α, ∑ u : α, ∑ l : α, g i j u l) =
      ∑ u : α, ∑ l : α, ∑ i : α, ∑ j : α, g i j u l := by
  calc ∑ i : α, ∑ j : α, ∑ u : α, ∑ l : α, g i j u l
      = ∑ u : α, ∑ i : α, ∑ j : α, ∑ l : α, g i j u l := sum3_cycle _
    _ = ∑ u : α, ∑ l : α, ∑ i : α, ∑ j : α, g i j u l :=
        Finset.sum_congr rfl fun _ _ ↦ sum3_cycle _

private theorem integral_form_pair_eq (M : HeterogeneousPopulation n S dMax)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T,
      ((fun p ↦ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
          M.refinementKernel (M.meanFieldFlow x τ) (t - τ) p),
       (fun q : (Fin n × S) × (Fin n × S) ↦ ∫ τ in (0 : ℝ)..t,
          ∑ i : Fin n × S, ∑ j : Fin n × S, M.covTensor (M.meanFieldFlow x τ) i j *
            coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) q.1) (M.meanFieldFlow x τ) *
            coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) q.2) (M.meanFieldFlow x τ))) =
      (M.refinementV x t, fun q ↦ M.refinementW x t q.1 q.2) := by
  have hQ_sm (i j) : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ M.covTensor (M.meanFieldFlow x q.1) i j) :=
    (M.contDiff_covTensor i j).comp
      (M.contDiff_meanFieldFlow_uncurry.comp (contDiff_const.prodMk contDiff_fst))
  let Hv (p : Fin n × S) (q : ℝ × ℝ) := M.refinementKernel (M.meanFieldFlow x q.1) (q.2 - q.1) p
  let Hw (p₁ p₂ : Fin n × S) (q : ℝ × ℝ) := ∑ i : Fin n × S, ∑ j : Fin n × S,
    M.covTensor (M.meanFieldFlow x q.1) i j *
      coordPartial i (fun z ↦ M.meanFieldFlow z (q.2 - q.1) p₁) (M.meanFieldFlow x q.1) *
      coordPartial j (fun z ↦ M.meanFieldFlow z (q.2 - q.1) p₂) (M.meanFieldFlow x q.1)
  have hHv_sm (p) : ContDiff ℝ ∞ (Hv p) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (hQ_sm i j).mul (M.contDiff_iteratedFlow_lag x [i, j] p)
  have hHw_sm (p₁ p₂) : ContDiff ℝ ∞ (Hw p₁ p₂) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((hQ_sm i j).mul (M.contDiff_iteratedFlow_lag x [i] p₁)).mul
        (M.contDiff_iteratedFlow_lag x [j] p₂)
  have hφ1_deriv (i p : Fin n × S) {τ r : ℝ} (hτ0 : 0 ≤ τ) (hτr : τ ≤ r) :
      HasDerivAt (fun s ↦ coordPartial i (fun z ↦ M.meanFieldFlow z (s - τ) p)
        (M.meanFieldFlow x τ))
        (∑ u : Fin n × S, coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x r) *
          coordPartial i (fun z ↦ M.meanFieldFlow z (r - τ) u) (M.meanFieldFlow x τ)) r := by
    let f (u : ℝ) := coordPartial i (fun z ↦ M.meanFieldFlow z u p) (M.meanFieldFlow x τ)
    let g (s : ℝ) := s - τ
    have hf : HasDerivAt f _ (g r) := M.hasDerivAt_coordPartial_meanFieldFlow i p
      (M.meanFieldFlow_mem_simplexHull hx hτ0) (sub_nonneg.mpr hτr)
    have hg : HasDerivAt g 1 r := (hasDerivAt_id' r).sub_const τ
    have hc : HasDerivAt (f ∘ g) _ r := hf.comp r hg
    rwa [mul_one, M.meanFieldFlow_add_cutoff, add_sub_cancel] at hc
  have hφ2_deriv (i j p : Fin n × S) {τ r : ℝ} (hτ0 : 0 ≤ τ) (hτr : τ ≤ r) :
      HasDerivAt (fun s ↦ coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (s - τ) p))
        (M.meanFieldFlow x τ))
        ((∑ u : Fin n × S, ∑ l : Fin n × S,
          coordPartial l (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x r) *
            coordPartial i (fun z ↦ M.meanFieldFlow z (r - τ) u) (M.meanFieldFlow x τ) *
            coordPartial j (fun z ↦ M.meanFieldFlow z (r - τ) l) (M.meanFieldFlow x τ)) +
        ∑ u : Fin n × S, coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x r) *
          coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (r - τ) u))
            (M.meanFieldFlow x τ)) r := by
    rw [show (fun s ↦ coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (s - τ) p))
        (M.meanFieldFlow x τ)) = fun s ↦ coordPartial j (coordPartial i
        (fun z ↦ M.meanFieldFlow z (s - τ) p)) (M.meanFieldFlow x τ) from
      funext fun s ↦ coordPartial_comm (M.contDiff_meanFieldFlow_apply (s - τ) p) i j _]
    let f (u : ℝ) :=
      coordPartial j (coordPartial i (fun z ↦ M.meanFieldFlow z u p)) (M.meanFieldFlow x τ)
    let g (s : ℝ) := s - τ
    have hf : HasDerivAt f _ (g r) := M.hasDerivAt_coordPartial2_meanFieldFlow j i p
      (M.meanFieldFlow_mem_simplexHull hx hτ0) (sub_nonneg.mpr hτr)
    have hg : HasDerivAt g 1 r := (hasDerivAt_id' r).sub_const τ
    have hc : HasDerivAt (f ∘ g) _ r := hf.comp r hg
    rw [mul_one, M.meanFieldFlow_add_cutoff, add_sub_cancel] at hc
    refine hc.congr_deriv (congrArg (_ + ·) (Finset.sum_congr rfl fun u _ ↦ ?_))
    rw [coordPartial_comm (M.contDiff_meanFieldFlow_apply (r - τ) u) j i _]
  refine M.eq_refinementVW_of_hasDerivAt x hT
    (continuousOn_pi.mpr fun p ↦
      (continuous_const.fun_mul (continuous_diag_integral (hHv_sm p))).continuousOn)
    (continuousOn_pi.mpr fun q ↦ (continuous_diag_integral (hHw_sm q.1 q.2)).continuousOn)
    (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
    (fun r hr p ↦ ?_) (fun r hr p₁ p₂ ↦ ?_)
  · refine ((hasDerivAt_diag_integral (hHv_sm p) r).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hdiag : Hv p (r, r) = 0 := by simp [Hv, sub_self]
    have hcongr : ∫ τ in (0 : ℝ)..r, deriv (fun s ↦ Hv p (τ, s)) r =
        ∫ τ in (0 : ℝ)..r,
          ((∑ u : Fin n × S,
            coordPartial u (fun z ↦ M.drift z p) (M.meanFieldFlow x r) * Hv u (τ, r)) +
          ∑ u : Fin n × S, ∑ l : Fin n × S,
            coordPartial l (coordPartial u (fun z ↦ M.drift z p)) (M.meanFieldFlow x r) *
              Hw u l (τ, r)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hr.1.le] at hτ
      have hd : HasDerivAt (fun s ↦ Hv p (τ, s)) _ r :=
        HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
            (hφ2_deriv i j p hτ.1 hτ.2).const_mul (M.covTensor (M.meanFieldFlow x τ) i j)
      rw [hd.deriv]; dsimp only [Hv, Hw, refinementKernel]
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [add_comm, sum3_cycle, sum4_swap]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hc1 (u) : Continuous (fun τ ↦ Hv u (τ, r)) :=
      (hHv_sm u).continuous.comp (continuous_id.prodMk continuous_const)
    have hc2 (u l) : Continuous (fun τ ↦ Hw u l (τ, r)) :=
      (hHw_sm u l).continuous.comp (continuous_id.prodMk continuous_const)
    rw [hdiag, zero_add, hcongr, intervalIntegral.integral_add
      ((continuous_sum_univ fun u ↦ continuous_const.fun_mul (hc1 u)).intervalIntegrable 0 r)
      ((continuous_sum_univ fun u ↦ continuous_sum_univ fun l ↦
        continuous_const.fun_mul (hc2 u l)).intervalIntegrable 0 r),
      intervalIntegral_sum_univ (fun u ↦ continuous_const.fun_mul (hc1 u)) 0 r,
      intervalIntegral_sum_univ (fun u ↦ continuous_sum_univ fun l ↦
        continuous_const.fun_mul (hc2 u l)) 0 r]
    simp only [intervalIntegral.integral_const_mul,
      intervalIntegral_sum_univ (fun l ↦ continuous_const.fun_mul (hc2 _ l)) 0 r]
    simp only [mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by dsimp [Hv]; ring) rfl
  · refine (hasDerivAt_diag_integral (hHw_sm p₁ p₂) r).congr_deriv ?_
    have hdiag : Hw p₁ p₂ (r, r) = M.covTensor (M.meanFieldFlow x r) p₁ p₂ := by
      dsimp only [Hw]
      simp only [sub_self, M.coordPartial_meanFieldFlow_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcongr : ∫ τ in (0 : ℝ)..r, deriv (fun s ↦ Hw p₁ p₂ (τ, s)) r =
        ∫ τ in (0 : ℝ)..r,
          ((∑ u : Fin n × S, Hw u p₂ (τ, r) *
            coordPartial u (fun z ↦ M.drift z p₁) (M.meanFieldFlow x r)) +
          ∑ u : Fin n × S, Hw u p₁ (τ, r) *
            coordPartial u (fun z ↦ M.drift z p₂) (M.meanFieldFlow x r)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hr.1.le] at hτ
      have hd : HasDerivAt (fun s ↦ Hw p₁ p₂ (τ, s)) _ r :=
        HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
            ((hφ1_deriv i p₁ hτ.1 hτ.2).const_mul
              (M.covTensor (M.meanFieldFlow x τ) i j)).fun_mul (hφ1_deriv j p₂ hτ.1 hτ.2)
      rw [hd.deriv]; dsimp only [Hw]
      simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      exact congrArg₂ (· + ·)
        ((sum3_cycle _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring))
        ((sum3_cycle _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [M.covTensor_symm _ j i]; ring)))
    have hc (a b) : Continuous (fun τ ↦ Hw a b (τ, r)) :=
      (hHw_sm a b).continuous.comp (continuous_id.prodMk continuous_const)
    rw [hdiag, hcongr, intervalIntegral.integral_add
      ((continuous_sum_univ fun u ↦ (hc u p₂).fun_mul continuous_const).intervalIntegrable 0 r)
      ((continuous_sum_univ fun u ↦ (hc u p₁).fun_mul continuous_const).intervalIntegrable 0 r),
      intervalIntegral_sum_univ (fun u ↦ (hc u p₂).fun_mul continuous_const) 0 r,
      intervalIntegral_sum_univ (fun u ↦ (hc u p₁).fun_mul continuous_const) 0 r]
    simp only [intervalIntegral.integral_mul_const]; dsimp [Hw]; ring

/-- Integral representation of `M.refinementV x t p` in terms of `M.refinementKernel`
(Lemma E.3, part 1, `draft.tex:1604`). -/
theorem refinementV_eq_integral (M : HeterogeneousPopulation n S dMax)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) (p : Fin n × S) :
    M.refinementV x t p =
      (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, M.refinementKernel (M.meanFieldFlow x τ) (t - τ) p := by
  exact (congrFun (congrArg Prod.fst (M.integral_form_pair_eq hx ht t ⟨ht, le_rfl⟩)) p).symm

/-- Expanded integral representation of `M.refinementV x t p` (`draft.tex:1604`). -/
theorem refinementV_eq_integral_sum (M : HeterogeneousPopulation n S dMax)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) (p : Fin n × S) :
    M.refinementV x t p =
      (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (M.meanFieldFlow x τ) i j *
          coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p))
            (M.meanFieldFlow x τ) := by
  rw [M.refinementV_eq_integral hx ht p]; simp_rw [refinementKernel_def]

/-- Integral representation of `M.refinementW x t p₁ p₂` (Lemma E.3, part 2, `draft.tex:1605`). -/
theorem refinementW_eq_integral (M : HeterogeneousPopulation n S dMax)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) (p₁ p₂ : Fin n × S) :
    M.refinementW x t p₁ p₂ = ∫ τ in (0 : ℝ)..t, ∑ i : Fin n × S, ∑ j : Fin n × S,
      M.covTensor (M.meanFieldFlow x τ) i j *
        coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) p₁) (M.meanFieldFlow x τ) *
        coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₂) (M.meanFieldFlow x τ) := by
  exact (congrFun (congrArg Prod.snd (M.integral_form_pair_eq hx ht t ⟨ht, le_rfl⟩)) (p₁, p₂)).symm

/-- Combined Lemma E.3 (`\label{lemma:connection_ode_integral_form}`, `draft.tex:1594–1633`). -/
theorem connection_ode_integral_form (M : HeterogeneousPopulation n S dMax)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) :
    (∀ p : Fin n × S, M.refinementV x t p =
      (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (M.meanFieldFlow x τ) i j *
          coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p))
            (M.meanFieldFlow x τ)) ∧
    (∀ p₁ p₂ : Fin n × S, M.refinementW x t p₁ p₂ =
      ∫ τ in (0 : ℝ)..t, ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (M.meanFieldFlow x τ) i j *
          coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) p₁) (M.meanFieldFlow x τ) *
          coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₂) (M.meanFieldFlow x τ)) := by
  exact ⟨M.refinementV_eq_integral_sum hx ht, M.refinementW_eq_integral hx ht⟩

/-! ### 5. Scaling Bounds for `refinementV`, `refinementW`, and `refinementKernel` Derivatives -/

omit [DecidableEq S] in
private theorem sum_prod_state_const {f : (Fin n × S) → (Fin n × S) → ℝ}
    {g : Fin n → Fin n → ℝ} (h : ∀ k₁ s₁ k₂ s₂, |f (k₁, s₁) (k₂, s₂)| ≤ g k₁ k₂) :
    |∑ i : Fin n × S, ∑ j : Fin n × S, f i j| ≤
      (Fintype.card S : ℝ) ^ 2 * ∑ k₁ : Fin n, ∑ k₂ : Fin n, g k₁ k₂ := by
  calc |∑ i : Fin n × S, ∑ j : Fin n × S, f i j|
      ≤ ∑ i : Fin n × S, ∑ j : Fin n × S, |f i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ k₁ : Fin n, ∑ s₁ : S, ∑ k₂ : Fin n, ∑ s₂ : S, |f (k₁, s₁) (k₂, s₂)| := by
        simp_rw [Fintype.sum_prod_type]
    _ ≤ ∑ k₁ : Fin n, ∑ _s₁ : S, ∑ k₂ : Fin n, ∑ _s₂ : S, g k₁ k₂ :=
        Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun s₁ _ ↦
          Finset.sum_le_sum fun k₂ _ ↦ Finset.sum_le_sum fun s₂ _ ↦ h k₁ s₁ k₂ s₂
    _ = (Fintype.card S : ℝ) ^ 2 * ∑ k₁ : Fin n, ∑ k₂ : Fin n, g k₁ k₂ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Uniform $O(1/n)$ bound on `M.refinementKernel y u (k, s)` on `simplexHull n S` (`0 ≤ u`). -/
theorem abs_refinementKernel_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {y : Fin n × S → ℝ} (hy : y ∈ simplexHull n S) {u : ℝ} (hu : 0 ≤ u) (k : Fin n) (s : S) :
    |M.refinementKernel y u (k, s)| ≤
      refinementKernelConst (Fintype.card S) dMax rBar u / (n : ℝ) := by
  let Q₀ := covDerivConst S dMax rBar 0; let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar u
  have hQ₀ := covDerivConst_nonneg S dMax hrBar 0
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar u
  rw [refinementKernel_def]
  refine (sum_prod_state_const (n := n) (S := S)
    (g := fun k₁ k₂ ↦ (Q₀ * K₂ / (n : ℝ)) *
      (interactionWeight k₁ k₂ * (interactionWeight k k₁ + interactionWeight k k₂)))
    fun k₁ s₁ k₂ s₂ ↦ by
      rw [abs_mul]
      exact (mul_le_mul (M.abs_covTensor_le hM hrBar k₁ k₂ s₁ s₂ hy)
        (M.abs_coordPartial2_meanFieldFlow_le hM hrBar hy hu k s (k₁, s₁) (k₂, s₂))
        (abs_nonneg _) (mul_nonneg hQ₀ (interactionWeight_nonneg _ _))).trans_eq (by ring)).trans ?_
  simp_rw [← Finset.mul_sum]
  have hw := mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_pair_le k)
    (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₀ * K₂ / (n : ℝ)))
  exact (le_of_eq (by ring)).trans (hw.trans_eq
    (by dsimp [refinementKernelConst, Q₀, K₂]; rw [covConstNat_eq]; ring))

/-- Leading-order $O(1/n)$ bound on `M.refinementV x t (k, s)` (`draft.tex:556`). -/
theorem abs_refinementV_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (s : S) :
    |M.refinementV x t (k, s)| ≤ refinementVConst (Fintype.card S) dMax rBar t / (n : ℝ) := by
  rw [M.refinementV_eq_integral hx ht (k, s), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  let C : ℝ := refinementKernelConst (Fintype.card S) dMax rBar t / (n : ℝ)
  have hint : ‖∫ τ in (0 : ℝ)..t, M.refinementKernel (M.meanFieldFlow x τ) (t - τ) (k, s)‖ ≤
      C * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      have hτ0t : τ ∈ Icc 0 t := Ioc_subset_Icc_self (by rwa [uIoc_of_le ht] at hτ)
      exact (M.abs_refinementKernel_le hM hrBar (M.meanFieldFlow_mem_simplexHull hx hτ0t.1)
        (sub_nonneg.mpr hτ0t.2) k s).trans (div_le_div_of_nonneg_right
        (refinementKernelConst_mono (Fintype.card S) dMax hrBar (by linarith [hτ0t.1]))
        (Nat.cast_nonneg n))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hint
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
    (by dsimp [C, refinementKernelConst, refinementVConst]; rw [max_eq_left ht]; ring)

/-- Unified `interactionWeight` bound on `M.refinementW x t (k₁, s₁) (k₂, s₂)`
(`draft.tex:1196–1201`). -/
theorem abs_refinementW_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k₁ k₂ : Fin n) (s₁ s₂ : S) :
    |M.refinementW x t (k₁, s₁) (k₂, s₂)| ≤
      refinementWConst (Fintype.card S) dMax rBar t * interactionWeight k₁ k₂ := by
  rw [M.refinementW_eq_integral hx ht (k₁, s₁) (k₂, s₂)]
  let Q₀ := covDerivConst S dMax rBar 0; let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar t
  have hQ₀ := covDerivConst_nonneg S dMax hrBar 0
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  let C : ℝ := 9 * (Fintype.card S : ℝ) ^ 2 * Q₀ * K₁ ^ 2 * interactionWeight k₁ k₂
  have hint : ‖∫ τ in (0 : ℝ)..t, ∑ i : Fin n × S, ∑ j : Fin n × S,
      M.covTensor (M.meanFieldFlow x τ) i j *
        coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) (k₁, s₁)) (M.meanFieldFlow x τ) *
        coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) (k₂, s₂)) (M.meanFieldFlow x τ)‖ ≤
      C * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      have hτ0t : τ ∈ Icc 0 t := Ioc_subset_Icc_self (by rwa [uIoc_of_le ht] at hτ)
      have hy := M.meanFieldFlow_mem_simplexHull hx hτ0t.1
      have hu : 0 ≤ t - τ := sub_nonneg.mpr hτ0t.2
      have hK₁_m := phiDerivConst1_mono (Fintype.card S) dMax hrBar
        (by linarith [hτ0t.1] : t - τ ≤ t)
      rw [Real.norm_eq_abs]
      refine (sum_prod_state_const (n := n) (S := S)
        (g := fun a b ↦ (Q₀ * K₁ ^ 2) *
          (interactionWeight a b * interactionWeight k₁ a * interactionWeight k₂ b))
        fun a sa b sb ↦ by
          rw [abs_mul, abs_mul]
          have h1 := M.abs_covTensor_le hM hrBar a b sa sb hy
          have h2 := (M.abs_coordPartial_meanFieldFlow_le hM hrBar hy hu k₁ s₁ (a, sa)).trans
            (mul_le_mul_of_nonneg_right hK₁_m (interactionWeight_nonneg _ _))
          have h3 := (M.abs_coordPartial_meanFieldFlow_le hM hrBar hy hu k₂ s₂ (b, sb)).trans
            (mul_le_mul_of_nonneg_right hK₁_m (interactionWeight_nonneg _ _))
          exact (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _)
            (mul_nonneg hQ₀ (interactionWeight_nonneg _ _))) h3 (abs_nonneg _)
            (mul_nonneg (mul_nonneg hQ₀ (interactionWeight_nonneg _ _))
              (mul_nonneg hK₁ (interactionWeight_nonneg _ _)))).trans_eq (by ring)).trans ?_
      simp_rw [← Finset.mul_sum]
      have hw := mul_le_mul_of_nonneg_left (sum_interactionWeight_conv3_le k₁ k₂)
        (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₀ * K₁ ^ 2))
      exact (le_of_eq (by ring)).trans (hw.trans_eq (by dsimp [C]; ring))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hint
  exact hint.trans_eq
    (by dsimp [C, refinementWConst, Q₀, K₁]; rw [covConstNat_eq, max_eq_left ht]; ring)

/-- Same-object $O(1)$ bound on `M.refinementW x t (k, s₁) (k, s₂)`. -/
theorem abs_refinementW_diag_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (s₁ s₂ : S) :
    |M.refinementW x t (k, s₁) (k, s₂)| ≤ refinementWConst (Fintype.card S) dMax rBar t := by
  simpa using M.abs_refinementW_le hM hrBar hx ht k k s₁ s₂

/-- Distinct-object $O(1/n)$ bound on `M.refinementW x t (k₁, s₁) (k₂, s₂)` when `k₁ ≠ k₂`. -/
theorem abs_refinementW_ne_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) (s₁ s₂ : S) :
    |M.refinementW x t (k₁, s₁) (k₂, s₂)| ≤
      refinementWConst (Fintype.card S) dMax rBar t / (n : ℝ) := by
  have h := M.abs_refinementW_le hM hrBar hx ht k₁ k₂ s₁ s₂
  rwa [interactionWeight_of_ne hk, mul_one_div] at h

/-- Product-rule expansion for the first spatial partial derivative of `M.refinementKernel`. -/
theorem coordPartial_refinementKernel (M : HeterogeneousPopulation n S dMax)
    (i : Fin n × S) (u : ℝ) (p : Fin n × S) (z : Fin n × S → ℝ) :
    coordPartial i (fun y ↦ M.refinementKernel y u p) z =
      ∑ q : Fin n × S, ∑ l : Fin n × S,
        (coordPartial i (fun y ↦ M.covTensor y q l) z *
          coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u p)) z +
        M.covTensor z q l *
          coordPartial i (coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u p))) z) := by
  have hQ (q l) : DifferentiableAt ℝ (fun y ↦ M.covTensor y q l) z :=
    (M.contDiff_covTensor q l).differentiable (by simp) z
  have hφ2 (q l) : DifferentiableAt ℝ
      (coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u p))) z :=
    (ContDiff.coordPartial (ContDiff.coordPartial
      (M.contDiff_meanFieldFlow_apply u p))).differentiable (by simp) z
  rw [show (fun y ↦ M.refinementKernel y u p) = _ from funext fun y ↦ M.refinementKernel_def y u p,
    coordPartial_sum i Finset.univ
      (f := fun q y ↦ ∑ l, M.covTensor y q l *
        coordPartial q (coordPartial l (fun y' ↦ M.meanFieldFlow y' u p)) y)
      (fun q _ ↦ DifferentiableAt.fun_sum fun l _ ↦ (hQ q l).fun_mul (hφ2 q l))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [coordPartial_sum i Finset.univ
    (f := fun l y ↦ M.covTensor y q l *
      coordPartial q (coordPartial l (fun y' ↦ M.meanFieldFlow y' u p)) y)
    (fun l _ ↦ (hQ q l).fun_mul (hφ2 q l))]
  exact Finset.sum_congr rfl fun l _ ↦ coordPartial_mul i (hQ q l) (hφ2 q l)

/-- Product-rule expansion for the second spatial partial derivative of `M.refinementKernel`. -/
theorem coordPartial2_refinementKernel (M : HeterogeneousPopulation n S dMax)
    (r i : Fin n × S) (u : ℝ) (p : Fin n × S) (z : Fin n × S → ℝ) :
    coordPartial r (coordPartial i (fun y ↦ M.refinementKernel y u p)) z =
      ∑ q : Fin n × S, ∑ l : Fin n × S,
        (coordPartial r (coordPartial i (fun y ↦ M.covTensor y q l)) z *
          coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u p)) z +
        coordPartial i (fun y ↦ M.covTensor y q l) z *
          coordPartial r (coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u p))) z +
        coordPartial r (fun y ↦ M.covTensor y q l) z *
          coordPartial i (coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u p))) z +
        M.covTensor z q l *
          coordPartial r (coordPartial i (coordPartial q (coordPartial l
            (fun y ↦ M.meanFieldFlow y u p)))) z) := by
  have hQ (q l) : DifferentiableAt ℝ (fun y ↦ M.covTensor y q l) z :=
    (M.contDiff_covTensor q l).differentiable (by simp) z
  have hQ1 (a q l) : DifferentiableAt ℝ (coordPartial a (fun y ↦ M.covTensor y q l)) z :=
    (ContDiff.coordPartial (M.contDiff_covTensor q l)).differentiable (by simp) z
  have hφ2 (q l) : DifferentiableAt ℝ
      (coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u p))) z :=
    (ContDiff.coordPartial (ContDiff.coordPartial
      (M.contDiff_meanFieldFlow_apply u p))).differentiable (by simp) z
  have hφ3 (a q l) : DifferentiableAt ℝ
      (coordPartial a (coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u p)))) z :=
    (ContDiff.coordPartial (ContDiff.coordPartial (ContDiff.coordPartial
      (M.contDiff_meanFieldFlow_apply u p)))).differentiable (by simp) z
  let T (q l) (y : Fin n × S → ℝ) :=
    coordPartial i (fun y' ↦ M.covTensor y' q l) y *
      coordPartial q (coordPartial l (fun y' ↦ M.meanFieldFlow y' u p)) y +
    M.covTensor y q l *
      coordPartial i (coordPartial q (coordPartial l (fun y' ↦ M.meanFieldFlow y' u p))) y
  have hT (q l) : DifferentiableAt ℝ (T q l) z :=
    ((hQ1 i q l).fun_mul (hφ2 q l)).fun_add ((hQ q l).fun_mul (hφ3 i q l))
  rw [show coordPartial i (fun y ↦ M.refinementKernel y u p) = fun y ↦ ∑ q, ∑ l, T q l y from
      funext (M.coordPartial_refinementKernel i u p),
    coordPartial_sum r Finset.univ (f := fun q y ↦ ∑ l, T q l y)
      (fun q _ ↦ DifferentiableAt.fun_sum fun l _ ↦ hT q l)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [coordPartial_sum r Finset.univ (f := fun l ↦ T q l) (fun l _ ↦ hT q l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [T]
  rw [coordPartial_add r ((hQ1 i q l).fun_mul (hφ2 q l)) ((hQ q l).fun_mul (hφ3 i q l)),
    coordPartial_mul r (hQ1 i q l) (hφ2 q l), coordPartial_mul r (hQ q l) (hφ3 i q l)]; ring

/-- First spatial partial-derivative bound on `M.refinementKernel` (`draft.tex:1703–1720`). -/
theorem abs_coordPartial_refinementKernel_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {z : Fin n × S → ℝ} (hz : z ∈ simplexHull n S) {u : ℝ} (hu : 0 ≤ u)
    (k : Fin n) (s : S) (i : Fin n × S) :
    |coordPartial i (fun y ↦ M.refinementKernel y u (k, s)) z| ≤
      (refinementKernelDerivConst1 (Fintype.card S) dMax rBar u / (n : ℝ)) *
        interactionWeight k i.1 := by
  let Q₀ := covDerivConst S dMax rBar 0; let Q₁ := covDerivConst S dMax rBar 1
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar u
  let K₃ := phiDerivConst3 (Fintype.card S) dMax rBar u
  have hQ₀ := covDerivConst_nonneg S dMax hrBar 0; have hQ₁ := covDerivConst_nonneg S dMax hrBar 1
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar u
  have hK₃ := phiDerivConst3_nonneg (Fintype.card S) dMax hrBar u
  rw [M.coordPartial_refinementKernel i u (k, s) z]; simp only [Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans ?_
  have hS1 : |∑ q : Fin n × S, ∑ l : Fin n × S,
      coordPartial i (fun y ↦ M.covTensor y q l) z *
        coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u (k, s))) z| ≤
      (42 * (Fintype.card S : ℝ) ^ 2 * Q₁ * K₂ / (n : ℝ)) * interactionWeight k i.1 := by
    refine (sum_prod_state_const (n := n) (S := S)
      (g := fun k₁ k₂ ↦ (Q₁ * K₂ / (n : ℝ)) *
        (tripleInteractionWeight k₁ k₂ i.1 * (interactionWeight k k₁ + interactionWeight k k₂)))
      fun k₁ s₁ k₂ s₂ ↦ by
        rw [abs_mul]
        exact (mul_le_mul (M.abs_coordPartial_covTensor_le hM hrBar k₁ k₂ i.1 s₁ s₂ i.2 hz)
          (M.abs_coordPartial2_meanFieldFlow_le hM hrBar hz hu k s (k₁, s₁) (k₂, s₂))
          (abs_nonneg _) (mul_nonneg hQ₁ (tripleInteractionWeight_nonneg _ _ _))).trans_eq
          (by ring)).trans ?_
    simp_rw [← Finset.mul_sum]
    have hw := mul_le_mul_of_nonneg_left (sum_tripleInteractionWeight_mul_le k i.1)
      (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₁ * K₂ / (n : ℝ)))
    exact (le_of_eq (by ring)).trans (hw.trans_eq (by ring))
  have hS2 : |∑ q : Fin n × S, ∑ l : Fin n × S,
      M.covTensor z q l * coordPartial i (coordPartial q (coordPartial l
        (fun y ↦ M.meanFieldFlow y u (k, s)))) z| ≤
      (10 * (Fintype.card S : ℝ) ^ 2 * Q₀ * K₃ / (n : ℝ)) * interactionWeight k i.1 := by
    refine (sum_prod_state_const (n := n) (S := S)
      (g := fun k₁ k₂ ↦ (Q₀ * K₃ / (n : ℝ)) * ((1 / (n : ℝ)) *
        (interactionWeight k₁ k₂ *
          (interactionWeight k i.1 + interactionWeight k k₁ + interactionWeight k k₂))))
      fun k₁ s₁ k₂ s₂ ↦ by
        rw [abs_mul]
        exact (mul_le_mul (M.abs_covTensor_le hM hrBar k₁ k₂ s₁ s₂ hz)
          (M.abs_coordPartial3_meanFieldFlow_le hM hrBar hz hu k s i (k₁, s₁) (k₂, s₂))
          (abs_nonneg _) (mul_nonneg hQ₀ (interactionWeight_nonneg _ _))).trans_eq
          (by ring)).trans ?_
    simp_rw [← Finset.mul_sum]
    have hw := mul_le_mul_of_nonneg_left (sum_interactionWeight_ord3_le k i.1)
      (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₀ * K₃ / (n : ℝ)))
    exact (le_of_eq (by ring)).trans (hw.trans_eq (by ring))
  refine (add_le_add hS1 hS2).trans_eq ?_
  dsimp [refinementKernelDerivConst1, Q₀, Q₁, K₂, K₃]; rw [covConstNat_eq, covConstNat_eq]; ring

private theorem abs_sum_cov1_phi3_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {z : Fin n × S → ℝ} (hz : z ∈ simplexHull n S) {u : ℝ} (hu : 0 ≤ u)
    (k : Fin n) (s : S) (a b : Fin n × S) :
    |∑ q : Fin n × S, ∑ l : Fin n × S,
      coordPartial a (fun y ↦ M.covTensor y q l) z *
        coordPartial b (coordPartial q (coordPartial l
          (fun y ↦ M.meanFieldFlow y u (k, s)))) z| ≤
      ((Fintype.card S : ℝ) ^ 2 * covDerivConst S dMax rBar 1 *
        phiDerivConst3 (Fintype.card S) dMax rBar u / (n : ℝ) ^ 2) *
        (42 * interactionWeight k a.1 + 14 * interactionWeight k b.1) := by
  let Q₁ := covDerivConst S dMax rBar 1; let K₃ := phiDerivConst3 (Fintype.card S) dMax rBar u
  have hQ₁ := covDerivConst_nonneg S dMax hrBar 1
  have hK₃ := phiDerivConst3_nonneg (Fintype.card S) dMax hrBar u
  refine (sum_prod_state_const (n := n) (S := S)
    (g := fun k₁ k₂ ↦ (Q₁ * K₃ / (n : ℝ) ^ 2) *
      (tripleInteractionWeight k₁ k₂ a.1 *
        (interactionWeight k b.1 + interactionWeight k k₁ + interactionWeight k k₂)))
    fun k₁ s₁ k₂ s₂ ↦ by
      rw [abs_mul]
      exact (mul_le_mul (M.abs_coordPartial_covTensor_le hM hrBar k₁ k₂ a.1 s₁ s₂ a.2 hz)
        (M.abs_coordPartial3_meanFieldFlow_le hM hrBar hz hu k s b (k₁, s₁) (k₂, s₂))
        (abs_nonneg _) (mul_nonneg hQ₁ (tripleInteractionWeight_nonneg _ _ _))).trans_eq
        (by ring)).trans ?_
  simp_rw [← Finset.mul_sum]
  have hw := mul_le_mul_of_nonneg_left (sum_tripleInteractionWeight_ord3_le k a.1 b.1)
    (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₁ * K₃ / (n : ℝ) ^ 2))
  exact (le_of_eq (by ring)).trans (hw.trans_eq (by dsimp [Q₁, K₃]; ring))

/-- Second spatial partial-derivative bound on `M.refinementKernel` (`draft.tex:1721–1754`). -/
theorem abs_coordPartial2_refinementKernel_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {z : Fin n × S → ℝ} (hz : z ∈ simplexHull n S) {u : ℝ} (hu : 0 ≤ u)
    (k : Fin n) (s : S) (r i : Fin n × S) :
    |coordPartial r (coordPartial i (fun y ↦ M.refinementKernel y u (k, s))) z| ≤
      (refinementKernelDerivConst2 (Fintype.card S) dMax rBar u / (n : ℝ) ^ 2) *
        (interactionWeight k i.1 + interactionWeight k r.1) := by
  let Q₀ := covDerivConst S dMax rBar 0; let Q₁ := covDerivConst S dMax rBar 1
  let Q₂ := covDerivConst S dMax rBar 2
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar u
  let K₃ := phiDerivConst3 (Fintype.card S) dMax rBar u
  let K₄ := phiDerivConst4 (Fintype.card S) dMax rBar u
  have hQ₀ := covDerivConst_nonneg S dMax hrBar 0; have hQ₂ := covDerivConst_nonneg S dMax hrBar 2
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar u
  have hK₄ := phiDerivConst4_nonneg (Fintype.card S) dMax hrBar u
  rw [M.coordPartial2_refinementKernel r i u (k, s) z]; simp only [Finset.sum_add_distrib]
  have habs4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    have := abs_add_le (a + b + c) d; have := abs_add_le (a + b) c
    have := abs_add_le a b; linarith
  refine (habs4 _ _ _ _).trans ?_
  have hSA : |∑ q : Fin n × S, ∑ l : Fin n × S,
      coordPartial r (coordPartial i (fun y ↦ M.covTensor y q l)) z *
        coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u (k, s))) z| ≤
      (28 * (Fintype.card S : ℝ) ^ 2 * Q₂ * K₂ / (n : ℝ) ^ 2) *
        (interactionWeight k i.1 + interactionWeight k r.1) := by
    by_cases hir : i.1 = r.1
    · have hzero : (∑ q : Fin n × S, ∑ l : Fin n × S,
          coordPartial r (coordPartial i (fun y ↦ M.covTensor y q l)) z *
            coordPartial q (coordPartial l (fun y ↦ M.meanFieldFlow y u (k, s))) z) = 0 :=
        Finset.sum_eq_zero fun ⟨k₁, s₁⟩ _ ↦ Finset.sum_eq_zero fun ⟨k₂, s₂⟩ _ ↦ by
          rcases i with ⟨i₁, i₂⟩; rcases r with ⟨r₁, r₂⟩; dsimp at hir; subst hir
          rw [M.coordPartial2_covTensor_eq_zero_of_eq k₁ k₂ i₁ s₁ s₂ i₂ r₂ z, zero_mul]
      rw [hzero, abs_zero]
      exact mul_nonneg (by positivity)
        (add_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _))
    · refine (sum_prod_state_const (n := n) (S := S)
        (g := fun k₁ k₂ ↦ (Q₂ * K₂) * (quadInteractionWeight k₁ k₂ i.1 r.1 *
          ((1 / (n : ℝ)) * (interactionWeight k k₁ + interactionWeight k k₂))))
        fun k₁ s₁ k₂ s₂ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (M.abs_coordPartial2_covTensor_le_of_ne hM hrBar k₁ k₂ hir
            s₁ s₂ i.2 r.2 hz)
            (M.abs_coordPartial2_meanFieldFlow_le hM hrBar hz hu k s (k₁, s₁) (k₂, s₂))
            (abs_nonneg _) (mul_nonneg hQ₂ (quadInteractionWeight_nonneg _ _ _ _))).trans_eq
            (by ring)).trans ?_
      simp_rw [← Finset.mul_sum]
      have hw := mul_le_mul_of_nonneg_left (sum_quadInteractionWeight_mul_le k hir)
        (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₂ * K₂))
      exact (le_of_eq (by ring)).trans (hw.trans_eq (by ring))
  have hSD : |∑ q : Fin n × S, ∑ l : Fin n × S,
      M.covTensor z q l * coordPartial r (coordPartial i (coordPartial q (coordPartial l
        (fun y ↦ M.meanFieldFlow y u (k, s))))) z| ≤
      (6 * (Fintype.card S : ℝ) ^ 2 * Q₀ * K₄ / (n : ℝ) ^ 2) *
        (interactionWeight k i.1 + interactionWeight k r.1) := by
    refine (sum_prod_state_const (n := n) (S := S)
      (g := fun k₁ k₂ ↦ (Q₀ * K₄ / (n : ℝ) ^ 2) * ((1 / (n : ℝ)) * (interactionWeight k₁ k₂ *
        (interactionWeight k r.1 + interactionWeight k i.1 +
          interactionWeight k k₁ + interactionWeight k k₂))))
      fun k₁ s₁ k₂ s₂ ↦ by
        rw [abs_mul]
        exact (mul_le_mul (M.abs_covTensor_le hM hrBar k₁ k₂ s₁ s₂ hz)
          (M.abs_coordPartial4_meanFieldFlow_le hM hrBar hz hu k s r i (k₁, s₁) (k₂, s₂))
          (abs_nonneg _) (mul_nonneg hQ₀ (interactionWeight_nonneg _ _))).trans_eq
          (by ring)).trans ?_
    simp_rw [← Finset.mul_sum]
    have hw := mul_le_mul_of_nonneg_left (sum_interactionWeight_ord4_le k i.1 r.1)
      (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₀ * K₄ / (n : ℝ) ^ 2))
    exact (le_of_eq (by ring)).trans (hw.trans_eq (by ring))
  refine (add_le_add (add_le_add (add_le_add hSA (M.abs_sum_cov1_phi3_le hM hrBar hz hu k s i r))
    (M.abs_sum_cov1_phi3_le hM hrBar hz hu k s r i)) hSD).trans_eq ?_
  dsimp [refinementKernelDerivConst2, Q₀, Q₁, Q₂, K₂, K₃, K₄]
  rw [covConstNat_eq, covConstNat_eq, covConstNat_eq]; ring

end RefinementSystem

end HeterogeneousPopulation

end Papers.arxiv_2111_01594
