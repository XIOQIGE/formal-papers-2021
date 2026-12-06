module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the set with
   infinite measure", arXiv:2110.02761, https://arxiv.org/abs/2110.02761. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_02761.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Order.Field

/-!
# Orlicz Space Characterization of Tail Behavior

Formalizes Section 4 (`Orlicz space characterization of tail behavior.`) of M. R. Formica,
E. Ostrovsky, and L. Sirota, *Tail estimations for functions belonging to Grand Lebesgue Spaces
builded on the set with infinite measure*, `arXiv:2110.02761` (2021).

## Main declarations

* `Papers.arxiv_2110_02761.tailExpWeight`: weight $w(t) = -\ln T(t)$ from `(exp represent)`.
* `Papers.arxiv_2110_02761.chebyshev_markov_tail_orlicz` &
  `Papers.arxiv_2110_02761.chebyshev_markov_tail_orlicz_upper`: `(Tail estim)` and the
  repaired $t > 0$ inverse bound `(G upp estim)`.
* `Papers.arxiv_2110_02761.orliczOfTail` & `isYoungOrlicz_orliczOfTail`: Young–Orlicz
  generator $N[T](u)$ matching $1 / T(u)$ for $u \ge 1$ and $u^2 / T(u)$ on $(0, 1)$.
* `Papers.arxiv_2110_02761.TailOrliczCondition`, `theorem_4_1_orlicz_membership`, &
  `theorem_4_1_orlicz_membership_of_bound`: condition `(key condit)` and Theorem 4.1.
* `Papers.arxiv_2110_02761.expTail`, `example_4_1_expTail_condition`, &
  `example_4_1_infiniteMeasure_witness`: Example 4.1 ($T_{m, C}(t) = \exp(-C t^m)$) plus an
  unbounded infinite-measure `MemOrlicz` witness.
* `Papers.arxiv_2110_02761.logTail` & `example_4_2_logTail_fails`: Example 4.2
  ($T^{(\theta)}(t) = |\ln t|^{1/\theta} \mathbf{1}_{(0, 1)}(t)$ fails `TailOrliczCondition`).

## Source correspondence & formalization notes

`main.tex` Section 4 (lines 446–545): `(exp represent)` (468),
`(Tail estim)` (481), `(G upp estim)` (486, note: $t < 0$ repaired to $t > 0$), `(GT)` (492),
`(key condit)` (502), Theorem 4.1 (497–529), Examples 4.1–4.2 (532–543).
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_02761

section TailAndChebyshev

variable {α : Type*} [MeasurableSpace α]

/-- Exponential weight $w(t) = -\ln T(t)$ so that $T(t) = \exp(-w(t))$ when $T(t) > 0$. -/
noncomputable def tailExpWeight (T : ℝ → ℝ) (t : ℝ) : ℝ := -Real.log (T t)

lemma tailExpWeight_def (T : ℝ → ℝ) :
    tailExpWeight T = fun t ↦ -Real.log (T t) := by rfl

@[simp]
lemma tailExpWeight_apply (T : ℝ → ℝ) (t : ℝ) :
    tailExpWeight T t = -Real.log (T t) := by rfl

lemma exp_neg_tailExpWeight {T : ℝ → ℝ} {t : ℝ} (ht : 0 < T t) :
    Real.exp (-tailExpWeight T t) = T t := by simp [Real.exp_log ht]

/-- Equivalence between $T \le I / G$ and $G \le I / T$ for $0 < T < \infty$ and $G > 0$. -/
lemma tailMeasure_le_ofReal_div_iff_le_div {I G : ℝ} (hI : 0 ≤ I) (hG : 0 < G)
    {T : ℝ≥0∞} (hT_pos : 0 < T) (hT_top : T < ⊤) :
    T ≤ ENNReal.ofReal (I / G) ↔ G ≤ I / T.toReal := by
  have hT_real_pos : 0 < T.toReal := ENNReal.toReal_pos hT_pos.ne' hT_top.ne
  have hT_eq : ENNReal.ofReal T.toReal = T := ENNReal.ofReal_toReal hT_top.ne
  conv_lhs => rw [← hT_eq]
  rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg hI hG.le), le_div_iff₀ hG, mul_comm,
    ← le_div_iff₀ hT_real_pos]

/-- Chebyshev–Markov tail estimate `(Tail estim)`: for non-decreasing measurable $G$ on
$[0, \infty)$ with $G(t) > 0$ on $(0, \infty)$ and $I = \int_X G(|f|)\,d\mu < \infty$,
$T[f](t) \le I / G(t)$ for $t > 0$. -/
theorem chebyshev_markov_tail_orlicz (μ : Measure α) {G : ℝ → ℝ}
    (hG_mono : MonotoneOn G (Ici 0)) (hG_meas : Measurable G)
    (hG_pos : ∀ t > 0, 0 < G t) {f : α → ℝ} (hf : AEMeasurable f μ)
    (hint : ∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ < ⊤) {t : ℝ} (ht : 0 < t) :
    tailMeasure μ f t ≤ ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ).toReal / G t) := by
  have hmul := mul_tailMeasure_le_lintegral μ hG_mono hG_meas hf ht.le
  have hGt_pos : 0 < G t := hG_pos t ht
  rw [← ENNReal.ofReal_toReal hint.ne] at hmul
  have hdiv : tailMeasure μ f t ≤
      ENNReal.ofReal (∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ).toReal / ENNReal.ofReal (G t) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hGt_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa [mul_comm] using hmul)
  rwa [← ENNReal.ofReal_div_of_pos hGt_pos] at hdiv

/-- Positive-threshold repair of `(G upp estim)`: under the hypotheses of
`chebyshev_markov_tail_orlicz` and $0 < T[f](t)$ ($t > 0$), $G(t) \le I / T[f](t)$. -/
theorem chebyshev_markov_tail_orlicz_upper (μ : Measure α) {G : ℝ → ℝ}
    (hG_mono : MonotoneOn G (Ici 0)) (hG_meas : Measurable G)
    (hG_pos : ∀ t > 0, 0 < G t) {f : α → ℝ} (hf : AEMeasurable f μ)
    (hint : ∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ < ⊤) {t : ℝ} (ht : 0 < t)
    (htpos : 0 < tailMeasure μ f t) :
    G t ≤ (∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ).toReal / (tailMeasure μ f t).toReal := by
  have hle := chebyshev_markov_tail_orlicz μ hG_mono hG_meas hG_pos hf hint ht
  have hlt : tailMeasure μ f t < ⊤ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  exact (tailMeasure_le_ofReal_div_iff_le_div ENNReal.toReal_nonneg (hG_pos t ht) htpos hlt).mp hle

end TailAndChebyshev

section OrliczOfTail

/-- Young–Orlicz function $N[T]$ from a positive tail profile $T$: $0$ for $u \le 0$,
$u^2 / T(u)$ on $(0, 1)$, and $1 / T(u)$ for $u \ge 1$. -/
noncomputable def orliczOfTail (T : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u < 1 then u ^ 2 / T u else 1 / T u

lemma orliczOfTail_def (T : ℝ → ℝ) :
    orliczOfTail T = fun u ↦ if u ≤ 0 then 0 else if u < 1 then u ^ 2 / T u else 1 / T u := by
  rfl

lemma orliczOfTail_zero (T : ℝ → ℝ) : orliczOfTail T 0 = 0 := by rw [orliczOfTail_def]; simp

@[simp]
lemma orliczOfTail_apply_of_le_zero (T : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    orliczOfTail T u = 0 := by
  rw [orliczOfTail_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h

@[simp]
lemma orliczOfTail_apply_Ioo (T : ℝ → ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    orliczOfTail T u = u ^ 2 / T u := by
  rw [orliczOfTail_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd hu0 h.not_gt),
    ite_eq_left_iff.mpr (fun h ↦ absurd hu1 h)]

@[simp]
lemma orliczOfTail_apply_ge_one (T : ℝ → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    orliczOfTail T u = 1 / T u := by
  rw [orliczOfTail_def]; dsimp only
  have hu0 : ¬ u ≤ 0 := not_le.mpr (lt_of_lt_of_le zero_lt_one hu)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hu.not_gt)]

lemma orliczOfTail_apply_pos (T : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    orliczOfTail T u = (min u 1) ^ 2 / T u := by
  rcases lt_or_ge u 1 with hu1 | hu1
  · rw [orliczOfTail_apply_Ioo T hu hu1, min_eq_left hu1.le]
  · rw [orliczOfTail_apply_ge_one T hu1, min_eq_right hu1, one_pow]

lemma orliczOfTail_nonneg {T : ℝ → ℝ} (hT_nonneg : ∀ t > 0, 0 ≤ T t) (u : ℝ) :
    0 ≤ orliczOfTail T u := by
  rcases le_or_gt u 0 with hu | hu
  · rw [orliczOfTail_apply_of_le_zero T hu]
  · rw [orliczOfTail_apply_pos T hu]; exact div_nonneg (sq_nonneg _) (hT_nonneg u hu)

lemma orliczOfTail_le_one_div {T : ℝ → ℝ} (hT_nonneg : ∀ t > 0, 0 ≤ T t) {u : ℝ} (hu : 0 < u) :
    orliczOfTail T u ≤ 1 / T u := by
  rw [orliczOfTail_apply_pos T hu]
  have h0 : 0 ≤ min u 1 := le_min hu.le zero_le_one
  have h1 : min u 1 ≤ 1 := min_le_right u 1
  exact div_le_div_of_nonneg_right (by nlinarith) (hT_nonneg u hu)

lemma orliczOfTail_monoOn {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_pos : ∀ t > 0, 0 < T t) : MonotoneOn (orliczOfTail T) (Ici 0) := by
  intro x hx y _ hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · rw [orliczOfTail_zero]; exact orliczOfTail_nonneg (fun t ht ↦ (hT_pos t ht).le) y
  · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    rw [orliczOfTail_apply_pos T hx_pos, orliczOfTail_apply_pos T hy_pos,
      div_eq_mul_inv, div_eq_mul_inv]
    have h0 : 0 ≤ min x 1 := le_min hx_pos.le zero_le_one
    have hle : min x 1 ≤ min y 1 := min_le_min hxy le_rfl
    exact mul_le_mul (by nlinarith) (inv_anti₀ (hT_pos y hy_pos) (hT_anti hx_pos hy_pos hxy))
      (inv_nonneg.mpr (hT_pos x hx_pos).le) (sq_nonneg _)

lemma orliczOfTail_strictMonoOn {T : ℝ → ℝ} (hT_anti : StrictAntiOn T (Ioi 0))
    (hT_pos : ∀ t > 0, 0 < T t) : StrictMonoOn (orliczOfTail T) (Ici 0) := by
  intro x hx y _ hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · rw [orliczOfTail_zero, orliczOfTail_apply_pos T hxy]
    exact div_pos (sq_pos_of_pos (lt_min hxy zero_lt_one)) (hT_pos y hxy)
  · have hy_pos : 0 < y := lt_trans hx_pos hxy
    rw [orliczOfTail_apply_pos T hx_pos, orliczOfTail_apply_pos T hy_pos,
      div_eq_mul_inv, div_eq_mul_inv]
    have h0 : 0 < min x 1 := lt_min hx_pos zero_lt_one
    have hy0 : 0 < min y 1 := lt_min hy_pos zero_lt_one
    have hle : min x 1 ≤ min y 1 := min_le_min hxy.le le_rfl
    have hinv_lt : (T x)⁻¹ < (T y)⁻¹ := by
      simpa only [one_div] using
        one_div_lt_one_div_of_lt (hT_pos y hy_pos) (hT_anti hx_pos hy_pos hxy)
    exact mul_lt_mul_of_nonneg_of_pos' (by nlinarith) hinv_lt (inv_pos.mpr (hT_pos x hx_pos)).le
      (sq_pos_of_pos hy0)

lemma orliczOfTail_continuousOn {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_cont : ContinuousOn T (Ioi 0)) (hT_pos : ∀ t > 0, 0 < T t) :
    ContinuousOn (orliczOfTail T) (Ici 0) := by
  intro u hu
  rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
  · have h_zero : Tendsto (fun x : ℝ ↦ x ^ 2 / T 1) (𝓝[Ici 0] 0) (𝓝 0) := by
      simpa using (((continuous_pow 2).div_const (T 1)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h_le : ∀ᶠ x in 𝓝[Ici 0] 0, orliczOfTail T x ≤ x ^ 2 / T 1 := by
      filter_upwards [Ico_mem_nhdsGE zero_lt_one] with x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · rw [orliczOfTail_zero]; exact div_nonneg (sq_nonneg _) (hT_pos 1 zero_lt_one).le
      · rw [orliczOfTail_apply_Ioo T hx_pos hx.2]
        exact div_le_div_of_nonneg_left (sq_nonneg x) (hT_pos 1 zero_lt_one)
          (hT_anti hx_pos zero_lt_one hx.2.le)
    rw [ContinuousWithinAt, orliczOfTail_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero
      (Eventually.of_forall fun x ↦ orliczOfTail_nonneg (fun t ht ↦ (hT_pos t ht).le) x) h_le
  · have h_cont_pos : ContinuousOn (fun x : ℝ ↦ (min x 1) ^ 2 / T x) (Ioi 0) :=
      ((continuous_id.min continuous_const).pow 2).continuousOn.div hT_cont
        fun x hx ↦ (hT_pos x hx).ne'
    have hev : orliczOfTail T =ᶠ[𝓝[Ioi 0] u] fun x ↦ (min x 1) ^ 2 / T x :=
      eventually_nhdsWithin_of_forall fun x hx ↦ orliczOfTail_apply_pos T hx
    have hw := (h_cont_pos u hu_pos).congr_of_eventuallyEq hev (orliczOfTail_apply_pos T hu_pos)
    exact (hw.continuousAt (isOpen_Ioi.mem_nhds hu_pos)).continuousWithinAt

/-- Under continuity, strict antitonicity, positivity, and $u T(u) \to 0$ as $u \to \infty$,
`orliczOfTail T` is a Young–Orlicz function (`MeasureTheory.IsYoungOrlicz`). -/
theorem isYoungOrlicz_orliczOfTail {T : ℝ → ℝ} (hT_cont : ContinuousOn T (Ioi 0))
    (hT_anti : StrictAntiOn T (Ioi 0)) (hT_pos : ∀ t > 0, 0 < T t)
    (hT_mul : Tendsto (fun u ↦ u * T u) atTop (𝓝 0)) :
    IsYoungOrlicz (orliczOfTail T) := by
  refine ⟨orliczOfTail_zero T, orliczOfTail_continuousOn hT_anti.antitoneOn hT_cont hT_pos,
    orliczOfTail_strictMonoOn hT_anti hT_pos, ?_, ?_⟩
  · have h_lim : Tendsto (fun u : ℝ ↦ u / T 1) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const (T 1)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h_le : ∀ᶠ u in 𝓝[>] 0, orliczOfTail T u / u ≤ u / T 1 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      rw [orliczOfTail_apply_Ioo T hu.1 hu.2, sq, mul_div_assoc, mul_div_cancel_left₀ _ hu.1.ne']
      exact div_le_div_of_nonneg_left hu.1.le (hT_pos 1 zero_lt_one)
        (hT_anti.antitoneOn hu.1 zero_lt_one hu.2.le)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
      (by filter_upwards [self_mem_nhdsWithin] with u hu
          exact div_nonneg (orliczOfTail_nonneg (fun t ht ↦ (hT_pos t ht).le) u) hu.le) h_le
  · have h_gt : Tendsto (fun u ↦ u * T u) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT_mul
        (eventually_atTop.mpr ⟨1, fun u hu ↦ mul_pos (lt_of_lt_of_le zero_lt_one hu)
          (hT_pos u (lt_of_lt_of_le zero_lt_one hu))⟩)
    refine (tendsto_inv_nhdsGT_zero.comp h_gt).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    rw [Function.comp_apply, orliczOfTail_apply_ge_one T hu, one_div, div_eq_mul_inv, mul_inv_rev,
      mul_comm]

end OrliczOfTail

section Theorem41

variable {α : Type*} [MeasurableSpace α]

/-- Key Stieltjes integrability condition `(key condit)`: there exists $k > 0$ such that
$\int_{(0,\infty)} (T(t/k))^{-1}\,d\nu_T(t) < \infty$. -/
def TailOrliczCondition (T : ℝ → ℝ) (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) : Prop :=
  ∃ k : ℝ, 0 < k ∧
    ∫⁻ t in Ioi 0, (ENNReal.ofReal (T (t / k)))⁻¹ ∂(tailStieltjesMeasure T hT_anti hT_rc) < ⊤

@[simp]
lemma tailOrliczCondition_iff {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) :
    TailOrliczCondition T hT_anti hT_rc ↔
      ∃ k : ℝ, 0 < k ∧
        ∫⁻ t in Ioi 0, (ENNReal.ofReal (T (t / k)))⁻¹
          ∂(tailStieltjesMeasure T hT_anti hT_rc) < ⊤ :=
  Iff.rfl

/-- General Theorem 4.1: for $N$ vanishing at $0$, continuous and monotone on $[0, \infty)$ with
$N(u) \le 1 / T(u)$ for $u > 0$, `TailOrliczCondition T` and $T[f](t) \le T(t)$ imply
`MemOrlicz (fun u ↦ ENNReal.ofReal (N u)) f μ`. -/
theorem theorem_4_1_orlicz_membership_of_bound {μ : Measure α} {T N : ℝ → ℝ}
    (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t)
    (hT_pos : ∀ t > 0, 0 < T t) (hT_zero : Tendsto T atTop (𝓝 0))
    (hcond : TailOrliczCondition T hT_anti hT_rc)
    (hN0 : N 0 = 0) (hN_cont : ContinuousOn N (Ici 0)) (hN_mono : MonotoneOn N (Ici 0))
    (hN_le : ∀ u > 0, N u ≤ 1 / T u)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (htail : ∀ t > 0, tailMeasure μ f t ≤ ENNReal.ofReal (T t)) :
    MemOrlicz (fun u : ℝ≥0 ↦ ENNReal.ofReal (N u)) f μ := by
  obtain ⟨k, hk_pos, hk_int⟩ := hcond
  let H : ℝ → ℝ := fun t ↦ N (max t 0 / k)
  have hH_cont : Continuous H :=
    hN_cont.comp_continuous ((continuous_id.max continuous_const).div_const k) fun t ↦
      div_nonneg (le_max_right t (0 : ℝ)) hk_pos.le
  have hH0 : H 0 = 0 := by simp [H, hN0]
  have hH_nonneg : ∀ t > 0, 0 ≤ H t := fun t _ ↦ by
    dsimp only [H]; conv_lhs => rw [← hN0]
    exact hN_mono (mem_Ici.mpr le_rfl) (div_nonneg (le_max_right t (0 : ℝ)) hk_pos.le)
      (div_nonneg (le_max_right t (0 : ℝ)) hk_pos.le)
  have hH_mono : MonotoneOn H (Ici 0) := fun x _ y _ hxy ↦
    hN_mono (div_nonneg (le_max_right x (0 : ℝ)) hk_pos.le)
      (div_nonneg (le_max_right y (0 : ℝ)) hk_pos.le)
      (div_le_div_of_nonneg_right (max_le_max hxy le_rfl) hk_pos.le)
  have hH_at0 : Tendsto H (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [hH0] using (hH_cont.continuousAt (x := (0 : ℝ))).tendsto
  have hcomp : ∫⁻ x, ENNReal.ofReal (H (|f x|)) ∂μ ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (H t) ∂(tailStieltjesMeasure T hT_anti hT_rc) :=
    lintegral_comp_abs_le_lintegral_tailStieltjes hf.aemeasurable hT_anti hT_rc
      (fun t ht ↦ (hT_pos t ht).le) hT_zero htail hH0 hH_nonneg
      (hH_mono.mono Ioi_subset_Ici_self) hH_cont.measurable (hH_at0.mono_left nhdsWithin_le_nhds)
  have h_le_inv : ∫⁻ t in Ioi 0, ENNReal.ofReal (H t) ∂(tailStieltjesMeasure T hT_anti hT_rc) ≤
      ∫⁻ t in Ioi 0, (ENNReal.ofReal (T (t / k)))⁻¹
        ∂(tailStieltjesMeasure T hT_anti hT_rc) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    have htk : 0 < t / k := div_pos ht hk_pos
    have hH_eq : H t = N (t / k) := by dsimp only [H]; rw [max_eq_left ht.le]
    rw [hH_eq, ← ENNReal.ofReal_inv_of_pos (hT_pos (t / k) htk), ← one_div]
    exact ENNReal.ofReal_le_ofReal (hN_le (t / k) htk)
  have hint_eq : ∫⁻ x, ENNReal.ofReal (N (|f x| / k)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (H (|f x|)) ∂μ :=
    lintegral_congr fun x ↦ by dsimp only [H]; rw [max_eq_left (abs_nonneg (f x))]
  exact memOrlicz_ofReal_of_lintegral_div_lt_top hN0 hN_cont hN_mono hf hk_pos
    (hint_eq ▸ lt_of_le_of_lt (le_trans hcomp h_le_inv) hk_int)

/-- Theorem 4.1 for the canonical Orlicz generator `orliczOfTail T`. -/
theorem theorem_4_1_orlicz_membership {μ : Measure α} {T : ℝ → ℝ}
    (hT_anti : AntitoneOn T (Ioi 0)) (hT_cont : ContinuousOn T (Ioi 0))
    (hT_pos : ∀ t > 0, 0 < T t) (hT_zero : Tendsto T atTop (𝓝 0))
    (hcond : TailOrliczCondition T hT_anti (fun t ht ↦ (hT_cont t ht).mono (Ici_subset_Ioi.mpr ht)))
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (htail : ∀ t > 0, tailMeasure μ f t ≤ ENNReal.ofReal (T t)) :
    MemOrlicz (fun u : ℝ≥0 ↦ ENNReal.ofReal (orliczOfTail T u)) f μ :=
  theorem_4_1_orlicz_membership_of_bound hT_anti
    (fun t ht ↦ (hT_cont t ht).mono (Ici_subset_Ioi.mpr ht)) hT_pos hT_zero hcond
    (orliczOfTail_zero T) (orliczOfTail_continuousOn hT_anti hT_cont hT_pos)
    (orliczOfTail_monoOn hT_anti hT_pos)
    (fun _ hu ↦ orliczOfTail_le_one_div (fun t ht ↦ (hT_pos t ht).le) hu) hf htail

end Theorem41

section Example41

/-- Tail profile $T_{m, C}(t) = \exp(-C t^m)$ for $t > 0$ (extended by $1$ for $t \le 0$). -/
noncomputable def expTail (m C t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-C * t ^ m) else 1

lemma expTail_def (m C : ℝ) :
    expTail m C = fun t ↦ if 0 < t then Real.exp (-C * t ^ m) else 1 := by rfl

@[simp]
lemma expTail_apply_pos (m C : ℝ) {t : ℝ} (ht : 0 < t) :
    expTail m C t = Real.exp (-C * t ^ m) := by
  rw [expTail_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

lemma expTail_pos (m C t : ℝ) : 0 < expTail m C t := by
  by_cases ht : 0 < t
  · rw [expTail_apply_pos m C ht]; exact Real.exp_pos _
  · rw [expTail_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]; exact zero_lt_one

lemma expTail_le_one {m C : ℝ} (hC : 0 ≤ C) (t : ℝ) : expTail m C t ≤ 1 := by
  by_cases ht : 0 < t
  · rw [expTail_apply_pos m C ht, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (Real.rpow_nonneg ht.le m)
  · rw [expTail_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]

lemma expTail_strictAntiOn {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    StrictAntiOn (expTail m C) (Ioi 0) := fun _ hx _ hy hxy ↦ by
  rw [expTail_apply_pos m C hx, expTail_apply_pos m C hy, Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow hx.le hxy hm) (neg_lt_zero.mpr hC)

lemma expTail_antitoneOn {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    AntitoneOn (expTail m C) (Ioi 0) := (expTail_strictAntiOn hm hC).antitoneOn

lemma expTail_continuousOn (m C : ℝ) : ContinuousOn (expTail m C) (Ioi 0) :=
  (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦
      Or.inl (mem_Ioi.mp hx).ne'))).congr fun _ ht ↦ expTail_apply_pos m C ht

lemma expTail_continuousWithinAt (m C : ℝ) :
    ∀ t > 0, ContinuousWithinAt (expTail m C) (Ici t) t := fun t ht ↦
  (expTail_continuousOn m C t ht).mono (Ici_subset_Ioi.mpr ht)

lemma expTail_tendsto_zero {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    Tendsto (expTail m C) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ -C * t ^ m) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hC) (tendsto_rpow_atTop hm)
  refine (Real.tendsto_exp_atBot.comp hmul).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (expTail_apply_pos m C ht).symm

lemma expTail_mul_tendsto_zero {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    Tendsto (fun u ↦ u * expTail m C u) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / m) C hC).comp
    (tendsto_rpow_atTop hm)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  dsimp only [Function.comp_def]
  rw [expTail_apply_pos m C hu, ← Real.rpow_mul hu.le, mul_one_div_cancel hm.ne', Real.rpow_one,
    neg_mul]

/-- `orliczOfTail (expTail m C)` is a Young–Orlicz function for all $m, C > 0$. -/
theorem isYoungOrlicz_orliczOfTail_expTail {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    IsYoungOrlicz (orliczOfTail (expTail m C)) :=
  isYoungOrlicz_orliczOfTail (expTail_continuousOn m C) (expTail_strictAntiOn hm hC)
    (fun t _ ↦ expTail_pos m C t) (expTail_mul_tendsto_zero hm hC)

private lemma expTail_density_integral_Ioi {m C r : ℝ} (hm : 0 < m) (hC : 0 < C) (hr : 0 < r) :
    ∫⁻ t in Ioi r, ENNReal.ofReal (C * m * t ^ (m - 1) * Real.exp (-C * t ^ m)) ∂volume =
      ENNReal.ofReal (expTail m C r) := by
  let g : ℝ → ℝ := fun t ↦ C * m * t ^ (m - 1) * Real.exp (-C * t ^ m)
  have hg_int : IntegrableOn g (Ioi r) := (IntegrableOn.congr_fun
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := m) (s := m - 1) (b := C)
      (by linarith) hm hC).const_mul (C * m))
    (fun _ _ ↦ by dsimp only [g]; ring) measurableSet_Ioi).mono_set (Ioi_subset_Ioi hr.le)
  have h_lim : Tendsto (fun x : ℝ ↦ -Real.exp (-C * x ^ m)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hC) (tendsto_rpow_atTop hm))).neg
  have h_cont : ContinuousWithinAt (fun x : ℝ ↦ -Real.exp (-C * x ^ m)) (Ici r) r :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_id.rpow_const
      fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne'))).neg r hr).mono (Ici_subset_Ioi.mpr hr)
  have h_deriv : ∀ t ∈ Ioi r, HasDerivAt (fun x : ℝ ↦ -Real.exp (-C * x ^ m)) (g t) t :=
    fun t ht ↦ by
      have h1 := ((Real.hasDerivAt_rpow_const (p := m)
        (Or.inl (lt_trans hr ht).ne')).const_mul (-C)).exp.neg
      convert h1 using 1; dsimp only [g]; ring
  have h_int : ∫ t in Ioi r, g t = Real.exp (-C * r ^ m) := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto h_cont h_deriv hg_int h_lim
    linarith
  have h_nn : 0 ≤ᵐ[volume.restrict (Ioi r)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hr ht; dsimp only [g]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int h_nn, h_int, expTail_apply_pos m C hr]

private lemma tailStieltjesMeasure_expTail_restrict {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    (tailStieltjesMeasure (expTail m C) (expTail_antitoneOn hm hC)
      (expTail_continuousWithinAt m C)).restrict (Ioi 0) =
      (volume.restrict (Ioi 0)).withDensity
        (fun t ↦ ENNReal.ofReal (C * m * t ^ (m - 1) * Real.exp (-C * t ^ m))) := by
  let g : ℝ → ℝ := fun t ↦ C * m * t ^ (m - 1) * Real.exp (-C * t ^ m)
  let μ₀ : Measure ℝ := (tailStieltjesMeasure (expTail m C) (expTail_antitoneOn hm hC)
    (expTail_continuousWithinAt m C)).restrict (Ioi 0)
  let ρ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (g t))
  have h_Ioi : ∀ r > 0, μ₀ (Ioi r) = ENNReal.ofReal (expTail m C r) ∧
      ρ (Ioi r) = ENNReal.ofReal (expTail m C r) := fun r hr ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [μ₀]
      rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
      exact tailStieltjesMeasure_Ioi (expTail_antitoneOn hm hC) (expTail_continuousWithinAt m C)
        (fun t _ ↦ (expTail_pos m C t).le) (expTail_tendsto_zero hm hC) hr
    · dsimp only [ρ]
      rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
      exact expTail_density_integral_Ioi hm hC hr
  have h_Iic0 : μ₀ (Iic 0) = 0 ∧ ρ (Iic 0) = 0 := ⟨by
    dsimp only [μ₀]
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty], by
    dsimp only [ρ]
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, Ioc_self, Measure.restrict_empty, lintegral_zero_measure]⟩
  have h_Ioi0 : μ₀ (Ioi 0) = ρ (Ioi 0) ∧ μ₀ (Ioi 0) ≤ 1 := by
    have h_uni : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1)) := by
      ext x; simp only [mem_Ioi, mem_iUnion]
      exact ⟨exists_nat_one_div_lt, fun ⟨_, hn⟩ ↦ lt_trans (by positivity) hn⟩
    have h_mono : Monotone (fun n : ℕ ↦ Ioi (1 / ((n : ℝ) + 1))) := fun _ _ hmn ↦
      Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity) (by gcongr))
    rw [h_uni, h_mono.measure_iUnion, h_mono.measure_iUnion]
    refine ⟨iSup_congr fun n ↦ ?_, iSup_le fun n ↦ ?_⟩
    · have hn := h_Ioi (1 / ((n : ℝ) + 1)) (by positivity); rw [hn.1, hn.2]
    · rw [(h_Ioi (1 / ((n : ℝ) + 1)) (by positivity)).1]
      exact ENNReal.ofReal_le_one.mpr (expTail_le_one hC.le _)
  have h_univ : μ₀ univ = ρ univ := by
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) := Iic_disjoint_Ioi le_rfl
    rw [← Iic_union_Ioi (a := (0 : ℝ)), measure_union hdisj measurableSet_Ioi,
      measure_union hdisj measurableSet_Ioi, h_Iic0.1, h_Iic0.2, zero_add, zero_add, h_Ioi0.1]
  have h_fin : IsFiniteMeasure μ₀ := ⟨by
    rw [← Iic_union_Ioi (a := (0 : ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      h_Iic0.1, zero_add]
    exact lt_of_le_of_lt h_Ioi0.2 ENNReal.one_lt_top⟩
  have h_Ioc_pos : ∀ a b : ℝ, 0 < a → μ₀ (Ioc a b) = ρ (Ioc a b) := fun a b ha ↦ by
    rcases le_or_gt b a with hba | hab
    · simp [Ioc_eq_empty_of_le hba]
    · rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi
        (by rw [(h_Ioi b (lt_trans ha hab)).1]; exact ENNReal.ofReal_ne_top),
        measure_sdiff (Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi
        (by rw [(h_Ioi b (lt_trans ha hab)).2]; exact ENNReal.ofReal_ne_top),
        (h_Ioi a ha).1, (h_Ioi a ha).2,
        (h_Ioi b (lt_trans ha hab)).1, (h_Ioi b (lt_trans ha hab)).2]
  refine Measure.ext_of_Ioc_finite μ₀ ρ h_univ fun a b _ ↦ ?_
  rcases le_or_gt b 0 with hb0 | hb0
  · have hsub : Ioc a b ⊆ Iic 0 := fun _ hx ↦ le_trans hx.2 hb0
    rw [le_antisymm ((measure_mono hsub).trans h_Iic0.1.le) bot_le,
      le_antisymm ((measure_mono hsub).trans h_Iic0.2.le) bot_le]
  · rcases lt_or_ge 0 a with ha0 | ha0
    · exact h_Ioc_pos a b ha0
    · have hsplit : Ioc a b = Ioc a 0 ∪ Ioc 0 b := by
        ext x; simp only [mem_Ioc, mem_union]
        exact ⟨fun hx ↦ (le_or_gt x 0).elim (fun h ↦ Or.inl ⟨hx.1, h⟩)
          (fun h ↦ Or.inr ⟨h, hx.2⟩), fun h ↦ h.elim (fun hx ↦ ⟨hx.1, le_trans hx.2 hb0.le⟩)
          (fun hx ↦ ⟨lt_of_le_of_lt ha0 hx.1, hx.2⟩)⟩
      have hdisj : Disjoint (Ioc a 0) (Ioc 0 b) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
      have h_uni : Ioc (0 : ℝ) b = ⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) b := by
        ext x; simp only [mem_Ioc, mem_iUnion]
        exact ⟨fun ⟨hx0, hxb⟩ ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hx0; ⟨n, hn, hxb⟩,
          fun ⟨_, hnx, hxb⟩ ↦ ⟨lt_trans (by positivity) hnx, hxb⟩⟩
      have h_mono : Monotone (fun n : ℕ ↦ Ioc (1 / ((n : ℝ) + 1)) b) := fun _ _ hmn ↦
        Ioc_subset_Ioc_left (one_div_le_one_div_of_le (by positivity) (by gcongr))
      rw [hsplit, measure_union hdisj measurableSet_Ioc, measure_union hdisj measurableSet_Ioc,
        le_antisymm ((measure_mono Ioc_subset_Iic_self).trans h_Iic0.1.le) bot_le,
        le_antisymm ((measure_mono Ioc_subset_Iic_self).trans h_Iic0.2.le) bot_le,
        zero_add, zero_add, h_uni, h_mono.measure_iUnion, h_mono.measure_iUnion]
      exact iSup_congr fun n ↦ h_Ioc_pos (1 / ((n : ℝ) + 1)) b (by positivity)

/-- Example 4.1: $T_{m, C}(t) = \exp(-C t^m)$ satisfies `TailOrliczCondition` for all
$m, C > 0$ (with scale $k = 2$). -/
theorem example_4_1_expTail_condition {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    TailOrliczCondition (expTail m C) (expTail_antitoneOn hm hC)
      (expTail_continuousWithinAt m C) := by
  refine ⟨2, two_pos, ?_⟩
  let g : ℝ → ℝ := fun t ↦ C * m * t ^ (m - 1) * Real.exp (-C * t ^ m)
  have hg_meas : Measurable (fun t ↦ ENNReal.ofReal (g t)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_id.pow_const _)).mul
      (((measurable_id.pow_const _).const_mul (-C)).exp))
  let F : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal (expTail m C (t / 2)))⁻¹
  have hF_meas : Measurable F := Measurable.inv (ENNReal.measurable_ofReal.comp (Measurable.ite
    (measurableSet_lt measurable_const (measurable_id.div_const 2))
    (((measurable_id.div_const 2).pow_const m).const_mul (-C)).exp measurable_const))
  change ∫⁻ t, F t ∂((tailStieltjesMeasure (expTail m C) (expTail_antitoneOn hm hC)
    (expTail_continuousWithinAt m C)).restrict (Ioi 0)) < ⊤
  rw [tailStieltjesMeasure_expTail_restrict hm hC, lintegral_withDensity_eq_lintegral_mul _ hg_meas
    hF_meas]
  let b : ℝ := C * (1 - (2 : ℝ) ^ (-m))
  have hb_pos : 0 < b := by
    have h2m : (2 : ℝ) ^ (-m) < 1 := by
      rw [Real.rpow_neg zero_le_two, inv_lt_one_iff₀]
      exact Or.inr (Real.one_lt_rpow one_lt_two hm)
    exact mul_pos hC (sub_pos.mpr h2m)
  have h_eq : ∫⁻ t in Ioi 0, ENNReal.ofReal (g t) * F t ∂volume =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (C * m * t ^ (m - 1) * Real.exp (-b * t ^ m)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    dsimp only [F]
    rw [expTail_apply_pos m C (half_pos ht_pos), ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← Real.exp_neg, ← ENNReal.ofReal_mul (by dsimp only [g]; positivity)]
    congr 1; dsimp only [g, b]
    rw [Real.div_rpow ht_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      mul_assoc (C * m * t ^ (m - 1)), ← Real.exp_add]
    congr 2; ring
  change ∫⁻ t in Ioi 0, (fun t ↦ ENNReal.ofReal (g t) * F t) t ∂volume < ⊤
  rw [h_eq]
  have h_int : IntegrableOn (fun t : ℝ ↦ C * m * t ^ (m - 1) * Real.exp (-b * t ^ m)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := m) (s := m - 1) (b := b)
      (by linarith) hm hb_pos).const_mul (C * m)) (fun _ _ ↦ by ring) measurableSet_Ioi
  have h_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ C * m * t ^ (m - 1) * Real.exp (-b * t ^ m) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn]
  exact ENNReal.ofReal_lt_top

/-- Concrete unbounded function on $(0, \infty)$ whose Lebesgue tail is bounded by `expTail m C`. -/
noncomputable def expTailWitness (m C x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then (-Real.log x / C) ^ (1 / m) else 0

/-- Infinite-measure non-degenerate witness for Example 4.1 on `(ℝ, volume.restrict (Ioi 0))`. -/
theorem example_4_1_infiniteMeasure_witness {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    InfiniteMeasureSpace (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ M : ℝ, ∃ x : ℝ, M < |expTailWitness m C x|) ∧
      MemOrlicz (fun u : ℝ≥0 ↦ ENNReal.ofReal (orliczOfTail (expTail m C) u))
        (expTailWitness m C) (volume.restrict (Ioi (0 : ℝ))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have h_inf : InfiniteMeasureSpace μ := by
    rw [infiniteMeasureSpace_iff]
    exact ⟨inferInstance, by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioi]⟩
  have h_meas_fn : Measurable (expTailWitness m C) :=
    Measurable.ite measurableSet_Ioo ((Real.measurable_log.neg.div_const C).pow_const (1 / m))
      measurable_const
  have h_tail : ∀ t > 0, tailMeasure μ (expTailWitness m C) t ≤ ENNReal.ofReal (expTail m C t) := by
    intro t ht; rw [tailMeasure_def]
    have h_sub : {x : ℝ | t < |expTailWitness m C x|} ∩ Ioi 0 ⊆
        Ioo 0 (Real.exp (-C * t ^ m)) := by
      rintro x ⟨hx_gt, hx_pos⟩
      simp only [mem_ofPred_eq, expTailWitness] at hx_gt
      by_cases hx1 : x < 1
      · have hx01 : 0 < x ∧ x < 1 := ⟨hx_pos, hx1⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx01 h] at hx_gt
        have harg_pos : 0 < -Real.log x / C := div_pos (neg_pos.mpr (Real.log_neg hx_pos hx1)) hC
        rw [abs_of_nonneg (Real.rpow_nonneg harg_pos.le _)] at hx_gt
        have hpow := (Real.rpow_lt_rpow_iff ht.le (Real.rpow_nonneg harg_pos.le _) hm).mpr hx_gt
        rw [← Real.rpow_mul harg_pos.le, one_div_mul_cancel hm.ne', Real.rpow_one,
          lt_div_iff₀ hC] at hpow
        exact ⟨hx_pos, (Real.log_lt_iff_lt_exp hx_pos).mp (by linarith)⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx1, abs_zero] at hx_gt
        exact absurd hx_gt ht.not_gt
    dsimp only [μ]
    have h_meas_abs : Measurable (fun x : ℝ ↦ |expTailWitness m C x|) :=
      continuous_abs.measurable.comp h_meas_fn
    rw [Measure.restrict_apply (measurableSet_lt measurable_const h_meas_abs)]
    refine (measure_mono h_sub).trans ?_
    rw [Real.volume_Ioo, sub_zero, expTail_apply_pos m C ht]
  have h_unbdd : ∀ M : ℝ, ∃ x : ℝ, M < |expTailWitness m C x| := fun M ↦ by
    set K : ℝ := max M 0 + 1; have hK_pos : 0 < K := by positivity
    have hx_lt : Real.exp (-C * K ^ m) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hC) (Real.rpow_pos_of_pos hK_pos m)
    refine ⟨Real.exp (-C * K ^ m), ?_⟩
    rw [expTailWitness, ite_eq_left_iff.mpr fun h ↦ absurd ⟨Real.exp_pos _, hx_lt⟩ h,
      Real.log_exp, neg_mul, neg_neg, mul_div_cancel_left₀ _ hC.ne',
      ← Real.rpow_mul hK_pos.le, mul_one_div_cancel hm.ne', Real.rpow_one, abs_of_pos hK_pos]
    linarith [le_max_left M 0]
  exact ⟨h_inf, h_unbdd, theorem_4_1_orlicz_membership (expTail_antitoneOn hm hC)
    (expTail_continuousOn m C) (fun t _ ↦ expTail_pos m C t) (expTail_tendsto_zero hm hC)
    (example_4_1_expTail_condition hm hC) h_meas_fn.aestronglyMeasurable h_tail⟩

end Example41

section Example42

/-- Tail profile $T^{(\theta)}(t) = |\ln t|^{1/\theta}\,\mathbf{1}_{(0,1)}(t)$ from Example 4.2. -/
noncomputable def logTail (θ t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then |Real.log t| ^ (1 / θ) else 0

lemma logTail_def (θ : ℝ) :
    logTail θ = fun t ↦ if 0 < t ∧ t < 1 then |Real.log t| ^ (1 / θ) else 0 := by rfl

@[simp]
lemma logTail_apply_Ioo (θ : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    logTail θ t = |Real.log t| ^ (1 / θ) := by
  rw [logTail_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht0, ht1⟩ h

@[simp]
lemma logTail_apply_ge_one (θ : ℝ) {t : ℝ} (ht : 1 ≤ t) : logTail θ t = 0 := by
  rw [logTail_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht.not_gt

lemma logTail_nonneg (θ t : ℝ) : 0 ≤ logTail θ t := by
  by_cases h : 0 < t ∧ t < 1
  · rw [logTail_apply_Ioo θ h.1 h.2]; exact Real.rpow_nonneg (abs_nonneg _) _
  · rw [logTail_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

lemma logTail_antitoneOn {θ : ℝ} (hθ : 0 < θ) : AntitoneOn (logTail θ) (Ioi 0) := by
  intro x hx y hy hxy
  rcases le_or_gt 1 y with hy1 | hy1
  · rw [logTail_apply_ge_one θ hy1]; exact logTail_nonneg θ x
  · have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
    rw [logTail_apply_Ioo θ hx hx1, logTail_apply_Ioo θ hy hy1,
      abs_of_neg (Real.log_neg hx hx1), abs_of_neg (Real.log_neg hy hy1)]
    exact Real.rpow_le_rpow (neg_nonneg.mpr (Real.log_neg hy hy1).le)
      (neg_le_neg (Real.log_le_log hx hxy)) (one_div_pos.mpr hθ).le

lemma logTail_continuousOn {θ : ℝ} (hθ : 0 < θ) : ContinuousOn (logTail θ) (Ioi 0) := by
  intro t ht
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hev : logTail θ =ᶠ[𝓝 t] fun x : ℝ ↦ |Real.log x| ^ (1 / θ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht, ht1⟩] with x hx
      exact logTail_apply_Ioo θ hx.1 hx.2
    exact (((Real.continuousAt_log ht.ne').abs.rpow_const
      (Or.inr (one_div_pos.mpr hθ).le)).congr hev.symm).continuousWithinAt
  · rw [ContinuousWithinAt, logTail_apply_ge_one θ le_rfl]
    have h_abs : Tendsto (fun x : ℝ ↦ |Real.log x| ^ (1 / θ)) (𝓝 1) (𝓝 0) := by
      have h1 :
          Tendsto (fun x : ℝ ↦ |Real.log x| ^ (1 / θ)) (𝓝 1) (𝓝 (|Real.log 1| ^ (1 / θ))) :=
        ((Real.continuousAt_log one_ne_zero).abs.rpow_const
          (Or.inr (one_div_pos.mpr hθ).le)).tendsto
      rwa [Real.log_one, abs_zero, Real.zero_rpow (one_div_pos.mpr hθ).ne'] at h1
    have h_le : ∀ᶠ x in 𝓝[Ioi 0] 1, logTail θ x ≤ |Real.log x| ^ (1 / θ) :=
      Eventually.of_forall fun x ↦ by
        by_cases hx : 0 < x ∧ x < 1
        · rw [logTail_apply_Ioo θ hx.1 hx.2]
        · rw [logTail_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hx]
          exact Real.rpow_nonneg (abs_nonneg _) _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h_abs.mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun x ↦ logTail_nonneg θ x) h_le
  · have hev : logTail θ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht1] with x hx; exact logTail_apply_ge_one θ hx.le
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

lemma logTail_continuousWithinAt {θ : ℝ} (hθ : 0 < θ) :
    ∀ t > 0, ContinuousWithinAt (logTail θ) (Ici t) t := fun t ht ↦
  (logTail_continuousOn hθ t ht).mono (Ici_subset_Ioi.mpr ht)

lemma logTail_tendsto_zero (θ : ℝ) : Tendsto (logTail θ) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun _ ht ↦ (logTail_apply_ge_one θ ht).symm⟩)

private lemma rpow_succ_sub_ge {α : ℝ} (hα : 0 < α) (n : ℕ) :
    α * min 1 ((2 : ℝ) ^ (α - 1)) * ((n : ℝ) + 1) ^ (α - 1) ≤
      ((n : ℝ) + 2) ^ α - ((n : ℝ) + 1) ^ α := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ α)
    (fun x ↦ α * x ^ (α - 1)) (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (by change x ≠ 0; linarith [(mem_Icc.mp hx).1]))
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
  have hslope_eq : ((n : ℝ) + 2) ^ α - ((n : ℝ) + 1) ^ α = α * ξ ^ (α - 1) := by
    rw [hslope]; field_simp; ring
  rw [hslope_eq]
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  rcases le_or_gt 1 α with hα1 | hα1
  · exact mul_le_mul (mul_le_of_le_one_right hα.le (min_le_left _ _))
      (Real.rpow_le_rpow (by positivity) hξ.1.le (sub_nonneg.mpr hα1))
      (Real.rpow_nonneg (by positivity) _) hα.le
  · have hpow : (2 : ℝ) ^ (α - 1) * ((n : ℝ) + 1) ^ (α - 1) ≤ ξ ^ (α - 1) := by
      rw [← Real.mul_rpow zero_le_two (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos hξ_pos (by linarith [hξ.2]) (sub_nonpos.mpr hα1.le)
    calc
      α * min 1 ((2 : ℝ) ^ (α - 1)) * ((n : ℝ) + 1) ^ (α - 1)
        ≤ α * (2 : ℝ) ^ (α - 1) * ((n : ℝ) + 1) ^ (α - 1) := by
          gcongr; exact min_le_right _ _
      _ = α * ((2 : ℝ) ^ (α - 1) * ((n : ℝ) + 1) ^ (α - 1)) := by ring
      _ ≤ α * ξ ^ (α - 1) := by gcongr

private lemma tsum_ofReal_one_div_nat_add_one :
    ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) = ⊤ := by
  by_contra hne
  let u : ℕ → ℝ≥0 := fun n ↦ (1 / ((n : ℝ) + 1)).toNNReal
  have hu : (∑' n : ℕ, (u n : ℝ≥0∞)) ≠ ⊤ := hne
  have hmax : ∀ n : ℕ, max ((n : ℝ) + 1)⁻¹ 0 = ((n : ℝ) + 1)⁻¹ := fun _ ↦
    max_eq_left (by positivity)
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
    simpa [u, hmax] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hu
  have hsum0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add, one_div] using hsum
  exact Real.not_summable_one_div_natCast hsum0

/-- Example 4.2: $T^{(\theta)}(t) = |\ln t|^{1/\theta}\,\mathbf{1}_{(0, 1)}(t)$ fails
`TailOrliczCondition` for every $\theta > 0$ and every scale $k > 0$. -/
theorem example_4_2_logTail_fails {θ : ℝ} (hθ : 0 < θ) :
    ¬ TailOrliczCondition (logTail θ) (logTail_antitoneOn hθ)
      (logTail_continuousWithinAt hθ) := by
  rintro ⟨k, hk_pos, hk_int⟩
  set ν : Measure ℝ :=
    tailStieltjesMeasure (logTail θ) (logTail_antitoneOn hθ) (logTail_continuousWithinAt hθ)
  have hν_Ioi : ∀ r > 0, ν (Ioi r) = ENNReal.ofReal (logTail θ r) := fun r hr ↦
    tailStieltjesMeasure_Ioi (logTail_antitoneOn hθ) (logTail_continuousWithinAt hθ)
      (fun t _ ↦ logTail_nonneg θ t) (logTail_tendsto_zero θ) hr
  rcases lt_or_ge k 1 with hk1 | hk1
  · have h_eq : ν (Ioc k 1) = ENNReal.ofReal (logTail θ k) := by
      rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hk1.le) nullMeasurableSet_Ioi
        (by rw [hν_Ioi 1 zero_lt_one]; exact ENNReal.ofReal_ne_top),
        hν_Ioi k hk_pos, hν_Ioi 1 zero_lt_one, logTail_apply_ge_one θ le_rfl, ENNReal.ofReal_zero,
        tsub_zero]
    have hν_pos : ν (Ioc k 1) ≠ 0 := by
      rw [h_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le, logTail_apply_Ioo θ hk_pos hk1]
      exact Real.rpow_pos_of_pos (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hk_pos hk1.ne)) _
    have h_top : ∫⁻ t in Ioc k 1, (ENNReal.ofReal (logTail θ (t / k)))⁻¹ ∂ν = ⊤ := by
      have h_on : EqOn (fun t ↦ (ENNReal.ofReal (logTail θ (t / k)))⁻¹) (fun _ ↦ ⊤)
          (Ioc k 1) := fun t ht ↦ by
        simp [logTail_apply_ge_one θ ((one_le_div hk_pos).mpr ht.1.le)]
      rw [setLIntegral_congr_fun measurableSet_Ioc h_on, setLIntegral_const, ENNReal.top_mul hν_pos]
    have h_le : ∫⁻ t in Ioc k 1, (ENNReal.ofReal (logTail θ (t / k)))⁻¹ ∂ν ≤
        ∫⁻ t in Ioi 0, (ENNReal.ofReal (logTail θ (t / k)))⁻¹ ∂ν :=
      lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioi_self.trans
        (Ioi_subset_Ioi hk_pos.le)) le_rfl) le_rfl
    rw [h_top] at h_le; exact hk_int.ne (top_le_iff.mp h_le)
  · set α : ℝ := 1 / θ; have hα_pos : 0 < α := one_div_pos.mpr hθ
    let I : ℕ → Set ℝ := fun n ↦ Ioc (Real.exp (-((n : ℝ) + 2))) (Real.exp (-((n : ℝ) + 1)))
    have hI_meas : ∀ n : ℕ, MeasurableSet (I n) := fun _ ↦ measurableSet_Ioc
    have hI_disj : Pairwise fun m n ↦ Disjoint (I m) (I n) := by
      have hlt : ∀ {p q : ℕ}, p < q → Disjoint (I p) (I q) := fun {p q} hpq ↦ by
        rw [Set.disjoint_left]; intro x hx1 hx2
        have hle_nat : (p : ℝ) + 2 ≤ (q : ℝ) + 1 := by exact_mod_cast (by omega : p + 2 ≤ q + 1)
        linarith [hx1.1, hx2.2, Real.exp_le_exp.mpr (neg_le_neg hle_nat)]
      intro m n hmn; exact (lt_or_gt_of_ne hmn).elim (fun h ↦ hlt h) (fun h ↦ (hlt h).symm)
    let c₁ : ℝ := α * min 1 ((2 : ℝ) ^ (α - 1))
    let c₂ : ℝ := (Real.log k + 2) ^ (-α)
    have hk_log : 0 ≤ Real.log k := Real.log_nonneg hk1
    have hc₁_pos : 0 < c₁ := by positivity
    have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (by linarith) _
    have h_term : ∀ n : ℕ, ENNReal.ofReal (c₁ * c₂) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤
        ∫⁻ t in I n, (ENNReal.ofReal (logTail θ (t / k)))⁻¹ ∂ν := fun n ↦ by
      set a : ℝ := Real.exp (-((n : ℝ) + 2)); set b : ℝ := Real.exp (-((n : ℝ) + 1))
      have ha_pos : 0 < a := Real.exp_pos _; have hb_pos : 0 < b := Real.exp_pos _
      have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
      have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hb_lt1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hν_In : ν (I n) = ENNReal.ofReal (((n : ℝ) + 2) ^ α - ((n : ℝ) + 1) ^ α) := by
        change ν (Ioc a b) = _
        rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hab) nullMeasurableSet_Ioi
          (by rw [hν_Ioi b hb_pos]; exact ENNReal.ofReal_ne_top),
          hν_Ioi a ha_pos, hν_Ioi b hb_pos,
          logTail_apply_Ioo θ ha_pos ha_lt1, logTail_apply_Ioo θ hb_pos hb_lt1,
          show |Real.log a| = (n : ℝ) + 2 by dsimp only [a]; rw [Real.log_exp, abs_neg,
            abs_of_pos (by positivity)],
          show |Real.log b| = (n : ℝ) + 1 by dsimp only [b]; rw [Real.log_exp, abs_neg,
            abs_of_pos (by positivity)],
          ENNReal.ofReal_sub _ (Real.rpow_nonneg (by positivity) _)]
      have h_int_lb : ∀ t ∈ I n,
          ENNReal.ofReal (c₂ * ((n : ℝ) + 1) ^ (-α)) ≤ (ENNReal.ofReal (logTail θ (t / k)))⁻¹ := by
        intro t ht
        have ht_pos : 0 < t := lt_trans ha_pos ht.1
        have htk_pos : 0 < t / k := div_pos ht_pos hk_pos
        have htk_lt1 : t / k < 1 :=
          (div_lt_one hk_pos).mpr (lt_of_lt_of_le (lt_of_le_of_lt ht.2 hb_lt1) hk1)
        have hlog_neg : Real.log (t / k) < 0 := Real.log_neg htk_pos htk_lt1
        have hlog_t : -((n : ℝ) + 2) < Real.log t := (Real.lt_log_iff_exp_lt ht_pos).mpr ht.1
        have habs_le : |Real.log (t / k)| ≤ (Real.log k + 2) * ((n : ℝ) + 1) := by
          rw [abs_of_neg hlog_neg, Real.log_div ht_pos.ne' hk_pos.ne']; nlinarith
        have hlt_pos_val : 0 < logTail θ (t / k) := by
          rw [logTail_apply_Ioo θ htk_pos htk_lt1]
          exact Real.rpow_pos_of_pos (abs_pos.mpr hlog_neg.ne) _
        have hval_le : logTail θ (t / k) ≤ ((Real.log k + 2) * ((n : ℝ) + 1)) ^ α := by
          rw [logTail_apply_Ioo θ htk_pos htk_lt1]
          exact Real.rpow_le_rpow (abs_nonneg _) habs_le hα_pos.le
        rw [← ENNReal.ofReal_inv_of_pos hlt_pos_val]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (inv_anti₀ hlt_pos_val hval_le))
        rw [Real.mul_rpow (by linarith) (by positivity), mul_inv,
          ← Real.rpow_neg (by linarith), ← Real.rpow_neg (by positivity)]
      calc
        ENNReal.ofReal (c₁ * c₂) * ENNReal.ofReal (1 / ((n : ℝ) + 1))
          = ENNReal.ofReal (c₂ * ((n : ℝ) + 1) ^ (-α)) *
              ENNReal.ofReal (c₁ * ((n : ℝ) + 1) ^ (α - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            calc
              c₁ * c₂ * (1 / ((n : ℝ) + 1))
                = c₁ * c₂ * ((n : ℝ) + 1) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
              _ = c₁ * c₂ * (((n : ℝ) + 1) ^ (-α) * ((n : ℝ) + 1) ^ (α - 1)) := by
                  rw [← Real.rpow_add hn1]; congr 2; ring
              _ = c₂ * ((n : ℝ) + 1) ^ (-α) * (c₁ * ((n : ℝ) + 1) ^ (α - 1)) := by ring
        _ ≤ ENNReal.ofReal (c₂ * ((n : ℝ) + 1) ^ (-α)) * ν (I n) := by
            rw [hν_In]; gcongr; exact rpow_succ_sub_ge hα_pos n
        _ = ∫⁻ _ in I n, ENNReal.ofReal (c₂ * ((n : ℝ) + 1) ^ (-α)) ∂ν := by rw [setLIntegral_const]
        _ ≤ ∫⁻ t in I n, (ENNReal.ofReal (logTail θ (t / k)))⁻¹ ∂ν :=
            setLIntegral_mono' (hI_meas n) h_int_lb
    have h_sum_eq_top : ∑' n : ℕ, ∫⁻ t in I n, (ENNReal.ofReal (logTail θ (t / k)))⁻¹ ∂ν = ⊤ := by
      rw [← top_le_iff]
      calc
        (⊤ : ℝ≥0∞) = ENNReal.ofReal (c₁ * c₂) * ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          rw [tsum_ofReal_one_div_nat_add_one,
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hc₁_pos hc₂_pos)).ne']
        _ = ∑' n : ℕ, ENNReal.ofReal (c₁ * c₂) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
          ENNReal.tsum_mul_left.symm
        _ ≤ ∑' n : ℕ, ∫⁻ t in I n, (ENNReal.ofReal (logTail θ (t / k)))⁻¹ ∂ν :=
          tsum_le_tsum h_term
    have h_le : ∫⁻ t in ⋃ n : ℕ, I n, (ENNReal.ofReal (logTail θ (t / k)))⁻¹ ∂ν ≤
        ∫⁻ t in Ioi 0, (ENNReal.ofReal (logTail θ (t / k)))⁻¹ ∂ν :=
      lintegral_mono' (Measure.restrict_mono (iUnion_subset fun n ↦
        Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Real.exp_pos _).le)) le_rfl) le_rfl
    rw [lintegral_iUnion hI_meas hI_disj, h_sum_eq_top] at h_le
    exact hk_int.ne (top_le_iff.mp h_le)

end Example42

end Papers.arxiv_2110_02761
