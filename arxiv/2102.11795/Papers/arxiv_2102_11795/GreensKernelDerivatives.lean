module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schr\"odinger evolution of superoscillations
   and supershifts", arXiv:2102.11795, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.ElementaryPotentials
public import Papers.arxiv_2102_11795.GreensEvolution
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Joint Measurability and Product-Rule Bounds for Rotated Green's Function Derivatives

This module establishes the measure-theoretic and differential-calculus foundations for Step 2 of
Theorem 3.4 (`satz_Greensfunction`, `main.tex:535-575`):

* Joint Borel measurability of `greenExt`, `greenDt`, `greenDx`, and `greenDxx` along the rotated
  contour $z = y e^{i\alpha}$.
* Measurability of the `HasDerivAt` locus for separately continuous functions
  (`measurableSet_hasDerivAt_fst`).
* Product-rule formulas and Gaussian-exponential norm bounds for $\partial_t G$, $\partial_x G$, and
  $\partial_x^2 G$ along $y e^{i\alpha}$ (`main.tex:544-553`).
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Auxiliary Measurability, Gaussian Integrability, and AC Calculus Lemmas -/

/-- Integrability of `exp(-p y^2 + q |y|)` on `ℝ` for `p > 0`. -/
lemma integrable_exp_quad_lin_abs {p : ℝ} (hp : 0 < p) (q : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-p * y ^ 2 + q * |y|)) := by
  have hint := integrable_exp_neg_mul_sq hp
  have hshift_pos := (hint.comp_sub_right (q / (2 * p))).const_mul (Real.exp (q ^ 2 / (4 * p)))
  have hshift_neg := (hint.comp_sub_right (-q / (2 * p))).const_mul (Real.exp (q ^ 2 / (4 * p)))
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine hshift_neg.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Iic
    dsimp only [Function.comp_def]
    rw [abs_of_nonpos hy, ← Real.exp_add]
    congr 1; field_simp [hp.ne']; ring
  · refine hshift_pos.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only [Function.comp_def]
    rw [abs_of_nonneg hy.le, ← Real.exp_add]
    congr 1; field_simp [hp.ne']; ring

/-- Real part of `i a (y e^{iα} - x)^2`. -/
lemma re_I_mul_ray_sub_real_sq_kernel (a x α y : ℝ) :
    (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ)) - (x : ℂ)) ^ 2).re =
      -a * Real.sin (2 * α) * y ^ 2 + 2 * a * x * Real.sin α * y := by
  rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [sq, mul_re, sub_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_im, sub_im, add_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
  rw [Real.sin_two_mul]
  ring

/-- Joint Borel measurability of `(t, b) ↦ if t ∈ I then f t b else 0` when `I ⊆ ℝ` is open,
`b ↦ f t b` is measurable for each `t ∈ I`, and `t ↦ f t b` is continuous on `I` for each `b`. -/
private lemma measurable_of_separately_continuousOn {β : Type*} [MeasurableSpace β]
    {I : Set ℝ} (hI : IsOpen I) {f : ℝ → β → ℂ}
    (hf_meas : ∀ t ∈ I, Measurable (f t))
    (hf_cont : ∀ b : β, ContinuousOn (fun t => f t b) I) :
    Measurable ((I ×ˢ (univ : Set β)).indicator fun p : ℝ × β => f p.1 p.2) := by
  classical
  let q : ℕ → ℤ → ℝ := fun n k => (k : ℝ) / (2 : ℝ) ^ n
  let idx : ℕ → ℝ → ℤ := fun n t => Int.floor (t * (2 : ℝ) ^ n)
  let F : ℕ → ℝ × β → ℂ := fun n p =>
    if p.1 ∈ I ∧ q n (idx n p.1) ∈ I then f (q n (idx n p.1)) p.2 else 0
  have hF_meas : ∀ n : ℕ, Measurable (F n) := by
    intro n S hS
    let g : ℤ → β → ℂ := fun k b => if q n k ∈ I then f (q n k) b else 0
    have hg_meas : ∀ k : ℤ, Measurable (g k) := by
      intro k
      by_cases hk : q n k ∈ I
      · simp [g, hk, hf_meas (q n k) hk]
      · simp [g, hk, measurable_const]
    have hpre : F n ⁻¹' S =
        ((Iᶜ ×ˢ univ) ∩ ((fun _ : ℝ × β => (0 : ℂ)) ⁻¹' S)) ∪
          ⋃ k : ℤ, (I ∩ Ico (q n k) (q n (k + 1))) ×ˢ (g k ⁻¹' S) := by
      ext ⟨t, b⟩
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_prod, mem_compl_iff, mem_univ,
        and_true, mem_iUnion, mem_Ico]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      by_cases ht : t ∈ I
      · constructor
        · intro hmem
          right
          refine ⟨idx n t, ⟨ht, ?_, ?_⟩, ?_⟩
          · dsimp only [q, idx]
            exact (div_le_iff₀ hpow_pos).mpr (Int.floor_le _)
          · dsimp only [q, idx]
            rw [Int.cast_add, Int.cast_one, lt_div_iff₀ hpow_pos]
            exact Int.lt_floor_add_one _
          · dsimp only [F, g] at hmem ⊢
            by_cases hq : q n (idx n t) ∈ I
            · simpa [ht, hq] using hmem
            · simpa [ht, hq] using hmem
        · rintro (⟨htc, _⟩ | ⟨k, ⟨_, hlo, hhi⟩, hgk⟩)
          · exact False.elim (htc ht)
          · have hk_eq : idx n t = k := by
              dsimp only [idx]
              rw [Int.floor_eq_iff]
              dsimp only [q] at hlo hhi
              rw [Int.cast_add, Int.cast_one] at hhi
              exact ⟨(div_le_iff₀ hpow_pos).mp hlo, (lt_div_iff₀ hpow_pos).mp hhi⟩
            dsimp only [F]
            rw [hk_eq]
            dsimp only [g] at hgk
            by_cases hq : q n k ∈ I
            · simpa [ht, hq] using hgk
            · simpa [ht, hq] using hgk
      · simp [F, ht]
    rw [hpre]
    refine MeasurableSet.union
      ((hI.measurableSet.compl.prod MeasurableSet.univ).inter (measurable_const hS)) ?_
    exact MeasurableSet.iUnion fun k =>
      (hI.measurableSet.inter measurableSet_Ico).prod (hg_meas k hS)
  refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun ⟨t, b⟩ => ?_)
  by_cases ht : t ∈ I
  · have hq_lim : Tendsto (fun n : ℕ => q n (idx n t)) atTop (𝓝 t) := by
      have hhalf : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hhalf
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlo : q n (idx n t) ≤ t := by
        dsimp only [q, idx]
        exact (div_le_iff₀ hpow_pos).mpr (Int.floor_le _)
      have hhi : t - 1 / (2 : ℝ) ^ n < q n (idx n t) := by
        dsimp only [q, idx]
        rw [sub_div' hpow_pos.ne', div_lt_div_iff_of_pos_right hpow_pos]
        linarith [Int.lt_floor_add_one (t * (2 : ℝ) ^ n)]
      rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub, one_div_pow]
      linarith
    have hq_mem : ∀ᶠ n : ℕ in atTop, q n (idx n t) ∈ I := hq_lim (hI.mem_nhds ht)
    have hq_nhds : Tendsto (fun n : ℕ => q n (idx n t)) atTop (𝓝[I] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hq_lim, hq_mem⟩
    have hf_lim : Tendsto (fun n : ℕ => f (q n (idx n t)) b) atTop (𝓝 (f t b)) :=
      (hf_cont b t ht).tendsto.comp hq_nhds
    simp only [indicator_of_mem (mk_mem_prod ht (mem_univ b))]
    refine hf_lim.congr' ?_
    filter_upwards [hq_mem] with n hn
    simp [F, ht, hn]
  · simp [F, ht]

/-- Given `hf : IsAbsContOn f I` on an open convex set `I ⊆ ℝ`, the witnessing density `g`
simultaneously satisfies the fundamental theorem of calculus on `I` and `HasDerivAt f (g x) x`
almost everywhere on `I`. -/
lemma IsAbsContOn.exists_density_ae_hasDerivAt {f : ℝ → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (_hconv : Convex ℝ I) (hf : IsAbsContOn f I) :
    ∃ g : ℝ → ℂ, LocallyIntegrableOn g I ∧
      (∀ x ∈ I, ∀ y ∈ I, f y - f x = ∫ s in x..y, g s) ∧
      ∀ᵐ x ∂(volume.restrict I), HasDerivAt f (g x) x := by
  obtain ⟨g, hg, hftc⟩ := hf
  refine ⟨g, hg, hftc, ?_⟩
  let Q : Type := {p : ℚ × ℚ // Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ I}
  have hcov : I = ⋃ p : Q, Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · intro hx
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI x hx
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show x - r < x by linarith)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show x < x + r by linarith)
      have hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ I := by
        intro y hy
        apply hr_sub
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨⟨(q₁, q₂), hsub⟩, hq₁_hi, hq₂_lo⟩
    · rintro ⟨p, hx1, hx2⟩
      exact p.2 ⟨hx1.le, hx2.le⟩
  rw [hcov, ae_restrict_iUnion_iff]
  intro p
  by_cases hp_le : (p.1.1 : ℝ) ≤ (p.1.2 : ℝ)
  · have ha_mem : (p.1.1 : ℝ) ∈ I := p.2 (left_mem_Icc.mpr hp_le)
    have hint : IntervalIntegrable g volume (p.1.1 : ℝ) (p.1.2 : ℝ) := by
      have hi : IntegrableOn g (Icc (p.1.1 : ℝ) (p.1.2 : ℝ)) volume :=
        (hg.mono_set p.2).integrableOn_isCompact isCompact_Icc
      rw [← uIcc_of_le hp_le] at hi
      exact hi.intervalIntegrable
    have hae := hint.ae_hasDerivAt_integral
    rw [uIcc_of_le hp_le] at hae
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with y hy hy_mem
    have hd := hy ⟨hy_mem.1.le, hy_mem.2.le⟩ (p.1.1 : ℝ) ⟨le_rfl, hp_le⟩
    have hd' : HasDerivAt (fun t => f (p.1.1 : ℝ) + ∫ s in (p.1.1 : ℝ)..t, g s) (g y) y :=
      hd.const_add (f (p.1.1 : ℝ))
    have hev : (fun t => f (p.1.1 : ℝ) + ∫ s in (p.1.1 : ℝ)..t, g s) =ᶠ[𝓝 y] f := by
      filter_upwards [hI.mem_nhds (p.2 ⟨hy_mem.1.le, hy_mem.2.le⟩)] with t ht
      rw [← hftc (p.1.1 : ℝ) ha_mem t ht]; ring
    exact hd'.congr_of_eventuallyEq hev.symm
  · have hemp : Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) = ∅ := Ioo_eq_empty (by linarith)
    rw [hemp]
    simp

/-- If `f` and `deriv f` both belong to `AC(ℝ)`, then `f` is everywhere continuously differentiable
with `HasDerivAt f (deriv f x) x` for all `x : ℝ`. -/
private lemma hasDerivAt_of_isAbsContOn_univ_deriv {f : ℝ → ℂ}
    (hf : IsAbsContOn f univ) (hdf : IsAbsContOn (deriv f) univ) (x : ℝ) :
    HasDerivAt f (deriv f x) x := by
  obtain ⟨g, _, hftc, hae⟩ := hf.exists_density_ae_hasDerivAt isOpen_univ convex_univ
  rw [Measure.restrict_univ] at hae
  have hg_eq : g =ᵐ[volume] deriv f := by
    filter_upwards [hae] with y hy using hy.deriv.symm
  have hdf_cont : Continuous (deriv f) :=
    continuousOn_univ.mp (hdf.continuousOn convex_univ)
  have hfn : f = fun u : ℝ => f 0 + ∫ s in (0 : ℝ)..u, deriv f s := by
    ext u
    have hcongr : (∫ s in (0 : ℝ)..u, g s) = ∫ s in (0 : ℝ)..u, deriv f s :=
      intervalIntegral.integral_congr_ae (hg_eq.mono fun _ h _ => h)
    rw [← hcongr, ← hftc 0 (mem_univ 0) u (mem_univ u)]
    ring
  have hd : HasDerivAt (fun u : ℝ => f 0 + ∫ s in (0 : ℝ)..u, deriv f s) (deriv f x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hdf_cont.intervalIntegrable 0 x)
      hdf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hdf_cont.continuousAt).const_add (f 0)
  rwa [← hfn] at hd

/-- Measurability of the set of points `(t, x) ∈ I ×ˢ univ` where `s ↦ φ s x` has derivative
`g t x` at `t`, provided `s ↦ φ s x` is continuous on the open set `I`. -/
lemma measurableSet_hasDerivAt_fst {I : Set ℝ} (hI : IsOpen I)
    {φ g : ℝ → ℝ → ℂ}
    (hφ_cont : ∀ x : ℝ, ContinuousOn (fun s => φ s x) I)
    (hφ_meas : Measurable ((I ×ˢ (univ : Set ℝ)).indicator fun p : ℝ × ℝ => φ p.1 p.2))
    (hg_meas : Measurable (Function.uncurry g)) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ I ∧ HasDerivAt (fun s => φ s p.2) (g p.1 p.2) p.1} := by
  classical
  let Q : Type := {q : ℚ × ℚ // (q.1 : ℝ) < (q.2 : ℝ) ∧ Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ I}
  have hcov : I = ⋃ q : Q, Ioo (q.1.1 : ℝ) (q.1.2 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · intro ht
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI t ht
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show t - r < t by linarith)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show t < t + r by linarith)
      have hsub : Ioo (q₁ : ℝ) (q₂ : ℝ) ⊆ I := by
        intro s hs
        apply hr_sub
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ⟨⟨(q₁, q₂), hq₁_hi.trans hq₂_lo, hsub⟩, hq₁_hi, hq₂_lo⟩
    · rintro ⟨q, ht1, ht2⟩
      exact q.2.2 ⟨ht1, ht2⟩
  let φe : ℝ × ℝ → ℂ := (I ×ˢ (univ : Set ℝ)).indicator fun p => φ p.1 p.2
  have heq : {p : ℝ × ℝ | p.1 ∈ I ∧ HasDerivAt (fun s => φ s p.2) (g p.1 p.2) p.1} =
      ⋃ box : Q, ((Ioo (box.1.1 : ℝ) (box.1.2 : ℝ) ×ˢ univ) ∩
        ⋂ m : ℕ, ⋃ n : ℕ,
          {p : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ min (p.1 - (box.1.1 : ℝ)) ((box.1.2 : ℝ) - p.1)} ∩
          ⋂ r : ℚ, {p : ℝ × ℝ | |(r : ℝ) - p.1| < 1 / ((n : ℝ) + 1)}ᶜ ∪
            {p : ℝ × ℝ |
              ‖φe (r, p.2) - φe p - ((r : ℝ) - p.1) • g p.1 p.2‖ ≤
                (1 / ((m : ℝ) + 1)) * |(r : ℝ) - p.1|}) := by
    ext ⟨t, x⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_prod, mem_Ioo, mem_univ, and_true,
      mem_iInter, mem_union, mem_compl_iff, not_lt]
    constructor
    · rintro ⟨htI, hder⟩
      have ht_u := htI
      rw [hcov, mem_iUnion] at ht_u
      obtain ⟨box, hlo, hhi⟩ := ht_u
      refine ⟨box, ⟨hlo, hhi⟩, fun m => ?_⟩
      have hlo_o := (hasDerivAt_iff_isLittleO.mp hder)
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hlo_o.bound hm_pos)
      let d_max : ℝ := min δ (min (t - (box.1.1 : ℝ)) ((box.1.2 : ℝ) - t))
      have hd_pos : 0 < d_max := by
        dsimp only [d_max]
        exact lt_min hδ_pos (lt_min (by linarith) (by linarith))
      obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hd_pos
      refine ⟨n, le_trans hn_lt.le (min_le_right _ _), fun r => ?_⟩
      by_cases hr : |(r : ℝ) - t| < 1 / ((n : ℝ) + 1)
      · right
        have hr_δ : dist (r : ℝ) t < δ := by
          rw [Real.dist_eq]
          exact lt_of_lt_of_le (hr.trans hn_lt) (min_le_left _ _)
        have hr_box : (r : ℝ) ∈ Ioo (box.1.1 : ℝ) (box.1.2 : ℝ) := by
          have h1 : |(r : ℝ) - t| < min (t - (box.1.1 : ℝ)) ((box.1.2 : ℝ) - t) :=
            lt_of_lt_of_le (hr.trans hn_lt) (min_le_right _ _)
          rw [abs_lt] at h1
          exact ⟨by linarith [lt_of_lt_of_le h1.2 (min_le_left _ _),
            lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h1.1],
            by linarith [lt_of_lt_of_le h1.2 (min_le_right _ _)]⟩
        have hrI : (r : ℝ) ∈ I := box.2.2 hr_box
        have hφ_r : φe (r, x) = φ r x := by simp [φe, hrI]
        have hφ_t : φe (t, x) = φ t x := by simp [φe, htI]
        rw [hφ_r, hφ_t]
        have hδ_r := hδ hr_δ
        rwa [Real.norm_eq_abs] at hδ_r
      · exact Or.inl (not_lt.mp hr)
    · rintro ⟨box, ⟨hlo, hhi⟩, hcond⟩
      have htI : t ∈ I := box.2.2 ⟨hlo, hhi⟩
      refine ⟨htI, hasDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)⟩
      obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hc
      obtain ⟨n, hn_min, hr_all⟩ := hcond m
      rw [Metric.eventually_nhds_iff]
      refine ⟨1 / ((n : ℝ) + 1), by positivity, fun s hs => ?_⟩
      rw [Real.dist_eq] at hs
      have hs_box : s ∈ Ioo (box.1.1 : ℝ) (box.1.2 : ℝ) := by
        have h1 := lt_of_lt_of_le hs hn_min
        rw [abs_lt] at h1
        exact ⟨by linarith [min_le_left (t - (box.1.1 : ℝ)) ((box.1.2 : ℝ) - t)],
          by linarith [min_le_right (t - (box.1.1 : ℝ)) ((box.1.2 : ℝ) - t)]⟩
      have hs_le : ‖φ s x - φ t x - (s - t) • g t x‖ ≤ (1 / ((m : ℝ) + 1)) * |s - t| := by
        by_contra hlt
        push Not at hlt
        let lhs : ℝ → ℝ := fun w => ‖φ w x - φ t x - (w - t) • g t x‖
        let rhs : ℝ → ℝ := fun w => (1 / ((m : ℝ) + 1)) * |w - t|
        let U : Set ℝ := Metric.ball t (1 / ((n : ℝ) + 1))
        have hU_sub : U ⊆ I := by
          intro w hw
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have hw1 := lt_of_lt_of_le hw hn_min
          rw [abs_lt] at hw1
          exact box.2.2 ⟨by linarith [min_le_left (t - (box.1.1 : ℝ)) ((box.1.2 : ℝ) - t)],
            by linarith [min_le_right (t - (box.1.1 : ℝ)) ((box.1.2 : ℝ) - t)]⟩
        have hlhs_c : ContinuousOn lhs U :=
          (((hφ_cont x).mono hU_sub).sub continuousOn_const |>.sub
            ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)).norm
        have hrhs_c : ContinuousOn rhs U :=
          continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs
        have hsU : s ∈ U := by rwa [Metric.mem_ball, Real.dist_eq]
        have hdiff_pos : 0 < lhs s - rhs s := sub_pos.mpr hlt
        have hcont_at : ContinuousAt (fun w => lhs w - rhs w) s :=
          (hlhs_c.sub hrhs_c).continuousAt (Metric.isOpen_ball.mem_nhds hsU)
        obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp
          (hcont_at.tendsto (Ioi_mem_nhds hdiff_pos))
        obtain ⟨η', hη'_pos, hη'_ball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball s hsU
        let rad : ℝ := min η η'
        have hrad_pos : 0 < rad := lt_min hη_pos hη'_pos
        obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show s - rad < s + rad by linarith)
        have hr_dist_s : dist (r : ℝ) s < rad := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        have hrU : (r : ℝ) ∈ U := hη'_ball (lt_of_lt_of_le hr_dist_s (min_le_right _ _))
        have hr_gt : 0 < lhs r - rhs r := hη (lt_of_lt_of_le hr_dist_s (min_le_left _ _))
        have hr_lt_n : |(r : ℝ) - t| < 1 / ((n : ℝ) + 1) := by
          simpa [U, Metric.mem_ball, Real.dist_eq] using hrU
        have hrI : (r : ℝ) ∈ I := hU_sub hrU
        rcases hr_all r with hr_ge | hr_le
        · linarith
        · have hφ_r : φe (r, x) = φ r x := by simp [φe, hrI]
          have hφ_t : φe (t, x) = φ t x := by simp [φe, htI]
          rw [hφ_r, hφ_t] at hr_le
          have hr_le' : lhs r ≤ rhs r := hr_le
          linarith
      rw [Real.norm_eq_abs]
      exact hs_le.trans (mul_le_mul_of_nonneg_right hm_lt.le (abs_nonneg _))
  rw [heq]
  refine MeasurableSet.iUnion fun box =>
    (measurableSet_Ioo.prod MeasurableSet.univ).inter (MeasurableSet.iInter fun m =>
      MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ (MeasurableSet.iInter fun r => ?_))
  · exact measurableSet_le measurable_const
      ((measurable_fst.sub measurable_const).min (measurable_const.sub measurable_fst))
  · refine MeasurableSet.union ?_ ?_
    · have hsub_abs : Measurable (fun p : ℝ × ℝ => |(r : ℝ) - p.1|) :=
        continuous_abs.measurable.comp (measurable_const.sub measurable_fst)
      exact (measurableSet_lt hsub_abs measurable_const).compl
    · have hm1 : Measurable (fun p : ℝ × ℝ =>
          ‖φe (r, p.2) - φe p - ((r : ℝ) - p.1) • g p.1 p.2‖) :=
        (((hφ_meas.comp (measurable_const.prodMk measurable_snd)).sub hφ_meas).sub
          ((measurable_const.sub measurable_fst).smul hg_meas)).norm
      have hm2 : Measurable (fun p : ℝ × ℝ => (1 / ((m : ℝ) + 1)) * |(r : ℝ) - p.1|) :=
        measurable_const.mul (continuous_abs.measurable.comp (measurable_const.sub measurable_fst))
      exact measurableSet_le hm1 hm2

/-- Forward difference-quotient time step `h_T t k` staying inside `timeInterval T`. -/
@[expose] noncomputable def timeStep (T : EReal) (t : ℝ) (k : ℕ) : ℝ :=
  ({⊤} : Set EReal).indicator (fun _ => 1 / ((k : ℝ) + 1)) T +
    ({⊤}ᶜ : Set EReal).indicator (fun _ => ((T.toReal - t) / 2) / ((k : ℝ) + 1)) T

private lemma continuous_timeStep (T : EReal) (k : ℕ) : Continuous (fun t => timeStep T t k) := by
  by_cases hT : T = ⊤
  · simp only [timeStep, hT, mem_singleton_iff, indicator_of_mem, mem_compl_iff,
      not_true_eq_false, not_false_eq_true, indicator_of_notMem, add_zero]
    exact continuous_const
  · simp only [timeStep, mem_singleton_iff, hT, not_false_eq_true, indicator_of_notMem,
      mem_compl_iff, indicator_of_mem, zero_add]
    fun_prop

private lemma timeStep_spec {T : EReal} {t : ℝ} (ht : t ∈ timeInterval T) :
    (∀ k : ℕ, 0 < timeStep T t k) ∧
    (∀ k : ℕ, t + timeStep T t k ∈ timeInterval T) ∧
    Tendsto (fun k : ℕ => timeStep T t k) atTop (𝓝 0) := by
  have hinv_lim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  cases T using EReal.rec with
  | bot => exact False.elim (not_lt_of_ge bot_le (ht.1.trans ht.2))
  | coe r =>
    rw [timeInterval_eq_Ioo] at ht
    have hstep_eq : ∀ k : ℕ, timeStep (r : EReal) t k = ((r - t) / 2) / ((k : ℝ) + 1) := by
      intro k
      simp [timeStep, EReal.coe_ne_top]
    simp_rw [hstep_eq]
    have hdiff : 0 < (r - t) / 2 := by linarith [ht.2]
    refine ⟨fun k => by positivity, fun k => ?_, ?_⟩
    · rw [timeInterval_eq_Ioo]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep_pos : 0 < (r - t) / 2 / ((k : ℝ) + 1) := by positivity
      have hstep_le : (r - t) / 2 / ((k : ℝ) + 1) ≤ (r - t) / 2 :=
        div_le_self hdiff.le hk1
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have heq : (fun k : ℕ => (r - t) / 2 / ((k : ℝ) + 1)) =
          fun k : ℕ => ((r - t) / 2) * (1 / ((k : ℝ) + 1)) := by
        ext k; ring
      rw [heq]
      simpa using hinv_lim.const_mul ((r - t) / 2)
  | top =>
    rw [timeInterval_eq_Ioi, mem_Ioi] at ht
    have hstep_eq : ∀ k : ℕ, timeStep ⊤ t k = 1 / ((k : ℝ) + 1) := by intro k; simp [timeStep]
    simp_rw [hstep_eq]
    refine ⟨fun k => by positivity, fun k => ?_, hinv_lim⟩
    rw [timeInterval_eq_Ioi, mem_Ioi]
    have hstep_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

private lemma limUnder_forward_diff_eq_of_hasDerivAt {φ : ℝ → ℂ} {d : ℂ} {x₀ : ℝ}
    (hd : HasDerivAt φ d x₀) {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k)
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    limUnder atTop (fun k : ℕ => (h k)⁻¹ • (φ (x₀ + h k) - φ x₀)) = d := by
  have hh_gt : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh_lim, Filter.Eventually.of_forall hh_pos⟩
  exact (hd.tendsto_slope_zero_right.comp hh_gt).limUnder_eq

/-! ### Joint Measurability and Derivative Formulas Along the Rotated Contour -/

section RotatedKernelDerivatives

/-- Zero-extended Green's kernel along the rotated ray `y e^{iα}`. -/
@[expose] noncomputable def greenExt (T : EReal) (G : ℝ → ℝ → ℂ → ℂ) (α : ℝ)
    (p : ℝ × (ℝ × ℝ)) : ℂ :=
  (timeInterval T ×ˢ (univ : Set (ℝ × ℝ))).indicator
    (fun q => G q.1 q.2.1 ((q.2.2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) p

/-- Measurable forward-difference time derivative of `greenExt`. -/
@[expose] noncomputable def greenDt (T : EReal) (G : ℝ → ℝ → ℂ → ℂ) (α : ℝ)
    (p : ℝ × (ℝ × ℝ)) : ℂ :=
  limUnder atTop fun k : ℕ =>
    (timeStep T p.1 k)⁻¹ •
      (greenExt T G α (p.1 + timeStep T p.1 k, p.2) - greenExt T G α p)

/-- Measurable forward-difference first spatial derivative of `greenExt`. -/
@[expose] noncomputable def greenDx (T : EReal) (G : ℝ → ℝ → ℂ → ℂ) (α : ℝ)
    (p : ℝ × (ℝ × ℝ)) : ℂ :=
  limUnder atTop fun k : ℕ =>
    (1 / ((k : ℝ) + 1))⁻¹ •
      (greenExt T G α (p.1, (p.2.1 + 1 / ((k : ℝ) + 1), p.2.2)) - greenExt T G α p)

/-- Measurable forward-difference second spatial derivative of `greenExt`. -/
@[expose] noncomputable def greenDxx (T : EReal) (G : ℝ → ℝ → ℂ → ℂ) (α : ℝ)
    (p : ℝ × (ℝ × ℝ)) : ℂ :=
  limUnder atTop fun k : ℕ =>
    (1 / ((k : ℝ) + 1))⁻¹ •
      (greenDx T G α (p.1, (p.2.1 + 1 / ((k : ℝ) + 1), p.2.2)) - greenDx T G α p)

/-- Defining equation for `greenExt`. -/
theorem greenExt_def (T : EReal) (G : ℝ → ℝ → ℂ → ℂ) (α : ℝ) (p : ℝ × (ℝ × ℝ)) :
    greenExt T G α p =
      (timeInterval T ×ˢ (univ : Set (ℝ × ℝ))).indicator
        (fun q => G q.1 q.2.1 ((q.2.2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) p :=
  rfl

/-- Outside `timeInterval T`, `greenDx` vanishes identically. -/
theorem greenDx_of_notMem {T : EReal} (G : ℝ → ℝ → ℂ → ℂ) (α : ℝ) {t : ℝ}
    (ht : t ∉ timeInterval T) (x y : ℝ) :
    greenDx T G α (t, (x, y)) = 0 := by
  dsimp only [greenDx]
  have h0 : (fun k : ℕ => (1 / ((k : ℝ) + 1))⁻¹ •
      (greenExt T G α (t, (x + 1 / ((k : ℝ) + 1), y)) -
        greenExt T G α (t, (x, y)))) = fun _ => 0 := by
    ext k; simp [greenExt, ht]
  rw [h0]
  exact tendsto_const_nhds.limUnder_eq

/-- Points `y e^{iα}` (`y : ℝ`) lie in `doubleSector α`. -/
lemma ray_mem_doubleSector {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) (y : ℝ) :
    (y : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ∈ doubleSector α :=
  mul_cexp_mem_doubleSector hα₀.le (by linarith [Real.pi_pos]) y

/-- Norm of `y e^{iα}` equals `|y|`. -/
lemma norm_ray_eq_abs (α y : ℝ) :
    ‖(y : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ = |y| := by
  rw [norm_mul, mul_comm Complex.I (α : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Joint Borel measurability of `greenExt`. -/
lemma measurable_greenExt {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) :
    Measurable (greenExt T G hG.α) := by
  have hray_c : Continuous (fun y : ℝ => (y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
    fun_prop
  have hslice : ∀ t ∈ timeInterval T,
      Measurable (fun q : ℝ × ℝ => G t q.1 ((q.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) := by
    intro t ht
    have hm := measurable_of_separately_continuousOn (I := univ) isOpen_univ
      (f := fun (x y : ℝ) => G t x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
      (fun x _ => by
        have hc : Continuous (fun y : ℝ =>
            G t x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
          (hG.hholo t ht x).continuousOn.comp_continuous hray_c fun y =>
            hG.hS (ray_mem_doubleSector hG.hα₀ hG.hαπ y)
        exact hc.measurable)
      (fun y => ((hG.hpde _ (ray_mem_doubleSector hG.hα₀ hG.hαπ y)).1.2.1 t ht).continuousOn
        convex_univ)
    simpa using hm
  exact measurable_of_separately_continuousOn (isOpen_timeInterval T) hslice fun ⟨x, y⟩ =>
    ((hG.hpde _ (ray_mem_doubleSector hG.hα₀ hG.hαπ y)).1.1 x).continuousOn (convex_timeInterval T)

/-- Joint strong measurability of `greenDt`. -/
lemma stronglyMeasurable_greenDt {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) :
    StronglyMeasurable (greenDt T G hG.α) := by
  have hm := measurable_greenExt hG
  refine StronglyMeasurable.limUnder (l := atTop) fun k => ?_
  have hstep : Measurable (fun p : ℝ × (ℝ × ℝ) => (timeStep T p.1 k)⁻¹) :=
    ((continuous_timeStep T k).measurable.comp measurable_fst).inv
  have hshift : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      greenExt T G hG.α (p.1 + timeStep T p.1 k, p.2)) :=
    hm.comp ((measurable_fst.add ((continuous_timeStep T k).measurable.comp measurable_fst)).prodMk
      measurable_snd)
  exact (hstep.smul (hshift.sub hm)).stronglyMeasurable

/-- Joint strong measurability of `greenDx`. -/
lemma stronglyMeasurable_greenDx {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) :
    StronglyMeasurable (greenDx T G hG.α) := by
  have hm := measurable_greenExt hG
  refine StronglyMeasurable.limUnder (l := atTop) fun k => ?_
  have hstep : Measurable (fun _ : ℝ × (ℝ × ℝ) => (1 / ((k : ℝ) + 1))⁻¹) := measurable_const
  have hshift : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      greenExt T G hG.α (p.1, (p.2.1 + 1 / ((k : ℝ) + 1), p.2.2))) :=
    hm.comp (measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).add measurable_const).prodMk
        (measurable_snd.comp measurable_snd)))
  exact (hstep.smul (hshift.sub hm)).stronglyMeasurable

/-- Joint strong measurability of `greenDxx`. -/
lemma stronglyMeasurable_greenDxx {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) :
    StronglyMeasurable (greenDxx T G hG.α) := by
  have hm := (stronglyMeasurable_greenDx hG).measurable
  refine StronglyMeasurable.limUnder (l := atTop) fun k => ?_
  have hstep : Measurable (fun _ : ℝ × (ℝ × ℝ) => (1 / ((k : ℝ) + 1))⁻¹) := measurable_const
  have hshift : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      greenDx T G hG.α (p.1, (p.2.1 + 1 / ((k : ℝ) + 1), p.2.2))) :=
    hm.comp (measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).add measurable_const).prodMk
        (measurable_snd.comp measurable_snd)))
  exact (hstep.smul (hshift.sub hm)).stronglyMeasurable

/-- `greenDt` agrees with any time derivative of `G` on `timeInterval T`. -/
lemma greenDt_eq_of_hasDerivAt {T : EReal} {G : ℝ → ℝ → ℂ → ℂ} {α : ℝ}
    {t : ℝ} (ht : t ∈ timeInterval T) {x y : ℝ} {d : ℂ}
    (hd : HasDerivAt (fun s => G s x ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) d t) :
    greenDt T G α (t, (x, y)) = d := by
  obtain ⟨hpos, hmem, hlim⟩ := timeStep_spec ht
  have heq : (fun k : ℕ =>
      (timeStep T t k)⁻¹ •
        (greenExt T G α (t + timeStep T t k, (x, y)) - greenExt T G α (t, (x, y)))) =
      fun k : ℕ =>
        (timeStep T t k)⁻¹ •
          (G (t + timeStep T t k) x ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) -
            G t x ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) := by
    ext k
    simp [greenExt, ht, hmem k]
  dsimp only [greenDt]
  rw [heq]
  exact limUnder_forward_diff_eq_of_hasDerivAt hd hpos hlim

/-- Everywhere differentiability in `x` of `G` and agreement with `greenDx`. -/
lemma greenDx_eq_deriv {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {t : ℝ} (ht : t ∈ timeInterval T) (x y : ℝ) :
    HasDerivAt (fun w => G t w ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
      (deriv (fun w => G t w ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) x) x ∧
    greenDx T G hG.α (t, (x, y)) =
      deriv (fun w => G t w ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) x := by
  have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
  have hac := (hG.hpde _ hzS).1
  have hd := hasDerivAt_of_isAbsContOn_univ_deriv (hac.2.1 t ht) (hac.2.2 t ht) x
  refine ⟨hd, ?_⟩
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ => by positivity
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : (fun k : ℕ =>
      (1 / ((k : ℝ) + 1))⁻¹ •
        (greenExt T G hG.α (t, (x + 1 / ((k : ℝ) + 1), y)) - greenExt T G hG.α (t, (x, y)))) =
      fun k : ℕ =>
        (1 / ((k : ℝ) + 1))⁻¹ •
          (G t (x + 1 / ((k : ℝ) + 1)) ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) -
            G t x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) := by
    ext k
    simp [greenExt, ht]
  dsimp only [greenDx]
  rw [heq]
  exact limUnder_forward_diff_eq_of_hasDerivAt hd hpos hlim

/-- `greenDxx` agrees with any second spatial derivative of `G`. -/
lemma greenDxx_eq_of_hasDerivAt {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {t : ℝ} (ht : t ∈ timeInterval T) {x y : ℝ} {d : ℂ}
    (hd : HasDerivAt
      (fun w => deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) w) d x) :
    greenDxx T G hG.α (t, (x, y)) = d := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ => by positivity
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : (fun k : ℕ =>
      (1 / ((k : ℝ) + 1))⁻¹ •
        (greenDx T G hG.α (t, (x + 1 / ((k : ℝ) + 1), y)) - greenDx T G hG.α (t, (x, y)))) =
      fun k : ℕ =>
        (1 / ((k : ℝ) + 1))⁻¹ •
          (deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
            (x + 1 / ((k : ℝ) + 1)) -
          deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) x) := by
    ext k
    rw [(greenDx_eq_deriv hG ht (x + 1 / ((k : ℝ) + 1)) y).2, (greenDx_eq_deriv hG ht x y).2]
  dsimp only [greenDxx]
  rw [heq]
  exact limUnder_forward_diff_eq_of_hasDerivAt hd hpos hlim

/-- Product-rule growth bound on `∂_t G(t, x, y e^{iα})` (`main.tex:546, 553`). -/
lemma norm_greenDt_le_of_hasDerivAt {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {t : ℝ} (ht : t ∈ timeInterval T)
    {a' : ℂ} (ha : HasDerivAt (fun s => (hG.a s : ℂ)) a' t)
    {x y : ℝ} {Gt : ℂ}
    (hGt : HasDerivAt (fun s => G s x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) Gt t) :
    ‖Gt‖ ≤
      (2 * (|x| + 1) ^ 2 * hG.A₀ t x * ‖a'‖ + hG.A₁ t x) *
        Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
          (2 * hG.a t * |x| * Real.sin hG.α + hG.B₀ t x + hG.B₁ t x + 1) * |y|) := by
  let z : ℂ := (y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))
  have hzS : z ∈ doubleSector hG.α := ray_mem_doubleSector hG.hα₀ hG.hαπ y
  have hzΩ : z ∈ hG.Ω := hG.hS hzS
  have hznorm : ‖z‖ = |y| := norm_ray_eq_abs hG.α y
  have hexp_inv : HasDerivAt
      (fun s => Complex.exp (-Complex.I * (hG.a s : ℂ) * (z - (x : ℂ)) ^ 2))
      ((-Complex.I * a' * (z - (x : ℂ)) ^ 2) *
        Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)) t := by
    have h1 := ((ha.const_mul (-Complex.I)).mul_const ((z - (x : ℂ)) ^ 2)).cexp
    exact h1.congr_deriv (by ring)
  have hGtilde_ev : (fun s => hG.Gtilde s x z) =ᶠ[𝓝 t]
      fun s => Complex.exp (-Complex.I * (hG.a s : ℂ) * (z - (x : ℂ)) ^ 2) * G s x z := by
    filter_upwards [(isOpen_timeInterval T).mem_nhds ht] with s hs
    exact gtilde_eq_mul_exp hG hs x hzΩ
  have hGtilde_d : HasDerivAt (fun s => hG.Gtilde s x z)
      (deriv (fun s => hG.Gtilde s x z) t) t :=
    ((hexp_inv.mul hGt).congr_of_eventuallyEq hGtilde_ev).differentiableAt.hasDerivAt
  have hexp_pos : HasDerivAt
      (fun s => Complex.exp (Complex.I * (hG.a s : ℂ) * (z - (x : ℂ)) ^ 2))
      ((Complex.I * a' * (z - (x : ℂ)) ^ 2) *
        Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)) t := by
    have h1 := ((ha.const_mul Complex.I).mul_const ((z - (x : ℂ)) ^ 2)).cexp
    exact h1.congr_deriv (by ring)
  have hG_ev : (fun s => G s x z) =ᶠ[𝓝 t]
      fun s => Complex.exp (Complex.I * (hG.a s : ℂ) * (z - (x : ℂ)) ^ 2) * hG.Gtilde s x z := by
    filter_upwards [(isOpen_timeInterval T).mem_nhds ht] with s hs
    exact hG.hdecomp s hs x z hzΩ
  have hGt_eq : Gt =
      (Complex.I * a' * (z - (x : ℂ)) ^ 2 * hG.Gtilde t x z +
        deriv (fun s => hG.Gtilde s x z) t) *
      Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2) := by
    have hd2 := (hexp_pos.mul hGtilde_d).congr_of_eventuallyEq hG_ev
    exact hGt.unique (hd2.congr_deriv (by ring))
  have hsq_le : ‖(z - (x : ℂ)) ^ 2‖ ≤ 2 * (|x| + 1) ^ 2 * Real.exp |y| := by
    rw [norm_pow]
    have hsub : ‖z - (x : ℂ)‖ ≤ |y| + |x| := by
      calc
        ‖z - (x : ℂ)‖ ≤ ‖z‖ + ‖(x : ℂ)‖ := norm_sub_le _ _
        _ = |y| + |x| := by rw [hznorm, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖z - (x : ℂ)‖ ^ 2 ≤ x ^ 2 + 2 * |x| * |y| + 1 * |y| ^ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg (z - (x : ℂ)), abs_nonneg y, abs_nonneg x]) hsub
      have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
      linarith
    have h2 := poly2_le_two_exp (p₀ := x ^ 2) (p₁ := 2 * |x|) (p₂ := 1) (r := |y|)
      (sq_nonneg x) (by positivity) zero_le_one (abs_nonneg y)
    refine h1.trans (h2.trans_eq ?_)
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hx2]; ring
  have hexp_norm : ‖Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)‖ ≤
      Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
        2 * hG.a t * |x| * Real.sin hG.α * |y|) := by
    rw [Complex.norm_exp, re_I_mul_ray_sub_real_sq_kernel]
    refine Real.exp_le_exp.mpr ?_
    have ha_nn : 0 ≤ hG.a t := (hG.ha_pos t ht).le
    have hsin_nn : 0 ≤ Real.sin hG.α :=
      (Real.sin_pos_of_pos_of_lt_pi hG.hα₀ (by linarith [hG.hαπ, Real.pi_pos])).le
    have hxy : x * y ≤ |x| * |y| := by
      rw [← abs_mul]; exact le_abs_self _
    have hprod_nn : 0 ≤ 2 * hG.a t * Real.sin hG.α := by positivity
    nlinarith [hprod_nn, hxy]
  have hB₀_le : Real.exp ((hG.B₀ t x + 1) * |y|) ≤
      Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [hG.hB₁_nn t ht x]) (abs_nonneg y))
  have hB₁_le : Real.exp (hG.B₁ t x * |y|) ≤
      Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [hG.hB₀_nn t ht x]) (abs_nonneg y))
  have hterm1 : ‖Complex.I * a' * (z - (x : ℂ)) ^ 2 * hG.Gtilde t x z‖ ≤
      (2 * (|x| + 1) ^ 2 * hG.A₀ t x * ‖a'‖) *
        Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hb0 := hG.hbound₀ t ht x z hzΩ
    rw [hznorm] at hb0
    calc
      ‖a'‖ * ‖(z - (x : ℂ)) ^ 2‖ * ‖hG.Gtilde t x z‖
        ≤ ‖a'‖ * (2 * (|x| + 1) ^ 2 * Real.exp |y|) *
            (hG.A₀ t x * Real.exp (hG.B₀ t x * |y|)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (norm_nonneg a')) hb0
            (norm_nonneg _) (by positivity)
      _ = (2 * (|x| + 1) ^ 2 * hG.A₀ t x * ‖a'‖) *
            Real.exp ((hG.B₀ t x + 1) * |y|) := by
          have hexp_eq : Real.exp |y| * Real.exp (hG.B₀ t x * |y|) =
              Real.exp ((hG.B₀ t x + 1) * |y|) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            ‖a'‖ * (2 * (|x| + 1) ^ 2 * Real.exp |y|) *
                (hG.A₀ t x * Real.exp (hG.B₀ t x * |y|))
              = (2 * (|x| + 1) ^ 2 * hG.A₀ t x * ‖a'‖) *
                  (Real.exp |y| * Real.exp (hG.B₀ t x * |y|)) := by ring
            _ = _ := by rw [hexp_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hB₀_le
          (by have := hG.hA₀_nn t ht x; positivity)
  have hterm2 : ‖deriv (fun s => hG.Gtilde s x z) t‖ ≤
      hG.A₁ t x * Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) := by
    have hb1 := hG.hbound_dt t ht x z hzS
    rw [hznorm] at hb1
    exact hb1.trans (mul_le_mul_of_nonneg_left hB₁_le (hG.hA₁_nn t ht x))
  rw [hGt_eq, norm_mul]
  calc
    ‖Complex.I * a' * (z - (x : ℂ)) ^ 2 * hG.Gtilde t x z +
        deriv (fun s => hG.Gtilde s x z) t‖ *
      ‖Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)‖
      ≤ ((2 * (|x| + 1) ^ 2 * hG.A₀ t x * ‖a'‖ + hG.A₁ t x) *
          Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|)) *
        Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
          2 * hG.a t * |x| * Real.sin hG.α * |y|) := by
        refine mul_le_mul ?_ hexp_norm (norm_nonneg _) ?_
        · calc
            ‖Complex.I * a' * (z - (x : ℂ)) ^ 2 * hG.Gtilde t x z +
                deriv (fun s => hG.Gtilde s x z) t‖
              ≤ _ := norm_add_le _ _
            _ ≤ _ := add_le_add hterm1 hterm2
            _ = _ := by ring
        · have := hG.hA₀_nn t ht x; have := hG.hA₁_nn t ht x; positivity
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Product-rule growth bounds on `∂_x G(t, x, y e^{iα})` (every `x : ℝ`) and
`∂_x^2 G(t, x, y e^{iα})` (whenever `∂_x G` has a spatial derivative at `x`)
(`main.tex:544-545, 551-552`). -/
lemma norm_greenDx_and_Dxx_le {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {t : ℝ} (ht : t ∈ timeInterval T) (x y : ℝ) :
    ‖greenDx T G hG.α (t, (x, y))‖ ≤
      (4 * hG.a t * (|x| + 1) * hG.A₀ t x + hG.A₁ t x) *
        Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
          (2 * hG.a t * |x| * Real.sin hG.α + hG.B₀ t x + hG.B₁ t x + 1) * |y|) ∧
    (∀ {Gxx : ℂ},
      HasDerivAt
        (fun w => deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) w)
        Gxx x →
      ‖Gxx‖ ≤
        ((2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2) * hG.A₀ t x +
          (8 * hG.a t * (|x| + 1) + 1) * hG.A₁ t x) *
          Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
            (2 * hG.a t * |x| * Real.sin hG.α + hG.B₀ t x + hG.B₁ t x + 1) * |y|)) := by
  let z : ℂ := (y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))
  have hzS : z ∈ doubleSector hG.α := ray_mem_doubleSector hG.hα₀ hG.hαπ y
  have hzΩ : z ∈ hG.Ω := hG.hS hzS
  have hznorm : ‖z‖ = |y| := norm_ray_eq_abs hG.α y
  have ha_pos : 0 < hG.a t := hG.ha_pos t ht
  have hGx_all : ∀ w : ℝ,
      HasDerivAt (fun u => G t u z) (deriv (fun u => G t u z) w) w :=
    fun w => (greenDx_eq_deriv hG ht w y).1
  have hexp_inv_d : ∀ w : ℝ,
      HasDerivAt (fun u : ℝ => Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (u : ℂ)) ^ 2))
        ((2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ))) *
          Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) ^ 2)) w := by
    intro w
    have hsub : HasDerivAt (fun u : ℝ => z - (u : ℂ)) (-1) w :=
      ((hasDerivAt_const w z).sub Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
    exact (((hsub.fun_pow 2).const_mul (-Complex.I * (hG.a t : ℂ))).cexp).congr_deriv (by ring)
  have hexp_pos_d : ∀ w : ℝ,
      HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (u : ℂ)) ^ 2))
        ((-2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ))) *
          Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) ^ 2)) w := by
    intro w
    have hsub : HasDerivAt (fun u : ℝ => z - (u : ℂ)) (-1) w :=
      ((hasDerivAt_const w z).sub Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
    exact (((hsub.fun_pow 2).const_mul (Complex.I * (hG.a t : ℂ))).cexp).congr_deriv (by ring)
  have hGtilde_fn : (fun u : ℝ => hG.Gtilde t u z) =
      fun u : ℝ => Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (u : ℂ)) ^ 2) * G t u z :=
    funext fun u => gtilde_eq_mul_exp hG ht u hzΩ
  have hGtilde_dx_eq : ∀ w : ℝ,
      HasDerivAt (fun u : ℝ => hG.Gtilde t u z) (deriv (fun u => hG.Gtilde t u z) w) w ∧
      deriv (fun u => hG.Gtilde t u z) w =
        Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) ^ 2) *
          (deriv (fun u => G t u z) w +
            2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) * G t w z) := by
    intro w
    have hd : HasDerivAt (fun u : ℝ => hG.Gtilde t u z)
        (Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) ^ 2) *
          (deriv (fun u => G t u z) w +
            2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) * G t w z)) w := by
      rw [hGtilde_fn]
      exact ((hexp_inv_d w).mul (hGx_all w)).congr_deriv (by ring)
    exact ⟨hd.congr_deriv hd.deriv.symm, hd.deriv⟩
  have hG_dx_formula : ∀ w : ℝ,
      deriv (fun u => G t u z) w =
        (-2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) * hG.Gtilde t w z +
          deriv (fun u => hG.Gtilde t u z) w) *
        Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) ^ 2) := by
    intro w
    have hG_fn : (fun u : ℝ => G t u z) =
        fun u : ℝ =>
          Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (u : ℂ)) ^ 2) * hG.Gtilde t u z :=
      funext fun u => hG.hdecomp t ht u z hzΩ
    have hd : HasDerivAt (fun u : ℝ => G t u z)
        ((-2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) * hG.Gtilde t w z +
          deriv (fun u => hG.Gtilde t u z) w) *
        Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) ^ 2)) w := by
      rw [hG_fn]
      exact ((hexp_pos_d w).mul (hGtilde_dx_eq w).1).congr_deriv (by ring)
    exact hd.deriv
  have hlin_le : ‖z - (x : ℂ)‖ ≤ 2 * (|x| + 1) * Real.exp |y| := by
    have hsub : ‖z - (x : ℂ)‖ ≤ |x| + 1 * |y| + 0 * |y| ^ 2 := by
      calc
        ‖z - (x : ℂ)‖ ≤ ‖z‖ + ‖(x : ℂ)‖ := norm_sub_le _ _
        _ = |x| + 1 * |y| + 0 * |y| ^ 2 := by
            rw [hznorm, Complex.norm_real, Real.norm_eq_abs]; ring
    exact hsub.trans ((poly2_le_two_exp (abs_nonneg x) zero_le_one le_rfl (abs_nonneg y)).trans_eq
      (by ring))
  have hsq_le : ‖(z - (x : ℂ)) ^ 2‖ ≤ 2 * (|x| + 1) ^ 2 * Real.exp |y| := by
    rw [norm_pow]
    have hsub : ‖z - (x : ℂ)‖ ≤ |y| + |x| := by
      calc
        ‖z - (x : ℂ)‖ ≤ ‖z‖ + ‖(x : ℂ)‖ := norm_sub_le _ _
        _ = |y| + |x| := by rw [hznorm, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖z - (x : ℂ)‖ ^ 2 ≤ x ^ 2 + 2 * |x| * |y| + 1 * |y| ^ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg (z - (x : ℂ)), abs_nonneg y, abs_nonneg x]) hsub
      have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
      linarith
    exact h1.trans ((poly2_le_two_exp (sq_nonneg x) (by positivity) zero_le_one
      (abs_nonneg y)).trans_eq (by rw [← sq_abs x]; ring))
  have hexp_norm : ‖Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)‖ ≤
      Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
        2 * hG.a t * |x| * Real.sin hG.α * |y|) := by
    rw [Complex.norm_exp, re_I_mul_ray_sub_real_sq_kernel]
    refine Real.exp_le_exp.mpr ?_
    have hsin_nn : 0 ≤ Real.sin hG.α :=
      (Real.sin_pos_of_pos_of_lt_pi hG.hα₀ (by linarith [hG.hαπ, Real.pi_pos])).le
    have hxy : x * y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
    have hprod_nn : 0 ≤ 2 * hG.a t * Real.sin hG.α := by positivity
    nlinarith [hprod_nn, hxy]
  have hB₀_le : Real.exp ((hG.B₀ t x + 1) * |y|) ≤
      Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [hG.hB₁_nn t ht x]) (abs_nonneg y))
  have hB₀_le' : Real.exp (hG.B₀ t x * |y|) ≤
      Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [hG.hB₁_nn t ht x]) (abs_nonneg y))
  have hB₁_le : Real.exp ((hG.B₁ t x + 1) * |y|) ≤
      Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [hG.hB₀_nn t ht x]) (abs_nonneg y))
  have hB₁_le' : Real.exp (hG.B₁ t x * |y|) ≤
      Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [hG.hB₀_nn t ht x]) (abs_nonneg y))
  have hb0 := hG.hbound₀ t ht x z hzΩ
  have hbdx := hG.hbound_dx t ht x z hzS
  have hbdxx := hG.hbound_dxx t ht x z hzS
  rw [hznorm] at hb0 hbdx hbdxx
  refine ⟨?_, ?_⟩
  · rw [(greenDx_eq_deriv hG ht x y).2, hG_dx_formula x, norm_mul]
    have ht1 : ‖-2 * Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) * hG.Gtilde t x z‖ ≤
        (4 * hG.a t * (|x| + 1) * hG.A₀ t x) *
          Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) := by
      have hc : ‖-2 * Complex.I * (hG.a t : ℂ)‖ = 2 * hG.a t := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      rw [norm_mul, norm_mul, hc]
      calc
        2 * hG.a t * ‖z - (x : ℂ)‖ * ‖hG.Gtilde t x z‖
          ≤ 2 * hG.a t * (2 * (|x| + 1) * Real.exp |y|) *
              (hG.A₀ t x * Real.exp (hG.B₀ t x * |y|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlin_le (by positivity)) hb0
              (norm_nonneg _) (by positivity)
        _ = (4 * hG.a t * (|x| + 1) * hG.A₀ t x) * Real.exp ((hG.B₀ t x + 1) * |y|) := by
            have hexp_eq : Real.exp |y| * Real.exp (hG.B₀ t x * |y|) =
                Real.exp ((hG.B₀ t x + 1) * |y|) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              2 * hG.a t * (2 * (|x| + 1) * Real.exp |y|) *
                  (hG.A₀ t x * Real.exp (hG.B₀ t x * |y|))
                = (4 * hG.a t * (|x| + 1) * hG.A₀ t x) *
                    (Real.exp |y| * Real.exp (hG.B₀ t x * |y|)) := by ring
              _ = _ := by rw [hexp_eq]
        _ ≤ _ := mul_le_mul_of_nonneg_left hB₀_le
            (by have := hG.hA₀_nn t ht x; positivity)
    have ht2 : ‖deriv (fun u => hG.Gtilde t u z) x‖ ≤
        hG.A₁ t x * Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) :=
      hbdx.trans (mul_le_mul_of_nonneg_left hB₁_le' (hG.hA₁_nn t ht x))
    calc
      ‖-2 * Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) * hG.Gtilde t x z +
          deriv (fun u => hG.Gtilde t u z) x‖ *
        ‖Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)‖
        ≤ ((4 * hG.a t * (|x| + 1) * hG.A₀ t x + hG.A₁ t x) *
            Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|)) *
          Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
            2 * hG.a t * |x| * Real.sin hG.α * |y|) := by
          refine mul_le_mul ?_ hexp_norm (norm_nonneg _) ?_
          · calc
              ‖-2 * Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) * hG.Gtilde t x z +
                  deriv (fun u => hG.Gtilde t u z) x‖
                ≤ _ := norm_add_le _ _
              _ ≤ _ := add_le_add ht1 ht2
              _ = _ := by ring
          · have := hG.hA₀_nn t ht x; have := hG.hA₁_nn t ht x; positivity
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  · intro Gxx hGxx
    have hGtilde_dxx : HasDerivAt (fun w : ℝ => deriv (fun u => hG.Gtilde t u z) w)
        (deriv (deriv (fun u => hG.Gtilde t u z)) x) x := by
      have hfn : (fun w : ℝ => deriv (fun u => hG.Gtilde t u z) w) =
          fun w : ℝ =>
            Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) ^ 2) *
              (deriv (fun u => G t u z) w +
                2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) * G t w z) :=
        funext fun w => (hGtilde_dx_eq w).2
      have hlin_d : HasDerivAt (fun w : ℝ => 2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)))
          (-2 * Complex.I * (hG.a t : ℂ)) x := by
        have hsub : HasDerivAt (fun w : ℝ => z - (w : ℂ)) (-1) x :=
          ((hasDerivAt_const x z).sub Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
        exact (hsub.const_mul (2 * Complex.I * (hG.a t : ℂ))).congr_deriv (by ring)
      have hd : DifferentiableAt ℝ (fun w : ℝ => deriv (fun u => hG.Gtilde t u z) w) x := by
        rw [hfn]
        exact ((hexp_inv_d x).mul (hGxx.add (hlin_d.mul (hGx_all x)))).differentiableAt
      exact hd.hasDerivAt
    have hGxx_eq : Gxx =
        ((2 * Complex.I * (hG.a t : ℂ) -
            4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) * hG.Gtilde t x z +
          (-4 * Complex.I * (hG.a t : ℂ) * (z - (x : ℂ))) *
            deriv (fun u => hG.Gtilde t u z) x +
          deriv (deriv (fun u => hG.Gtilde t u z)) x) *
        Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2) := by
      have hfn : (fun w : ℝ => deriv (fun u => G t u z) w) =
          fun w : ℝ =>
            (-2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) * hG.Gtilde t w z +
              deriv (fun u => hG.Gtilde t u z) w) *
            Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)) ^ 2) :=
        funext hG_dx_formula
      have hlin_d : HasDerivAt (fun w : ℝ => -2 * Complex.I * (hG.a t : ℂ) * (z - (w : ℂ)))
          (2 * Complex.I * (hG.a t : ℂ)) x := by
        have hsub : HasDerivAt (fun w : ℝ => z - (w : ℂ)) (-1) x :=
          ((hasDerivAt_const x z).sub Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
        exact (hsub.const_mul (-2 * Complex.I * (hG.a t : ℂ))).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun w : ℝ => deriv (fun u => G t u z) w)
          (((2 * Complex.I * (hG.a t : ℂ) -
              4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) * hG.Gtilde t x z +
            (-4 * Complex.I * (hG.a t : ℂ) * (z - (x : ℂ))) *
              deriv (fun u => hG.Gtilde t u z) x +
            deriv (deriv (fun u => hG.Gtilde t u z)) x) *
          Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)) x := by
        rw [hfn]
        refine (((hlin_d.fun_mul (hGtilde_dx_eq x).1).fun_add hGtilde_dxx).fun_mul
          (hexp_pos_d x)).congr_deriv ?_
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination
          4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2 * hG.Gtilde t x z *
            Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2) * hI2
      exact hGxx.unique hd2
    have ht1 : ‖(2 * Complex.I * (hG.a t : ℂ) -
          4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) * hG.Gtilde t x z‖ ≤
        ((2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2) * hG.A₀ t x) *
          Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) := by
      have hc1 : ‖2 * Complex.I * (hG.a t : ℂ)‖ = 2 * hG.a t := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ha_pos.le]
      have hc2 : ‖4 * (hG.a t : ℂ) ^ 2‖ = 4 * hG.a t ^ 2 := by
        rw [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ha_pos.le]
      have hcoef : ‖2 * Complex.I * (hG.a t : ℂ) -
          4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2‖ ≤
          2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2 * Real.exp |y| := by
        calc
          ‖2 * Complex.I * (hG.a t : ℂ) - 4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2‖
            ≤ ‖2 * Complex.I * (hG.a t : ℂ)‖ +
                ‖4 * (hG.a t : ℂ) ^ 2‖ * ‖(z - (x : ℂ)) ^ 2‖ :=
              (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
          _ = 2 * hG.a t + 4 * hG.a t ^ 2 * ‖(z - (x : ℂ)) ^ 2‖ := by rw [hc1, hc2]
          _ ≤ 2 * hG.a t + 4 * hG.a t ^ 2 * (2 * (|x| + 1) ^ 2 * Real.exp |y|) := by
              gcongr
          _ = 2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2 * Real.exp |y| := by ring
      rw [norm_mul]
      calc
        ‖2 * Complex.I * (hG.a t : ℂ) - 4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2‖ *
            ‖hG.Gtilde t x z‖
          ≤ (2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2 * Real.exp |y|) *
              (hG.A₀ t x * Real.exp (hG.B₀ t x * |y|)) :=
            mul_le_mul hcoef hb0 (norm_nonneg _) (by positivity)
        _ = 2 * hG.a t * hG.A₀ t x * Real.exp (hG.B₀ t x * |y|) +
              8 * hG.a t ^ 2 * (|x| + 1) ^ 2 * hG.A₀ t x *
                Real.exp ((hG.B₀ t x + 1) * |y|) := by
            have hexp_eq : Real.exp |y| * Real.exp (hG.B₀ t x * |y|) =
                Real.exp ((hG.B₀ t x + 1) * |y|) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              (2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2 * Real.exp |y|) *
                  (hG.A₀ t x * Real.exp (hG.B₀ t x * |y|))
                = 2 * hG.a t * hG.A₀ t x * Real.exp (hG.B₀ t x * |y|) +
                    8 * hG.a t ^ 2 * (|x| + 1) ^ 2 * hG.A₀ t x *
                      (Real.exp |y| * Real.exp (hG.B₀ t x * |y|)) := by ring
              _ = _ := by rw [hexp_eq]
        _ ≤ 2 * hG.a t * hG.A₀ t x * Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) +
              8 * hG.a t ^ 2 * (|x| + 1) ^ 2 * hG.A₀ t x *
                Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) := by
            have hA0 := hG.hA₀_nn t ht x
            exact add_le_add
              (mul_le_mul_of_nonneg_left hB₀_le' (by positivity))
              (mul_le_mul_of_nonneg_left hB₀_le (by positivity))
        _ = _ := by ring
    have ht2 : ‖(-4 * Complex.I * (hG.a t : ℂ) * (z - (x : ℂ))) *
          deriv (fun u => hG.Gtilde t u z) x‖ ≤
        (8 * hG.a t * (|x| + 1) * hG.A₁ t x) *
          Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) := by
      have hc : ‖-4 * Complex.I * (hG.a t : ℂ)‖ = 4 * hG.a t := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      rw [norm_mul, norm_mul, hc]
      calc
        4 * hG.a t * ‖z - (x : ℂ)‖ * ‖deriv (fun u => hG.Gtilde t u z) x‖
          ≤ 4 * hG.a t * (2 * (|x| + 1) * Real.exp |y|) *
              (hG.A₁ t x * Real.exp (hG.B₁ t x * |y|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlin_le (by positivity)) hbdx
              (norm_nonneg _) (by positivity)
        _ = (8 * hG.a t * (|x| + 1) * hG.A₁ t x) * Real.exp ((hG.B₁ t x + 1) * |y|) := by
            have hexp_eq : Real.exp |y| * Real.exp (hG.B₁ t x * |y|) =
                Real.exp ((hG.B₁ t x + 1) * |y|) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              4 * hG.a t * (2 * (|x| + 1) * Real.exp |y|) *
                  (hG.A₁ t x * Real.exp (hG.B₁ t x * |y|))
                = (8 * hG.a t * (|x| + 1) * hG.A₁ t x) *
                    (Real.exp |y| * Real.exp (hG.B₁ t x * |y|)) := by ring
              _ = _ := by rw [hexp_eq]
        _ ≤ _ := mul_le_mul_of_nonneg_left hB₁_le
            (by have := hG.hA₁_nn t ht x; positivity)
    have ht3 : ‖deriv (deriv (fun u => hG.Gtilde t u z)) x‖ ≤
        hG.A₁ t x * Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|) :=
      hbdxx.trans (mul_le_mul_of_nonneg_left hB₁_le' (hG.hA₁_nn t ht x))
    rw [hGxx_eq, norm_mul]
    calc
      ‖(2 * Complex.I * (hG.a t : ℂ) - 4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) *
          hG.Gtilde t x z +
        (-4 * Complex.I * (hG.a t : ℂ) * (z - (x : ℂ))) *
          deriv (fun u => hG.Gtilde t u z) x +
        deriv (deriv (fun u => hG.Gtilde t u z)) x‖ *
        ‖Complex.exp (Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)‖
        ≤ (((2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2) * hG.A₀ t x +
            (8 * hG.a t * (|x| + 1) + 1) * hG.A₁ t x) *
            Real.exp ((hG.B₀ t x + hG.B₁ t x + 1) * |y|)) *
          Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
            2 * hG.a t * |x| * Real.sin hG.α * |y|) := by
          refine mul_le_mul ?_ hexp_norm (norm_nonneg _) ?_
          · have htri :
                ‖(2 * Complex.I * (hG.a t : ℂ) - 4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) *
                    hG.Gtilde t x z +
                  (-4 * Complex.I * (hG.a t : ℂ) * (z - (x : ℂ))) *
                    deriv (fun u => hG.Gtilde t u z) x +
                  deriv (deriv (fun u => hG.Gtilde t u z)) x‖ ≤
                ‖(2 * Complex.I * (hG.a t : ℂ) - 4 * (hG.a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) *
                    hG.Gtilde t x z‖ +
                  ‖(-4 * Complex.I * (hG.a t : ℂ) * (z - (x : ℂ))) *
                    deriv (fun u => hG.Gtilde t u z) x‖ +
                  ‖deriv (deriv (fun u => hG.Gtilde t u z)) x‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
            calc
              _ ≤ _ := htri
              _ ≤ _ := add_le_add (add_le_add ht1 ht2) ht3
              _ = _ := by ring
          · have := hG.hA₀_nn t ht x; have := hG.hA₁_nn t ht x; positivity
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring


end RotatedKernelDerivatives

end Papers.arxiv_2102_11795
