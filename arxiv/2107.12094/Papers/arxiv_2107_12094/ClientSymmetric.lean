module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2107_12094.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import Papers.arxiv_2107_12094.Calculus

/-!
# Symmetric Client Problem (`arXiv:2107.12094`, Section 2, Appendix A)

Formalizes Section `\label{s:client}` and Appendix A of Herdegen, Muhle-Karbe, and Stebegg
(`arXiv:2107.12094v1`): Lemma `\label{lem:adm schedule}`, Lemma `\label{lem:schedules:hom}`,
Remark 2.6, and Lemma A.2(1) (with repaired linear lower bound; see `README.md`).
-/

public section

namespace Papers.arxiv_2107_12094

open Filter Matrix Set
open scoped Topology

section Helpers
private lemma hasDerivAt_quad (c x : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * x) x := by
  convert (hasDerivAt_pow 2 x).const_mul c using 1; simp; ring
private lemma hasDerivAt_symQ {γc : ℝ} {P : ℝ → ℝ} (hPs : IsPriceSchedule P) {n : ℝ}
    (hn : n ≠ 0) : HasDerivAt (fun t ↦ (γc / 2) * t ^ 2 + P t) (γc * n + deriv P n) n := by
  convert (hasDerivAt_quad (γc / 2) n).fun_add (hPs.differentiableAt hn).hasDerivAt using 1; ring
private lemma quad_upper_bound {γc : ℝ} (hγc : 0 < γc) (n y : ℝ) :
    n * y - (γc / 2) * n ^ 2 ≤ y ^ 2 / (2 * γc) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (γc * n - y)]
private lemma strictConvexOn_const_mul_sq {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ Set.univ (fun n : ℝ ↦ c * n ^ 2) :=
  ⟨convex_univ, fun _ _ _ _ hxy _ _ ha hb hab ↦ by
    have h := (Even.strictConvexOn_pow (n := 2) even_two (by decide)).2 (mem_univ _)
      (mem_univ _) hxy ha hb hab; simp only [smul_eq_mul] at h ⊢; nlinarith⟩
private lemma continuous_sum_apply {K : ℕ} (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun v : Fin K → ℝ ↦ ∑ k, f (v k)) := by
  suffices ∀ s : Finset (Fin K), Continuous (fun v : Fin K → ℝ ↦ ∑ k ∈ s, f (v k)) from
    this Finset.univ
  intro s; refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]; exact (hf.comp (continuous_apply a)).add ih
private lemma convexOn_tangent_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x₀ : ℝ)
    (hdiff : DifferentiableAt ℝ f x₀) (n : ℝ) : f x₀ + deriv f x₀ * (n - x₀) ≤ f n := by
  rcases lt_trichotomy n x₀ with h | rfl | h
  · linarith [(div_le_iff₀ (sub_pos.mpr h)).mp
      (by simpa [slope_def_field] using hf.slope_le_deriv (mem_univ n) (mem_univ x₀) h hdiff)]
  · simp
  · linarith [(le_div_iff₀ (sub_pos.mpr h)).mp
      (by simpa [slope_def_field] using hf.deriv_le_slope (mem_univ x₀) (mem_univ n) h hdiff)]
private lemma nonpos_second_deriv_of_isMaxOn {φ φ' : ℝ → ℝ} {δ d₂ : ℝ} (hδ : 0 < δ)
    (hmax : IsMaxOn φ univ 0) (hφ : ∀ t ∈ Ioo (-δ) δ, HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' d₂ 0) : d₂ ≤ 0 := by
  by_contra! hd₂
  have h0 := (hmax.isLocalMax univ_mem).hasDerivAt_eq_zero (hφ 0 ⟨by linarith, hδ⟩)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hasDerivAt_iff_tendsto_slope.mp hφ').mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ ht ↦ ht.ne')).eventually (Ioi_mem_nhds hd₂))
  let t₀ := min (δ / 2) (r / 2); have ht₀ : 0 < t₀ := lt_min (half_pos hδ) (half_pos hr)
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ φ' ht₀
    (fun t ht ↦ (hφ t ⟨by linarith [ht.1], by linarith [ht.2, min_le_left (δ / 2) (r / 2)]⟩
      ).continuousAt.continuousWithinAt)
    fun t ht ↦ hφ t ⟨by linarith [ht.1], by linarith [ht.2, min_le_left (δ / 2) (r / 2)]⟩
  have hcb : c ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    linarith [hc.2, min_le_right (δ / 2) (r / 2)]
  have hcs : 0 < slope φ' 0 c := hsub ⟨hcb, hc.1⟩
  rw [slope_def_field, h0, sub_zero, sub_zero, div_pos_iff_of_pos_right hc.1, hce, sub_zero,
    div_pos_iff_of_pos_right ht₀] at hcs; exact hcs.not_ge (sub_nonpos.mpr (hmax (mem_univ t₀)))
private lemma strictConvexOn_univ_of_halfLines {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_diff : ∀ n ≠ 0, DifferentiableAt ℝ g n) (hmono_neg : StrictMonoOn (deriv g) (Iio 0))
    (hmono_pos : StrictMonoOn (deriv g) (Ioi 0))
    (hcross : ∀ t < 0, ∀ s > 0, deriv g t ≤ deriv g s) : StrictConvexOn ℝ Set.univ g := by
  have hg_neg : StrictConvexOn ℝ (Iic 0) g := (by rwa [interior_Iic] : StrictMonoOn (deriv g)
    (interior (Iic 0))).strictConvexOn_of_deriv (convex_Iic 0) hg_cont.continuousOn
  have hg_pos : StrictConvexOn ℝ (Ici 0) g := (by rwa [interior_Ici] : StrictMonoOn (deriv g)
    (interior (Ici 0))).strictConvexOn_of_deriv (convex_Ici 0) hg_cont.continuousOn
  have hslope {t s : ℝ} (ht : t < 0) (hs : 0 < s) :
      (g 0 - g t) / (0 - t) < (g s - g 0) / (s - 0) := by
    obtain ⟨c₁, hc₁, h₁⟩ := exists_deriv_eq_slope g ht hg_cont.continuousOn fun x hx ↦
      (hg_diff x hx.2.ne).differentiableWithinAt
    obtain ⟨c₂, hc₂, h₂⟩ := exists_deriv_eq_slope g hs hg_cont.continuousOn fun x hx ↦
      (hg_diff x hx.1.ne').differentiableWithinAt
    exact h₁ ▸ h₂ ▸ (hmono_neg hc₁.2 (mem_Iio.mpr (by linarith [hc₁.2]))
      (by linarith [hc₁.2])).trans_le (hcross (c₁ / 2) (by linarith [hc₁.2]) c₂ hc₂.1)
  refine strictConvexOn_of_slope_strict_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
  by_cases hz0 : z ≤ 0
  · exact hg_neg.slope_strict_mono_adjacent (mem_Iic.mpr (by linarith)) hz0 hxy hyz
  by_cases hx0 : 0 ≤ x
  · exact hg_pos.slope_strict_mono_adjacent hx0 (mem_Ici.mpr (by linarith)) hxy hyz
  push Not at hz0 hx0; rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h2 := hslope hy hz0; rw [sub_zero, div_lt_div_iff₀ (by linarith) hz0] at h2
    exact (hg_neg.slope_strict_mono_adjacent (mem_Iic.mpr hx0.le) le_rfl hxy hy).trans
      (by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  · exact hslope hx0 hz0
  · have h1 := hslope hx0 hy; rw [sub_zero, div_lt_div_iff₀ (by linarith) hy] at h1
    exact (show (g y - g x) / (y - x) < (g y - g 0) / (y - 0) by
      rw [sub_zero, div_lt_div_iff₀ (by linarith) hy]; nlinarith).trans
      (hg_pos.slope_strict_mono_adjacent le_rfl (mem_Ici.mpr hz0.le) hy hyz)
end Helpers

section SymmetricClientLemma24
/-- **Lemma 2.4(a) (`\label{lem:adm schedule}`)**: `optTradeSym K γc P` is continuous. -/
theorem continuous_optTradeSym {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) : Continuous (optTradeSym K γc P) := by
  refine continuous_iff_seqContinuous.mpr fun y y₀ hy ↦ ?_
  let n := optTradeSym K γc P; let n₀ := n y₀; let H := clientScalarPayoff K γc P
  let cP (z : ℝ) := 2 * (H z (n z) - H y₀ n₀ + |n₀| / 2)
  have hH : Continuous (fun p : ℝ × ℝ ↦ H p.1 p.2) := by
    simp only [H, clientScalarPayoff_apply]
    exact ((continuous_fst.mul continuous_snd).sub (hP.isPriceSchedule.continuous.comp
      continuous_snd)).sub (continuous_const.mul (continuous_snd.pow 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((by simpa [sub_self] using ((tendsto_const_nhds
    (x := y₀)).sub hy).abs : Tendsto (fun i ↦ |y₀ - y i|) atTop (𝓝 0)).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let M := max 0 (max (cP (y₀ + 1)) (cP (y₀ - 1)))
  have hbdd : ∀ i ≥ N, n (y i) ∈ Icc (-M) M := fun i hiN ↦ by
    have hxy := abs_le.mp (hN i hiN)
    have hstep (z : ℝ) : (z - y i) * n (y i) ≤ cP z / 2 := by
      have h1 := hP.optTradeSym_isMaxOn_scalar hK (y i) (mem_univ n₀)
      have h2 := hP.optTradeSym_isMaxOn_scalar hK z (mem_univ (n (y i)))
      simp only [clientScalarPayoff_apply, Set.mem_ofPred_eq] at h1 h2
      simp [cP, H, n]; nlinarith [le_abs_self n₀, neg_le_abs n₀]
    exact ⟨by by_contra! hlt; nlinarith [hstep (y₀ - 1), (le_max_left _ _ : 0 ≤ M),
        (le_max_right (cP (y₀ + 1)) _).trans (le_max_right 0 _ : _ ≤ M)],
      by by_contra! hlt; nlinarith [hstep (y₀ + 1), (le_max_left _ _ : 0 ≤ M),
        (le_max_left (cP (y₀ + 1)) _).trans (le_max_right 0 _ : _ ≤ M)]⟩
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hφ (eventually_ge_atTop N))
  obtain ⟨nbar, _, ψ, hψ, hnbar⟩ := isCompact_Icc.tendsto_subseq fun k ↦
    hbdd (φ (k + K₀)) (hK₀ _ (Nat.le_add_left _ _))
  have hv := hy.comp (hφ.comp (tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ K₀)
    hψ.tendsto_atTop))
  have heq : nbar = n₀ := hP.optTradeSym_unique_scalar hK fun m _ ↦ le_of_tendsto_of_tendsto
    ((hH.continuousAt (x := (y₀, m))).tendsto.comp (hv.prodMk_nhds tendsto_const_nhds))
    ((hH.continuousAt (x := (y₀, nbar))).tendsto.comp (hv.prodMk_nhds hnbar))
    (Eventually.of_forall fun _ ↦ hP.optTradeSym_isMaxOn_scalar hK _ (mem_univ m))
  exact ⟨fun k ↦ ψ k + K₀, show Tendsto _ atTop (𝓝 n₀) from heq ▸ hnbar⟩
/-- **FOC (`\label{eq:lem schedule 1d:FOC}`)**: `K γc n^P(y) + P'(n^P(y)) = y` (`n^P(y) ≠ 0`). -/
theorem optTradeSym_foc {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {y : ℝ} (hy : optTradeSym K γc P y ≠ 0) :
    (K : ℝ) * γc * optTradeSym K γc P y + deriv P (optTradeSym K γc P y) = y := by
  have h := (((hasDerivAt_id' _).const_mul y).fun_sub (hP.isPriceSchedule.differentiableAt
    hy).hasDerivAt).fun_sub (hasDerivAt_quad ((K : ℝ) * γc / 2) (optTradeSym K γc P y))
  linarith [(hP.optTradeSym_isMaxOn_scalar hK y).isLocalMax univ_mem |>.hasDerivAt_eq_zero
    ((funext fun _ ↦ (clientScalarPayoff_apply _ _ _ _ _).symm) ▸ h)]
/-- Symmetric optimal trade size `optTradeSym K γc P` is monotone nondecreasing on `ℝ`. -/
theorem monotone_optTradeSym {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) : Monotone (optTradeSym K γc P) := fun y₁ y₂ hy ↦ by
  rcases eq_or_lt_of_le hy with rfl | hlt; · exact le_rfl
  have h1 := hP.optTradeSym_isMaxOn_scalar hK y₁ (mem_univ (optTradeSym K γc P y₂))
  have h2 := hP.optTradeSym_isMaxOn_scalar hK y₂ (mem_univ (optTradeSym K γc P y₁))
  simp only [clientScalarPayoff_apply, Set.mem_ofPred_eq] at h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr hlt))
/-- **Lemma 2.4(b) (`\label{lem:adm schedule}`)**: finite trading thresholds `aP ≤ bP`. -/
theorem exists_trade_thresholds {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) :
    ∃ aP bP : ℝ, aP ≤ bP ∧ {y : ℝ | optTradeSym K γc P y ≠ 0} = Set.Iio aP ∪ Set.Ioi bP ∧
      (∀ y < aP, optTradeSym K γc P y < 0) ∧ (∀ y ∈ Set.Icc aP bP, optTradeSym K γc P y = 0) ∧
      (∀ y > bP, 0 < optTradeSym K γc P y) := by
  let H0 := -P (optTradeSym K γc P 0) - (K : ℝ) * γc / 2 * optTradeSym K γc P 0 ^ 2
  let yL := min (-1 : ℝ) (-(P (-1) + (K : ℝ) * γc / 2 + H0 + 1))
  let yR := max (1 : ℝ) (P 1 + (K : ℝ) * γc / 2 + H0 + 1)
  have hyL : yL < 0 := (min_le_left _ _).trans_lt (by norm_num)
  have hyR : 0 < yR := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hH0 : H0 = -P (optTradeSym K γc P 0) - (K : ℝ) * γc / 2 * optTradeSym K γc P 0 ^ 2 := rfl
  have hnL : optTradeSym K γc P yL < 0 := lt_of_not_ge fun hge ↦ by
    have h1 := hP.optTradeSym_isMaxOn_scalar hK yL (mem_univ (-1))
    have h3 := hP.optTradeSym_isMaxOn_scalar hK 0 (mem_univ (optTradeSym K γc P yL))
    simp only [clientScalarPayoff_apply, zero_mul, zero_sub, Set.mem_ofPred_eq] at h1 h3
    linarith [hH0, min_le_right (-1 : ℝ) (-(P (-1) + (K : ℝ) * γc / 2 + H0 + 1)),
      mul_nonpos_of_nonpos_of_nonneg hyL.le hge]
  have hnR : 0 < optTradeSym K γc P yR := lt_of_not_ge fun hle ↦ by
    have h1 := hP.optTradeSym_isMaxOn_scalar hK yR (mem_univ 1)
    have h3 := hP.optTradeSym_isMaxOn_scalar hK 0 (mem_univ (optTradeSym K γc P yR))
    simp only [clientScalarPayoff_apply, zero_mul, zero_sub, Set.mem_ofPred_eq] at h1 h3
    linarith [hH0, le_max_right (1 : ℝ) (P 1 + (K : ℝ) * γc / 2 + H0 + 1),
      mul_nonpos_of_nonneg_of_nonpos hyR.le hle]
  let S₀ : Set ℝ := {y : ℝ | optTradeSym K γc P y = 0}
  obtain ⟨y₀, _, hy₀⟩ := intermediate_value_Icc (hyL.le.trans hyR.le)
    (continuous_optTradeSym hK hP).continuousOn ⟨hnL.le, hnR.le⟩
  have hmono := monotone_optTradeSym hK hP
  have hB : BddBelow S₀ := ⟨yL, fun _ (hy : optTradeSym K γc P _ = 0) ↦
    not_lt.mp fun h ↦ (hmono h.le).not_gt (hy ▸ hnL)⟩
  have hA : BddAbove S₀ := ⟨yR, fun _ (hy : optTradeSym K γc P _ = 0) ↦
    not_lt.mp fun h ↦ (hmono h.le).not_gt (hy ▸ hnR)⟩
  have hcl : IsClosed S₀ := isClosed_singleton.preimage (continuous_optTradeSym hK hP)
  let aP := sInf S₀; let bP := sSup S₀
  have haP := hcl.csInf_mem ⟨y₀, hy₀⟩ hB; have hbP := hcl.csSup_mem ⟨y₀, hy₀⟩ hA
  have hS₀ : S₀ = Icc aP bP := Set.ext fun y ↦ ⟨fun hy ↦ ⟨csInf_le hB hy, le_csSup hA hy⟩,
    fun hy ↦ le_antisymm ((hmono hy.2).trans hbP.le) (haP.ge.trans (hmono hy.1))⟩
  refine ⟨aP, bP, le_csSup hA haP, Set.ext fun y ↦ by
    change y ∉ S₀ ↔ _; rw [hS₀, mem_Icc, not_and_or, not_le, not_le]; rfl,
    fun y hy ↦ lt_of_le_of_ne ((hmono hy.le).trans haP.le) fun hz ↦
      (hS₀ ▸ (show y ∈ S₀ from hz)).1.not_gt hy, fun _ hy ↦ hS₀.symm.subset hy,
    fun y hy ↦ lt_of_le_of_ne (hbP.ge.trans (hmono hy.le)) fun hz ↦
      (hS₀ ▸ (show y ∈ S₀ from hz.symm)).2.not_gt hy⟩
private lemma strictMonoOn_open_of_ne_zero {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {s : Set ℝ} (ho : IsOpen s) (hc : s.OrdConnected)
    (hne : ∀ y ∈ s, optTradeSym K γc P y ≠ 0) : StrictMonoOn (optTradeSym K γc P) s := by
  have hm := monotone_optTradeSym hK hP
  refine strictMonoOn_of_local hc fun x hx ↦ ⟨s, ho.mem_nhds hx,
    fun y hy h ↦ lt_of_le_of_ne (hm h.le) fun he ↦ h.ne (by
      linarith [he ▸ optTradeSym_foc hK hP (hne y hy), optTradeSym_foc hK hP (hne x hx)]),
    fun y hy h ↦ lt_of_le_of_ne (hm h.le) fun he ↦ h.ne (by
      linarith [he ▸ optTradeSym_foc hK hP (hne x hx), optTradeSym_foc hK hP (hne y hy)])⟩
/-- **Lemma 2.4(c) (`\label{lem:adm schedule}`)**: `optTradeSym` strictly increases off `0`. -/
theorem strictMonoOn_optTradeSym {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) :
    StrictMonoOn (optTradeSym K γc P) {y : ℝ | optTradeSym K γc P y ≠ 0} := by
  obtain ⟨_, _, _, htrade, hneg, _, hpos⟩ := exists_trade_thresholds hK hP; rw [htrade]
  rintro y₁ (h | h) y₂ (k | k) hlt
  · exact strictMonoOn_open_of_ne_zero hK hP isOpen_Iio ordConnected_Iio
      (fun _ h ↦ (hneg _ h).ne) h k hlt
  · exact (hneg y₁ h).trans (hpos y₂ k)
  · linarith [mem_Ioi.mp h, mem_Iio.mp k]
  · exact strictMonoOn_open_of_ne_zero hK hP isOpen_Ioi ordConnected_Ioi
      (fun _ h ↦ (hpos _ h).ne') h k hlt
/-- **Lemma 2.4(c)**: `optTradeSym K γc P y → -∞` as `y → -∞`. -/
theorem tendsto_optTradeSym_atBot {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) : Tendsto (optTradeSym K γc P) atBot atBot := by
  let n := optTradeSym K γc P; obtain ⟨aP, _, _, _, hneg, _, _⟩ := exists_trade_thresholds hK hP
  have hmono := monotone_optTradeSym hK hP; by_contra hnt
  obtain ⟨M, hM⟩ : ∃ M, ∀ N, ∃ y ≤ N, M < n y := by simpa [tendsto_atBot_atBot] using hnt
  have hbdd : BddBelow (range n) :=
    ⟨M, fun _ ⟨y, hy⟩ ↦ let ⟨_, ha, hMa⟩ := hM y; hy ▸ hMa.le.trans (hmono ha)⟩
  have ht := tendsto_atBot_ciInf hmono hbdd; let L := ⨅ y, n y
  have hL : L < 0 := (ciInf_le hbdd (aP - 1)).trans_lt (hneg (aP - 1) (by linarith))
  have hid : Tendsto (fun y : ℝ ↦ y) atBot (𝓝 ((K : ℝ) * γc * L + deriv P L)) :=
    ((tendsto_const_nhds.mul ht).add ((hP.isPriceSchedule.continuousOn_deriv.continuousAt
      (isOpen_compl_singleton.mem_nhds hL.ne)).tendsto.comp ht)).congr'
      ((eventually_lt_atBot aP).mono fun y hy ↦ optTradeSym_foc hK hP (hneg y hy).ne)
  linarith [le_of_tendsto hid (eventually_le_atBot ((K : ℝ) * γc * L + deriv P L - 1))]
/-- **Lemma 2.4(c)**: `optTradeSym K γc P y → +∞` as `y → +∞`. -/
theorem tendsto_optTradeSym_atTop {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) : Tendsto (optTradeSym K γc P) atTop atTop := by
  let n := optTradeSym K γc P; obtain ⟨_, bP, _, _, _, _, hpos⟩ := exists_trade_thresholds hK hP
  have hmono := monotone_optTradeSym hK hP; by_contra hnt
  obtain ⟨M, hM⟩ : ∃ M, ∀ N, ∃ y ≥ N, n y < M := by simpa [tendsto_atTop_atTop] using hnt
  have hbdd : BddAbove (range n) :=
    ⟨M, fun _ ⟨y, hy⟩ ↦ let ⟨_, ha, haM⟩ := hM y; hy ▸ (hmono ha).trans haM.le⟩
  have ht := tendsto_atTop_ciSup hmono hbdd; let L := ⨆ y, n y
  have hL : 0 < L := (hpos (bP + 1) (by linarith)).trans_le (le_ciSup hbdd (bP + 1))
  have hid : Tendsto (fun y : ℝ ↦ y) atTop (𝓝 ((K : ℝ) * γc * L + deriv P L)) :=
    ((tendsto_const_nhds.mul ht).add ((hP.isPriceSchedule.continuousOn_deriv.continuousAt
      (isOpen_compl_singleton.mem_nhds hL.ne')).tendsto.comp ht)).congr'
      ((eventually_gt_atTop bP).mono fun y hy ↦ optTradeSym_foc hK hP (hpos y hy).ne')
  linarith [ge_of_tendsto hid (eventually_ge_atTop ((K : ℝ) * γc * L + deriv P L + 1))]
/-- **Lemma 2.4(c)**: `optTradeSym K γc P y → 0` as `y ↑ aP`. -/
theorem tendsto_optTradeSym_leftThreshold {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {aP : ℝ} (ha : optTradeSym K γc P aP = 0) :
    Tendsto (optTradeSym K γc P) (𝓝[<] aP) (𝓝 0) :=
  ha ▸ (continuous_optTradeSym hK hP).continuousWithinAt
/-- **Lemma 2.4(c)**: `optTradeSym K γc P y → 0` as `y ↓ bP`. -/
theorem tendsto_optTradeSym_rightThreshold {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {bP : ℝ} (hb : optTradeSym K γc P bP = 0) :
    Tendsto (optTradeSym K γc P) (𝓝[>] bP) (𝓝 0) :=
  hb ▸ (continuous_optTradeSym hK hP).continuousWithinAt
/-- **Lemma 2.4(c)**: the image of the active trading set under `optTradeSym` is `ℝ \ {0}`. -/
theorem image_optTradeSym_tradeSet {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) :
    optTradeSym K γc P '' {y : ℝ | optTradeSym K γc P y ≠ 0} = ({0}ᶜ : Set ℝ) := by
  ext m; refine ⟨fun ⟨_, hy, hym⟩ ↦ hym ▸ hy, fun hm ↦ ?_⟩
  obtain ⟨aP, bP, hab, _, _, hzero, _⟩ := exists_trade_thresholds hK hP
  have hcont := continuous_optTradeSym hK hP; have hmono := monotone_optTradeSym hK hP
  rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
  · obtain ⟨yL, hyL⟩ := ((tendsto_optTradeSym_atBot hK hP).eventually
        (eventually_le_atBot m)).exists
    exact (intermediate_value_Icc (not_lt.mp fun h ↦ (hmono h.le).not_gt ((hzero aP
      ⟨le_rfl, hab⟩) ▸ hyL.trans_lt hm_neg)) hcont.continuousOn ⟨hyL, (hzero aP ⟨le_rfl, hab⟩) ▸
      hm_neg.le⟩).elim fun y ⟨_, hy⟩ ↦ ⟨y, by simpa [hy] using hm, hy⟩
  · obtain ⟨yR, hyR⟩ := ((tendsto_optTradeSym_atTop hK hP).eventually
        (eventually_ge_atTop m)).exists
    exact (intermediate_value_Icc (not_lt.mp fun h ↦ (hmono h.le).not_gt ((hzero bP
      ⟨hab, le_rfl⟩) ▸ hm_pos.trans_le hyR)) hcont.continuousOn ⟨(hzero bP ⟨hab, le_rfl⟩) ▸
      hm_pos.le, hyR⟩).elim fun y ⟨_, hy⟩ ↦ ⟨y, by simpa [hy] using hm, hy⟩
/-- **Lemma 2.4 (`\label{lem:adm schedule}`, `July26.tex:214-227`)**: bundled characterization. -/
theorem lem_adm_schedule {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K) (hP : IsAdmissible K γc P) :
    Continuous (optTradeSym K γc P) ∧
      ∃ aP bP : ℝ, aP ≤ bP ∧ {y : ℝ | optTradeSym K γc P y ≠ 0} = Iio aP ∪ Ioi bP ∧
        StrictMonoOn (optTradeSym K γc P) {y : ℝ | optTradeSym K γc P y ≠ 0} ∧
        optTradeSym K γc P '' {y : ℝ | optTradeSym K γc P y ≠ 0} = ({0}ᶜ : Set ℝ) ∧
        Tendsto (optTradeSym K γc P) atBot atBot ∧ Tendsto (optTradeSym K γc P) (𝓝[<] aP) (𝓝 0) ∧
        Tendsto (optTradeSym K γc P) (𝓝[>] bP) (𝓝 0) ∧
        Tendsto (optTradeSym K γc P) atTop atTop := by
  obtain ⟨aP, bP, hab, htrade, _, hzero, _⟩ := exists_trade_thresholds hK hP
  exact ⟨continuous_optTradeSym hK hP, aP, bP, hab, htrade, strictMonoOn_optTradeSym hK hP,
    image_optTradeSym_tradeSet hK hP, tendsto_optTradeSym_atBot hK hP,
    tendsto_optTradeSym_leftThreshold hK hP (hzero aP ⟨le_rfl, hab⟩),
    tendsto_optTradeSym_rightThreshold hK hP (hzero bP ⟨hab, le_rfl⟩),
    tendsto_optTradeSym_atTop hK hP⟩
/-- Left inverse cancellation: `n^P(K γc n + P'(n)) = n` for every `n ≠ 0`. -/
theorem optTradeSym_symMarginal_cancel {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) :
    optTradeSym K γc P ((K : ℝ) * γc * n + deriv P n) = n := by
  obtain ⟨y, hy, rfl⟩ := (image_optTradeSym_tradeSet hK hP).ge hn; rw [optTradeSym_foc hK hP hy]
/-- Right inverse cancellation on `{y | n^P(y) ≠ 0}`. -/
theorem symMarginal_optTradeSym_cancel {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {y : ℝ} (hy : optTradeSym K γc P y ≠ 0) :
    (K : ℝ) * γc * optTradeSym K γc P y + deriv P (optTradeSym K γc P y) = y :=
  optTradeSym_foc hK hP hy
/-- The marginal cost `n ↦ K γc n + P'(n)` is strictly increasing on `ℝ \ {0}`. -/
theorem strictMonoOn_symMarginal {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) :
    StrictMonoOn (fun n : ℝ ↦ (K : ℝ) * γc * n + deriv P n) ({0}ᶜ) := fun n₁ hn₁ n₂ hn₂ hlt ↦ by
  by_contra! hle; linarith [monotone_optTradeSym hK hP hle,
    optTradeSym_symMarginal_cancel hK hP hn₁, optTradeSym_symMarginal_cancel hK hP hn₂]
private lemma strictMonoOn_symMarginal_one {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible 1 γc P) :
    StrictMonoOn (fun n : ℝ ↦ γc * n + deriv P n) ({0}ᶜ) := by
  simpa only [Nat.cast_one, one_mul] using strictMonoOn_symMarginal (K := 1) le_rfl hP
end SymmetricClientLemma24

section SymmetricHessianAndAdmissibility
/-- Symmetric client Hessian matrix `γc * 1 1ᵀ + d * I` (`July26.tex:597`). -/
noncomputable def symHessianMatrix (K : ℕ) (γc d : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  γc • Matrix.of (fun _ _ ↦ 1) + Matrix.diagonal (fun _ ↦ d)
theorem symHessianMatrix_def (K : ℕ) (γc d : ℝ) :
    symHessianMatrix K γc d = γc • Matrix.of (fun _ _ ↦ 1) + Matrix.diagonal (fun _ ↦ d) := by rfl
@[simp, grind =] theorem symHessianMatrix_apply (K : ℕ) (γc d : ℝ) (i j : Fin K) :
    symHessianMatrix K γc d i j = γc + if i = j then d else 0 := by
  simp [symHessianMatrix_def, Matrix.diagonal]
private lemma symHessianMatrix_mulVec_apply (K : ℕ) (γc d : ℝ) (v : Fin K → ℝ) (i : Fin K) :
    (symHessianMatrix K γc d *ᵥ v) i = γc * ∑ j, v j + d * v i := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
private lemma symHessianMatrix_dotProduct_mulVec (K : ℕ) (γc d : ℝ) (v : Fin K → ℝ) :
    v ⬝ᵥ (symHessianMatrix K γc d *ᵥ v) = ∑ k, v k * (d * v k) + γc * (∑ k, v k) * ∑ k, v k := by
  simp only [dotProduct, symHessianMatrix_mulVec_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]; ring
/-- Constant vectors are eigenvectors of `symHessianMatrix K γc d` with eigenvalue `K γc + d`. -/
theorem symHessianMatrix_mulVec_const (K : ℕ) (γc d c : ℝ) :
    symHessianMatrix K γc d *ᵥ (fun _ ↦ c) = fun _ ↦ ((K : ℝ) * γc + d) * c := by
  ext i; simp [symHessianMatrix_mulVec_apply]; ring
/-- Zero-sum vectors are eigenvectors of `symHessianMatrix K γc d` with eigenvalue `d`. -/
theorem symHessianMatrix_mulVec_sum_zero {K : ℕ} (γc d : ℝ) {v : Fin K → ℝ}
    (hv : ∑ k, v k = 0) : symHessianMatrix K γc d *ᵥ v = d • v := by
  ext i; simp [symHessianMatrix_mulVec_apply, hv]
/-- Second-order condition (`July26.tex:597`): `symHessianMatrix K γc (P''(n))` is PSD. -/
theorem posSemidef_symHessianMatrix_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) :
    (symHessianMatrix K γc (deriv (deriv P) n)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [eq_comm]) fun v ↦ ?_
  let y := (K : ℝ) * γc * n + deriv P n; let δ := |n| / (1 + ∑ k, |v k|)
  let φ (t : ℝ) := clientPayoffSym K γc P y (fun k ↦ n + t * v k)
  let φ' (t : ℝ) :=
    y * (∑ k, v k) - ∑ k, v k * deriv P (n + t * v k) - γc * (∑ k, v k) * ∑ k, (n + t * v k)
  have hδ : 0 < δ := by positivity
  have hnz (t : ℝ) (ht : t ∈ Ioo (-δ) δ) (k : Fin K) : n + t * v k ≠ 0 := fun hz ↦ by
    have h1 : |t * v k| ≤ δ * ∑ j, |v j| := (abs_mul t _).symm ▸ mul_le_mul (abs_lt.mpr ht).le
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ k)) (abs_nonneg _) hδ.le
    have h2 := mul_lt_mul_of_pos_left (lt_one_add (∑ j, |v j|)) hδ
    rw [div_mul_cancel₀ _ (by positivity), eq_neg_of_add_eq_zero_left hz, abs_neg] at h2; linarith
  have ha (t : ℝ) (k : Fin K) : HasDerivAt (fun s ↦ n + s * v k) (v k) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (v k)).const_add n
  have hφ (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : HasDerivAt φ (φ' t) t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ ha t k
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ by
      simpa only [Function.comp_def, mul_comm] using
        (hP.isPriceSchedule.differentiableAt (hnz t ht k)).hasDerivAt.comp t (ha t k)
    simpa only [φ, φ', clientPayoffSym_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      show (γc / 2) * (2 * (∑ k, (n + t * v k)) * ∑ k, v k) =
        γc * (∑ k, v k) * ∑ k, (n + t * v k) by ring] using
      ((hs.const_mul y).fun_sub h2).fun_sub ((hs.fun_pow 2).const_mul (γc / 2))
  have hφ' : HasDerivAt φ' (-(v ⬝ᵥ symHessianMatrix K γc (deriv (deriv P) n) *ᵥ v)) 0 := by
    have hdp := ((hP.isPriceSchedule.contDiffOn_deriv.differentiableOn
      one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hn)).hasDerivAt
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ by
      simpa only [Function.comp_def, zero_mul, add_zero] using
        ((by simpa using hdp : HasDerivAt (deriv P) (deriv (deriv P) n) (n + 0 * v k)).comp 0
          (ha 0 k)).const_mul (v k)
    convert ((hasDerivAt_const (0 : ℝ) (y * ∑ k, v k)).fun_sub h2).fun_sub
      ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ ha 0 k).const_mul (γc * ∑ k, v k))
      using 1; rw [symHessianMatrix_dotProduct_mulVec]; ring
  have hmax_φ : IsMaxOn φ univ 0 := fun t _ ↦ by
    simpa only [φ, zero_mul, add_zero, Set.mem_ofPred_eq] using optTradeSym_symMarginal_cancel
      hK hP hn ▸ hP.isMaxOn_optTradeSym hK y (mem_univ (fun k ↦ n + t * v k))
  simpa only [star_trivial] using neg_nonpos.mp (nonpos_second_deriv_of_isMaxOn hδ hmax_φ hφ hφ')
/-- **Second-order condition (`July26.tex:599`)**: for `K ≥ 2` and `n ≠ 0`, `0 ≤ P''(n)`. -/
theorem nonneg_secondDeriv_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K)
    (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) : 0 ≤ deriv (deriv P) n := by
  let d := deriv (deriv P) n; let k0 : Fin K := ⟨0, by omega⟩; let k1 : Fin K := ⟨1, by omega⟩
  let v : Fin K → ℝ := fun k ↦ (if k = k0 then 1 else 0) - (if k = k1 then 1 else 0)
  have hdot : v ⬝ᵥ (symHessianMatrix K γc d *ᵥ v) = 2 * d := by
    rw [symHessianMatrix_mulVec_sum_zero γc _ (by simp [v, Finset.sum_sub_distrib])]
    have hsq (k : Fin K) : v k * (d * v k) =
        (if k = k0 then d else 0) + (if k = k1 then d else 0) := by
      by_cases h0 : k = k0 <;> by_cases h1 : k = k1 <;> simp_all [v, k0, k1]
    simp [dotProduct, hsq, Finset.sum_add_distrib, two_mul]
  linarith [show 0 ≤ v ⬝ᵥ (symHessianMatrix K γc d *ᵥ v) by simpa using
    (posSemidef_symHessianMatrix_of_isAdmissible (by omega) hP hn).dotProduct_mulVec_nonneg v]
private lemma sum_swap_two_eq {K : ℕ} {k0 k1 : Fin K} (hk01 : k0 ≠ k1) {n₁ n₂ nbar : ℝ}
    (g : ℝ → ℝ) (hg : g n₁ + g n₂ = 2 * g nbar) : ∑ k : Fin K,
      g (if k = k0 then n₁ else if k = k1 then n₂ else nbar) = ∑ _k : Fin K, g nbar := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp [show ∀ k : Fin K, g (if k = k0 then n₁ else if k = k1 then n₂ else nbar) - g nbar =
    (if k = k0 then g n₁ - g nbar else 0) + (if k = k1 then g n₂ - g nbar else 0) from
    fun k ↦ by split_ifs <;> simp_all, Finset.sum_add_distrib]; linarith
private lemma strictConvexOn_of_isAdmissible_two_le {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K)
    (hP : IsAdmissible K γc P) : StrictConvexOn ℝ Set.univ P := by
  have hPs := hP.isPriceSchedule
  have hmono {s : Set ℝ} (hcv : Convex ℝ s) (hnz : s ⊆ ({0}ᶜ)) : MonotoneOn (deriv P) s :=
    monotoneOn_of_deriv_nonneg hcv (hPs.continuousOn_deriv.mono hnz) (fun _ hx ↦
      ((hPs.contDiffOn_deriv.differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds (hnz (interior_subset hx)))).differentiableWithinAt)
      fun _ hx ↦ nonneg_secondDeriv_of_isAdmissible hK hP (hnz (interior_subset hx))
  have hmp := hmono (convex_Ioi 0) fun _ h ↦ (mem_Ioi.mp h).ne'
  have hmn := hmono (convex_Iio 0) fun _ h ↦ (mem_Iio.mp h).ne
  have hno_flat {n₁ n₂ : ℝ} (hlt : n₁ < n₂) (hs : 0 < n₁ ∨ n₂ < 0) : deriv P n₁ < deriv P n₂ := by
    refine lt_of_le_of_ne (hs.elim (fun h ↦ hmp h (h.trans hlt) hlt.le) fun h ↦
      hmn (hlt.trans h) h hlt.le) fun heq ↦ ?_
    let nbar := (n₁ + n₂) / 2; have hnbar : nbar ≠ 0 := by dsimp [nbar]; rcases hs <;> linarith
    have hseg {a b : ℝ} (ha : n₁ ≤ a) (hab : a < b) (hb : b ≤ n₂) :
        P b - P a = deriv P n₁ * (b - a) := by
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P hab hPs.continuous.continuousOn fun t ht ↦
        (hPs.differentiableAt (by rcases hs <;> linarith [ht.1, ht.2])).differentiableWithinAt
      have hnc := ha.trans_lt hc.1; have hcn : c < n₂ := hc.2.trans_le hb
      rw [← (le_antisymm (heq ▸ hs.elim (fun h ↦ hmp (h.trans hnc) (h.trans hlt) (le_of_lt hcn))
        fun h ↦ hmn (lt_trans hcn h) h (le_of_lt hcn)) (hs.elim (fun h ↦ hmp h (h.trans hnc)
        hnc.le) fun h ↦ hmn (hlt.trans h) (lt_trans hcn h) hnc.le) : deriv P c = deriv P n₁),
        hce, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    have hbar : n₁ < nbar ∧ nbar < n₂ := by dsimp [nbar]; constructor <;> linarith
    have h1 := hseg (a := n₁) (b := nbar) le_rfl hbar.1 hbar.2.le
    have h2 := hseg (a := nbar) (b := n₂) hbar.1.le hbar.2 le_rfl
    have hP_mid : P n₁ + P n₂ = 2 * P nbar := by
      rw [show nbar - n₁ = n₂ - nbar by dsimp [nbar]; ring] at h1; linarith
    let y := (K : ℝ) * γc * nbar + deriv P nbar; let k0 : Fin K := ⟨0, by omega⟩
    let w : Fin K → ℝ := fun k ↦ if k = k0 then n₁ else if k = ⟨1, by omega⟩ then n₂ else nbar
    have heq_J : clientPayoffSym K γc P y w = clientPayoffSym K γc P y (fun _ ↦ nbar) := by
      have hw_sum : ∑ k : Fin K, w k = ∑ _ : Fin K, nbar :=
        sum_swap_two_eq (by simp [k0, Fin.ext_iff]) id (by dsimp [nbar]; ring)
      have hPw_sum : ∑ k : Fin K, P (w k) = ∑ _ : Fin K, P nbar :=
        sum_swap_two_eq (by simp [k0, Fin.ext_iff]) P hP_mid
      rw [clientPayoffSym_apply, clientPayoffSym_apply, hw_sum, hPw_sum]
    have hy_eq := optTradeSym_symMarginal_cancel (by omega : 1 ≤ K) hP hnbar
    have hw0 := hP.optTradeSym_eq_of_isMaxOn (by omega)
      (fun u hu ↦ by rw [heq_J, ← hy_eq]; exact hP.isMaxOn_optTradeSym (by omega) y hu) k0
    dsimp [w, y] at hw0; rw [hy_eq] at hw0; dsimp [nbar] at hw0; linarith
  have hcross : ∀ t < 0, ∀ s > 0, deriv P t ≤ deriv P s := fun t ht s hs ↦ by
    obtain ⟨aP, bP, hab, _, _, hzero, _⟩ := exists_trade_thresholds (by omega : 1 ≤ K) hP
    have h0 (n : ℝ) : aP * n - P n - ((K : ℝ) * γc / 2) * n ^ 2 ≤ 0 := by
      simpa [hzero aP ⟨le_rfl, hab⟩, hPs.map_zero] using
        hP.optTradeSym_isMaxOn_scalar (by omega : 1 ≤ K) aP (mem_univ n)
    have hql (S : Set ℝ) : Tendsto (fun x ↦ aP - ((K : ℝ) * γc / 2) * x) (𝓝[S] 0) (𝓝 aP) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (continuousWithinAt_id (s := S) (x := 0)))
    refine le_trans (ge_of_tendsto (hql _) (eventually_of_mem (Ioo_mem_nhdsLT ht) fun x hx ↦ ?_))
      (le_of_tendsto (hql _) (eventually_of_mem (Ioo_mem_nhdsGT hs) fun x hx ↦ ?_))
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P hx.2 hPs.continuous.continuousOn
        fun u hu ↦ (hPs.differentiableAt hu.2.ne).differentiableWithinAt
      rw [hPs.map_zero, zero_sub, zero_sub, neg_div_neg_eq] at hce
      linarith [(div_le_iff_of_neg hx.2).mpr (by nlinarith [h0 x] :
        (aP - ((K : ℝ) * γc / 2) * x) * x ≤ P x), hno_flat (hx.1.trans hc.1) (Or.inr hc.2)]
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P hx.1 hPs.continuous.continuousOn
        fun u hu ↦ (hPs.differentiableAt hu.1.ne').differentiableWithinAt
      rw [hPs.map_zero, sub_zero, sub_zero] at hce
      linarith [(le_div_iff₀ hx.1).mpr (by nlinarith [h0 x] : (aP - ((K : ℝ) * γc / 2) * x) * x
        ≤ P x), hno_flat (hc.2.trans hx.2) (Or.inl hc.1)]
  exact strictConvexOn_univ_of_halfLines hPs.continuous (fun _ hn ↦ hPs.differentiableAt hn)
    (fun _ _ _ hy hxy ↦ hno_flat hxy (Or.inr hy))
    (fun _ hx _ _ hxy ↦ hno_flat hxy (Or.inl hx)) hcross
/-- **Lemma 2.5(a) (`\label{lem:schedules:hom}`, `July26.tex:235, 595-616`)**: for `K ≥ 2` and
`γc > 0`, `P` is admissible iff it is a strictly convex price schedule on `ℝ`. -/
theorem isAdmissible_two_le_iff {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) :
    IsAdmissible K γc P ↔ IsPriceSchedule P ∧ StrictConvexOn ℝ Set.univ P := by
  refine ⟨fun hP ↦ ⟨hP.isPriceSchedule, strictConvexOn_of_isAdmissible_two_le hK hP⟩, ?_⟩
  rintro ⟨hPs, hconv⟩; refine isAdmissible_iff.mpr ⟨hPs, fun y ↦ ?_⟩
  have hsum_sc : StrictConvexOn ℝ Set.univ (fun v : Fin K → ℝ ↦ ∑ k, P (v k)) :=
    ⟨convex_univ, fun v _ w _ hvw a b ha hb hab ↦ let ⟨k₀, hk₀⟩ := Function.ne_iff.mp hvw
      by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_add_distrib] using Finset.sum_lt_sum (fun k _ ↦ hconv.convexOn.2 (mem_univ _)
        (mem_univ _) ha.le hb.le hab) ⟨k₀, Finset.mem_univ k₀,
        hconv.2 (mem_univ _) (mem_univ _) hk₀ ha hb hab⟩⟩
  let L : (Fin K → ℝ) →ₗ[ℝ] ℝ := ⟨⟨fun v ↦ ∑ k, v k, fun _ _ ↦ Finset.sum_add_distrib⟩,
    fun _ _ ↦ by simp [Finset.mul_sum, smul_eq_mul]⟩
  have hobj_sc : StrictConcaveOn ℝ Set.univ (clientPayoffSym K γc P y) :=
    (show clientPayoffSym K γc P y = (y • L : (Fin K → ℝ) → ℝ) - fun v : Fin K → ℝ ↦
      (∑ k, P (v k)) + (γc / 2) * (∑ k, v k) ^ 2 from funext fun v ↦ by simp [L]; ring) ▸
    ((y • L).concaveOn convex_univ).sub_strictConvexOn (hsum_sc.add_convexOn
      (((strictConvexOn_const_mul_sq (half_pos hγc)).convexOn).comp_linearMap L))
  set m := (deriv P (-1) + deriv P 1) / 2; set δ := (deriv P 1 - deriv P (-1)) / 2
  have hδ : 0 < δ := by
    have hlt := (hconv.deriv_lt_slope (mem_univ (-1)) (mem_univ 1) (by norm_num)
      (hPs.differentiableAt (by norm_num))).trans (hconv.slope_lt_deriv (mem_univ (-1))
      (mem_univ 1) (by norm_num) (hPs.differentiableAt (by norm_num)))
    dsimp [δ]; linarith
  let C := max (-(P (-1) + deriv P (-1))) (-(P 1 - deriv P 1))
  have hP_lin (n : ℝ) : m * n + δ * |n| - C ≤ P n := by
    rcases le_or_gt n 0 with hn | hn
    · have ht := convexOn_tangent_le hconv.convexOn (-1) (hPs.differentiableAt (by norm_num)) n
      rw [abs_of_nonpos hn]; dsimp [m, δ]; linarith [(le_max_left _ _ : _ ≤ C)]
    · have ht := convexOn_tangent_le hconv.convexOn 1 (hPs.differentiableAt (by norm_num)) n
      rw [abs_of_pos hn]; dsimp [m, δ]; linarith [(le_max_right _ _ : _ ≤ C)]
  have hcoerc (v : Fin K → ℝ) :
      clientPayoffSym K γc P y v ≤ (y - m) ^ 2 / (2 * γc) + (K : ℝ) * C - δ * ∑ k, |v k| := by
    have hPsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun k _ ↦ hP_lin (v k)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, clientPayoffSym_apply] at hPsum ⊢
    linarith [quad_upper_bound hγc (∑ k, v k) (y - m)]
  set R := max 0 (((y - m) ^ 2 / (2 * γc) + (K : ℝ) * C + 1) / δ)
  have hR : 0 ≤ R := le_max_left _ _
  let B : Set (Fin K → ℝ) := pi univ fun _ ↦ Icc (-R) R
  have h0_mem : (0 : Fin K → ℝ) ∈ B := fun _ _ ↦ ⟨neg_nonpos.mpr hR, hR⟩
  have hcont_J : Continuous (clientPayoffSym K γc P y) :=
    have hS := continuous_sum_apply id continuous_id (K := K)
    (funext (clientPayoffSym_apply K γc P y)).symm ▸ ((continuous_const.mul hS).sub
      (continuous_sum_apply P hPs.continuous)).sub (continuous_const.mul (hS.pow 2))
  obtain ⟨vstar, _, hvstar_max⟩ := (isCompact_univ_pi fun _ ↦
    isCompact_Icc).exists_isMaxOn ⟨0, h0_mem⟩ hcont_J.continuousOn
  have hvstar_glob : IsMaxOn (clientPayoffSym K γc P y) univ vstar := fun v _ ↦ by
    by_cases hvB : v ∈ B; · exact hvstar_max hvB
    obtain ⟨k, hk⟩ : ∃ k : Fin K, R < |v k| := by
      by_contra! hle; exact hvB fun k _ ↦ abs_le.mp (hle k)
    dsimp only [Set.mem_ofPred_eq]
    linarith [hcoerc v, (by simpa [hPs.map_zero] using hvstar_max h0_mem :
        (0 : ℝ) ≤ clientPayoffSym K γc P y vstar), mul_lt_mul_of_pos_left (((le_max_right 0
      _).trans_lt hk).trans_le (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j))
      (Finset.mem_univ k))) hδ, mul_div_cancel₀ ((y - m) ^ 2 / (2 * γc) + (K : ℝ) * C + 1)
      hδ.ne']
  exact ⟨vstar, hvstar_glob, fun w hw ↦
    hobj_sc.eq_of_isMaxOn hw hvstar_glob (mem_univ w) (mem_univ vstar)⟩
/-- **Lemma 2.5(b) (`\label{lem:schedules:hom}`)**: admissibility criterion for `K = 1`. -/
theorem isAdmissible_one_iff {γc : ℝ} {P : ℝ → ℝ} : IsAdmissible 1 γc P ↔ IsPriceSchedule P ∧
    StrictConvexOn ℝ Set.univ (fun n ↦ (γc / 2) * n ^ 2 + P n) ∧
    Tendsto (fun n ↦ γc * n + deriv P n) atBot atBot ∧
    Tendsto (fun n ↦ γc * n + deriv P n) atTop atTop := by
  let Q : ℝ → ℝ := fun n ↦ (γc / 2) * n ^ 2 + P n; constructor
  · intro hP; have hPs := hP.isPriceSchedule; have hsm := strictMonoOn_symMarginal_one hP
    have hQd {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a < b) : deriv Q a < deriv Q b := by
      rw [(hasDerivAt_symQ hPs ha).deriv, (hasDerivAt_symQ hPs hb).deriv]; exact hsm ha hb hab
    have hQ_conv : StrictConvexOn ℝ Set.univ Q := strictConvexOn_univ_of_halfLines
      ((continuous_const.mul (continuous_pow 2)).add hPs.continuous) (fun _ hn ↦
      (hasDerivAt_symQ hPs hn).differentiableAt) (fun _ hx _ hy ↦ hQd (mem_Iio.mp hx).ne
      (mem_Iio.mp hy).ne) (fun _ hx _ hy ↦ hQd (mem_Ioi.mp hx).ne' (mem_Ioi.mp hy).ne')
      fun _ ht _ hs ↦ (hQd ht.ne hs.ne' (ht.trans hs)).le
    obtain ⟨aP, bP, _, _, hneg, _, hpos⟩ := exists_trade_thresholds (K := 1) le_rfl hP
    refine ⟨hPs, hQ_conv, tendsto_atBot_atBot.mpr fun M ↦ ?_, tendsto_atTop_atTop.mpr fun M ↦ ?_⟩
    · let n₀ := optTradeSym 1 γc P (min M (aP - 1))
      have hn₀ : n₀ < 0 := hneg _ ((min_le_right _ _).trans_lt (by linarith))
      exact ⟨n₀, fun n hn ↦ (hsm.monotoneOn (hn.trans_lt hn₀).ne hn₀.ne hn).trans
        ((by simpa using optTradeSym_foc (K := 1) le_rfl hP hn₀.ne :
          γc * n₀ + deriv P n₀ = _).le.trans (min_le_left _ _))⟩
    · let n₀ := optTradeSym 1 γc P (max M (bP + 1))
      have hn₀ : 0 < n₀ := hpos _ ((by linarith : bP < bP + 1).trans_le (le_max_right _ _))
      exact ⟨n₀, fun n hn ↦ (le_max_left _ _).trans ((show γc * n₀ + deriv P n₀ = max M (bP + 1)
        from by simpa using optTradeSym_foc (K := 1) le_rfl hP hn₀.ne').symm.le.trans
        (hsm.monotoneOn hn₀.ne' (hn₀.trans_le hn).ne' hn))⟩
  · rintro ⟨hPs, hQ_conv, hbot, htop⟩; refine isAdmissible_iff.mpr ⟨hPs, fun y ↦ ?_⟩
    obtain ⟨n₁, _, hn₁_top⟩ :=
      ((eventually_ge_atTop (1 : ℝ)).and (htop.eventually (eventually_ge_atTop (y + 1)))).exists
    obtain ⟨n₂, _, hn₂_bot⟩ :=
      ((eventually_le_atBot (-1 : ℝ)).and (hbot.eventually (eventually_le_atBot (y - 1)))).exists
    let obj : ℝ → ℝ := fun n ↦ y * n - Q n
    obtain ⟨nstar, _, hnstar_max⟩ := (isCompact_Icc (a := n₂) (b := n₁)).exists_isMaxOn
      ⟨n₂, le_rfl, by linarith⟩ ((continuous_const.mul continuous_id).sub
        ((continuous_const.mul (continuous_pow 2)).add hPs.continuous)).continuousOn
    have htan (n x₀ : ℝ) (hx₀ : x₀ ≠ 0) :
        obj n ≤ obj x₀ + (y - (γc * x₀ + deriv P x₀)) * (n - x₀) := by
      have hd := hasDerivAt_symQ (γc := γc) hPs hx₀
      have hs := convexOn_tangent_le hQ_conv.convexOn x₀ hd.differentiableAt n
      rw [hd.deriv] at hs; dsimp only [obj, Q] at *; linarith
    have hnstar_glob : IsMaxOn obj univ nstar := fun n _ ↦
      if hlt : n < n₂ then (by nlinarith [htan n n₂ (by linarith)] : obj n ≤ obj n₂).trans
        (hnstar_max ⟨le_rfl, by linarith⟩)
      else if hgt : n₁ < n then (by nlinarith [htan n n₁ (by linarith)] : obj n ≤ obj n₁).trans
        (hnstar_max ⟨by linarith, le_rfl⟩)
      else hnstar_max ⟨not_lt.mp hlt, not_lt.mp hgt⟩
    have hobj_sc : StrictConcaveOn ℝ Set.univ obj :=
      (show obj = (LinearMap.mul ℝ ℝ y : ℝ → ℝ) - Q from by ext n; simp [obj]) ▸
        ((LinearMap.mul ℝ ℝ y).concaveOn convex_univ).sub_strictConvexOn hQ_conv
    have hval (w : Fin 1 → ℝ) : clientPayoffSym 1 γc P y w = obj (w 0) := by simp [obj, Q]; ring
    refine ⟨fun _ ↦ nstar,
      fun v _ ↦ by simpa only [hval, Set.mem_ofPred_eq] using hnstar_glob (mem_univ (v 0)),
      fun w hw ↦ funext fun k ↦ Subsingleton.elim k 0 ▸ hobj_sc.eq_of_isMaxOn
        (fun m _ ↦ by simpa only [hval, Set.mem_ofPred_eq] using hw (mem_univ (fun _ ↦ m)))
        hnstar_glob (mem_univ _) (mem_univ _)⟩
end SymmetricHessianAndAdmissibility

section Remark26
private lemma neg_quad_isAdmissible_one {c γc : ℝ} (hc : 2 * c < γc) :
    IsAdmissible 1 γc (fun n ↦ -(c * n ^ 2)) := by
  have h0 : 0 < γc - 2 * c := by linarith
  have hq (n : ℝ) : γc * n + deriv (fun t : ℝ ↦ -(c * t ^ 2)) n = (γc - 2 * c) * n := by
    linarith [(hasDerivAt_quad c n).fun_neg.deriv]
  exact isAdmissible_one_iff.mpr ⟨isPriceSchedule_iff.mpr ⟨(continuous_const.mul
    (continuous_pow 2)).neg, by simp, (contDiff_const.mul (contDiff_id.pow 2)).neg.contDiffOn⟩,
    (show (fun n : ℝ ↦ (γc / 2) * n ^ 2 + -(c * n ^ 2)) = fun n ↦ ((γc - 2 * c) / 2) *
      n ^ 2 from funext fun _ ↦ by ring) ▸ strictConvexOn_const_mul_sq (half_pos h0),
    by simpa only [hq, id] using (tendsto_id (α := ℝ)).const_mul_atBot h0,
    by simpa only [hq, id] using (tendsto_id (α := ℝ)).const_mul_atTop h0⟩
/-- **Remark 2.6(a) (`July26.tex:242`)**: any `K ≥ 2` admissible `P` is admissible for `K = 1`. -/
theorem isAdmissible_one_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K)
    (hγc : 0 < γc) (hP : IsAdmissible K γc P) : IsAdmissible 1 γc P := by
  obtain ⟨hPs, hconv⟩ := (isAdmissible_two_le_iff hK hγc).mp hP
  have hd {a b : ℝ} (hab : a ≤ b) (ha : a ≠ 0) (hb : b ≠ 0) : deriv P a ≤ deriv P b :=
    hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ ((hconv.deriv_lt_slope (mem_univ a)
      (mem_univ b) h (hPs.differentiableAt ha)).trans (hconv.slope_lt_deriv (mem_univ a)
      (mem_univ b) h (hPs.differentiableAt hb))).le
  refine isAdmissible_one_iff.mpr ⟨hPs,
    (strictConvexOn_const_mul_sq (half_pos hγc)).convexOn.add_strictConvexOn hconv,
    tendsto_atBot_atBot.mpr fun M ↦ ⟨min (-1) ((M - deriv P (-1)) / γc), fun n hn ↦ by
      linarith [(le_div_iff₀' hγc).mp (hn.trans (min_le_right _ _)), hd (hn.trans
        (min_le_left _ _)) (by linarith [hn.trans (min_le_left _ _)]) (by norm_num)]⟩,
    tendsto_atTop_atTop.mpr fun M ↦ ⟨max 1 ((M - deriv P 1) / γc), fun n hn ↦ by
      linarith [(div_le_iff₀' hγc).mp ((le_max_right _ _).trans hn), hd ((le_max_left _ _).trans
        hn) (by norm_num) (by linarith [(le_max_left _ _).trans hn])]⟩⟩
/-- **Remark 2.6(a)-(b) (`July26.tex:242-243`)**: for any `γc > 0`, there exists a strictly
concave price schedule admissible for `K = 1` dealer, hence inadmissible for all `K ≥ 2`. -/
theorem exists_isAdmissible_one_strictConcave {γc : ℝ} (hγc : 0 < γc) :
    ∃ P : ℝ → ℝ, IsAdmissible 1 γc P ∧ StrictConcaveOn ℝ Set.univ P ∧
      ∀ K ≥ 2, ¬ IsAdmissible K γc P := by
  let P : ℝ → ℝ := fun n ↦ -((γc / 4) * n ^ 2); have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hConc : StrictConcaveOn ℝ Set.univ P := (show P = -(fun n : ℝ ↦ (γc / 4) * n ^ 2) from
    rfl) ▸ neg_strictConcaveOn_iff.mpr (strictConvexOn_const_mul_sq (by positivity))
  refine ⟨P, neg_quad_isAdmissible_one (c := γc / 4) (γc := γc) (by linarith), hConc,
    fun K hK hAdmK ↦ ?_⟩
  linarith [((isAdmissible_two_le_iff hK hγc).mp hAdmK).2.2 (mem_univ 0) (mem_univ 1) zero_ne_one
    hp hp (by norm_num), hConc.2 (mem_univ 0) (mem_univ 1) zero_ne_one hp hp (by norm_num)]
/-- **Remark 2.6(b)**: monopolistic admissibility is monotone in client risk aversion `γc`. -/
theorem isAdmissible_one_mono_gamma {γc1 γc2 : ℝ} {P : ℝ → ℝ} (h12 : γc1 ≤ γc2)
    (hP : IsAdmissible 1 γc1 P) : IsAdmissible 1 γc2 P := by
  obtain ⟨hPs, hQ1, hbot1, htop1⟩ := isAdmissible_one_iff.mp hP
  refine isAdmissible_one_iff.mpr ⟨hPs, (show (fun n : ℝ ↦ (γc2 / 2) * n ^ 2 + P n) =
    (fun n ↦ ((γc2 - γc1) / 2) * n ^ 2) + fun n ↦ (γc1 / 2) * n ^ 2 + P n from funext fun _ ↦
    by simp only [Pi.add_apply]; ring) ▸ (((Even.strictConvexOn_pow (n := 2) even_two
    (by decide)).convexOn).smul (by linarith)).add_strictConvexOn hQ1,
    tendsto_atBot_atBot.mpr fun M ↦ let ⟨N, hN⟩ := tendsto_atBot_atBot.mp hbot1 M; ⟨min N 0,
      fun n hn ↦ by nlinarith [hN n (hn.trans (min_le_left _ _)), hn.trans (min_le_right _ _)]⟩,
    tendsto_atTop_atTop.mpr fun M ↦ let ⟨N, hN⟩ := tendsto_atTop_atTop.mp htop1 M; ⟨max N 0,
      fun n hn ↦ by nlinarith [hN n ((le_max_left _ _).trans hn), (le_max_right _ _).trans hn]⟩⟩
/-- **Remark 2.6(b)**: higher `γc` strictly enlarges admissible monopoly schedules (`K = 1`). -/
theorem exists_isAdmissible_one_strict_gamma {γc1 γc2 : ℝ} (h12 : γc1 < γc2) :
    ∃ P : ℝ → ℝ, IsAdmissible 1 γc2 P ∧ ¬ IsAdmissible 1 γc1 P := by
  let P : ℝ → ℝ := fun n ↦ -(((γc1 + γc2) / 4) * n ^ 2)
  refine ⟨P, neg_quad_isAdmissible_one (c := (γc1 + γc2) / 4) (γc := γc2) (by linarith),
    fun hBad ↦ ?_⟩
  obtain ⟨_, hQ1, _⟩ := isAdmissible_one_iff.mp hBad; have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hlt := hQ1.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one hp hp (by norm_num)
  simp only [P, smul_eq_mul] at hlt; nlinarith
end Remark26

section MonopolyEstimates
/-- Left derivative limit `P'(0-)` exists for an admissible monopoly schedule (`K = 1`). -/
theorem tendsto_deriv_left_zero_of_isAdmissible_one {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible 1 γc P) :
    Tendsto (deriv P) (𝓝[<] 0) (𝓝 (limUnder (𝓝[<] 0) (deriv P))) := by
  let q : ℝ → ℝ := fun n ↦ γc * n + deriv P n; have hsm := strictMonoOn_symMarginal_one hP
  have hd : Tendsto (deriv P) (𝓝[<] 0) (𝓝 (sSup (q '' Iio 0))) := by
    simpa only [q, add_sub_cancel_left, mul_zero, sub_zero, id] using
      ((hsm.monotoneOn.mono fun _ h ↦ (mem_Iio.mp h).ne).tendsto_nhdsLT ⟨q 1, fun _ ⟨t, ht, e⟩ ↦
        e ▸ (hsm (mem_Iio.mp ht).ne one_ne_zero ((mem_Iio.mp ht).trans zero_lt_one)).le⟩).sub
        ((tendsto_const_nhds (x := γc)).mul (continuousWithinAt_id (x := 0)))
  rwa [hd.limUnder_eq]
/-- Right derivative limit `P'(0+)` exists for an admissible monopoly schedule (`K = 1`). -/
theorem tendsto_deriv_right_zero_of_isAdmissible_one {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible 1 γc P) :
    Tendsto (deriv P) (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) (deriv P))) := by
  let q : ℝ → ℝ := fun n ↦ γc * n + deriv P n; have hsm := strictMonoOn_symMarginal_one hP
  have hd : Tendsto (deriv P) (𝓝[>] 0) (𝓝 (sInf (q '' Ioi 0))) := by
    simpa only [q, add_sub_cancel_left, mul_zero, sub_zero, id] using
      ((hsm.monotoneOn.mono fun _ h ↦ (mem_Ioi.mp h).ne').tendsto_nhdsGT ⟨q (-1),
        fun _ ⟨t, ht, e⟩ ↦ e ▸ (hsm (by norm_num) (mem_Ioi.mp ht).ne'
          (by linarith [mem_Ioi.mp ht])).le⟩).sub ((tendsto_const_nhds (x := γc)).mul
        (continuousWithinAt_id (x := 0)))
  rwa [hd.limUnder_eq]
private lemma tendsto_symMarginal_within {γc : ℝ} {P : ℝ → ℝ} {s : Set ℝ}
    (h : Tendsto (deriv P) (𝓝[s] 0) (𝓝 (limUnder (𝓝[s] 0) (deriv P)))) :
    Tendsto (fun n ↦ γc * n + deriv P n) (𝓝[s] 0) (𝓝 (limUnder (𝓝[s] 0) (deriv P))) := by
  simpa only [mul_zero, zero_add, id] using ((tendsto_const_nhds (x := γc)).mul
    (continuousWithinAt_id (s := s) (x := 0))).add h
/-- For an admissible monopoly schedule (`K = 1`), `P'(0-) ≤ P'(0+)`. -/
theorem limUnder_deriv_left_le_right_of_isAdmissible_one {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible 1 γc P) :
    limUnder (𝓝[<] 0) (deriv P) ≤ limUnder (𝓝[>] 0) (deriv P) :=
  ge_of_tendsto (tendsto_symMarginal_within (tendsto_deriv_right_zero_of_isAdmissible_one hP))
    (eventually_nhdsWithin_of_forall fun _ hs ↦ le_of_tendsto (tendsto_symMarginal_within
      (tendsto_deriv_left_zero_of_isAdmissible_one hP)) (eventually_nhdsWithin_of_forall
      fun _ ht ↦ ((strictMonoOn_symMarginal_one hP) (mem_Iio.mp ht).ne (mem_Ioi.mp hs).ne'
        ((mem_Iio.mp ht).trans hs)).le))
/-- **Lemma A.2(1) (`\label{eq:lem:schedule:1:estimate}`)**: sharp & repaired `K = 1` bounds. -/
theorem lem_schedule_1_estimate {γc : ℝ} {P : ℝ → ℝ} (hγc : 0 < γc)
    (hP : IsAdmissible 1 γc P) (y : ℝ) :
    let n := optTradeSym 1 γc P y
    let p0m := limUnder (𝓝[<] 0) (deriv P)
    let p0p := limUnder (𝓝[>] 0) (deriv P)
    (n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) - (γc / 2) * n ^ 2 ≤ P n) ∧
    (n * ((p0m + p0p) / 2) - (γc / 2) * n ^ 2 ≤ P n) ∧
    (-|((p0m + p0p) / 2)| * |n| - (γc / 2) * n ^ 2 ≤ P n) ∧
    (P n ≤ y ^ 2 / (2 * γc)) := by
  dsimp only; set n := optTradeSym 1 γc P y; set p0m := limUnder (𝓝[<] 0) (deriv P)
  set p0p := limUnder (𝓝[>] 0) (deriv P); have hPs := hP.isPriceSchedule
  let q : ℝ → ℝ := fun t ↦ γc * t + deriv P t; let Q : ℝ → ℝ := fun t ↦ (γc / 2) * t ^ 2 + P t
  have hQ0 : Q 0 = 0 := by simp [Q, hPs.map_zero]
  have hQ_cont : Continuous Q := (continuous_const.mul (continuous_pow 2)).add hPs.continuous
  have hsm := strictMonoOn_symMarginal_one hP
  have hup : P n ≤ y ^ 2 / (2 * γc) := by
    have h0 := hP.optTradeSym_isMaxOn_scalar (K := 1) le_rfl y (mem_univ 0)
    simp [hPs.map_zero] at h0; linarith [quad_upper_bound hγc n y]
  suffices h : n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) - (γc / 2) * n ^ 2 ≤ P n from
    ⟨h, by nlinarith [h, limUnder_deriv_left_le_right_of_isAdmissible_one hP, abs_nonneg n],
      by have ha := neg_le_abs (n * ((p0m + p0p) / 2)); rw [abs_mul, mul_comm |n|] at ha
         nlinarith [h, limUnder_deriv_left_le_right_of_isAdmissible_one hP, abs_nonneg n], hup⟩
  rcases lt_trichotomy n 0 with hn_neg | hn_zero | hn_pos
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope Q hn_neg hQ_cont.continuousOn fun _ ht ↦
      (@hasDerivAt_symQ γc P hPs _ ht.2.ne).differentiableAt.differentiableWithinAt
    have h1 : n * p0m ≤ Q n := (by rw [show q c = deriv Q c from
      (hasDerivAt_symQ hPs hc.2.ne).deriv.symm, hce, hQ0, zero_sub, zero_sub, neg_div_neg_eq,
      mul_div_cancel₀ _ hn_neg.ne] : Q n = n * q c) ▸ mul_le_mul_of_nonpos_left (ge_of_tendsto
      (tendsto_symMarginal_within (tendsto_deriv_left_zero_of_isAdmissible_one hP))
      (eventually_of_mem (Ioo_mem_nhdsLT hc.2) fun _ ht ↦ (hsm hc.2.ne ht.2.ne ht.1).le))
      hn_neg.le
    rw [abs_of_neg hn_neg]; dsimp [Q] at h1; linarith
  · rw [hn_zero, hPs.map_zero]; simp
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope Q hn_pos hQ_cont.continuousOn fun _ ht ↦
      (@hasDerivAt_symQ γc P hPs _ ht.1.ne').differentiableAt.differentiableWithinAt
    have h1 : n * p0p ≤ Q n := (by rw [show q c = deriv Q c from
      (hasDerivAt_symQ hPs hc.1.ne').deriv.symm, hce, hQ0, sub_zero, sub_zero,
      mul_div_cancel₀ _ hn_pos.ne'] : Q n = n * q c) ▸ mul_le_mul_of_nonneg_left (le_of_tendsto
      (tendsto_symMarginal_within (tendsto_deriv_right_zero_of_isAdmissible_one hP))
      (eventually_of_mem (Ioo_mem_nhdsGT hc.1) fun _ ht ↦ (hsm ht.1.ne' hc.1.ne' ht.2).le))
      hn_pos.le
    rw [abs_of_pos hn_pos]; dsimp [Q] at h1; linarith
end MonopolyEstimates

end Papers.arxiv_2107_12094
