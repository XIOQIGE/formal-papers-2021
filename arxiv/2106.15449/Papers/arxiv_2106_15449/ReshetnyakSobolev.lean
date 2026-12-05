module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15449.ACL.Representative
public import Papers.arxiv_2106_15449.SobolevDefs

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Coordinate-Line ACL Representatives and Equality $R^{1,p}_*(\Omega; V^*) = R^{1,p}(\Omega; V^*)$

Constructs coordinate-line ACL (`IsACLAlong`) representatives in $R^{1,p}_*(\Omega; V^*)$ with
upper-gradient integral and metric-derivative bounds, and proves
$R^{1,p}_*(\Omega; V^*) = R^{1,p}(\Omega; V^*)$ with
$\|f\|_{R^{1,p}_*} \le \|f\|_{R^{1,p}} \le \sqrt{n}\,\|f\|_{R^{1,p}_*}$ under standard Lean axioms.

## Main declarations

- `exists_aclAlong_rep_of_memReshetnyakWeakStarSobolev`
- `IsWeakUpperGradient.isWeakStarUpperGradient`
- `IsWeakStarUpperGradient.sqrt_mul_isWeakUpperGradient`
- `MemReshetnyakSobolev.memReshetnyakWeakStarSobolev`
- `MemReshetnyakWeakStarSobolev.memReshetnyakSobolev`
- `memReshetnyakWeakStarSobolev_iff_memReshetnyakSobolev`
- `reshetnyakWeakStarSobolevSet_eq_reshetnyakSobolevSet`
- `reshetnyakWeakStarSobolevSeminorm_le_reshetnyakSobolevSeminorm`
- `reshetnyakSobolevSeminorm_le_sqrt_mul_reshetnyakWeakStarSobolevSeminorm`
- `reshetnyakWeakStarSobolev_eq_and_seminorm_bounds`

## Source correspondence

Section 3.1 (Lemma 3.3 and Proposition 3.4) of `main.tex` (`arXiv:2106.15449v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2106_15449

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Ortho {n : ℕ} (j : Fin n) := (ℝ ∙ coordUnit j)ᗮ
private abbrev Ωset {n : ℕ} (Ω : Opens (Euc n)) : Set (Euc n) := Ω
private abbrev resVol {n : ℕ} (Ω : Opens (Euc n)) := volume.restrict (Ωset Ω)

section ACLRepresentativeWeakStar
private lemma ae_coordLine_of_ae_restrict {n : ℕ} {Ω : Opens (Euc n)} (j : Fin n)
    {P : Euc n → Prop} (hP : ∀ᵐ x ∂resVol Ω, P x) :
    ∀ᵐ y : Ortho j ∂volume,
      ∀ᵐ t ∂volume.restrict {t : ℝ | coordLine j y t ∈ Ωset Ω}, P (coordLine j y t) := by
  have hnull : {x ∈ Ωset Ω | ¬ P x} =ᵐ[volume] (∅ : Set (Euc n)) := ae_eq_empty.2
    (by simpa only [ae_iff, Classical.not_imp] using (ae_restrict_iff' Ω.isOpen.measurableSet).1 hP)
  filter_upwards [TauCeti.ae_lineSection_eq (coordUnit j) (norm_coordUnit j) hnull] with y hy
  rw [ae_restrict_iff' (isOpen_preimage_coordLine Ω j y).measurableSet]
  filter_upwards [hy] with t ht htU; by_contra hneg
  have hbad : t ∈ {r : ℝ | (y : Euc n) + r • coordUnit j ∈ {x ∈ Ωset Ω | ¬ P x}} := by
    simpa only [mem_ofPred_eq, coordLine_def] using And.intro htU hneg
  exact (ht.mp hbad : t ∈ (∅ : Set ℝ))
private lemma measurableSet_and_null_badCyl {n : ℕ} (j : Fin n) {BadY : Set (Ortho j)}
    (hBadY_meas : MeasurableSet BadY) (hBadY_null : volume BadY = 0) :
    let Φ := TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
    MeasurableSet {x : Euc n | (Φ.symm x).1 ∈ BadY} ∧ volume {x | (Φ.symm x).1 ∈ BadY} = 0 := by
  let Φ := TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  have hΦ := TauCeti.measurePreserving_orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  have hmeas : MeasurableSet {x : Euc n | (Φ.symm x).1 ∈ BadY} :=
    (hBadY_meas.preimage continuous_fst.measurable).preimage Φ.symm.continuous.measurable
  refine ⟨hmeas, ?_⟩; rw [← hΦ.measure_preimage hmeas.nullMeasurableSet,
    show Φ ⁻¹' {x | (Φ.symm x).1 ∈ BadY} = BadY ×ˢ univ by ext p; simp [Φ.symm_apply_apply],
    Measure.prod_prod, hBadY_null, zero_mul]
private abbrev RatSeg (U : Set ℝ) := {q : ℚ × ℚ // q.1 < q.2 ∧ Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ U}
private lemma eq_iUnion_ratSeg_of_isOpen {U : Set ℝ} (hU : IsOpen U) :
    U = ⋃ q : RatSeg U, Ioo (q.1.1 : ℝ) (q.1.2 : ℝ) := by
  ext t; simp only [mem_iUnion]; refine ⟨fun ht ↦ ?_, fun ⟨q, ht⟩ ↦ q.2.2 (Ioo_subset_Icc_self ht)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU t ht
  obtain ⟨q₁, _, hq₁b⟩ := exists_rat_btwn (sub_lt_self t (half_pos hδ))
  obtain ⟨q₂, hq₂a, _⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hδ))
  refine ⟨⟨(q₁, q₂), Rat.cast_lt.1 (hq₁b.trans hq₂a), fun s hs ↦ hball ?_⟩, hq₁b, hq₂a⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
private lemma continuousOn_of_forall_Icc {E : Type*} [TopologicalSpace E] {U : Set ℝ}
    (hU : IsOpen U) {γ : ℝ → E} (hγ : ∀ a b, a ≤ b → Icc a b ⊆ U → ContinuousOn γ (Icc a b)) :
    ContinuousOn γ U := fun _ ht ↦
  let ⟨q, htIoo⟩ := mem_iUnion.1 (eq_iUnion_ratSeg_of_isOpen hU ▸ ht)
  ((hγ _ _ (Rat.cast_lt.2 q.2.1).le q.2.2).continuousAt
    (Icc_mem_nhds htIoo.1 htIoo.2)).continuousWithinAt
private lemma exists_unit_approx_opNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] (w : StrongDual ℝ V) (k : ℕ) :
    ∃ u : V, ‖u‖ = 1 ∧ ‖w‖ - 1 / ((k : ℝ) + 1) ≤ w u := by
  have hex : ∃ v : V, v ≠ 0 ∧ ‖w‖ - 1 / ((k : ℝ) + 1) ≤ |w (‖v‖⁻¹ • v)| := by
    by_cases hc : ‖w‖ - 1 / ((k : ℝ) + 1) ≤ 0
    · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V); exact ⟨v₀, hv₀, hc.trans (abs_nonneg _)⟩
    · push Not at hc
      obtain ⟨v, hv⟩ : ∃ v : V, (‖w‖ - 1 / ((k : ℝ) + 1)) * ‖v‖ < |w v| := by
        by_contra! hle; have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith [w.opNorm_le_bound hc.le fun v ↦ by simpa [Real.norm_eq_abs] using hle v]
      have hv0 : v ≠ 0 := by rintro rfl; simp at hv
      refine ⟨v, hv0, ((lt_div_iff₀ (norm_pos_iff.2 hv0)).2 hv).le.trans_eq ?_⟩
      rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_eq_div]
  obtain ⟨v, hv0, hbd⟩ := hex
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hv0).ne']
  rcases le_or_gt 0 (w (‖v‖⁻¹ • v)) with hw | hw
  · exact ⟨‖v‖⁻¹ • v, hu, abs_of_nonneg hw ▸ hbd⟩
  · exact ⟨-(‖v‖⁻¹ • v), (norm_neg _).trans hu, (map_neg w _) ▸ abs_of_neg hw ▸ hbd⟩
private lemma norm_le_of_mem_closure_range {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {dStar : ℕ → StrongDual ℝ V} {u : ℕ → ℕ → V} (hu_norm : ∀ i k : ℕ, ‖u i k‖ = 1)
    (hu_approx : ∀ i k : ℕ, ‖dStar i‖ - 1 / ((k : ℝ) + 1) ≤ dStar i (u i k))
    {w : StrongDual ℝ V} (hw : w ∈ closure (range dStar)) {B : ℝ} (hB : ∀ i k, |w (u i k)| ≤ B) :
    ‖w‖ ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨_, ⟨i, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hw (ε / 3) hε3; rw [dist_eq_norm] at hdist
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε3
  have hop : |(dStar i - w) (u i k)| ≤ ‖dStar i - w‖ * ‖u i k‖ := by
    simpa [Real.norm_eq_abs] using (dStar i - w).le_opNorm (u i k)
  rw [hu_norm i k, mul_one, norm_sub_rev] at hop
  have h2 : dStar i (u i k) = (dStar i - w) (u i k) + w (u i k) := by simp
  linarith [hu_approx i k, (le_abs_self _).trans (hop.trans hdist.le),
    (le_abs_self (w (u i k))).trans (hB i k), norm_le_insert' w (dStar i), hdist.le, hk]
private lemma exists_scalar_acl_rep_of_unit {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : Opens (Euc n)} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euc n → StrongDual ℝ V}
    {v : V} (hv_sob : MemBochnerSobolev Ω p (fun x ↦ f x v)) (hv_norm : ‖v‖ = 1)
    {g : Euc n → ℝ} (hg : IsWeakStarUpperGradient Ω p f g) (j : Fin n) :
    ∃ uR : Euc n → ℝ, uR =ᵐ[resVol Ω] (fun x ↦ f x v) ∧ IsACLAlong Ω j uR ∧
      ∀ᵐ y : Ortho j ∂volume, ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, coordLine j y t ∈ Ωset Ω) →
        IntervalIntegrable (fun τ ↦ g (coordLine j y τ)) volume a b ∧
          ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
            |uR (coordLine j y t) - uR (coordLine j y s)| ≤ ∫ τ in s..t, g (coordLine j y τ) := by
  obtain ⟨hfderiv, _⟩ := hv_sob.hasWeakFDerivOn_and_memLp_scalarWeakGrad hp
  obtain ⟨hg_lp, hg_grad⟩ := isWeakStarUpperGradient_iff.1 hg
  obtain ⟨uR, huR_ae, huR_acl, huR_line⟩ :=
    exists_acl_rep_abs_sub_le_integral_of_hasWeakFDerivOn hfderiv
      (locallyIntegrableOn_of_memLp hp hg_lp) j ((hg_grad v).mono fun x hx ↦ by
        rw [innerSL_apply_apply]
        exact (abs_real_inner_le_norm _ _).trans (by simpa [norm_coordUnit, hv_norm] using hx))
  exact ⟨uR, huR_ae, huR_acl,
    huR_line.mono fun y hy a b hab hsub ↦ hy a b hab (image_subset_iff.2 hsub)⟩
private lemma exists_Icc_enlarge_of_isOpen {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ U) : ∃ a' b' : ℝ, a' < a ∧ b < b' ∧ Icc a' b' ⊆ U := by
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 hU a (hsub (left_mem_Icc.2 hab))
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.1 hU b (hsub (right_mem_Icc.2 hab))
  refine ⟨a - δ₁ / 2, b + δ₂ / 2, by linarith, by linarith, fun τ hτ ↦ ?_⟩
  rcases lt_or_ge τ a with hlt | hgea
  · exact hb₁ (by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hτ.1], by linarith⟩)
  · rcases le_or_gt τ b with hleb | hgtb
    · exact hsub ⟨hgea, hleb⟩
    · exact hb₂ (by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hτ.2]⟩)
private lemma limUnder_tendsto_and_bound_on_open {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] {U N : Set ℝ} (hU : IsOpen U) (hN : volume N = 0) {γ : ℝ → F}
    {gL : ℝ → ℝ} (hg_int : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → IntervalIntegrable gL volume a b)
    (hraw : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U →
      ∀ s ∈ Icc a b ∩ (U \ N), ∀ t ∈ Icc a b ∩ (U \ N), s ≤ t → ‖γ t - γ s‖ ≤ ∫ τ in s..t, gL τ) :
    (∀ t ∈ U, (𝓝[U \ N] t).NeBot ∧ Tendsto γ (𝓝[U \ N] t) (𝓝 (limUnder (𝓝[U \ N] t) γ))) ∧
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖limUnder (𝓝[U \ N] t) γ - limUnder (𝓝[U \ N] s) γ‖ ≤ ∫ τ in s..t, gL τ := by
  have hneBot : ∀ t ∈ U, (𝓝[U \ N] t).NeBot := fun t htU ↦
    mem_closure_iff_nhdsWithin_neBot.1 <| Metric.mem_closure_iff.2 fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU t htU
      have hvol : 0 < volume (Metric.ball t (min ε δ)) := by
        rw [Real.ball_eq_Ioo, Real.volume_Ioo, ENNReal.ofReal_pos]; linarith [lt_min hε hδ]
      obtain ⟨s, hs_ball, hsN⟩ : (Metric.ball t (min ε δ) \ N).Nonempty := by
        by_contra hempty; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
        exact hvol.ne' (measure_mono_null hempty hN)
      exact ⟨s, ⟨hball (Metric.ball_subset_ball (min_le_right ε δ) hs_ball), hsN⟩,
        dist_comm t s ▸ (Metric.mem_ball.1 hs_ball).trans_le (min_le_left ε δ)⟩
  have hIcc : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U →
      (∀ t ∈ Icc a b, Tendsto γ (𝓝[U \ N] t) (𝓝 (limUnder (𝓝[U \ N] t) γ))) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
          ‖limUnder (𝓝[U \ N] t) γ - limUnder (𝓝[U \ N] s) γ‖ ≤ ∫ τ in s..t, gL τ := by
    intro a b hab hsub; obtain ⟨a', b', ha', hb', hsb'⟩ := exists_Icc_enlarge_of_isOpen hU hab hsub
    have hab' : a' ≤ b' := ((ha'.trans_le hab).trans hb').le; have hint' := hg_int a' b' hab' hsb'
    let P : ℝ → ℝ := fun τ ↦ ∫ r in a'..τ, gL r
    have hP_cont : ContinuousOn P (Icc a' b') :=
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab').1 hint') (left_mem_Icc.2 hab')
    have hP_sub : ∀ u₁ ∈ Icc a' b', ∀ u₂ ∈ Icc a' b', P u₂ - P u₁ = ∫ r in u₁..u₂, gL r :=
      fun u₁ hu₁ u₂ hu₂ ↦ intervalIntegral.integral_interval_sub_left
        (hint'.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab' ▸ hu₂)))
        (hint'.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab' ▸ hu₁)))
    have htend : ∀ t ∈ Icc a b, Tendsto γ (𝓝[U \ N] t) (𝓝 (limUnder (𝓝[U \ N] t) γ)) := by
      intro t ht; have : (𝓝[U \ N] t).NeBot := hneBot t (hsub ht)
      have hPt := hP_cont.continuousAt (Icc_mem_nhds (ha'.trans_le ht.1) (ht.2.trans_lt hb'))
      have hcau : Cauchy (map γ (𝓝[U \ N] t)) := Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦ by
        refine ⟨_, image_mem_map (Filter.inter_mem (nhdsWithin_le_nhds (Filter.inter_mem
          (Ioo_mem_nhds (ha'.trans_le ht.1) (ht.2.trans_lt hb'))
          (hPt (Metric.ball_mem_nhds (P t) (half_pos hε))))) self_mem_nhdsWithin), ?_⟩
        rintro _ ⟨s₁, ⟨⟨hs₁I, hs₁P⟩, hs₁G⟩, rfl⟩ _ ⟨s₂, ⟨⟨hs₂I, hs₂P⟩, hs₂G⟩, rfl⟩
        have hs₁c := Ioo_subset_Icc_self hs₁I; have hs₂c := Ioo_subset_Icc_self hs₂I
        have hpair : dist (γ s₁) (γ s₂) ≤ dist (P s₁) (P s₂) := by
          rw [Real.dist_eq]; rcases le_total s₁ s₂ with hle | hle
          · rw [dist_comm, dist_eq_norm, abs_sub_comm, hP_sub s₁ hs₁c s₂ hs₂c]
            exact (hraw a' b' hab' hsb' s₁ ⟨hs₁c, hs₁G⟩ s₂ ⟨hs₂c, hs₂G⟩ hle).trans (le_abs_self _)
          · rw [dist_eq_norm, hP_sub s₂ hs₂c s₁ hs₁c]
            exact (hraw a' b' hab' hsb' s₂ ⟨hs₂c, hs₂G⟩ s₁ ⟨hs₁c, hs₁G⟩ hle).trans (le_abs_self _)
        exact (hpair.trans (dist_triangle_right _ _ (P t))).trans_lt
          ((add_lt_add hs₁P hs₂P).trans_eq (add_halves ε))⟩
      obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 hcau; simpa only [hL.limUnder_eq] using hL
    refine ⟨htend, fun s hs t ht hst ↦ ?_⟩; rcases hst.eq_or_lt with rfl | hlt; · simp
    have : (𝓝[U \ N] s).NeBot := hneBot s (hsub hs); have : (𝓝[U \ N] t).NeBot := hneBot t (hsub ht)
    have hs_in : s ∈ Ioo a' b' := ⟨ha'.trans_le hs.1, hs.2.trans_lt hb'⟩
    have ht_in : t ∈ Ioo a' b' := ⟨ha'.trans_le ht.1, ht.2.trans_lt hb'⟩
    have hev_s : Ioo a' ((s + t) / 2) ∩ (U \ N) ∈ 𝓝[U \ N] s :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds hs_in.1 (by linarith))) self_mem_nhdsWithin
    have hev_t : Ioo ((s + t) / 2) b' ∩ (U \ N) ∈ 𝓝[U \ N] t :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) ht_in.2)) self_mem_nhdsWithin
    rw [← hP_sub s (Ioo_subset_Icc_self hs_in) t (Ioo_subset_Icc_self ht_in)]
    refine le_of_tendsto_of_tendsto (f := fun q : ℝ × ℝ ↦ ‖γ q.2 - γ q.1‖)
      (g := fun q : ℝ × ℝ ↦ P q.2 - P q.1)
      (continuous_norm.continuousAt.tendsto.comp
        (((htend t ht).comp tendsto_snd).sub ((htend s hs).comp tendsto_fst)))
      ((((hP_cont.continuousAt (Icc_mem_nhds ht_in.1 ht_in.2)).tendsto.mono_left
        nhdsWithin_le_nhds).comp tendsto_snd).sub
      (((hP_cont.continuousAt (Icc_mem_nhds hs_in.1 hs_in.2)).tendsto.mono_left
        nhdsWithin_le_nhds).comp tendsto_fst)) ?_
    filter_upwards [Filter.prod_mem_prod hev_s hev_t] with ⟨s', t'⟩ ⟨⟨hs'I, hs'G⟩, ⟨ht'I, ht'G⟩⟩
    have hs'Icc : s' ∈ Icc a' b' := ⟨hs'I.1.le, (hs'I.2.trans ht'I.1).le.trans ht'I.2.le⟩
    have ht'Icc : t' ∈ Icc a' b' := ⟨(hs'I.1.trans hs'I.2).le.trans ht'I.1.le, ht'I.2.le⟩
    dsimp only; rw [hP_sub s' hs'Icc t' ht'Icc]
    exact hraw a' b' hab' hsb' s' ⟨hs'Icc, hs'G⟩ t' ⟨ht'Icc, ht'G⟩ (hs'I.2.trans ht'I.1).le
  exact ⟨fun t htU ↦ ⟨hneBot t htU, (hIcc t t le_rfl (by simp [htU])).1 t ⟨le_rfl, le_rfl⟩⟩,
    fun a b hab hsub ↦ (hIcc a b hab hsub).2⟩
private lemma edist_le_lintegral_enorm_of_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {γ : ℝ → E} {gLine : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hint : IntegrableOn gLine (Ι a b) volume)
    (hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖γ t - γ s‖ ≤ ∫ τ in s..t, gLine τ) :
    ∀ s ∈ uIcc a b, ∀ u ∈ uIcc a b, edist (γ s) (γ u) ≤ ∫⁻ r in Ι s u, ‖gLine r‖ₑ := by
  intro s hs u hu; wlog hsu : s ≤ u generalizing s u
  · rw [edist_comm, uIoc_comm]; exact this u hu s hs (le_of_not_ge hsu)
  have hint_su := hint.mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hs hu))
  have hlint : ∫⁻ r in Ι s u, ‖gLine r‖ₑ = ENNReal.ofReal (∫ r in Ι s u, ‖gLine r‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_su.norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)]; simp only [ofReal_norm]
  rw [uIcc_of_le hab] at hs hu; rw [edist_comm, eDist_eq_eNorm_sub, ← ofReal_norm, hlint]
  refine ENNReal.ofReal_le_ofReal ((hbound s hs u hu hsu).trans ?_)
  rw [intervalIntegral.integral_of_le hsu, ← uIoc_of_le hsu]
  exact integral_mono hint_su hint_su.norm fun _ ↦ Real.le_norm_self _
private lemma absolutelyContinuousOnInterval_of_norm_sub_le_integral {E : Type*}
    [SeminormedAddCommGroup E] {γ : ℝ → E} {gLine : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_int : IntervalIntegrable gLine volume a b)
    (hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖γ t - γ s‖ ≤ ∫ τ in s..t, gLine τ) :
    AbsolutelyContinuousOnInterval γ a b := by
  have hint := uIoc_of_le hab ▸ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg_int
  exact TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral hint.hasFiniteIntegral.ne
    (edist_le_lintegral_enorm_of_norm_sub_le hab hint hbound)
private lemma ae_line_tendsto_norm_div_le {E : Type*} [SeminormedAddCommGroup E] {U : Set ℝ}
    (hU : IsOpen U) {γ : ℝ → E} {gLine : ℝ → ℝ} (hg_nn : ∀ᵐ t ∂volume.restrict U, 0 ≤ gLine t)
    (hg_int : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → IntervalIntegrable gLine volume a b)
    (hbound : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖γ t - γ s‖ ≤ ∫ τ in s..t, gLine τ) :
    ∀ᵐ t ∂volume.restrict U,
      ∃ L : ℝ, Tendsto (fun h : ℝ ↦ ‖γ (t + h) - γ t‖ / |h|) (𝓝[≠] 0) (𝓝 L) ∧ L ≤ gLine t := by
  rw [eq_iUnion_ratSeg_of_isOpen hU, ae_restrict_iUnion_iff]; intro q
  have hab : (q.1.1 : ℝ) ≤ (q.1.2 : ℝ) := (Rat.cast_lt.2 q.2.1).le
  have hγ_ac := absolutelyContinuousOnInterval_of_norm_sub_le_integral hab
    (hg_int _ _ hab q.2.2) (hbound _ _ hab q.2.2)
  have hint : IntegrableOn gLine (Ι (q.1.1 : ℝ) (q.1.2 : ℝ)) volume :=
    uIoc_of_le hab ▸ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hg_int _ _ hab q.2.2)
  have htop :=
    ae_lt_top' hγ_ac.aemeasurable_metricDerivative hγ_ac.lintegral_metricDerivative_lt_top.ne
  rw [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc, ae_restrict_iff' measurableSet_Icc] at htop
  refine ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    ((ae_restrict_iff' measurableSet_Icc).2 ?_)
  filter_upwards [hγ_ac.ae_tendsto_metricDerivative, htop,
    TauCeti.ae_metricDerivative_le hint.aestronglyMeasurable.eNorm hint.hasFiniteIntegral.ne
      (edist_le_lintegral_enorm_of_norm_sub_le hab hint (hbound _ _ hab q.2.2)),
    (ae_restrict_iff' measurableSet_Icc).1 (ae_restrict_of_ae_restrict_of_subset q.2.2 hg_nn)]
    with t ht_lim ht_top ht_le ht_nn htab
  have hmap : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) := tendsto_nhdsWithin_iff.2
    ⟨Tendsto.mono_left (by simpa using ((continuous_const_add t).continuousAt (x := 0)).tendsto)
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun h hh ↦ by simpa using hh⟩
  have hle_real : (TauCeti.metricDerivative γ t).toReal ≤ gLine t := by
    have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top (ht_le (uIcc_of_le hab ▸ htab))
    rwa [ENNReal.coe_toReal, coe_nnNorm, Real.norm_of_nonneg (ht_nn htab)] at h1
  refine ⟨(TauCeti.metricDerivative γ t).toReal,
    (((ENNReal.continuousAt_toReal (ht_top htab).ne).tendsto.comp
      (ht_lim (uIcc_of_le hab ▸ htab))).comp hmap).congr' ?_, hle_real⟩
  exact eventually_mem_nhdsWithin.mono fun h _ ↦ by
    simp [ENNReal.toReal_div, ← dist_edist, dist_eq_norm]
private lemma tendsto_nhdsWithin_zero_iff_rat {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn φ {h : ℝ | h ≠ 0 ∧ |h| < δ}) {c : ℝ} :
    Tendsto φ (𝓝[≠] (0 : ℝ)) (𝓝 c) ↔ Tendsto (fun q : ℚ ↦ φ q) (𝓝[≠] (0 : ℚ)) (𝓝 c) := by
  have h0 : Tendsto (fun q : ℚ ↦ (q : ℝ)) (𝓝 (0 : ℚ)) (𝓝 (0 : ℝ)) := by
    simpa only [Rat.cast_zero] using (Rat.continuous_coe_real.continuousAt (x := (0 : ℚ))).tendsto
  have hcoe : Tendsto (fun q : ℚ ↦ (q : ℝ)) (𝓝[≠] (0 : ℚ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hq ↦ Rat.cast_ne_zero.2 hq⟩
  refine ⟨fun h ↦ h.comp hcoe, fun hrat ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  obtain ⟨V, hVo, h0V, hVS⟩ := mem_nhdsWithin.1 (Metric.tendsto_nhds.1 hrat (ε / 2) (half_pos hε))
  obtain ⟨r₀, hr₀, hballQ⟩ := Metric.isOpen_iff.1 hVo 0 h0V
  let W : Set ℝ := {h : ℝ | h ≠ 0 ∧ |h| < min δ r₀}
  have hWo : IsOpen W := (isOpen_ne (x := 0)).inter (isOpen_lt continuous_abs continuous_const)
  have hmemW : W ∈ 𝓝[≠] (0 : ℝ) := mem_nhdsWithin.2 ⟨Metric.ball 0 (min δ r₀), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hδ hr₀), fun h ⟨hhb, hne⟩ ↦
      ⟨hne, by simpa [Metric.mem_ball, Real.dist_eq] using hhb⟩⟩
  filter_upwards [hmemW] with h hhW
  have hsubW : W ⊆ {h : ℝ | h ≠ 0 ∧ |h| < δ} := fun y hy ↦ ⟨hy.1, hy.2.trans_le (min_le_left δ r₀)⟩
  obtain ⟨η₁, hη₁, hb₁⟩ := Metric.isOpen_iff.1 hWo h hhW
  obtain ⟨η₂, hη₂, hb₂⟩ := Metric.continuousAt_iff.1
    ((hcont.mono hsubW).continuousAt (hWo.mem_nhds hhW)) (ε / 2) (half_pos hε)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right h (half_pos (lt_min hη₁ hη₂)))
  have hq_dist : dist (q : ℝ) h < min η₁ η₂ := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hqW : (q : ℝ) ∈ W := hb₁ (Metric.mem_ball.2 (hq_dist.trans_le (min_le_left η₁ η₂)))
  have hq_ballQ : q ∈ Metric.ball (0 : ℚ) r₀ := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero]
    exact hqW.2.trans_le (min_le_right δ r₀)
  calc dist (φ h) c ≤ dist (φ q) (φ h) + dist (φ q) c := dist_triangle_left _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hb₂ (hq_dist.trans_le (min_le_right η₁ η₂)))
        (hVS ⟨hballQ hq_ballQ, Rat.cast_ne_zero.1 hqW.1⟩)
    _ = ε := add_halves ε
private lemma nullMeasurableSet_bad_metricDeriv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (Euc n)} (j : Fin n) {BadY : Set (Ortho j)} (hBadY_meas : MeasurableSet BadY)
    (hBad0 : volume BadY = 0) {fTil : Euc n → E} (hf_aesm : AEStronglyMeasurable fTil volume)
    (hfTil_cont : ∀ y ∉ BadY,
      ContinuousOn (fun t ↦ fTil (coordLine j y t)) {t : ℝ | coordLine j y t ∈ Ωset Ω})
    {g : Euc n → ℝ} (hg_aem : AEMeasurable g (resVol Ω)) :
    NullMeasurableSet {x ∈ Ωset Ω | ¬ ∃ L : ℝ,
      Tendsto (fun h : ℝ ↦ ‖fTil (x + h • coordUnit j) - fTil x‖ / |h|) (𝓝[≠] 0) (𝓝 L) ∧
        L ≤ g x} volume := by
  have : (𝓝[≠] (0 : ℚ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε; exact ⟨q, Rat.cast_ne_zero.1 hq0.ne', by
      rw [Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos hq0]; exact hqε⟩
  let Φ := TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  obtain ⟨_, hBadCyl_null⟩ := measurableSet_and_null_badCyl j hBadY_meas hBad0
  let φ (q : ℚ) (x : Euc n) : ℝ := ‖fTil (x + (q : ℝ) • coordUnit j) - fTil x‖ / |(q : ℝ)|
  have hφ_aesm (q : ℚ) : AEStronglyMeasurable (φ q) volume :=
    (((hf_aesm.comp_measurePreserving
      (measurePreserving_add_right volume ((q : ℝ) • coordUnit j))).sub
        hf_aesm).norm.aemeasurable.div_const |(q : ℝ)|).aestronglyMeasurable
  let ψ (q : ℚ) := (hφ_aesm q).mk (φ q)
  have hψ_sm (q : ℚ) : StronglyMeasurable (ψ q) := (hφ_aesm q).stronglyMeasurable_mk
  let ConvSet := {x : Euc n | ∃ c : ℝ, Tendsto (ψ · x) (𝓝[≠] 0) (𝓝 c)}
  let limFun (x : Euc n) : ℝ := limUnder (𝓝[≠] (0 : ℚ)) (ψ · x)
  let g₀ : Euc n → ℝ := (Ωset Ω).indicator g
  have hg₀_aem := ((aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
    hg_aem.aestronglyMeasurable).aemeasurable
  have hGood_nm : NullMeasurableSet (ConvSet ∩ {x | limFun x - g₀ x ≤ 0}) volume :=
    (StronglyMeasurable.measurableSet_exists_tendsto hψ_sm).nullMeasurableSet.inter
      (((StronglyMeasurable.limUnder hψ_sm).measurable.aemeasurable.sub hg₀_aem).nullMeasurable
        measurableSet_Iic)
  refine (Ω.isOpen.measurableSet.nullMeasurableSet.diff hGood_nm).congr ?_
  filter_upwards [compl_mem_ae_iff.2 hBadCyl_null,
    ae_all_iff.2 fun q : ℚ ↦ (hφ_aesm q).ae_eq_mk] with x hxBad hxφψ
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_inter_iff, ConvSet, sub_nonpos]
  refine and_congr_right fun hxΩ ↦ not_congr ?_
  let y := (Φ.symm x).1; let t := (Φ.symm x).2
  have hyt : coordLine j y t = x := coordLine_orthogonalLineEquiv_symm j x
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_preimage_coordLine Ω j y) t
    (by simpa only [mem_ofPred_eq, hyt] using hxΩ)
  have hcont : ContinuousOn (fun h : ℝ ↦ ‖fTil (x + h • coordUnit j) - fTil x‖ / |h|)
      {h : ℝ | h ≠ 0 ∧ |h| < δ} := by
    have hmaps : MapsTo (t + ·) {h : ℝ | h ≠ 0 ∧ |h| < δ} {s : ℝ | coordLine j y s ∈ Ωset Ω} :=
      fun h hh ↦ hball (by simpa [Metric.mem_ball, Real.dist_eq] using hh.2)
    refine ((continuous_norm.comp_continuousOn (((hfTil_cont y hxBad).comp
      (continuous_const_add t).continuousOn hmaps).sub (continuousOn_const (c := fTil x)))).div
        continuous_abs.continuousOn fun h hh ↦ abs_ne_zero.2 hh.1).congr fun h _ ↦ ?_
    dsimp only [Pi.div_apply, Function.comp_apply, Pi.sub_apply]; rw [coordLine_add, hyt]
  have hrat_eq : (ψ · x) = fun q : ℚ ↦ ‖fTil (x + (q : ℝ) • coordUnit j) - fTil x‖ / |(q : ℝ)| :=
    funext fun q ↦ (hxφψ q).symm
  rw [show g₀ x = g x from indicator_of_mem hxΩ g]
  refine ⟨fun ⟨⟨L, hL⟩, hle⟩ ↦ ⟨L, (tendsto_nhdsWithin_zero_iff_rat hδ hcont).2 (hrat_eq ▸ hL),
    by simpa only [limFun, hL.limUnder_eq] using hle⟩, fun ⟨L, hL_tend, hL_le⟩ ↦ ?_⟩
  have hL_rat : Tendsto (ψ · x) (𝓝[≠] 0) (𝓝 L) :=
    hrat_eq.symm ▸ (tendsto_nhdsWithin_zero_iff_rat hδ hcont).1 hL_tend
  exact ⟨⟨L, hL_rat⟩, by simpa only [limFun, hL_rat.limUnder_eq] using hL_le⟩

/-- **Coordinate-line ACL representative in $R^{1,p}_*(\Omega; V^*)$.** -/
theorem exists_aclAlong_rep_of_memReshetnyakWeakStarSobolev {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    (hf : MemReshetnyakWeakStarSobolev Ω p f) (j : Fin n) :
    ∃ fTil : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V,
      fTil =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f ∧ IsACLAlong Ω j fTil ∧
      (∀ g : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakStarUpperGradient Ω p f g →
        ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
          (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
          IntervalIntegrable (fun τ ↦ g (coordLine j y τ)) volume a b ∧
            ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
              ‖fTil (coordLine j y t) - fTil (coordLine j y s)‖ ≤
                ∫ τ in s..t, g (coordLine j y τ)) ∧
      (∀ g : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakStarUpperGradient Ω p f g →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), ∃ L : ℝ,
          Tendsto (fun h : ℝ ↦ ‖fTil (x + h • coordUnit j) - fTil x‖ / |h|) (𝓝[≠] 0) (𝓝 L) ∧
            L ≤ g x) := by
  classical
  obtain ⟨hf_blp, hf_eval, g₀, hg₀⟩ := memReshetnyakWeakStarSobolev_def Ω p f ▸ hf
  have hf_lp : MemLp f p (resVol Ω) := memBochnerLp_iff_memLp.1 hf_blp
  obtain ⟨N₀, _, hN₀_null, hS_sep⟩ :=
    isEssentiallySeparablyValuedOn_iff.1 (memBochnerLp_def Ω p f ▸ hf_blp).2.1
  let S := f '' (Ωset Ω \ N₀)
  let Dset : Set (StrongDual ℝ V) := {0} ∪ (fun q : _ × _ ↦ q.1 - q.2) '' (S ×ˢ S)
  have : SeparableSpace Dset := ((finite_singleton (0 : StrongDual ℝ V)).isSeparable.union
    ((hS_sep.prod hS_sep).image continuous_sub)).separableSpace
  have : Nonempty Dset := ⟨⟨0, Or.inl rfl⟩⟩
  let dStar : ℕ → StrongDual ℝ V := fun i ↦ (TopologicalSpace.denseSeq Dset i : StrongDual ℝ V)
  have hD_sub_cl : Dset ⊆ closure (range dStar) := fun w hw ↦ Metric.mem_closure_iff.2 fun ε hε ↦
    let ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq Dset).exists_dist_lt ⟨w, hw⟩ hε
    ⟨dStar i, ⟨i, rfl⟩, by simpa [dStar, Subtype.dist_eq, dist_comm] using hi⟩
  choose u hu_norm hu_approx using fun (i k : ℕ) ↦ exists_unit_approx_opNorm (dStar i) k
  choose fRep₀ hfRep₀_ae _ hfRep₀_line using fun (i k : ℕ) ↦
    exists_scalar_acl_rep_of_unit hp (hf_eval (u i k)) (hu_norm i k) hg₀ j
  have hNraw_null : volume (N₀ ∪ ⋃ (i : ℕ) (k : ℕ), {x ∈ Ωset Ω | fRep₀ i k x ≠ f x (u i k)}) = 0 :=
    measure_union_null hN₀_null (measure_iUnion_null fun i ↦ measure_iUnion_null fun k ↦ by
      simpa only [ae_iff, Classical.not_imp] using
        (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hfRep₀_ae i k))
  obtain ⟨Nset, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hNraw_null
  have hN_line_ae : ∀ᵐ y : Ortho j ∂volume, volume {t : ℝ | coordLine j y t ∈ Nset} = 0 := by
    simpa only [coordLine_def] using
      (TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero (coordUnit j) (norm_coordUnit j)
        hN_meas.nullMeasurableSet).1 hN_null
  obtain ⟨hg₀_lp, _⟩ := isWeakStarUpperGradient_iff.1 hg₀
  have hgood_ae := (hN_line_ae.and
    (ae_forall_intervalIntegrable_coordLine (locallyIntegrableOn_of_memLp hp hg₀_lp) j)).and
    (ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ hfRep₀_line i k)
  obtain ⟨BadY, hBadY_sub, hBadY_meas, hBadY_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 hgood_ae)
  have hy_good (y : Ortho j) (hy : y ∉ BadY) := by_contra fun hn ↦ hy (hBadY_sub hn)
  let Φ := TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  let Gset (y : Ortho j) := {t : ℝ | coordLine j y t ∈ Ωset Ω} \ {t | coordLine j y t ∈ Nset}
  let hLine (y : Ortho j) (t : ℝ) := limUnder (𝓝[Gset y] t) (fun s ↦ f (coordLine j y s))
  let f₀ : Euc n → StrongDual ℝ V := (Ωset Ω).indicator f
  let fTil : Euc n → StrongDual ℝ V := fun x ↦
    if x ∈ Ωset Ω ∧ (Φ.symm x).1 ∉ BadY then hLine (Φ.symm x).1 (Φ.symm x).2 else f₀ x
  have hmem_cl_G (y : Ortho j) {s t : ℝ} (hsG : s ∈ Gset y) (htG : t ∈ Gset y) :
      f (coordLine j y t) - f (coordLine j y s) ∈ closure (range dStar) :=
    hD_sub_cl (Or.inr ⟨(f (coordLine j y t), f (coordLine j y s)),
      ⟨⟨_, ⟨htG.1, fun h ↦ htG.2 (hN_sub (Or.inl h))⟩, rfl⟩,
        ⟨_, ⟨hsG.1, fun h ↦ hsG.2 (hN_sub (Or.inl h))⟩, rfl⟩⟩, rfl⟩)
  have hg₀_ext : ∀ y ∉ BadY,
      (∀ t ∈ {s : ℝ | coordLine j y s ∈ Ωset Ω}, (𝓝[Gset y] t).NeBot ∧
        Tendsto (fun s ↦ f (coordLine j y s)) (𝓝[Gset y] t) (𝓝 (hLine y t))) ∧
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ {s : ℝ | coordLine j y s ∈ Ωset Ω} →
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
          ‖hLine y t - hLine y s‖ ≤ ∫ τ in s..t, g₀ (coordLine j y τ) := fun y hy ↦
    limUnder_tendsto_and_bound_on_open (isOpen_preimage_coordLine Ω j y) (hy_good y hy).1.1
      (fun a b hab hsub ↦ (hy_good y hy).1.2 a b hab hsub)
      fun a b hab hsub s ⟨hsIcc, hsG⟩ t ⟨htIcc, htG⟩ hst ↦
        norm_le_of_mem_closure_range hu_norm hu_approx (hmem_cl_G y hsG htG) fun i k ↦ by
          have hs_eq : f (coordLine j y s) (u i k) = fRep₀ i k (coordLine j y s) :=
            by_contra fun hne ↦ hsG.2 (hN_sub (Or.inr (mem_iUnion₂.2 ⟨i, k, hsG.1, Ne.symm hne⟩)))
          have ht_eq : f (coordLine j y t) (u i k) = fRep₀ i k (coordLine j y t) :=
            by_contra fun hne ↦ htG.2 (hN_sub (Or.inr (mem_iUnion₂.2 ⟨i, k, htG.1, Ne.symm hne⟩)))
          rw [sub_apply, hs_eq, ht_eq]
          exact ((hy_good y hy).2 i k a b hab hsub).2 s hsIcc t htIcc hst
  have hfTil_on_good : ∀ y ∉ BadY, ∀ t ∈ {s : ℝ | coordLine j y s ∈ Ωset Ω},
      fTil (coordLine j y t) = hLine y t := fun y hy t htU ↦ by
    have hsymm : Φ.symm (coordLine j y t) = (y, t) := by
      rw [coordLine_eq_orthogonalLineEquiv]; exact Φ.symm_apply_apply (y, t)
    have hcond : coordLine j y t ∈ Ωset Ω ∧ (Φ.symm (coordLine j y t)).1 ∉ BadY := hsymm ▸ ⟨htU, hy⟩
    dsimp only [fTil]; rw [ite_eq_left_iff.2 fun h ↦ absurd hcond h, hsymm]
  have hfTil_ac_good : ∀ y ∉ BadY, ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, coordLine j y t ∈ Ωset Ω) →
      AbsolutelyContinuousOnInterval (fun t ↦ fTil (coordLine j y t)) a b :=
    fun y hy a b hab hsub ↦ absolutelyContinuousOnInterval_of_norm_sub_le_integral hab
      ((hy_good y hy).1.2 a b hab hsub) fun s hs t ht hst ↦ by
        rw [hfTil_on_good y hy t (hsub t ht), hfTil_on_good y hy s (hsub s hs)]
        exact (hg₀_ext y hy).2 a b hab hsub s hs t ht hst
  have hfTil_cont_good : ∀ y ∉ BadY,
      ContinuousOn (fun t ↦ fTil (coordLine j y t)) {t : ℝ | coordLine j y t ∈ Ωset Ω} :=
    fun y hy ↦ continuousOn_of_forall_Icc (isOpen_preimage_coordLine Ω j y) fun a b hab hsub ↦
      (hfTil_ac_good y hy a b hab hsub).continuousOn.mono (uIcc_of_le hab).ge
  have hfTil_ae_f₀ : fTil =ᵐ[volume] f₀ := by
    obtain ⟨_, hBadCyl_null⟩ := measurableSet_and_null_badCyl j hBadY_meas hBadY_null
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (t := Nset ∪ {x | (Φ.symm x).1 ∈ BadY}) (fun x hx ↦ ?_)
      (measure_union_null hN_null hBadCyl_null)
    by_contra hnot; obtain ⟨hxN, hxBad⟩ := not_or.1 hnot
    by_cases hxΩ : x ∈ Ωset Ω
    · have hcond : x ∈ Ωset Ω ∧ (Φ.symm x).1 ∉ BadY := ⟨hxΩ, hxBad⟩
      have hyt : coordLine j (Φ.symm x).1 (Φ.symm x).2 = x := coordLine_orthogonalLineEquiv_symm j x
      have htG : (Φ.symm x).2 ∈ Gset (Φ.symm x).1 :=
        ⟨by simpa only [mem_ofPred_eq, hyt] using hxΩ, by simpa only [mem_ofPred_eq, hyt] using hxN⟩
      have heq1 : fTil x = hLine _ _ := ite_eq_left_iff.2 fun h ↦ absurd hcond h
      have hlim := tendsto_nhds_unique
        (((hg₀_ext _ hxBad).1 _ htG.1).2.mono_left (pure_le_nhdsWithin htG)) (tendsto_pure_nhds _ _)
      rw [hyt] at hlim; exact hx (heq1.trans (hlim.trans (indicator_of_mem hxΩ f).symm))
    · exact hx (ite_eq_right_iff.2 fun h ↦ absurd h.1 hxΩ)
  have hfTil_ae_Ω : fTil =ᵐ[resVol Ω] f :=
    (ae_restrict_of_ae hfTil_ae_f₀).mp ((ae_restrict_mem Ω.isOpen.measurableSet).mono
      fun x hxΩ hxf₀ ↦ hxf₀.trans (indicator_of_mem hxΩ f))
  have hfTil_acl : IsACLAlong Ω j fTil := (isACLAlong_iff Ω j fTil).2
    (by filter_upwards [compl_mem_ae_iff.2 hBadY_null] with y hy; exact hfTil_ac_good y hy)
  have hline_any_g : ∀ g : Euc n → ℝ, IsWeakStarUpperGradient Ω p f g →
      ∀ᵐ y : Ortho j ∂volume, ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, coordLine j y t ∈ Ωset Ω) →
        IntervalIntegrable (fun τ ↦ g (coordLine j y τ)) volume a b ∧
          ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
            ‖fTil (coordLine j y t) - fTil (coordLine j y s)‖ ≤
              ∫ τ in s..t, g (coordLine j y τ) := by
    intro g hg; obtain ⟨hg_lp, _⟩ := isWeakStarUpperGradient_iff.1 hg
    choose fRepG hfRepG_ae hfRepG_acl hfRepG_line using fun (i k : ℕ) ↦
      exists_scalar_acl_rep_of_unit hp (hf_eval (u i k)) (hu_norm i k) hg j
    have hae_eq (i k : ℕ) : (fun x ↦ fTil x (u i k)) =ᵐ[resVol Ω] fRepG i k := by
      filter_upwards [hfTil_ae_Ω, hfRepG_ae i k] with x hx1 hx2; rw [hx1, hx2]
    filter_upwards [compl_mem_ae_iff.2 hBadY_null,
      ae_forall_intervalIntegrable_coordLine (locallyIntegrableOn_of_memLp hp hg_lp) j,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ (isACLAlong_iff Ω j (fRepG i k)).1 (hfRepG_acl i k),
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ hfRepG_line i k,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ ae_coordLine_of_ae_restrict j (hae_eq i k)]
      with y hyBad hyInt hyACL hyBound hyEq a b hab hsub
    refine ⟨hyInt a b hab hsub, fun s hs t ht hst ↦ ?_⟩
    have hU_open := isOpen_preimage_coordLine Ω j y
    obtain ⟨hs_ne, hs_lim⟩ := (hg₀_ext y hyBad).1 s (hsub s hs)
    obtain ⟨ht_ne, ht_lim⟩ := (hg₀_ext y hyBad).1 t (hsub t ht)
    have : (𝓝[Gset y] s).NeBot := hs_ne; have : (𝓝[Gset y] t).NeBot := ht_ne
    have hdiff_cl : fTil (coordLine j y t) - fTil (coordLine j y s) ∈ closure (range dStar) := by
      rw [hfTil_on_good y hyBad t (hsub t ht), hfTil_on_good y hyBad s (hsub s hs)]
      refine isClosed_closure.mem_of_tendsto
        ((ht_lim.comp tendsto_snd).sub (hs_lim.comp tendsto_fst)) ?_
      filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin]
        with ⟨s', t'⟩ ⟨hs'G, ht'G⟩
      exact hmem_cl_G y hs'G ht'G
    refine norm_le_of_mem_closure_range hu_norm hu_approx hdiff_cl fun i k ↦ ?_
    have heqO := Measure.eqOn_open_of_ae_eq (hyEq i k) hU_open
      ((ContinuousLinearMap.apply ℝ ℝ (u i k)).continuous.comp_continuousOn
        (hfTil_cont_good y hyBad))
      (continuousOn_of_forall_Icc hU_open fun a' b' hab' hsub' ↦
        (hyACL i k a' b' hab' hsub').continuousOn.mono (uIcc_of_le hab').ge)
    have ht_eq : fTil (coordLine j y t) (u i k) = fRepG i k (coordLine j y t) := heqO (hsub t ht)
    have hs_eq : fTil (coordLine j y s) (u i k) = fRepG i k (coordLine j y s) := heqO (hsub s hs)
    rw [sub_apply, ht_eq, hs_eq]; exact (hyBound i k a b hab hsub).2 s hs t ht hst
  have hfTil_aesm : AEStronglyMeasurable fTil volume :=
    ((aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
      hf_lp.aestronglyMeasurable).congr hfTil_ae_f₀.symm
  refine ⟨fTil, hfTil_ae_Ω, hfTil_acl, hline_any_g, fun g hg ↦ ?_⟩
  obtain ⟨hg_lp, _⟩ := isWeakStarUpperGradient_iff.1 hg
  have hBadMD_null : volume {x ∈ Ωset Ω | ¬ ∃ L : ℝ,
      Tendsto (fun h : ℝ ↦ ‖fTil (x + h • coordUnit j) - fTil x‖ / |h|) (𝓝[≠] 0) (𝓝 L) ∧
        L ≤ g x} = 0 := by
    rw [TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero (coordUnit j) (norm_coordUnit j)
      (nullMeasurableSet_bad_metricDeriv j hBadY_meas hBadY_null hfTil_aesm hfTil_cont_good
        hg_lp.aestronglyMeasurable.aemeasurable)]
    filter_upwards [hline_any_g g hg, ae_coordLine_of_ae_restrict j hg.ae_nonneg] with y hyB hyNN
    have hres := (ae_restrict_iff' (isOpen_preimage_coordLine Ω j y).measurableSet).1
      (ae_line_tendsto_norm_div_le (isOpen_preimage_coordLine Ω j y) hyNN
        (fun a b hab hsub ↦ (hyB a b hab hsub).1) (fun a b hab hsub ↦ (hyB a b hab hsub).2))
    refine compl_mem_ae_iff.1 (hres.mono fun t ht hmem ↦ ?_)
    simp only [mem_ofPred_eq, ← coordLine_def] at hmem; obtain ⟨L, hL_tend, hL_le⟩ := ht hmem.1
    exact hmem.2 ⟨L, by simpa only [coordLine_add] using hL_tend, hL_le⟩
  rw [ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
  exact measure_mono_null (fun x hx ↦ by simpa only [mem_ofPred_eq, not_imp] using hx) hBadMD_null
end ACLRepresentativeWeakStar

section ReshetnyakEquality
variable {n : ℕ}
/-- Every weak upper gradient of `f : Ω → V*` is a weak-$*$ upper gradient of `f`. -/
theorem IsWeakUpperGradient.isWeakStarUpperGradient {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakUpperGradient Ω p f g) : IsWeakStarUpperGradient Ω p f g := by
  obtain ⟨hg_lp, hg_grad⟩ := isWeakUpperGradient_iff.1 hg
  refine isWeakStarUpperGradient_iff.2 ⟨hg_lp, fun v ↦ ?_⟩
  let ιv : StrongDual ℝ (StrongDual ℝ V) := NormedSpace.inclusionInDoubleDualLi ℝ v
  have hnorm : ‖ιv‖ = ‖v‖ := (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map v
  have heval : (fun y ↦ ιv (f y)) = (fun y ↦ f y v) := rfl
  simpa only [heval, hnorm] using hg_grad ιv
/-- Every Reshetnyak–Sobolev map `f ∈ R^{1,p}(Ω; V*)` belongs to `R^{1,p}_*(Ω; V*)`. -/
theorem MemReshetnyakSobolev.memReshetnyakWeakStarSobolev {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    (hf : MemReshetnyakSobolev Ω p f) : MemReshetnyakWeakStarSobolev Ω p f := by
  obtain ⟨hf_lp, hf_sob, g, hg⟩ := memReshetnyakSobolev_def Ω p f ▸ hf
  rw [memReshetnyakWeakStarSobolev_def]
  exact ⟨hf_lp, fun v ↦ hf_sob (NormedSpace.inclusionInDoubleDualLi ℝ v),
    ⟨g, hg.isWeakStarUpperGradient⟩⟩
/-- For `f ∈ R^{1,p}(Ω; V*)`, `‖f‖_{R^{1,p}_*} ≤ ‖f‖_{R^{1,p}}`. -/
theorem reshetnyakWeakStarSobolevSeminorm_le_reshetnyakSobolevSeminorm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} (hf : MemReshetnyakSobolev Ω p f) :
    reshetnyakWeakStarSobolevSeminorm Ω p f ≤ reshetnyakSobolevSeminorm Ω p f := by
  obtain ⟨_, _, g, hg⟩ := memReshetnyakSobolev_def Ω p f ▸ hf
  have hne : ((fun h : Euc n → ℝ ↦ (eLpNorm h p (resVol Ω)).toReal) ''
      {h | IsWeakUpperGradient Ω p f h}).Nonempty := ⟨_, ⟨g, hg, rfl⟩⟩
  rw [reshetnyakWeakStarSobolevSeminorm_def, reshetnyakSobolevSeminorm_def]
  exact add_le_add_right (csInf_le_csInf (bddBelow_image_isWeakStarUpperGradient Ω p f) hne
    (image_mono fun _ h ↦ h.isWeakStarUpperGradient)) _
private lemma exists_hasWeakLineDerivOn_and_le_of_memReshetnyakWeakStarSobolev {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens (Euc n)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Euc n → StrongDual ℝ V} (hf : MemReshetnyakWeakStarSobolev Ω p f)
    {g : Euc n → ℝ} (hg : IsWeakStarUpperGradient Ω p f g)
    (vStarStar : StrongDual ℝ (StrongDual ℝ V)) (j : Fin n) :
    ∃ dj : Euc n → ℝ, MemLp dj p (resVol Ω) ∧
      TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ vStarStar (f x)) dj (coordUnit j) ∧
      ∀ᵐ x ∂resVol Ω, 0 ≤ ‖vStarStar‖ * g x ∧ |dj x| ≤ ‖vStarStar‖ * g x := by
  rcases subsingleton_or_nontrivial V with hsubV | hntV
  · have : Subsingleton (StrongDual ℝ V) :=
      ⟨fun α β ↦ by ext v; rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
    have hv0 : vStarStar = 0 := by ext α; rw [Subsingleton.elim α 0, map_zero, zero_apply]
    subst hv0; have hfn : (fun x : Euc n ↦ (0 : StrongDual ℝ (StrongDual ℝ V)) (f x)) = 0 := rfl
    refine ⟨0, MemLp.zero, hfn ▸ TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ ↦ by simp⟩,
      Eventually.of_forall fun _ ↦ by simp⟩
  · have hf_lp := memBochnerLp_iff_memLp.1 (memReshetnyakWeakStarSobolev_def Ω p f ▸ hf).1
    obtain ⟨hg_lp, _⟩ := isWeakStarUpperGradient_iff.1 hg
    obtain ⟨fTil, hfTil_ae, hfTil_acl, _, hfTil_md⟩ :=
      exists_aclAlong_rep_of_memReshetnyakWeakStarSobolev hp hf j
    let u₀ : Euc n → ℝ := fun x ↦ vStarStar (f x)
    have hu₀_lp : MemLp u₀ p (resVol Ω) := vStarStar.comp_memLp' hf_lp
    let uTil : Euc n → ℝ := (Ωset Ω).indicator (fun x ↦ vStarStar (fTil x))
    have huTil_ae_Ω : uTil =ᵐ[resVol Ω] u₀ := by
      filter_upwards [hfTil_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hxf hxΩ
      simp only [uTil, u₀, indicator_of_mem hxΩ, hxf]
    have huTil_aesm : AEStronglyMeasurable uTil volume :=
      (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
        (hu₀_lp.aestronglyMeasurable.congr (hfTil_ae.symm.fun_comp vStarStar))
    have huTil_acl : IsACLAlong Ω j uTil := by
      have hcomp := hfTil_acl.lipschitzWith_comp vStarStar.lipschitzWith
      rw [isACLAlong_iff] at hcomp ⊢
      filter_upwards [hcomp] with y hy a b hab hsb
      exact (hy a b hab hsb).congr fun t ht ↦ by simp [uTil, hsb t (uIcc_of_le hab ▸ ht)]
    let step (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    let dq (k : ℕ) (x : Euc n) : ℝ := ((k : ℝ) + 1) * (uTil (x + step k • coordUnit j) - uTil x)
    have hdq_sm (k : ℕ) : AEStronglyMeasurable (dq k) volume :=
      ((huTil_aesm.comp_measurePreserving
        (measurePreserving_add_right volume (step k • coordUnit j))).sub
          huTil_aesm).const_smul ((k : ℝ) + 1)
    let dqM (k : ℕ) := (hdq_sm k).mk (dq k)
    have hdqM_sm (k : ℕ) : StronglyMeasurable (dqM k) := (hdq_sm k).stronglyMeasurable_mk
    have hdq_ae : ∀ᵐ x ∂volume, ∀ k, dq k x = dqM k x := ae_all_iff.2 fun k ↦ (hdq_sm k).ae_eq_mk
    let dj (x : Euc n) : ℝ := limUnder atTop (dqM · x)
    let ConvDQ := {x : Euc n | ∃ c : ℝ, Tendsto (dqM · x) atTop (𝓝 c)}
    have hseq : Tendsto step atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, univ_mem' fun _ ↦ ne_of_gt (by positivity)⟩
    have hline_dq : ∀ᵐ y : Ortho j ∂volume,
        ∀ᵐ t ∂volume.restrict {t : ℝ | coordLine j y t ∈ Ωset Ω},
          Tendsto (dqM · (coordLine j y t)) atTop (𝓝 (deriv (uTil ∘ coordLine j y) t)) := by
      filter_upwards [(isACLAlong_iff Ω j uTil).1 huTil_acl,
        ae_coordLine_of_ae_restrict j (ae_restrict_of_ae hdq_ae)] with y hy_ac hy_eq
      have hraw : ∀ᵐ t ∂volume.restrict {t : ℝ | coordLine j y t ∈ Ωset Ω},
          Tendsto (dq · (coordLine j y t)) atTop (𝓝 (deriv (uTil ∘ coordLine j y) t)) := by
        rw [eq_iUnion_ratSeg_of_isOpen (isOpen_preimage_coordLine Ω j y), ae_restrict_iUnion_iff]
        intro q; have hab : (q.1.1 : ℝ) ≤ (q.1.2 : ℝ) := (Rat.cast_lt.2 q.2.1).le
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [(hy_ac _ _ hab q.2.2).ae_differentiableAt] with t htd htI
        refine ((htd (uIcc_of_le hab ▸ ⟨htI.1.le, htI.2.le⟩)).hasDerivAt.tendsto_slope_zero.comp
          hseq).congr fun k ↦ ?_
        simp only [Function.comp_apply, step, smul_eq_mul, one_div, inv_inv, dq, coordLine_add]
      filter_upwards [hraw, hy_eq] with t ht hteq; exact ht.congr hteq
    have hTend_ae_Ω : ∀ᵐ x ∂resVol Ω, Tendsto (dq · x) atTop (𝓝 (dj x)) := by
      have hBad_null : volume (Ωset Ω \ ConvDQ) = 0 := by
        rw [TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero (coordUnit j)
          (norm_coordUnit j) (Ω.isOpen.measurableSet.diff
            (StronglyMeasurable.measurableSet_exists_tendsto hdqM_sm)).nullMeasurableSet]
        filter_upwards [hline_dq] with y hy
        refine compl_mem_ae_iff.1 (((ae_restrict_iff'
          (isOpen_preimage_coordLine Ω j y).measurableSet).1 hy).mono fun t ht hmem ↦ ?_)
        simp only [Set.mem_sdiff, ← coordLine_def] at hmem; exact hmem.2 ⟨_, ht hmem.1⟩
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      filter_upwards [compl_mem_ae_iff.2 hBad_null, hdq_ae] with x hx hx_eq hxΩ
      obtain ⟨c, hc⟩ : x ∈ ConvDQ := by_contra fun hnc ↦ hx ⟨hxΩ, hnc⟩
      exact (by simpa only [dj, hc.limUnder_eq] using hc :
        Tendsto (dqM · x) atTop (𝓝 (dj x))).congr fun k ↦ (hx_eq k).symm
    have hdj_bound : ∀ᵐ x ∂resVol Ω, |dj x| ≤ ‖vStarStar‖ * g x := by
      filter_upwards [hTend_ae_Ω, hfTil_md g hg, ae_restrict_mem Ω.isOpen.measurableSet]
        with x hx_dq ⟨L, hL_tend, hL_le⟩ hxΩ
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      have hev : ∀ᶠ k : ℕ in atTop, |dq k x| ≤ ‖vStarStar‖ *
          (‖fTil (x + step k • coordUnit j) - fTil x‖ / |step k|) := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have hk_pos : 0 < step k := by dsimp [step]; positivity
        have hx_sh : x + step k • coordUnit j ∈ Ωset Ω := hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_coordUnit,
            mul_one, Real.norm_eq_abs, abs_of_pos hk_pos]
          exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN
        have hop : |vStarStar (fTil (x + step k • coordUnit j) - fTil x)| ≤
            ‖vStarStar‖ * ‖fTil (x + step k • coordUnit j) - fTil x‖ := by
          simpa only [Real.norm_eq_abs] using vStarStar.le_opNorm _
        calc |dq k x| = ((k : ℝ) + 1) * |vStarStar (fTil (x + step k • coordUnit j) - fTil x)| := by
              dsimp only [dq, uTil]; rw [indicator_of_mem hx_sh, indicator_of_mem hxΩ, ← map_sub,
                abs_mul, abs_of_pos (by positivity)]
          _ ≤ ((k : ℝ) + 1) * (‖vStarStar‖ * ‖fTil (x + step k • coordUnit j) - fTil x‖) :=
              mul_le_mul_of_nonneg_left hop (by positivity)
          _ = ‖vStarStar‖ * (‖fTil (x + step k • coordUnit j) - fTil x‖ / |step k|) := by
              rw [abs_of_pos hk_pos]; dsimp [step]; rw [one_div, div_inv_eq_mul]; ring
      exact (le_of_tendsto_of_tendsto hx_dq.abs (tendsto_const_nhds.mul (hL_tend.comp hseq))
        hev).trans (mul_le_mul_of_nonneg_left hL_le (norm_nonneg vStarStar))
    have hdj_lp : MemLp dj p (resVol Ω) :=
      (hg_lp.const_mul ‖vStarStar‖).mono (StronglyMeasurable.limUnder hdqM_sm).aestronglyMeasurable
        (hdj_bound.mono fun _ hx ↦ (Real.norm_eq_abs _).trans_le (hx.trans (le_abs_self _)))
    have hweak_uTil : TauCeti.HasWeakLineDerivOn volume Ω uTil dj (coordUnit j) :=
      hasWeakLineDerivOn_of_isACLAlong
        (locallyIntegrableOn_of_memLp hp (hu₀_lp.ae_eq huTil_ae_Ω.symm))
        (locallyIntegrableOn_of_memLp hp hdj_lp) huTil_acl
        (hline_dq.mono fun _ hy ↦ hy.mono fun _ ht ↦ ht.limUnder_eq.symm)
    refine ⟨dj, hdj_lp, hweak_uTil.congr_ae huTil_ae_Ω, ?_⟩
    filter_upwards [hg.ae_nonneg, hdj_bound] with x hnn hbd
    exact ⟨mul_nonneg (norm_nonneg vStarStar) hnn, hbd⟩
/-- If `f ∈ R^{1,p}_*(Ω; V*)` (`1 ≤ p`) and `g` is a weak-$*$ upper gradient of `f`, then
`x ↦ √n * g x` is a weak upper gradient of `f`. -/
theorem IsWeakStarUpperGradient.sqrt_mul_isWeakUpperGradient {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    (hf : MemReshetnyakWeakStarSobolev Ω p f) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakStarUpperGradient Ω p f g) :
    IsWeakUpperGradient Ω p f (fun x ↦ Real.sqrt n * g x) := by
  obtain ⟨hg_lp, _⟩ := isWeakStarUpperGradient_iff.1 hg
  rw [isWeakUpperGradient_iff]; refine ⟨hg_lp.const_mul (Real.sqrt n), fun vSS ↦ ?_⟩
  choose dj _ hdj_weak hdj_bound using fun j : Fin n ↦
    exists_hasWeakLineDerivOn_and_le_of_memReshetnyakWeakStarSobolev hp hf hg vSS j
  rcases eq_or_ne n 0 with rfl | hn0
  · filter_upwards [norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn hdj_weak] with x hx; simp [hx]
  · let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
    filter_upwards [norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn hdj_weak,
      ae_all_iff.2 hdj_bound] with x hx_grad hx_dj
    rw [hx_grad]
    have hsum : ∑ j : Fin n, (dj j x) ^ 2 ≤ (‖vSS‖ * (Real.sqrt n * g x)) ^ 2 := by
      calc ∑ j : Fin n, (dj j x) ^ 2 = ∑ j : Fin n, |dj j x| ^ 2 := by simp [sq_abs]
        _ ≤ ∑ _ : Fin n, (‖vSS‖ * g x) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hx_dj j).2 2
        _ = Real.sqrt n ^ 2 * (‖vSS‖ * g x) ^ 2 := by simp [Real.sq_sqrt (Nat.cast_nonneg n)]
        _ = (‖vSS‖ * (Real.sqrt n * g x)) ^ 2 := by ring
    have hnn : 0 ≤ ‖vSS‖ * (Real.sqrt n * g x) := by
      have : ‖vSS‖ * (Real.sqrt n * g x) = Real.sqrt n * (‖vSS‖ * g x) := by ring
      exact this ▸ mul_nonneg (Real.sqrt_nonneg _) (hx_dj j₀).1
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hnn)
/-- Every `f ∈ R^{1,p}_*(Ω; V*)` (`1 ≤ p`) belongs to `R^{1,p}(Ω; V*)`. -/
theorem MemReshetnyakWeakStarSobolev.memReshetnyakSobolev {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    (hf : MemReshetnyakWeakStarSobolev Ω p f) : MemReshetnyakSobolev Ω p f := by
  obtain ⟨hf_blp, _, g, hg⟩ := memReshetnyakWeakStarSobolev_def Ω p f ▸ hf
  rw [memReshetnyakSobolev_def]
  refine ⟨hf_blp, fun vStarStar ↦ (memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp).2
    ⟨vStarStar.comp_memLp' (memBochnerLp_iff_memLp.1 hf_blp), fun j ↦ ?_⟩,
    ⟨fun x ↦ Real.sqrt n * g x, hg.sqrt_mul_isWeakUpperGradient hp hf⟩⟩
  rcases exists_hasWeakLineDerivOn_and_le_of_memReshetnyakWeakStarSobolev hp hf hg vStarStar j
    with ⟨dj, hdj_lp, hdj_weak, _⟩; exact ⟨dj, hdj_lp, hdj_weak⟩
/-- Equivalence between `MemReshetnyakWeakStarSobolev` and `MemReshetnyakSobolev` for `1 ≤ p`. -/
theorem memReshetnyakWeakStarSobolev_iff_memReshetnyakSobolev {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} :
    MemReshetnyakWeakStarSobolev Ω p f ↔ MemReshetnyakSobolev Ω p f :=
  ⟨fun hf ↦ hf.memReshetnyakSobolev hp, fun hf ↦ hf.memReshetnyakWeakStarSobolev⟩
/-- Set equality $R^{1,p}_*(\Omega; V^*) = R^{1,p}(\Omega; V^*)$ for `1 ≤ p`. -/
theorem reshetnyakWeakStarSobolevSet_eq_reshetnyakSobolevSet (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Ω : Opens (EuclideanSpace ℝ (Fin n))) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    reshetnyakWeakStarSobolevSet V Ω p = reshetnyakSobolevSet (StrongDual ℝ V) Ω p := by
  ext f; simp only [mem_reshetnyakWeakStarSobolevSet, mem_reshetnyakSobolevSet,
    memReshetnyakWeakStarSobolev_iff_memReshetnyakSobolev hp]
/-- For `n ≥ 1`, `1 ≤ p`, and `f ∈ R^{1,p}_*(Ω; V*)`, `‖f‖_{R^{1,p}} ≤ √n · ‖f‖_{R^{1,p}_*}`. -/
theorem reshetnyakSobolevSeminorm_le_sqrt_mul_reshetnyakWeakStarSobolevSeminorm [NeZero n]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    (hf : MemReshetnyakWeakStarSobolev Ω p f) :
    reshetnyakSobolevSeminorm Ω p f ≤ Real.sqrt n * reshetnyakWeakStarSobolevSeminorm Ω p f := by
  have hsqrt1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (NeZero.pos n))
  have hpos : 0 < Real.sqrt n := zero_lt_one.trans_le hsqrt1
  obtain ⟨_, _, g₀, hg₀⟩ := memReshetnyakWeakStarSobolev_def Ω p f ▸ hf
  rw [reshetnyakSobolevSeminorm_def, reshetnyakWeakStarSobolevSeminorm_def, mul_add]
  refine add_le_add (le_mul_of_one_le_left ENNReal.toReal_nonneg hsqrt1) ?_
  rw [← div_le_iff₀' hpos]; refine le_csInf ⟨(eLpNorm g₀ p (resVol Ω)).toReal, ⟨g₀, hg₀, rfl⟩⟩ ?_
  rintro _ ⟨g, hg, rfl⟩; rw [div_le_iff₀' hpos]
  have hmem : (eLpNorm (fun x ↦ Real.sqrt n * g x) p (resVol Ω)).toReal ∈
      (fun h : Euc n → ℝ ↦ (eLpNorm h p (resVol Ω)).toReal) '' {h | IsWeakUpperGradient Ω p f h} :=
    ⟨fun x ↦ Real.sqrt n * g x, hg.sqrt_mul_isWeakUpperGradient hp hf, rfl⟩
  refine (csInf_le (bddBelow_image_isWeakUpperGradient Ω p f) hmem).trans_eq ?_
  have hsmul : (fun x ↦ Real.sqrt n * g x) = Real.sqrt n • g := rfl
  rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_of_nonneg (Real.sqrt_nonneg n)]
/-- **Equality $R^{1,p}_*(\Omega; V^*) = R^{1,p}(\Omega; V^*)$ and seminorm equivalence.** -/
theorem reshetnyakWeakStarSobolev_eq_and_seminorm_bounds [NeZero n] (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    reshetnyakWeakStarSobolevSet V Ω p = reshetnyakSobolevSet (StrongDual ℝ V) Ω p ∧
      ∀ f ∈ reshetnyakWeakStarSobolevSet V Ω p,
        reshetnyakWeakStarSobolevSeminorm Ω p f ≤ reshetnyakSobolevSeminorm Ω p f ∧
        reshetnyakSobolevSeminorm Ω p f ≤
          Real.sqrt n * reshetnyakWeakStarSobolevSeminorm Ω p f := by
  refine ⟨reshetnyakWeakStarSobolevSet_eq_reshetnyakSobolevSet V Ω hp, fun f hf ↦ ?_⟩
  rw [mem_reshetnyakWeakStarSobolevSet] at hf
  exact ⟨reshetnyakWeakStarSobolevSeminorm_le_reshetnyakSobolevSeminorm
    (hf.memReshetnyakSobolev hp),
    reshetnyakSobolevSeminorm_le_sqrt_mul_reshetnyakWeakStarSobolevSeminorm hp hf⟩
end ReshetnyakEquality
end Papers.arxiv_2106_15449
