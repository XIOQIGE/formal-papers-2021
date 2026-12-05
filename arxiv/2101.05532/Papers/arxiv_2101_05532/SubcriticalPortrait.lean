module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative
public import Papers.arxiv_2101_05532.SubcriticalAntifunnel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2101_05532.QSS
import Papers.arxiv_2101_05532.SubcriticalBarrier
import Papers.arxiv_2101_05532.SubcriticalLyapunov

/-!
# Uniqueness of the Subcritical Distinguished Trajectory $P_1 \to P_0$

Uniqueness up to time translation of the distinguished trajectory connecting the saddle $P_1$ at
infinity to $P_0 = (\widehat{s}, \widehat{c})$ in the generic subcritical regime
($k_0 < k_2 e_T$), proved via graph contraction on `rightAntifunnel` on both `poincareSphere` and
$\mathbb{R}^2$ (`arXiv:2101.05532v1`, `openMM1.tex`, Proposition ``).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.exists_unique_distinguished_sphere_subcritical`:
  existence and uniqueness up to time shift on `poincareSphere`.
* `Papers.arxiv_2101_05532.ReactionRates.exists_unique_distinguished_planar_subcritical`:
  existence and uniqueness up to time shift on `firstQuadrant`, asymptotic to $c = e_T$.

## Source correspondence

* `openMM1.tex` §6, Proposition `` (lines 719--721) and Appendix B proof
  (lines 1023--1025).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

private lemma unique_sphere_subcritical {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS₁ : ∀ t, γ₁ t ∈ poincareSphere) (hS₂ : ∀ t, γ₂ t ∈ poincareSphere)
    (h2₁ : ∀ t, 0 < γ₁ t 2) (h2₂ : ∀ t, 0 < γ₂ t 2)
    (hd₁ : ∀ t, HasDerivAt γ₁ (r.sphereField (γ₁ t)) t)
    (hd₂ : ∀ t, HasDerivAt γ₂ (r.sphereField (γ₂ t)) t)
    (hb₁ : Tendsto γ₁ atBot (𝓝 equatorP1)) (hb₂ : Tendsto γ₂ atBot (𝓝 equatorP1)) :
    ∃ τ : ℝ, ∀ t : ℝ, γ₂ t = γ₁ (t + τ) := by
  obtain ⟨hk1, hk2, _, _, hs_nn, _, _⟩ := r.subcritical_pos hr hgen hcap
  have hkm1 : 0 ≤ r.km1 := (isNonneg_iff.mp hr).2.2.2.2
  obtain ⟨T₁, h1_af, hs1_bot, _⟩ :=
    r.eventually_rightAntifunnel_of_tendsto_P1 hr hgen hcap hS₁ h2₁ hd₁ hb₁
  obtain ⟨T₂, h2_af, hs2_bot, _⟩ :=
    r.eventually_rightAntifunnel_of_tendsto_P1 hr hgen hcap hS₂ h2₂ hd₂ hb₂
  let s₁ := fun t ↦ (centralProj (γ₁ t)).1; let c₁ := fun t ↦ (centralProj (γ₁ t)).2
  let s₂ := fun t ↦ (centralProj (γ₂ t)).1; let c₂ := fun t ↦ (centralProj (γ₂ t)).2
  have hcp₁ := r.hasDerivAt_centralProj_of_sphere hS₁ h2₁ hd₁
  have hcp₂ := r.hasDerivAt_centralProj_of_sphere hS₂ h2₂ hd₂
  have hs_neg : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ},
      (∀ t, 0 < γ t 2) → (∀ t ≤ T, r.stationaryPt.1 + 1 ≤ (centralProj (γ t)).1 ∧
        (centralProj (γ t)).2 < r.sNullcline (centralProj (γ t)).1 ∧
        centralProj (γ t) ∈ r.rightAntifunnel) →
      ∀ t ≤ T, γ t 2 * r.sDot (centralProj (γ t)).1 (centralProj (γ t)).2 < 0 :=
    fun {γ} {_} h2 haf t ht ↦ by
      have hpos : 0 < (centralProj (γ t)).1 := hs_nn.trans_lt (by linarith [(haf t ht).1])
      have h1 : 0 < r.k1 * (centralProj (γ t)).1 + r.km1 :=
        add_pos_of_pos_of_nonneg (mul_pos hk1 hpos) hkm1
      have hsd : r.sDot (centralProj (γ t)).1 (centralProj (γ t)).2 < 0 := by
        rw [r.sDot_factorization h1.ne']
        exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr (haf t ht).2.1)
      exact mul_neg_of_pos_of_neg (h2 t) hsd
  obtain ⟨τ₁, hτ1_m, hτ1_d⟩ := exists_inv_Iic
    (fun t ↦ (hd_fst (hcp₁ t)).congr_deriv (by simp [field_apply])) (hs_neg h2₁ h1_af) hs1_bot
  obtain ⟨τ₂, hτ2_m, hτ2_d⟩ := exists_inv_Iic
    (fun t ↦ (hd_fst (hcp₂ t)).congr_deriv (by simp [field_apply])) (hs_neg h2₂ h2_af) hs2_bot
  let S₁ := max (s₁ T₁) (s₂ T₂) + 1
  have hS1_1 : s₁ T₁ < S₁ := by dsimp [S₁]; linarith [le_max_left (s₁ T₁) (s₂ T₂)]
  have hS1_2 : s₂ T₂ < S₁ := by dsimp [S₁]; linarith [le_max_right (s₁ T₁) (s₂ T₂)]
  let C₁ : ℝ → ℝ := fun s ↦ c₁ (τ₁ s)
  let C₂ : ℝ → ℝ := fun s ↦ c₂ (τ₂ s)
  let G : ℝ → ℝ := fun s ↦ (C₁ s - C₂ s) ^ 2
  have hC1_af : ∀ s ≥ S₁, centralProj (γ₁ (τ₁ s)) = (s, C₁ s) ∧ τ₁ s ≤ T₁ ∧
      centralProj (γ₁ (τ₁ s)) ∈ r.rightAntifunnel ∧ r.sDot s (C₁ s) < 0 := fun s hs ↦ by
    have hm := hτ1_m s (by linarith)
    refine ⟨Prod.ext hm.2 rfl, hm.1, (h1_af (τ₁ s) hm.1).2.2, ?_⟩
    have hpos : 0 < s := hs_nn.trans_lt (by linarith [(h1_af (τ₁ s) hm.1).1, hm.2])
    have h1 : 0 < r.k1 * s + r.km1 := add_pos_of_pos_of_nonneg (mul_pos hk1 hpos) hkm1
    rw [r.sDot_factorization h1.ne']
    have hlt := (h1_af (τ₁ s) hm.1).2.1
    change (centralProj (γ₁ (τ₁ s))).2 < r.sNullcline (centralProj (γ₁ (τ₁ s))).1 at hlt
    rw [hm.2] at hlt; exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr hlt)
  have hC2_af : ∀ s ≥ S₁, centralProj (γ₂ (τ₂ s)) = (s, C₂ s) ∧ τ₂ s ≤ T₂ ∧
      centralProj (γ₂ (τ₂ s)) ∈ r.rightAntifunnel ∧ r.sDot s (C₂ s) < 0 := fun s hs ↦ by
    have hm := hτ2_m s (by linarith)
    refine ⟨Prod.ext hm.2 rfl, hm.1, (h2_af (τ₂ s) hm.1).2.2, ?_⟩
    have hpos : 0 < s := hs_nn.trans_lt (by linarith [(h2_af (τ₂ s) hm.1).1, hm.2])
    have h1 : 0 < r.k1 * s + r.km1 := add_pos_of_pos_of_nonneg (mul_pos hk1 hpos) hkm1
    rw [r.sDot_factorization h1.ne']
    have hlt := (h2_af (τ₂ s) hm.1).2.1
    change (centralProj (γ₂ (τ₂ s))).2 < r.sNullcline (centralProj (γ₂ (τ₂ s))).1 at hlt
    rw [hm.2] at hlt; exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr hlt)
  have hG_deriv : ∀ s ≥ S₁, HasDerivAt G
      (2 * (C₁ s - C₂ s) ^ 2 * (r.k1 * (r.k2 * r.eT - r.k0) * s - r.k0 * (r.km1 + r.k2)) /
        (r.sDot s (C₁ s) * r.sDot s (C₂ s))) s := fun s hs ↦ by
    have h1d : HasDerivAt C₁ (r.cDot s (C₁ s) / r.sDot s (C₁ s)) s := by
      refine ((hd_snd (hcp₁ (τ₁ s))).comp s (hτ1_d s (by linarith)).2).congr_deriv ?_
      have hsd := (hC1_af s hs).2.2.2; have h2 := (h2₁ (τ₁ s)).ne'
      have hseq : (centralProj (γ₁ (τ₁ s))).1 = s := (hτ1_m s (by linarith)).2
      have hceq : (centralProj (γ₁ (τ₁ s))).2 = C₁ s := rfl
      simp only [Prod.smul_snd, smul_eq_mul, field_apply, hseq, hceq]
      field_simp [h2, hsd.ne']
    have h2d : HasDerivAt C₂ (r.cDot s (C₂ s) / r.sDot s (C₂ s)) s := by
      refine ((hd_snd (hcp₂ (τ₂ s))).comp s (hτ2_d s (by linarith)).2).congr_deriv ?_
      have hsd := (hC2_af s hs).2.2.2; have h2 := (h2₂ (τ₂ s)).ne'
      have hseq : (centralProj (γ₂ (τ₂ s))).1 = s := (hτ2_m s (by linarith)).2
      have hceq : (centralProj (γ₂ (τ₂ s))).2 = C₂ s := rfl
      simp only [Prod.smul_snd, smul_eq_mul, field_apply, hseq, hceq]
      field_simp [h2, hsd.ne']
    refine ((h1d.sub h2d).pow 2).congr_deriv ?_
    have hsd1 := (hC1_af s hs).2.2.2.ne'; have hsd2 := (hC2_af s hs).2.2.2.ne'
    have hcross : r.cDot s (C₁ s) * r.sDot s (C₂ s) - r.cDot s (C₂ s) * r.sDot s (C₁ s) =
        (C₁ s - C₂ s) * (r.k1 * (r.k2 * r.eT - r.k0) * s - r.k0 * (r.km1 + r.k2)) := by
      rw [cDot_apply, cDot_apply, sDot_apply, sDot_apply]; ring
    rw [show ((C₁ - C₂) s) = C₁ s - C₂ s from rfl, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_ofNat]
    field_simp [hsd1, hsd2]
    calc (C₁ s - C₂ s) * (r.cDot s (C₁ s) * r.sDot s (C₂ s) - r.sDot s (C₁ s) * r.cDot s (C₂ s))
        = (C₁ s - C₂ s) *
            (r.cDot s (C₁ s) * r.sDot s (C₂ s) - r.cDot s (C₂ s) * r.sDot s (C₁ s)) := by ring
      _ = (C₁ s - C₂ s) *
            ((C₁ s - C₂ s) * (r.k1 * (r.k2 * r.eT - r.k0) * s - r.k0 * (r.km1 + r.k2))) := by
          rw [hcross]
      _ = (C₁ s - C₂ s) ^ 2 * (r.k1 * (r.k2 * r.eT - r.k0) * s - r.k0 * (r.km1 + r.k2)) := by
          ring
  have hG_mono : MonotoneOn G (Ici S₁) :=
    monotoneOn_of_deriv_nonneg (convex_Ici S₁)
      (fun s hs ↦ (hG_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hG_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' : S₁ ≤ s := interior_subset hs
        rw [(hG_deriv s hs').deriv]
        have hs_gt : r.stationaryPt.1 < s := by
          have := (h1_af (τ₁ s) (hC1_af s hs').2.1).1
          rw [show (centralProj (γ₁ (τ₁ s))).1 = s from (hτ1_m s (by linarith)).2] at this
          linarith
        have hlin : 0 < r.k1 * (r.k2 * r.eT - r.k0) * s - r.k0 * (r.km1 + r.k2) := by
          rw [stationaryPt_fst, div_lt_iff₀ (mul_pos hk1 (sub_pos.mpr hcap))] at hs_gt
          linarith
        have hden : 0 < r.sDot s (C₁ s) * r.sDot s (C₂ s) :=
          mul_pos_of_neg_of_neg (hC1_af s hs').2.2.2 (hC2_af s hs').2.2.2
        exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hlin.le) hden.le
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hdiff : Tendsto (fun s ↦ r.sNullcline s - r.cNullcline s) atTop (𝓝 0) := by
      simpa using (r.tendsto_sNullcline_atTop hr hgen hcap).sub
        (r.tendsto_cNullcline_atTop hr hgen hcap)
    have hdiff2 : Tendsto (fun s ↦ (r.sNullcline s - r.cNullcline s) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hdiff.pow 2
    exact squeeze_zero_norm'
      ((eventually_ge_atTop S₁).mono fun s hs ↦ by
        have hc1 := mem_rightAntifunnel_iff.mp (hC1_af s hs).2.2.1
        have hc2 := mem_rightAntifunnel_iff.mp (hC2_af s hs).2.2.1
        rw [(hC1_af s hs).1] at hc1; rw [(hC2_af s hs).1] at hc2
        have hle : |C₁ s - C₂ s| ≤ r.sNullcline s - r.cNullcline s :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs, show G s = (C₁ s - C₂ s) ^ 2 from rfl, abs_sq, ← sq_abs (C₁ s - C₂ s)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2)
      hdiff2
  have hG0 : G S₁ = 0 := le_antisymm (ge_of_tendsto hG_lim
    ((eventually_ge_atTop S₁).mono fun s hs ↦ show G S₁ ≤ G s from hG_mono le_rfl hs hs))
    (sq_nonneg _)
  have hC_eq : C₁ S₁ = C₂ S₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp hG0)
  have hγ_eq : γ₁ (τ₁ S₁) = γ₂ (τ₂ S₁) := by
    have hp1 : centralProj (γ₁ (τ₁ S₁)) = centralProj (γ₂ (τ₂ S₁)) := by
      rw [(hC1_af S₁ le_rfl).1, (hC2_af S₁ le_rfl).1, hC_eq]
    rw [← liftUpperHemisphere_centralProj (hS₁ (τ₁ S₁)) (h2₁ (τ₁ S₁)),
      ← liftUpperHemisphere_centralProj (hS₂ (τ₂ S₁)) (h2₂ (τ₂ S₁)), hp1]
  obtain ⟨δ, _, _, _, huniq⟩ := r.existsUnique_globalSolution_sphereField (γ₂ (τ₂ S₁))
  have heq1 : (fun u ↦ γ₁ (u + τ₁ S₁)) = δ := huniq _ (by simpa using hγ_eq) fun u ↦
    ((hd₁ (u + τ₁ S₁)).scomp u ((hasDerivAt_id' u).add_const (τ₁ S₁))).congr_deriv
      (one_smul _ _)
  have heq2 : (fun u ↦ γ₂ (u + τ₂ S₁)) = δ := huniq _ (by simp) fun u ↦
    ((hd₂ (u + τ₂ S₁)).scomp u ((hasDerivAt_id' u).add_const (τ₂ S₁))).congr_deriv
      (one_smul _ _)
  refine ⟨τ₁ S₁ - τ₂ S₁, fun t ↦ ?_⟩
  have h := congrFun (heq2.trans heq1.symm) (t - τ₂ S₁)
  simpa [sub_add_cancel, show t - τ₂ S₁ + τ₁ S₁ = t + (τ₁ S₁ - τ₂ S₁) by ring] using h

/-- Existence and uniqueness (up to time translation) on `poincareSphere` of the distinguished
trajectory connecting the saddle $P_1$ at infinity to $P_0 = (\widehat{s}, \widehat{c})$ in the
generic subcritical regime ($k_0 \ge 0$, $k_{-1} \ge 0$, $k_0 < k_2 e_T$). -/
theorem exists_unique_distinguished_sphere_subcritical {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t, γ t ∈ poincareSphere ∧ 0 ≤ γ t 0 ∧ 0 ≤ γ t 1 ∧ 0 < γ t 2) ∧
      (∀ t, HasDerivAt γ (r.sphereField (γ t)) t) ∧
      (∀ t ≤ 0, centralProj (γ t) ∈ r.rightAntifunnel) ∧
      Tendsto γ atBot (𝓝 equatorP1) ∧
      Tendsto γ atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto (fun t ↦ (centralProj (γ t)).1) atBot atTop ∧
      Tendsto (fun t ↦ (centralProj (γ t)).2) atBot (𝓝 r.eT) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 3),
        (∀ t, δ t ∈ poincareSphere) → (∀ t, HasDerivAt δ (r.sphereField (δ t)) t) →
        (∃ t, 0 < δ t 2) → Tendsto δ atBot (𝓝 equatorP1) →
        ∃ τ : ℝ, ∀ t : ℝ, δ t = γ (t + τ) := by
  obtain ⟨γ, hγ_dom, hγ_d, hγ_af, hγ_bot, hγ_top, hs_bot, hc_bot⟩ :=
    r.exists_distinguished_sphere_subcritical hr hgen hcap
  refine ⟨γ, hγ_dom, hγ_d, hγ_af, hγ_bot, hγ_top, hs_bot, hc_bot,
    fun δ hδS hδd ⟨t₀, ht₀⟩ hδ_bot ↦ ?_⟩
  have hδ2 : ∀ t, 0 < δ t 2 := fun t ↦
    (r.sphereField_sol_equator_sign ordConnected_univ (fun u _ ↦ (hδd u).hasDerivWithinAt)
      (mem_univ t₀) (mem_univ t)).2.1 ht₀
  exact r.unique_sphere_subcritical hr hgen hcap (fun t ↦ (hγ_dom t).1) hδS
    (fun t ↦ (hγ_dom t).2.2.2) hδ2 hγ_d hδd hγ_bot hδ_bot

/-- Existence and uniqueness (up to time translation) on $\mathbb{R}^2$ of the distinguished
trajectory in `firstQuadrant` connecting $P_1$ at infinity to $P_0 = (\widehat{s}, \widehat{c})$,
remaining in `rightAntifunnel` for all $t \le 0$ and asymptotic to $c = e_T$ as $t \to -\infty$. -/
theorem exists_unique_distinguished_planar_subcritical {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) :
    ∃ x : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt x (r.field (x t)) t) ∧
      (∀ t : ℝ, x t ∈ firstQuadrant) ∧
      (∀ t ≤ 0, x t ∈ r.rightAntifunnel) ∧
      Tendsto x atTop (𝓝 r.stationaryPt) ∧
      Tendsto (fun t ↦ (x t).1) atBot atTop ∧
      Tendsto (fun t ↦ (x t).2) atBot (𝓝 r.eT) ∧
      Tendsto (fun t ↦ liftUpperHemisphere (x t)) atBot (𝓝 equatorP1) ∧
      ∀ y : ℝ → ℝ × ℝ,
        (∀ t : ℝ, HasDerivAt y (r.field (y t)) t) →
        Tendsto (fun t ↦ liftUpperHemisphere (y t)) atBot (𝓝 equatorP1) →
        ∃ τ : ℝ, ∀ t : ℝ, y t = x (t + τ) := by
  obtain ⟨_, hk2, heT, _, hs_nn, _, _⟩ := r.subcritical_pos hr hgen hcap
  obtain ⟨γ, hγ_dom, hγ_d, hγ_af, hγ_bot, hγ_top, hs_bot, hc_bot, hγ_uniq⟩ :=
    r.exists_unique_distinguished_sphere_subcritical hr hgen hcap
  have hγ_c : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ_d s).continuousAt
  have h2_c : Continuous (fun s ↦ γ s 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hγ_c
  let t_map : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, γ u 2
  have ht_d : ∀ s, HasDerivAt t_map (γ s 2) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (h2_c.intervalIntegrable 0 s)
      (h2_c.stronglyMeasurableAtFilter volume (𝓝 s)) h2_c.continuousAt
  have hcp_d := r.hasDerivAt_centralProj_of_sphere (fun v ↦ (hγ_dom v).1)
    (fun v ↦ (hγ_dom v).2.2.2) hγ_d
  have ht_bot : Tendsto t_map atBot atBot := by
    refine tendsto_atBot.mpr fun B ↦ ?_
    let K := r.k0 + r.k2 * r.eT + 1
    have hK : 0 < K := by have := (isNonneg_iff.mp hr).1; positivity
    obtain ⟨T, hT⟩ := eventually_atBot.mp (hs_bot.eventually_ge_atTop
      ((centralProj (γ 0)).1 + (centralProj (γ 0)).2 + r.eT + K * (-B)))
    refine eventually_atBot.mpr ⟨min 0 T, fun s hs ↦ ?_⟩
    have hs0 : s ≤ 0 := hs.trans (min_le_left 0 T)
    have hsum_d : ∀ u, HasDerivAt (fun v ↦ (centralProj (γ v)).1 + (centralProj (γ v)).2)
        (γ u 2 * (r.k0 - r.k2 * (centralProj (γ u)).2)) u := fun u ↦
      ((hd_fst (hcp_d u)).add (hd_snd (hcp_d u))).congr_deriv (by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, field_apply]
        have hsc := r.sDot_add_cDot (centralProj (γ u)).1 (centralProj (γ u)).2
        rw [← hsc]; ring)
    have h1_c : Continuous (fun u ↦ γ u 1) :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hγ_c
    have hc_c : Continuous (fun u ↦ (centralProj (γ u)).2) := by
      rw [show (fun u ↦ (centralProj (γ u)).2) = (fun u ↦ γ u 1) / (fun u ↦ γ u 2) from
        funext fun u ↦ centralProj_snd (γ u)]
      exact h1_c.div h2_c fun u ↦ (hγ_dom u).2.2.2.ne'
    have hf_c : Continuous (fun u ↦ γ u 2 * (r.k0 - r.k2 * (centralProj (γ u)).2)) :=
      h2_c.mul (continuous_const.sub (continuous_const.mul hc_c))
    have hint_diff : (centralProj (γ 0)).1 + (centralProj (γ 0)).2 -
        ((centralProj (γ s)).1 + (centralProj (γ s)).2) =
        ∫ u in s..(0 : ℝ), γ u 2 * (r.k0 - r.k2 * (centralProj (γ u)).2) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hsum_d u)
        (hf_c.intervalIntegrable s 0)).symm
    have hbd_int : ∫ u in s..(0 : ℝ), (-K) * γ u 2 ≤
        ∫ u in s..(0 : ℝ), γ u 2 * (r.k0 - r.k2 * (centralProj (γ u)).2) :=
      intervalIntegral.integral_mono_on hs0 ((continuous_const.mul h2_c).intervalIntegrable s 0)
        (hf_c.intervalIntegrable s 0) fun u hu ↦ by
          obtain ⟨hsu, hcl, hcu⟩ := mem_rightAntifunnel_iff.mp (hγ_af u hu.2)
          have hc0 : 0 ≤ (centralProj (γ u)).2 :=
            (cNullcline_nonneg_le_eT hr (hs_nn.trans hsu.le)).1.trans hcl
          have hce : (centralProj (γ u)).2 ≤ r.eT :=
            hcu.trans (r.cNullcline_lt_sNullcline_of_gt_stationaryPt hr hgen hcap hsu).2.2
          have hk0 : 0 ≤ r.k0 := (isNonneg_iff.mp hr).1
          have hlin : -K ≤ r.k0 - r.k2 * (centralProj (γ u)).2 := by
            dsimp [K]; nlinarith [mul_le_mul_of_nonneg_left hce hk2.le]
          simpa [mul_comm (-K)] using mul_le_mul_of_nonneg_left hlin (hγ_dom u).2.2.2.le
    have htm_eq : -K * (-t_map s) = ∫ u in s..(0 : ℝ), (-K) * γ u 2 := by
      have hsym : t_map s = -∫ u in s..(0 : ℝ), γ u 2 := intervalIntegral.integral_symm s 0
      rw [intervalIntegral.integral_const_mul, hsym]; ring
    have hs_T := hT s (hs.trans (min_le_right 0 T))
    have hc_s : 0 ≤ (centralProj (γ s)).2 := by
      rw [centralProj_snd]; exact div_nonneg (hγ_dom s).2.2.1 (hγ_dom s).2.2.2.le
    have hsum_le : K * t_map s ≤ (centralProj (γ 0)).1 + (centralProj (γ 0)).2 -
        ((centralProj (γ s)).1 + (centralProj (γ s)).2) := by linarith
    have hKB : K * t_map s ≤ K * B := by
      calc K * t_map s ≤ (centralProj (γ 0)).1 + (centralProj (γ 0)).2 -
            ((centralProj (γ s)).1 + (centralProj (γ s)).2) := hsum_le
        _ ≤ K * B := by linarith [heT.le]
    exact le_of_mul_le_mul_left hKB hK
  have ht_top : Tendsto t_map atTop atTop := by
    let l₀ := liftUpperHemisphere r.stationaryPt 2 / 2
    have hl₀_pos : 0 < liftUpperHemisphere r.stationaryPt 2 :=
      liftUpperHemisphere_two_pos r.stationaryPt
    have hl₀ : 0 < l₀ := half_pos hl₀_pos
    have h2_top : Tendsto (fun s ↦ γ s 2) atTop (𝓝 (liftUpperHemisphere r.stationaryPt 2)) := by
      simpa [Function.comp_def] using
        ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto
          _).comp hγ_top
    obtain ⟨S, hS⟩ := eventually_atTop.mp (h2_top.eventually (Ici_mem_nhds (by
      change l₀ < liftUpperHemisphere r.stationaryPt 2; dsimp [l₀]; linarith)))
    let S₀ := max S 0
    refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨S₀ + max 0 ((B - t_map S₀) / l₀),
      fun s hs ↦ ?_⟩
    have hS0s : S₀ ≤ s := le_trans (le_add_of_nonneg_right (le_max_left _ _)) hs
    have hm := intervalIntegral.integral_mono_on hS0s
      (continuous_const.intervalIntegrable (μ := volume) S₀ s)
      (h2_c.intervalIntegrable (μ := volume) S₀ s) fun u hu ↦ hS u ((le_max_left S 0).trans hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (h2_c.intervalIntegrable (μ := volume) 0 S₀) (h2_c.intervalIntegrable (μ := volume) S₀ s)
    have hmul : B - t_map S₀ ≤ (s - S₀) * l₀ := by
      have : (B - t_map S₀) / l₀ ≤ s - S₀ := le_trans (le_max_right _ _) (by linarith)
      rwa [div_le_iff₀ hl₀] at this
    dsimp [t_map] at hadd ⊢; linarith
  obtain ⟨σ, hσm, htσ, hσt, hσ_bot, hσ_top, hσd⟩ :=
    exists_inv_global ht_d (fun s ↦ (hγ_dom s).2.2.2) ht_bot ht_top
  have hσ0 : σ 0 = 0 := by simpa [t_map] using hσt 0
  let x : ℝ → ℝ × ℝ := fun t ↦ centralProj (γ (σ t))
  have hx_d : ∀ t, HasDerivAt x (r.field (x t)) t := fun t ↦ by
    have hc : HasDerivAt (fun u ↦ centralProj (γ (σ u)))
        ((γ (σ t) 2)⁻¹ • ((γ (σ t) 2) • r.field (centralProj (γ (σ t))))) t :=
      (hcp_d (σ t)).scomp t (hσd t)
    refine hc.congr_deriv ?_
    rw [smul_smul, inv_mul_cancel₀ (hγ_dom (σ t)).2.2.2.ne', one_smul]
  have hx_Q : ∀ t, x t ∈ firstQuadrant := fun t ↦ by
    rw [mem_firstQuadrant_iff, centralProj_fst, centralProj_snd]
    exact ⟨div_nonneg (hγ_dom _).2.1 (hγ_dom _).2.2.2.le,
      div_nonneg (hγ_dom _).2.2.1 (hγ_dom _).2.2.2.le⟩
  have hx_af : ∀ t ≤ 0, x t ∈ r.rightAntifunnel := fun t ht ↦
    hγ_af (σ t) (hσ0 ▸ hσm.monotone ht)
  have hx_top : Tendsto x atTop (𝓝 r.stationaryPt) := by
    have hcont : ContinuousAt centralProj (liftUpperHemisphere r.stationaryPt) := by
      have hc (i : Fin 3) : ContinuousAt (fun X : EuclideanSpace ℝ (Fin 3) ↦ X i)
          (liftUpperHemisphere r.stationaryPt) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt
      have hne := (liftUpperHemisphere_two_pos r.stationaryPt).ne'
      rw [show centralProj = fun X : EuclideanSpace ℝ (Fin 3) ↦ (X 0 / X 2, X 1 / X 2) from
        funext centralProj_def]
      exact ((hc 0).div (hc 2) hne).prodMk ((hc 1).div (hc 2) hne)
    exact ((hcont.tendsto.comp hγ_top).comp hσ_top).trans_eq
      (by rw [centralProj_liftUpperHemisphere])
  have hx_bot1 : Tendsto (fun t ↦ (x t).1) atBot atTop := hs_bot.comp hσ_bot
  have hx_bot2 : Tendsto (fun t ↦ (x t).2) atBot (𝓝 r.eT) := hc_bot.comp hσ_bot
  have hx_botP1 : Tendsto (fun t ↦ liftUpperHemisphere (x t)) atBot (𝓝 equatorP1) :=
    (hγ_bot.comp hσ_bot).congr fun t ↦
      (liftUpperHemisphere_centralProj (hγ_dom (σ t)).1 (hγ_dom (σ t)).2.2.2).symm
  refine ⟨x, hx_d, hx_Q, hx_af, hx_top, hx_bot1, hx_bot2, hx_botP1, fun y hy_d hy_bot ↦ ?_⟩
  have hy_c : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
  obtain ⟨hdy1, hσy_d, τ_y, _, hστ_y, hτσ_y, hτy_bot, _, hτy_d⟩ := exists_arc_time_reparam hy_c
  let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ liftUpperHemisphere (y (τ_y s))
  have hδS : ∀ s, δ s ∈ poincareSphere := fun s ↦ liftUpperHemisphere_mem_poincareSphere _
  have hδ2 : ∀ s, 0 < δ s 2 := fun s ↦ liftUpperHemisphere_two_pos _
  have hδd : ∀ s, HasDerivAt δ (r.sphereField (δ s)) s := fun s ↦ by
    have hl := (r.hasDerivWithinAt_liftUpperHemisphere_of_field (J := univ)
      (fun u _ ↦ (hy_d u).hasDerivWithinAt) (mem_univ (τ_y s))).hasDerivAt univ_mem
    exact (hl.scomp s (hτy_d s)).congr_deriv (by
      rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le (hdy1 (τ_y s))).ne', one_smul])
  have hδ_bot : Tendsto δ atBot (𝓝 equatorP1) := hy_bot.comp hτy_bot
  obtain ⟨s₀, hs₀⟩ := hγ_uniq δ hδS hδd ⟨0, hδ2 0⟩ hδ_bot
  let σ_y : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, Real.sqrt (1 + (y u).1 ^ 2 + (y u).2 ^ 2)
  have hτ_σ : ∀ t, τ_y (σ_y t) = t := fun t ↦ hτσ_y t
  let φ : ℝ → ℝ := fun u ↦ t_map (σ_y u + s₀) - u
  have hφ_d : ∀ u, HasDerivAt φ 0 u := fun u ↦ by
    have h1 := ((ht_d (σ_y u + s₀)).comp u ((hσy_d u).add_const s₀)).sub (hasDerivAt_id u)
    refine h1.congr_deriv ?_
    have heq : δ (σ_y u) 2 = γ (σ_y u + s₀) 2 :=
      congrArg (fun X : EuclideanSpace ℝ (Fin 3) ↦ X 2) (hs₀ (σ_y u))
    dsimp [δ] at heq; rw [hτ_σ u, liftUpperHemisphere_two] at heq
    change γ (σ_y u + s₀) 2 * Real.sqrt (1 + (y u).1 ^ 2 + (y u).2 ^ 2) - 1 = 0
    rw [← heq]; change (1 / Real.sqrt _) * Real.sqrt _ - 1 = 0
    rw [one_div_mul_cancel (zero_lt_one.trans_le (hdy1 u)).ne', sub_self]
  have hφ_const : ∀ u, t_map (σ_y u + s₀) = u + t_map s₀ := fun u ↦ by
    have hc := is_const_of_deriv_eq_zero (fun v ↦ (hφ_d v).differentiableAt)
      (fun v ↦ (hφ_d v).deriv) u 0
    dsimp [φ] at hc
    rw [show σ_y 0 = 0 from intervalIntegral.integral_same, zero_add, sub_zero] at hc
    linarith
  refine ⟨t_map s₀, fun t ↦ ?_⟩
  have hγ_eq : δ (σ_y t) = γ (σ (t + t_map s₀)) := by
    rw [hs₀ (σ_y t), ← hφ_const t, hσt (σ_y t + s₀)]
  have hy_eq : centralProj (δ (σ_y t)) = y t := by
    dsimp [δ]; rw [hτ_σ t, centralProj_liftUpperHemisphere]
  rw [← hy_eq, hγ_eq]

end ReactionRates

end Papers.arxiv_2101_05532
