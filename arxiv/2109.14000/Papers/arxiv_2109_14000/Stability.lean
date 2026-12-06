module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C. H. Leung, María E. Gibbs, and Philip E. Paré, "The Impact of Vaccine Hesitancy on Epidemic
Spreading", arXiv:2109.14000 (v1), https://arxiv.org/abs/2109.14000. Original paper copyright (c)
2021 C. H. Leung, María E. Gibbs, and Philip E. Paré, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_14000.Equilibria

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# Global Asymptotic Stability of the Disease-Free Equilibrium

Global asymptotic stability (GAS) of the disease-free equilibrium on the admissible state simplex
$\mathcal{S}$, trajectory convergence for arbitrary initial times $t_0 \in \mathbb{R}$, and
parameter-regime instantiations from Sections III and IV of C. H. Leung, María E. Gibbs, and
Philip E. Paré, *"The Impact of Vaccine Hesitancy on Epidemic Spreading"*, `arXiv:2109.14000v1`.

## Main declarations

* `Papers.arxiv_2109_14000.«sirs-v».IsLyapunovStableOn`,
  `Papers.arxiv_2109_14000.«sirs-v».IsGloballyAttractiveOn`,
  `Papers.arxiv_2109_14000.«sirs-v».IsGloballyAsymptoticallyStableOn`: Lyapunov stability,
  global attractivity, and global asymptotic stability on a forward-invariant set.
* `Papers.arxiv_2109_14000.dfe_isGloballyAsymptoticallyStableOn_of_le`: sufficiency of
  $(1 - \kappa)\frac{\beta}{\gamma} \le 1$ for GAS of the DFE on $\mathcal{S}$.
* `Papers.arxiv_2109_14000.not_dfe_isGloballyAsymptoticallyStableOn_of_gt`: necessity of
  $(1 - \kappa)\frac{\beta}{\gamma} \le 1$ (instability of the DFE when an EEP exists).
* `Papers.arxiv_2109_14000.dfe_isGloballyAsymptoticallyStableOn_iff`: Theorem 1 — the DFE is
  globally asymptotically stable on $\mathcal{S}$ if and only if
  $(1 - \kappa)\frac{\beta}{\gamma} \le 1$.
* `Papers.arxiv_2109_14000.tendsto_dfeState_of_sirsvSolution`: convergence of any solution $z$ on
  $[t_0, \infty)$ starting in $\mathcal{S}$ to the DFE when
  $(1 - \kappa)\frac{\beta}{\gamma} \le 1$.
* `Papers.arxiv_2109_14000.section4_threshold_gas`,
  `Papers.arxiv_2109_14000.section4_superthreshold_gas`,
  `Papers.arxiv_2109_14000.section4_subthreshold_not_gas`: non-degenerate parameter instantiations
  from Section IV ($\beta = 1.6, \gamma = 0.8, \rho = 0.12, \omega = 0.2$).

## Source correspondence

* `main.tex` (`arXiv:2109.14000v1`):
  * Section III (line 1147): Theorem 1
    (`dfe_isGloballyAsymptoticallyStableOn_iff`, `tendsto_dfeState_of_sirsvSolution`).
  * Section IV (`Simulations`, lines 1387–1446): threshold behavior at $\kappa = 0.5$ when
    $\beta / \gamma = 2$ (`section4_threshold_gas`, `section4_superthreshold_gas`,
    `section4_subthreshold_not_gas`).
-/

public section

open Filter Set Topology
open scoped NNReal intervalIntegral

namespace Papers.arxiv_2109_14000

open «sirs-v»

/-! ### Stability definitions on an invariant subset -/

namespace «sirs-v»

/-- Lyapunov stability of a state $z^*$ on a subset $S \subseteq \mathbb{R}^4$ under a flow $\phi$:
trajectories starting in $S$ sufficiently close to $z^*$ remain within any prescribed
$\varepsilon$-ball of $z^*$ for all $t \ge 0$. -/
@[expose]
def IsLyapunovStableOn (φ : Flow ℝ (EuclideanSpace ℝ (Fin 4)))
    (S : Set (EuclideanSpace ℝ (Fin 4))) (zstar : EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z₀ ∈ S, dist z₀ zstar < δ → ∀ t ≥ 0, dist (φ t z₀) zstar < ε

end «sirs-v»

theorem isLyapunovStableOn_def (φ : Flow ℝ (EuclideanSpace ℝ (Fin 4)))
    (S : Set (EuclideanSpace ℝ (Fin 4))) (zstar : EuclideanSpace ℝ (Fin 4)) :
    IsLyapunovStableOn φ S zstar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ z₀ ∈ S, dist z₀ zstar < δ → ∀ t ≥ 0, dist (φ t z₀) zstar < ε :=
  Iff.rfl

namespace «sirs-v»

/-- Global attractivity of $z^*$ on $S$ under a flow $\phi$: every trajectory starting in $S$
converges to $z^*$ as $t \to \infty$. -/
@[expose]
def IsGloballyAttractiveOn (φ : Flow ℝ (EuclideanSpace ℝ (Fin 4)))
    (S : Set (EuclideanSpace ℝ (Fin 4))) (zstar : EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ z₀ ∈ S, Tendsto (fun t : ℝ ↦ φ t z₀) atTop (𝓝 zstar)

end «sirs-v»

theorem isGloballyAttractiveOn_def (φ : Flow ℝ (EuclideanSpace ℝ (Fin 4)))
    (S : Set (EuclideanSpace ℝ (Fin 4))) (zstar : EuclideanSpace ℝ (Fin 4)) :
    IsGloballyAttractiveOn φ S zstar ↔
      ∀ z₀ ∈ S, Tendsto (fun t : ℝ ↦ φ t z₀) atTop (𝓝 zstar) :=
  Iff.rfl

namespace «sirs-v»

/-- **Global asymptotic stability (GAS)** of $z^*$ on $S$ under a flow $\phi$: $z^*$ is both
Lyapunov stable on $S$ and globally attractive on $S$. -/
@[expose]
def IsGloballyAsymptoticallyStableOn (φ : Flow ℝ (EuclideanSpace ℝ (Fin 4)))
    (S : Set (EuclideanSpace ℝ (Fin 4))) (zstar : EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsLyapunovStableOn φ S zstar ∧ IsGloballyAttractiveOn φ S zstar

end «sirs-v»

theorem isGloballyAsymptoticallyStableOn_def (φ : Flow ℝ (EuclideanSpace ℝ (Fin 4)))
    (S : Set (EuclideanSpace ℝ (Fin 4))) (zstar : EuclideanSpace ℝ (Fin 4)) :
    IsGloballyAsymptoticallyStableOn φ S zstar ↔
      IsLyapunovStableOn φ S zstar ∧ IsGloballyAttractiveOn φ S zstar :=
  Iff.rfl

/-! ### Elementary scalar comparison and Barbălat-type convergence lemmas -/

private lemma le_of_le_zero_of_deriv_nonpos_above {x x' : ℝ → ℝ} {δ : ℝ}
    (hx : ∀ t ≥ 0, HasDerivAt x (x' t) t)
    (hx0 : x 0 ≤ δ)
    (hnonpos : ∀ t ≥ 0, δ < x t → x' t ≤ 0) :
    ∀ t ≥ 0, x t ≤ δ := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn x (Icc 0 t) := fun s hs ↦
    (hx s hs.1).continuousAt.continuousWithinAt
  let S : Set ℝ := {s ∈ Icc 0 t | x s ≤ δ}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hx0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    change IsClosed (Icc 0 t ∩ x ⁻¹' Iic δ)
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t :=
    lt_of_le_of_ne hs₀_mem.1.2 (fun h ↦ by have := hs₀_mem.2; rw [h] at this; linarith)
  have hcont_sub : ContinuousOn x (Icc s₀ t) := hcont.mono (Icc_subset_Icc hs₀_mem.1.1 le_rfl)
  have hderiv_sub : ∀ r ∈ Ioo s₀ t, HasDerivAt x (x' r) r := fun r hr ↦
    hx r (hs₀_mem.1.1.trans hr.1.le)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x x' hs₀_lt hcont_sub hderiv_sub
  have hc_gt : δ < x c := by
    by_contra hle
    push Not at hle
    have hc_mem : c ∈ S := ⟨⟨hs₀_mem.1.1.trans hc.1.le, hc.2.le⟩, hle⟩
    linarith [le_csSup hS_bdd hc_mem, hc.1]
  have hxc_nonpos : x' c ≤ 0 := hnonpos c (hs₀_mem.1.1.trans hc.1.le) hc_gt
  have hts_pos : 0 < t - s₀ := sub_pos.mpr hs₀_lt
  have hdiff : x t - x s₀ = x' c * (t - s₀) := (div_eq_iff hts_pos.ne').mp hslope.symm
  have hmul_nonpos : x' c * (t - s₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxc_nonpos hts_pos.le
  linarith [hs₀_mem.2]

private lemma tendsto_zero_of_nonneg_of_deriv_neg_above {x x' : ℝ → ℝ}
    (hx : ∀ t ≥ 0, HasDerivAt x (x' t) t)
    (hx0 : ∀ t ≥ 0, 0 ≤ x t)
    (hdrop : ∀ δ > 0, ∃ T₀ ≥ 0, ∃ η > 0, ∀ t ≥ T₀, δ ≤ x t → x' t ≤ -η) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀, η, hη, hneg⟩ := hdrop (ε / 2) (half_pos hε)
  set T₁ := T₀ + x T₀ / η + 1
  have hT₀_lt_T₁ : T₀ < T₁ := by
    have : 0 ≤ x T₀ / η := div_nonneg (hx0 T₀ hT₀) hη.le
    linarith
  have hex : ∃ t₁ ∈ Icc T₀ T₁, x t₁ ≤ ε / 2 := by
    by_contra hall
    push Not at hall
    have hcont : ContinuousOn x (Icc T₀ T₁) := fun s hs ↦
      (hx s (hT₀.trans hs.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Ioo T₀ T₁, HasDerivAt x (x' s) s := fun s hs ↦
      hx s (hT₀.trans hs.1.le)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x x' hT₀_lt_T₁ hcont hderiv
    have hc_gt : ε / 2 < x c := hall c ⟨hc.1.le, hc.2.le⟩
    have hxc : x' c ≤ -η := hneg c hc.1.le hc_gt.le
    have hT_pos : 0 < T₁ - T₀ := sub_pos.mpr hT₀_lt_T₁
    have hdiff : x T₁ - x T₀ = x' c * (T₁ - T₀) := (div_eq_iff hT_pos.ne').mp hslope.symm
    have hT₁_eq : T₁ - T₀ = x T₀ / η + 1 := by ring
    have hmul : x' c * (T₁ - T₀) ≤ (-η) * (T₁ - T₀) := mul_le_mul_of_nonneg_right hxc hT_pos.le
    have heval : (-η) * (T₁ - T₀) = -x T₀ - η := by
      rw [hT₁_eq]
      field_simp [hη.ne']
      ring
    have hT₁_nonneg : 0 ≤ x T₁ := hx0 T₁ (hT₀.trans hT₀_lt_T₁.le)
    linarith
  obtain ⟨t₁, ht₁, hxt₁⟩ := hex
  let y : ℝ → ℝ := fun s ↦ x (t₁ + s)
  let y' : ℝ → ℝ := fun s ↦ x' (t₁ + s)
  have hy : ∀ s ≥ 0, HasDerivAt y (y' s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := (hasDerivAt_id s).const_add t₁
    exact ((hx (t₁ + s) (hT₀.trans (ht₁.1.trans (by linarith)))).hasFDerivAt.comp_hasDerivAt
      s hlin).congr_deriv (by simp [y'])
  have hy0 : y 0 ≤ ε / 2 := by simpa [y] using hxt₁
  have hynonpos : ∀ s ≥ 0, ε / 2 < y s → y' s ≤ 0 := fun s hs hgt ↦ by
    have hle := hneg (t₁ + s) (ht₁.1.trans (by linarith)) hgt.le
    linarith
  have hy_le := le_of_le_zero_of_deriv_nonpos_above hy hy0 hynonpos
  refine ⟨T₁, fun t ht ↦ ?_⟩
  have hs_nonneg : 0 ≤ t - t₁ := by linarith [ht₁.2]
  have hxt_le : x t ≤ ε / 2 := by simpa [y, add_sub_cancel] using hy_le (t - t₁) hs_nonneg
  have hxt_nonneg : 0 ≤ x t := hx0 t (hT₀.trans (hT₀_lt_T₁.le.trans ht))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hxt_nonneg]
  linarith

private lemma tendsto_zero_of_nonneg_of_deriv_le_of_integral_tendsto
    {f f' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ≥ 0, 0 ≤ f t)
    (hbound : ∀ t ≥ 0, |f' t| ≤ M)
    (hint : Tendsto (fun t : ℝ ↦ ∫ s in t..(t + 1), f s) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := by linarith
  have hδ_mul : (M + 1) * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (M + 1)) := min_le_right _ _
    have hne : M + 1 ≠ 0 := by positivity
    calc (M + 1) * δ ≤ (M + 1) * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 2 := by field_simp [hne]
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hint (δ * (ε / 2)) (mul_pos hδ_pos (half_pos hε))
  refine ⟨max 0 T₀, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left 0 T₀).trans ht
  have htT : T₀ ≤ t := (le_max_right 0 T₀).trans ht
  have hlower : ∀ s ∈ Icc t (t + δ), f t - ε / 2 ≤ f s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hts
    · linarith
    · have hcont : ContinuousOn f (Icc t s) := fun r hr ↦
        (hf r (ht0.trans hr.1)).continuousAt.continuousWithinAt
      have hderiv : ∀ r ∈ Ioo t s, HasDerivAt f (f' r) r := fun r hr ↦
        hf r (ht0.trans hr.1.le)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hts hcont hderiv
      have hst : 0 < s - t := sub_pos.mpr hts
      have hdiff : f s - f t = f' c * (s - t) := (div_eq_iff hst.ne').mp hslope.symm
      have hc_nonneg : 0 ≤ c := ht0.trans hc.1.le
      have habs : |f s - f t| ≤ ε / 2 := by
        rw [hdiff, abs_mul, abs_of_pos hst]
        calc |f' c| * (s - t) ≤ M * (s - t) :=
              mul_le_mul_of_nonneg_right (hbound c hc_nonneg) hst.le
          _ ≤ (M + 1) * δ :=
              mul_le_mul (by linarith) (by linarith [hs.2]) hst.le (by positivity)
          _ ≤ ε / 2 := hδ_mul
      linarith [(neg_le_abs (f s - f t)).trans habs]
  have hf_cont_all : ContinuousOn f (Icc t (t + 1)) := fun r hr ↦
    (hf r (ht0.trans hr.1)).continuousAt.continuousWithinAt
  have hf_int1 : IntervalIntegrable f MeasureTheory.volume t (t + δ) := by
    have hsub : Icc t (t + δ) ⊆ Icc t (t + 1) := Icc_subset_Icc le_rfl (by linarith)
    have hc : ContinuousOn f (uIcc t (t + δ)) := by
      rw [uIcc_of_le (by linarith)]
      exact hf_cont_all.mono hsub
    exact hc.intervalIntegrable
  have hf_int2 : IntervalIntegrable f MeasureTheory.volume (t + δ) (t + 1) := by
    have hsub : Icc (t + δ) (t + 1) ⊆ Icc t (t + 1) := Icc_subset_Icc (by linarith) le_rfl
    have hc : ContinuousOn f (uIcc (t + δ) (t + 1)) := by
      rw [uIcc_of_le (by linarith)]
      exact hf_cont_all.mono hsub
    exact hc.intervalIntegrable
  have hint_le : ∫ s in t..(t + δ), f s ≤ ∫ s in t..(t + 1), f s := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2
    have hnonneg2 : 0 ≤ ∫ s in (t + δ)..(t + 1), f s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s hs ↦ hnonneg s (by linarith [hs.1]))
    linarith
  have hconst_le : ∫ _ in t..(t + δ), (f t - ε / 2) ≤ ∫ s in t..(t + δ), f s :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hf_int1 hlower
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hconst_le
  have hint_t := hT₀ t htT
  rw [Real.dist_eq, sub_zero] at hint_t
  have hint_ub : ∫ s in t..(t + 1), f s < δ * (ε / 2) := (le_abs_self _).trans_lt hint_t
  have hmul_lt : δ * (f t - ε / 2) < δ * (ε / 2) := hconst_le.trans_lt (hint_le.trans_lt hint_ub)
  have hft_lt : f t - ε / 2 < ε / 2 := lt_of_mul_lt_mul_left hmul_lt hδ_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t ht0)]
  linarith

private lemma tendsto_integral_unit_of_tendsto {F f : ℝ → ℝ} {L : ℝ}
    (hF : ∀ t ≥ 0, HasDerivAt F (f t) t)
    (hf_cont : ContinuousOn f (Ici 0))
    (hlim : Tendsto F atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ ∫ s in t..(t + 1), f s) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ ∫ s in t..(t + 1), f s) =ᶠ[atTop] fun t : ℝ ↦ F (t + 1) - F t := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    have hu : uIcc t (t + 1) ⊆ Ici 0 := by
      rw [uIcc_of_le (by linarith)]
      exact fun s hs ↦ ht.trans hs.1
    have hint : IntervalIntegrable f MeasureTheory.volume t (t + 1) :=
      (hf_cont.mono hu).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hF s (hu hs)) hint
  have hshift : Tendsto (fun t : ℝ ↦ F (t + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hdiff : Tendsto (fun t : ℝ ↦ F (t + 1) - F t) atTop (𝓝 0) := by
    simpa only [sub_self] using hshift.sub hlim
  exact hdiff.congr' heq.symm

/-! ### Trajectory convergence and Lyapunov stability of the DFE -/

private lemma monotoneOn_vaccinated_flow {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z₀ : EuclideanSpace ℝ (Fin 4)} (hz₀ : z₀ ∈ admissibleSimplex κ) :
    MonotoneOn (fun t : ℝ ↦ sirsvFlow hβ hγ hρ hκ hω t z₀ 3) (Ici 0) := by
  let V : ℝ → ℝ := fun t ↦ sirsvFlow hβ hγ hρ hκ hω t z₀ 3
  have hd : ∀ t ≥ 0, HasDerivAt V
      (sirsvField β γ ρ κ ω (sirsvFlow hβ hγ hρ hκ hω t z₀) 3) t := fun t ht ↦
    hasDerivAt_coord (hasDerivAt_sirsvFlow hβ hγ hρ hκ hω hz₀ ht) 3
  have hcont : ContinuousOn V (Ici 0) := fun t ht ↦
    (hd t ht).continuousAt.continuousWithinAt
  have hd_ioi : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt V
      (sirsvField β γ ρ κ ω (sirsvFlow hβ hγ hρ hκ hω t z₀) 3) t := fun t ht ↦
    hd t ht.le
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    (fun t ht ↦ (hd_ioi t (by rwa [interior_Ici] at ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [(hd_ioi t (by rwa [interior_Ici] at ht)).deriv, sirsvField_apply_three]
  have hm := mem_admissibleSimplex_iff_nonneg.mp
    (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ (interior_subset ht))
  rcases hm with ⟨hS, _, hR, _, hVk, _⟩
  have hV_le_k : sirsvFlow hβ hγ hρ hκ hω t z₀ 3 ≤ κ := hVk.trans (kappaBar_le_self κ)
  have hv_nonneg : 0 ≤ 1 - sirsvFlow hβ hγ hρ hκ hω t z₀ 3 / κ :=
    sub_nonneg.mpr ((div_le_one hκ).mpr hV_le_k)
  positivity

private lemma tendsto_vaccinated_kappaBar {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z₀ : EuclideanSpace ℝ (Fin 4)} (hz₀ : z₀ ∈ admissibleSimplex κ) :
    Tendsto (fun t : ℝ ↦ sirsvFlow hβ hγ hρ hκ hω t z₀ 3) atTop (𝓝 (kappaBar κ)) := by
  let z : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ sirsvFlow hβ hγ hρ hκ hω t z₀
  have hz_mem : ∀ t ≥ 0, z t ∈ admissibleSimplex κ := fun t ht ↦
    sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ ht
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z (sirsvField β γ ρ κ ω (z t)) t := fun t ht ↦
    hasDerivAt_sirsvFlow hβ hγ hρ hκ hω hz₀ ht
  have hV_mono : MonotoneOn (fun t : ℝ ↦ z t 3) (Ici 0) :=
    monotoneOn_vaccinated_flow hβ hγ hρ hκ hω hz₀
  let S_V : Set ℝ := (fun t : ℝ ↦ z t 3) '' Ici 0
  have hS_ne : S_V.Nonempty := ⟨z 0 3, 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove S_V := ⟨kappaBar κ, by
    rintro _ ⟨t, ht, rfl⟩
    exact (mem_admissibleSimplex_iff.mp (hz_mem t ht)).2.2.2.1.2⟩
  set V_inf := sSup S_V
  have hV_le_inf : ∀ t ≥ 0, z t 3 ≤ V_inf := fun t ht ↦ le_csSup hS_bdd ⟨t, ht, rfl⟩
  have hV_inf_le : V_inf ≤ kappaBar κ := csSup_le hS_ne (by
    rintro _ ⟨t, ht, rfl⟩
    exact (mem_admissibleSimplex_iff.mp (hz_mem t ht)).2.2.2.1.2)
  have hV_lim : Tendsto (fun t : ℝ ↦ z t 3) atTop (𝓝 V_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨y, ⟨T₀, hT₀, rfl⟩, hy_gt⟩ :=
      exists_lt_of_lt_csSup hS_ne (by linarith : V_inf - ε < V_inf)
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hT₀.trans ht
    have h1 : z T₀ 3 ≤ z t 3 := hV_mono hT₀ ht0 ht
    have h2 : z t 3 ≤ V_inf := hV_le_inf t ht0
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h2)]
    linarith
  rcases eq_or_lt_of_le hV_inf_le with heq | hlt
  · rwa [← heq]
  · exfalso
    have hV_inf_lt_k : V_inf < κ := hlt.trans_le (kappaBar_le_self κ)
    set c : ℝ := ρ * (1 - V_inf / κ)
    have hc_pos : 0 < c := by
      have : V_inf / κ < 1 := (div_lt_one hκ).mpr hV_inf_lt_k
      exact mul_pos hρ (sub_pos.mpr this)
    have hV'_cont : ContinuousOn (fun s : ℝ ↦ sirsvField β γ ρ κ ω (z s) 3) (Ici 0) := by
      have hc0 : ContinuousOn (fun s : ℝ ↦ z s 0) (Ici 0) := fun s hs ↦
        (hasDerivAt_coord (hz_deriv s hs) 0).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (fun s : ℝ ↦ z s 2) (Ici 0) := fun s hs ↦
        (hasDerivAt_coord (hz_deriv s hs) 2).continuousAt.continuousWithinAt
      have hc3 : ContinuousOn (fun s : ℝ ↦ z s 3) (Ici 0) := fun s hs ↦
        (hasDerivAt_coord (hz_deriv s hs) 3).continuousAt.continuousWithinAt
      simp only [sirsvField_apply_three]
      exact (continuousOn_const.mul (continuousOn_const.sub (hc3.div_const κ))).mul (hc0.add hc2)
    have hV'_int : Tendsto (fun t : ℝ ↦ ∫ s in t..(t + 1), sirsvField β γ ρ κ ω (z s) 3)
        atTop (𝓝 0) :=
      tendsto_integral_unit_of_tendsto (fun t ht ↦ hasDerivAt_coord (hz_deriv t ht) 3)
        hV'_cont hV_lim
    have hSR_int : Tendsto (fun t : ℝ ↦ ∫ s in t..(t + 1), (z s 0 + z s 2)) atTop (𝓝 0) := by
      have hint_V'_c : Tendsto (fun t : ℝ ↦ (∫ s in t..(t + 1), sirsvField β γ ρ κ ω (z s) 3) / c)
          atTop (𝓝 0) := by
        simpa only [zero_div] using hV'_int.div_const c
      refine squeeze_zero' ?_ ?_ hint_V'_c
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        exact intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ by
          have hm := mem_admissibleSimplex_iff_nonneg.mp (hz_mem s (ht.trans hs.1))
          exact add_nonneg hm.1 hm.2.2.1
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        rw [le_div_iff₀ hc_pos, mul_comm, ← intervalIntegral.integral_const_mul]
        have hc_sr : ContinuousOn (fun s : ℝ ↦ z s 0 + z s 2) (uIcc t (t + 1)) := by
          rw [uIcc_of_le (by linarith)]
          have hc0 : ContinuousOn (fun s : ℝ ↦ z s 0) (Icc t (t + 1)) := fun s hs ↦
            (hasDerivAt_coord (hz_deriv s (ht.trans hs.1)) 0).continuousAt.continuousWithinAt
          have hc2 : ContinuousOn (fun s : ℝ ↦ z s 2) (Icc t (t + 1)) := fun s hs ↦
            (hasDerivAt_coord (hz_deriv s (ht.trans hs.1)) 2).continuousAt.continuousWithinAt
          exact hc0.add hc2
        have hu : uIcc t (t + 1) ⊆ Ici 0 := by
          rw [uIcc_of_le (by linarith)]
          exact fun s hs ↦ ht.trans hs.1
        refine intervalIntegral.integral_mono_on (by linarith)
          (hc_sr.const_mul c).intervalIntegrable
          ((hV'_cont.mono hu).intervalIntegrable) fun s hs ↦ ?_
        have hs0 : 0 ≤ s := ht.trans hs.1
        have hm := mem_admissibleSimplex_iff_nonneg.mp (hz_mem s hs0)
        have hSR_nonneg : 0 ≤ z s 0 + z s 2 := add_nonneg hm.1 hm.2.2.1
        have hdiv_le : z s 3 / κ ≤ V_inf / κ :=
          div_le_div_of_nonneg_right (hV_le_inf s hs0) hκ.le
        have hfac_le : 1 - V_inf / κ ≤ 1 - z s 3 / κ := by linarith
        simp only [sirsvField_apply_three, c]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_le hρ.le) hSR_nonneg
    have hS_int : Tendsto (fun t : ℝ ↦ ∫ s in t..(t + 1), z s 0) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hSR_int
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        exact intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
          (mem_admissibleSimplex_iff_nonneg.mp (hz_mem s (ht.trans hs.1))).1
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        have hc0 : ContinuousOn (fun s : ℝ ↦ z s 0) (uIcc t (t + 1)) := by
          rw [uIcc_of_le (by linarith)]
          exact fun s hs ↦
            (hasDerivAt_coord (hz_deriv s (ht.trans hs.1)) 0).continuousAt.continuousWithinAt
        have hc2 : ContinuousOn (fun s : ℝ ↦ z s 2) (uIcc t (t + 1)) := by
          rw [uIcc_of_le (by linarith)]
          exact fun s hs ↦
            (hasDerivAt_coord (hz_deriv s (ht.trans hs.1)) 2).continuousAt.continuousWithinAt
        exact intervalIntegral.integral_mono_on (by linarith) hc0.intervalIntegrable
          (hc0.add hc2).intervalIntegrable fun s hs ↦ by
            have hm := mem_admissibleSimplex_iff_nonneg.mp (hz_mem s (ht.trans hs.1))
            linarith [hm.2.2.1]
    have hR_int : Tendsto (fun t : ℝ ↦ ∫ s in t..(t + 1), z s 2) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hSR_int
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        exact intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
          (mem_admissibleSimplex_iff_nonneg.mp (hz_mem s (ht.trans hs.1))).2.2.1
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        have hc0 : ContinuousOn (fun s : ℝ ↦ z s 0) (uIcc t (t + 1)) := by
          rw [uIcc_of_le (by linarith)]
          exact fun s hs ↦
            (hasDerivAt_coord (hz_deriv s (ht.trans hs.1)) 0).continuousAt.continuousWithinAt
        have hc2 : ContinuousOn (fun s : ℝ ↦ z s 2) (uIcc t (t + 1)) := by
          rw [uIcc_of_le (by linarith)]
          exact fun s hs ↦
            (hasDerivAt_coord (hz_deriv s (ht.trans hs.1)) 2).continuousAt.continuousWithinAt
        exact intervalIntegral.integral_mono_on (by linarith) hc2.intervalIntegrable
          (hc0.add hc2).intervalIntegrable fun s hs ↦ by
            have hm := mem_admissibleSimplex_iff_nonneg.mp (hz_mem s (ht.trans hs.1))
            linarith [hm.1]
    have hS_lim : Tendsto (fun t : ℝ ↦ z t 0) atTop (𝓝 0) := by
      refine tendsto_zero_of_nonneg_of_deriv_le_of_integral_tendsto (by positivity : 0 ≤ β + ρ + ω)
        (fun t ht ↦ hasDerivAt_coord (hz_deriv t ht) 0)
        (fun t ht ↦ (mem_admissibleSimplex_iff_nonneg.mp (hz_mem t ht)).1)
        (fun t ht ↦ ?_) hS_int
      have hm := mem_admissibleSimplex_iff.mp (hz_mem t ht)
      rcases hm with ⟨⟨h0_ge, h0_le⟩, ⟨h1_ge, h1_le⟩, ⟨h2_ge, h2_le⟩, ⟨h3_ge, h3_le⟩, _⟩
      have h3k : z t 3 ≤ κ := h3_le.trans (kappaBar_le_self κ)
      have hv0 : 0 ≤ 1 - z t 3 / κ := sub_nonneg.mpr ((div_le_one hκ).mpr h3k)
      have hv1 : 1 - z t 3 / κ ≤ 1 := by
        have : 0 ≤ z t 3 / κ := div_nonneg h3_ge hκ.le
        linarith
      have hb1 : β * z t 0 * z t 1 ≤ β := by
        calc β * z t 0 * z t 1 ≤ β * 1 * 1 := by gcongr
          _ = β := by ring
      have hb2 : ρ * (1 - z t 3 / κ) * z t 0 ≤ ρ := by
        calc ρ * (1 - z t 3 / κ) * z t 0 ≤ ρ * 1 * 1 := by gcongr
          _ = ρ := by ring
      have hb3 : ω * z t 2 ≤ ω := by
        calc ω * z t 2 ≤ ω * 1 := by gcongr
          _ = ω := by ring
      have hb1_nonneg : 0 ≤ β * z t 0 * z t 1 := by positivity
      have hb2_nonneg : 0 ≤ ρ * (1 - z t 3 / κ) * z t 0 := by positivity
      have hb3_nonneg : 0 ≤ ω * z t 2 := by positivity
      simp only [sirsvField_apply_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hR_lim : Tendsto (fun t : ℝ ↦ z t 2) atTop (𝓝 0) := by
      refine tendsto_zero_of_nonneg_of_deriv_le_of_integral_tendsto (by positivity : 0 ≤ γ + ω + ρ)
        (fun t ht ↦ hasDerivAt_coord (hz_deriv t ht) 2)
        (fun t ht ↦ (mem_admissibleSimplex_iff_nonneg.mp (hz_mem t ht)).2.2.1)
        (fun t ht ↦ ?_) hR_int
      have hm := mem_admissibleSimplex_iff.mp (hz_mem t ht)
      rcases hm with ⟨_, ⟨h1_ge, h1_le⟩, ⟨h2_ge, h2_le⟩, ⟨h3_ge, h3_le⟩, _⟩
      have h3k : z t 3 ≤ κ := h3_le.trans (kappaBar_le_self κ)
      have hv0 : 0 ≤ 1 - z t 3 / κ := sub_nonneg.mpr ((div_le_one hκ).mpr h3k)
      have hv1 : 1 - z t 3 / κ ≤ 1 := by
        have : 0 ≤ z t 3 / κ := div_nonneg h3_ge hκ.le
        linarith
      have hb1 : γ * z t 1 ≤ γ := by
        calc γ * z t 1 ≤ γ * 1 := by gcongr
          _ = γ := by ring
      have hb2 : ω * z t 2 ≤ ω := by
        calc ω * z t 2 ≤ ω * 1 := by gcongr
          _ = ω := by ring
      have hb3 : ρ * (1 - z t 3 / κ) * z t 2 ≤ ρ := by
        calc ρ * (1 - z t 3 / κ) * z t 2 ≤ ρ * 1 * 1 := by gcongr
          _ = ρ := by ring
      have hb1_nonneg : 0 ≤ γ * z t 1 := by positivity
      have hb2_nonneg : 0 ≤ ω * z t 2 := by positivity
      have hb3_nonneg : 0 ≤ ρ * (1 - z t 3 / κ) * z t 2 := by positivity
      simp only [sirsvField_apply_two]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hR'_cont : ContinuousOn (fun s : ℝ ↦ sirsvField β γ ρ κ ω (z s) 2) (Ici 0) := by
      have hc1 : ContinuousOn (fun s : ℝ ↦ z s 1) (Ici 0) := fun s hs ↦
        (hasDerivAt_coord (hz_deriv s hs) 1).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (fun s : ℝ ↦ z s 2) (Ici 0) := fun s hs ↦
        (hasDerivAt_coord (hz_deriv s hs) 2).continuousAt.continuousWithinAt
      have hc3 : ContinuousOn (fun s : ℝ ↦ z s 3) (Ici 0) := fun s hs ↦
        (hasDerivAt_coord (hz_deriv s hs) 3).continuousAt.continuousWithinAt
      simp only [sirsvField_apply_two]
      exact ((continuousOn_const.mul hc1).sub (continuousOn_const.mul hc2)).sub
        ((continuousOn_const.mul (continuousOn_const.sub (hc3.div_const κ))).mul hc2)
    have hR'_int : Tendsto (fun t : ℝ ↦ ∫ s in t..(t + 1), sirsvField β γ ρ κ ω (z s) 2)
        atTop (𝓝 0) :=
      tendsto_integral_unit_of_tendsto (fun t ht ↦ hasDerivAt_coord (hz_deriv t ht) 2)
        hR'_cont hR_lim
    have hI_int : Tendsto (fun t : ℝ ↦ ∫ s in t..(t + 1), z s 1) atTop (𝓝 0) := by
      have hub_lim : Tendsto
          (fun t : ℝ ↦ ((∫ s in t..(t + 1), sirsvField β γ ρ κ ω (z s) 2) +
            (ω + ρ) * ∫ s in t..(t + 1), z s 2) / γ) atTop (𝓝 0) := by
        simpa only [zero_add, mul_zero, zero_div] using
          (hR'_int.add (hR_int.const_mul (ω + ρ))).div_const γ
      refine squeeze_zero' ?_ ?_ hub_lim
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        exact intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
          (mem_admissibleSimplex_iff_nonneg.mp (hz_mem s (ht.trans hs.1))).2.1
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        rw [le_div_iff₀ hγ, mul_comm, ← intervalIntegral.integral_const_mul]
        have hu : uIcc t (t + 1) ⊆ Ici 0 := by
          rw [uIcc_of_le (by linarith)]
          exact fun s hs ↦ ht.trans hs.1
        have hc1 : ContinuousOn (fun s : ℝ ↦ z s 1) (uIcc t (t + 1)) := by
          rw [uIcc_of_le (by linarith)]
          exact fun s hs ↦
            (hasDerivAt_coord (hz_deriv s (ht.trans hs.1)) 1).continuousAt.continuousWithinAt
        have hc2 : ContinuousOn (fun s : ℝ ↦ z s 2) (uIcc t (t + 1)) := by
          rw [uIcc_of_le (by linarith)]
          exact fun s hs ↦
            (hasDerivAt_coord (hz_deriv s (ht.trans hs.1)) 2).continuousAt.continuousWithinAt
        have hadd_int := intervalIntegral.integral_add
          ((hR'_cont.mono hu).intervalIntegrable (μ := MeasureTheory.volume))
          ((hc2.const_mul (ω + ρ)).intervalIntegrable (μ := MeasureTheory.volume))
        rw [← intervalIntegral.integral_const_mul (ω + ρ), ← hadd_int]
        refine intervalIntegral.integral_mono_on (by linarith) (hc1.const_mul γ).intervalIntegrable
          (((hR'_cont.mono hu).add (hc2.const_mul (ω + ρ))).intervalIntegrable) fun s hs ↦ ?_
        have hs0 : 0 ≤ s := ht.trans hs.1
        have hm := mem_admissibleSimplex_iff.mp (hz_mem s hs0)
        rcases hm with ⟨_, _, ⟨h2_ge, _⟩, ⟨h3_ge, _⟩, _⟩
        have hv1 : 1 - z s 3 / κ ≤ 1 := by
          have : 0 ≤ z s 3 / κ := div_nonneg h3_ge hκ.le
          linarith
        have hρ_le : ρ * (1 - z s 3 / κ) * z s 2 ≤ ρ * z s 2 := by
          calc ρ * (1 - z s 3 / κ) * z s 2 ≤ ρ * 1 * z s 2 := by gcongr
            _ = ρ * z s 2 := by ring
        simp only [sirsvField_apply_two]
        linarith
    have hI_lim : Tendsto (fun t : ℝ ↦ z t 1) atTop (𝓝 0) := by
      refine tendsto_zero_of_nonneg_of_deriv_le_of_integral_tendsto (by positivity : 0 ≤ β + γ)
        (fun t ht ↦ hasDerivAt_coord (hz_deriv t ht) 1)
        (fun t ht ↦ (mem_admissibleSimplex_iff_nonneg.mp (hz_mem t ht)).2.1)
        (fun t ht ↦ ?_) hI_int
      have hm := mem_admissibleSimplex_iff.mp (hz_mem t ht)
      rcases hm with ⟨⟨h0_ge, h0_le⟩, ⟨h1_ge, h1_le⟩, _, _, _⟩
      have hb1 : β * z t 0 * z t 1 ≤ β := by
        calc β * z t 0 * z t 1 ≤ β * 1 * 1 := by gcongr
          _ = β := by ring
      have hb2 : γ * z t 1 ≤ γ := by
        calc γ * z t 1 ≤ γ * 1 := by gcongr
          _ = γ := by ring
      have hb1_nonneg : 0 ≤ β * z t 0 * z t 1 := by positivity
      have hb2_nonneg : 0 ≤ γ * z t 1 := by positivity
      simp only [sirsvField_apply_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hV_eq_one : Tendsto (fun t : ℝ ↦ z t 3) atTop (𝓝 1) := by
      have heq_fn : (fun t : ℝ ↦ z t 3) =ᶠ[atTop] fun t : ℝ ↦ 1 - (z t 0 + z t 1 + z t 2) := by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        have hsum := (mem_admissibleSimplex_iff_nonneg.mp (hz_mem t ht)).2.2.2.2.2
        linarith
      have hlim_sub : Tendsto (fun t : ℝ ↦ 1 - (z t 0 + z t 1 + z t 2)) atTop (𝓝 1) := by
        simpa only [add_zero, sub_zero] using
          tendsto_const_nhds.sub ((hS_lim.add hI_lim).add hR_lim)
      exact hlim_sub.congr' heq_fn.symm
    have hinf_one : V_inf = 1 := tendsto_nhds_unique hV_lim hV_eq_one
    linarith [kappaBar_le_one κ]

private lemma tendsto_infected_zero_of_le {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    (hcond : (1 - κ) * (β / γ) ≤ 1)
    {z₀ : EuclideanSpace ℝ (Fin 4)} (hz₀ : z₀ ∈ admissibleSimplex κ)
    (hV_lim : Tendsto (fun t : ℝ ↦ sirsvFlow hβ hγ hρ hκ hω t z₀ 3) atTop (𝓝 (kappaBar κ))) :
    Tendsto (fun t : ℝ ↦ sirsvFlow hβ hγ hρ hκ hω t z₀ 1) atTop (𝓝 0) := by
  let z : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ sirsvFlow hβ hγ hρ hκ hω t z₀
  have hβk : β * (1 - kappaBar κ) ≤ γ := by
    rcases le_or_gt κ 1 with hκ1 | hκ1
    · rw [kappaBar_eq_self hκ1]
      have h1 : (1 - κ) * β ≤ γ := by
        have hmul := mul_le_mul_of_nonneg_right hcond hγ.le
        have hdiv : (1 - κ) * (β / γ) * γ = (1 - κ) * β := by field_simp [hγ.ne']
        linarith
      linarith
    · rw [kappaBar_eq_one hκ1.le]
      linarith
  refine tendsto_zero_of_nonneg_of_deriv_neg_above
    (fun t ht ↦ hasDerivAt_coord (hasDerivAt_sirsvFlow hβ hγ hρ hκ hω hz₀ ht) 1)
    (fun t ht ↦ (mem_admissibleSimplex_iff_nonneg.mp
      (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ ht)).2.1) ?_
  intro δ hδ
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hV_lim (δ / 2) (half_pos hδ)
  refine ⟨max 0 T₀, le_max_left 0 T₀, β * δ ^ 2 / 2, by positivity, fun t ht hI_ge ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left 0 T₀).trans ht
  have htT : T₀ ≤ t := (le_max_right 0 T₀).trans ht
  have hVt := hT₀ t htT
  rw [Real.dist_eq] at hVt
  have hV_diff : kappaBar κ - z t 3 ≤ δ / 2 := by
    have : -(z t 3 - kappaBar κ) ≤ |z t 3 - kappaBar κ| := neg_le_abs _
    linarith
  have hm := mem_admissibleSimplex_iff_nonneg.mp
    (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ ht0)
  rcases hm with ⟨_, hI0, hR0, _, _, hsum⟩
  have hS_eq : z t 0 = 1 - z t 3 - z t 1 - z t 2 := by linarith
  have hderiv_rew : sirsvField β γ ρ κ ω (z t) 1 =
      (β * (1 - kappaBar κ) - γ) * z t 1 + β * (kappaBar κ - z t 3) * z t 1 -
        β * z t 1 * z t 1 - β * z t 2 * z t 1 := by
    simp only [sirsvField_apply_one, hS_eq]
    ring
  have h1 : (β * (1 - kappaBar κ) - γ) * z t 1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hI0
  have h2 : β * (kappaBar κ - z t 3) * z t 1 ≤ β * (δ / 2) * z t 1 := by gcongr
  have h3 : 0 ≤ β * z t 2 * z t 1 := by positivity
  have h4 : β * δ * z t 1 ≤ β * z t 1 * z t 1 := by gcongr
  have h5 : β * δ ^ 2 ≤ β * δ * z t 1 := by
    calc β * δ ^ 2 = β * δ * δ := by ring
      _ ≤ β * δ * z t 1 := by gcongr
  linarith

private lemma tendsto_recovered_zero {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z₀ : EuclideanSpace ℝ (Fin 4)} (hz₀ : z₀ ∈ admissibleSimplex κ)
    (hI_lim : Tendsto (fun t : ℝ ↦ sirsvFlow hβ hγ hρ hκ hω t z₀ 1) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ sirsvFlow hβ hγ hρ hκ hω t z₀ 2) atTop (𝓝 0) := by
  let z : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ sirsvFlow hβ hγ hρ hκ hω t z₀
  refine tendsto_zero_of_nonneg_of_deriv_neg_above
    (fun t ht ↦ hasDerivAt_coord (hasDerivAt_sirsvFlow hβ hγ hρ hκ hω hz₀ ht) 2)
    (fun t ht ↦ (mem_admissibleSimplex_iff_nonneg.mp
      (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ ht)).2.2.1) ?_
  intro δ hδ
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hI_lim (ω * δ / (2 * γ)) (by positivity)
  refine ⟨max 0 T₀, le_max_left 0 T₀, ω * δ / 2, by positivity, fun t ht hR_ge ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left 0 T₀).trans ht
  have htT : T₀ ≤ t := (le_max_right 0 T₀).trans ht
  have hm := mem_admissibleSimplex_iff_nonneg.mp
    (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ ht0)
  rcases hm with ⟨_, hI0, hR0, _, hVk, _⟩
  have hIt := hT₀ t htT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI0] at hIt
  have hγI : γ * z t 1 ≤ ω * δ / 2 := by
    calc γ * z t 1 ≤ γ * (ω * δ / (2 * γ)) := mul_le_mul_of_nonneg_left hIt.le hγ.le
      _ = ω * δ / 2 := by field_simp [hγ.ne']
  have h3k : z t 3 ≤ κ := hVk.trans (kappaBar_le_self κ)
  have hv0 : 0 ≤ 1 - z t 3 / κ := sub_nonneg.mpr ((div_le_one hκ).mpr h3k)
  have hρ_nonneg : 0 ≤ ρ * (1 - z t 3 / κ) * z t 2 := by positivity
  have hωR : ω * δ ≤ ω * z t 2 := mul_le_mul_of_nonneg_left hR_ge hω.le
  simp only [sirsvField_apply_two]
  linarith

/-- **Global attractivity of the DFE on $\mathcal{S}$**: whenever
$(1 - \kappa)\frac{\beta}{\gamma} \le 1$, every trajectory of `sirsvFlow` starting in $\mathcal{S}$
converges to `dfeState κ` as $t \to \infty$. -/
theorem dfe_isGloballyAttractiveOn_of_le {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    (hcond : (1 - κ) * (β / γ) ≤ 1) :
    IsGloballyAttractiveOn (sirsvFlow hβ hγ hρ hκ hω) (admissibleSimplex κ) (dfeState κ) := by
  intro z₀ hz₀
  let z : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ sirsvFlow hβ hγ hρ hκ hω t z₀
  have hV_lim : Tendsto (fun t : ℝ ↦ z t 3) atTop (𝓝 (kappaBar κ)) :=
    tendsto_vaccinated_kappaBar hβ hγ hρ hκ hω hz₀
  have hI_lim : Tendsto (fun t : ℝ ↦ z t 1) atTop (𝓝 0) :=
    tendsto_infected_zero_of_le hβ hγ hρ hκ hω hcond hz₀ hV_lim
  have hR_lim : Tendsto (fun t : ℝ ↦ z t 2) atTop (𝓝 0) :=
    tendsto_recovered_zero hβ hγ hρ hκ hω hz₀ hI_lim
  have hS_lim : Tendsto (fun t : ℝ ↦ z t 0) atTop (𝓝 (1 - kappaBar κ)) := by
    have heq_fn : (fun t : ℝ ↦ z t 0) =ᶠ[atTop] fun t : ℝ ↦ 1 - (z t 1 + z t 2 + z t 3) := by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      have hsum := (mem_admissibleSimplex_iff_nonneg.mp
        (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ ht)).2.2.2.2.2
      linarith
    have hlim_sub : Tendsto (fun t : ℝ ↦ 1 - (z t 1 + z t 2 + z t 3)) atTop
        (𝓝 (1 - kappaBar κ)) := by
      simpa only [zero_add] using tendsto_const_nhds.sub ((hI_lim.add hR_lim).add hV_lim)
    exact hlim_sub.congr' heq_fn.symm
  rw [tendsto_iff_dist_tendsto_zero]
  have hd0 : Tendsto (fun t : ℝ ↦ |z t 0 - dfeState κ 0|) atTop (𝓝 0) := by
    simpa only [dfeState_apply_zero, Real.norm_eq_abs] using
      tendsto_iff_norm_sub_tendsto_zero.mp hS_lim
  have hd1 : Tendsto (fun t : ℝ ↦ |z t 1 - dfeState κ 1|) atTop (𝓝 0) := by
    simpa only [dfeState_apply_one, Real.norm_eq_abs] using
      tendsto_iff_norm_sub_tendsto_zero.mp hI_lim
  have hd2 : Tendsto (fun t : ℝ ↦ |z t 2 - dfeState κ 2|) atTop (𝓝 0) := by
    simpa only [dfeState_apply_two, Real.norm_eq_abs] using
      tendsto_iff_norm_sub_tendsto_zero.mp hR_lim
  have hd3 : Tendsto (fun t : ℝ ↦ |z t 3 - dfeState κ 3|) atTop (𝓝 0) := by
    simpa only [dfeState_apply_three, Real.norm_eq_abs] using
      tendsto_iff_norm_sub_tendsto_zero.mp hV_lim
  have hsum : Tendsto (fun t : ℝ ↦
      |z t 0 - dfeState κ 0| + |z t 1 - dfeState κ 1| +
      |z t 2 - dfeState κ 2| + |z t 3 - dfeState κ 3|) atTop (𝓝 0) := by
    simpa only [add_zero] using (((hd0.add hd1).add hd2).add hd3)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ ?_) hsum
  rw [dist_eq_norm]
  simpa only [PiLp.sub_apply] using norm_le_sum_abs (z t - dfeState κ)

/-- **Lyapunov stability of the DFE on $\mathcal{S}$**: whenever
$(1 - \kappa)\frac{\beta}{\gamma} \le 1$, `dfeState κ` is Lyapunov stable on $\mathcal{S}$. -/
theorem dfe_isLyapunovStableOn_of_le {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    (hcond : (1 - κ) * (β / γ) ≤ 1) :
    IsLyapunovStableOn (sirsvFlow hβ hγ hρ hκ hω) (admissibleSimplex κ) (dfeState κ) := by
  have hβk : β * (1 - kappaBar κ) ≤ γ := by
    rcases le_or_gt κ 1 with hκ1 | hκ1
    · rw [kappaBar_eq_self hκ1]
      have h1 : (1 - κ) * β ≤ γ := by
        have hmul := mul_le_mul_of_nonneg_right hcond hγ.le
        have hdiv : (1 - κ) * (β / γ) * γ = (1 - κ) * β := by field_simp [hγ.ne']
        linarith
      linarith
    · rw [kappaBar_eq_one hκ1.le]
      linarith
  intro ε hε
  set Cω : ℝ := 2 + γ / ω
  have hCω_pos : 0 < Cω := by positivity
  set δI : ℝ := ε / (2 * (Cω + 2))
  have hδI_pos : 0 < δI := by positivity
  set δ : ℝ := min δI ((γ / ω) * δI)
  have hδ_pos : 0 < δ := lt_min hδI_pos (by positivity)
  refine ⟨δ, hδ_pos, fun z₀ hz₀ hdist t ht ↦ ?_⟩
  let z : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ sirsvFlow hβ hγ hρ hκ hω s z₀
  have hcoord_init : ∀ i : Fin 4, |z₀ i - dfeState κ i| < δ := fun i ↦ by
    calc |z₀ i - dfeState κ i| = ‖(z₀ - dfeState κ) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z₀ - dfeState κ‖ := PiLp.norm_apply_le (z₀ - dfeState κ) i
      _ = dist z₀ (dfeState κ) := (dist_eq_norm z₀ (dfeState κ)).symm
      _ < δ := hdist
  have hI0_le : z 0 1 ≤ δI := by
    have h0 : z 0 1 = z₀ 1 := by simp [z, Flow.map_zero_apply]
    have h1 : |z₀ 1 - dfeState κ 1| < δ := hcoord_init 1
    simp only [dfeState_apply_one, sub_zero] at h1
    have h2 : z₀ 1 ≤ |z₀ 1| := le_abs_self _
    have h3 : δ ≤ δI := min_le_left _ _
    linarith
  have hR0_le : z 0 2 ≤ (γ / ω) * δI := by
    have h0 : z 0 2 = z₀ 2 := by simp [z, Flow.map_zero_apply]
    have h1 : |z₀ 2 - dfeState κ 2| < δ := hcoord_init 2
    simp only [dfeState_apply_two, sub_zero] at h1
    have h2 : z₀ 2 ≤ |z₀ 2| := le_abs_self _
    have h3 : δ ≤ (γ / ω) * δI := min_le_right _ _
    linarith
  have hV_diff_init : kappaBar κ - z₀ 3 ≤ δI := by
    have h1 : |z₀ 3 - dfeState κ 3| < δ := hcoord_init 3
    simp only [dfeState_apply_three] at h1
    have h2 : -(z₀ 3 - kappaBar κ) ≤ |z₀ 3 - kappaBar κ| := neg_le_abs _
    have h3 : δ ≤ δI := min_le_left _ _
    linarith
  have hV_mono := monotoneOn_vaccinated_flow hβ hγ hρ hκ hω hz₀
  have hV_diff_all : ∀ s ≥ 0, kappaBar κ - z s 3 ≤ δI := fun s hs ↦ by
    have hle : z 0 3 ≤ z s 3 := hV_mono le_rfl hs hs
    have h0 : z 0 3 = z₀ 3 := by simp [z, Flow.map_zero_apply]
    linarith
  have hI_all : ∀ s ≥ 0, z s 1 ≤ δI := by
    refine le_of_le_zero_of_deriv_nonpos_above
      (fun s hs ↦ hasDerivAt_coord (hasDerivAt_sirsvFlow hβ hγ hρ hκ hω hz₀ hs) 1) hI0_le ?_
    intro s hs hgt
    have hm := mem_admissibleSimplex_iff_nonneg.mp
      (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ hs)
    rcases hm with ⟨_, hI0, hR0, _, _, hsum⟩
    have hS_eq : z s 0 = 1 - z s 3 - z s 1 - z s 2 := by linarith
    have hderiv_rew : sirsvField β γ ρ κ ω (z s) 1 =
        (β * (1 - kappaBar κ) - γ) * z s 1 + β * (kappaBar κ - z s 3) * z s 1 -
          β * z s 1 * z s 1 - β * z s 2 * z s 1 := by
      simp only [sirsvField_apply_one, hS_eq]
      ring
    have h1 : (β * (1 - kappaBar κ) - γ) * z s 1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hI0
    have h2 : β * (kappaBar κ - z s 3) * z s 1 ≤ β * δI * z s 1 := by
      gcongr
      exact hV_diff_all s hs
    have h3 : 0 ≤ β * z s 2 * z s 1 := by positivity
    have h4 : β * δI * z s 1 ≤ β * z s 1 * z s 1 := by gcongr
    linarith
  have hR_all : ∀ s ≥ 0, z s 2 ≤ (γ / ω) * δI := by
    refine le_of_le_zero_of_deriv_nonpos_above
      (fun s hs ↦ hasDerivAt_coord (hasDerivAt_sirsvFlow hβ hγ hρ hκ hω hz₀ hs) 2) hR0_le ?_
    intro s hs hgt
    have hm := mem_admissibleSimplex_iff_nonneg.mp
      (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ hs)
    rcases hm with ⟨_, _, hR0, _, hVk, _⟩
    have h3k : z s 3 ≤ κ := hVk.trans (kappaBar_le_self κ)
    have hv0 : 0 ≤ 1 - z s 3 / κ := sub_nonneg.mpr ((div_le_one hκ).mpr h3k)
    have hρ_nonneg : 0 ≤ ρ * (1 - z s 3 / κ) * z s 2 := by positivity
    have hγI : γ * z s 1 ≤ γ * δI := mul_le_mul_of_nonneg_left (hI_all s hs) hγ.le
    have hωR : ω * ((γ / ω) * δI) ≤ ω * z s 2 := mul_le_mul_of_nonneg_left hgt.le hω.le
    have hcancel : ω * ((γ / ω) * δI) = γ * δI := by field_simp [hω.ne']
    simp only [sirsvField_apply_two]
    linarith
  have hm := mem_admissibleSimplex_iff_nonneg.mp
    (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ ht)
  rcases hm with ⟨_, hIt_nonneg, hRt_nonneg, _, hVkt, hsum⟩
  have hV_abs : |z t 3 - dfeState κ 3| ≤ δI := by
    simp only [dfeState_apply_three]
    rw [abs_of_nonpos (sub_nonpos.mpr hVkt)]
    linarith [hV_diff_all t ht]
  have hI_abs : |z t 1 - dfeState κ 1| ≤ δI := by
    change |z t 1 - 0| ≤ δI
    rw [sub_zero, abs_of_nonneg hIt_nonneg]
    exact hI_all t ht
  have hR_abs : |z t 2 - dfeState κ 2| ≤ (γ / ω) * δI := by
    change |z t 2 - 0| ≤ (γ / ω) * δI
    rw [sub_zero, abs_of_nonneg hRt_nonneg]
    exact hR_all t ht
  have hS_abs : |z t 0 - dfeState κ 0| ≤ Cω * δI := by
    simp only [dfeState_apply_zero]
    have hdiff : z t 0 - (1 - kappaBar κ) = (kappaBar κ - z t 3) - z t 1 - z t 2 := by linarith
    have hVk_nonneg : 0 ≤ kappaBar κ - z t 3 := sub_nonneg.mpr hVkt
    have hVk_le : kappaBar κ - z t 3 ≤ δI := hV_diff_all t ht
    have hIt_le : z t 1 ≤ δI := hI_all t ht
    have hRt_le : z t 2 ≤ (γ / ω) * δI := hR_all t ht
    rw [hdiff]
    have hC_eq : Cω * δI = δI + δI + (γ / ω) * δI := by
      simp only [Cω]
      ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm : dist (z t) (dfeState κ) ≤ 2 * Cω * δI := by
    rw [dist_eq_norm]
    have hle := norm_le_sum_abs (z t - dfeState κ)
    simp only [PiLp.sub_apply] at hle
    have hC_eq : Cω * δI = δI + δI + (γ / ω) * δI := by
      simp only [Cω]
      ring
    linarith
  have hlt_ε : 2 * Cω * δI < ε := by
    have hmul : 2 * (Cω + 2) * δI = ε := by
      simp only [δI]
      field_simp [show (Cω + 2) ≠ 0 by positivity]
    linarith
  exact hnorm.trans_lt hlt_ε

/-- **Sufficiency for DFE global asymptotic stability**: if
$(1 - \kappa)\frac{\beta}{\gamma} \le 1$, then the DFE is globally asymptotically stable on
$\mathcal{S}$. -/
theorem dfe_isGloballyAsymptoticallyStableOn_of_le {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    (hcond : (1 - κ) * (β / γ) ≤ 1) :
    IsGloballyAsymptoticallyStableOn (sirsvFlow hβ hγ hρ hκ hω)
      (admissibleSimplex κ) (dfeState κ) :=
  ⟨dfe_isLyapunovStableOn_of_le hβ hγ hρ hκ hω hcond,
    dfe_isGloballyAttractiveOn_of_le hβ hγ hρ hκ hω hcond⟩

/-- **Necessity for DFE global asymptotic stability**: if
$(1 - \kappa)\frac{\beta}{\gamma} > 1$, then the DFE is not globally asymptotically stable on
$\mathcal{S}$ (because the endemic equilibrium is an invariant state in $\mathcal{S}$ with
$I^{(e)} > 0$). -/
theorem not_dfe_isGloballyAsymptoticallyStableOn_of_gt {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    (hgt : 1 < (1 - κ) * (β / γ)) :
    ¬ IsGloballyAsymptoticallyStableOn (sirsvFlow hβ hγ hρ hκ hω)
      (admissibleSimplex κ) (dfeState κ) := by
  rintro ⟨_, hattr⟩
  obtain ⟨z_e, hz_e⟩ := (exists_isEEP_iff_reproduction_gt_one hβ hγ hρ hκ hω).mpr hgt
  have hlim := hattr z_e hz_e.1.1
  have hconst : (fun t : ℝ ↦ sirsvFlow hβ hγ hρ hκ hω t z_e) = fun _ ↦ z_e :=
    funext (sirsvFlow_eq_self_of_isEquilibrium hβ hγ hρ hκ hω hz_e.1)
  rw [hconst] at hlim
  have heq : z_e = dfeState κ :=
    tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ z_e) atTop (𝓝 z_e)) hlim
  have hpos : 0 < z_e 1 := hz_e.2
  rw [heq, dfeState_apply_one] at hpos
  exact lt_irrefl 0 hpos

/-- **DFE global asymptotic stability characterization**: the disease-free equilibrium
$(1 - \underline{\kappa}, 0, 0, \underline{\kappa})$ of the grouped SIRS-$V_\kappa$ system is
globally asymptotically stable on $\mathcal{S}$ if and only if
$(1 - \kappa)\frac{\beta}{\gamma} \le 1$. -/
theorem dfe_isGloballyAsymptoticallyStableOn_iff {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω) :
    IsGloballyAsymptoticallyStableOn (sirsvFlow hβ hγ hρ hκ hω)
      (admissibleSimplex κ) (dfeState κ) ↔ (1 - κ) * (β / γ) ≤ 1 := by
  refine ⟨fun hgas ↦ ?_, dfe_isGloballyAsymptoticallyStableOn_of_le hβ hγ hρ hκ hω⟩
  by_contra hnot
  push Not at hnot
  exact not_dfe_isGloballyAsymptoticallyStableOn_of_gt hβ hγ hρ hκ hω hnot hgas

/-- **Trajectory convergence to the DFE for arbitrary initial time $t_0$**: for an admissible
initial state $z(t_0) \in \mathcal{S}$, positive parameters, and
$(1 - \kappa)\frac{\beta}{\gamma} \le 1$, any solution $z$ of the grouped SIRS-$V_\kappa$ ODE on
$[t_0, \infty)$ satisfies
$\lim_{t \to \infty} z(t) = (1 - \underline{\kappa}, 0, 0, \underline{\kappa})$. -/
theorem tendsto_dfeState_of_sirsvSolution {β γ ρ κ ω t₀ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    (hcond : (1 - κ) * (β / γ) ≤ 1)
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz : IsSirsvSolutionOn β γ ρ κ ω z (Ici t₀))
    (hinit : z t₀ ∈ admissibleSimplex κ) :
    Tendsto z atTop (𝓝 (dfeState κ)) := by
  have heq : z =ᶠ[atTop] fun t : ℝ ↦ sirsvFlow hβ hγ hρ hκ hω (t - t₀) (z t₀) := by
    filter_upwards [Ici_mem_atTop t₀] with t ht
    exact eq_sirsvFlow_of_sirsvSolution hβ hγ hρ hκ hω hz hinit ht
  have hshift : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hlim := (dfe_isGloballyAttractiveOn_of_le hβ hγ hρ hκ hω hcond (z t₀) hinit).comp hshift
  exact hlim.congr' heq.symm

/-! ### Benchmark parameter-regime instantiations -/

/-- Threshold parameter regime ($\beta = 1.6, \gamma = 0.8, \rho = 0.12, \kappa = 0.5,
\omega = 0.2$): $(1 - \kappa)\frac{\beta}{\gamma} = 1$, so the DFE $(0.5, 0, 0, 0.5)$ is globally
asymptotically stable on $\mathcal{S}$ and no endemic equilibrium exists. -/
theorem section4_threshold_gas :
    IsGloballyAsymptoticallyStableOn
      (sirsvFlow (by norm_num : (0 : ℝ) < 8 / 5) (by norm_num : (0 : ℝ) < 4 / 5)
        (by norm_num : (0 : ℝ) < 3 / 25) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 5))
      (admissibleSimplex (1 / 2)) (dfeState (1 / 2)) ∧
      ¬ ∃ z, IsEEP (8 / 5) (4 / 5) (3 / 25) (1 / 2) (1 / 5) z := by
  have hcond : (1 - (1 / 2 : ℝ)) * ((8 / 5) / (4 / 5)) ≤ 1 := by norm_num
  refine ⟨dfe_isGloballyAsymptoticallyStableOn_of_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hcond, ?_⟩
  rw [exists_isEEP_iff_reproduction_gt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

/-- Super-threshold parameter regime ($\beta = 1.6, \gamma = 0.8, \rho = 0.12,
\kappa = 0.8, \omega = 0.2$): $(1 - \kappa)\frac{\beta}{\gamma} = 0.4 < 1$, so the DFE
$(0.2, 0, 0, 0.8)$ is globally asymptotically stable on $\mathcal{S}$. -/
theorem section4_superthreshold_gas :
    IsGloballyAsymptoticallyStableOn
      (sirsvFlow (by norm_num : (0 : ℝ) < 8 / 5) (by norm_num : (0 : ℝ) < 4 / 5)
        (by norm_num : (0 : ℝ) < 3 / 25) (by norm_num : (0 : ℝ) < 4 / 5)
        (by norm_num : (0 : ℝ) < 1 / 5))
      (admissibleSimplex (4 / 5)) (dfeState (4 / 5)) :=
  dfe_isGloballyAsymptoticallyStableOn_of_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Sub-threshold parameter regime ($\beta = 1.6, \gamma = 0.8, \rho = 0.12, \kappa = 0.4,
\omega = 0.2$): $(1 - \kappa)\frac{\beta}{\gamma} = 1.2 > 1$, so the unique EEP exists in
$\mathcal{S}$ and the DFE is not globally asymptotically stable on $\mathcal{S}$. -/
theorem section4_subthreshold_not_gas :
    (∃! z, IsEEP (8 / 5) (4 / 5) (3 / 25) (2 / 5) (1 / 5) z) ∧
      ¬ IsGloballyAsymptoticallyStableOn
        (sirsvFlow (by norm_num : (0 : ℝ) < 8 / 5) (by norm_num : (0 : ℝ) < 4 / 5)
          (by norm_num : (0 : ℝ) < 3 / 25) (by norm_num : (0 : ℝ) < 2 / 5)
          (by norm_num : (0 : ℝ) < 1 / 5))
        (admissibleSimplex (2 / 5)) (dfeState (2 / 5)) := by
  refine ⟨existsUnique_isEEP_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), ?_⟩
  exact not_dfe_isGloballyAsymptoticallyStableOn_of_gt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2109_14000
