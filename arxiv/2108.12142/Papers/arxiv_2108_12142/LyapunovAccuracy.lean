module

public import Papers.arxiv_2108_12142.PerturbationBound

import Mathlib.Analysis.InnerProductSpace.Calculus

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gehui Xu, Guanpu Chen, Hongsheng Qi,
   Yiguang Hong, "Efficient algorithm for approximating Nash equilibrium of distributed
   aggregative games", arXiv:2108.12142, https://arxiv.org/abs/2108.12142. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Section 4 (Part 4): Ultimate Boundedness and $\varepsilon$-Nash Accuracy

Formalizes the perturbed-system ultimate boundedness analysis (`\label{l7}`, Appendix C
`\label{a5}`) and the Lyapunov-based $\varepsilon$-Nash
accuracy bound of `arXiv:2108.12142` (`eps_NE.tex`), inside
`namespace Papers.arxiv_2108_12142` under standard Lean axioms:

1. **Perturbed-system ultimate boundedness and equilibrium offset**:
   `aggSystem_perturbed_ultimate_bound_weightedQuad`,
   `aggSystem_perturbed_max_bound_weightedQuad`,
   `aggSystem_perturbed_ultimate_bound_of_lyapunov`,
   `norm_aggUniqueNE_sub_le_of_perturbed_lyapunov`, and
   `counterexample_lemma_l7_open_ball`.
2. **Approximation accuracy via perturbed dynamics**:
   `approxGameNE_regret_le_of_lyapunov`, `approxGameNE_isAggEpsNashEquilibrium_of_lyapunov_le`,
   `approxGameNE_isAggEpsNashEquilibrium_of_lyapunov`,
   `approxGameNE_isAggEpsNashEquilibrium_of_hasOuterBallSupport`, and
   `approxGameNE_epsNE_of_hasOuterBallSupport_hausdorffDist`.

## Main declarations

- `aggSystem_perturbed_ultimate_bound_weightedQuad`,
  `aggSystem_perturbed_max_bound_weightedQuad`,
  `aggSystem_perturbed_ultimate_bound_of_lyapunov`,
  `norm_aggUniqueNE_sub_le_of_perturbed_lyapunov`,
  `counterexample_lemma_l7_open_ball`.
- `approxGameNE_regret_le_of_lyapunov`,
  `approxGameNE_isAggEpsNashEquilibrium_of_lyapunov_le`,
  `approxGameNE_isAggEpsNashEquilibrium_of_lyapunov`,
  `approxGameNE_isAggEpsNashEquilibrium_of_hasOuterBallSupport`,
  `approxGameNE_epsNE_of_hasOuterBallSupport_hausdorffDist`.

## Source correspondence

Anchored to `eps_NE.tex` (`arXiv:2108.12142`, Section 4 and
Appendix C):
- `\label{l7}`, `\label{a5}`:
  `aggSystem_perturbed_ultimate_bound_weightedQuad`,
  `aggSystem_perturbed_max_bound_weightedQuad`,
  `aggSystem_perturbed_ultimate_bound_of_lyapunov`,
  `norm_aggUniqueNE_sub_le_of_perturbed_lyapunov`,
  `counterexample_lemma_l7_open_ball`.
- `\label{t2}`, `\label{e23}`:
  `approxGameNE_regret_le_of_lyapunov`,
  `approxGameNE_isAggEpsNashEquilibrium_of_lyapunov_le`,
  `approxGameNE_isAggEpsNashEquilibrium_of_lyapunov`,
  `approxGameNE_isAggEpsNashEquilibrium_of_hasOuterBallSupport`,
  `approxGameNE_epsNE_of_hasOuterBallSupport_hausdorffDist`.

## Formalization Notes

- Domain and boundary note in `\label{l7}` (`arXiv:2108.12142`, Section 4 and Appendix C
  `\label{a5}`): `(\ref{e22})` holds on `aggInvariantSet Ω` rather than unconstrained
  `Ω × ℝ^{MN}`, and the stated set `Ξ = {z ∈ Ω × ℝ^{MN} | ‖z - z*(Ω)‖ < r}` is neither closed
  nor compact (`counterexample_lemma_l7_open_ball`) and excludes boundary initial points with
  `‖z(t₀) - z*(Ω)‖ = √(a₁ / a₂) r` when `a₁ = a₂`. Accordingly,
  `aggSystem_perturbed_ultimate_bound_of_lyapunov` uses strict initial margin
  `‖z(t₀) - z*(Ω)‖ < √(a₁ / a₂) r` on `aggInvariantSet Ω ∩ Metric.ball z*(Ω) r`, whereas on
  `Metric.closedBall z*(Ω) r` the non-strict bound `‖z(t₀) - z*(Ω)‖ ≤ √(a₁ / a₂) r` holds for
  `ODE.weightedQuadLyapunov` (`aggSystem_perturbed_ultimate_bound_weightedQuad`).
-/

public section

namespace Papers.arxiv_2108_12142

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

private abbrev AggState (N n M : ℕ) :=
  WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))

/-! ### 1. Perturbed-System Ultimate Boundedness and Equilibrium Offset -/

section PerturbedSystemUltimateBound

private lemma exists_first_nonneg_Icc_local {g : ℝ → ℝ} {a u : ℝ} (hau : a ≤ u)
    (hg : ContinuousOn g (Icc a u)) (hga : g a < 0) (hgu : 0 ≤ g u) :
    ∃ tstar ∈ Ioc a u, g tstar = 0 ∧ ∀ s ∈ Ico a tstar, g s < 0 := by
  let S : Set ℝ := {s ∈ Icc a u | 0 ≤ g s}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨u, ⟨hau, le_rfl⟩, hgu⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt : a < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hneg : ∀ s ∈ Ico a tstar, g s < 0 := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : g tstar ≤ 0 := by
    have hcont : ContinuousWithinAt g (Ico a tstar) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
    have hne : (𝓝[Ico a tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm hle hmem.2, hneg⟩

private lemma exists_last_nonpos_Icc_local {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ 0) (hgb : 0 < g b) :
    ∃ tstar ∈ Ico a b, g tstar = 0 ∧ ∀ s ∈ Icc tstar b, 0 ≤ g s := by
  let S : Set ℝ := {s ∈ Icc a b | g s ≤ 0}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hpos : ∀ s ∈ Ioc tstar b, 0 ≤ g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hge : 0 ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ioc tstar b) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hpos s hs)
  refine ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hge) fun hgt ↦ hpos s ⟨hgt, hs.2⟩

private lemma sublevel_invariant_local {W W' : ℝ → ℝ} {a b : ℝ} (hW : ContinuousOn W (Ici a))
    (hWd : ∀ s ∈ Ici a, HasDerivWithinAt W (W' s) (Ici s) s)
    (hWa : W a ≤ b) (hdec : ∀ s ∈ Ici a, b ≤ W s → W' s ≤ 0) : ∀ t ≥ a, W t ≤ b := by
  intro t ht; by_contra hnot
  obtain ⟨s₀, hs₀, hWs₀, hge⟩ := exists_last_nonpos_Icc_local (g := fun s ↦ W s - b) ht
    ((hW.mono Icc_subset_Ici_self).sub continuousOn_const) (by linarith)
    (by linarith [lt_of_not_ge hnot])
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hW.mono (fun _ hr ↦ hs₀.1.trans hr.1)) (fun s hs ↦ hWd s (hs₀.1.trans hs.1))
    (fun s hs ↦ by
      simpa using hdec s (hs₀.1.trans hs.1) (by linarith [hge s (Ico_subset_Icc_self hs)]))
    ⟨hs₀.2.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith

private lemma perturbed_deriv_le_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {V' : E → (E →L[ℝ] ℝ)} {G e : E → E} {zStar w : E}
    {a₂ a₃ a₄ μ δ : ℝ} (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hup : V w ≤ a₂ * ‖w - zStar‖ ^ 2) (hdec : V' w (G w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ‖V' w‖ ≤ a₄ * ‖w - zStar‖) (he : ‖e w‖ ≤ δ)
    (hV_ge : a₂ * (δ * a₄ / (μ * a₃)) ^ 2 ≤ V w) :
    V' w (G w + e w) ≤ -((1 - μ) * a₃ / a₂) * V w := by
  have hK_le : δ * a₄ / (μ * a₃) ≤ ‖w - zStar‖ := by
    have hsq : (δ * a₄ / (μ * a₃)) ^ 2 ≤ ‖w - zStar‖ ^ 2 := by nlinarith [hV_ge, hup]
    by_contra hlt; push Not at hlt; nlinarith [norm_nonneg (w - zStar)]
  have hmul : δ * a₄ ≤ μ * a₃ * ‖w - zStar‖ := by
    linarith [(div_le_iff₀ (mul_pos hμ₀ ha₃)).mp hK_le]
  have hVe : V' w (e w) ≤ a₄ * ‖w - zStar‖ * δ :=
    (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.le.trans <|
      (ContinuousLinearMap.le_opNorm (V' w) (e w)).trans <|
        mul_le_mul hgrad he (norm_nonneg _) (le_trans (norm_nonneg _) hgrad)
  have hsum : V' w (G w + e w) ≤ -((1 - μ) * a₃) * ‖w - zStar‖ ^ 2 := by
    rw [map_add]
    have h1 : a₄ * ‖w - zStar‖ * δ ≤ μ * a₃ * ‖w - zStar‖ ^ 2 :=
      by nlinarith [hmul, norm_nonneg (w - zStar)]
    linarith [hdec, hVe, h1]
  have hdiv : V w / a₂ ≤ ‖w - zStar‖ ^ 2 := (div_le_iff₀ ha₂).mpr (by linarith [hup])
  calc V' w (G w + e w) ≤ -((1 - μ) * a₃) * ‖w - zStar‖ ^ 2 := hsum
    _ ≤ -((1 - μ) * a₃) * (V w / a₂) := mul_le_mul_of_nonpos_left hdiv (by nlinarith)
    _ = -((1 - μ) * a₃ / a₂) * V w := by ring

variable {N n M : ℕ} {Ω D : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ}

private lemma weightedQuad_ext_reduction (hN : 0 < N)
    {hD_ne : ∀ i, (D i).Nonempty} {hD_comp : ∀ i, IsComplete (D i)}
    {hD_conv : ∀ i, Convex ℝ (D i)} {hΩ_ne : ∀ i, (Ω i).Nonempty}
    {hΩ_comp : ∀ i, IsComplete (Ω i)} {hΩ_conv : ∀ i, Convex ℝ (Ω i)}
    (hD_sub : ∀ i, D i ⊆ Ω i) (hAbal : A.IsWeightBalanced)
    {β₁ β₂ t₀ θ r a₁ a₃ δ : ℝ} {zStar : AggState N n M} {z : ℝ → AggState N n M}
    (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) (hδ₀ : 0 ≤ δ)
    (hlow : ∀ w ∈ Metric.closedBall zStar r,
      a₁ * ‖w - zStar‖ ^ 2 ≤ ODE.weightedQuadLyapunov θ zStar w)
    (hdec : ∀ w ∈ aggInvariantSet Ω ∩ Metric.closedBall zStar r,
      ODE.weightedQuadLyapunovFDeriv θ zStar w
        (aggSystemRHS Ω hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (he : ∀ w ∈ aggInvariantSet Ω ∩ Metric.closedBall zStar r,
      ‖aggPerturbationTerm D Ω hD_ne hD_comp hD_conv hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ w‖ ≤ δ)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z
      (aggSystemRHS D hD_ne hD_comp hD_conv f q A β₁ β₂ (z t)) (Ici t) t)
    (hz₀_mem : z t₀ ∈ aggInvariantSet D) :
    ∃ (G_ext e_ext : AggState N n M → AggState N n M),
      (∀ t ≥ t₀, z t ∈ aggInvariantSet D) ∧
      (∀ w ∈ Metric.closedBall zStar r,
        ODE.weightedQuadLyapunovFDeriv θ zStar w (G_ext w) ≤ -a₃ * ‖w - zStar‖ ^ 2) ∧
      (∀ w ∈ Metric.closedBall zStar r, ‖e_ext w‖ ≤ δ) ∧
      (∀ t ≥ t₀, HasDerivWithinAt z (G_ext (z t) + e_ext (z t)) (Ici t) t) := by
  classical
  have hinv_D := aggSystemRHS_invariant_of_hasDerivWithinAt hN hD_ne hD_comp hD_conv hAbal
    hz_cont hzd hz₀_mem
  let G_Ω := aggSystemRHS Ω hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂
  let e_fn := aggPerturbationTerm D Ω hD_ne hD_comp hD_conv hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂
  let G_ext := fun w ↦ if w ∈ aggInvariantSet Ω then G_Ω w else -(a₃ / (2 * a₁)) • (w - zStar)
  let e_ext := fun w ↦ if w ∈ aggInvariantSet Ω then e_fn w else 0
  refine ⟨G_ext, e_ext, hinv_D, fun w hw ↦ ?_, fun w hw ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [G_ext]; split_ifs with hw_inv
    · exact hdec w ⟨hw_inv, hw⟩
    · have hval : ODE.weightedQuadLyapunovFDeriv θ zStar w (-(a₃ / (2 * a₁)) • (w - zStar)) =
          -(a₃ / a₁) * ODE.weightedQuadLyapunov θ zStar w := by
        rw [ODE.weightedQuadLyapunovFDeriv_apply, ODE.weightedQuadLyapunov_def]
        simp only [WithLp.smul_fst, WithLp.smul_snd, WithLp.sub_fst, WithLp.sub_snd,
          real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
      rw [hval]
      exact (mul_le_mul_of_nonpos_left (hlow w hw)
        (neg_nonpos.mpr (div_pos ha₃ ha₁).le)).trans_eq (by field_simp [ha₁.ne'])
  · dsimp only [e_ext]; split_ifs with hw_inv
    · exact he w ⟨hw_inv, hw⟩
    · simp [hδ₀]
  · refine (hzd t ht).congr_deriv ?_
    have hz_in : z t ∈ aggInvariantSet Ω := aggInvariantSet_mono hD_sub (hinv_D t ht)
    dsimp only [G_ext, e_ext, G_Ω, e_fn]
    split_ifs <;> simp [aggPerturbationTerm_def]

/-- Closed-ball ultimate boundedness for the perturbed aggregative system `aggSystemRHS D` with
`ODE.weightedQuadLyapunov θ zStar` under non-strict initial condition
`‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r` and nominal dissipation / perturbation bounds restricted
to `aggInvariantSet Ω ∩ Metric.closedBall zStar r`. -/
theorem aggSystem_perturbed_ultimate_bound_weightedQuad (hN : 0 < N)
    {hD_ne : ∀ i, (D i).Nonempty} {hD_comp : ∀ i, IsComplete (D i)}
    {hD_conv : ∀ i, Convex ℝ (D i)} {hΩ_ne : ∀ i, (Ω i).Nonempty}
    {hΩ_comp : ∀ i, IsComplete (Ω i)} {hΩ_conv : ∀ i, Convex ℝ (Ω i)}
    (hD_sub : ∀ i, D i ⊆ Ω i) (hAbal : A.IsWeightBalanced)
    {β₁ β₂ t₀ θ r a₁ a₂ a₃ a₄ μ δ : ℝ}
    {zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    {z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hr : 0 < r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ₀ : 0 < δ)
    (hδ : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r)
    (hlow : ∀ w ∈ Metric.closedBall zStar r,
      a₁ * ‖w - zStar‖ ^ 2 ≤ ODE.weightedQuadLyapunov θ zStar w)
    (hup : ∀ w ∈ Metric.closedBall zStar r,
      ODE.weightedQuadLyapunov θ zStar w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hdec : ∀ w ∈ aggInvariantSet Ω ∩ Metric.closedBall zStar r,
      ODE.weightedQuadLyapunovFDeriv θ zStar w
        (aggSystemRHS Ω hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ∀ w ∈ Metric.closedBall zStar r,
      ‖ODE.weightedQuadLyapunovFDeriv θ zStar w‖ ≤ a₄ * ‖w - zStar‖)
    (he : ∀ w ∈ aggInvariantSet Ω ∩ Metric.closedBall zStar r,
      ‖aggPerturbationTerm D Ω hD_ne hD_comp hD_conv hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ w‖ ≤ δ)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z
      (aggSystemRHS D hD_ne hD_comp hD_conv f q A β₁ β₂ (z t)) (Ici t) t)
    (hz₀_mem : z t₀ ∈ aggInvariantSet D)
    (hz₀ : ‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r) :
    (∀ t ≥ t₀, z t ∈ aggInvariantSet D ∩ Metric.closedBall zStar r) ∧
      ∃ T ≥ 0,
        (a₂ * (δ * a₄ / (μ * a₃)) ^ 2 < ODE.weightedQuadLyapunov θ zStar (z t₀) → 0 < T) ∧
        (∀ t, t₀ ≤ t → t < t₀ + T →
          ‖z t - zStar‖ ≤
            Real.sqrt (a₂ / a₁) * Real.exp (-((1 - μ) * a₃ / (2 * a₂)) * (t - t₀)) *
              ‖z t₀ - zStar‖) ∧
        (∀ t, t₀ + T ≤ t →
          ‖z t - zStar‖ ≤ (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ) := by
  obtain ⟨G_ext, e_ext, hinv_D, hdec_ext, he_ext, hzd_ext⟩ := weightedQuad_ext_reduction hN hD_sub
    hAbal ha₁ ha₃ hδ₀.le hlow hdec he hz_cont hzd hz₀_mem
  obtain ⟨hcb, hT⟩ := ODE.perturbed_lyapunov_ultimate_bound hr ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hδ₀ hδ
    (fun w _ ↦ ODE.hasFDerivAt_weightedQuadLyapunov θ zStar w) hlow hup hdec_ext hgrad he_ext
    hz_cont hzd_ext hz₀
  exact ⟨fun t ht ↦ ⟨hinv_D t ht, hcb t ht⟩, hT⟩

/-- Unconditional `max`-envelope counterpart of
`aggSystem_perturbed_ultimate_bound_weightedQuad`, valid for all `0 ≤ δ` (including `δ = 0`). -/
theorem aggSystem_perturbed_max_bound_weightedQuad (hN : 0 < N)
    {hD_ne : ∀ i, (D i).Nonempty} {hD_comp : ∀ i, IsComplete (D i)}
    {hD_conv : ∀ i, Convex ℝ (D i)} {hΩ_ne : ∀ i, (Ω i).Nonempty}
    {hΩ_comp : ∀ i, IsComplete (Ω i)} {hΩ_conv : ∀ i, Convex ℝ (Ω i)}
    (hD_sub : ∀ i, D i ⊆ Ω i) (hAbal : A.IsWeightBalanced)
    {β₁ β₂ t₀ θ r a₁ a₂ a₃ a₄ μ δ : ℝ}
    {zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    {z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hr : 0 < r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ₀ : 0 ≤ δ)
    (hδ : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r)
    (hlow : ∀ w ∈ Metric.closedBall zStar r,
      a₁ * ‖w - zStar‖ ^ 2 ≤ ODE.weightedQuadLyapunov θ zStar w)
    (hup : ∀ w ∈ Metric.closedBall zStar r,
      ODE.weightedQuadLyapunov θ zStar w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hdec : ∀ w ∈ aggInvariantSet Ω ∩ Metric.closedBall zStar r,
      ODE.weightedQuadLyapunovFDeriv θ zStar w
        (aggSystemRHS Ω hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ∀ w ∈ Metric.closedBall zStar r,
      ‖ODE.weightedQuadLyapunovFDeriv θ zStar w‖ ≤ a₄ * ‖w - zStar‖)
    (he : ∀ w ∈ aggInvariantSet Ω ∩ Metric.closedBall zStar r,
      ‖aggPerturbationTerm D Ω hD_ne hD_comp hD_conv hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ w‖ ≤ δ)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z
      (aggSystemRHS D hD_ne hD_comp hD_conv f q A β₁ β₂ (z t)) (Ici t) t)
    (hz₀_mem : z t₀ ∈ aggInvariantSet D)
    (hz₀ : ‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r) :
    (∀ t ≥ t₀, z t ∈ aggInvariantSet D ∩ Metric.closedBall zStar r) ∧
      ∀ t ≥ t₀, ‖z t - zStar‖ ≤ max
        (Real.sqrt (a₂ / a₁) * Real.exp (-((1 - μ) * a₃ / (2 * a₂)) * (t - t₀)) * ‖z t₀ - zStar‖)
        ((a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ) := by
  obtain ⟨G_ext, e_ext, hinv_D, hdec_ext, he_ext, hzd_ext⟩ := weightedQuad_ext_reduction hN hD_sub
    hAbal ha₁ ha₃ hδ₀ hlow hdec he hz_cont hzd hz₀_mem
  obtain ⟨hcb, hmax⟩ := ODE.perturbed_lyapunov_max_bound hr ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hδ₀ hδ
    (fun w _ ↦ ODE.hasFDerivAt_weightedQuadLyapunov θ zStar w) hlow hup hdec_ext hgrad he_ext
    hz_cont hzd_ext hz₀
  exact ⟨fun t ht ↦ ⟨hinv_D t ht, hcb t ht⟩, hmax⟩

/-- Abstract Lyapunov ultimate-boundedness theorem for `aggSystemRHS D` on the open-ball invariant
neighborhood `aggInvariantSet Ω ∩ Metric.ball zStar r` with `zStar ∈ aggInvariantSet Ω` and strict
initial condition `‖z t₀ - zStar‖ < Real.sqrt (a₁ / a₂) * r`. -/
theorem aggSystem_perturbed_ultimate_bound_of_lyapunov (hN : 0 < N)
    {hD_ne : ∀ i, (D i).Nonempty} {hD_comp : ∀ i, IsComplete (D i)}
    {hD_conv : ∀ i, Convex ℝ (D i)} {hΩ_ne : ∀ i, (Ω i).Nonempty}
    {hΩ_comp : ∀ i, IsComplete (Ω i)} {hΩ_conv : ∀ i, Convex ℝ (Ω i)}
    (hD_sub : ∀ i, D i ⊆ Ω i) (hAbal : A.IsWeightBalanced)
    {β₁ β₂ t₀ r a₁ a₂ a₃ a₄ μ δ : ℝ}
    {zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hzStar : zStar ∈ aggInvariantSet Ω)
    {V : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) → ℝ}
    {V' : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →
      (WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →L[ℝ] ℝ)}
    {z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hr : 0 < r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ₀ : 0 < δ)
    (hδ : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r)
    (hVf : ∀ w ∈ aggInvariantSet Ω ∩ Metric.ball zStar r,
      HasFDerivWithinAt V (V' w) (aggInvariantSet Ω) w)
    (hlow : ∀ w ∈ aggInvariantSet Ω ∩ Metric.ball zStar r, a₁ * ‖w - zStar‖ ^ 2 ≤ V w)
    (hup : ∀ w ∈ aggInvariantSet Ω ∩ Metric.ball zStar r, V w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hdec : ∀ w ∈ aggInvariantSet Ω ∩ Metric.ball zStar r,
      V' w (aggSystemRHS Ω hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ∀ w ∈ aggInvariantSet Ω ∩ Metric.ball zStar r, ‖V' w‖ ≤ a₄ * ‖w - zStar‖)
    (he : ∀ w ∈ aggInvariantSet Ω ∩ Metric.ball zStar r,
      ‖aggPerturbationTerm D Ω hD_ne hD_comp hD_conv hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ w‖ ≤ δ)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z
      (aggSystemRHS D hD_ne hD_comp hD_conv f q A β₁ β₂ (z t)) (Ici t) t)
    (hz₀_mem : z t₀ ∈ aggInvariantSet D)
    (hz₀ : ‖z t₀ - zStar‖ < Real.sqrt (a₁ / a₂) * r) :
    (∀ t ≥ t₀, z t ∈ aggInvariantSet D ∧ ‖z t - zStar‖ < r) ∧
      ∃ T ≥ 0,
        (a₂ * (δ * a₄ / (μ * a₃)) ^ 2 < V (z t₀) → 0 < T) ∧
        (∀ t, t₀ ≤ t → t < t₀ + T →
          ‖z t - zStar‖ ≤
            Real.sqrt (a₂ / a₁) * Real.exp (-((1 - μ) * a₃ / (2 * a₂)) * (t - t₀)) *
              ‖z t₀ - zStar‖) ∧
        (∀ t, t₀ + T ≤ t →
          ‖z t - zStar‖ ≤ (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ) := by
  have hinv_D := aggSystemRHS_invariant_of_hasDerivWithinAt hN hD_ne hD_comp hD_conv hAbal
    hz_cont hzd hz₀_mem
  have hinv_Ω : ∀ t ≥ t₀, z t ∈ aggInvariantSet Ω := fun t ht ↦
    aggInvariantSet_mono hD_sub (hinv_D t ht)
  let K : ℝ := δ * a₄ / (μ * a₃)
  let b : ℝ := a₂ * K ^ 2
  let ω : ℝ := (1 - μ) * a₃ / (2 * a₂)
  let R : ℝ := (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ
  have hb_pos : 0 < b := by dsimp [b, K]; positivity
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  by_cases htriv : ∀ w ∈ aggInvariantSet Ω, w = zStar
  · have hzt : ∀ t ≥ t₀, z t = zStar := fun t ht ↦ htriv (z t) (hinv_Ω t ht)
    have hVz₀ : V (z t₀) ≤ 0 := by
      have hm : zStar ∈ aggInvariantSet Ω ∩ Metric.ball zStar r :=
        ⟨hzStar, Metric.mem_ball_self hr⟩
      have := hup zStar hm; rw [hzt t₀ le_rfl]; simpa using this
    refine ⟨fun t ht ↦ ⟨hinv_D t ht, by rw [hzt t ht, sub_self, norm_zero]; exact hr⟩,
      0, le_rfl, fun hlt ↦ (not_lt_of_ge (hVz₀.trans hb_pos.le) hlt).elim,
      fun t ht hlt ↦ by linarith, fun t ht ↦ ?_⟩
    rw [hzt t (by linarith), sub_self, norm_zero]; positivity
  · push Not at htriv
    obtain ⟨w₀, hw₀_inv, hw₀_ne⟩ := htriv
    have ha12 : a₁ ≤ a₂ := by
      have hconv_inv : Convex ℝ (aggInvariantSet (M := M) Ω) := by
        intro u₁ hu₁ u₂ hu₂ α β hα hβ hαβ
        rw [mem_aggInvariantSet_iff] at hu₁ hu₂ ⊢
        refine ⟨GameTheory.convex_piLpStrategySet hΩ_conv hu₁.1 hu₂.1 hα hβ hαβ, ?_⟩
        simp only [WithLp.add_snd, WithLp.smul_snd, PiLp.add_apply, PiLp.smul_apply,
          Finset.sum_add_distrib, ← Finset.smul_sum, hu₁.2, hu₂.2, smul_zero, add_zero]
      set d := ‖w₀ - zStar‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hw₀_ne)
      rcases lt_or_ge d r with hd_lt | hd_ge
      · have hm : w₀ ∈ aggInvariantSet Ω ∩ Metric.ball zStar r :=
          ⟨hw₀_inv, by rwa [Metric.mem_ball, dist_eq_norm]⟩
        nlinarith [hlow w₀ hm, hup w₀ hm, sq_pos_of_pos hd_pos]
      · let α : ℝ := r / (2 * d)
        have hα_pos : 0 < α := div_pos hr (by positivity)
        have hα_le : α ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        let v := (1 - α) • zStar + α • w₀
        have hv_inv : v ∈ aggInvariantSet Ω :=
          hconv_inv hzStar hw₀_inv (sub_nonneg.mpr hα_le) hα_pos.le (sub_add_cancel 1 α)
        have hv_norm : ‖v - zStar‖ = r / 2 := by
          have hv_sub : v - zStar = α • (w₀ - zStar) := by dsimp [v]; module
          rw [hv_sub, norm_smul, Real.norm_of_nonneg hα_pos.le]
          have hd_ne : ‖w₀ - zStar‖ ≠ 0 := hd_pos.ne'
          dsimp [α, d]; field_simp [d, hd_ne]
        have hm : v ∈ aggInvariantSet Ω ∩ Metric.ball zStar r :=
          ⟨hv_inv, by rw [Metric.mem_ball, dist_eq_norm, hv_norm]; linarith⟩
        have hle := (hlow v hm).trans (hup v hm)
        rw [hv_norm] at hle; nlinarith [sq_pos_of_pos hr]
    have hsqrt_pos : 0 < Real.sqrt (a₁ / a₂) := Real.sqrt_pos.mpr (div_pos ha₁ ha₂)
    have hsqrt_le : Real.sqrt (a₁ / a₂) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one ha₂).mpr ha12)
    have hc_pos : 0 < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ := by positivity
    let r₁ : ℝ := ‖z t₀ - zStar‖ / Real.sqrt (a₁ / a₂)
    let r₂ : ℝ := δ / ((a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ)
    have hm_lt : max (max r₁ r₂) 0 < r :=
      max_lt (max_lt ((div_lt_iff₀ hsqrt_pos).mpr (by linarith))
        ((div_lt_iff₀ hc_pos).mpr (by linarith))) hr
    let r' : ℝ := (max (max r₁ r₂) 0 + r) / 2
    let r'' : ℝ := (r' + r) / 2
    have hr'_pos : 0 < r' := by dsimp [r']; linarith [le_max_right (max r₁ r₂) 0]
    have hr'_lt_r'' : r' < r'' := by dsimp [r'', r']; linarith
    have hr''_lt_r : r'' < r := by dsimp [r'', r']; linarith
    have hz₀_r' : ‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r' :=
      ((div_le_iff₀ hsqrt_pos).mp (((le_max_left r₁ r₂).trans (le_max_left (max r₁ r₂) 0)).trans
        (by dsimp [r']; linarith))).trans_eq (mul_comm _ _)
    have hδ_r' : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r' :=
      ((div_lt_iff₀ hc_pos).mp (((le_max_right r₁ r₂).trans
        (le_max_left (max r₁ r₂) 0)).trans_lt (by dsimp [r']; linarith))).trans_eq (mul_comm _ _)
    have hb_lt : b < a₁ * r'' ^ 2 := by
      have hK_lt : K < Real.sqrt (a₁ / a₂) * r' := by
        have h1 := mul_lt_mul_of_pos_right hδ_r' ha₄
        have h2 : (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r' * a₄ =
            a₃ * Real.sqrt (a₁ / a₂) * μ * r' := by field_simp [ha₄.ne']
        exact (div_lt_iff₀ (mul_pos hμ₀ ha₃)).mpr (by linarith)
      have hsq : K ^ 2 < (Real.sqrt (a₁ / a₂) * r') ^ 2 :=
        sq_lt_sq' (by dsimp [K]; linarith [hb_pos, (by dsimp [K]; positivity : 0 < K)]) hK_lt
      rw [mul_pow, Real.sq_sqrt (div_pos ha₁ ha₂).le] at hsq
      have h1 : b < a₁ * r' ^ 2 := by
        calc b = a₂ * K ^ 2 := rfl
          _ < a₂ * (a₁ / a₂ * r' ^ 2) := mul_lt_mul_of_pos_left hsq ha₂
          _ = a₁ * r' ^ 2 := by field_simp [ha₂.ne']
      exact h1.trans (mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hr'_lt_r'') ha₁)
    let G_Ω := aggSystemRHS Ω hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂
    let e_fn := aggPerturbationTerm D Ω hD_ne hD_comp hD_conv hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂
    have hzd_eq : ∀ s ≥ t₀, HasDerivWithinAt z (G_Ω (z s) + e_fn (z s)) (Ici s) s :=
      fun s hs ↦ (hzd s hs).congr_deriv (by
        dsimp only [G_Ω, e_fn]; rw [aggPerturbationTerm_def, add_sub_cancel])
    have hz₀_lt_r'' : ‖z t₀ - zStar‖ < r'' := by nlinarith [hz₀_r', hsqrt_le, hr'_pos, hr'_lt_r'']
    have hVz₀_lt : V (z t₀) < a₁ * r'' ^ 2 := by
      have hm0 : z t₀ ∈ aggInvariantSet Ω ∩ Metric.ball zStar r :=
        ⟨hinv_Ω t₀ le_rfl, by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
      have hsq : ‖z t₀ - zStar‖ ^ 2 ≤ (Real.sqrt (a₁ / a₂) * r') ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz₀_r' 2
      rw [mul_pow, Real.sq_sqrt (div_pos ha₁ ha₂).le] at hsq
      have h1 : V (z t₀) ≤ a₁ * r' ^ 2 := by
        calc V (z t₀) ≤ a₂ * ‖z t₀ - zStar‖ ^ 2 := hup _ hm0
          _ ≤ a₂ * (a₁ / a₂ * r' ^ 2) := mul_le_mul_of_nonneg_left hsq ha₂.le
          _ = a₁ * r' ^ 2 := by field_simp [ha₂.ne']
      exact h1.trans_lt (mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hr'_lt_r'') ha₁)
    have hball_inv : ∀ t ≥ t₀, ‖z t - zStar‖ < r := by
      intro t ht
      suffices ‖z t - zStar‖ < r'' from this.trans hr''_lt_r
      by_contra hnot
      obtain ⟨tstar, htstar, hnorm_star, hlt_star⟩ := exists_first_nonneg_Icc_local
        (g := fun s ↦ ‖z s - zStar‖ - r'') ht
        (((hz_cont.mono Icc_subset_Ici_self).sub continuousOn_const).norm.sub continuousOn_const)
        (by linarith) (by linarith [not_lt.mp hnot])
      have hmem_seg : ∀ s ∈ Icc t₀ tstar, z s ∈ aggInvariantSet Ω ∩ Metric.ball zStar r :=
        fun s hs ↦ ⟨hinv_Ω s hs.1, by
          rw [Metric.mem_ball, dist_eq_norm]
          rcases hs.2.eq_or_lt with rfl | hlt
          · linarith [hnorm_star]
          · linarith [hlt_star s ⟨hs.1, hlt⟩]⟩
      have hV_cont_seg : ContinuousOn (V ∘ z) (Icc t₀ tstar) := fun s hs ↦
        (hVf (z s) (hmem_seg s hs)).continuousWithinAt.comp
          ((hz_cont s hs.1).mono Icc_subset_Ici_self) (fun u hu ↦ hinv_Ω u hu.1)
      have hV_star : a₁ * r'' ^ 2 ≤ V (z tstar) := by
        have := hlow (z tstar) (hmem_seg tstar ⟨htstar.1.le, le_rfl⟩)
        have hreq : ‖z tstar - zStar‖ = r'' := by linarith
        simpa [hreq] using this
      let c := max b (V (z t₀))
      have hc_lt : c < a₁ * r'' ^ 2 := max_lt hb_lt hVz₀_lt
      obtain ⟨s₀, hs₀, hVs₀, hge_c⟩ := exists_last_nonpos_Icc_local
        (g := fun s ↦ V (z s) - c) htstar.1.le (hV_cont_seg.sub continuousOn_const)
        (by dsimp [c]; linarith [le_max_right b (V (z t₀))]) (by linarith)
      have hle_star := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        (hV_cont_seg.mono (fun _ hsr ↦ ⟨hs₀.1.trans hsr.1, hsr.2⟩))
        (fun s hs ↦ (hVf (z s) (hmem_seg s ⟨hs₀.1.trans hs.1, hs.2.le⟩)).comp_hasDerivWithinAt s
          (hzd_eq s (hs₀.1.trans hs.1)) (fun u hu ↦ hinv_Ω u ((hs₀.1.trans hs.1).trans hu)))
        (fun s hs ↦ by
          have hms := hmem_seg s ⟨hs₀.1.trans hs.1, hs.2.le⟩
          have hVs_ge : b ≤ V (z s) :=
            (le_max_left b (V (z t₀))).trans (by linarith [hge_c s (Ico_subset_Icc_self hs)])
          have hVd := perturbed_deriv_le_local ha₂ ha₃ hμ₀ hμ₁ (hup _ hms) (hdec _ hms)
            (hgrad _ hms) (he _ hms) hVs_ge
          have hVs_nn : 0 ≤ V (z s) :=
            (by positivity : 0 ≤ a₁ * ‖z s - zStar‖ ^ 2).trans (hlow _ hms)
          simp only [zero_mul, neg_zero]
          exact hVd.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hVs_nn))
        ⟨hs₀.2.le, le_rfl⟩
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Function.comp_apply] at hle_star
      linarith
    have hmem_all : ∀ s ≥ t₀, z s ∈ aggInvariantSet Ω ∩ Metric.ball zStar r := fun s hs ↦
      ⟨hinv_Ω s hs, by rw [Metric.mem_ball, dist_eq_norm]; exact hball_inv s hs⟩
    refine ⟨fun t ht ↦ ⟨hinv_D t ht, hball_inv t ht⟩, ?_⟩
    have hV_cont : ContinuousOn (V ∘ z) (Ici t₀) := fun s hs ↦
      (hVf (z s) (hmem_all s hs)).continuousWithinAt.comp (hz_cont s hs) hinv_Ω
    have hV_deriv : ∀ s ∈ Ici t₀,
        HasDerivWithinAt (V ∘ z) (V' (z s) (G_Ω (z s) + e_fn (z s))) (Ici s) s := fun s hs ↦
      (hVf (z s) (hmem_all s hs)).comp_hasDerivWithinAt s (hzd_eq s hs)
        (fun u hu ↦ hinv_Ω u (hs.trans hu))
    have hV_dec : ∀ s ∈ Ici t₀, b ≤ V (z s) →
        V' (z s) (G_Ω (z s) + e_fn (z s)) ≤ -(2 * ω) * V (z s) := fun s hs hge ↦ by
      have hms := hmem_all s hs
      have h1 := perturbed_deriv_le_local ha₂ ha₃ hμ₀ hμ₁ (hup _ hms) (hdec _ hms)
        (hgrad _ hms) (he _ hms) hge
      simpa only [show 2 * ω = (1 - μ) * a₃ / a₂ by dsimp [ω]; ring] using h1
    have hnorm_of_le_b : ∀ s ≥ t₀, V (z s) ≤ b → ‖z s - zStar‖ ≤ R := fun s hs hVs ↦ by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1 : a₁ * ‖z s - zStar‖ ^ 2 ≤ a₂ * K ^ 2 := (hlow _ (hmem_all s hs)).trans hVs
      have h2 : ‖z s - zStar‖ ^ 2 ≤ (a₂ / a₁) * K ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha₁]; linarith
      exact h2.trans_eq (by
        dsimp [R, K]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos ha₂ ha₁).le]; ring)
    by_cases hinit : V (z t₀) ≤ b
    · refine ⟨0, le_rfl, fun hlt ↦ (not_lt_of_ge hinit hlt).elim, fun t ht hlt ↦ by linarith, ?_⟩
      have hstay_b := sublevel_invariant_local hV_cont hV_deriv hinit fun s hs hge ↦
        (hV_dec s hs hge).trans (by nlinarith [hb_pos, hω_pos, show b ≤ V (z s) from hge])
      exact fun t ht ↦ hnorm_of_le_b t (by linarith) (hstay_b t (by linarith))
    · push Not at hinit
      have hex : ∃ u ≥ t₀, V (z u) ≤ b := by
        by_contra hall; push Not at hall
        let u : ℝ := t₀ + (1 / (2 * ω)) * Real.log (V (z t₀) / b) + 1
        have hlog_pos : 0 < Real.log (V (z t₀) / b) := Real.log_pos ((one_lt_div hb_pos).mpr hinit)
        have hu_ge : t₀ ≤ u := by
          have : 0 ≤ (1 / (2 * ω)) * Real.log (V (z t₀) / b) := by positivity
          dsimp [u]; linarith
        have hVu := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv
          (fun s hs ↦ hV_dec s hs (hall s hs).le) hu_ge
        have hexp_lt : Real.exp (-(2 * ω) * (u - t₀)) < b / V (z t₀) := by
          have harg : -(2 * ω) * (u - t₀) < -Real.log (V (z t₀) / b) := by
            dsimp [u]; field_simp [hω_pos.ne']; linarith
          have hlt := Real.exp_lt_exp.mpr harg
          rwa [Real.exp_neg, Real.exp_log (div_pos (hb_pos.trans hinit) hb_pos), inv_div] at hlt
        have hV_lt : V (z t₀) * Real.exp (-(2 * ω) * (u - t₀)) < b :=
          (mul_lt_mul_of_pos_left hexp_lt (hb_pos.trans hinit)).trans_eq
            (mul_div_cancel₀ b (hb_pos.trans hinit).ne')
        have hVu_lt : V (z u) < b := (show V (z u) = (V ∘ z) u from rfl) ▸ hVu.trans_lt hV_lt
        linarith [hall u hu_ge]
      obtain ⟨u, hu_ge, hVu_le⟩ := hex
      obtain ⟨tstar, htstar, hVstar_eq, hgt_star⟩ := exists_first_nonneg_Icc_local
        (g := fun s ↦ b - V (z s)) hu_ge (continuousOn_const.sub (hV_cont.mono Icc_subset_Ici_self))
        (by linarith) (by linarith)
      refine ⟨tstar - t₀, sub_nonneg.mpr htstar.1.le, fun _ ↦ sub_pos.mpr htstar.1, ?_, ?_⟩
      · intro t ht hlt
        have ht_lt : t < tstar := by linarith
        have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 2 * ω)
          (hV_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hV_deriv s hs.1)
          (fun s hs ↦ hV_dec s hs.1 (by linarith [hgt_star s ⟨hs.1, hs.2.trans ht_lt⟩]))
          ⟨ht, le_rfl⟩
        refine le_of_sq_le_sq ?_ (by positivity)
        have h1 : a₁ * ‖z t - zStar‖ ^ 2 ≤
            a₂ * ‖z t₀ - zStar‖ ^ 2 * Real.exp (-(2 * ω * (t - t₀))) :=
          (hlow _ (hmem_all t ht)).trans
            (hVt.trans (by gcongr; exact hup _ (hmem_all t₀ le_rfl)))
        have h2 : ‖z t - zStar‖ ^ 2 ≤
            (a₂ / a₁) * ‖z t₀ - zStar‖ ^ 2 * Real.exp (-(2 * ω * (t - t₀))) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha₁]; linarith
        have hsq_exp : (Real.exp (-ω * (t - t₀))) ^ 2 = Real.exp (-(2 * ω * (t - t₀))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        exact h2.trans_eq (by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos ha₂ ha₁).le, hsq_exp]; ring)
      · have hstay_b := sublevel_invariant_local
          (hV_cont.mono (fun _ hsr ↦ htstar.1.le.trans hsr))
          (fun s hs ↦ hV_deriv s (htstar.1.le.trans hs)) (show V (z tstar) ≤ b by linarith)
          (fun s hs hge ↦ (hV_dec s (htstar.1.le.trans hs) hge).trans
            (by nlinarith [hb_pos, hω_pos, show b ≤ V (z s) from hge]))
        intro t ht
        have ht_ge : tstar ≤ t := by linarith
        exact hnorm_of_le_b t (htstar.1.le.trans ht_ge) (hstay_b t ht_ge)

/-- Equilibrium perturbation bound for `x*(D)` relative to `x*(Ω)` deduced from a Lyapunov
certificate `(V, V')` of `aggSystemRHS Ω` at `zEq = (x*(D), 0)` (`0 ≤ δ`, `μ ∈ (0, 1]`). -/
theorem norm_aggUniqueNE_sub_le_of_perturbed_lyapunov {ς : Fin N → ℝ} {κ c₁ c₂ c₃ : ℝ}
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N)
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    {β₁ β₂ a₁ a₂ a₃ a₄ μ δ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hδ : 0 ≤ δ)
    {V : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) → ℝ}
    {V' : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →
      (WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →L[ℝ] ℝ)}
    (hlow :
      a₁ * ‖WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) -
        WithLp.toLp 2 (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))))‖ ^ 2 ≤
      V (WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv, 0)))
    (hup :
      V (WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv,
        (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))))) ≤
      a₂ * ‖WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) -
        WithLp.toLp 2 (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))))‖ ^ 2)
    (hdec :
      V' (WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))))
        (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
          f q A β₁ β₂ (WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv, 0))) ≤
      -a₃ * ‖WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) -
        WithLp.toLp 2 (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))))‖ ^ 2)
    (hgrad :
      ‖V' (WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))))‖ ≤
      a₄ * ‖WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) -
        WithLp.toLp 2 (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv,
          (0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))))‖)
    (he :
      ‖aggPerturbationTerm D Ω hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
          h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂
          (WithLp.toLp 2 (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv, 0))‖ ≤ δ) :
    let xΩ := aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    let xD := aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv
    ‖xD - xΩ‖ ≤ (a₄ / a₃) * δ ∧ ‖xD - xΩ‖ ≤ (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ := by
  intro xΩ xD
  set zStar : AggState N n M := WithLp.toLp 2 (xΩ, 0)
  set zEq : AggState N n M := WithLp.toLp 2 (xD, 0)
  have hGD0 : aggSystemRHS D hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv f q A β₁ β₂ zEq = 0 :=
    (aggSystemRHS_eq_zero_iff h hN hD_sub hD_ne hD_comp hD_conv hβ₁ hβ₂ (by simp)).mpr ⟨rfl, rfl⟩
  have heq : aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ zEq +
      aggPerturbationTerm D Ω hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
        h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ zEq = 0 := by
    rw [aggPerturbationTerm_def, add_sub_cancel, hGD0]
  have hnorm_eq : ‖zEq - zStar‖ = ‖xD - xΩ‖ := by
    have hsq : ‖zEq - zStar‖ ^ 2 = ‖xD - xΩ‖ ^ 2 := by
      simpa [zEq, zStar, WithLp.sub_fst, WithLp.sub_snd] using
        WithLp.prod_norm_sq_eq_of_L2 (zEq - zStar)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  simpa only [hnorm_eq] using ODE.norm_sub_le_of_perturbed_equilibrium ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hδ
    hlow hup hdec hgrad he heq

/-- Counterexample to the open-ball compactness and boundary-initial-condition phrasing in Lemma
`\label{l7}` (`eps_NE.tex:1485-1522`): for a concrete 2-player game satisfying Standing Assumption 1
with `z*(Ω) = 0` and `r = 1 / 2`, neither `{z | z.fst ∈ piLpStrategySet Ω ∧ ‖z - z*(Ω)‖ < r}`
nor `aggInvariantSet Ω ∩ Metric.ball z*(Ω) r` is compact, and a Lyapunov function `V_open`
satisfying `(\ref{e22})` with `a₁ = a₂ = 1 / 2`, `a₃ = 1 / 2`, `a₄ = 1` on
`aggInvariantSet Ω ∩ Metric.ball z*(Ω) r` fails both membership `z₀ ∈ Metric.ball z*(Ω) r` and the
lower bound `a₁ * ‖z₀ - z*(Ω)‖ ^ 2 ≤ V_open z₀` at a boundary state `z₀ ∈ aggInvariantSet Ω`
satisfying `‖z₀ - z*(Ω)‖ ≤ Real.sqrt (a₁ / a₂) * r`. -/
theorem counterexample_lemma_l7_open_ball :
    let E := EuclideanSpace ℝ (Fin 1)
    let r : ℝ := 1 / 2
    let a₁ : ℝ := 1 / 2
    let a₂ : ℝ := 1 / 2
    let a₃ : ℝ := 1 / 2
    let a₄ : ℝ := 1
    ∃ (Ω : Fin 2 → Set E) (f : Fin 2 → E → E → ℝ) (q : Fin 2 → E → E)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (h : IsAggGameAssumption Ω f q A (fun _ ↦ 1) 1 1 1 1)
      (V_open : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) → ℝ)
      (V' : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) →
        (WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) →L[ℝ] ℝ)),
      let zStar : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) :=
        WithLp.toLp 2 (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)
      ¬ IsCompact {z : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) |
        z.fst ∈ GameTheory.piLpStrategySet Ω ∧ ‖z - zStar‖ < r} ∧
      ¬ IsCompact (aggInvariantSet Ω ∩ Metric.ball zStar r) ∧
      (∀ w ∈ aggInvariantSet Ω ∩ Metric.ball zStar r,
        HasFDerivWithinAt V_open (V' w) (aggInvariantSet Ω) w ∧
        a₁ * ‖w - zStar‖ ^ 2 ≤ V_open w ∧
        V_open w ≤ a₂ * ‖w - zStar‖ ^ 2 ∧
        V' w (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
          f q A 1 1 w) ≤ -a₃ * ‖w - zStar‖ ^ 2 ∧
        ‖V' w‖ ≤ a₄ * ‖w - zStar‖) ∧
      ∃ z₀ ∈ aggInvariantSet Ω,
        ‖z₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r ∧
        z₀ ∉ Metric.ball zStar r ∧
        V_open z₀ < a₁ * ‖z₀ - zStar‖ ^ 2 := by
  intro E r a₁ a₂ a₃ a₄
  classical
  let Ω : Fin 2 → Set E := fun _ ↦ Metric.closedBall (0 : E) 1
  let f : Fin 2 → E → E → ℝ := fun _ y w ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - ⟪y, w⟫
  let q : Fin 2 → E → E := fun _ _ ↦ 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hQ0 : ∀ x, aggTerm q x = 0 := fun _ ↦ by simp [aggTerm_def, q]
  have hf_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (Function.uncurry (f i)) := fun _ ↦
    (contDiff_const.mul ((ContinuousLinearMap.fst ℝ E E).contDiff.norm_sq ℝ)).sub
      ((ContinuousLinearMap.fst ℝ E E).contDiff.inner ℝ (ContinuousLinearMap.snd ℝ E E).contDiff)
  have hgrad_f : ∀ (i : Fin 2) (y w : E), gradient (fun u ↦ f i u w) y = y - w := fun _ y w ↦ by
    have h1 : HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ y) y :=
      ((hasFDerivAt_id y).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp)
    have h2 : HasFDerivAt (fun u : E ↦ ⟪u, w⟫) (innerSL ℝ w) y :=
      (innerSL ℝ w).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ (real_inner_comm u w).symm)
    exact (hasGradientAt_iff_hasFDerivAt.mpr ((h1.sub h2).congr_fderiv (by ext v; simp))).gradient
  have hU_eq : ∀ x ζ, aggExtendedMap f q x ζ = x - ζ := fun x ζ ↦ by
    refine PiLp.ext fun i ↦ ?_
    have hqi : fderiv ℝ (q i) (x i) = 0 := by simp [q]
    rw [PiLp.sub_apply, aggExtendedMap_apply, aggExtendedMapCoord_def, hqi]
    simpa using hgrad_f i (x.ofLp i) (ζ.ofLp i)
  have hF_eq : ∀ x, aggPseudoGrad f q x = x := fun x ↦ by
    rw [← aggExtendedMap_aggConsensusVec (fun i ↦ (hf_c1 i).differentiable one_ne_zero _)
      (fun _ ↦ contDiff_const.differentiable one_ne_zero _), hU_eq, hQ0]
    ext i k; simp [aggConsensusVec_apply]
  let h : IsAggGameAssumption Ω f q A (fun _ ↦ 1) 1 1 1 1 :=
    { hΩ_ne := fun _ ↦ ⟨0, by simp [Ω]⟩, hΩ_comp := fun _ ↦ isCompact_closedBall _ _
      hΩ_conv := fun _ ↦ convex_closedBall _ _, hf_c1 := hf_c1, hq_c1 := fun _ ↦ contDiff_const
      hκ_pos := one_pos, hc₁_pos := one_pos, hc₂_pos := one_pos, hc₃_pos := one_pos
      hF_strong := fun x _ y _ ↦ by rw [hF_eq, hF_eq, real_inner_self_eq_norm_sq, one_mul]
      hU_lip_x := fun ζ x₁ _ x₂ _ ↦ by rw [hU_eq, hU_eq, sub_sub_sub_cancel_right, one_mul]
      hU_lip_ζ := fun x _ ζ₁ ζ₂ ↦ by
        rw [hU_eq, hU_eq, show (x - ζ₁) - (x - ζ₂) = -(ζ₁ - ζ₂) by abel, norm_neg, one_mul]
      hq_lip := fun _ _ _ _ _ ↦ by simp [q]
      hJ_lip := fun i ↦ ⟨zero_le_one, fun x hx y hy ↦ by
        have hxi : ‖x i‖ ≤ 1 := by simpa [Ω] using hx i
        have hyi : ‖y i‖ ≤ 1 := by simpa [Ω] using hy i
        simp only [aggPayoff_def, f, hQ0, inner_zero_right, sub_zero, one_mul]
        rw [show (1 / 2 : ℝ) * ‖x i‖ ^ 2 - (1 / 2 : ℝ) * ‖y i‖ ^ 2 =
          (1 / 2 : ℝ) * (‖x i‖ + ‖y i‖) * (‖x i‖ - ‖y i‖) by ring, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc (1 / 2 : ℝ) * |‖x i‖ + ‖y i‖| * |‖x i‖ - ‖y i‖|
            ≤ (1 / 2 : ℝ) * 2 * ‖x i - y i‖ := by
              gcongr
              · rw [abs_of_nonneg (by positivity)]; linarith
              · exact abs_norm_sub_norm_le _ _
          _ = ‖x i - y i‖ := by ring
          _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i⟩
      hA_nn := by
        rw [Matrix.isNonnegWeightMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [A]
      hA_bal := by
        rw [Matrix.isWeightBalanced_iff]; intro i; fin_cases i <;>
          simp [Matrix.outWeight_def, Matrix.inWeight_def, A]
      hA_conn := by
        rw [Matrix.isStronglyConnected_iff]; intro i j; fin_cases i <;> fin_cases j
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (by simp [Matrix.supportDigraph_adj, A])
        · exact Relation.ReflTransGen.single (by simp [Matrix.supportDigraph_adj, A])
        · exact Relation.ReflTransGen.refl }
  have hNE0 : aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv = 0 := by
    symm; refine aggUniqueNE_eq h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv ?_
    rw [isAggNashEquilibrium_iff_vi h (fun _ ↦ subset_rfl) h.hΩ_conv,
      GameTheory.isVariationalInequalitySol_iff]
    exact ⟨fun _ ↦ by simp [Ω], fun _ _ ↦ by rw [hF_eq]; simp⟩
  let zStar : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) :=
    WithLp.toLp 2 (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)
  have hzStar0 : zStar = 0 := by dsimp [zStar]; rw [hNE0]; exact WithLp.ofLp_injective 2 rfl
  let V_open : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) → ℝ :=
    fun z ↦ if z ∈ Metric.ball zStar r then ODE.weightedQuadLyapunov 1 zStar z else 0
  let V' : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) →
      (WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) →L[ℝ] ℝ) :=
    ODE.weightedQuadLyapunovFDeriv 1 zStar
  let dirσ : PiLp 2 (fun _ : Fin 2 ↦ E) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![(1 : ℝ) / Real.sqrt 2], WithLp.toLp 2 ![-(1 / Real.sqrt 2)]]
  have hdirσ_norm : ‖dirσ‖ = 1 := by
    have hsq : ‖dirσ‖ ^ 2 = 1 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [E, Fin.isValue, dirσ, Matrix.cons_val_zero, Matrix.cons_val_one,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      field_simp [hs2]
      linarith [hs2]
    nlinarith [norm_nonneg dirσ]
  have hdirσ_sum : ∑ i : Fin 2, dirσ i = 0 := by
    rw [Fin.sum_univ_two]; ext k; simp [E, dirσ]
  let dir : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) :=
    WithLp.toLp 2 (0, dirσ)
  have hdir_norm : ‖dir‖ = 1 := by
    have hsq : ‖dir‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; dsimp [dir]; simp [hdirσ_norm]
    nlinarith [norm_nonneg dir]
  let seq : ℕ → WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ E) × PiLp 2 (fun _ : Fin 2 ↦ E)) :=
    fun k ↦ (r * (1 - 1 / ((k : ℝ) + 2))) • dir
  have hseq_tend : Tendsto seq atTop (𝓝 (r • dir)) := by
    have h1 : Tendsto (fun k : ℕ ↦ r * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (r * (1 - 0))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by simp [Function.comp_apply, Nat.cast_add]; ring
    simpa only [sub_zero, mul_one] using h1.smul tendsto_const_nhds
  have hseq_mem : ∀ k : ℕ, seq k ∈ aggInvariantSet Ω ∩ Metric.ball zStar r := fun k ↦ by
    have h0_mem : (0 : PiLp 2 (fun _ : Fin 2 ↦ E)) ∈ GameTheory.piLpStrategySet Ω :=
      fun _ ↦ by simp [Ω]
    have hcoeff_nn : 0 ≤ r * (1 - 1 / ((k : ℝ) + 2)) := by
      have hk : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hk)
    have hcoeff_lt : r * (1 - 1 / ((k : ℝ) + 2)) < r := by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      dsimp [r]; linarith
    refine ⟨mem_aggInvariantSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa [seq, dir] using h0_mem
    · simp only [seq, dir, WithLp.smul_snd, WithLp.toLp_snd, PiLp.smul_apply]
      rw [← Finset.smul_sum, hdirσ_sum, smul_zero]
    · rw [Metric.mem_ball, hzStar0, dist_zero_right, norm_smul, hdir_norm, mul_one,
        Real.norm_of_nonneg hcoeff_nn]
      exact hcoeff_lt
  have hlim_not : r • dir ∉ Metric.ball zStar r := by
    rw [Metric.mem_ball, hzStar0, dist_zero_right, norm_smul, hdir_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    exact lt_irrefl _
  refine ⟨Ω, f, q, A, h, V_open, V', ?_, ?_, ?_, r • dir, ?_, ?_, ?_, ?_⟩
  · intro hcomp
    have hmem := hcomp.isClosed.mem_of_tendsto hseq_tend (Eventually.of_forall fun k ↦
      ⟨(mem_aggInvariantSet_iff.mp (hseq_mem k).1).1, by
        simpa [Metric.mem_ball, dist_eq_norm] using (hseq_mem k).2⟩)
    exact hlim_not (by simpa [Metric.mem_ball, dist_eq_norm] using hmem.2)
  · intro hcomp
    exact hlim_not (hcomp.isClosed.mem_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)).2
  · rintro w ⟨hw_inv, hw_ball⟩
    have hVf : HasFDerivWithinAt V_open (V' w) (aggInvariantSet Ω) w :=
      ((ODE.hasFDerivAt_weightedQuadLyapunov 1 zStar w).congr_of_eventuallyEq
        (Eventually.mono (Metric.isOpen_ball.mem_nhds hw_ball) fun u hu ↦
          ite_eq_left_iff.mpr fun hnot ↦ (hnot hu).elim)).hasFDerivWithinAt
    obtain ⟨hlow, hup, hgrad⟩ := ODE.weightedQuadLyapunov_bounds one_pos zStar w
    have hdec : V' w (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
        f q A 1 1 w) ≤ -a₃ * ‖w - zStar‖ ^ 2 := by
      rw [mem_aggInvariantSet_iff] at hw_inv
      have h0_mem : (0 : PiLp 2 (fun _ : Fin 2 ↦ E)) ∈ GameTheory.piLpStrategySet Ω :=
        fun _ ↦ by simp [Ω]
      let p := GameTheory.hilbertProjection (GameTheory.piLpStrategySet Ω)
        (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
        (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (h.hΩ_comp i).isComplete)
        (GameTheory.convex_piLpStrategySet h.hΩ_conv)
      have hpw_norm : ‖p w.snd‖ ≤ ‖w.snd‖ := by
        have h1 := GameTheory.norm_sub_hilbertProjection_sq_add_le
          (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
          (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (h.hΩ_comp i).isComplete)
          (GameTheory.convex_piLpStrategySet h.hΩ_conv) w.snd h0_mem
        have hsq : ‖p w.snd‖ ^ 2 ≤ ‖w.snd‖ ^ 2 := by
          simpa [zero_sub, norm_neg, sub_zero] using
            (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h1)
        nlinarith [norm_nonneg (p w.snd), norm_nonneg w.snd]
      have hfst : (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
          f q A 1 1 w).fst = p w.snd - w.fst := by
        rw [aggSystemRHS_fst, aggStepX_def, hU_eq, hQ0]
        have h0v : aggConsensusVec (N := 2) (0 : E) = 0 := by ext i k; simp [aggConsensusVec_apply]
        rw [h0v, zero_add, one_smul, show w.fst - (w.fst - w.snd) = w.snd by abel]
      have hlap : aggOutLaplacianAction A w.snd = (2 : ℝ) • w.snd := by
        ext i k
        have hsum1 : w.snd 0 + w.snd 1 = 0 := by simpa [Fin.sum_univ_two] using hw_inv.2
        have hsum_k : (w.snd 0) k + (w.snd 1) k = 0 := by
          simpa [PiLp.add_apply] using congrArg (fun v : E ↦ v k) hsum1
        fin_cases i
        · simp [aggOutLaplacianAction_apply, Matrix.outLaplacian_apply, Matrix.outWeight_def, A]
          linarith
        · simp [aggOutLaplacianAction_apply, Matrix.outLaplacian_apply, Matrix.outWeight_def, A]
          linarith
      have hsnd : (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
          f q A 1 1 w).snd = -((2 : ℝ) • w.snd) := by
        rw [aggSystemRHS_snd, hlap]
        have hzero : aggConsensusFDerivDiff q w.fst
            (aggStepX Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q 1
              w.fst (aggConsensusVec (aggTerm q w.fst) + w.snd)) = 0 := by
          have hqi : ∀ i u, fderiv ℝ (q i) u = 0 := fun _ _ ↦ by simp [q]
          ext i k; simp [aggConsensusFDerivDiff_apply, hqi]
        rw [hzero, add_zero, neg_one_smul]
      have hcs : ⟪w.fst, p w.snd⟫ ≤ ‖w.fst‖ * ‖w.snd‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hpw_norm (norm_nonneg _))
      have hVval : V' w (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
          f q A 1 1 w) = ⟪w.fst, p w.snd⟫ - ‖w.fst‖ ^ 2 - 2 * ‖w.snd‖ ^ 2 := by
        dsimp [V']
        rw [ODE.weightedQuadLyapunovFDeriv_apply, hzStar0, WithLp.zero_fst, WithLp.zero_snd,
          sub_zero, sub_zero, hfst, hsnd, one_mul, inner_sub_right, real_inner_self_eq_norm_sq,
          inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      have hnorm_sq : ‖w - zStar‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 := by
        simpa [hzStar0] using WithLp.prod_norm_sq_eq_of_L2 w
      rw [hVval, hnorm_sq]
      dsimp [a₃]
      nlinarith [sq_nonneg (‖w.fst‖ - ‖w.snd‖)]
    have hV_eq : V_open w = ODE.weightedQuadLyapunov 1 zStar w :=
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hw_ball).elim
    exact ⟨hVf, by rw [hV_eq]; simpa [a₁] using hlow, by rw [hV_eq]; simpa [a₂] using hup, hdec,
      by simpa [a₄] using hgrad⟩
  · refine mem_aggInvariantSet_iff.mpr ⟨fun _ ↦ by simp [dir, Ω], ?_⟩
    simp [dir, WithLp.smul_snd, PiLp.smul_apply, ← Finset.smul_sum, hdirσ_sum]
  · change ‖r • dir - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r
    rw [hzStar0, sub_zero, norm_smul, hdir_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    norm_num [a₁, a₂, r]
  · exact hlim_not
  · change V_open (r • dir) < a₁ * ‖r • dir - zStar‖ ^ 2
    have hV0 : V_open (r • dir) = 0 := ite_eq_right_iff.mpr fun hmem ↦ (hlim_not hmem).elim
    rw [hV0, hzStar0, sub_zero, norm_smul, hdir_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    norm_num [a₁, r]

end PerturbedSystemUltimateBound

/-! ### 2. Approximation Accuracy via Perturbed Dynamics -/

section TheoremTwo

variable {N n M : ℕ} {Ω D : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ} {ς : Fin N → ℝ} {κ c₁ c₂ c₃ : ℝ}

/-- Per-player unilateral payoff regret bound for `x*(D)` on `Ω` derived from any Lyapunov
certificate `(V, V')` on `aggInvariantSet Ω` and `Convex.HasOuterBallSupport (ν i) (Ω i)`. -/
theorem approxGameNE_regret_le_of_lyapunov
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N)
    {ν h_dist : Fin N → ℝ} (hobs : ∀ i, Convex.HasOuterBallSupport (ν i) (Ω i))
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    (hH : ∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i)
    (hh_nn : ∀ i, 0 ≤ h_dist i) (hνh : ∀ i, ν i * h_dist i ≤ 2)
    {β₁ β₂ a₁ a₂ a₃ a₄ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    {V : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) → ℝ}
    {V' : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →
      (WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →L[ℝ] ℝ)}
    (hlow : ∀ z ∈ aggInvariantSet Ω,
      a₁ * ‖z - WithLp.toLp 2
        (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ^ 2 ≤ V z)
    (hup : ∀ z ∈ aggInvariantSet Ω,
      V z ≤ a₂ * ‖z - WithLp.toLp 2
        (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ^ 2)
    (hdec : ∀ z ∈ aggInvariantSet Ω,
      V' z (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
          f q A β₁ β₂ z) ≤
        -a₃ * ‖z - WithLp.toLp 2
          (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ^ 2)
    (hgrad : ∀ z ∈ aggInvariantSet Ω,
      ‖V' z‖ ≤ a₄ * ‖z - WithLp.toLp 2
        (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖)
    (i : Fin N) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω i) :
    let xD := aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv
    aggPayoff f q i xD ≤ aggPayoff f q i (piLpUpdate xD i y) +
      (2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (ς i / μ) * aggErrorBoundDelta c₃ ν h_dist := by
  intro xD
  have hxD_Ω : xD ∈ GameTheory.piLpStrategySet Ω := fun j ↦
    hD_sub j ((aggUniqueNE_isVI h hD_sub hD_ne hD_comp hD_conv).mem j)
  let zEq : AggState N n M := WithLp.toLp 2 (xD, 0)
  have hzEq_inv : zEq ∈ aggInvariantSet Ω := mem_aggInvariantSet_iff.mpr ⟨hxD_Ω, by simp [zEq]⟩
  have he_bd := norm_aggPerturbationTerm_le_aggErrorBoundDelta h hobs hD_sub hD_ne hD_comp hD_conv
    hH hh_nn hνh β₁ β₂ (z := zEq) hxD_Ω
  have hδ_nn : 0 ≤ aggErrorBoundDelta c₃ ν h_dist := (norm_nonneg _).trans he_bd
  have hdist_ne := (norm_aggUniqueNE_sub_le_of_perturbed_lyapunov h hN hD_sub hD_ne hD_comp hD_conv
    hβ₁ hβ₂ ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hδ_nn (hlow zEq hzEq_inv) (hup zEq hzEq_inv)
    (hdec zEq hzEq_inv) (hgrad zEq hzEq_inv) he_bd).2
  have hreg := aggPayoff_regret_le_of_isAggGameAssumption h hxD_Ω i hy
  have hmul := mul_le_mul_of_nonneg_left hdist_ne (mul_nonneg zero_le_two (h.hJ_lip i).1)
  have hrew : 2 * ς i * ((a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * aggErrorBoundDelta c₃ ν h_dist) =
      (2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (ς i / μ) * aggErrorBoundDelta c₃ ν h_dist := by
    field_simp [ha₃.ne', hμ₀.ne']
  linarith

/-- Monotone-tolerance `ε`-Nash equilibrium theorem via perturbed Lyapunov stability: `x*(D)` is an
`ε`-Nash equilibrium of the game on `Ω` whenever `ε` dominates every player's
`(2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (ς i / μ) * aggErrorBoundDelta c₃ ν h_dist` bound. -/
theorem approxGameNE_isAggEpsNashEquilibrium_of_lyapunov_le
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N)
    {ν h_dist : Fin N → ℝ} (hobs : ∀ i, Convex.HasOuterBallSupport (ν i) (Ω i))
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    (hH : ∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i)
    (hh_nn : ∀ i, 0 ≤ h_dist i) (hνh : ∀ i, ν i * h_dist i ≤ 2)
    {β₁ β₂ a₁ a₂ a₃ a₄ μ ε : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    {V : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) → ℝ}
    {V' : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →
      (WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →L[ℝ] ℝ)}
    (hlow : ∀ z ∈ aggInvariantSet Ω,
      a₁ * ‖z - WithLp.toLp 2
        (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ^ 2 ≤ V z)
    (hup : ∀ z ∈ aggInvariantSet Ω,
      V z ≤ a₂ * ‖z - WithLp.toLp 2
        (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ^ 2)
    (hdec : ∀ z ∈ aggInvariantSet Ω,
      V' z (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
          f q A β₁ β₂ z) ≤
        -a₃ * ‖z - WithLp.toLp 2
          (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ^ 2)
    (hgrad : ∀ z ∈ aggInvariantSet Ω,
      ‖V' z‖ ≤ a₄ * ‖z - WithLp.toLp 2
        (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖)
    (hε : ∀ i, (2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (ς i / μ) *
      aggErrorBoundDelta c₃ ν h_dist ≤ ε) :
    IsAggEpsNashEquilibrium Ω f q ε (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv) := by
  have hxD_Ω : aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv ∈ GameTheory.piLpStrategySet Ω :=
    fun j ↦ hD_sub j ((aggUniqueNE_isVI h hD_sub hD_ne hD_comp hD_conv).mem j)
  refine isAggEpsNashEquilibrium_iff.mpr ⟨hxD_Ω, fun i y hy ↦ ?_⟩
  have hreg := approxGameNE_regret_le_of_lyapunov h hN hobs hD_sub hD_ne hD_comp hD_conv hH hh_nn
    hνh hβ₁ hβ₂ ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hlow hup hdec hgrad i hy
  linarith [hε i]

/-- Global `ε`-Nash equilibrium bound via perturbed Lyapunov stability with
`Lmax = sup_i (Real.toNNReal (ς i))`. -/
theorem approxGameNE_isAggEpsNashEquilibrium_of_lyapunov
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N)
    {ν h_dist : Fin N → ℝ} (hobs : ∀ i, Convex.HasOuterBallSupport (ν i) (Ω i))
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    (hH : ∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i)
    (hh_nn : ∀ i, 0 ≤ h_dist i) (hνh : ∀ i, ν i * h_dist i ≤ 2)
    {β₁ β₂ a₁ a₂ a₃ a₄ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    {V : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) → ℝ}
    {V' : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →
      (WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) →L[ℝ] ℝ)}
    (hlow : ∀ z ∈ aggInvariantSet Ω,
      a₁ * ‖z - WithLp.toLp 2
        (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ^ 2 ≤ V z)
    (hup : ∀ z ∈ aggInvariantSet Ω,
      V z ≤ a₂ * ‖z - WithLp.toLp 2
        (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ^ 2)
    (hdec : ∀ z ∈ aggInvariantSet Ω,
      V' z (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
          f q A β₁ β₂ z) ≤
        -a₃ * ‖z - WithLp.toLp 2
          (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ^ 2)
    (hgrad : ∀ z ∈ aggInvariantSet Ω,
      ‖V' z‖ ≤ a₄ * ‖z - WithLp.toLp 2
        (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖) :
    let Lmax : ℝ := (Finset.univ.sup (fun i : Fin N ↦ Real.toNNReal (ς i)) : ℝ≥0)
    IsAggEpsNashEquilibrium Ω f q
      ((2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (Lmax / μ) * aggErrorBoundDelta c₃ ν h_dist)
      (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv) := by
  intro Lmax
  have hδ_nn : 0 ≤ aggErrorBoundDelta c₃ ν h_dist := by
    rw [aggErrorBoundDelta_def]; exact mul_nonneg (add_nonneg zero_le_one h.hc₃_pos.le)
      (Real.sqrt_nonneg _)
  refine approxGameNE_isAggEpsNashEquilibrium_of_lyapunov_le h hN hobs hD_sub hD_ne hD_comp hD_conv
    hH hh_nn hνh hβ₁ hβ₂ ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hlow hup hdec hgrad fun i ↦ ?_
  have hcoe : ς i ≤ Lmax := by
    have hc : (Real.toNNReal (ς i) : ℝ) ≤ Lmax := NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun j : Fin N ↦ Real.toNNReal (ς j)) (Finset.mem_univ i))
    rwa [Real.coe_toNNReal (ς i) (h.hJ_lip i).1] at hc
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcoe hμ₀.le) (by positivity)) hδ_nn

/-- Unconditional end-to-end perturbed-Lyapunov `ε`-Nash accuracy theorem with zero external
Lyapunov binder: under `IsAggGameAssumption`, `Convex.HasOuterBallSupport (ν i) (Ω i)`, and valid
algorithm gains `(β₁, β₂)`, `ODE.weightedQuadLyapunov` provides explicit constants
`θ, a₁, a₂, a₃, a₄ > 0` certifying both the per-player regret bound and `IsAggEpsNashEquilibrium`
for `x*(D)` on `Ω`. -/
theorem approxGameNE_isAggEpsNashEquilibrium_of_hasOuterBallSupport
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N)
    {ν h_dist : Fin N → ℝ} (hobs : ∀ i, Convex.HasOuterBallSupport (ν i) (Ω i))
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    (hH : ∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i)
    (hh_nn : ∀ i, 0 ≤ h_dist i) (hνh : ∀ i, ν i * h_dist i ≤ 2)
    {β₁ β₂ μ : ℝ} (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < 2 * κ / (c₁ + c₂ * c₃) ^ 2)
    (hβ₂_pos : 0 < β₂)
    (hgain : 2 ≤ N → AggGainCondition κ c₁ c₂ c₃ A.outLaplacianSymGap β₁ β₂)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    let xΩ := aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    let zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
        PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) := WithLp.toLp 2 (xΩ, 0)
    let xD := aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv
    let Lmax : ℝ := (Finset.univ.sup (fun i : Fin N ↦ Real.toNNReal (ς i)) : ℝ≥0)
    ∃ (θ a₁ a₂ a₃ a₄ : ℝ), 0 < θ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
      (∀ z, a₁ * ‖z - zStar‖ ^ 2 ≤ ODE.weightedQuadLyapunov θ zStar z) ∧
      (∀ z, ODE.weightedQuadLyapunov θ zStar z ≤ a₂ * ‖z - zStar‖ ^ 2) ∧
      (∀ z ∈ aggInvariantSet Ω,
        ODE.weightedQuadLyapunovFDeriv θ zStar z
          (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z) ≤
            -a₃ * ‖z - zStar‖ ^ 2) ∧
      (∀ z, ‖ODE.weightedQuadLyapunovFDeriv θ zStar z‖ ≤ a₄ * ‖z - zStar‖) ∧
      (∀ i, ∀ y ∈ Ω i,
        aggPayoff f q i xD ≤ aggPayoff f q i (piLpUpdate xD i y) +
          (2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (ς i / μ) * aggErrorBoundDelta c₃ ν h_dist) ∧
      IsAggEpsNashEquilibrium Ω f q
        ((2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (Lmax / μ) * aggErrorBoundDelta c₃ ν h_dist) xD := by
  intro xΩ zStar xD Lmax
  obtain ⟨θ, a₁, a₂, a₃, a₄, hθ, ha₁, ha₂, ha₃, ha₄, _, _, hlow, hup, hdec, hgrad⟩ :=
    aggSystem_weightedQuadLyapunov_certificate h hN (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp
      h.hΩ_conv hβ₁_pos hβ₁_lt hβ₂_pos hgain
  refine ⟨θ, a₁, a₂, a₃, a₄, hθ, ha₁, ha₂, ha₃, ha₄, hlow, hup, hdec, hgrad, fun i y hy ↦ ?_, ?_⟩
  · exact approxGameNE_regret_le_of_lyapunov h hN hobs hD_sub hD_ne hD_comp hD_conv hH hh_nn hνh
      hβ₁_pos hβ₂_pos ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁.le (fun z _ ↦ hlow z) (fun z _ ↦ hup z) hdec
      (fun z _ ↦ hgrad z) i hy
  · exact approxGameNE_isAggEpsNashEquilibrium_of_lyapunov h hN hobs hD_sub hD_ne hD_comp hD_conv
      hH hh_nn hνh hβ₁_pos hβ₂_pos ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁.le (fun z _ ↦ hlow z)
      (fun z _ ↦ hup z) hdec (fun z _ ↦ hgrad z)

/-- Gain-free, exact-Hausdorff specialization of
`approxGameNE_isAggEpsNashEquilibrium_of_hasOuterBallSupport` in dimension `1 ≤ n`, synthesizing
valid distributed gains `(β₁, β₂)` satisfying `(\ref{12})` and weighted quadratic Lyapunov
parameters `(θ, a₁, a₂, a₃, a₄)` satisfying `(\ref{e22})` on `aggInvariantSet Ω`. -/
theorem approxGameNE_epsNE_of_hasOuterBallSupport_hausdorffDist
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N) (hn : 1 ≤ n)
    {ν : Fin N → ℝ} (hobs : ∀ i, Convex.HasOuterBallSupport (ν i) (Ω i))
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    let xΩ := aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    let zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
        PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) := WithLp.toLp 2 (xΩ, 0)
    let xD := aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv
    let h_dist : Fin N → ℝ := fun i ↦ Metric.hausdorffDist (D i) (Ω i)
    let Lmax : ℝ := (Finset.univ.sup (fun i : Fin N ↦ Real.toNNReal (ς i)) : ℝ≥0)
    ∃ (β₁ β₂ θ a₁ a₂ a₃ a₄ : ℝ),
      0 < β₁ ∧ β₁ < 2 * κ / (c₁ + c₂ * c₃) ^ 2 ∧ 0 < β₂ ∧
      (2 ≤ N → AggGainCondition κ c₁ c₂ c₃ A.outLaplacianSymGap β₁ β₂) ∧
      0 < θ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
      (∀ z, a₁ * ‖z - zStar‖ ^ 2 ≤ ODE.weightedQuadLyapunov θ zStar z) ∧
      (∀ z, ODE.weightedQuadLyapunov θ zStar z ≤ a₂ * ‖z - zStar‖ ^ 2) ∧
      (∀ z ∈ aggInvariantSet Ω,
        ODE.weightedQuadLyapunovFDeriv θ zStar z
          (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z) ≤
            -a₃ * ‖z - zStar‖ ^ 2) ∧
      (∀ z, ‖ODE.weightedQuadLyapunovFDeriv θ zStar z‖ ≤ a₄ * ‖z - zStar‖) ∧
      (∀ i, ∀ y ∈ Ω i,
        aggPayoff f q i xD ≤ aggPayoff f q i (piLpUpdate xD i y) +
          (2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (ς i / μ) * aggErrorBoundDelta c₃ ν h_dist) ∧
      IsAggEpsNashEquilibrium Ω f q
        ((2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (Lmax / μ) * aggErrorBoundDelta c₃ ν h_dist) xD := by
  intro xΩ zStar xD h_dist Lmax
  have hνh : ∀ i, ν i * h_dist i ≤ 2 := fun i ↦
    mul_hausdorffDist_le_two_of_hasOuterBallSupport hn (hobs i) (h.hΩ_ne i) (h.hΩ_comp i)
      (hD_sub i) (hD_ne i)
  have hgains : ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < 2 * κ / (c₁ + c₂ * c₃) ^ 2 ∧ 0 < β₂ ∧
      (2 ≤ N → AggGainCondition κ c₁ c₂ c₃ A.outLaplacianSymGap β₁ β₂) := by
    rcases Nat.lt_or_ge N 2 with hlt2 | hN2
    · have hc_pos : 0 < c₁ + c₂ * c₃ := add_pos h.hc₁_pos (mul_pos h.hc₂_pos h.hc₃_pos)
      refine ⟨κ / (c₁ + c₂ * c₃) ^ 2, 1, div_pos h.hκ_pos (sq_pos_of_pos hc_pos),
        div_lt_div_of_pos_right (by linarith [h.hκ_pos]) (sq_pos_of_pos hc_pos), one_pos,
        fun h2 ↦ absurd h2 (not_le_of_gt hlt2)⟩
    · have hlam : 0 < A.outLaplacianSymGap :=
        Matrix.outLaplacianSymGap_pos_of_isStronglyConnected (by simpa using hN2)
          h.hA_nn.apply_nonneg h.hA_bal h.hA_conn
      obtain ⟨β₁, β₂, hg⟩ := exists_aggGainCondition h.hκ_pos h.hc₁_pos h.hc₂_pos h.hc₃_pos hlam
      rcases aggGainCondition_iff.mp hg with ⟨hb1, hb1_lt, hb2, _⟩
      exact ⟨β₁, β₂, hb1, hb1_lt, hb2, fun _ ↦ hg⟩
  obtain ⟨β₁, β₂, hβ₁_pos, hβ₁_lt, hβ₂_pos, hgain⟩ := hgains
  obtain ⟨θ, a₁, a₂, a₃, a₄, hθ, ha₁, ha₂, ha₃, ha₄, hlow, hup, hdec, hgrad, hreg, heps⟩ :=
    approxGameNE_isAggEpsNashEquilibrium_of_hasOuterBallSupport h hN hobs hD_sub hD_ne hD_comp
      hD_conv (fun _ ↦ le_rfl) (fun _ ↦ Metric.hausdorffDist_nonneg) hνh hβ₁_pos hβ₁_lt hβ₂_pos
      hgain hμ₀ hμ₁
  exact ⟨β₁, β₂, θ, a₁, a₂, a₃, a₄, hβ₁_pos, hβ₁_lt, hβ₂_pos, hgain, hθ, ha₁, ha₂, ha₃, ha₄,
    hlow, hup, hdec, hgrad, hreg, heps⟩

end TheoremTwo

end Papers.arxiv_2108_12142
