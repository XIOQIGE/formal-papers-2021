module

public import Papers.arxiv_2108_12142.Algorithm
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.MeanValue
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
# Section 4 (Part 2): Subsystem Dissipation, Lyapunov Certificate, Exponential Convergence, Flow

Formalizes the subsystem dissipation estimates, explicit smooth weighted quadratic Lyapunov
certificate, exponential convergence, and global ODE trajectory
existence for Algorithm 1 in Section 4 of `arXiv:2108.12142` (`eps_NE.tex`), inside
`namespace Papers.arxiv_2108_12142` under standard Lean axioms:

1. **Subsystem dissipation**: `subsystem_x_dissipation` and
   `subsystem_σ_dissipation` on `aggInvariantSet K`.
2. **Smooth weighted quadratic Lyapunov certificate**:
   `aggSystem_weightedQuadLyapunov_certificate` and
   `aggSystem_weightedQuadLyapunov_certificate_of_aggGainCondition`.
3. **Exponential convergence**: `aggSystem_exp_convergence` in
   $(\boldsymbol{x}, \boldsymbol{\sigma})$ coordinates and `aggAlgorithm_exp_convergence` in
   $(\boldsymbol{x}, \boldsymbol{\zeta})$ coordinates.
4. **Global forward trajectory existence**: `exists_global_traj_aggSystemRHS_of_fderiv_lipschitz`,
   `exists_global_traj_aggSystemRHS`, and `exists_global_traj_aggAlgorithmRHS` via
   `TauCeti.flowOfLipschitz`.

## Main declarations

- `subsystem_x_dissipation`, `subsystem_σ_dissipation`.
- `aggSystem_weightedQuadLyapunov_certificate`,
  `aggSystem_weightedQuadLyapunov_certificate_of_aggGainCondition`.
- `aggSystem_exp_convergence`, `aggAlgorithm_exp_convergence`.
- `exists_global_traj_aggSystemRHS_of_fderiv_lipschitz`, `exists_global_traj_aggSystemRHS`,
  `exists_global_traj_aggAlgorithmRHS`.

## Source correspondence

Anchored to `eps_NE.tex` (`arXiv:2108.12142`, Section 4):
- `\label{l11}`: `subsystem_x_dissipation`, `subsystem_σ_dissipation`, `aggSystem_exp_convergence`,
  `aggAlgorithm_exp_convergence`.
- `\label{e22}`: `aggSystem_weightedQuadLyapunov_certificate`,
  `aggSystem_weightedQuadLyapunov_certificate_of_aggGainCondition`.
- `\label{e10}`, `\label{e60}`:
  `exists_global_traj_aggSystemRHS_of_fderiv_lipschitz`, `exists_global_traj_aggSystemRHS`,
  `exists_global_traj_aggAlgorithmRHS`.

## Formalization Notes

- Equation `(\ref{e22})` (`arXiv:2108.12142`, Section 4) states the Lyapunov dissipation bound
  $\dot{V}_{\boldsymbol{\Omega}} \le
  -a_3 \|\boldsymbol{z} - \boldsymbol{z}^*(\boldsymbol{\Omega})\|^2$
  without restricting $\boldsymbol{\sigma}$ to the conserved zero-sum consensus-error subspace
  $\sum_{i=1}^N \sigma_i = 0$ (`aggInvariantSet`). As shown by
  `exists_nonzero_equilibrium_off_aggInvariantSet` in `Algorithm.lean`, strict dissipation holds
  specifically on `aggInvariantSet`.
-/

public section

namespace Papers.arxiv_2108_12142

open Filter Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### 0. File-Local Private Helpers -/

section PrivateHelpers

private lemma nsmul_inv_smul_cancel {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 0 < N) (v : E) : N • ((N : ℝ)⁻¹ • v) = v := by
  rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),
    one_smul]

private lemma continuousOn_sum_fin {ι E X : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Finset ι} {t : Set X} {g : ι → X → E}
    (hg : ∀ i ∈ s, ContinuousOn (g i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_aggConsensusVec_aggTerm {N n M : ℕ}
    {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
    (hq : ∀ i, Continuous (q i)) {x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun t ↦ aggConsensusVec (N := N) (aggTerm q (x t))) s := by
  have hQ : ContinuousOn (fun t ↦ aggTerm q (x t)) s := by
    have hsum : ContinuousOn (fun t ↦ ∑ i : Fin N, q i (x t i)) s :=
      continuousOn_sum_fin fun i _ ↦ (hq i).comp_continuousOn
        ((PiLp.continuous_apply 2 _ i).comp_continuousOn hx)
    exact (hsum.const_smul (N : ℝ)⁻¹).congr fun t _ ↦ aggTerm_def q (x t)
  have hpi : ContinuousOn (fun t (_ : Fin N) ↦ aggTerm q (x t)) s :=
    continuousOn_pi.mpr fun _ ↦ hQ
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))).symm.continuous.comp_continuousOn hpi).congr
    fun t _ ↦ aggConsensusVec_def (N := N) (aggTerm q (x t))

private lemma hasDerivWithinAt_piLp_iff {N : ℕ} {F : Fin N → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {x : ℝ → PiLp 2 F} {dx : PiLp 2 F} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x dx s t ↔ ∀ i, HasDerivWithinAt (fun u ↦ x u i) (dx i) s t := by
  refine ⟨fun h i ↦ (PiLp.proj 2 F i).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hp : HasDerivWithinAt (fun u i ↦ x u i) (fun i ↦ dx i) s t := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_pi']
    intro i; convert hasDerivWithinAt_iff_hasFDerivWithinAt.mp (h i); ext; simp
  convert (PiLp.continuousLinearEquiv 2 ℝ F).symm.hasFDerivAt.comp_hasDerivWithinAt t hp <;> rfl

private lemma norm_fst_le_withLp {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z.fst‖ ≤ ‖z‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 z
  nlinarith [sq_nonneg ‖z.snd‖, norm_nonneg z.fst, norm_nonneg z]

private lemma norm_snd_le_withLp {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z.snd‖ ≤ ‖z‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 z
  nlinarith [sq_nonneg ‖z.fst‖, norm_nonneg z.snd, norm_nonneg z]

private lemma norm_withLp_le_add {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 z
  nlinarith [norm_nonneg z, norm_nonneg z.fst, norm_nonneg z.snd]

private lemma norm_piLp_le_sum {N M : ℕ}
    (v : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) : ‖v‖ ≤ ∑ i : Fin N, ‖v i‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin N, ‖v i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  nlinarith [norm_nonneg v,
    Finset.sum_nonneg (s := Finset.univ) fun (i : Fin N) _ ↦ norm_nonneg (v i)]

private lemma norm_hilbertProjection_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} (hne : D.Nonempty) (hcomp : IsComplete D)
    (hconv : Convex ℝ D) (u v : E) :
    ‖GameTheory.hilbertProjection D hne hcomp hconv u -
      GameTheory.hilbertProjection D hne hcomp hconv v‖ ≤ ‖u - v‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    (GameTheory.lipschitzWith_one_hilbertProjection D hne hcomp hconv).dist_le_mul u v

private lemma mem_convex_of_hasDerivWithinAt_sub_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} (hne : D.Nonempty) (hcomp : IsComplete D)
    (hconv : Convex ℝ D) {x : ℝ → E} {t₀ : ℝ} (hx_cont : ContinuousOn x (Ici t₀))
    (hxd : ∀ t ≥ t₀, ∃ p ∈ D, HasDerivWithinAt x (p - x t) (Ici t) t)
    (hx₀ : x t₀ ∈ D) : ∀ t ≥ t₀, x t ∈ D := by
  classical
  intro t ht
  let proj := GameTheory.hilbertProjection D hne hcomp hconv (x t)
  let u : E := x t - proj
  let α : ℝ := ⟪u, proj⟫
  have hsep : ∀ y ∈ D, ⟪u, y⟫ ≤ α := fun y hy ↦ by
    have := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x t) hy
    rw [inner_sub_right] at this; linarith
  let p : ℝ → E := fun s ↦ if hs : s ≥ t₀ then (hxd s hs).choose else x t₀
  let g : ℝ → ℝ := fun s ↦ ⟪u, x s⟫ - α
  have hg_cont : ContinuousOn g (Ici t₀) :=
    ((innerSL ℝ u).continuous.comp_continuousOn hx_cont).sub continuousOn_const
  have hg_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt g ⟪u, p s - x s⟫ (Ici s) s := fun s hs ↦ by
    have hspec : p s ∈ D ∧ HasDerivWithinAt x (p s - x s) (Ici s) s := by
      dsimp only [p]; split_ifs with hs'
      · exact (hxd s hs').choose_spec
      · exact absurd hs hs'
    exact ((innerSL ℝ u).hasFDerivAt.comp_hasDerivWithinAt s hspec.2).sub_const α
  have hg_le : ∀ s ∈ Ici t₀, ⟪u, p s - x s⟫ ≤ -(1 : ℝ) * g s := fun s hs ↦ by
    have hp_mem : p s ∈ D := by
      dsimp only [p]; split_ifs with hs'
      · exact (hxd s hs').choose_spec.1
      · exact hx₀
    rw [inner_sub_right]; dsimp only [g]; linarith [hsep (p s) hp_mem]
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hg_cont hg_deriv hg_le ht
  have hgt_nonpos : g t ≤ 0 :=
    hle.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsep (x t₀) hx₀))
      (Real.exp_pos _).le)
  have hgt_eq : g t = ‖u‖ ^ 2 := by
    dsimp only [g, α, u]; rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  have hu0 : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u, sq_nonneg ‖u‖])
  rw [sub_eq_zero.mp hu0]; exact GameTheory.hilbertProjection_mem D hne hcomp hconv (x t)

private lemma hasDerivWithinAt_const_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : ℝ → E} {t₀ : ℝ} (hcont : ContinuousOn ψ (Ici t₀))
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt ψ 0 (Ici t) t) : ∀ t ≥ t₀, ψ t = ψ t₀ := by
  let g : ℝ → ℝ := fun t ↦ ‖ψ t - ψ t₀‖ ^ 2
  have hg_cont : ContinuousOn g (Ici t₀) := fun t ht ↦
    ((hcont t ht).sub continuousWithinAt_const).norm.pow 2
  have hg_deriv : ∀ t ≥ t₀, HasDerivWithinAt g (-(0 : ℝ) * g t) (Ici t) t := fun t ht ↦ by
    simpa using ODE.hasDerivWithinAt_norm_sq ((hderiv t ht).sub_const (ψ t₀))
  intro t ht
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hg_cont hg_deriv (fun _ _ ↦ le_rfl) ht
  have hg0 : g t₀ = 0 := by simp [g]
  rw [hg0, zero_mul] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith [norm_nonneg (ψ t - ψ t₀), sq_nonneg ‖ψ t - ψ t₀‖]))

end PrivateHelpers

/-! ### 1. Dissipation, Lyapunov Certificate, Convergence, Flow -/

section ConvergenceAndFlow

variable {N n M : ℕ} {Ω K : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ} {ς : Fin N → ℝ} {κ c₁ c₂ c₃ : ℝ}

private lemma norm_proj_extendedMap_sub_proj_pseudoGrad_le
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hK_sub : ∀ i, K i ⊆ Ω i)
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {β₁ : ℝ} (hβ₁ : 0 ≤ β₁) {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    (hx : x ∈ GameTheory.piLpStrategySet K)
    (σ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    let pK := GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
      (GameTheory.nonempty_piLpStrategySet hK_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hK_comp i).isComplete)
      (GameTheory.convex_piLpStrategySet hK_conv)
    ‖pK (x - β₁ • aggExtendedMap f q x (aggConsensusVec (aggTerm q x) + σ)) -
      pK (x - β₁ • aggPseudoGrad f q x)‖ ≤ (β₁ * c₂) * ‖σ‖ := by
  intro pK
  have hchain : aggPseudoGrad f q x = aggExtendedMap f q x (aggConsensusVec (aggTerm q x)) :=
    (aggExtendedMap_aggConsensusVec (fun i ↦ (h.hf_c1 i).differentiable one_ne_zero _)
      (fun i ↦ (h.hq_c1 i).differentiable one_ne_zero _)).symm
  have hU := h.hU_lip_ζ x (fun i ↦ hK_sub i (hx i))
    (aggConsensusVec (aggTerm q x) + σ) (aggConsensusVec (aggTerm q x))
  rw [add_sub_cancel_left] at hU
  have hdiff : (x - β₁ • aggExtendedMap f q x (aggConsensusVec (aggTerm q x) + σ)) -
      (x - β₁ • aggPseudoGrad f q x) =
      -(β₁ • (aggExtendedMap f q x (aggConsensusVec (aggTerm q x) + σ) -
        aggPseudoGrad f q x)) := by rw [smul_sub]; abel
  calc ‖pK _ - pK _‖ ≤ ‖-(β₁ • (aggExtendedMap f q x (aggConsensusVec (aggTerm q x) + σ) -
          aggPseudoGrad f q x))‖ := hdiff ▸ norm_hilbertProjection_sub_le _ _ _ _ _
    _ = β₁ * ‖aggExtendedMap f q x (aggConsensusVec (aggTerm q x) + σ) -
          aggExtendedMap f q x (aggConsensusVec (aggTerm q x))‖ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hβ₁, hchain]
    _ ≤ β₁ * (c₂ * ‖σ‖) := mul_le_mul_of_nonneg_left hU hβ₁
    _ = (β₁ * c₂) * ‖σ‖ := by ring

/-- Exact dissipation inequality for the $\boldsymbol{x}$-subsystem on `aggInvariantSet K`. -/
theorem subsystem_x_dissipation (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsCompact (K i))
    (hK_conv : ∀ i, Convex ℝ (K i)) {β₁ β₂ : ℝ} (hβ₁_pos : 0 < β₁)
    (hβ₁_lt : β₁ < 2 * κ / (c₁ + c₂ * c₃) ^ 2)
    {z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))} (hz : z ∈ aggInvariantSet K) :
    let xStar := aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv
    let c := c₁ + c₂ * c₃
    ⟪z.fst - xStar,
        (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ z).fst⟫ ≤
      -((2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c)) * ‖z.fst - xStar‖ ^ 2 +
        (β₁ * c₂) * ‖z.fst - xStar‖ * ‖z.snd‖ := by
  intro xStar c; set x := z.fst; set σ := z.snd
  obtain ⟨hzx, _⟩ := mem_aggInvariantSet_iff.mp hz
  let pK := GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
    (GameTheory.nonempty_piLpStrategySet hK_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hK_comp i).isComplete)
    (GameTheory.convex_piLpStrategySet hK_conv)
  let p := pK (x - β₁ • aggExtendedMap f q x (aggConsensusVec (aggTerm q x) + σ))
  let p₀ := pK (x - β₁ • aggPseudoGrad f q x)
  have hfst_eq :
      (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ z).fst =
        -(x - p₀) + (p - p₀) := by rw [aggSystemRHS_fst, aggStepX_def]; dsimp [p, p₀, pK]; abel
  rw [hfst_eq, inner_add_right, inner_neg_right]
  have hp_bd : ⟪x - xStar, p - p₀⟫ ≤ (β₁ * c₂) * ‖x - xStar‖ * ‖σ‖ :=
    (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
      (norm_proj_extendedMap_sub_proj_pseudoGrad_le h hK_sub hK_ne hK_comp hK_conv hβ₁_pos.le
        hzx σ) (norm_nonneg _)).trans_eq (by ring)
  have hc_pos : 0 < c := add_pos h.hc₁_pos (mul_pos h.hc₂_pos h.hc₃_pos)
  have hden_pos : 0 < 2 + β₁ * c := by positivity
  have hnom : ((2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c)) * ‖x - xStar‖ ^ 2 ≤
      ⟪x - xStar, x - p₀⟫ := by
    by_cases hx_eq : x = xStar
    · rw [hx_eq]; simp
    · have hu_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_eq)
      have hpStar : pK (xStar - β₁ • aggPseudoGrad f q xStar) = xStar :=
        (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq _ _ _ hβ₁_pos).mp
          (aggUniqueNE_isVI h hK_sub hK_ne hK_comp hK_conv)
      set dx := x - xStar; set dF := aggPseudoGrad f q x - aggPseudoGrad f q xStar
      set w := dx - β₁ • dF
      have hlip_p₀ : ‖p₀ - xStar‖ ≤ ‖w‖ := by
        nth_rw 1 [← hpStar]
        refine (norm_hilbertProjection_sub_le _ _ _ _ _).trans_eq ?_
        congr 1; dsimp [w, dx, dF]; rw [smul_sub]; abel
      have hsplit : ⟪dx, x - p₀⟫ = ‖dx‖ ^ 2 - ⟪dx, p₀ - xStar⟫ := by
        rw [show x - p₀ = dx - (p₀ - xStar) by dsimp [dx]; abel, inner_sub_right,
          real_inner_self_eq_norm_sq]
      have hcs : ⟪dx, p₀ - xStar⟫ ≤ ‖dx‖ * ‖w‖ := (le_abs_self _).trans
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hlip_p₀ (norm_nonneg _)))
      have hxΩ : x ∈ GameTheory.piLpStrategySet Ω := fun i ↦ hK_sub i (hzx i)
      have hxStarΩ : xStar ∈ GameTheory.piLpStrategySet Ω :=
        fun i ↦ hK_sub i ((aggUniqueNE_isVI h hK_sub hK_ne hK_comp hK_conv).mem i)
      have hF_lip : ‖dF‖ ≤ c * ‖dx‖ := norm_aggPseudoGrad_sub_le h hxΩ hxStarΩ
      have hF_strong : κ * ‖dx‖ ^ 2 ≤ ⟪dF, dx⟫ := h.hF_strong x hxΩ xStar hxStarΩ
      have hw_sq : ‖w‖ ^ 2 = ‖dx‖ ^ 2 - 2 * β₁ * ⟪dF, dx⟫ + β₁ ^ 2 * ‖dF‖ ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm dx dF,
          norm_smul, Real.norm_of_nonneg hβ₁_pos.le, mul_pow]; ring
      have hw_diff : (2 * β₁ * κ - β₁ ^ 2 * c ^ 2) * ‖dx‖ ^ 2 ≤ ‖dx‖ ^ 2 - ‖w‖ ^ 2 := by
        have hF_sq : ‖dF‖ ^ 2 ≤ c ^ 2 * ‖dx‖ ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hF_lip 2
        nlinarith [sq_nonneg β₁, hF_strong, hw_sq]
      have hgap_pos : 0 < 2 * β₁ * κ - β₁ ^ 2 * c ^ 2 := by
        have h2κ : 0 < 2 * κ - β₁ * c ^ 2 :=
          sub_pos.mpr ((lt_div_iff₀ (sq_pos_of_pos hc_pos)).mp hβ₁_lt)
        nlinarith [mul_pos hβ₁_pos h2κ]
      have hw_le : ‖w‖ ≤ (1 + β₁ * c) * ‖dx‖ := by
        calc ‖w‖ ≤ ‖dx‖ + ‖β₁ • dF‖ := norm_sub_le dx (β₁ • dF)
          _ = ‖dx‖ + β₁ * ‖dF‖ := by rw [norm_smul, Real.norm_of_nonneg hβ₁_pos.le]
          _ ≤ ‖dx‖ + β₁ * (c * ‖dx‖) := by gcongr
          _ = (1 + β₁ * c) * ‖dx‖ := by ring
      have hsum_pos : 0 < ‖dx‖ + ‖w‖ := by linarith [norm_nonneg w]
      have hsub_ge : ((2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c)) * ‖dx‖ ≤ ‖dx‖ - ‖w‖ := by
        have hquot : ‖dx‖ - ‖w‖ = (‖dx‖ ^ 2 - ‖w‖ ^ 2) / (‖dx‖ + ‖w‖) := by
          field_simp [hsum_pos.ne']; ring
        rw [hquot]
        calc ((2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c)) * ‖dx‖
            = ((2 * β₁ * κ - β₁ ^ 2 * c ^ 2) * ‖dx‖ ^ 2) / ((2 + β₁ * c) * ‖dx‖) := by
              field_simp [hu_pos.ne', hden_pos.ne']
          _ ≤ (‖dx‖ ^ 2 - ‖w‖ ^ 2) / (‖dx‖ + ‖w‖) :=
              div_le_div₀ (by linarith [mul_pos hgap_pos (sq_pos_of_pos hu_pos)]) hw_diff
                hsum_pos (by linarith)
      calc ((2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c)) * ‖dx‖ ^ 2
          = ‖dx‖ * (((2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c)) * ‖dx‖) := by ring
        _ ≤ ‖dx‖ * (‖dx‖ - ‖w‖) := mul_le_mul_of_nonneg_left hsub_ge hu_pos.le
        _ = ‖dx‖ ^ 2 - ‖dx‖ * ‖w‖ := by ring
        _ ≤ ‖dx‖ ^ 2 - ⟪dx, p₀ - xStar⟫ := by linarith
        _ = ⟪dx, x - p₀⟫ := hsplit.symm
  linarith

/-- Exact dissipation inequality for the $\boldsymbol{\sigma}$-subsystem on `aggInvariantSet K`. -/
theorem subsystem_σ_dissipation (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsCompact (K i))
    (hK_conv : ∀ i, Convex ℝ (K i)) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    {z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))} (hz : z ∈ aggInvariantSet K) :
    let xStar := aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv
    let c := c₁ + c₂ * c₃
    let lam := A.outLaplacianSymGap
    ⟪z.snd,
        (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ z).snd⟫ ≤
      -(β₂ * lam - β₁ * c₂ * c₃) * ‖z.snd‖ ^ 2 +
        (c₃ * (2 + β₁ * c)) * ‖z.snd‖ * ‖z.fst - xStar‖ := by
  intro xStar c lam; set x := z.fst; set σ := z.snd
  obtain ⟨hzx, hzσ⟩ := mem_aggInvariantSet_iff.mp hz
  let pK := GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
    (GameTheory.nonempty_piLpStrategySet hK_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hK_comp i).isComplete)
    (GameTheory.convex_piLpStrategySet hK_conv)
  let p := pK (x - β₁ • aggExtendedMap f q x (aggConsensusVec (aggTerm q x) + σ))
  let p₀ := pK (x - β₁ • aggPseudoGrad f q x)
  let v := p - x
  have hv_eq : aggStepX K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q β₁ x
      (aggConsensusVec (aggTerm q x) + σ) = v := aggStepX_def ..
  rw [aggSystemRHS_snd, hv_eq, inner_add_right, real_inner_smul_right]
  have hterm1 : -β₂ * ⟪σ, aggOutLaplacianAction A σ⟫ ≤ -(β₂ * lam) * ‖σ‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right
      (symOutLaplacianGap_mul_norm_sq_le_inner_aggOutLaplacianAction h.hA_nn h.hA_bal hzσ) hβ₂
    linarith
  have hp_mem : p ∈ GameTheory.piLpStrategySet K := GameTheory.hilbertProjection_mem _ _ _ _ _
  have hq_norm : ‖aggConsensusFDerivDiff q x v‖ ≤ c₃ * ‖v‖ := by
    rw [aggConsensusFDerivDiff_def]
    refine (norm_sub_aggConsensusVec_mean_le _).trans <|
      le_of_sq_le_sq ?_ (mul_nonneg h.hc₃_pos.le (norm_nonneg v))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdir := norm_fderiv_sub_le_of_lipschitzOn_convex (h.hΩ_conv i)
      ((h.hq_c1 i).differentiable one_ne_zero (x i)) (hK_sub i (hzx i))
      (hK_sub i (hp_mem i)) (h.hq_lip i)
    rw [← PiLp.sub_apply] at hdir
    simpa only [PiLp.toLp_apply, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hdir 2
  have hp₀_bd : ‖p₀ - xStar‖ ≤ (1 + β₁ * c) * ‖x - xStar‖ := by
    have hpStar : pK (xStar - β₁ • aggPseudoGrad f q xStar) = xStar :=
      (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq _ _ _ hβ₁).mp
        (aggUniqueNE_isVI h hK_sub hK_ne hK_comp hK_conv)
    have hlip : ‖p₀ - xStar‖ ≤ ‖(x - xStar) - β₁ • (aggPseudoGrad f q x -
        aggPseudoGrad f q xStar)‖ := by
      nth_rw 1 [← hpStar]
      refine (norm_hilbertProjection_sub_le _ _ _ _ _).trans_eq ?_
      exact congrArg norm (by rw [smul_sub]; abel)
    have hF := norm_aggPseudoGrad_sub_le h (fun i ↦ hK_sub i (hzx i))
      (fun i ↦ hK_sub i ((aggUniqueNE_isVI h hK_sub hK_ne hK_comp hK_conv).mem i))
    calc ‖p₀ - xStar‖ ≤ ‖x - xStar‖ + ‖β₁ • (aggPseudoGrad f q x - aggPseudoGrad f q xStar)‖ :=
          hlip.trans (norm_sub_le _ _)
      _ = ‖x - xStar‖ + β₁ * ‖aggPseudoGrad f q x - aggPseudoGrad f q xStar‖ := by
          rw [norm_smul, Real.norm_of_nonneg hβ₁.le]
      _ ≤ ‖x - xStar‖ + β₁ * (c * ‖x - xStar‖) := by gcongr
      _ = (1 + β₁ * c) * ‖x - xStar‖ := by ring
  have hv_bd : ‖v‖ ≤ (2 + β₁ * c) * ‖x - xStar‖ + (β₁ * c₂) * ‖σ‖ := by
    have htri : ‖p - x‖ ≤ ‖p - p₀‖ + ‖p₀ - xStar‖ + ‖x - xStar‖ := by
      calc ‖p - x‖ = ‖((p - p₀) + (p₀ - xStar)) + (xStar - x)‖ := by congr 1; abel
        _ ≤ ‖(p - p₀) + (p₀ - xStar)‖ + ‖xStar - x‖ := norm_add_le _ _
        _ ≤ ‖p - p₀‖ + ‖p₀ - xStar‖ + ‖x - xStar‖ := by
            rw [norm_sub_rev xStar x]; exact add_le_add (norm_add_le _ _) le_rfl
    have h1 := norm_proj_extendedMap_sub_proj_pseudoGrad_le h hK_sub hK_ne hK_comp hK_conv
      hβ₁.le hzx σ
    dsimp [v]; linarith
  have hterm2 : ⟪σ, aggConsensusFDerivDiff q x v⟫ ≤
      (c₃ * (2 + β₁ * c)) * ‖σ‖ * ‖x - xStar‖ + (β₁ * c₂ * c₃) * ‖σ‖ ^ 2 := by
    calc ⟪σ, aggConsensusFDerivDiff q x v⟫
        ≤ |⟪σ, aggConsensusFDerivDiff q x v⟫| := le_abs_self _
      _ ≤ ‖σ‖ * ‖aggConsensusFDerivDiff q x v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖σ‖ * (c₃ * ‖v‖) := mul_le_mul_of_nonneg_left hq_norm (norm_nonneg _)
      _ ≤ ‖σ‖ * (c₃ * ((2 + β₁ * c) * ‖x - xStar‖ + (β₁ * c₂) * ‖σ‖)) := by
          gcongr; exact h.hc₃_pos.le
      _ = (c₃ * (2 + β₁ * c)) * ‖σ‖ * ‖x - xStar‖ + (β₁ * c₂ * c₃) * ‖σ‖ ^ 2 := by ring
  linarith

/-- Explicit $C^\infty$ weighted quadratic Lyapunov certificate on
`aggInvariantSet K`, covering both `N = 1` and `2 ≤ N`. -/
theorem aggSystem_weightedQuadLyapunov_certificate (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hN : 0 < N) (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {β₁ β₂ : ℝ} (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < 2 * κ / (c₁ + c₂ * c₃) ^ 2)
    (hβ₂_pos : 0 < β₂)
    (hgain : 2 ≤ N → AggGainCondition κ c₁ c₂ c₃ A.outLaplacianSymGap β₁ β₂) :
    let xStar := aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv
    let zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
        PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) := WithLp.toLp 2 (xStar, 0)
    ∃ (θ a₁ a₂ a₃ a₄ : ℝ), 0 < θ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
      ContDiff ℝ ∞ (ODE.weightedQuadLyapunov θ zStar) ∧
      (∀ z, HasFDerivAt (ODE.weightedQuadLyapunov θ zStar)
        (ODE.weightedQuadLyapunovFDeriv θ zStar z) z) ∧
      (∀ z, a₁ * ‖z - zStar‖ ^ 2 ≤ ODE.weightedQuadLyapunov θ zStar z) ∧
      (∀ z, ODE.weightedQuadLyapunov θ zStar z ≤ a₂ * ‖z - zStar‖ ^ 2) ∧
      (∀ z ∈ aggInvariantSet K,
        ODE.weightedQuadLyapunovFDeriv θ zStar z
          (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ z) ≤
            -a₃ * ‖z - zStar‖ ^ 2) ∧
      (∀ z, ‖ODE.weightedQuadLyapunovFDeriv θ zStar z‖ ≤ a₄ * ‖z - zStar‖) := by
  intro xStar zStar
  set G := aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
  rcases Nat.lt_or_ge N 2 with hN_lt | hN2
  · have hN1 : N = 1 := by omega
    set c := c₁ + c₂ * c₃
    have hc_pos : 0 < c := add_pos h.hc₁_pos (mul_pos h.hc₂_pos h.hc₃_pos)
    let ξ₁ : ℝ := (2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c)
    have hξ₁_pos : 0 < ξ₁ := by
      have hgap : 0 < 2 * κ - β₁ * c ^ 2 :=
        sub_pos.mpr ((lt_div_iff₀ (sq_pos_of_pos hc_pos)).mp hβ₁_lt)
      dsimp [ξ₁]; rw [show 2 * β₁ * κ - β₁ ^ 2 * c ^ 2 = β₁ * (2 * κ - β₁ * c ^ 2) by ring]
      exact div_pos (mul_pos hβ₁_pos hgap) (by positivity)
    refine ⟨1, 1 / 2, 1 / 2, ξ₁, 1, one_pos, by norm_num, by norm_num, hξ₁_pos, one_pos,
      ODE.contDiff_weightedQuadLyapunov 1 zStar,
      fun z ↦ ODE.hasFDerivAt_weightedQuadLyapunov 1 zStar z,
      fun z ↦ by simpa using (ODE.weightedQuadLyapunov_bounds one_pos zStar z).1,
      fun z ↦ by simpa using (ODE.weightedQuadLyapunov_bounds one_pos zStar z).2.1,
      fun z hz ↦ ?_,
      fun z ↦ by simpa using (ODE.weightedQuadLyapunov_bounds one_pos zStar z).2.2⟩
    have hσ0 : z.snd = 0 := eq_zero_snd_of_mem_aggInvariantSet_fin_one hN1 hz
    have hnorm : ‖z - zStar‖ ^ 2 = ‖z.fst - xStar‖ ^ 2 := by
      simpa [WithLp.sub_fst, WithLp.sub_snd, zStar, hσ0] using
        WithLp.prod_norm_sq_eq_of_L2 (z - zStar)
    have hdx := subsystem_x_dissipation (β₂ := β₂) h hK_sub hK_ne hK_comp hK_conv hβ₁_pos hβ₁_lt hz
    dsimp only at hdx
    rw [ODE.weightedQuadLyapunovFDeriv_apply, hnorm, show zStar.fst = xStar from rfl,
      show zStar.snd = 0 from rfl, hσ0, sub_self, inner_zero_left, mul_zero, add_zero]
    rw [hσ0, norm_zero, mul_zero, add_zero] at hdx; exact hdx
  · have hlam : 0 < A.outLaplacianSymGap :=
      Matrix.outLaplacianSymGap_pos_of_isStronglyConnected (by simpa using hN2)
        h.hA_nn.apply_nonneg h.hA_bal h.hA_conn
    obtain ⟨hξ₁, hξ₂, hb₁, hb₂, hsg⟩ := smallGain_of_aggGainCondition h.hc₁_pos h.hc₂_pos
      h.hc₃_pos hlam (hgain hN2)
    obtain ⟨θ, a₁, a₂, a₃, a₄, hθ, ha₁, ha₂, ha₃, ha₄, hVf, hlow, hup, hdec, hgrad⟩ :=
      ODE.exists_weightedQuadLyapunov_smallGain (G := G) (zStar := zStar)
        (S := aggInvariantSet K) hξ₁ hξ₂ hb₁ hb₂ hsg
        (fun z hz ↦ by
          rw [show zStar.fst = xStar from rfl, show zStar.snd = 0 from rfl, sub_zero]
          exact subsystem_x_dissipation (β₂ := β₂) h hK_sub hK_ne hK_comp hK_conv hβ₁_pos
            hβ₁_lt hz)
        (fun z hz ↦ by
          rw [show zStar.fst = xStar from rfl, show zStar.snd = 0 from rfl, sub_zero]
          exact subsystem_σ_dissipation h hK_sub hK_ne hK_comp hK_conv hβ₁_pos hβ₂_pos.le hz)
    exact ⟨θ, a₁, a₂, a₃, a₄, hθ, ha₁, ha₂, ha₃, ha₄,
      ODE.contDiff_weightedQuadLyapunov θ zStar, hVf, hlow, hup, hdec, hgrad⟩

/-- Convenience specialization of `aggSystem_weightedQuadLyapunov_certificate` for `2 ≤ N` taking
`AggGainCondition` directly. -/
theorem aggSystem_weightedQuadLyapunov_certificate_of_aggGainCondition
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN2 : 2 ≤ N)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {β₁ β₂ : ℝ} (hg : AggGainCondition κ c₁ c₂ c₃ A.outLaplacianSymGap β₁ β₂) :
    let xStar := aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv
    let zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
        PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) := WithLp.toLp 2 (xStar, 0)
    ∃ (θ a₁ a₂ a₃ a₄ : ℝ), 0 < θ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
      ContDiff ℝ ∞ (ODE.weightedQuadLyapunov θ zStar) ∧
      (∀ z, HasFDerivAt (ODE.weightedQuadLyapunov θ zStar)
        (ODE.weightedQuadLyapunovFDeriv θ zStar z) z) ∧
      (∀ z, a₁ * ‖z - zStar‖ ^ 2 ≤ ODE.weightedQuadLyapunov θ zStar z) ∧
      (∀ z, ODE.weightedQuadLyapunov θ zStar z ≤ a₂ * ‖z - zStar‖ ^ 2) ∧
      (∀ z ∈ aggInvariantSet K,
        ODE.weightedQuadLyapunovFDeriv θ zStar z
          (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ z) ≤
            -a₃ * ‖z - zStar‖ ^ 2) ∧
      (∀ z, ‖ODE.weightedQuadLyapunovFDeriv θ zStar z‖ ≤ a₄ * ‖z - zStar‖) := by
  rcases aggGainCondition_iff.mp hg with ⟨hβ₁_pos, hβ₁_lt, hβ₂_pos, _⟩
  exact aggSystem_weightedQuadLyapunov_certificate h (by omega) hK_sub hK_ne hK_comp hK_conv
    hβ₁_pos hβ₁_lt hβ₂_pos (fun _ ↦ hg)

/-- Global exponential convergence of `aggSystemRHS` trajectories starting in `aggInvariantSet
K`, handling both `N = 1` and `2 ≤ N`. -/
theorem aggSystem_exp_convergence (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hN : 0 < N) (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {β₁ β₂ t₀ : ℝ} (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < 2 * κ / (c₁ + c₂ * c₃) ^ 2)
    (hβ₂_pos : 0 < β₂)
    (hgain : 2 ≤ N → AggGainCondition κ c₁ c₂ c₃ A.outLaplacianSymGap β₁ β₂)
    {z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z
      (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ (z t)) (Ici t) t)
    (hz₀ : z t₀ ∈ aggInvariantSet K) :
    let zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
        PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :=
      WithLp.toLp 2 (aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv, 0)
    (∀ t ≥ t₀, z t ∈ aggInvariantSet K) ∧
      ∃ (C rate : ℝ), 0 < C ∧ 0 < rate ∧
        ∀ t ≥ t₀, ‖z t - zStar‖ ≤ C * Real.exp (-rate * (t - t₀)) * ‖z t₀ - zStar‖ := by
  intro zStar
  have hinv := aggSystemRHS_invariant_of_hasDerivWithinAt hN hK_ne
    (fun i ↦ (hK_comp i).isComplete) hK_conv h.hA_bal hz_cont hzd hz₀
  refine ⟨hinv, ?_⟩
  rcases Nat.lt_or_ge N 2 with _ | hN2
  · obtain ⟨θ, a₁, a₂, a₃, _, _, ha₁, ha₂, ha₃, _, _, hVf, hlow, hup, hdec, _⟩ :=
      aggSystem_weightedQuadLyapunov_certificate h hN hK_sub hK_ne hK_comp hK_conv
        hβ₁_pos hβ₁_lt hβ₂_pos hgain
    refine ⟨Real.sqrt (a₂ / a₁), a₃ / (2 * a₂), by positivity, by positivity, fun t ht ↦ ?_⟩
    have hq := (ODE.quadraticLyapunov_exp_decay (p := fun s ↦ z s - zStar)
      (V := ODE.weightedQuadLyapunov θ zStar ∘ z)
      (V' := fun s ↦ ODE.weightedQuadLyapunovFDeriv θ zStar (z s)
        (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ (z s)))
      ha₁ ha₂ ha₃.le
      (fun s hs ↦ (hVf (z s)).continuousAt.continuousWithinAt.comp (hz_cont s hs)
        (fun _ _ ↦ Set.mem_univ _))
      (fun s hs ↦ (hVf (z s)).comp_hasDerivWithinAt s (hzd s hs))
      (fun s _ ↦ hlow (z s)) (fun s _ ↦ hup (z s))
      (fun s hs ↦ hdec (z s) (hinv s hs)) ht).2
    exact hq.trans_eq (by ring)
  · have hlam : 0 < A.outLaplacianSymGap :=
      Matrix.outLaplacianSymGap_pos_of_isStronglyConnected (by simpa using hN2)
        h.hA_nn.apply_nonneg h.hA_bal h.hA_conn
    obtain ⟨hξ₁, hξ₂, hb₁, hb₂, hsg⟩ := smallGain_of_aggGainCondition h.hc₁_pos h.hc₂_pos
      h.hc₃_pos hlam (hgain hN2)
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hdecay⟩ := ODE.exp_decay_of_coupled_smallGain
      (G := aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂)
      (zStar := zStar) (S := aggInvariantSet K) (z := z) (t₀ := t₀) hξ₁ hξ₂ hb₁ hb₂ hsg
      (fun w hw ↦ by
        rw [show zStar.fst = aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv from rfl,
          show zStar.snd = 0 from rfl, sub_zero]
        exact subsystem_x_dissipation (β₂ := β₂) h hK_sub hK_ne hK_comp hK_conv hβ₁_pos hβ₁_lt hw)
      (fun w hw ↦ by
        rw [show zStar.fst = aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv from rfl,
          show zStar.snd = 0 from rfl, sub_zero]
        exact subsystem_σ_dissipation h hK_sub hK_ne hK_comp hK_conv hβ₁_pos hβ₂_pos.le hw)
      hz_cont hinv hzd
    exact ⟨Real.sqrt (a₂ / a₁), a₃ / (2 * a₂), by positivity, by positivity, hdecay⟩

/-- Exponential convergence of Algorithm 1 in `(x, ζ)` coordinates
when `x t₀ ∈ piLpStrategySet K` and `∑ i, ζ t₀ i = ∑ i, q i (x t₀ i)`. -/
theorem aggAlgorithm_exp_convergence (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hN : 0 < N) (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {β₁ β₂ t₀ : ℝ} (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < 2 * κ / (c₁ + c₂ * c₃) ^ 2)
    (hβ₂_pos : 0 < β₂)
    (hgain : 2 ≤ N → AggGainCondition κ c₁ c₂ c₃ A.outLaplacianSymGap β₁ β₂)
    {x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {ζ : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))}
    (hx_cont : ContinuousOn x (Ici t₀)) (hζ_cont : ContinuousOn ζ (Ici t₀))
    (hsol : ∀ t ≥ t₀, HasDerivWithinAt (fun u ↦ WithLp.toLp 2 (x u, ζ u))
      (aggAlgorithmRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
        (WithLp.toLp 2 (x t, ζ t))) (Ici t) t)
    (hx₀ : x t₀ ∈ GameTheory.piLpStrategySet K)
    (hζ₀ : ∑ i : Fin N, ζ t₀ i = ∑ i : Fin N, q i (x t₀ i)) :
    let xStar := aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv
    let z₀err := WithLp.toLp 2 (x t₀ - xStar, ζ t₀ - aggConsensusVec (aggTerm q (x t₀)))
    (∀ t ≥ t₀, x t ∈ GameTheory.piLpStrategySet K ∧ (N : ℝ)⁻¹ • ∑ i, ζ t i = aggTerm q (x t)) ∧
      ∃ (C rate : ℝ), 0 < C ∧ 0 < rate ∧
        ∀ t ≥ t₀,
          ‖x t - xStar‖ ≤ C * Real.exp (-rate * (t - t₀)) * ‖z₀err‖ ∧
          ‖ζ t - aggConsensusVec (aggTerm q xStar)‖ ≤
            (1 + c₃) * C * Real.exp (-rate * (t - t₀)) * ‖z₀err‖ := by
  intro xStar z₀err
  let σ : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)) :=
    fun t ↦ ζ t - aggConsensusVec (N := N) (aggTerm q (x t))
  let z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) := fun t ↦ WithLp.toLp 2 (x t, σ t)
  have hmean := consensusMean_of_aggAlgorithmRHS hN hK_ne (fun i ↦ (hK_comp i).isComplete)
    hK_conv h.hq_c1 h.hA_bal hx_cont hζ_cont hsol hζ₀
  have hz_cont : ContinuousOn z (Ici t₀) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp_continuousOn
      (hx_cont.prodMk (hζ_cont.sub (continuousOn_aggConsensusVec_aggTerm
        (fun i ↦ (h.hq_c1 i).continuous) hx_cont)))
  have hzd : ∀ t ≥ t₀, HasDerivWithinAt z
      (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete)
        hK_conv f q A β₁ β₂ (z t)) (Ici t) t := fun t ht ↦
    (hasDerivWithinAt_aggAlgorithmRHS_iff_aggSystemRHS hK_ne (fun i ↦ (hK_comp i).isComplete)
      hK_conv (fun i ↦ (h.hq_c1 i).differentiable one_ne_zero (x t i))).mp (hsol t ht)
  obtain ⟨hinv, C, rate, hC, hrate, hdec⟩ := aggSystem_exp_convergence h hN hK_sub hK_ne hK_comp
    hK_conv hβ₁_pos hβ₁_lt hβ₂_pos hgain hz_cont hzd
    (mem_aggInvariantSet_iff.mpr ⟨hx₀, (hmean t₀ le_rfl).2⟩)
  refine ⟨fun t ht ↦ ⟨(mem_aggInvariantSet_iff.mp (hinv t ht)).1, (hmean t ht).1⟩,
    C, rate, hC, hrate, fun t ht ↦ ?_⟩
  let zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) := WithLp.toLp 2 (xStar, 0)
  have hz0_eq : z t₀ - zStar = z₀err :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [z, σ, zStar, z₀err]))
  have hdec_t : ‖z t - zStar‖ ≤ C * Real.exp (-rate * (t - t₀)) * ‖z₀err‖ := hz0_eq ▸ hdec t ht
  have hnorm_fst : ‖x t - xStar‖ ≤ ‖z t - zStar‖ := by
    simpa [WithLp.sub_fst, z, zStar] using norm_fst_le_withLp (z t - zStar)
  have hnorm_snd : ‖σ t‖ ≤ ‖z t - zStar‖ := by
    simpa [WithLp.sub_snd, z, zStar] using norm_snd_le_withLp (z t - zStar)
  have hQ_lip := norm_aggConsensusVec_aggTerm_sub_le (N := N) h.hc₃_pos.le h.hq_lip
    (fun i ↦ hK_sub i ((mem_aggInvariantSet_iff.mp (hinv t ht)).1 i))
    (fun i ↦ hK_sub i ((aggUniqueNE_isVI h hK_sub hK_ne hK_comp hK_conv).mem i))
  have hζ_tri : ‖ζ t - aggConsensusVec (aggTerm q xStar)‖ ≤ ‖σ t‖ +
      ‖aggConsensusVec (N := N) (aggTerm q (x t)) -
        aggConsensusVec (N := N) (aggTerm q xStar)‖ := by
    have hadd : σ t + (aggConsensusVec (N := N) (aggTerm q (x t)) -
        aggConsensusVec (N := N) (aggTerm q xStar)) = ζ t - aggConsensusVec (aggTerm q xStar) := by
      dsimp only [σ]; abel
    rw [← hadd]; exact norm_add_le _ _
  refine ⟨hnorm_fst.trans hdec_t, hζ_tri.trans ?_⟩
  calc ‖σ t‖ + ‖aggConsensusVec (N := N) (aggTerm q (x t)) -
          aggConsensusVec (N := N) (aggTerm q xStar)‖
      ≤ ‖z t - zStar‖ + c₃ * ‖x t - xStar‖ := add_le_add hnorm_snd hQ_lip
    _ ≤ (1 + c₃) * ‖z t - zStar‖ := by nlinarith [h.hc₃_pos.le, hnorm_fst]
    _ ≤ (1 + c₃) * (C * Real.exp (-rate * (t - t₀)) * ‖z₀err‖) :=
        mul_le_mul_of_nonneg_left hdec_t (add_nonneg zero_le_one h.hc₃_pos.le)
    _ = (1 + c₃) * C * Real.exp (-rate * (t - t₀)) * ‖z₀err‖ := by ring

/-! #### Global ODE Trajectory Existence via `TauCeti.flowOfLipschitz` -/

private noncomputable def aggRetractedSystemRHS
    (K : Fin N → Set (EuclideanSpace ℝ (Fin n))) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsComplete (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :=
  let pK := GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
    (GameTheory.nonempty_piLpStrategySet hK_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete hK_comp)
    (GameTheory.convex_piLpStrategySet hK_conv)
  let x' := pK z.fst
  let p := pK (x' - β₁ • aggExtendedMap f q x' (aggConsensusVec (aggTerm q x') + z.snd))
  WithLp.toLp 2 (p - z.fst, (-β₂) • aggOutLaplacianAction A z.snd +
    aggConsensusFDerivDiff q x' (p - x'))

private lemma norm_aggOutLaplacianAction_sub_le (A : Matrix (Fin N) (Fin N) ℝ)
    (σ₁ σ₂ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    ‖aggOutLaplacianAction A σ₁ - aggOutLaplacianAction A σ₂‖ ≤
      Real.sqrt (∑ i : Fin N, ∑ j : Fin N, A.outLaplacian i j ^ 2) * ‖σ₁ - σ₂‖ := by
  rw [← aggOutLaplacianAction_sub]
  set s := ∑ i : Fin N, ∑ j : Fin N, A.outLaplacian i j ^ 2
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hs_nn, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [aggOutLaplacianAction_apply]
  have htri : ‖∑ j : Fin N, A.outLaplacian i j • (σ₁ - σ₂) j‖ ≤
      ∑ j : Fin N, |A.outLaplacian i j| * ‖(σ₁ - σ₂) j‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
  have hcs : (∑ j : Fin N, |A.outLaplacian i j| * ‖(σ₁ - σ₂) j‖) ^ 2 ≤
      (∑ j : Fin N, A.outLaplacian i j ^ 2) * ‖σ₁ - σ₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun j ↦ |A.outLaplacian i j|) (fun j ↦ ‖(σ₁ - σ₂) j‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

private lemma lipschitzWith_aggRetractedSystemRHS
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hK_sub : ∀ i, K i ⊆ Ω i)
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    (hq_df_lip : ∀ i : Fin N, ∃ Lq : ℝ, ∀ u ∈ K i, ∀ v ∈ K i,
      ‖fderiv ℝ (q i) u - fderiv ℝ (q i) v‖ ≤ Lq * ‖u - v‖) (β₁ β₂ : ℝ) :
    ∃ C : NNReal, LipschitzWith C (aggRetractedSystemRHS K hK_ne
      (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂) := by
  let pK := GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
    (GameTheory.nonempty_piLpStrategySet hK_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hK_comp i).isComplete)
    (GameTheory.convex_piLpStrategySet hK_conv)
  obtain ⟨R, hR⟩ := (GameTheory.isCompact_piLpStrategySet h.hΩ_comp).isBounded.exists_norm_le
  have hR_nn : 0 ≤ R :=
    let ⟨y, hy⟩ := GameTheory.nonempty_piLpStrategySet h.hΩ_ne; (norm_nonneg y).trans (hR y hy)
  choose Lq_fn hLq_fn using hq_df_lip
  let Lq_max : ℝ := ∑ i : Fin N, max (Lq_fn i) 0
  have hLq_nn : 0 ≤ Lq_max := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hLq_bd : ∀ i : Fin N, ∀ u ∈ K i, ∀ v ∈ K i,
      ‖fderiv ℝ (q i) u - fderiv ℝ (q i) v‖ ≤ Lq_max * ‖u - v‖ := fun i u hu v hv ↦
    (hLq_fn i u hu v hv).trans <| mul_le_mul_of_nonneg_right ((le_max_left _ 0).trans <|
      Finset.single_le_sum (f := fun j ↦ max (Lq_fn j) 0) (fun _ _ ↦ le_max_right _ _)
        (Finset.mem_univ i)) (norm_nonneg _)
  choose Mq_fn hMq_fn using fun i : Fin N ↦ (h.hΩ_comp i).exists_bound_of_continuousOn
    ((h.hq_c1 i).continuous_fderiv one_ne_zero).continuousOn
  let Mq_max : ℝ := ∑ i : Fin N, max (Mq_fn i) 0
  have hMq_nn : 0 ≤ Mq_max := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hMq_bd : ∀ i : Fin N, ∀ y ∈ Ω i, ‖fderiv ℝ (q i) y‖ ≤ Mq_max := fun i y hy ↦
    (hMq_fn i y hy).trans <| (le_max_left _ 0).trans <| Finset.single_le_sum
      (f := fun j ↦ max (Mq_fn j) 0) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)
  let LA : ℝ := Real.sqrt (∑ i : Fin N, ∑ j : Fin N, A.outLaplacian i j ^ 2)
  let c : ℝ := c₁ + c₂ * c₃
  have hc_nn : 0 ≤ c := add_nonneg h.hc₁_pos.le (mul_nonneg h.hc₂_pos.le h.hc₃_pos.le)
  let Lp : ℝ := (1 + |β₁| * c) + |β₁| * c₂
  have hLp_nn : 0 ≤ Lp := add_nonneg (add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) hc_nn))
    (mul_nonneg (abs_nonneg _) h.hc₂_pos.le)
  let Lv : ℝ := Lp + 1
  let Lsnd : ℝ := |β₂| * LA + (N : ℝ) * Lq_max * (2 * R) + (N : ℝ) * Mq_max * Lv
  have hLsnd_nn : 0 ≤ Lsnd := by
    have hLA : 0 ≤ LA := Real.sqrt_nonneg _
    dsimp only [Lsnd, Lv]; positivity
  refine ⟨⟨Lv + Lsnd, add_nonneg (by linarith) hLsnd_nn⟩,
    lipschitzWith_iff_norm_sub_le.mpr fun z₁ z₂ ↦ ?_⟩
  set x₁ := pK z₁.fst; set x₂ := pK z₂.fst; set σ₁ := z₁.snd; set σ₂ := z₂.snd
  have hx₁K : x₁ ∈ GameTheory.piLpStrategySet K := GameTheory.hilbertProjection_mem _ _ _ _ _
  have hx₂K : x₂ ∈ GameTheory.piLpStrategySet K := GameTheory.hilbertProjection_mem _ _ _ _ _
  have hx₁Ω : x₁ ∈ GameTheory.piLpStrategySet Ω := fun i ↦ hK_sub i (hx₁K i)
  have hx₂Ω : x₂ ∈ GameTheory.piLpStrategySet Ω := fun i ↦ hK_sub i (hx₂K i)
  have hfst_le : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := norm_fst_le_withLp (z₁ - z₂)
  have hx'_le : ‖x₁ - x₂‖ ≤ ‖z₁ - z₂‖ :=
    (norm_hilbertProjection_sub_le _ _ _ z₁.fst z₂.fst).trans hfst_le
  have hsnd_le : ‖σ₁ - σ₂‖ ≤ ‖z₁ - z₂‖ := norm_snd_le_withLp (z₁ - z₂)
  set ζ₁ := aggConsensusVec (N := N) (aggTerm q x₁) + σ₁
  set ζ₂ := aggConsensusVec (N := N) (aggTerm q x₂) + σ₂
  set p₁ := pK (x₁ - β₁ • aggExtendedMap f q x₁ ζ₁)
  set p₂ := pK (x₂ - β₁ • aggExtendedMap f q x₂ ζ₂)
  have hp_le : ‖p₁ - p₂‖ ≤ Lp * ‖z₁ - z₂‖ := by
    have hQ := norm_aggConsensusVec_aggTerm_sub_le h.hc₃_pos.le h.hq_lip hx₁Ω hx₂Ω
    have hζ_le : ‖ζ₁ - ζ₂‖ ≤ c₃ * ‖x₁ - x₂‖ + ‖σ₁ - σ₂‖ := by
      have hs : ζ₁ - ζ₂ = (aggConsensusVec (N := N) (aggTerm q x₁) -
          aggConsensusVec (N := N) (aggTerm q x₂)) + (σ₁ - σ₂) := by dsimp [ζ₁, ζ₂]; abel
      rw [hs]; exact (norm_add_le _ _).trans (add_le_add hQ le_rfl)
    have hU_le : ‖aggExtendedMap f q x₁ ζ₁ - aggExtendedMap f q x₂ ζ₂‖ ≤
        c * ‖x₁ - x₂‖ + c₂ * ‖σ₁ - σ₂‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (aggExtendedMap f q x₁ ζ₁)
        (aggExtendedMap f q x₂ ζ₁) (aggExtendedMap f q x₂ ζ₂)
      have hux := h.hU_lip_x ζ₁ x₁ hx₁Ω x₂ hx₂Ω
      have huζ := (h.hU_lip_ζ x₂ hx₂Ω ζ₁ ζ₂).trans (mul_le_mul_of_nonneg_left hζ_le h.hc₂_pos.le)
      dsimp only [c]; linarith
    have harg : ‖(x₁ - β₁ • aggExtendedMap f q x₁ ζ₁) - (x₂ - β₁ • aggExtendedMap f q x₂ ζ₂)‖ ≤
        (1 + |β₁| * c) * ‖x₁ - x₂‖ + (|β₁| * c₂) * ‖σ₁ - σ₂‖ := by
      rw [show (x₁ - β₁ • aggExtendedMap f q x₁ ζ₁) - (x₂ - β₁ • aggExtendedMap f q x₂ ζ₂) =
        (x₁ - x₂) - β₁ • (aggExtendedMap f q x₁ ζ₁ - aggExtendedMap f q x₂ ζ₂) by
          rw [smul_sub]; abel]
      calc ‖(x₁ - x₂) - β₁ • (aggExtendedMap f q x₁ ζ₁ - aggExtendedMap f q x₂ ζ₂)‖
          ≤ ‖x₁ - x₂‖ + |β₁| * ‖aggExtendedMap f q x₁ ζ₁ - aggExtendedMap f q x₂ ζ₂‖ := by
            simpa only [norm_smul, Real.norm_eq_abs] using
              norm_sub_le (x₁ - x₂) (β₁ • (aggExtendedMap f q x₁ ζ₁ - aggExtendedMap f q x₂ ζ₂))
        _ ≤ ‖x₁ - x₂‖ + |β₁| * (c * ‖x₁ - x₂‖ + c₂ * ‖σ₁ - σ₂‖) := by gcongr
        _ = (1 + |β₁| * c) * ‖x₁ - x₂‖ + (|β₁| * c₂) * ‖σ₁ - σ₂‖ := by ring
    have hc1 : 0 ≤ 1 + |β₁| * c := add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) hc_nn)
    have hc2 : 0 ≤ |β₁| * c₂ := mul_nonneg (abs_nonneg _) h.hc₂_pos.le
    calc ‖p₁ - p₂‖ ≤ (1 + |β₁| * c) * ‖x₁ - x₂‖ + (|β₁| * c₂) * ‖σ₁ - σ₂‖ :=
          (norm_hilbertProjection_sub_le _ _ _ _ _).trans harg
      _ ≤ (1 + |β₁| * c) * ‖z₁ - z₂‖ + (|β₁| * c₂) * ‖z₁ - z₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hx'_le hc1) (mul_le_mul_of_nonneg_left hsnd_le hc2)
      _ = Lp * ‖z₁ - z₂‖ := by dsimp only [Lp]; ring
  set v₁ := p₁ - x₁; set v₂ := p₂ - x₂
  have hv₁_norm : ‖v₁‖ ≤ 2 * R := by
    have hp₁K : p₁ ∈ GameTheory.piLpStrategySet K := GameTheory.hilbertProjection_mem _ _ _ _ _
    calc ‖p₁ - x₁‖ ≤ ‖p₁‖ + ‖x₁‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hR _ fun i ↦ hK_sub i (hp₁K i)) (hR _ hx₁Ω)
      _ = 2 * R := by ring
  have hv_le : ‖v₁ - v₂‖ ≤ Lv * ‖z₁ - z₂‖ := by
    have htri : ‖v₁ - v₂‖ ≤ ‖p₁ - p₂‖ + ‖x₁ - x₂‖ := by
      rw [show v₁ - v₂ = (p₁ - p₂) - (x₁ - x₂) by dsimp [v₁, v₂]; abel]; exact norm_sub_le _ _
    dsimp only [Lv]; linarith
  have hdiff_le : ‖aggConsensusFDerivDiff q x₁ v₁ - aggConsensusFDerivDiff q x₂ v₂‖ ≤
      ((N : ℝ) * Lq_max * (2 * R) + (N : ℝ) * Mq_max * Lv) * ‖z₁ - z₂‖ := by
    have hsub_eq : aggConsensusFDerivDiff q x₁ v₁ - aggConsensusFDerivDiff q x₂ v₂ =
        (WithLp.toLp 2 fun i ↦ fderiv ℝ (q i) (x₁ i) (v₁ i) - fderiv ℝ (q i) (x₂ i) (v₂ i)) -
          aggConsensusVec ((N : ℝ)⁻¹ • ∑ i : Fin N,
            (fderiv ℝ (q i) (x₁ i) (v₁ i) - fderiv ℝ (q i) (x₂ i) (v₂ i))) := by
      ext i k
      simp [aggConsensusFDerivDiff_apply, aggConsensusVec_apply, Finset.sum_sub_distrib, smul_sub]
      ring
    rw [hsub_eq]; refine (norm_sub_aggConsensusVec_mean_le _).trans <| (norm_piLp_le_sum _).trans ?_
    have hterm : ∀ i : Fin N, ‖fderiv ℝ (q i) (x₁ i) (v₁ i) - fderiv ℝ (q i) (x₂ i) (v₂ i)‖ ≤
        (Lq_max * (2 * R) + Mq_max * Lv) * ‖z₁ - z₂‖ := fun i ↦ by
      rw [show fderiv ℝ (q i) (x₁ i) (v₁ i) - fderiv ℝ (q i) (x₂ i) (v₂ i) =
        (fderiv ℝ (q i) (x₁ i) - fderiv ℝ (q i) (x₂ i)) (v₁ i) +
          fderiv ℝ (q i) (x₂ i) (v₁ i - v₂ i) by simp [sub_apply, map_sub]]
      have h1 : ‖(fderiv ℝ (q i) (x₁ i) - fderiv ℝ (q i) (x₂ i)) (v₁ i)‖ ≤
          Lq_max * (2 * R) * ‖z₁ - z₂‖ :=
        calc _ ≤ ‖fderiv ℝ (q i) (x₁ i) - fderiv ℝ (q i) (x₂ i)‖ * ‖v₁ i‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (Lq_max * ‖x₁ i - x₂ i‖) * ‖v₁‖ :=
              mul_le_mul (hLq_bd i _ (hx₁K i) _ (hx₂K i)) (PiLp.norm_apply_le v₁ i)
                (norm_nonneg _) (by positivity)
          _ ≤ (Lq_max * ‖z₁ - z₂‖) * (2 * R) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                ((PiLp.norm_apply_le (x₁ - x₂) i).trans hx'_le) hLq_nn)
                hv₁_norm (norm_nonneg _) (by positivity)
          _ = Lq_max * (2 * R) * ‖z₁ - z₂‖ := by ring
      have h2 : ‖fderiv ℝ (q i) (x₂ i) (v₁ i - v₂ i)‖ ≤ Mq_max * Lv * ‖z₁ - z₂‖ :=
        calc _ ≤ ‖fderiv ℝ (q i) (x₂ i)‖ * ‖v₁ i - v₂ i‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mq_max * (Lv * ‖z₁ - z₂‖) :=
              mul_le_mul (hMq_bd i _ (hx₂Ω i)) ((PiLp.norm_apply_le (v₁ - v₂) i).trans hv_le)
                (norm_nonneg _) hMq_nn
          _ = Mq_max * Lv * ‖z₁ - z₂‖ := by ring
      linarith [norm_add_le ((fderiv ℝ (q i) (x₁ i) - fderiv ℝ (q i) (x₂ i)) (v₁ i))
        (fderiv ℝ (q i) (x₂ i) (v₁ i - v₂ i))]
    calc ∑ i : Fin N, ‖fderiv ℝ (q i) (x₁ i) (v₁ i) - fderiv ℝ (q i) (x₂ i) (v₂ i)‖
        ≤ ∑ _i : Fin N, (Lq_max * (2 * R) + Mq_max * Lv) * ‖z₁ - z₂‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((N : ℝ) * Lq_max * (2 * R) + (N : ℝ) * Mq_max * Lv) * ‖z₁ - z₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  set Gr := aggRetractedSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
  have hfst_rhs : ‖(Gr z₁ - Gr z₂).fst‖ ≤ Lv * ‖z₁ - z₂‖ := by
    have heq : (Gr z₁ - Gr z₂).fst = (p₁ - p₂) - (z₁.fst - z₂.fst) := by
      rw [WithLp.sub_fst]; dsimp only [Gr, aggRetractedSystemRHS, WithLp.toLp_fst]; abel
    rw [heq]; have := norm_sub_le (p₁ - p₂) (z₁.fst - z₂.fst); dsimp only [Lv]; linarith
  have hsnd_rhs : ‖(Gr z₁ - Gr z₂).snd‖ ≤ Lsnd * ‖z₁ - z₂‖ := by
    have heq : (Gr z₁ - Gr z₂).snd =
        (-β₂) • (aggOutLaplacianAction A σ₁ - aggOutLaplacianAction A σ₂) +
          (aggConsensusFDerivDiff q x₁ v₁ - aggConsensusFDerivDiff q x₂ v₂) := by
      rw [WithLp.sub_snd]; dsimp only [Gr, aggRetractedSystemRHS, WithLp.toLp_snd]
      rw [smul_sub]; abel
    rw [heq]
    have hL1 : ‖(-β₂) • (aggOutLaplacianAction A σ₁ - aggOutLaplacianAction A σ₂)‖ ≤
        |β₂| * LA * ‖z₁ - z₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      calc |β₂| * ‖aggOutLaplacianAction A σ₁ - aggOutLaplacianAction A σ₂‖
          ≤ |β₂| * (LA * ‖σ₁ - σ₂‖) :=
            mul_le_mul_of_nonneg_left (norm_aggOutLaplacianAction_sub_le A σ₁ σ₂) (abs_nonneg _)
        _ ≤ |β₂| * (LA * ‖z₁ - z₂‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsnd_le (Real.sqrt_nonneg _))
              (abs_nonneg _)
        _ = |β₂| * LA * ‖z₁ - z₂‖ := by ring
    exact (norm_add_le _ _).trans (by dsimp only [Lsnd]; linarith)
  refine (norm_withLp_le_add (Gr z₁ - Gr z₂)).trans ?_
  change _ ≤ (Lv + Lsnd) * ‖z₁ - z₂‖
  linarith

/-- Global `HasDerivAt` trajectory existence for `aggSystemRHS` inside `aggInvariantSet K` via
`TauCeti.flowOfLipschitz`, assuming `x ↦ fderiv ℝ (q i) x` is Lipschitz on `K i`. -/
theorem exists_global_traj_aggSystemRHS_of_fderiv_lipschitz
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    (hq_df_lip : ∀ i : Fin N, ∃ Lq : ℝ, ∀ u ∈ K i, ∀ v ∈ K i,
      ‖fderiv ℝ (q i) u - fderiv ℝ (q i) v‖ ≤ Lq * ‖u - v‖) (β₁ β₂ t₀ : ℝ)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))} (hz₀ : z₀ ∈ aggInvariantSet K) :
    ∃ z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
        PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))),
      z t₀ = z₀ ∧ Continuous z ∧ (∀ t ≥ t₀, z t ∈ aggInvariantSet K) ∧
      ∀ t ≥ t₀, HasDerivAt z
        (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ (z t)) t := by
  obtain ⟨C, hLip⟩ := lipschitzWith_aggRetractedSystemRHS h hK_sub hK_ne hK_comp hK_conv
    hq_df_lip β₁ β₂
  let Gr := aggRetractedSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
  let φ := TauCeti.flowOfLipschitz Gr hLip
  let z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) := fun t ↦ φ (t - t₀) z₀
  have hz_t0 : z t₀ = z₀ := by dsimp [z]; rw [sub_self]; exact congrFun φ.map_zero z₀
  obtain ⟨hz₀_x, hz₀_σ⟩ := mem_aggInvariantSet_iff.mp hz₀
  have hzd : ∀ t : ℝ, HasDerivAt z (Gr (z t)) t := fun t ↦ by
    convert (TauCeti.hasDerivAt_flowOfLipschitz hLip z₀ (t - t₀)).scomp t
      ((hasDerivAt_id' t).sub_const t₀) using 1 <;> [rfl; (dsimp [Gr, z, φ]; rw [one_smul])]
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hzd t).continuousAt
  have hx_mem : ∀ t ≥ t₀, (z t).fst ∈ GameTheory.piLpStrategySet K := by
    refine mem_convex_of_hasDerivWithinAt_sub_self (GameTheory.nonempty_piLpStrategySet hK_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hK_comp i).isComplete)
      (GameTheory.convex_piLpStrategySet hK_conv)
      ((WithLp.fstL 2 ℝ _ _).continuous.comp hz_cont).continuousOn (fun t _ ↦ ?_)
      (hz_t0.symm ▸ hz₀_x)
    let pK := GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
      (GameTheory.nonempty_piLpStrategySet hK_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hK_comp i).isComplete)
      (GameTheory.convex_piLpStrategySet hK_conv)
    let x' := pK (z t).fst
    let p := pK (x' - β₁ • aggExtendedMap f q x' (aggConsensusVec (aggTerm q x') + (z t).snd))
    refine ⟨p, GameTheory.hilbertProjection_mem _ _ _ _ _, ?_⟩
    convert ((WithLp.fstL 2 ℝ _ _).hasFDerivAt.comp_hasDerivAt t (hzd t)).hasDerivWithinAt <;> rfl
  let ψ : ℝ → EuclideanSpace ℝ (Fin M) := fun t ↦ ∑ i : Fin N, (z t).snd i
  have hψ_cont : ContinuousOn ψ (Ici t₀) := continuousOn_sum_fin fun i _ ↦
    (PiLp.continuous_apply 2 _ i).comp_continuousOn
      ((WithLp.sndL 2 ℝ _ _).continuous.comp hz_cont).continuousOn
  have hψ_const := hasDerivWithinAt_const_of_hasDerivWithinAt_zero hψ_cont fun t _ ↦ by
    have hσ : HasDerivWithinAt (fun u ↦ (z u).snd) (Gr (z t)).snd (Ici t) t := by
      convert ((WithLp.sndL 2 ℝ _ _).hasFDerivAt.comp_hasDerivAt t (hzd t)).hasDerivWithinAt <;> rfl
    have hsum : HasDerivWithinAt ψ (∑ i : Fin N, (Gr (z t)).snd i) (Ici t) t :=
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hasDerivWithinAt_piLp_iff.mp hσ i
    have h0 : ∑ i : Fin N, (Gr (z t)).snd i = 0 := by
      dsimp only [Gr, aggRetractedSystemRHS, WithLp.toLp_snd]
      simp_rw [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
        sum_aggOutLaplacianAction_eq_zero_of_isWeightBalanced h.hA_bal, smul_zero,
        sum_aggConsensusFDerivDiff_eq_zero hN, add_zero]
    rwa [h0] at hsum
  have hz_inv : ∀ t ≥ t₀, z t ∈ aggInvariantSet K := fun t ht ↦
    mem_aggInvariantSet_iff.mpr ⟨hx_mem t ht, by simpa [ψ, hz_t0, hz₀_σ] using hψ_const t ht⟩
  refine ⟨z, hz_t0, hz_cont, hz_inv, fun t ht ↦ ?_⟩
  have hG_eq : Gr (z t) =
      aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ (z t) := by
    have hproj : GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
        (GameTheory.nonempty_piLpStrategySet hK_ne)
        (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hK_comp i).isComplete)
        (GameTheory.convex_piLpStrategySet hK_conv) (z t).fst = (z t).fst :=
      GameTheory.hilbertProjection_eq_self _ _ _ (hx_mem t ht)
    rw [aggSystemRHS_def]; dsimp only [Gr, aggRetractedSystemRHS]; rw [hproj, aggStepX_def]
  exact hG_eq ▸ hzd t

/-- Global `HasDerivAt` trajectory existence for `aggSystemRHS` inside `aggInvariantSet K` via
`TauCeti.flowOfLipschitz` when `ContDiff ℝ 2 (q i)`. -/
theorem exists_global_traj_aggSystemRHS
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    (hq_c2 : ∀ i : Fin N, ContDiff ℝ 2 (q i)) (β₁ β₂ t₀ : ℝ)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))} (hz₀ : z₀ ∈ aggInvariantSet K) :
    ∃ z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
        PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))),
      z t₀ = z₀ ∧ Continuous z ∧ (∀ t ≥ t₀, z t ∈ aggInvariantSet K) ∧
      ∀ t ≥ t₀, HasDerivAt z
        (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂ (z t)) t := by
  have hq_df_lip : ∀ i : Fin N, ∃ Lq : ℝ, ∀ u ∈ K i, ∀ v ∈ K i,
      ‖fderiv ℝ (q i) u - fderiv ℝ (q i) v‖ ≤ Lq * ‖u - v‖ := fun i ↦ by
    have hc1 : ContDiff ℝ 1 (fderiv ℝ (q i)) := (hq_c2 i).fderiv_right (m := 1) (by norm_num)
    obtain ⟨M_i, hM_i⟩ := (hK_comp i).exists_bound_of_continuousOn
      (hc1.continuous_fderiv one_ne_zero).continuousOn
    let C : NNReal := ⟨max M_i 0, le_max_right _ _⟩
    have hlip := (hK_conv i).lipschitzOnWith_of_nnNorm_fderiv_le (C := C)
      (fun u _ ↦ hc1.differentiable one_ne_zero u)
      (fun u hu ↦ by exact_mod_cast (hM_i u hu).trans (le_max_left _ 0))
    exact ⟨C, fun u hu v hv ↦ by simpa only [dist_eq_norm] using hlip.norm_sub_le hu hv⟩
  exact exists_global_traj_aggSystemRHS_of_fderiv_lipschitz h hN hK_sub hK_ne hK_comp hK_conv
    hq_df_lip β₁ β₂ t₀ hz₀

/-- Global `HasDerivAt` trajectory existence for Algorithm 1 (`aggAlgorithmRHS`)
from any `x₀ ∈ piLpStrategySet K` and `ζ₀` with `∑ i, ζ₀ i = ∑ i, q i (x₀ i)` when
`ContDiff ℝ 2 (q i)`. -/
theorem exists_global_traj_aggAlgorithmRHS
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    (hq_c2 : ∀ i : Fin N, ContDiff ℝ 2 (q i)) (β₁ β₂ t₀ : ℝ)
    {x₀ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {ζ₀ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))}
    (hx₀ : x₀ ∈ GameTheory.piLpStrategySet K)
    (hζ₀ : ∑ i : Fin N, ζ₀ i = ∑ i : Fin N, q i (x₀ i)) :
    ∃ (x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
      (ζ : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))),
      x t₀ = x₀ ∧ ζ t₀ = ζ₀ ∧ Continuous x ∧ Continuous ζ ∧
      (∀ t ≥ t₀, x t ∈ GameTheory.piLpStrategySet K ∧ (N : ℝ)⁻¹ • ∑ i, ζ t i = aggTerm q (x t)) ∧
      ∀ t ≥ t₀, HasDerivAt (fun u ↦ WithLp.toLp 2 (x u, ζ u))
        (aggAlgorithmRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
          (WithLp.toLp 2 (x t, ζ t))) t := by
  let σ₀ := ζ₀ - aggConsensusVec (N := N) (aggTerm q x₀)
  have hσ₀_sum : ∑ i : Fin N, σ₀ i = 0 := by
    simp only [σ₀, PiLp.sub_apply, aggConsensusVec_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, aggTerm_def, hζ₀]
    rw [nsmul_inv_smul_cancel hN, sub_self]
  obtain ⟨z, hz_t0, hz_cont, hz_inv, hzd⟩ := exists_global_traj_aggSystemRHS h hN hK_sub hK_ne
    hK_comp hK_conv hq_c2 β₁ β₂ t₀ (z₀ := WithLp.toLp 2 (x₀, σ₀))
    (mem_aggInvariantSet_iff.mpr ⟨hx₀, hσ₀_sum⟩)
  let x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) := fun t ↦ (z t).fst
  let ζ : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)) :=
    fun t ↦ aggConsensusVec (N := N) (aggTerm q (x t)) + (z t).snd
  have hx_cont : Continuous x := (WithLp.fstL 2 ℝ _ _).continuous.comp hz_cont
  have hQ_cont : Continuous (fun t ↦ aggConsensusVec (N := N) (aggTerm q (x t))) :=
    continuousOn_univ.mp <| continuousOn_aggConsensusVec_aggTerm
      (fun i ↦ (h.hq_c1 i).continuous) hx_cont.continuousOn
  refine ⟨x, ζ, by simp [x, hz_t0], by simp [ζ, x, hz_t0, σ₀], hx_cont,
    hQ_cont.add ((WithLp.sndL 2 ℝ _ _).continuous.comp hz_cont),
    fun t ht ↦ ⟨(mem_aggInvariantSet_iff.mp (hz_inv t ht)).1, ?_⟩, fun t ht ↦ ?_⟩
  · have hσ_t : ∑ i : Fin N, (z t).snd i = 0 := (mem_aggInvariantSet_iff.mp (hz_inv t ht)).2
    have hsum_ζ : ∑ i : Fin N, ζ t i = ∑ i : Fin N, q i (x t i) := by
      simp only [ζ, PiLp.add_apply, aggConsensusVec_apply, Finset.sum_add_distrib,
        hσ_t, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, aggTerm_def]
      exact nsmul_inv_smul_cancel hN _
    rw [aggTerm_def, hsum_ζ]
  · rw [← hasDerivWithinAt_univ]
    refine (hasDerivWithinAt_aggAlgorithmRHS_iff_aggSystemRHS hK_ne
      (fun i ↦ (hK_comp i).isComplete) hK_conv
      (fun i ↦ (h.hq_c1 i).differentiable one_ne_zero (x t i)) (s := Set.univ) (t := t)
      (x := x) (ζ := ζ)).mpr ?_
    have hz_rew : ∀ u, WithLp.toLp 2 (x u, ζ u - aggConsensusVec (aggTerm q (x u))) = z u :=
      fun u ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl (by simp [ζ, x])
    have hz_fun : (fun u ↦ WithLp.toLp 2 (x u, ζ u - aggConsensusVec (aggTerm q (x u)))) = z :=
      funext hz_rew
    rw [hz_fun, hz_rew t]; exact (hzd t ht).hasDerivWithinAt

end ConvergenceAndFlow

end Papers.arxiv_2108_12142
