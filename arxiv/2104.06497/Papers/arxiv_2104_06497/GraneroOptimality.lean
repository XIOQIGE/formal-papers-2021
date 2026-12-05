module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Weak
public import Papers.arxiv_2104_06497.C0SummingBasis
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Granero's Factor-`2` Subspace Optimality Witness

This module formalizes Section 2.4 (`\eqref{14}`) of Chen, Kania, and Ruan,
*Quantifying shrinking and boundedly complete bases* (`arXiv:2104.06497v1`).
For a closed subspace $Y \subseteq X$ and a bounded subset $A \subseteq Y$, Granero's inequality
states that $\mathrm{wck}_Y(A) \le 2\,\mathrm{wck}_X(A)$ and $\mathrm{wk}_Y(A) \le
2\,\mathrm{wk}_X(A)$.
Taking $Y = c_0 = C_0(\mathbb{N}, \mathbb{R})$ embedded isometrically into $X =
\ell^\infty(\mathbb{N}, \mathbb{R})$
and $A = S$ the summing basis of $c_0$, we prove that
$\mathrm{wck}_{c_0}(S) = \mathrm{wk}_{c_0}(S) = 1$ whereas
$\mathrm{wck}_{\ell^\infty}(S) = \mathrm{wk}_{\ell^\infty}(S) = 1/2$, showing that the constant `2`
is optimal.

## Main declarations

* `Papers.«arxiv-2104.06497».c0SubmoduleInfty`,
  `Papers.«arxiv-2104.06497».c0SubmoduleInfty_def`,
  `Papers.«arxiv-2104.06497».isClosed_c0SubmoduleInfty`:
  the canonical isometric copy of `C₀(ℕ, ℝ)` as a closed linear subspace of `lp (fun _ : ℕ ↦ ℝ) ∞`.
* `Papers.«arxiv-2104.06497».weakClusterNoncompactness_c0_summingBasis`,
  `Papers.«arxiv-2104.06497».weakNoncompactness_c0_summingBasis`:
  exact evaluation `wck_{c₀}(S) = 1` and `wk_{c₀}(S) = 1` for the summing basis `S` of `C₀(ℕ, ℝ)`.
* `Papers.«arxiv-2104.06497».weakClusterNoncompactness_lp_infty_summingBasis`,
  `Papers.«arxiv-2104.06497».weakNoncompactness_lp_infty_summingBasis`:
  exact evaluation `wck_{ℓ^∞}(S) = 1 / 2` and `wk_{ℓ^∞}(S) = 1 / 2` in `lp (fun _ : ℕ ↦ ℝ) ∞`.
* `Papers.«arxiv-2104.06497».granero_subspace_factor_two_optimality`:
  combined optimality witness bundling all four weak noncompactness values.

## Source correspondence

* `arXiv:2104.06497v1`, Section 2.4, Eq. `\eqref{14}` (lines 329–333):
  `c0SubmoduleInfty`, `isClosed_c0SubmoduleInfty`,
  `weakClusterNoncompactness_c0_summingBasis`, `weakNoncompactness_c0_summingBasis`,
  `weakClusterNoncompactness_lp_infty_summingBasis`, `weakNoncompactness_lp_infty_summingBasis`,
  `granero_subspace_factor_two_optimality`.
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Function Metric NormedSpace Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

/-- `C₀(ℕ, ℝ)` viewed as a closed linear subspace of `lp (fun _ : ℕ ↦ ℝ) ∞`. -/
@[expose] def c0SubmoduleInfty : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  LinearMap.range (ZeroAtInftyContinuousMap.toLpInfty ℝ).toLinearMap

/-- Definitional unfolding of `c0SubmoduleInfty`. -/
theorem c0SubmoduleInfty_def :
    c0SubmoduleInfty = LinearMap.range (ZeroAtInftyContinuousMap.toLpInfty ℝ).toLinearMap :=
  rfl

/-- The canonical subspace `c0SubmoduleInfty` is closed in `lp (fun _ : ℕ ↦ ℝ) ∞`. -/
theorem isClosed_c0SubmoduleInfty :
    IsClosed (c0SubmoduleInfty : Set (lp (fun _ : ℕ ↦ ℝ) ∞)) := by
  have hrange : (c0SubmoduleInfty : Set (lp (fun _ : ℕ ↦ ℝ) ∞)) =
      Set.range (ZeroAtInftyContinuousMap.toLpInfty ℝ) := by
    rw [c0SubmoduleInfty_def]
    rfl
  rw [hrange]
  exact (ZeroAtInftyContinuousMap.toLpInfty ℝ).isometry.isUniformInducing.isComplete_range.isClosed

private def c0EquivC0SubmoduleInfty : C₀(ℕ, ℝ) ≃ₗᵢ[ℝ] c0SubmoduleInfty :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun f ↦ ⟨ZeroAtInftyContinuousMap.toLpInfty ℝ f, ⟨f, rfl⟩⟩
      map_add' := fun f g ↦ Subtype.ext ((ZeroAtInftyContinuousMap.toLpInfty ℝ).map_add f g)
      map_smul' := fun c f ↦ Subtype.ext ((ZeroAtInftyContinuousMap.toLpInfty ℝ).map_smul c f)
      norm_map' := fun f ↦ (ZeroAtInftyContinuousMap.toLpInfty ℝ).norm_map f }
    (fun ⟨_, f, rfl⟩ ↦ ⟨f, rfl⟩)

private lemma coe_c0EquivC0SubmoduleInfty (f : C₀(ℕ, ℝ)) :
    (c0EquivC0SubmoduleInfty f : lp (fun _ : ℕ ↦ ℝ) ∞) =
      ZeroAtInftyContinuousMap.toLpInfty ℝ f :=
  rfl

private lemma subset_closedBall_range_c0_summingBasis :
    Set.range c0SummingBasis ⊆ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by
  rintro _ ⟨n, rfl⟩
  rw [mem_closedBall_zero_iff, c0SummingBasis_apply, norm_c0SummingVec]

private lemma isBounded_range_c0_summingBasis :
    Bornology.IsBounded (Set.range c0SummingBasis) :=
  Metric.isBounded_closedBall.subset subset_closedBall_range_c0_summingBasis

private lemma isBounded_image_c0_summingBasis :
    Bornology.IsBounded (ZeroAtInftyContinuousMap.toLpInfty ℝ '' Set.range c0SummingBasis) :=
  (ZeroAtInftyContinuousMap.toLpInfty ℝ).toContinuousLinearMap.lipschitzWith.isBounded_image
    isBounded_range_c0_summingBasis

private lemma weakClusterNoncompactness_image_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {A : Set E} (hA : Bornology.IsBounded A) :
    weakClusterNoncompactness ℝ F (e '' A) = weakClusterNoncompactness ℝ E A := by
  let T : E →L[ℝ] F := e.toContinuousLinearEquiv.toContinuousLinearMap
  let Tinv : F →L[ℝ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ T)
  let Q : StrongDual ℝ (StrongDual ℝ F) →L[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ Tinv)
  have hQP (Φ : StrongDual ℝ (StrongDual ℝ E)) : Q (P Φ) = Φ := by
    ext g
    have hcomp : (g.comp Tinv).comp T = g := by ext x; simp [T, Tinv]
    change Φ ((g.comp Tinv).comp T) = Φ g
    rw [hcomp]
  have hPQ (Ψ : StrongDual ℝ (StrongDual ℝ F)) : P (Q Ψ) = Ψ := by
    ext g
    have hcomp : (g.comp T).comp Tinv = g := by ext y; simp [T, Tinv]
    change Ψ ((g.comp T).comp Tinv) = Ψ g
    rw [hcomp]
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact (e.norm_map x).le
  have hTinv_norm : ‖Tinv‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    exact (e.symm.norm_map y).le
  have hP_norm (Φ : StrongDual ℝ (StrongDual ℝ E)) : ‖P Φ‖ ≤ ‖Φ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun g ↦ ?_
    calc ‖P Φ g‖ = ‖Φ (g.comp T)‖ := rfl
      _ ≤ ‖Φ‖ * ‖g.comp T‖ := Φ.le_opNorm _
      _ ≤ ‖Φ‖ * (‖g‖ * ‖T‖) := mul_le_mul_of_nonneg_left (g.opNorm_comp_le T) (norm_nonneg Φ)
      _ ≤ ‖Φ‖ * (‖g‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_norm (norm_nonneg g))
            (norm_nonneg Φ)
      _ = ‖Φ‖ * ‖g‖ := by rw [mul_one]
  have hQ_norm (Ψ : StrongDual ℝ (StrongDual ℝ F)) : ‖Q Ψ‖ ≤ ‖Ψ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Ψ) fun g ↦ ?_
    calc ‖Q Ψ g‖ = ‖Ψ (g.comp Tinv)‖ := rfl
      _ ≤ ‖Ψ‖ * ‖g.comp Tinv‖ := Ψ.le_opNorm _
      _ ≤ ‖Ψ‖ * (‖g‖ * ‖Tinv‖) :=
          mul_le_mul_of_nonneg_left (g.opNorm_comp_le Tinv) (norm_nonneg Ψ)
      _ ≤ ‖Ψ‖ * (‖g‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTinv_norm (norm_nonneg g))
            (norm_nonneg Ψ)
      _ = ‖Ψ‖ * ‖g‖ := by rw [mul_one]
  have hP_iso : Isometry P := AddMonoidHomClass.isometry_of_norm P fun Φ ↦
    le_antisymm (hP_norm Φ) (by simpa only [hQP] using hQ_norm (P Φ))
  let Pw : WeakDual ℝ (StrongDual ℝ E) → WeakDual ℝ (StrongDual ℝ F) :=
    fun φ ↦ StrongDual.toWeakDual (P (WeakDual.toStrongDual φ))
  let Qw : WeakDual ℝ (StrongDual ℝ F) → WeakDual ℝ (StrongDual ℝ E) :=
    fun ψ ↦ StrongDual.toWeakDual (Q (WeakDual.toStrongDual ψ))
  have hPw_cont : Continuous Pw := ContinuousLinearMap.continuous_toWeakDual_precomp_precomp T
  have hQw_cont : Continuous Qw := ContinuousLinearMap.continuous_toWeakDual_precomp_precomp Tinv
  have hP_J (x : E) : P (inclusionInDoubleDual ℝ E x) = inclusionInDoubleDual ℝ F (e x) := by
    ext g; rfl
  have hrange_J : P '' Set.range (inclusionInDoubleDual ℝ E) =
      Set.range (inclusionInDoubleDual ℝ F) := by
    ext Ψ
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (hP_J x).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨inclusionInDoubleDual ℝ E (e.symm y), ⟨e.symm y, rfl⟩,
        by rw [hP_J, e.apply_symm_apply]⟩
  have hclust (u : ℕ → E) :
      P '' weakStarClusterPtsBidual ℝ u = weakStarClusterPtsBidual ℝ (fun n ↦ e (u n)) := by
    ext Ψ
    rw [Set.mem_image, mem_weakStarClusterPtsBidual_iff]
    constructor
    · rintro ⟨Φ, hΦ, rfl⟩
      rw [mem_weakStarClusterPtsBidual_iff] at hΦ
      have hmap := hΦ.continuousAt_comp hPw_cont.continuousAt
      change MapClusterPt (Pw (StrongDual.toWeakDual Φ)) Filter.atTop
        (Pw ∘ fun n ↦ StrongDual.toWeakDual (inclusionInDoubleDual ℝ E (u n))) at hmap
      simpa only [Pw, Function.comp_def, StrongDual.toStrongDual_toWeakDual, hP_J] using hmap
    · intro hΨ
      refine ⟨Q Ψ, ?_, hPQ Ψ⟩
      rw [mem_weakStarClusterPtsBidual_iff]
      have hmap := hΨ.continuousAt_comp hQw_cont.continuousAt
      have heq : (fun n ↦ StrongDual.toWeakDual (inclusionInDoubleDual ℝ E (u n))) =
          Qw ∘ fun n ↦ StrongDual.toWeakDual (inclusionInDoubleDual ℝ F (e (u n))) := by
        ext n
        apply WeakDual.toStrongDual.injective
        ext g
        change g (u n) = Q (inclusionInDoubleDual ℝ F (e (u n))) g
        change g (u n) = g (Tinv (e (u n)))
        simp [Tinv]
      have hsymm : Qw (StrongDual.toWeakDual Ψ) = StrongDual.toWeakDual (Q Ψ) := by
        dsimp only [Qw]
        rw [StrongDual.toStrongDual_toWeakDual]
      rw [heq]
      rwa [hsymm] at hmap
  have hinf_eq (u : ℕ → E) :
      Metric.infSetDist (weakStarClusterPtsBidual ℝ u) (Set.range (inclusionInDoubleDual ℝ E)) =
        Metric.infSetDist (weakStarClusterPtsBidual ℝ (fun n ↦ e (u n)))
          (Set.range (inclusionInDoubleDual ℝ F)) := by
    rw [← hclust u, ← hrange_J, Metric.infSetDist_def, Metric.infSetDist_def]
    simp only [Set.image_image, Metric.infDist_image hP_iso]
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have heA_bdd : Bornology.IsBounded (e '' A) := T.lipschitzWith.isBounded_image hA
  refine le_antisymm ?_ ?_
  · rw [weakClusterNoncompactness_def, weakClusterNoncompactness_def]
    refine csSup_le ⟨_, fun _ ↦ e x₀, fun _ ↦ ⟨x₀, hx₀, rfl⟩, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    choose u hu huv using hv
    have hv_eq : v = fun n ↦ e (u n) := funext fun n ↦ (huv n).symm
    rw [hv_eq, ← hinf_eq u]
    refine le_csSup ?_ ⟨u, hu, rfl⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
    refine ⟨max R 0, ?_⟩
    rintro _ ⟨u', hu', rfl⟩
    obtain ⟨Φ, hΦ⟩ := nonempty_weakStarClusterPtsBidual (𝕜 := ℝ) hA hu'
    have hΦA := weakStarClusterPtsBidual_subset_weakStarClosureBidual hu' hΦ
    exact (Metric.infSetDist_le_dist_of_mem hΦ (Set.mem_range.mpr ⟨0, map_zero _⟩)).trans
      ((dist_zero_right Φ).trans_le
        ((norm_le_of_mem_weakStarClosureBidual hR hΦA).trans (le_max_left R 0)))
  · rw [weakClusterNoncompactness_def, weakClusterNoncompactness_def]
    refine csSup_le ⟨_, fun _ ↦ x₀, fun _ ↦ hx₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [hinf_eq u]
    refine le_csSup ?_ ⟨fun n ↦ e (u n), fun n ↦ ⟨u n, hu n, rfl⟩, rfl⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp heA_bdd
    refine ⟨max R 0, ?_⟩
    rintro _ ⟨v', hv', rfl⟩
    obtain ⟨Ψ, hΨ⟩ := nonempty_weakStarClusterPtsBidual (𝕜 := ℝ) heA_bdd hv'
    have hΨA := weakStarClusterPtsBidual_subset_weakStarClosureBidual hv' hΨ
    exact (Metric.infSetDist_le_dist_of_mem hΨ (Set.mem_range.mpr ⟨0, map_zero _⟩)).trans
      ((dist_zero_right Ψ).trans_le
        ((norm_le_of_mem_weakStarClosureBidual hR hΨA).trans (le_max_left R 0)))

private lemma weakClusterNoncompactness_c0_summingBasis_ge_one :
    1 ≤ weakClusterNoncompactness ℝ C₀(ℕ, ℝ) (Set.range c0SummingBasis) := by
  let u : ℕ → C₀(ℕ, ℝ) := c0SummingBasis
  have hu (n : ℕ) : u n ∈ Set.range c0SummingBasis := ⟨n, rfl⟩
  have hcl_ne : (weakStarClusterPtsBidual ℝ u).Nonempty :=
    nonempty_weakStarClusterPtsBidual isBounded_range_c0_summingBasis hu
  have hbound : 1 ≤ Metric.infSetDist (weakStarClusterPtsBidual ℝ u)
      (Set.range (inclusionInDoubleDual ℝ C₀(ℕ, ℝ))) := by
    refine (Metric.le_infSetDist_iff hcl_ne (Set.range_nonempty _)).mpr ?_
    rintro Φ hΦ _ ⟨x, rfl⟩
    have hΦ_eval (k : ℕ) : Φ (ZeroAtInftyContinuousMap.evalCLM ℝ k) = 1 := by
      have hlim : Tendsto (fun n ↦ ZeroAtInftyContinuousMap.evalCLM ℝ k (u n))
          Filter.atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop k] with n hn
        simp [u, hn]
      have hcl : MapClusterPt (Φ (ZeroAtInftyContinuousMap.evalCLM ℝ k)) Filter.atTop
          (fun n ↦ ZeroAtInftyContinuousMap.evalCLM ℝ k (u n)) :=
        hΦ.continuousAt_comp (WeakDual.eval_continuous _).continuousAt
      exact eq_of_nhds_neBot (ClusterPt.mono hcl hlim)
    have hx0 : Tendsto (⇑x : ℕ → ℝ) Filter.atTop (𝓝 0) := by
      simpa only [Nat.cofinite_eq_atTop] using x.tendsto_cofinite
    have hlim_norm : Tendsto (fun k ↦ |1 - x k|) Filter.atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hx0
      rw [sub_zero] at h1
      simpa only [abs_one] using h1.abs
    have hle_k (k : ℕ) : |1 - x k| ≤ dist Φ (inclusionInDoubleDual ℝ C₀(ℕ, ℝ) x) := by
      let ev : StrongDual ℝ C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.evalCLM ℝ k
      have hev_norm : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
        rw [one_mul]
        dsimp only [ev]
        rw [ZeroAtInftyContinuousMap.evalCLM_apply]
        exact ZeroAtInftyContinuousMap.norm_coe_le_norm y k
      have heval : |(Φ - inclusionInDoubleDual ℝ C₀(ℕ, ℝ) x) ev| = |1 - x k| := by
        rw [_root_.sub_apply, dual_def, hΦ_eval k]
        dsimp only [ev]
        rw [ZeroAtInftyContinuousMap.evalCLM_apply]
      rw [dist_eq_norm, ← heval]
      exact (Φ - inclusionInDoubleDual ℝ C₀(ℕ, ℝ) x).unit_le_opNorm ev hev_norm
    exact le_of_tendsto hlim_norm (Eventually.of_forall hle_k)
  refine hbound.trans ?_
  rw [weakClusterNoncompactness_def]
  refine le_csSup ?_ ⟨u, hu, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨Φ, hΦ⟩ := nonempty_weakStarClusterPtsBidual (𝕜 := ℝ) isBounded_range_c0_summingBasis hv
  have hΦA := weakStarClusterPtsBidual_subset_weakStarClosureBidual hv hΦ
  exact (Metric.infSetDist_le_dist_of_mem hΦ (Set.mem_range.mpr ⟨0, map_zero _⟩)).trans
    ((dist_zero_right Φ).trans_le
      (norm_le_of_mem_weakStarClosureBidual
        (fun y hy ↦ mem_closedBall_zero_iff.mp (subset_closedBall_range_c0_summingBasis hy)) hΦA))

/-- In `C₀(ℕ, ℝ)`, the summing basis `S = Set.range c0SummingBasis` satisfies
`weakClusterNoncompactness ℝ C₀(ℕ, ℝ) S = 1`. -/
theorem weakClusterNoncompactness_c0_summingBasis :
    weakClusterNoncompactness ℝ C₀(ℕ, ℝ) (Set.range c0SummingBasis) = 1 := by
  refine le_antisymm ?_ weakClusterNoncompactness_c0_summingBasis_ge_one
  calc weakClusterNoncompactness ℝ C₀(ℕ, ℝ) (Set.range c0SummingBasis)
      ≤ weakNoncompactness ℝ C₀(ℕ, ℝ) (Set.range c0SummingBasis) :=
        weakClusterNoncompactness_le_weakNoncompactness isBounded_range_c0_summingBasis
    _ ≤ weakNoncompactness ℝ C₀(ℕ, ℝ) (Metric.closedBall 0 1) :=
        weakNoncompactness_mono subset_closedBall_range_c0_summingBasis Metric.isBounded_closedBall
    _ ≤ 1 := weakNoncompactness_closedBall_zero_one_le_one ℝ C₀(ℕ, ℝ)

/-- In `C₀(ℕ, ℝ)`, the summing basis `S = Set.range c0SummingBasis` satisfies
`weakNoncompactness ℝ C₀(ℕ, ℝ) S = 1`. -/
theorem weakNoncompactness_c0_summingBasis :
    weakNoncompactness ℝ C₀(ℕ, ℝ) (Set.range c0SummingBasis) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (weakNoncompactness_mono subset_closedBall_range_c0_summingBasis
      Metric.isBounded_closedBall).trans
      (weakNoncompactness_closedBall_zero_one_le_one ℝ C₀(ℕ, ℝ))
  · exact weakClusterNoncompactness_c0_summingBasis.symm.trans_le
      (weakClusterNoncompactness_le_weakNoncompactness isBounded_range_c0_summingBasis)

private lemma weakNoncompactness_lp_infty_summingBasis_le_half :
    weakNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)
      (ZeroAtInftyContinuousMap.toLpInfty ℝ '' Set.range c0SummingBasis) ≤ 1 / 2 := by
  let S : Set C₀(ℕ, ℝ) := Set.range c0SummingBasis
  let A : Set (lp (fun _ : ℕ ↦ ℝ) ∞) := ZeroAtInftyContinuousMap.toLpInfty ℝ '' S
  let h : lp (fun _ : ℕ ↦ ℝ) ∞ := (1 / 2 : ℝ) • (1 : lp (fun _ : ℕ ↦ ℝ) ∞)
  have hA_ball : A ⊆ Metric.closedBall h (1 / 2) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine lp.norm_le_of_forall_le (by norm_num) fun k ↦ ?_
    have hk : (ZeroAtInftyContinuousMap.toLpInfty ℝ (c0SummingBasis n) - h) k =
        (if k ≤ n then (1 : ℝ) else 0) - 1 / 2 := by
      rw [lp.coeFn_sub, Pi.sub_apply, ZeroAtInftyContinuousMap.toLpInfty_apply (𝕜 := ℝ),
        c0SummingBasis_apply, c0SummingVec_apply]
      simp only [h, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.infty_coeFn_one, Pi.one_apply,
        mul_one]
    rw [hk, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hclosure_sub : weakStarClosureBidual ℝ A ⊆
      Metric.closedBall (inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) h) (1 / 2) :=
    (weakStarClosureBidual_mono hA_ball).trans_eq
      (weakStarClosureBidual_closedBall (𝕜 := ℝ) h (1 / 2))
  have hAne : (weakStarClosureBidual ℝ A).Nonempty :=
    ⟨inclusionInDoubleDual ℝ _ (ZeroAtInftyContinuousMap.toLpInfty ℝ (c0SummingBasis 0)),
      subset_weakStarClosureBidual
        ⟨ZeroAtInftyContinuousMap.toLpInfty ℝ (c0SummingBasis 0),
          ⟨c0SummingBasis 0, ⟨0, rfl⟩, rfl⟩, rfl⟩⟩
  rw [weakNoncompactness_def, Metric.directedHausdorffDist_def]
  refine csSup_le (hAne.image _) ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact (Metric.infDist_le_dist_of_mem (Set.mem_range.mpr ⟨h, rfl⟩)).trans
    (Metric.mem_closedBall.mp (hclosure_sub hΦ))

private lemma half_le_weakClusterNoncompactness_lp_infty_summingBasis :
    1 / 2 ≤ weakClusterNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)
      (ZeroAtInftyContinuousMap.toLpInfty ℝ '' Set.range c0SummingBasis) := by
  let S : Set C₀(ℕ, ℝ) := Set.range c0SummingBasis
  let S_sub : Set c0SubmoduleInfty := c0EquivC0SubmoduleInfty '' S
  have hS_sub_bdd : Bornology.IsBounded S_sub :=
    c0EquivC0SubmoduleInfty.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith
      |>.isBounded_image isBounded_range_c0_summingBasis
  have himg_eq : (((↑) : c0SubmoduleInfty → lp (fun _ : ℕ ↦ ℝ) ∞) '' S_sub) =
      ZeroAtInftyContinuousMap.toLpInfty ℝ '' S := by
    rw [Set.image_image]
    simp only [coe_c0EquivC0SubmoduleInfty]
  have hwck_eq : weakClusterNoncompactness ℝ c0SubmoduleInfty S_sub = 1 := by
    rw [weakClusterNoncompactness_image_linearIsometryEquiv c0EquivC0SubmoduleInfty
      isBounded_range_c0_summingBasis]
    exact weakClusterNoncompactness_c0_summingBasis
  have hgran := weakClusterNoncompactness_le_two_mul_image_subtype hS_sub_bdd
  rw [hwck_eq, himg_eq] at hgran
  linarith

/-- In `ℓ^∞(ℕ, ℝ)`, the isometric image of the summing basis of `C₀(ℕ, ℝ)` satisfies
`weakClusterNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) (toLpInfty ℝ '' S) = 1 / 2`. -/
theorem weakClusterNoncompactness_lp_infty_summingBasis :
    weakClusterNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)
      (ZeroAtInftyContinuousMap.toLpInfty ℝ '' Set.range c0SummingBasis) = 1 / 2 :=
  le_antisymm
    ((weakClusterNoncompactness_le_weakNoncompactness isBounded_image_c0_summingBasis).trans
      weakNoncompactness_lp_infty_summingBasis_le_half)
    half_le_weakClusterNoncompactness_lp_infty_summingBasis

/-- In `ℓ^∞(ℕ, ℝ)`, the isometric image of the summing basis of `C₀(ℕ, ℝ)` satisfies
`weakNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) (toLpInfty ℝ '' S) = 1 / 2`, demonstrating
sharpness of the factor `2` in Granero's subspace inequality. -/
theorem weakNoncompactness_lp_infty_summingBasis :
    weakNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)
      (ZeroAtInftyContinuousMap.toLpInfty ℝ '' Set.range c0SummingBasis) = 1 / 2 :=
  le_antisymm weakNoncompactness_lp_infty_summingBasis_le_half
    (weakClusterNoncompactness_lp_infty_summingBasis.symm.trans_le
      (weakClusterNoncompactness_le_weakNoncompactness isBounded_image_c0_summingBasis))

/-- Granero's factor-`2` subspace optimality witness on the summing basis `S` of `C₀(ℕ, ℝ)`
inside `ℓ^∞(ℕ, ℝ)`: `wck_{c₀}(S) = wk_{c₀}(S) = 1` while `wck_{ℓ^∞}(S) = wk_{ℓ^∞}(S) = 1 / 2`. -/
theorem granero_subspace_factor_two_optimality :
    weakClusterNoncompactness ℝ C₀(ℕ, ℝ) (Set.range c0SummingBasis) = 1 ∧
    weakNoncompactness ℝ C₀(ℕ, ℝ) (Set.range c0SummingBasis) = 1 ∧
    weakClusterNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)
      (ZeroAtInftyContinuousMap.toLpInfty ℝ '' Set.range c0SummingBasis) = 1 / 2 ∧
    weakNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)
      (ZeroAtInftyContinuousMap.toLpInfty ℝ '' Set.range c0SummingBasis) = 1 / 2 :=
  ⟨weakClusterNoncompactness_c0_summingBasis,
    weakNoncompactness_c0_summingBasis,
    weakClusterNoncompactness_lp_infty_summingBasis,
    weakNoncompactness_lp_infty_summingBasis⟩

end

end Papers.arxiv_2104_06497
