module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Infinite Compositions
   and Complex Dynamics; Generalizing Schr\"{o}der and Abel Functions", arXiv:2108.13519,
   https://arxiv.org/abs/2108.13519. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Conformal.NormalFamilies
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Infinite Right-Compositions of Holomorphic Functions

This module defines finite and infinite right-compositions
$\Omega_{j=1}^n H_j(s, z) \bullet z = H_1(s, H_2(s, \dots H_n(s, z)))$ and proves Theorem 2.1 of
Nixon (`arXiv:2108.13519`): if holomorphic maps $H_j : \mathcal{S} \times
\mathcal{G} \to \mathcal{G}$ satisfy $\sum_{j=1}^\infty \sup_{s \in \mathcal{S}, z \in \mathcal{N}}
\|H_j(s, z) - A\| < \infty$ for some $A \in \mathcal{G}$ and every compact $\mathcal{N} \subseteq
\mathcal{G}$, then the finite right-compositions converge to a holomorphic limit $H(s) \in
\mathcal{G}$ independent of $z$ (locally uniformly on $\mathcal{S} \times \mathcal{G}$, and
globally uniformly on $\mathcal{S} \times \mathcal{N}$ whenever the initial maps stay relatively
compact inside $\mathcal{G}$).

## Main declarations

* `omegaComp`: finite right-composition `g 0 (g 1 (... (g (n - 1) z)))` of a sequence `g`.
* `omegaCompParam`: parametric finite right-composition `omegaComp (fun j z ↦ H j s z) n z`.
* `omegaCompLimit`: limit of `omegaCompParam H n s z₀` as `n → ∞`.
* `infiniteComposition_tendstoUniformlyOn_of_relCompact`: uniform convergence on `S ×ˢ N` when
  finite prefix images stay relatively compact inside `G`.
* `infiniteComposition_tendstoLocallyUniformlyOn_and_differentiableOn`: Theorem 2.1,
  establishing locally uniform convergence on `S ×ˢ G`, target invariance in
  `G`, holomorphy on `S`, and the outer shift identity `H(s) = H_0(s, H'(s))`.
* `infiniteComposition_not_tendstoUniformlyOn_without_relCompact`: genuine-carrier counterexample
  showing that global uniformity on `S ×ˢ N` fails without relative compactness of step images.

## Source correspondence

* `main.tex`, Section 2, Theorem 2.1 (`\label{thmA}`, lines 96–110).

## Formalization Notes

* In Section 2, Theorem 2.1 (`\label{thmA}`, lines 96–110 of `arXiv:2108.13519`), convergence is
  stated to be uniform over $s \in \mathcal{S}$ and $z \in \mathcal{N}$ for every compact
  $\mathcal{N} \subset \mathcal{G}$, even when $\mathcal{S}$ is noncompact and step images
  $H_j(\mathcal{S} \times \mathcal{K})$ approach $\partial \mathcal{G}$. Locally uniform
  convergence on $\mathcal{S} \times \mathcal{G}$ holds unconditionally
  (`infiniteComposition_tendstoLocallyUniformlyOn_and_differentiableOn`), and global uniform
  convergence on $\mathcal{S} \times \mathcal{N}$ holds whenever each $H_j$ maps $\mathcal{S}
  \times \mathcal{K}$ into a compact subset of $\mathcal{G}$
  (`infiniteComposition_tendstoUniformlyOn_of_relCompact`). Without relative compactness, global
  uniformity on $\mathcal{S} \times \mathcal{N}$ can fail
  (`infiniteComposition_not_tendstoUniformlyOn_without_relCompact`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2108_13519

/-- Finite right-composition $\Omega_{j=0}^{n-1} g_j \bullet z = g_0(g_1(\dots g_{n-1}(z)))$
of a sequence of self-maps `g : ℕ → α → α`. -/
def omegaComp {α : Type*} (g : ℕ → α → α) : ℕ → α → α
  | 0, z => z
  | n + 1, z => g 0 (omegaComp (fun k ↦ g (k + 1)) n z)

@[simp]
theorem omegaComp_zero {α : Type*} (g : ℕ → α → α) (z : α) : omegaComp g 0 z = z := by
  simp [omegaComp]

@[simp]
theorem omegaComp_succ {α : Type*} (g : ℕ → α → α) (n : ℕ) (z : α) :
    omegaComp g (n + 1) z = g 0 (omegaComp (fun k ↦ g (k + 1)) n z) := by
  simp [omegaComp]

/-- Appending one more map at the innermost position of `omegaComp`. -/
theorem omegaComp_succ_right {α : Type*} (g : ℕ → α → α) (n : ℕ) (z : α) :
    omegaComp g (n + 1) z = omegaComp g n (g n z) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [omegaComp_succ, ih (fun k ↦ g (k + 1)), ← omegaComp_succ g n (g (n + 1) z)]

/-- Parametric finite right-composition $\Omega_{j=0}^{n-1} H_j(s, z) \bullet z$. -/
def omegaCompParam {α β : Type*} (H : ℕ → β → α → α) (n : ℕ) (s : β) (z : α) : α :=
  omegaComp (fun j w ↦ H j s w) n z

theorem omegaCompParam_def {α β : Type*} (H : ℕ → β → α → α) (n : ℕ) (s : β) (z : α) :
    omegaCompParam H n s z = omegaComp (fun j w ↦ H j s w) n z := by
  unfold omegaCompParam; rfl

@[simp]
theorem omegaCompParam_zero {α β : Type*} (H : ℕ → β → α → α) (s : β) (z : α) :
    omegaCompParam H 0 s z = z := by
  simp [omegaCompParam_def]

@[simp]
theorem omegaCompParam_succ {α β : Type*} (H : ℕ → β → α → α) (n : ℕ) (s : β) (z : α) :
    omegaCompParam H (n + 1) s z = H 0 s (omegaCompParam (fun j ↦ H (j + 1)) n s z) := by
  simp [omegaCompParam_def]

theorem omegaCompParam_succ_right {α β : Type*} (H : ℕ → β → α → α) (n : ℕ) (s : β) (z : α) :
    omegaCompParam H (n + 1) s z = omegaCompParam H n s (H n s z) :=
  omegaComp_succ_right (fun j w ↦ H j s w) n z

/-- Invariance of a set `G` under `omegaComp` when every step `g j` maps `G` into `G`. -/
theorem omegaComp_mapsTo {α : Type*} {g : ℕ → α → α} {G : Set α}
    (hg : ∀ j, MapsTo (g j) G G) (n : ℕ) : MapsTo (omegaComp g n) G G := by
  induction n generalizing g with
  | zero => exact mapsTo_id G
  | succ n ih =>
    intro z hz
    rw [omegaComp_succ]
    exact hg 0 (ih (fun k ↦ hg (k + 1)) hz)

/-- Holomorphy of finite right-compositions `(s, z) ↦ omegaCompParam H n s z` on `S ×ˢ G`. -/
theorem omegaCompParam_differentiableOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S : Set V} {G : Set ℂ} {H : ℕ → V → ℂ → ℂ}
    (hH_diff : ∀ j, DifferentiableOn ℂ (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hH_maps : ∀ j, MapsTo (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G) G) (n : ℕ) :
    DifferentiableOn ℂ (fun p : V × ℂ ↦ omegaCompParam H n p.1 p.2) (S ×ˢ G) := by
  induction n generalizing H with
  | zero =>
    simpa [omegaCompParam_zero] using differentiableOn_snd
  | succ n ih =>
    have htail :
        DifferentiableOn ℂ (fun p : V × ℂ ↦ omegaCompParam (fun j ↦ H (j + 1)) n p.1 p.2)
          (S ×ˢ G) :=
      ih (fun j ↦ hH_diff (j + 1)) (fun j ↦ hH_maps (j + 1))
    have hpair :
        DifferentiableOn ℂ
          (fun p : V × ℂ ↦ (p.1, omegaCompParam (fun j ↦ H (j + 1)) n p.1 p.2)) (S ×ˢ G) :=
      differentiableOn_fst.prodMk htail
    have hmaps :
        MapsTo (fun p : V × ℂ ↦ (p.1, omegaCompParam (fun j ↦ H (j + 1)) n p.1 p.2))
          (S ×ˢ G) (S ×ˢ G) := by
      intro p hp
      have hstep : ∀ j, MapsTo (fun z ↦ H (j + 1) p.1 z) G G := by
        intro j z hz
        exact hH_maps (j + 1) (show (p.1, z) ∈ S ×ˢ G from ⟨hp.1, hz⟩)
      exact ⟨hp.1, omegaComp_mapsTo hstep n hp.2⟩
    intro p hp
    have hcomp := (hH_diff 0 (p.1, omegaCompParam (fun j ↦ H (j + 1)) n p.1 p.2) (hmaps hp)).comp
      p (hpair p hp) hmaps
    simp_rw [omegaCompParam_succ]
    convert hcomp
    rfl

/-- Limit of the finite right-composition `omegaCompParam H n s z₀` as `n → ∞`. -/
noncomputable def omegaCompLimit {α β : Type*} [TopologicalSpace α] [Nonempty α]
    (H : ℕ → β → α → α) (s : β) (z₀ : α) : α :=
  limUnder atTop (fun n ↦ omegaCompParam H n s z₀)

theorem omegaCompLimit_def {α β : Type*} [TopologicalSpace α] [Nonempty α]
    (H : ℕ → β → α → α) (s : β) (z₀ : α) :
    omegaCompLimit H s z₀ = limUnder atTop (fun n ↦ omegaCompParam H n s z₀) := by
  unfold omegaCompLimit; rfl

private lemma exists_radius_closedBall_subset {G : Set ℂ} (hG : IsOpen G) {A : ℂ} (hA : A ∈ G) :
    ∃ r : ℝ, 0 < r ∧ closedBall A (2 * r) ⊆ G := by
  obtain ⟨R, hR, hRG⟩ := Metric.isOpen_iff.mp hG A hA
  refine ⟨R / 4, by positivity, ?_⟩
  exact (closedBall_subset_ball (by linarith)).trans hRG

private lemma slice_differentiableOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S : Set V} {G : Set ℂ} {f : V → ℂ → ℂ}
    (hf : DifferentiableOn ℂ (fun p : V × ℂ ↦ f p.1 p.2) (S ×ˢ G)) {s : V} (hs : s ∈ S) :
    DifferentiableOn ℂ (fun w ↦ f s w) G := by
  intro w hw
  have h1 : DifferentiableWithinAt ℂ (fun w' : ℂ ↦ (s, w')) G w :=
    (differentiableAt_const s |>.prodMk differentiableAt_id).differentiableWithinAt
  exact (hf (s, w) ⟨hs, hw⟩).comp w h1 (fun x hx ↦ ⟨hs, hx⟩)

private lemma tail_contraction_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S : Set V} {G : Set ℂ} (hG : IsOpen G)
    {H : ℕ → V → ℂ → ℂ} (hH_diff : ∀ j, DifferentiableOn ℂ (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    {A : ℂ} {r : ℝ} (hr : 0 < r) (hball : closedBall A (2 * r) ⊆ G)
    {J : ℕ} (hsmall : ∀ j ≥ J, ∀ s ∈ S, ∀ w ∈ closedBall A (2 * r), ‖H j s w - A‖ ≤ r / 2) :
    ∀ (m : ℕ) {K : ℕ}, J ≤ K → ∀ {s : V}, s ∈ S →
      (∀ {z : ℂ}, z ∈ ball A r →
        omegaCompParam (fun k ↦ H (K + k)) m s z ∈ ball A r) ∧
      (∀ {z₁ z₂ : ℂ}, z₁ ∈ ball A r → z₂ ∈ ball A r →
        dist (omegaCompParam (fun k ↦ H (K + k)) m s z₁)
          (omegaCompParam (fun k ↦ H (K + k)) m s z₂) ≤ (1 / 2 : ℝ) ^ m * dist z₁ z₂) := by
  intro m
  induction m with
  | zero =>
    intro K _ s _
    refine ⟨fun hz ↦ hz, fun _ _ ↦ by simp⟩
  | succ m ih =>
    intro K hJK s hs
    obtain ⟨ih_mem, ih_dist⟩ := ih (Nat.le_succ_of_le hJK) hs
    have hshift : (fun k ↦ H (K + (k + 1))) = (fun k ↦ H (K + 1 + k)) := by
      ext k w
      ring_nf
    have hdiff_K : DifferentiableOn ℂ (fun w ↦ H K s w - A) G :=
      (slice_differentiableOn (hH_diff K) hs).sub (differentiableOn_const A)
    have hlip_K : ∀ {u v : ℂ}, u ∈ ball A r → v ∈ ball A r →
        dist (H K s u) (H K s v) ≤ (1 / 2 : ℝ) * dist u v := by
      intro u v hu hv
      have hsub : dist ((fun w ↦ H K s w - A) u) ((fun w ↦ H K s w - A) v) ≤
          (r / 2) / r * dist u v :=
        TauCeti.dist_le_of_forall_mem_closedBall_two_mul_norm_le hG hdiff_K hr hball
          (fun w hw ↦ hsmall K hJK s hs w hw) hu hv
      have hdiv : (r / 2) / r = 1 / 2 := by field_simp
      simpa [dist_eq_norm, hdiv] using hsub
    constructor
    · intro z hz
      rw [omegaCompParam_succ, hshift]
      have hw1 : omegaCompParam (fun k ↦ H (K + 1 + k)) m s z ∈ ball A r := ih_mem hz
      rw [mem_ball, dist_eq_norm]
      have hle := hsmall K hJK s hs (omegaCompParam (fun k ↦ H (K + 1 + k)) m s z)
        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw1))
      simp only [Nat.add_zero] at hle ⊢
      linarith
    · intro z₁ z₂ hz₁ hz₂
      rw [omegaCompParam_succ, omegaCompParam_succ, hshift]
      have hw1 : omegaCompParam (fun k ↦ H (K + 1 + k)) m s z₁ ∈ ball A r := ih_mem hz₁
      have hw2 : omegaCompParam (fun k ↦ H (K + 1 + k)) m s z₂ ∈ ball A r := ih_mem hz₂
      simp only [Nat.add_zero]
      calc
        dist (H K s (omegaCompParam (fun k ↦ H (K + 1 + k)) m s z₁))
            (H K s (omegaCompParam (fun k ↦ H (K + 1 + k)) m s z₂))
          ≤ (1 / 2 : ℝ) * dist (omegaCompParam (fun k ↦ H (K + 1 + k)) m s z₁)
              (omegaCompParam (fun k ↦ H (K + 1 + k)) m s z₂) := hlip_K hw1 hw2
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * dist z₁ z₂) :=
            mul_le_mul_of_nonneg_left (ih_dist hz₁ hz₂) (by positivity)
        _ = (1 / 2 : ℝ) ^ (m + 1) * dist z₁ z₂ := by ring

private lemma omegaCompParam_split {α β : Type*} (H : ℕ → β → α → α) (J m : ℕ) (s : β) (z : α) :
    omegaCompParam H (J + m) s z =
      omegaCompParam H J s (omegaCompParam (fun k ↦ H (J + k)) m s z) := by
  induction J generalizing H with
  | zero => simp
  | succ J ih =>
    have h1 : J + 1 + m = J + m + 1 := by omega
    rw [h1, omegaCompParam_succ, omegaCompParam_succ, ih (fun j ↦ H (j + 1))]
    have h2 : (fun k ↦ H (J + 1 + k)) = (fun k ↦ H (J + k + 1)) := by
      ext k w
      ring_nf
    rw [h2]

private lemma single_step_uniform_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S : Set V} {G : Set ℂ} (hG : IsOpen G)
    {f : V → ℂ → ℂ} (hf_diff : DifferentiableOn ℂ (fun p : V × ℂ ↦ f p.1 p.2) (S ×ˢ G))
    {A : ℂ} {K : Set ℂ} (hK_sub : K ⊆ G) (hK_comp : IsCompact K)
    (hM : ∀ K' ⊆ G, IsCompact K' → ∃ M' ≥ 0, ∀ s ∈ S, ∀ w ∈ K', ‖f s w - A‖ ≤ M') :
    ∃ L ≥ 0, ∀ s ∈ S, ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist (f s z₁) (f s z₂) ≤ L * dist z₁ z₂ := by
  by_cases hKe : K = ∅
  · subst hKe
    exact ⟨0, le_rfl, fun _ _ _ h ↦ False.elim h⟩
  · obtain ⟨δ, hδ, hδG⟩ := hK_comp.exists_thickening_subset_open hG hK_sub
    let K' : Set ℂ := closure (thickening (3 * δ / 4) K)
    have hK'_comp : IsCompact K' := (hK_comp.isBounded.thickening).isCompact_closure
    have hK'_sub : K' ⊆ G := by
      intro w hw
      rw [Metric.mem_closure_iff] at hw
      obtain ⟨w', hw', hww'⟩ := hw (δ / 8) (by positivity)
      rw [mem_thickening_iff] at hw'
      obtain ⟨x, hx, hw'x⟩ := hw'
      refine hδG ?_
      rw [mem_thickening_iff]
      exact ⟨x, hx, lt_of_le_of_lt (dist_triangle w w' x) (by linarith)⟩
    obtain ⟨M', _, hM'⟩ := hM K' hK'_sub hK'_comp
    let r : ℝ := δ / 4
    have hr : 0 < r := by positivity
    refine ⟨max (M' / r) (2 * M' / r), by positivity, ?_⟩
    intro s hs z₁ hz₁ z₂ hz₂
    have hdiff_s : DifferentiableOn ℂ (fun w ↦ f s w - A) G :=
      (slice_differentiableOn hf_diff hs).sub (differentiableOn_const A)
    have hz₁_K' : z₁ ∈ K' := subset_closure (self_subset_thickening (by positivity) K hz₁)
    have hz₂_K' : z₂ ∈ K' := subset_closure (self_subset_thickening (by positivity) K hz₂)
    by_cases hclose : dist z₁ z₂ < r
    · have hball2 : closedBall z₁ (2 * r) ⊆ K' := by
        intro w hw
        rw [mem_closedBall] at hw
        refine subset_closure ?_
        rw [mem_thickening_iff]
        have h2r : 2 * r = δ / 2 := by ring
        rw [h2r] at hw
        exact ⟨z₁, hz₁, lt_of_le_of_lt hw (by linarith)⟩
      have hsub := TauCeti.dist_le_of_forall_mem_closedBall_two_mul_norm_le hG hdiff_s hr
        (hball2.trans hK'_sub) (fun w hw ↦ hM' s hs w (hball2 hw))
        (mem_ball_self hr) (mem_ball.mpr (by simpa [dist_comm] using hclose))
      have hd : dist (f s z₁) (f s z₂) ≤ (M' / r) * dist z₁ z₂ := by
        simpa [dist_eq_norm] using hsub
      exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · push Not at hclose
      have htri : dist (f s z₁) (f s z₂) ≤ 2 * M' := by
        calc
          dist (f s z₁) (f s z₂) ≤ dist (f s z₁) A + dist A (f s z₂) := dist_triangle _ _ _
          _ = ‖f s z₁ - A‖ + ‖f s z₂ - A‖ := by simp [dist_eq_norm, norm_sub_rev]
          _ ≤ M' + M' := add_le_add (hM' s hs z₁ hz₁_K') (hM' s hs z₂ hz₂_K')
          _ = 2 * M' := by ring
      have hmul : 2 * M' ≤ (2 * M' / r) * dist z₁ z₂ := by
        calc
          2 * M' = (2 * M' / r) * r := (div_mul_cancel₀ _ hr.ne').symm
          _ ≤ (2 * M' / r) * dist z₁ z₂ := mul_le_mul_of_nonneg_left hclose (by positivity)
      exact htri.trans (hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

private lemma finite_prefix_image_compact {V : Type*}
    {S : Set V} {G : Set ℂ}
    {H : ℕ → V → ℂ → ℂ}
    (hH_rel : ∀ j, ∀ K ⊆ G, IsCompact K →
      ∃ K' ⊆ G, IsCompact K' ∧ ∀ s ∈ S, ∀ w ∈ K, H j s w ∈ K') :
    ∀ (J : ℕ) {K : Set ℂ}, K ⊆ G → IsCompact K →
      ∃ K_J ⊆ G, IsCompact K_J ∧ ∀ s ∈ S, ∀ z ∈ K, omegaCompParam H J s z ∈ K_J := by
  intro J
  induction J generalizing H with
  | zero =>
    intro K hK_sub hK_comp
    exact ⟨K, hK_sub, hK_comp, fun _ _ z hz ↦ hz⟩
  | succ k ih =>
    intro K hK_sub hK_comp
    obtain ⟨K₁, hK₁_sub, hK₁_comp, hK₁_mem⟩ :=
      ih (fun j ↦ hH_rel (j + 1)) hK_sub hK_comp
    obtain ⟨K₂, hK₂_sub, hK₂_comp, hK₂_mem⟩ := hH_rel 0 K₁ hK₁_sub hK₁_comp
    refine ⟨K₂, hK₂_sub, hK₂_comp, fun s hs z hz ↦ ?_⟩
    rw [omegaCompParam_succ]
    exact hK₂_mem s hs _ (hK₁_mem s hs z hz)

private lemma finite_prefix_uniform_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S : Set V} {G : Set ℂ} (hG : IsOpen G)
    {H : ℕ → V → ℂ → ℂ} (hH_diff : ∀ j, DifferentiableOn ℂ (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    {A : ℂ}
    (hH_bdd : ∀ j, ∀ K ⊆ G, IsCompact K → ∃ M ≥ 0, ∀ s ∈ S, ∀ w ∈ K, ‖H j s w - A‖ ≤ M)
    (hH_rel : ∀ j, ∀ K ⊆ G, IsCompact K →
      ∃ K' ⊆ G, IsCompact K' ∧ ∀ s ∈ S, ∀ w ∈ K, H j s w ∈ K') :
    ∀ (J : ℕ) {K : Set ℂ}, K ⊆ G → IsCompact K →
      ∃ L ≥ 0, ∀ s ∈ S, ∀ z₁ ∈ K, ∀ z₂ ∈ K,
        dist (omegaCompParam H J s z₁) (omegaCompParam H J s z₂) ≤ L * dist z₁ z₂ := by
  intro J
  induction J generalizing H with
  | zero =>
    intro K _ _
    exact ⟨1, zero_le_one, fun _ _ _ _ _ _ ↦ by simp⟩
  | succ J ih =>
    intro K hK_sub hK_comp
    obtain ⟨L', hL', hlip'⟩ := ih (fun j ↦ hH_diff (j + 1)) (fun j ↦ hH_bdd (j + 1))
      (fun j ↦ hH_rel (j + 1)) hK_sub hK_comp
    obtain ⟨K_J, hKJ_sub, hKJ_comp, hKJ_mem⟩ :=
      finite_prefix_image_compact (fun j ↦ hH_rel (j + 1)) J hK_sub hK_comp
    obtain ⟨L₀, hL₀, hlip₀⟩ := single_step_uniform_lipschitz hG (hH_diff 0) hKJ_sub hKJ_comp
      (hH_bdd 0)
    refine ⟨L₀ * L', mul_nonneg hL₀ hL', ?_⟩
    intro s hs z₁ hz₁ z₂ hz₂
    rw [omegaCompParam_succ, omegaCompParam_succ]
    calc
      dist (H 0 s (omegaCompParam (fun j ↦ H (j + 1)) J s z₁))
          (H 0 s (omegaCompParam (fun j ↦ H (j + 1)) J s z₂))
        ≤ L₀ * dist (omegaCompParam (fun j ↦ H (j + 1)) J s z₁)
            (omegaCompParam (fun j ↦ H (j + 1)) J s z₂) :=
          hlip₀ s hs _ (hKJ_mem s hs z₁ hz₁) _ (hKJ_mem s hs z₂ hz₂)
      _ ≤ L₀ * (L' * dist z₁ z₂) := mul_le_mul_of_nonneg_left (hlip' s hs z₁ hz₁ z₂ hz₂) hL₀
      _ = L₀ * L' * dist z₁ z₂ := by ring

private lemma infiniteComposition_tendstoUniformlyOn_and_mem_of_relCompact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S : Set V} {G : Set ℂ} (hG : IsOpen G)
    {A : ℂ} (hA : A ∈ G) {H : ℕ → V → ℂ → ℂ}
    (hH_diff : ∀ j, DifferentiableOn ℂ (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hH_maps : ∀ j, MapsTo (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G) G)
    (hH_sum : ∀ N ⊆ G, IsCompact N →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ∀ z ∈ N, ‖H j s z - A‖ ≤ M j)
    (hH_rel : ∀ j, ∀ K ⊆ G, IsCompact K →
      ∃ K' ⊆ G, IsCompact K' ∧ ∀ s ∈ S, ∀ w ∈ K, H j s w ∈ K') :
    (∀ N ⊆ G, IsCompact N →
      TendstoUniformlyOn (fun n (p : V × ℂ) ↦ omegaCompParam H n p.1 p.2)
        (fun p ↦ omegaCompLimit H p.1 A) atTop (S ×ˢ N)) ∧
    (∀ s ∈ S, omegaCompLimit H s A ∈ G) := by
  classical
  obtain ⟨r, hr, hball⟩ := exists_radius_closedBall_subset hG hA
  have hB_comp : IsCompact (closedBall A (2 * r)) := isCompact_closedBall A (2 * r)
  obtain ⟨M₀, hM₀_sum, hM₀_bound⟩ := hH_sum (closedBall A (2 * r)) hball hB_comp
  have hM₀_lim : Tendsto M₀ atTop (𝓝 0) := hM₀_sum.tendsto_atTop_zero
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hM₀_lim.eventually (Iic_mem_nhds (half_pos hr)))
  obtain ⟨J, hJ_eq⟩ : ∃ J, J = J₀ + 1 := ⟨J₀ + 1, rfl⟩
  have hsmall : ∀ j ≥ J, ∀ s ∈ S, ∀ w ∈ closedBall A (2 * r), ‖H j s w - A‖ ≤ r / 2 := by
    intro j hj s hs w hw
    exact (hM₀_bound j s hs w hw).trans (hJ₀ j (by omega))
  have hH_bdd : ∀ j, ∀ K ⊆ G, IsCompact K → ∃ M ≥ 0, ∀ s ∈ S, ∀ w ∈ K, ‖H j s w - A‖ ≤ M := by
    intro j K hK_sub hK_comp
    obtain ⟨M, _, hM⟩ := hH_sum K hK_sub hK_comp
    exact ⟨max (M j) 0, le_max_right _ _, fun s hs w hw ↦ (hM j s hs w hw).trans (le_max_left _ _)⟩
  obtain ⟨L_pre, hL_pre_nonneg, hL_pre⟩ :=
    finite_prefix_uniform_lipschitz hG hH_diff hH_bdd hH_rel J
      (closedBall_subset_closedBall (by linarith) |>.trans hball) (isCompact_closedBall A r)
  have hconv_N : ∀ N ⊆ G, IsCompact N →
      TendstoUniformlyOn (fun n (p : V × ℂ) ↦ omegaCompParam H n p.1 p.2)
        (fun p ↦ omegaCompLimit H p.1 A) atTop (S ×ˢ N) := by
    intro N hN_sub hN_comp
    let N' : Set ℂ := N ∪ closedBall A (2 * r)
    have hN'_sub : N' ⊆ G := union_subset hN_sub hball
    have hN'_comp : IsCompact N' := hN_comp.union hB_comp
    obtain ⟨M₁, hM₁_sum, hM₁_bound⟩ := hH_sum N' hN'_sub hN'_comp
    have hM₁_lim : Tendsto M₁ atTop (𝓝 0) := hM₁_sum.tendsto_atTop_zero
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hM₁_lim.eventually (Iic_mem_nhds (half_pos hr)))
    obtain ⟨K, hK_eq⟩ : ∃ K, K = max J (K₀ + 1) := ⟨max J (K₀ + 1), rfl⟩
    have hJK : J ≤ K := by omega
    have htail_mem : ∀ n ≥ K + 1, ∀ s ∈ S, ∀ z ∈ N',
        omegaCompParam (fun k ↦ H (J + k)) (n - J) s z ∈ ball A r := by
      intro n hn s hs z hz
      have hsplit_idx : n - J = (K - J) + (n - K) := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - K ≠ 0)
      rw [hsplit_idx, omegaCompParam_split]
      have hinner : omegaCompParam (fun k ↦ H (J + (K - J) + k)) (m + 1) s z ∈ ball A r := by
        rw [omegaCompParam_succ_right]
        have hstep_in : H (J + (K - J) + m) s z ∈ ball A r := by
          rw [mem_ball, dist_eq_norm]
          have hidx : J + (K - J) + m = K + m := by omega
          rw [hidx]
          have hle := hM₁_bound (K + m) s hs z hz
          have hk0 := hK₀ (K + m) (by omega)
          exact lt_of_le_of_lt (hle.trans hk0) (half_lt_self hr)
        have hsh0 : (fun k ↦ H (J + (K - J) + k)) = (fun k ↦ H ((J + (K - J)) + k)) := by
          ext k w; ring_nf
        rw [hsh0]
        exact (tail_contraction_bound hG hH_diff hr hball hsmall m (K := J + (K - J))
          (by omega) hs).1 hstep_in
      have hshift_eq : (fun k ↦ H (J + (K - J) + k)) = (fun k ↦ H (J + (K - J + k))) := by
        ext k w; ring_nf
      rw [hshift_eq] at hinner
      have houter := (tail_contraction_bound hG hH_diff hr hball hsmall (K - J) le_rfl hs).1 hinner
      simpa [hm] using houter
    have hstep : ∀ M_idx : ℕ, ∀ k ≥ K + 1 + M_idx, ∀ s ∈ S, ∀ w ∈ N',
        dist (omegaCompParam H k s w) (omegaCompParam H (K + 1 + M_idx) s A) ≤
          L_pre * ((1 / 2 : ℝ) ^ M_idx * (2 * r)) := by
      intro M_idx k hk s hs w hw
      have hA_mem : A ∈ N' := Or.inr (mem_closedBall_self (by positivity))
      have hkJ : k = J + (k - J) := by omega
      have hk0J : K + 1 + M_idx = J + (K + 1 + M_idx - J) := by omega
      have htail_k : omegaCompParam (fun i ↦ H (J + i)) (k - J) s w ∈ ball A r :=
        htail_mem k (by omega) s hs w hw
      have htail_base :
          omegaCompParam (fun i ↦ H (J + i)) (K + 1 + M_idx - J) s A ∈ ball A r :=
        htail_mem (K + 1 + M_idx) (by omega) s hs A hA_mem
      have hdiff_tail : k - J = M_idx + (k - J - M_idx) := by omega
      have hbase_tail : K + 1 + M_idx - J = M_idx + (K + 1 - J) := by omega
      rw [hkJ, hk0J, omegaCompParam_split, omegaCompParam_split]
      refine (hL_pre s hs _ (ball_subset_closedBall htail_k) _
        (ball_subset_closedBall htail_base)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hL_pre_nonneg
      rw [hdiff_tail, hbase_tail, omegaCompParam_split, omegaCompParam_split]
      have hinner1 :
          omegaCompParam (fun i ↦ H (J + M_idx + i)) (k - J - M_idx) s w ∈ ball A r := by
        have h1 : k - J - M_idx = (K - J) + (k - K - M_idx) := by omega
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - K - M_idx ≠ 0)
        rw [h1, omegaCompParam_split]
        have hin : omegaCompParam (fun i ↦ H (J + M_idx + (K - J) + i)) (q + 1) s w ∈ ball A r := by
          rw [omegaCompParam_succ_right]
          have hstep_in : H (J + M_idx + (K - J) + q) s w ∈ ball A r := by
            rw [mem_ball, dist_eq_norm]
            have hidx : J + M_idx + (K - J) + q = K + M_idx + q := by omega
            rw [hidx]
            have hle := hM₁_bound (K + M_idx + q) s hs w hw
            have hk0 := hK₀ (K + M_idx + q) (by omega)
            exact lt_of_le_of_lt (hle.trans hk0) (half_lt_self hr)
          have hsh0 : (fun i ↦ H (J + M_idx + (K - J) + i)) =
              (fun i ↦ H ((J + M_idx + (K - J)) + i)) := by
            ext i u; ring_nf
          rw [hsh0]
          exact (tail_contraction_bound hG hH_diff hr hball hsmall q (K := J + M_idx + (K - J))
            (by omega) hs).1 hstep_in
        have hsh : (fun i ↦ H (J + M_idx + (K - J) + i)) =
            (fun i ↦ H (J + M_idx + (K - J + i))) := by
          ext i u; ring_nf
        rw [hsh] at hin
        have hout := (tail_contraction_bound hG hH_diff hr hball hsmall (K - J)
          (K := J + M_idx) (Nat.le_add_right J M_idx) hs).1 hin
        simpa [hq] using hout
      have hinner2 :
          omegaCompParam (fun i ↦ H (J + M_idx + i)) (K + 1 - J) s A ∈ ball A r := by
        have h1 : K + 1 - J = (K - J) + 1 := by omega
        rw [h1, omegaCompParam_split]
        have hin : omegaCompParam (fun i ↦ H (J + M_idx + (K - J) + i)) 1 s A ∈ ball A r := by
          rw [omegaCompParam_succ_right, omegaCompParam_zero, mem_ball, dist_eq_norm]
          have hidx : J + M_idx + (K - J) = K + M_idx := by omega
          rw [hidx]
          have hle := hM₁_bound (K + M_idx) s hs A hA_mem
          have hk0 := hK₀ (K + M_idx) (by omega)
          exact lt_of_le_of_lt (hle.trans hk0) (half_lt_self hr)
        have hsh : (fun i ↦ H (J + M_idx + (K - J) + i)) =
            (fun i ↦ H (J + M_idx + (K - J + i))) := by
          ext i u; ring_nf
        rw [hsh] at hin
        exact (tail_contraction_bound hG hH_diff hr hball hsmall (K - J)
          (K := J + M_idx) (Nat.le_add_right J M_idx) hs).1 hin
      have hsh2 : (fun i ↦ H (J + M_idx + i)) = (fun i ↦ H (J + (M_idx + i))) := by
        ext i u; ring_nf
      rw [hsh2] at hinner1 hinner2
      have hcon := (tail_contraction_bound hG hH_diff hr hball hsmall M_idx (K := J) le_rfl hs).2
        hinner1 hinner2
      refine hcon.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc
        dist (omegaCompParam (fun i ↦ H (J + (M_idx + i))) (k - J - M_idx) s w)
            (omegaCompParam (fun i ↦ H (J + (M_idx + i))) (K + 1 - J) s A)
          ≤ dist (omegaCompParam (fun i ↦ H (J + (M_idx + i))) (k - J - M_idx) s w) A +
              dist A (omegaCompParam (fun i ↦ H (J + (M_idx + i))) (K + 1 - J) s A) :=
            dist_triangle _ _ _
        _ ≤ r + r := by
            rw [dist_comm A]
            exact add_le_add (mem_ball.mp hinner1).le (mem_ball.mp hinner2).le
        _ = 2 * r := by ring
    have hcauchy : UniformCauchySeqOn (fun n (p : V × ℂ) ↦ omegaCompParam H n p.1 p.2)
        atTop (S ×ˢ N') := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have hpow_lim : Tendsto (fun m : ℕ ↦ L_pre * ((1 / 2 : ℝ) ^ m * (2 * r))) atTop (𝓝 0) := by
        have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        simpa using (hhalf.mul_const (2 * r)).const_mul L_pre
      obtain ⟨M_idx, hM_idx⟩ :=
        eventually_atTop.mp (hpow_lim.eventually (Iio_mem_nhds (half_pos hε)))
      refine ⟨K + 1 + M_idx, fun n hn m hm p hp ↦ ?_⟩
      have hb_bound : L_pre * ((1 / 2 : ℝ) ^ M_idx * (2 * r)) < ε / 2 := hM_idx M_idx le_rfl
      calc
        dist (omegaCompParam H n p.1 p.2) (omegaCompParam H m p.1 p.2)
          ≤ dist (omegaCompParam H n p.1 p.2) (omegaCompParam H (K + 1 + M_idx) p.1 A) +
              dist (omegaCompParam H m p.1 p.2) (omegaCompParam H (K + 1 + M_idx) p.1 A) :=
            dist_triangle_right _ _ _
        _ ≤ L_pre * ((1 / 2 : ℝ) ^ M_idx * (2 * r)) +
              L_pre * ((1 / 2 : ℝ) ^ M_idx * (2 * r)) :=
            add_le_add (hstep M_idx n hn p.1 hp.1 p.2 hp.2)
              (hstep M_idx m hm p.1 hp.1 p.2 hp.2)
        _ < ε / 2 + ε / 2 := add_lt_add hb_bound hb_bound
        _ = ε := add_halves ε
    have hpoint : ∀ p ∈ S ×ˢ N',
        ∃ y : ℂ, Tendsto (fun n ↦ omegaCompParam H n p.1 p.2) atTop (𝓝 y) :=
      fun p hp ↦ cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hp)
    choose g hg using hpoint
    have hunif_N' : TendstoUniformlyOn (fun n (p : V × ℂ) ↦ omegaCompParam H n p.1 p.2)
        (fun p ↦ if hp : p ∈ S ×ˢ N' then g p hp else 0) atTop (S ×ˢ N') := by
      refine hcauchy.tendstoUniformlyOn_of_tendsto ?_
      intro p hp
      simpa [hp] using hg p hp
    have heq_lim : ∀ p ∈ S ×ˢ N',
        (if hp : p ∈ S ×ˢ N' then g p hp else 0) = omegaCompLimit H p.1 A := by
      intro p hp
      have hA_p : (p.1, A) ∈ S ×ˢ N' := ⟨hp.1, Or.inr (mem_closedBall_self (by positivity))⟩
      have hlim_A :
          Tendsto (fun n ↦ omegaCompParam H n p.1 A) atTop (𝓝 (omegaCompLimit H p.1 A)) := by
        rw [omegaCompLimit_def, (hg (p.1, A) hA_p).limUnder_eq]
        exact hg (p.1, A) hA_p
      have hdist_zero : Tendsto (fun n ↦ dist (omegaCompParam H n p.1 p.2)
          (omegaCompParam H n p.1 A)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hpow_lim :
            Tendsto (fun m : ℕ ↦ 2 * (L_pre * ((1 / 2 : ℝ) ^ m * (2 * r)))) atTop (𝓝 0) := by
          have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
          simpa using ((hhalf.mul_const (2 * r)).const_mul L_pre).const_mul 2
        obtain ⟨M_idx, hM_idx⟩ := eventually_atTop.mp (hpow_lim.eventually (Iio_mem_nhds hε))
        refine ⟨K + 1 + M_idx, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
        calc
          dist (omegaCompParam H n p.1 p.2) (omegaCompParam H n p.1 A)
            ≤ dist (omegaCompParam H n p.1 p.2) (omegaCompParam H (K + 1 + M_idx) p.1 A) +
                dist (omegaCompParam H n p.1 A) (omegaCompParam H (K + 1 + M_idx) p.1 A) :=
              dist_triangle_right _ _ _
          _ ≤ L_pre * ((1 / 2 : ℝ) ^ M_idx * (2 * r)) +
                L_pre * ((1 / 2 : ℝ) ^ M_idx * (2 * r)) :=
              add_le_add (hstep M_idx n hn p.1 hp.1 p.2 hp.2)
                (hstep M_idx n hn p.1 hp.1 A hA_p.2)
          _ = 2 * (L_pre * ((1 / 2 : ℝ) ^ M_idx * (2 * r))) := by ring
          _ < ε := hM_idx M_idx le_rfl
      have hlim_p :
          Tendsto (fun n ↦ omegaCompParam H n p.1 p.2) atTop (𝓝 (omegaCompLimit H p.1 A)) :=
        hlim_A.congr_dist (by simpa [dist_comm] using hdist_zero)
      simpa [hp] using tendsto_nhds_unique (hg p hp) hlim_p
    exact (hunif_N'.congr_right heq_lim).mono (prod_mono_right subset_union_left)
  refine ⟨hconv_N, ?_⟩
  intro s hs
  have hunif_A := hconv_N {A} (singleton_subset_iff.mpr hA) isCompact_singleton
  have hlim_A : Tendsto (fun n ↦ omegaCompParam H n s A) atTop (𝓝 (omegaCompLimit H s A)) :=
    hunif_A.tendsto_at (x := (s, A)) ⟨hs, mem_singleton A⟩
  have htail_lim : ∃ w ∈ closedBall A r,
      Tendsto (fun m ↦ omegaCompParam (fun k ↦ H (J + k)) m s A) atTop (𝓝 w) := by
    have hcauchy_t : CauchySeq (fun m ↦ omegaCompParam (fun k ↦ H (J + k)) m s A) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (2 * r)) atTop (𝓝 0) := by
        have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        simpa using hhalf.mul_const (2 * r)
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hpow.eventually (Iio_mem_nhds hε))
      refine ⟨M₀, fun n hn m hm ↦ ?_⟩
      have hn_eq : n = M₀ + (n - M₀) := by omega
      have hm_eq : m = M₀ + (m - M₀) := by omega
      rw [hn_eq, hm_eq, omegaCompParam_split, omegaCompParam_split]
      have hsh : (fun k ↦ H (J + M₀ + k)) = (fun k ↦ H (J + (M₀ + k))) := by ext k u; ring_nf
      have hin1 : omegaCompParam (fun k ↦ H (J + (M₀ + k))) (n - M₀) s A ∈ ball A r := by
        rw [← hsh]
        exact (tail_contraction_bound hG hH_diff hr hball hsmall (n - M₀) (K := J + M₀)
          (by omega) hs).1 (mem_ball_self hr)
      have hin2 : omegaCompParam (fun k ↦ H (J + (M₀ + k))) (m - M₀) s A ∈ ball A r := by
        rw [← hsh]
        exact (tail_contraction_bound hG hH_diff hr hball hsmall (m - M₀) (K := J + M₀)
          (by omega) hs).1 (mem_ball_self hr)
      have hcon := (tail_contraction_bound hG hH_diff hr hball hsmall M₀ le_rfl hs).2 hin1 hin2
      refine hcon.trans_lt ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_lt (hM₀ M₀ le_rfl))
      calc
        dist (omegaCompParam (fun k ↦ H (J + (M₀ + k))) (n - M₀) s A)
            (omegaCompParam (fun k ↦ H (J + (M₀ + k))) (m - M₀) s A)
          ≤ dist (omegaCompParam (fun k ↦ H (J + (M₀ + k))) (n - M₀) s A) A +
              dist A (omegaCompParam (fun k ↦ H (J + (M₀ + k))) (m - M₀) s A) :=
            dist_triangle _ _ _
        _ ≤ r + r := by
            rw [dist_comm A]
            exact add_le_add (mem_ball.mp hin1).le (mem_ball.mp hin2).le
        _ = 2 * r := by ring
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy_t
    refine ⟨w, isClosed_closedBall.mem_of_tendsto hw (Eventually.of_forall fun m ↦ ?_), hw⟩
    have hin : omegaCompParam (fun k ↦ H (J + k)) m s A ∈ ball A r :=
      (tail_contraction_bound hG hH_diff hr hball hsmall m (K := J) le_rfl hs).1
        (mem_ball_self hr)
    exact ball_subset_closedBall hin
  obtain ⟨w, hw_ball, hw_tend⟩ := htail_lim
  have hw_G : w ∈ G := hball (closedBall_subset_closedBall (by linarith) hw_ball)
  have hpref_cont : ContinuousAt (fun z ↦ omegaCompParam H J s z) w :=
    ((slice_differentiableOn (omegaCompParam_differentiableOn hH_diff hH_maps J)
      hs).continuousOn).continuousAt (hG.mem_nhds hw_G)
  have hlim_eq : omegaCompLimit H s A = omegaCompParam H J s w := by
    have hshift_add : Tendsto (fun m ↦ J + m) atTop atTop :=
      (tendsto_add_atTop_nat J).congr (fun m ↦ Nat.add_comm m J)
    have h1 : Tendsto (fun m ↦ omegaCompParam H (J + m) s A) atTop (𝓝 (omegaCompLimit H s A)) :=
      hlim_A.comp hshift_add
    have h2 : Tendsto (fun m ↦ omegaCompParam H (J + m) s A) atTop
        (𝓝 (omegaCompParam H J s w)) := by
      simp_rw [omegaCompParam_split]
      exact hpref_cont.tendsto.comp hw_tend
    exact tendsto_nhds_unique h1 h2
  rw [hlim_eq]
  have hstep_J : ∀ j, MapsTo (fun z ↦ H j s z) G G := by
    intro j z hz
    exact hH_maps j (show (s, z) ∈ S ×ˢ G from ⟨hs, hz⟩)
  exact omegaComp_mapsTo hstep_J J hw_G

/-- Uniform convergence on `S ×ˢ N` when each step `H j` maps `S ×ˢ K` into a compact subset of
`G` (automatic when `G = ℂ`, when `S` is compact, or when step bounds stay strictly inside `G`). -/
theorem infiniteComposition_tendstoUniformlyOn_of_relCompact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S : Set V} {G : Set ℂ} (hG : IsOpen G)
    {A : ℂ} (hA : A ∈ G) {H : ℕ → V → ℂ → ℂ}
    (hH_diff : ∀ j, DifferentiableOn ℂ (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hH_maps : ∀ j, MapsTo (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G) G)
    (hH_sum : ∀ N ⊆ G, IsCompact N →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ∀ z ∈ N, ‖H j s z - A‖ ≤ M j)
    (hH_rel : ∀ j, ∀ K ⊆ G, IsCompact K →
      ∃ K' ⊆ G, IsCompact K' ∧ ∀ s ∈ S, ∀ w ∈ K, H j s w ∈ K') :
    (∀ N ⊆ G, IsCompact N →
      TendstoUniformlyOn (fun n (p : V × ℂ) ↦ omegaCompParam H n p.1 p.2)
        (fun p ↦ omegaCompLimit H p.1 A) atTop (S ×ˢ N)) ∧
    (∀ s ∈ S, omegaCompLimit H s A ∈ G) ∧
    (∀ s ∈ S, omegaCompLimit H s A = H 0 s (omegaCompLimit (fun j ↦ H (j + 1)) s A)) := by
  obtain ⟨hconv_N, hmem_G⟩ :=
    infiniteComposition_tendstoUniformlyOn_and_mem_of_relCompact hG hA hH_diff hH_maps hH_sum hH_rel
  refine ⟨hconv_N, hmem_G, ?_⟩
  intro s hs
  have hunif_A := hconv_N {A} (singleton_subset_iff.mpr hA) isCompact_singleton
  have hlim_A : Tendsto (fun n ↦ omegaCompParam H n s A) atTop (𝓝 (omegaCompLimit H s A)) :=
    hunif_A.tendsto_at (x := (s, A)) ⟨hs, mem_singleton A⟩
  have hshift_res := infiniteComposition_tendstoUniformlyOn_and_mem_of_relCompact hG hA
    (fun j ↦ hH_diff (j + 1)) (fun j ↦ hH_maps (j + 1))
    (fun N hN_sub hN_comp ↦ by
      obtain ⟨M, hM_sum, hM⟩ := hH_sum N hN_sub hN_comp
      exact ⟨fun j ↦ M (j + 1), hM_sum.comp_injective (add_left_injective 1),
        fun j s' hs' z hz ↦ hM (j + 1) s' hs' z hz⟩)
    (fun j ↦ hH_rel (j + 1))
  have hunif_A' := hshift_res.1 {A} (singleton_subset_iff.mpr hA) isCompact_singleton
  have hlim_A' : Tendsto (fun n ↦ omegaCompParam (fun j ↦ H (j + 1)) n s A) atTop
      (𝓝 (omegaCompLimit (fun j ↦ H (j + 1)) s A)) :=
    hunif_A'.tendsto_at (x := (s, A)) ⟨hs, mem_singleton A⟩
  have hmem_G' : omegaCompLimit (fun j ↦ H (j + 1)) s A ∈ G := hshift_res.2 s hs
  have h0_cont : ContinuousAt (fun w ↦ H 0 s w) (omegaCompLimit (fun j ↦ H (j + 1)) s A) :=
    ((slice_differentiableOn (hH_diff 0) hs).continuousOn).continuousAt (hG.mem_nhds hmem_G')
  have h1 : Tendsto (fun n ↦ omegaCompParam H (n + 1) s A) atTop (𝓝 (omegaCompLimit H s A)) :=
    hlim_A.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ omegaCompParam H (n + 1) s A) atTop
      (𝓝 (H 0 s (omegaCompLimit (fun j ↦ H (j + 1)) s A))) := by
    simp_rw [omegaCompParam_succ]
    exact h0_cont.tendsto.comp hlim_A'
  exact tendsto_nhds_unique h1 h2

/-- For any open domains `S` (in a proper complex normed space `V`, such as `ℂ` or `ℂ × ℂ`) and
`G ⊆ ℂ`, `A ∈ G`, and holomorphic maps `H j : V → ℂ → ℂ` on `S ×ˢ G` into `G` with summable
uniform bounds on `S ×ˢ N` for every compact `N ⊆ G`, the finite right-compositions
`omegaCompParam H n s z` converge locally uniformly on `S ×ˢ G` to a holomorphic function
`s ↦ omegaCompLimit H s A` on `S` independent of `z`, taking values in `G`, and satisfying
`omegaCompLimit H s A = H 0 s (omegaCompLimit (fun j ↦ H (j + 1)) s A)`. -/
theorem infiniteComposition_tendstoLocallyUniformlyOn_and_differentiableOn
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [ProperSpace V]
    {S : Set V} {G : Set ℂ} (hS : IsOpen S) (hG : IsOpen G)
    {A : ℂ} (hA : A ∈ G) {H : ℕ → V → ℂ → ℂ}
    (hH_diff : ∀ j, DifferentiableOn ℂ (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hH_maps : ∀ j, MapsTo (fun p : V × ℂ ↦ H j p.1 p.2) (S ×ˢ G) G)
    (hH_sum : ∀ N ⊆ G, IsCompact N →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ∀ z ∈ N, ‖H j s z - A‖ ≤ M j) :
    TendstoLocallyUniformlyOn (fun n (p : V × ℂ) ↦ omegaCompParam H n p.1 p.2)
      (fun p ↦ omegaCompLimit H p.1 A) atTop (S ×ˢ G) ∧
    (∀ s ∈ S, omegaCompLimit H s A ∈ G) ∧
    DifferentiableOn ℂ (fun s ↦ omegaCompLimit H s A) S ∧
    (∀ s ∈ S,
      omegaCompLimit H s A = H 0 s (omegaCompLimit (fun j ↦ H (j + 1)) s A)) := by
  have hlocal_ball : ∀ s₀ ∈ S, ∃ δ > 0, closedBall s₀ δ ⊆ S ∧
      TendstoLocallyUniformlyOn (fun n (p : V × ℂ) ↦ omegaCompParam H n p.1 p.2)
        (fun p ↦ omegaCompLimit H p.1 A) atTop (ball s₀ δ ×ˢ G) ∧
      (∀ s ∈ ball s₀ δ, omegaCompLimit H s A ∈ G) ∧
      DifferentiableOn ℂ (fun s ↦ omegaCompLimit H s A) (ball s₀ δ) ∧
      (∀ s ∈ ball s₀ δ,
        omegaCompLimit H s A = H 0 s (omegaCompLimit (fun j ↦ H (j + 1)) s A)) := by
    intro s₀ hs₀
    obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.mp hS s₀ hs₀
    let B : Set V := closedBall s₀ (δ / 2)
    have hB_sub : B ⊆ S := (closedBall_subset_ball (by linarith)).trans hδS
    have hB_comp : IsCompact B := isCompact_closedBall s₀ (δ / 2)
    have hrel_B : ∀ j, ∀ K ⊆ G, IsCompact K →
        ∃ K' ⊆ G, IsCompact K' ∧ ∀ s ∈ B, ∀ w ∈ K, H j s w ∈ K' := by
      intro j K hK_sub hK_comp
      let f : V × ℂ → ℂ := fun p ↦ H j p.1 p.2
      have hf_cont : ContinuousOn f (B ×ˢ K) :=
        ((hH_diff j).mono (prod_mono hB_sub hK_sub)).continuousOn
      refine ⟨f '' (B ×ˢ K), ?_, (hB_comp.prod hK_comp).image_of_continuousOn hf_cont, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact @hH_maps j p (Set.mk_mem_prod (hB_sub hp.1) (hK_sub hp.2))
      · intro s hs w hw
        exact mem_image_of_mem f (Set.mk_mem_prod hs hw)
    obtain ⟨hunif_B, hmem_B, hshift_B⟩ := infiniteComposition_tendstoUniformlyOn_of_relCompact hG hA
      (fun j ↦ (hH_diff j).mono (prod_mono_left hB_sub))
      (fun j ↦ (hH_maps j).mono_left (prod_mono_left hB_sub))
      (fun N hN_sub hN_comp ↦ by
        obtain ⟨M, hM_sum, hM⟩ := hH_sum N hN_sub hN_comp
        exact ⟨M, hM_sum, fun j s hs z hz ↦ hM j s (hB_sub hs) z hz⟩)
      hrel_B
    have hU_open : IsOpen (ball s₀ (δ / 2)) := isOpen_ball
    have hU_sub_B : ball s₀ (δ / 2) ⊆ B := ball_subset_closedBall
    have hloc_U : TendstoLocallyUniformlyOn (fun n (p : V × ℂ) ↦ omegaCompParam H n p.1 p.2)
        (fun p ↦ omegaCompLimit H p.1 A) atTop (ball s₀ (δ / 2) ×ˢ G) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (hU_open.prod hG)]
      intro K hK_sub hK_comp
      let K_G : Set ℂ := Prod.snd '' K
      have hKG_comp : IsCompact K_G := hK_comp.image continuous_snd
      have hKG_sub : K_G ⊆ G := by
        rintro _ ⟨p, hp, rfl⟩
        exact (hK_sub hp).2
      have hunif_KG := (hunif_B K_G hKG_sub hKG_comp).mono
        (prod_mono hU_sub_B (Subset.rfl : K_G ⊆ K_G))
      refine hunif_KG.mono ?_
      intro p hp
      exact ⟨(hK_sub hp).1, mem_image_of_mem Prod.snd hp⟩
    have hdiff_U : DifferentiableOn ℂ (fun s ↦ omegaCompLimit H s A) (ball s₀ (δ / 2)) := by
      have hunif_A := (hunif_B {A} (singleton_subset_iff.mpr hA) isCompact_singleton).mono
        (prod_mono hU_sub_B (Subset.rfl : ({A} : Set ℂ) ⊆ {A}))
      have hunif_slice : TendstoUniformlyOn (fun n (s : V) ↦ omegaCompParam H n s A)
          (fun s ↦ omegaCompLimit H s A) atTop (ball s₀ (δ / 2)) := by
        rw [Metric.tendstoUniformlyOn_iff] at hunif_A ⊢
        intro ε hε
        filter_upwards [hunif_A ε hε] with n hn s hs
        exact hn (s, A) ⟨hs, mem_singleton A⟩
      have hseq_diff :
          ∀ n, DifferentiableOn ℂ (fun s ↦ omegaCompParam H n s A) (ball s₀ (δ / 2)) := by
        intro n
        have hdiff_n := omegaCompParam_differentiableOn
          (fun j ↦ (hH_diff j).mono (prod_mono_left (hU_sub_B.trans hB_sub)))
          (fun j ↦ (hH_maps j).mono_left (prod_mono_left (hU_sub_B.trans hB_sub))) n
        intro s hs
        have h1 : DifferentiableWithinAt ℂ (fun s' : V ↦ (s', A)) (ball s₀ (δ / 2)) s :=
          (differentiableAt_id.prodMk (differentiableAt_const A)).differentiableWithinAt
        have hmaps_A : MapsTo (fun s' : V ↦ (s', A)) (ball s₀ (δ / 2)) (ball s₀ (δ / 2) ×ˢ G) := by
          intro x hx
          exact ⟨hx, hA⟩
        exact (hdiff_n (s, A) ⟨hs, hA⟩).comp s h1 hmaps_A
      exact hunif_slice.differentiableOn (Eventually.of_forall hseq_diff) hU_open
    exact ⟨δ / 2, by positivity, hB_sub, hloc_U, fun s hs ↦ hmem_B s (hU_sub_B hs), hdiff_U,
      fun s hs ↦ hshift_B s (hU_sub_B hs)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (hS.prod hG)]
    intro K hK_sub hK_comp
    have hKS_comp : IsCompact (Prod.fst '' K) := hK_comp.image continuous_fst
    have hKS_sub : Prod.fst '' K ⊆ S := by
      rintro _ ⟨p, hp, rfl⟩; exact (hK_sub hp).1
    choose δ hδ_pos _ hloc_ball _ _ _ using hlocal_ball
    have hcover : Prod.fst '' K ⊆ ⋃ (s : S), ball s.1 (δ s.1 s.2) := by
      intro s hs
      exact mem_iUnion.mpr ⟨⟨s, hKS_sub hs⟩, mem_ball_self (hδ_pos s (hKS_sub hs))⟩
    obtain ⟨t, ht⟩ := hKS_comp.elim_finite_subcover (fun s : S ↦ ball s.1 (δ s.1 s.2))
      (fun _ ↦ isOpen_ball) hcover
    have hK_sub_union : K ⊆ ⋃ s ∈ t, (ball s.1 (δ s.1 s.2) ×ˢ G) := by
      intro p hp
      obtain ⟨s, hst, hps⟩ := mem_iUnion₂.mp (ht (mem_image_of_mem Prod.fst hp))
      exact mem_iUnion₂.mpr ⟨s, hst, ⟨hps, (hK_sub hp).2⟩⟩
    have hunion_loc : TendstoLocallyUniformlyOn (fun n (p : V × ℂ) ↦ omegaCompParam H n p.1 p.2)
        (fun p ↦ omegaCompLimit H p.1 A) atTop (⋃ s ∈ t, (ball s.1 (δ s.1 s.2) ×ˢ G)) := by
      refine tendstoLocallyUniformlyOn_biUnion (fun s _ ↦ (isOpen_ball.prod hG)) ?_
      intro s _
      exact hloc_ball s.1 s.2
    exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact
      ((isOpen_biUnion fun s _ ↦ isOpen_ball.prod hG))).mp hunion_loc) K hK_sub_union hK_comp
  · intro s hs
    obtain ⟨δ, hδ, _, _, hmem, _, _⟩ := hlocal_ball s hs
    exact hmem s (mem_ball_self hδ)
  · intro s hs
    obtain ⟨δ, hδ, _, _, _, hdiff, _⟩ := hlocal_ball s hs
    exact ((hdiff s (mem_ball_self hδ)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableWithinAt
  · intro s hs
    obtain ⟨δ, hδ, _, _, _, _, hshift⟩ := hlocal_ball s hs
    exact hshift s (mem_ball_self hδ)

/-- Genuine-carrier counterexample showing that global uniform convergence on `S ×ˢ N` fails when
step images are not required to stay relatively compact inside `G`: taking the open connected
domains `S = {s : ℂ | 0 < s.re}` and `G = {z : ℂ | z ≠ 0}`, `A = 1 ∈ G`, compact `N = {1, 2}`,
and `H 0 _ z = z⁻¹`, `H 1 s z = exp (-s + (z - 1))`, `H (k + 2) _ z = exp (2⁻¹ ^ (k + 2) * (z -
1))`, every step is holomorphic on `S ×ˢ G` into `G` and satisfies the summable supremum bound on
`S ×ˢ K` for every compact `K ⊆ G`, yet `omegaCompParam H n p.1 p.2` does not converge uniformly
on `S ×ˢ N` to `omegaCompLimit H p.1 A`. -/
theorem infiniteComposition_not_tendstoUniformlyOn_without_relCompact :
    let S : Set ℂ := {s : ℂ | 0 < s.re}
    let G : Set ℂ := {z : ℂ | z ≠ 0}
    let A : ℂ := 1
    let N : Set ℂ := {1, 2}
    let H : ℕ → ℂ → ℂ → ℂ := fun j s z ↦ match j with
      | 0 => z⁻¹
      | 1 => Complex.exp (-s + (z - 1))
      | k + 2 => Complex.exp ((1 / 2 : ℂ) ^ (k + 2) * (z - 1))
    IsOpen S ∧ IsPreconnected S ∧ S.Nonempty ∧
    IsOpen G ∧ IsPreconnected G ∧ A ∈ G ∧
    N ⊆ G ∧ IsCompact N ∧
    (∀ j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G)) ∧
    (∀ j, MapsTo (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G) G) ∧
    (∀ K ⊆ G, IsCompact K →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ∀ z ∈ K, ‖H j s z - A‖ ≤ M j) ∧
    ¬ TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ omegaCompParam H n p.1 p.2)
      (fun p ↦ omegaCompLimit H p.1 A) atTop (S ×ˢ N) := by
  intro S G A N H
  refine ⟨isOpen_lt continuous_const Complex.continuous_re,
    (convex_halfSpace_re_gt 0).isPreconnected, ⟨1, by simp [S]⟩, isOpen_ne, ?_, by simp [G, A],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hconn : IsConnected ({(0 : ℂ)}ᶜ) :=
      isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)
    simpa [G, Set.compl_singleton_eq] using hconn.isPreconnected
  · intro z hz
    rcases hz with rfl | rfl <;> simp [G]
  · exact (isCompact_singleton (x := (1 : ℂ))).union (isCompact_singleton (x := (2 : ℂ)))
  · intro j
    rcases j with _ | _ | k
    · exact differentiableOn_snd.inv fun _ hp ↦ hp.2
    · exact (Complex.differentiable_exp.comp
        (differentiable_fst.neg.add (differentiable_snd.sub_const 1))).differentiableOn
    · exact (Complex.differentiable_exp.comp
        ((differentiable_snd.sub_const 1).const_mul _)).differentiableOn
  · intro j
    rcases j with _ | _ | k
    · exact fun _ hp ↦ inv_ne_zero hp.2
    · exact fun _ _ ↦ Complex.exp_ne_zero _
    · exact fun _ _ ↦ Complex.exp_ne_zero _
  · intro K hK_sub hK_comp
    obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn
      ((continuousOn_id.inv₀ fun z hz ↦ hK_sub hz).sub continuousOn_const)
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn continuousOn_id
    let B₀ : ℝ := max B 0
    let B₁ : ℝ := B₀ + 1
    have hB1_pos : 0 < B₁ := by positivity
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hB1_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    let M : ℕ → ℝ := fun j ↦ match j with
      | 0 => max M₀ 0
      | 1 => Real.exp B₀ + 1
      | k + 2 => (if k < J then Real.exp B₁ + 1 else 0) + 2 * B₁ * (1 / 2 : ℝ) ^ (k + 2)
    refine ⟨M, ?_, fun j s hs z hz ↦ ?_⟩
    · rw [← summable_nat_add_iff (J + 2)]
      refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (2 * B₁ * (1 / 2 : ℝ) ^ (J + 2))).congr fun m ↦ ?_
      have hidx : m + (J + 2) = (m + J) + 2 := by omega
      have hnot : ¬ m + J < J := by omega
      change (2 * B₁ * (1 / 2 : ℝ) ^ (J + 2)) * (1 / 2 : ℝ) ^ m = M (m + (J + 2))
      rw [hidx]
      simp only [M, hnot, ↓reduceIte, zero_add]
      ring
    · have hz_B0 : ‖z‖ ≤ B₀ := (hB z hz).trans (le_max_left B 0)
      rcases j with _ | _ | k
      · exact (hM₀ z hz).trans (le_max_left M₀ 0)
      · have hs_re : 0 < s.re := hs
        have hre_le : (-s + (z - 1)).re ≤ B₀ := by
          have hz_re : z.re ≤ B₀ :=
            (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hz_B0)
          simp only [Complex.add_re, Complex.neg_re, Complex.sub_re, Complex.one_re]
          linarith
        have hexp_le : ‖Complex.exp (-s + (z - 1))‖ ≤ Real.exp B₀ := by
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr hre_le
        calc
          ‖H 1 s z - A‖ ≤ ‖Complex.exp (-s + (z - 1))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ Real.exp B₀ + 1 := by simpa using add_le_add_right hexp_le 1
      · let w : ℂ := (1 / 2 : ℂ) ^ (k + 2) * (z - 1)
        have hz1_le : ‖z - 1‖ ≤ B₁ := by
          calc
            ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
            _ ≤ B₀ + 1 := by simpa using add_le_add_right hz_B0 1
        have hw_le : ‖w‖ ≤ (1 / 2 : ℝ) ^ (k + 2) * B₁ := by
          have hhalf : ‖(1 / 2 : ℂ) ^ (k + 2)‖ = (1 / 2 : ℝ) ^ (k + 2) := by
            rw [norm_pow]; norm_num
          rw [show w = (1 / 2 : ℂ) ^ (k + 2) * (z - 1) from rfl, norm_mul, hhalf]
          exact mul_le_mul_of_nonneg_left hz1_le (by positivity)
        by_cases hk : k < J
        · have hw_B1 : ‖w‖ ≤ B₁ := hw_le.trans
            (mul_le_of_le_one_left hB1_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
          have hexp_le : ‖Complex.exp w‖ ≤ Real.exp B₁ := by
            rw [Complex.norm_exp]
            exact Real.exp_le_exp.mpr ((le_abs_self w.re).trans
              ((Complex.abs_re_le_norm w).trans hw_B1))
          have h1 : ‖H (k + 2) s z - A‖ ≤ Real.exp B₁ + 1 :=
            (norm_sub_le _ _).trans (by simpa [A] using add_le_add_right hexp_le 1)
          have h2 : 0 ≤ 2 * B₁ * (1 / 2 : ℝ) ^ (k + 2) := by positivity
          simpa [M, hk] using h1.trans (le_add_of_nonneg_right h2)
        · have hkJ : J ≤ k := not_lt.mp hk
          have hpow_le : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ J :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hw_1 : ‖w‖ ≤ 1 := by
            calc
              ‖w‖ ≤ (1 / 2 : ℝ) ^ (k + 2) * B₁ := hw_le
              _ ≤ (1 / 2 : ℝ) ^ J * B₁ := mul_le_mul_of_nonneg_right hpow_le hB1_pos.le
              _ ≤ B₁⁻¹ * B₁ := mul_le_mul_of_nonneg_right hJ.le hB1_pos.le
              _ = 1 := inv_mul_cancel₀ hB1_pos.ne'
          have h1 : ‖H (k + 2) s z - A‖ ≤ 2 * B₁ * (1 / 2 : ℝ) ^ (k + 2) :=
            ((Complex.norm_exp_sub_one_le hw_1).trans
              (mul_le_mul_of_nonneg_left hw_le (by norm_num))).trans_eq (by ring)
          simpa [M, hk] using h1
  · have hsplit2 : ∀ (m : ℕ) (s z : ℂ),
        omegaCompParam H (m + 2) s z =
          Complex.exp (s - (omegaCompParam (fun j ↦ H (j + 2)) m s z - 1)) := by
      intro m s z
      rw [omegaCompParam_succ, omegaCompParam_succ]
      have hsh : (fun k ↦ H (k + 1 + 1)) = (fun j ↦ H (j + 2)) := rfl
      rw [hsh]
      change (Complex.exp (-s + (omegaCompParam (fun j ↦ H (j + 2)) m s z - 1)))⁻¹ = _
      rw [← Complex.exp_neg]
      congr 1
      ring
    have hsh02 : (fun j ↦ H (j + 2)) = fun j ↦ H (0 + 2 + j) := by
      ext j u v; rw [Nat.zero_add, Nat.add_comm 2 j]
    have htail1 : ∀ (m k : ℕ) (s : ℂ),
        omegaCompParam (fun j ↦ H (k + 2 + j)) m s 1 = 1 := by
      intro m
      induction m with
      | zero => intro k s; simp
      | succ m ih =>
        intro k s
        rw [omegaCompParam_succ]
        have hsh : (fun j ↦ H (k + 2 + (j + 1))) = (fun j ↦ H ((k + 1) + 2 + j)) := by
          ext j u v; congr 1; omega
        rw [hsh, ih (k + 1) s]
        simp [H]
    have hlim1 : ∀ s : ℂ, omegaCompLimit H s A = Complex.exp s := by
      intro s
      have hev : Tendsto (fun n ↦ omegaCompParam H (n + 2) s 1) atTop (𝓝 (Complex.exp s)) := by
        have hconst : (fun n ↦ omegaCompParam H (n + 2) s 1) = fun _ ↦ Complex.exp s := by
          ext m
          rw [hsplit2 m s 1, hsh02, htail1 m 0 s]
          simp
        rw [hconst]
        exact tendsto_const_nhds
      rw [omegaCompLimit_def]
      exact ((tendsto_add_atTop_iff_nat 2).mp hev).limUnder_eq
    have htail2 : ∀ (m k : ℕ), ∃ r : ℝ, 1 < r ∧
        ∀ s : ℂ, omegaCompParam (fun j ↦ H (k + 2 + j)) m s 2 = (r : ℂ) := by
      intro m
      induction m with
      | zero =>
        intro k
        exact ⟨2, by norm_num, fun _ ↦ by simp⟩
      | succ m ih =>
        intro k
        obtain ⟨r, hr, hr_eq⟩ := ih (k + 1)
        refine ⟨Real.exp ((1 / 2 : ℝ) ^ (k + 2) * (r - 1)), ?_, fun s ↦ ?_⟩
        · rw [Real.one_lt_exp_iff]
          exact mul_pos (by positivity) (sub_pos.mpr hr)
        · rw [omegaCompParam_succ]
          have hsh : (fun j ↦ H (k + 2 + (j + 1))) = (fun j ↦ H ((k + 1) + 2 + j)) := by
            ext j u v; congr 1; omega
          rw [hsh, hr_eq s]
          simp only [Nat.add_zero, H, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
            ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
            ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    intro hunif
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif 1 zero_lt_one)
    obtain ⟨r, hr, hr_eq⟩ := htail2 N₀ 0
    let c : ℝ := 1 - Real.exp (-(r - 1))
    have hc_pos : 0 < c := by
      dsimp only [c]
      linarith [Real.exp_lt_one_iff.mpr (show -(r - 1) < 0 by linarith)]
    let R : ℝ := max 1 (Real.log (2 / c))
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_exp : 2 / c ≤ Real.exp R := by
      calc
        2 / c = Real.exp (Real.log (2 / c)) :=
          (Real.exp_log (div_pos (by norm_num) hc_pos)).symm
        _ ≤ Real.exp R := Real.exp_le_exp.mpr (le_max_right _ _)
    have hp_mem : ((R : ℂ), (2 : ℂ)) ∈ S ×ˢ N :=
      ⟨by simpa [S] using hR_pos, Or.inr rfl⟩
    have hbound := hN₀ (N₀ + 2) (by omega) ((R : ℂ), (2 : ℂ)) hp_mem
    have hlhs : omegaCompParam H (N₀ + 2) (R : ℂ) 2 =
        ((Real.exp (R - (r - 1)) : ℝ) : ℂ) := by
      rw [hsplit2 N₀ (R : ℂ) 2, hsh02, hr_eq (R : ℂ), ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, ← Complex.ofReal_exp]
    have hrhs : omegaCompLimit H (R : ℂ) A = ((Real.exp R : ℝ) : ℂ) := by
      rw [hlim1 (R : ℂ), ← Complex.ofReal_exp]
    rw [hlhs, hrhs, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      at hbound
    have hdiff_eq : Real.exp R - Real.exp (R - (r - 1)) = Real.exp R * c := by
      dsimp only [c]
      rw [sub_eq_add_neg R (r - 1), Real.exp_add]
      ring
    rw [hdiff_eq, abs_of_pos (mul_pos (Real.exp_pos R) hc_pos)] at hbound
    have hge2 : 2 ≤ Real.exp R * c := by
      calc
        (2 : ℝ) = (2 / c) * c := (div_mul_cancel₀ 2 hc_pos.ne').symm
        _ ≤ Real.exp R * c := mul_le_mul_of_nonneg_right hR_exp hc_pos.le
    linarith

end Papers.arxiv_2108_13519
