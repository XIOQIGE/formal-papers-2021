module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giesl, Sigurdur Hafstein, Stefan
   Suhr, "Existence of complete Lyapunov functions with prescribed orbital derivative",
   arXiv:2107.00634 (v1), https://arxiv.org/abs/2107.00634. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.CompleteLyapunov.Basic
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2107_00634.FlowBox

import Papers.arxiv_2107_00634.SingleFlowBox
import Papers.arxiv_2107_00634.StepTwoPatch

/-!
# Iterative Flow-Box Modification of Complete Lyapunov Functions

This module formalizes the iterative multi-flow-box modification proposition on open subsets
$U \subseteq \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) under standard Lean axioms:

Given a complete $C^l$ vector field $X$ on open $U \subseteq \mathbb{R}^n$ ($1 \le l$), a complete
$C^l$-Lyapunov function $\tau$ with $\dot{\tau}_X < 0$ on $U \setminus \mathcal{R}_X$, a finite
strictly decreasing sequence of level values $s_0 > \cdots > s_{N-1}$, and nested transverse level
sections $\overline{V_i} \subseteq W_i$ at level $s_i$ satisfying the open-flow-box bound
$\dot{\tau}_X < -N - 3$ on $\bigcup_i \mathcal{W}_{s_i, i+2}$, induction over $m = 0, \dots, N$
using `exists_modified_lyapunov_single_flowBox_coords` and forward-slab disjointness across
strictly decreasing levels yields a complete $C^l$-Lyapunov function $\overline{\tau}_K$ such that:
1. $\overline{\tau}_K = \tau$ on $U \setminus \bigcup_i \mathcal{W}_{s_i, i+2}$,
2. $\dot{\overline{\tau}}_K = -1$ on an open neighborhood of
   $\bigcup_i \overline{\mathcal{V}_{s_i, 1}}$ (and hence of any compact set
   $K \subseteq \bigcup_i \mathcal{V}_{s_i, 1}$),
3. $\dot{\overline{\tau}}_K < 0$ everywhere on $U \setminus \mathcal{R}_X$, and
4. $\{p \in U \mid \nabla \overline{\tau}_K(p) = 0\} = \mathcal{R}_X$.

## Main declarations

* `Papers.arxiv_2107_00634.exists_modified_lyapunov_cover`
* `Papers.arxiv_2107_00634.exists_modified_lyapunov_on_compact`

## Source correspondence

* Source preprint: `arXiv:2107.00634v1`, Section 3 (``), equation `\eqref{E2}` and
  Proposition `\ref{P1}` with its inductive proof (lines 350–365, 397–440):
  `exists_modified_lyapunov_cover` and `exists_modified_lyapunov_on_compact` (including the strict
  orbital-decrease hypothesis $\dot{\tau}_X < 0$ on $U \setminus \mathcal{R}_X$ on the input
  complete Lyapunov function required for the critical-set identity `(iii)`).

## Formalization Notes

* `arXiv:2107.00634v1`, Proposition 3.1(iii) (``, lines 357–365): Proposition 3.1 assumes
  an arbitrary complete $C^l$-Lyapunov function $\tau$ satisfying `\eqref{E2}` and concludes
  $\{p \in U \mid \nabla \overline{\tau}_K(p) = 0\} = \mathcal{R}_X$. Under Definitions 2.5 and
  2.7, $\tau$ may have an inflection point outside
  $\mathcal{R}_X \cup \bigcup_i \mathcal{W}_{s_i, i+1}$ where $\nabla \tau = 0$, which
  $\overline{\tau}_K$ inherits; see
  `Papers.arxiv_2107_00634.not_exists_modified_lyapunov_criticalSet_cubicDrift`. Assuming
  $\dot{\tau}_X < 0$ on $U \setminus \mathcal{R}_X$ (satisfied by the smooth complete Lyapunov
  function $\tau'$ prior to rescaling) restores `(iii)`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Metric Real Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2107_00634

/-! ### Iterative flow-box modification across a finite level cover -/

section CoverModification

variable {n : ℕ}

/-- Iterative multi-flow-box modification of a complete $C^l$-Lyapunov function: given a complete
$C^l$-Lyapunov function $\tau$ ($1 \le l$) for a complete $C^l$ vector field $X$ on open
$U \subseteq \mathbb{R}^n$ with $\dot{\tau}_X < 0$ on $U \setminus \mathcal{R}_X$, a finite
strictly decreasing sequence of level values $s_0 > \cdots > s_{N-1}$, and nested transverse level
sections $\overline{V_i} \subseteq W_i$ at level $s_i$ such that $\dot{\tau}_X < -N - 3$ on every
enlarged open flow box `flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ)`, there exists a complete
$C^l$-Lyapunov function $\overline{\tau}_K$ on $U$ such that:
1. $\overline{\tau}_K = \tau$ on $U \setminus \bigcup_i \mathcal{W}_{s_i, i+2}$,
2. $\dot{\overline{\tau}}_K = -1$ on an open neighborhood of
   $\bigcup_i \overline{\mathcal{V}_{s_i, 1}}$,
3. $\dot{\overline{\tau}}_K < 0$ everywhere on $U \setminus \mathcal{R}_X$, and
4. $\{p \in U \mid \nabla \overline{\tau}_K(p) = 0\} = \mathcal{R}_X$. -/
theorem exists_modified_lyapunov_cover {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ODE.IsCompleteLyapunovOn l U X τ)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {N : ℕ} {s : Fin N → ℝ} (hs_anti : StrictAnti s)
    {V W : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hV : ∀ i, IsLevelSection U X τ (s i) (V i))
    (hW : ∀ i, IsLevelSection U X τ (s i) (W i))
    (hVW : ∀ i, closure (V i) ⊆ W i)
    (hbound : ∀ i : Fin N, ∀ p ∈ flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
      Dynamics.orbitalDeriv X τ p < -(N : ℝ) - 3) :
    ∃ (τ_bar : EuclideanSpace ℝ (Fin n) → ℝ) (U_bar : Set (EuclideanSpace ℝ (Fin n))),
      ODE.IsCompleteLyapunovOn l U X τ_bar ∧
      EqOn τ_bar τ (U \ ⋃ i : Fin N, flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ)) ∧
      IsOpen U_bar ∧
      (⋃ i : Fin N, closedFlowBox U X (V i) 1) ⊆ U_bar ∧
      U_bar ⊆ U ∧
      (∀ p ∈ U_bar, Dynamics.orbitalDeriv X τ_bar p = -1) ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_bar p < 0) ∧
      {p ∈ U | ∇ τ_bar p = 0} = ODE.chainRecurrentSetOn U X := by
  classical
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hτ1 : ContDiffOn ℝ 1 τ U := hτ.contDiffOn.of_le (by exact_mod_cast hl)
  have hbound_closed : ∀ i : Fin N,
      ∀ p ∈ closedFlowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
        Dynamics.orbitalDeriv X τ p ≤ -(N : ℝ) - 3 := by
    intro i p hp_cbox
    have hT_pos : (0 : ℝ) < ((i.val + 2 : ℕ) : ℝ) := by positivity
    have hcl_eq := closedFlowBox_eq_closure_flowBox hl hU hX hc (hW i) hT_pos
    have hp_cl : p ∈ closure (flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ)) :=
      hcl_eq ▸ hp_cbox
    have hpU : p ∈ U := (closedFlowBox_subset hl hU hX hc (hW i) _ hp_cbox).1
    have hc_at : ContinuousAt (Dynamics.orbitalDeriv X τ) p :=
      (Dynamics.continuousOn_orbitalDeriv hU hX1.continuousOn hτ1).continuousAt
        (hU.mem_nhds hpU)
    by_contra hgt
    rw [not_le] at hgt
    have hnhds : Dynamics.orbitalDeriv X τ ⁻¹' Ioi (-(N : ℝ) - 3) ∈ 𝓝 p :=
      hc_at.preimage_mem_nhds (Ioi_mem_nhds hgt)
    obtain ⟨y, hy_gt, hy_box⟩ := mem_closure_iff_nhds.mp hp_cl _ hnhds
    linarith [mem_Ioi.mp hy_gt, hbound i y hy_box]
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ (τ_m : EuclideanSpace ℝ (Fin n) → ℝ) (U_m : Set (EuclideanSpace ℝ (Fin n))),
        ODE.IsCompleteLyapunovOn l U X τ_m ∧
        EqOn τ_m τ (U \ ⋃ (i : Fin N) (_ : i.val < m),
          flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ)) ∧
        IsOpen U_m ∧
        (⋃ (i : Fin N) (_ : i.val < m), closedFlowBox U X (V i) 1) ⊆ U_m ∧
        U_m ⊆ U ∧
        (∀ p ∈ U_m, Dynamics.orbitalDeriv X τ_m p = -1) ∧
        (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_m p < 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨τ, ∅, hτ, fun _ _ ↦ rfl, isOpen_empty, ?_, empty_subset U,
        fun _ h ↦ False.elim h, hneg⟩
      simp
    | succ m ih =>
      intro hmN
      have hm_lt : m < N := hmN
      obtain ⟨τ_m, U_m, hτ_m, heq_m, hU_m_open, hM_sub_m, hU_m_sub, hU_m_orb, hneg_m⟩ :=
        ih (Nat.le_of_lt hm_lt)
      let i₀ : Fin N := ⟨m, hm_lt⟩
      let M_m : Set (EuclideanSpace ℝ (Fin n)) :=
        ⋃ (j : Fin N) (_ : j.val < m), closedFlowBox U X (V j) 1
      have hM_m_closed : IsClosed M_m := by
        let S_fin : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val < m
        have hM_eq : M_m = ⋃ j ∈ S_fin, closedFlowBox U X (V j) 1 := by
          ext x
          simp [M_m, S_fin]
        rw [hM_eq]
        exact isClosed_biUnion_finset fun j _ ↦
          (isCompact_closedFlowBox hl hU hX hc (hV j) 1).isClosed
      let slab : Set (EuclideanSpace ℝ (Fin n)) :=
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X p.1 p.2) ''
          (Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) ×ˢ closure (W i₀))
      have hslab_disj_cl : Disjoint slab
          (closure (⋃ (j : Fin N) (_ : j.val < m),
            flowBox U X (W j) ((j.val + 2 : ℕ) : ℝ))) := by
        let S_fin : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val < m
        have hU_eq :
            (⋃ (j : Fin N) (_ : j.val < m), flowBox U X (W j) ((j.val + 2 : ℕ) : ℝ)) =
              ⋃ j ∈ S_fin, flowBox U X (W j) ((j.val + 2 : ℕ) : ℝ) := by
          ext x
          simp [S_fin]
        rw [hU_eq, S_fin.closure_biUnion, disjoint_left]
        rintro p ⟨⟨t, q⟩, ⟨ht, hqW⟩, rfl⟩ hp_cl
        simp only [mem_iUnion, exists_prop] at hp_cl
        obtain ⟨j, hj, hp_clj⟩ := hp_cl
        rw [Finset.mem_filter] at hj
        have hp_cbox := closure_flowBox_subset_closedFlowBox hl hU hX hc (hW j)
          ((j.val + 2 : ℕ) : ℝ) hp_clj
        obtain ⟨t_j, ht_j, q_j, hq_j, hfl_j⟩ := mem_closedFlowBox_iff.mp hp_cbox
        have hq_lvl := (hW i₀).closure_subset_levelHyperSurface hτ1 hqW
        have hq_j_lvl := (hW j).closure_subset_levelHyperSurface hτ1 hq_j
        have hq_diff := levelHyperSurface_subset_diff hq_lvl
        have hqj_diff := levelHyperSurface_subset_diff hq_j_lvl
        have hdiff_nonneg : 0 ≤ t - t_j := by
          have ht_ge : ((m + 1 : ℕ) : ℝ) ≤ t := ht.1
          have hj_le : ((j.val + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show j.val + 2 ≤ m + 1 by omega)
          linarith [ht_j.2]
        have hq_j_eq : q_j = ODE.localFlow U X (t - t_j) q := by
          calc q_j = ODE.localFlow U X (-t_j) (ODE.localFlow U X t_j q_j) := by
                rw [hc.localFlow_add hU hX1 t_j (-t_j) hqj_diff.1,
                  add_neg_cancel, ODE.localFlow_zero]
            _ = ODE.localFlow U X (-t_j) (ODE.localFlow U X t q) := by rw [hfl_j]
            _ = ODE.localFlow U X (t - t_j) q := by
                rw [hc.localFlow_add hU hX1 t (-t_j) hq_diff.1, add_comm t (-t_j), sub_eq_neg_add]
        have hτ_le : τ q_j ≤ τ q := by
          rw [hq_j_eq]
          rcases eq_or_lt_of_le hdiff_nonneg with h0 | hpos
          · rw [← h0, ODE.localFlow_zero]
          · have hanti := strictAnti_comp_localFlow hl hU hX hc hτ.contDiffOn hneg hq_diff
            have h0_lt : τ (ODE.localFlow U X (t - t_j) q) < τ (ODE.localFlow U X 0 q) :=
              hanti hpos
            rw [ODE.localFlow_zero] at h0_lt
            exact h0_lt.le
        have hs_lt : s i₀ < s j := hs_anti (show j < i₀ from hj.2)
        have hτ_q : τ q = s i₀ := (mem_levelHyperSurface_iff.mp hq_lvl).2.1
        have hτ_qj : τ q_j = s j := (mem_levelHyperSurface_iff.mp hq_j_lvl).2.1
        linarith
      have hbound_m : ∀ p ∈ slab,
          Dynamics.orbitalDeriv X τ_m p ≤ -((m + 1 : ℕ) : ℝ) - 3 := by
        intro p hp
        have hp_cbox : p ∈ closedFlowBox U X (W i₀) ((i₀.val + 2 : ℕ) : ℝ) := by
          obtain ⟨⟨t, q⟩, ⟨ht, hqW⟩, rfl⟩ := hp
          have h1 : ((m + 1 : ℕ) : ℝ) ≤ t := ht.1
          have h2 : t ≤ ((m + 1 : ℕ) : ℝ) + 1 := ht.2
          have h3 : ((i₀.val + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
            simp only [i₀]; push_cast; ring
          exact mem_closedFlowBox_iff.mpr ⟨t, ⟨by linarith, by linarith⟩, q, hqW, rfl⟩
        have hp_U : p ∈ U := (closedFlowBox_subset hl hU hX hc (hW i₀) _ hp_cbox).1
        have hopen_out : IsOpen
            (U \ closure (⋃ (j : Fin N) (_ : j.val < m),
              flowBox U X (W j) ((j.val + 2 : ℕ) : ℝ))) :=
          hU.sdiff isClosed_closure
        have hp_out : p ∈ U \ closure (⋃ (j : Fin N) (_ : j.val < m),
            flowBox U X (W j) ((j.val + 2 : ℕ) : ℝ)) :=
          ⟨hp_U, disjoint_left.mp hslab_disj_cl hp⟩
        have hev : τ_m =ᶠ[𝓝 p] τ := by
          filter_upwards [hopen_out.mem_nhds hp_out] with y hy
          exact heq_m ⟨hy.1, fun hyU ↦ hy.2 (subset_closure hyU)⟩
        rw [Dynamics.orbitalDeriv_congr_nhds rfl hev]
        have hmN_le : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
        linarith [hbound_closed i₀ p hp_cbox]
      obtain ⟨τ_next, U_next, hτ_next, heq_next, hU_next_open, hM_next, hU_next_sub,
          hU_next_orb, hneg_next⟩ :=
        exists_modified_lyapunov_single_flowBox_coords hl hU hX hc hτ.contDiffOn hneg hτ_m hneg_m
          (hM_m_closed.preimage continuous_subtype_val) hU_m_open hM_sub_m hU_m_sub hU_m_orb
          (hV i₀) (hW i₀) (hVW i₀) (by omega : 1 ≤ m + 1) hbound_m
      refine ⟨τ_next, U_next, hτ_next, ?_, hU_next_open, ?_, hU_next_sub, hU_next_orb, hneg_next⟩
      · intro x hx
        have hxU : x ∈ U := hx.1
        have hx_not_succ : x ∉ ⋃ (i : Fin N) (_ : i.val < m + 1),
            flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ) := hx.2
        have hx_not_i₀ : x ∉ flowBox U X (W i₀) (((m + 1 : ℕ) : ℝ) + 1) := by
          intro hmem
          apply hx_not_succ
          simp only [mem_iUnion, exists_prop]
          refine ⟨i₀, by simp [i₀], ?_⟩
          have heq_rad : ((i₀.val + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
            simp only [i₀]; push_cast; ring
          rwa [heq_rad]
        have hx_not_prev : x ∉ ⋃ (i : Fin N) (_ : i.val < m),
            flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ) := by
          intro hmem
          apply hx_not_succ
          simp only [mem_iUnion, exists_prop] at hmem ⊢
          obtain ⟨j, hj, hbox⟩ := hmem
          exact ⟨j, Nat.lt_succ_of_lt hj, hbox⟩
        rw [heq_next ⟨hxU, hx_not_i₀⟩, heq_m ⟨hxU, hx_not_prev⟩]
      · intro x hx
        simp only [mem_iUnion, exists_prop] at hx
        obtain ⟨j, hj, hbox⟩ := hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq_m
        · exact hM_next (Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj_lt, hbox⟩⟩))
        · have hj_eq : j = i₀ := Fin.ext hj_eq_m
          subst hj_eq
          exact hM_next (Or.inl hbox)
  obtain ⟨τ_bar, U_bar, hτ_bar, heq_bar, hU_bar_open, hcov_bar, hU_bar_sub,
      hU_bar_orb, hneg_bar⟩ := hind N le_rfl
  refine ⟨τ_bar, U_bar, hτ_bar, ?_, hU_bar_open, ?_, hU_bar_sub, hU_bar_orb, hneg_bar, ?_⟩
  · intro x hx
    apply heq_bar
    refine ⟨hx.1, fun hmem ↦ hx.2 ?_⟩
    simp only [mem_iUnion, exists_prop] at hmem ⊢
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨i, hi⟩
  · intro x hx
    apply hcov_bar
    simp only [mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, i.isLt, hi⟩
  · ext p
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hpU, hg0⟩
      by_contra hp_notR
      have horb0 : Dynamics.orbitalDeriv X τ_bar p = 0 := by
        rw [Dynamics.orbitalDeriv_eq_inner_gradient, hg0, inner_zero_left]
      exact (hneg_bar p ⟨hpU, hp_notR⟩).ne horb0
    · intro hpR
      exact ⟨ODE.chainRecurrentSetOn_subset (U := U) (X := X) hpR,
        hτ_bar.gradient_eq_zero_of_mem_chainRecurrentSetOn hl hU hX1 hpR⟩

/-- Covered-set specialization of `exists_modified_lyapunov_cover`: given a subset
$K \subseteq \mathbb{R}^n$ covered by the unit-time flow boxes $\bigcup_i \mathcal{V}_{s_i, 1}$ of
a complete $C^l$-Lyapunov function $\tau$ ($1 \le l$) with $\dot{\tau}_X < 0$ on
$U \setminus \mathcal{R}_X$ and $\dot{\tau}_X < -N - 3$ on $\bigcup_i \mathcal{W}_{s_i, i+2}$,
there exists a complete $C^l$-Lyapunov function $\overline{\tau}_K$ on $U$ agreeing with $\tau$
outside $\bigcup_i \mathcal{W}_{s_i, i+2}$, satisfying $\dot{\overline{\tau}}_K = -1$ on an open
neighborhood $U_{\mathrm{bar}} \subseteq U$ of $K$, $\dot{\overline{\tau}}_K < 0$ on
$U \setminus \mathcal{R}_X$, and $\{p \in U \mid \nabla \overline{\tau}_K(p) = 0\} =
\mathcal{R}_X$. -/
theorem exists_modified_lyapunov_on_compact {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ODE.IsCompleteLyapunovOn l U X τ)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {N : ℕ} {s : Fin N → ℝ} (hs_anti : StrictAnti s)
    {V W : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hV : ∀ i, IsLevelSection U X τ (s i) (V i))
    (hW : ∀ i, IsLevelSection U X τ (s i) (W i))
    (hVW : ∀ i, closure (V i) ⊆ W i)
    (hK_cov : K ⊆ ⋃ i : Fin N, flowBox U X (V i) 1)
    (hbound : ∀ i : Fin N, ∀ p ∈ flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
      Dynamics.orbitalDeriv X τ p < -(N : ℝ) - 3) :
    ∃ (τ_bar : EuclideanSpace ℝ (Fin n) → ℝ) (U_bar : Set (EuclideanSpace ℝ (Fin n))),
      ODE.IsCompleteLyapunovOn l U X τ_bar ∧
      EqOn τ_bar τ (U \ ⋃ i : Fin N, flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ)) ∧
      IsOpen U_bar ∧
      K ⊆ U_bar ∧
      U_bar ⊆ U ∧
      (∀ p ∈ U_bar, Dynamics.orbitalDeriv X τ_bar p = -1) ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_bar p < 0) ∧
      {p ∈ U | ∇ τ_bar p = 0} = ODE.chainRecurrentSetOn U X := by
  obtain ⟨τ_bar, U_bar, hτ_bar, heq_bar, hU_open, hcov_bar, hU_sub, horb_bar, hneg_bar, hcrit⟩ :=
    exists_modified_lyapunov_cover hl hU hX hc hτ hneg hs_anti hV hW hVW hbound
  have hK_cbox : K ⊆ ⋃ i : Fin N, closedFlowBox U X (V i) 1 :=
    hK_cov.trans (iUnion_mono fun i ↦ flowBox_subset_closedFlowBox)
  exact ⟨τ_bar, U_bar, hτ_bar, heq_bar, hU_open, hK_cbox.trans hcov_bar,
    hU_sub, horb_bar, hneg_bar, hcrit⟩

end CoverModification

end Papers.arxiv_2107_00634
