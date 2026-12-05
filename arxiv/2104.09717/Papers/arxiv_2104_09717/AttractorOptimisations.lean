module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karoliina Lehtinen, Paweł Parys, Sven
   Schewe, Dominik Wojtczak, "A Recursive Approach to Solving Parity Games in Quasipolynomial
   Time", arXiv:2104.09717, https://arxiv.org/abs/2104.09717, DOI:
   https://doi.org/10.46298/lmcs-18(1:8)2022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09717.Optimisations

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 5 Attractor-Invariance Optimisations (5 & 6) and Joint Witness

Formalization of Optimisations 5 and 6 from Section 5 (`main.tex:647-673`) of Lehtinen, Parys,
Schewe, and Wojtczak (`arXiv:2104.09717`), together with a concrete mixed-owner, non-degenerate
joint-hypothesis witness:

* **Optimisation 5** (`main.tex:647-671`): `solveWarsawAttrOpt`, replacing `Wopp = ∅`
  with `Attr_{p̄}(Wopp, G) = Wopp` (recomputing `H` before Line 9), proved via the greatest
  priority-`d`-free sub-dominion (`exists_greatest_subdominion_avoiding_priority`,
  `solveWarsawAttrOpt_correct`, `solveWarsawAttrOpt_eq_winningRegion`).
* **Optimisation 6** (`main.tex:672`): `solveLiverpoolAttrOpt`, skipping Call 3 when
  `Attr_{p̄}(Wopp, G₁) = Wopp` (`solveLiverpoolAttrOpt_correct`,
  `solveLiverpoolAttrOpt_eq_winningRegion`).
* **Joint Non-Degenerate Witness**: `jointWitnessGame` on `Fin 4` with mixed player ownership,
  genuine branching choices for both players, distinct priorities `1..4`, and nontrivial
  winning-region partition `W_E = {0, 1}`, `W_O = {2, 3}` (`jointWitness_spec`).
-/

public section

namespace Papers.arxiv_2104_09717

namespace ParityGame

section AttractorOptimisations

variable {V : Type*} (game : ParityGame V) [DecidableEq V] [DecidableRel game.graph.Adj]

/-! ### Optimisation 5: Attractor-Invariance Exit Condition in Algorithm 2 (`main.tex:647-671`) -/

private lemma card_sdiff_attractor_lt_of_ne {p : Player} {G H W : Finset V}
    (hWH : W ⊆ H) (hHG : H ⊆ G) (hne : game.attractor p W G ≠ W) :
    (G \ game.attractor p W G).card < G.card := by
  have hWG : W ⊆ G := hWH.trans hHG
  have hW_sub_A : W ⊆ game.attractor p W G := game.subset_attractor hWG
  have hA_ne : (game.attractor p W G).Nonempty := by
    by_contra hA0
    rw [Finset.not_nonempty_iff_eq_empty] at hA0
    have hW0 : W = ∅ := Finset.subset_empty.mp (hA0 ▸ hW_sub_A)
    exact hne (by rw [hA0, hW0])
  exact Finset.card_lt_card (Finset.sdiff_ssubset (game.attractor_subset p W G) hA_ne)

/-- Loop helper for **Optimisation 5** (`main.tex:647-671`): iterates until
`Attr_{p̄}(W, G) = W`, still applying `G := G \ Attr_{p̄}(W, G)` on the final iteration. -/
def warsawAttrOptLoop (p : Player) (d : ℕ) (sub : Finset V → Finset V) (G : Finset V) :
    Finset V :=
  let Nd := G.filter (fun v ↦ game.priority v = d)
  let H := G \ game.attractor p Nd G
  let W := sub H ∩ H
  let A := game.attractor p.opponent W G
  let G' := G \ A
  if A = W then G'
  else warsawAttrOptLoop p d sub G'
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt_of_ne Finset.inter_subset_right Finset.sdiff_subset
    (by assumption)

/-- Algorithm 2 with **Optimisation 5** (`main.tex:647-671`): replaces `Wopp = ∅` with
`Attr_{p̄}(Wopp, G) = Wopp` in both loops, recomputing `H` after the `repeat` loop before
Line 9. -/
def solveWarsawAttrOpt (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : Finset V :=
  match d with
  | 0 => ∅
  | d' + 1 =>
    if G = ∅ ∨ pSelf ≤ 1 then ∅
    else
      let subHalf : Finset V → Finset V :=
        fun H ↦ solveWarsawAttrOpt p.opponent H d' (pOpp / 2) pSelf
      let G₁ := game.warsawAttrOptLoop p (d' + 1) subHalf G
      let Nd₁ := G₁.filter (fun v ↦ game.priority v = d' + 1)
      let H₁ := G₁ \ game.attractor p Nd₁ G₁
      let W₀ := solveWarsawAttrOpt p.opponent H₁ d' pOpp pSelf ∩ H₁
      let A₀ := game.attractor p.opponent W₀ G₁
      let G₂ := G₁ \ A₀
      if A₀ = W₀ then G₂
      else game.warsawAttrOptLoop p (d' + 1) subHalf G₂

private lemma warsawAttrOptLoop_subset (p : Player) (d : ℕ) (sub : Finset V → Finset V)
    (G : Finset V) :
    game.warsawAttrOptLoop p d sub G ⊆ G := by
  unfold warsawAttrOptLoop
  dsimp only
  split_ifs
  · exact Finset.sdiff_subset
  · exact (warsawAttrOptLoop_subset p d sub _).trans Finset.sdiff_subset
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt_of_ne Finset.inter_subset_right Finset.sdiff_subset
    (by assumption)

/-- `solveWarsawAttrOpt` always returns a subset of its input `G`. -/
theorem solveWarsawAttrOpt_subset (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    game.solveWarsawAttrOpt p G d pSelf pOpp ⊆ G := by
  cases d with
  | zero => exact Finset.empty_subset G
  | succ d' =>
    rw [solveWarsawAttrOpt]
    dsimp only
    split_ifs
    · exact Finset.empty_subset G
    · exact Finset.sdiff_subset.trans (game.warsawAttrOptLoop_subset p (d' + 1) _ G)
    · exact (game.warsawAttrOptLoop_subset p (d' + 1) _ _).trans
        (Finset.sdiff_subset.trans (game.warsawAttrOptLoop_subset p (d' + 1) _ G))

/-- Loop invariant for `warsawAttrOptLoop`:
returns a `p`-closed subset `G_end ⊆ G` preserving small `p`-dominions, together with the
pre-exit subgame `G_prev` (`G_end = G_prev \ W_prev`, `Attr_{p̄}(W_prev, G_prev) = W_prev`). -/
private lemma warsawAttrOptLoop_spec {p : Player} {d : ℕ} {sub : Finset V → Finset V}
    {G : Finset V} (hG : game.IsSubgame G) (hsub_le : ∀ H, sub H ⊆ H)
    (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let G_end := game.warsawAttrOptLoop p d sub G
    game.IsClosed p G G_end ∧
    (∀ D, game.IsDominion p G D →
      (∀ H, game.IsSubgame H → (∀ v ∈ H, game.priority v ≤ d - 1) →
        game.IsDominion p H (D ∩ H) → Disjoint (D ∩ H) (sub H)) →
      game.IsDominion p G_end D) ∧
    (∃ G_prev, game.IsClosed p G G_prev ∧
      let H_prev := G_prev \ game.attractor p (G_prev.filter (fun v ↦ game.priority v = d)) G_prev
      let W_prev := sub H_prev
      game.attractor p.opponent W_prev G_prev = W_prev ∧
      G_end = G_prev \ W_prev) := by
  dsimp only
  unfold warsawAttrOptLoop
  dsimp only
  set Nd := G.filter (fun v ↦ game.priority v = d)
  set H := G \ game.attractor p Nd G
  have hW_eq : sub H ∩ H = sub H := Finset.inter_eq_left.mpr (hsub_le H)
  set A := game.attractor p.opponent (sub H ∩ H) G
  set G' := G \ A
  have hG'_cl : game.IsClosed p G G' := by
    simpa [Player.opponent_opponent] using
      game.isClosed_sdiff_attractor p.opponent (sub H ∩ H) G
  have hG'_sub : game.IsSubgame G' := hG'_cl.isSubgame hG
  have hG'_max : ∀ v ∈ G', game.priority v ≤ d := fun v hv ↦ hd_max v (Finset.sdiff_subset hv)
  have hD_step : ∀ D, game.IsDominion p G D →
      (∀ H', game.IsSubgame H' → (∀ v ∈ H', game.priority v ≤ d - 1) →
        game.IsDominion p H' (D ∩ H') → Disjoint (D ∩ H') (sub H')) →
      game.IsDominion p G' D := by
    intro D hD hdisj
    have hH_cl : game.IsClosed p.opponent G H := game.isClosed_sdiff_attractor p Nd G
    have hH_sub : game.IsSubgame H := hH_cl.isSubgame hG
    have hH_max : ∀ v ∈ H, game.priority v ≤ d - 1 := by
      intro v hvH
      obtain ⟨hvG, hvNotA⟩ := Finset.mem_sdiff.mp hvH
      have hle := hd_max v hvG
      have hne : game.priority v ≠ d := fun heq ↦
        hvNotA (game.subset_attractor (Finset.filter_subset _ G) (Finset.mem_filter.mpr ⟨hvG, heq⟩))
      omega
    have hDH_disj := hdisj H hH_sub hH_max (game.isDominion_inter_of_isClosed hG hD hH_cl)
    have hD_disj : Disjoint D (sub H) := by
      rw [Finset.disjoint_left]
      intro v hvD hvW
      exact Finset.disjoint_left.mp hDH_disj (Finset.mem_inter.mpr ⟨hvD, hsub_le H hvW⟩) hvW
    have hG'_eq : G' = G \ game.attractor p.opponent (sub H) G := by simp only [G', A, hW_eq]
    rw [hG'_eq]
    exact game.isDominion_sdiff_attractor hG hD ((hsub_le H).trans Finset.sdiff_subset) hD_disj
  split_ifs with hAW
  · have hA_eq : game.attractor p.opponent (sub H) G = sub H := by
      simpa only [A, hW_eq] using hAW
    refine ⟨hG'_cl, hD_step, G, game.isClosed_self hG, hA_eq, ?_⟩
    simp only [G', A, hW_eq, hA_eq]
    rfl
  · obtain ⟨hEnd_cl, hEnd_dom, G_prev, hGprev_cl, hprev_attr, hprev_eq⟩ :=
      warsawAttrOptLoop_spec (p := p) (d := d) (sub := sub) (G := G') hG'_sub hsub_le hG'_max
    exact ⟨hG'_cl.trans hEnd_cl, fun D hD hdisj ↦ hEnd_dom D (hD_step D hD hdisj) hdisj,
      G_prev, hG'_cl.trans hGprev_cl, hprev_attr, hprev_eq⟩
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt_of_ne Finset.inter_subset_right Finset.sdiff_subset hAW

/-- Key step shared by Optimisations 5 and 6 (`main.tex:664-672`):
if `W ⊆ H = G \ Attr_p(N_d, G)` is invariant under `Attr_{p̄}(·, G)` and contains every
`p̄`-dominion in `H` of size `≤ b`, then whenever the greatest priority-`d`-free `p̄`-dominion
`C` inside a `p̄`-dominion `D` in `G` has size `≤ b`, `D` is disjoint from `G \ W`. -/
private lemma disjoint_of_attractor_invariant {p : Player} {G W D C : Finset V} {d b : ℕ}
    (hG : game.IsSubgame G)
    (hW_sub_H : W ⊆ G \ game.attractor p (G.filter (fun v ↦ game.priority v = d)) G)
    (hW_inv : game.attractor p.opponent W G = W)
    (hD_dom : game.IsDominion p.opponent G D)
    (hC_sub : C ⊆ D) (hC_dom_D : game.IsDominion p.opponent D C)
    (hC_nod : ∀ v ∈ C, game.priority v ≠ d)
    (hC_dich : C = D ∨ ∃ v ∈ game.attractor p.opponent C D, game.priority v = d)
    (hW_contains : ∀ E, game.IsDominion p.opponent
      (G \ game.attractor p (G.filter (fun v ↦ game.priority v = d)) G) E → E.card ≤ b → E ⊆ W)
    (hC_card : C.card ≤ b) :
    Disjoint D (G \ W) := by
  have hC_dom_G : game.IsDominion p.opponent G C :=
    hC_dom_D.of_isClosed_subgame hG (hD_dom.isClosed hG)
  have hC_disj_Nd : Disjoint C (G.filter (fun v ↦ game.priority v = d)) := by
    rw [Finset.disjoint_left]
    intro v hvC hvNd
    exact hC_nod v hvC (Finset.mem_filter.mp hvNd).2
  have hC_dom_H : game.IsDominion p.opponent
      (G \ game.attractor p (G.filter (fun v ↦ game.priority v = d)) G) C := by
    have h := game.isDominion_sdiff_attractor hG hC_dom_G (Finset.filter_subset _ G) hC_disj_Nd
    simpa [Player.opponent_opponent] using h
  have hC_sub_W : C ⊆ W := hW_contains C hC_dom_H hC_card
  have hC_eq_D : C = D := by
    rcases hC_dich with hEq | ⟨v, hvA, hvd⟩
    · exact hEq
    · have hvW : v ∈ W := by
        have hsubG : game.attractor p.opponent C D ⊆ game.attractor p.opponent C G :=
          game.attractor_subset_of_isClosed (hD_dom.isClosed hG) hC_sub
        have hmono : game.attractor p.opponent C G ⊆ game.attractor p.opponent W G :=
          game.attractor_mono hC_sub_W
        rw [hW_inv] at hmono
        exact hmono (hsubG hvA)
      have hvH := hW_sub_H hvW
      obtain ⟨hvG, hvNotA⟩ := Finset.mem_sdiff.mp hvH
      have hvNd : v ∈ G.filter (fun u ↦ game.priority u = d) := Finset.mem_filter.mpr ⟨hvG, hvd⟩
      exact absurd (game.subset_attractor (Finset.filter_subset _ G) hvNd) hvNotA
  rw [Finset.disjoint_left]
  intro v hvD hvGW
  rw [← hC_eq_D] at hvD
  exact (Finset.mem_sdiff.mp hvGW).2 (hC_sub_W hvD)

/-- Correctness of **Optimisation 5** (`main.tex:647-671`): `solveWarsawAttrOpt` satisfies the
full Lemma 5 specification. -/
theorem solveWarsawAttrOpt_correct {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveWarsawAttrOpt p G d pSelf pOpp
    game.IsClosed p G W ∧
    (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
    (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) := by
  suffices hmain : ∀ d : ℕ, ∀ (p : Player) (G : Finset V) (pSelf pOpp : ℕ),
      game.IsSubgame G → p.hasParity d → (∀ v ∈ G, game.priority v ≤ d) →
      let W := game.solveWarsawAttrOpt p G d pSelf pOpp
      game.IsClosed p G W ∧
      (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
      (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) by
    exact hmain d p G pSelf pOpp hG hd_par hd_max
  intro d
  induction d with
  | zero =>
    intro p G pSelf pOpp _ _ hd_max
    have hG0 := game.eq_empty_of_priority_le_zero hd_max
    subst hG0
    rw [solveWarsawAttrOpt]
    exact ⟨game.isClosed_empty p ∅, fun D hD _ ↦ hD.subset,
      fun D _ _ ↦ Finset.disjoint_empty_right D⟩
  | succ d' ih =>
    intro p G pSelf pOpp hG hd_par hd_max
    by_cases hbase : G = ∅ ∨ pSelf ≤ 1
    · rw [solveWarsawAttrOpt]
      simp only [hbase, ite_true]
      refine ⟨game.isClosed_empty p G, fun D hD hcard ↦ ?_,
        fun D _ _ ↦ Finset.disjoint_empty_right D⟩
      rcases hbase with rfl | hp1
      · exact hD.subset
      · have hD0 : D = ∅ := Finset.card_eq_zero.mp (by have := hD.card_ne_one hG; omega)
        subst hD0
        exact Finset.empty_subset ∅
    · rw [solveWarsawAttrOpt]
      simp only [hbase, ite_false]
      set subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsawAttrOpt p.opponent H d' (pOpp / 2) pSelf
      set G₁ := game.warsawAttrOptLoop p (d' + 1) subHalf G
      set Nd₁ := G₁.filter (fun v ↦ game.priority v = d' + 1)
      set H₁ := G₁ \ game.attractor p Nd₁ G₁
      have hd_sub_par : p.opponent.hasParity d' :=
        Player.hasParity_sub_one (Nat.succ_pos d') hd_par
      have hsub_le : ∀ H, subHalf H ⊆ H :=
        fun H ↦ game.solveWarsawAttrOpt_subset p.opponent H d' (pOpp / 2) pSelf
      have hW₀_inter : game.solveWarsawAttrOpt p.opponent H₁ d' pOpp pSelf ∩ H₁ =
          game.solveWarsawAttrOpt p.opponent H₁ d' pOpp pSelf :=
        Finset.inter_eq_left.mpr (game.solveWarsawAttrOpt_subset p.opponent H₁ d' pOpp pSelf)
      rw [hW₀_inter]
      set W₀ := game.solveWarsawAttrOpt p.opponent H₁ d' pOpp pSelf
      set A₀ := game.attractor p.opponent W₀ G₁
      set G₂ := G₁ \ A₀
      have hW₀_le : W₀ ⊆ H₁ := game.solveWarsawAttrOpt_subset p.opponent H₁ d' pOpp pSelf
      obtain ⟨hG₁_cl, hG₁_dom, G_prev, hGprev_cl, hWprev_inv, hG₁_eq_sdiff⟩ :=
        game.warsawAttrOptLoop_spec (p := p) (d := d' + 1) (sub := subHalf) hG hsub_le hd_max
      have hG₁_sub : game.IsSubgame G₁ := hG₁_cl.isSubgame hG
      have hG₁_max : ∀ v ∈ G₁, game.priority v ≤ d' + 1 :=
        fun v hv ↦ hd_max v (hG₁_cl.subset hv)
      have hH₁_cl : game.IsClosed p.opponent G₁ H₁ := game.isClosed_sdiff_attractor p Nd₁ G₁
      have hH₁_sub : game.IsSubgame H₁ := hH₁_cl.isSubgame hG₁_sub
      have hH₁_max : ∀ v ∈ H₁, game.priority v ≤ d' := by
        intro v hvH₁
        obtain ⟨hvG₁, hvNotA⟩ := Finset.mem_sdiff.mp hvH₁
        have hle := hG₁_max v hvG₁
        have hne : game.priority v ≠ d' + 1 := fun heq ↦
          hvNotA (game.subset_attractor (Finset.filter_subset _ G₁)
            (Finset.mem_filter.mpr ⟨hvG₁, heq⟩))
        omega
      have hsubHalf_self_disj : ∀ (D : Finset V), D.card ≤ pSelf →
          ∀ H, game.IsSubgame H → (∀ v ∈ H, game.priority v ≤ d') →
          game.IsDominion p H (D ∩ H) → Disjoint (D ∩ H) (subHalf H) := by
        intro D hcard H hH hHmax hDH
        have hIH := (ih p.opponent H (pOpp / 2) pSelf hH hd_sub_par hHmax).2.2
        exact hIH (D ∩ H) (by simpa [Player.opponent_opponent] using hDH)
          ((Finset.card_le_card Finset.inter_subset_left).trans hcard)
      obtain ⟨_, hW₀_opp, hW₀_self⟩ := ih p.opponent H₁ pOpp pSelf hH₁_sub hd_sub_par hH₁_max
      have hG₂_cl_G₁ : game.IsClosed p G₁ G₂ := by
        simpa [Player.opponent_opponent] using game.isClosed_sdiff_attractor p.opponent W₀ G₁
      have hG₂_cl_G : game.IsClosed p G G₂ := hG₁_cl.trans hG₂_cl_G₁
      have hG₂_sub : game.IsSubgame G₂ := hG₂_cl_G₁.isSubgame hG₁_sub
      have hG₂_max : ∀ v ∈ G₂, game.priority v ≤ d' + 1 :=
        fun v hv ↦ hG₁_max v (Finset.sdiff_subset hv)
      have hD_in_G₂ : ∀ D, game.IsDominion p G D → D.card ≤ pSelf → game.IsDominion p G₂ D := by
        intro D hD hcard
        have hD_G₁ := hG₁_dom D hD (hsubHalf_self_disj D hcard)
        have hDH₁ := game.isDominion_inter_of_isClosed hG₁_sub hD_G₁ hH₁_cl
        have hDH₁_disj := hW₀_self (D ∩ H₁) (by simpa [Player.opponent_opponent] using hDH₁)
          ((Finset.card_le_card Finset.inter_subset_left).trans hcard)
        have hD_disj_W₀ : Disjoint D W₀ := by
          rw [Finset.disjoint_left]
          intro v hvD hvW
          exact Finset.disjoint_left.mp hDH₁_disj
            (Finset.mem_inter.mpr ⟨hvD, hW₀_le hvW⟩) hvW
        exact game.isDominion_sdiff_attractor hG₁_sub hD_G₁
          (hW₀_le.trans Finset.sdiff_subset) hD_disj_W₀
      by_cases hA₀ : A₀ = W₀
      · simp only [hA₀, ite_true]
        refine ⟨hG₂_cl_G, fun D hD hcard ↦ (hD_in_G₂ D hD hcard).subset, fun D hD hcard ↦ ?_⟩
        have hDG₁_dom : game.IsDominion p.opponent G₁ (D ∩ G₁) :=
          game.isDominion_inter_of_isClosed hG hD
            (by simpa [Player.opponent_opponent] using hG₁_cl)
        obtain ⟨C, hC_sub, hC_dom, hC_nod, _, hC_dich⟩ :=
          game.exists_greatest_subdominion_avoiding_priority (hDG₁_dom.isSubgame hG₁_sub)
            (hDG₁_dom.isDominion_self hG₁_sub)
            (fun v hv ↦ hG₁_max v (Finset.mem_inter.mp hv).2) hd_par
        have hC_card : C.card ≤ pOpp :=
          (Finset.card_le_card (hC_sub.trans Finset.inter_subset_left)).trans hcard
        have hdisj := game.disjoint_of_attractor_invariant hG₁_sub hW₀_le hA₀
          hDG₁_dom hC_sub hC_dom hC_nod hC_dich hW₀_opp hC_card
        rw [Finset.disjoint_left]
        intro v hvD hvG₂
        have hvG₁W : v ∈ G₁ \ W₀ := by
          have := hvG₂
          simp only [G₂, hA₀] at this
          exact this
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_inter.mpr ⟨hvD, (Finset.mem_sdiff.mp hvG₁W).1⟩) hvG₁W
      · simp only [hA₀, ite_false]
        obtain ⟨hG₃_cl_G₂, hG₃_dom, G_prev₂, hGprev₂_cl, hWprev₂_inv, hG₃_eq_sdiff⟩ :=
          game.warsawAttrOptLoop_spec (p := p) (d := d' + 1) (sub := subHalf)
            hG₂_sub hsub_le hG₂_max
        set G₃ := game.warsawAttrOptLoop p (d' + 1) subHalf G₂
        have hG₃_cl_G : game.IsClosed p G G₃ := hG₂_cl_G.trans hG₃_cl_G₂
        refine ⟨hG₃_cl_G, fun D hD hcard ↦
            (hG₃_dom D (hD_in_G₂ D hD hcard) (hsubHalf_self_disj D hcard)).subset,
          fun D hD hcard ↦ ?_⟩
        have hDG₂_card : (D ∩ G₂).card ≤ pOpp / 2 := by
          set H_prev := G_prev \ game.attractor p
            (G_prev.filter (fun v ↦ game.priority v = d' + 1)) G_prev
          set W_prev := subHalf H_prev
          have hGprev_sub : game.IsSubgame G_prev := hGprev_cl.isSubgame hG
          have hGprev_max : ∀ v ∈ G_prev, game.priority v ≤ d' + 1 :=
            fun v hv ↦ hd_max v (hGprev_cl.subset hv)
          have hHprev_cl : game.IsClosed p.opponent G_prev H_prev :=
            game.isClosed_sdiff_attractor p _ G_prev
          have hHprev_sub : game.IsSubgame H_prev := hHprev_cl.isSubgame hGprev_sub
          have hHprev_max : ∀ v ∈ H_prev, game.priority v ≤ d' := by
            intro v hvH
            obtain ⟨hvGp, hvNotA⟩ := Finset.mem_sdiff.mp hvH
            have hle := hGprev_max v hvGp
            have hne : game.priority v ≠ d' + 1 := fun heq ↦
              hvNotA (game.subset_attractor (Finset.filter_subset _ G_prev)
                (Finset.mem_filter.mpr ⟨hvGp, heq⟩))
            omega
          have hDprev_dom : game.IsDominion p.opponent G_prev (D ∩ G_prev) :=
            game.isDominion_inter_of_isClosed hG hD
              (by simpa [Player.opponent_opponent] using hGprev_cl)
          obtain ⟨C, hC_sub, hC_dom, hC_nod, _, hC_dich⟩ :=
            game.exists_greatest_subdominion_avoiding_priority (hDprev_dom.isSubgame hGprev_sub)
              (hDprev_dom.isDominion_self hGprev_sub)
              (fun v hv ↦ hGprev_max v (Finset.mem_inter.mp hv).2) hd_par
          have hG₁_eq : G₁ = G_prev \ W_prev := hG₁_eq_sdiff
          by_cases hC_le : C.card ≤ pOpp / 2
          · have hdisj_G₁ : Disjoint (D ∩ G_prev) (G_prev \ W_prev) :=
              game.disjoint_of_attractor_invariant hGprev_sub
                (hsub_le H_prev) hWprev_inv hDprev_dom hC_sub hC_dom hC_nod hC_dich
                (ih p.opponent H_prev (pOpp / 2) pSelf hHprev_sub hd_sub_par hHprev_max).2.1 hC_le
            have hDG₂_empty : D ∩ G₂ = ∅ := by
              rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
              intro v hvD hvG₂
              have hvG₁ : v ∈ G₁ := Finset.sdiff_subset hvG₂
              rw [hG₁_eq] at hvG₁
              exact Finset.disjoint_left.mp hdisj_G₁
                (Finset.mem_inter.mpr ⟨hvD, (Finset.mem_sdiff.mp hvG₁).1⟩) hvG₁
            rw [hDG₂_empty, Finset.card_empty]
            exact Nat.zero_le _
          · have hC_dom_Gprev : game.IsDominion p.opponent G_prev C :=
              hC_dom.of_isClosed_subgame hGprev_sub (hDprev_dom.isClosed hGprev_sub)
            have hG₁_cl_Gprev : game.IsClosed p G_prev G₁ := by
              rw [hG₁_eq, ← hWprev_inv]
              simpa [Player.opponent_opponent] using
                game.isClosed_sdiff_attractor p.opponent W_prev G_prev
            have hCG₁_dom_G₁ : game.IsDominion p.opponent G₁ (C ∩ G₁) :=
              game.isDominion_inter_of_isClosed hGprev_sub hC_dom_Gprev
                (by simpa [Player.opponent_opponent] using hG₁_cl_Gprev)
            have hCG₁_disj_Nd : Disjoint (C ∩ G₁) Nd₁ := by
              rw [Finset.disjoint_left]
              intro v hv hvNd
              exact hC_nod v (Finset.mem_inter.mp hv).1 (Finset.mem_filter.mp hvNd).2
            have hCG₁_dom_H₁ : game.IsDominion p.opponent H₁ (C ∩ G₁) := by
              have h := game.isDominion_sdiff_attractor hG₁_sub hCG₁_dom_G₁
                (Finset.filter_subset _ G₁) hCG₁_disj_Nd
              simpa [Player.opponent_opponent] using h
            have hCG₁_card : (C ∩ G₁).card ≤ pOpp :=
              (Finset.card_le_card
                (Finset.inter_subset_left.trans (hC_sub.trans Finset.inter_subset_left))).trans
                hcard
            have hCG₁_sub_W₀ : C ∩ G₁ ⊆ W₀ := hW₀_opp (C ∩ G₁) hCG₁_dom_H₁ hCG₁_card
            have hC_disj_G₂ : Disjoint C G₂ := by
              rw [Finset.disjoint_left]
              intro v hvC hvG₂
              obtain ⟨hvG₁, hvNotA₀⟩ := Finset.mem_sdiff.mp hvG₂
              exact hvNotA₀ (game.subset_attractor (hW₀_le.trans Finset.sdiff_subset)
                (hCG₁_sub_W₀ (Finset.mem_inter.mpr ⟨hvC, hvG₁⟩)))
            have hsum : C.card + (D ∩ G₂).card ≤ D.card := by
              rw [← Finset.card_union_of_disjoint
                (hC_disj_G₂.mono_right Finset.inter_subset_right)]
              exact Finset.card_le_card
                (Finset.union_subset (hC_sub.trans Finset.inter_subset_left)
                  Finset.inter_subset_left)
            omega
        set H_prev₂ := G_prev₂ \ game.attractor p
          (G_prev₂.filter (fun v ↦ game.priority v = d' + 1)) G_prev₂
        set W_prev₂ := subHalf H_prev₂
        have hGprev₂_sub : game.IsSubgame G_prev₂ := hGprev₂_cl.isSubgame hG₂_sub
        have hGprev₂_max : ∀ v ∈ G_prev₂, game.priority v ≤ d' + 1 :=
          fun v hv ↦ hG₂_max v (hGprev₂_cl.subset hv)
        have hHprev₂_cl : game.IsClosed p.opponent G_prev₂ H_prev₂ :=
          game.isClosed_sdiff_attractor p _ G_prev₂
        have hHprev₂_sub : game.IsSubgame H_prev₂ := hHprev₂_cl.isSubgame hGprev₂_sub
        have hHprev₂_max : ∀ v ∈ H_prev₂, game.priority v ≤ d' := by
          intro v hvH
          obtain ⟨hvGp, hvNotA⟩ := Finset.mem_sdiff.mp hvH
          have hle := hGprev₂_max v hvGp
          have hne : game.priority v ≠ d' + 1 := fun heq ↦
            hvNotA (game.subset_attractor (Finset.filter_subset _ G_prev₂)
              (Finset.mem_filter.mpr ⟨hvGp, heq⟩))
          omega
        have hDprev₂_dom : game.IsDominion p.opponent G_prev₂ (D ∩ G_prev₂) :=
          game.isDominion_inter_of_isClosed hG hD
            (by simpa [Player.opponent_opponent] using hG₂_cl_G.trans hGprev₂_cl)
        obtain ⟨C₂, hC₂_sub, hC₂_dom, hC₂_nod, _, hC₂_dich⟩ :=
          game.exists_greatest_subdominion_avoiding_priority (hDprev₂_dom.isSubgame hGprev₂_sub)
            (hDprev₂_dom.isDominion_self hGprev₂_sub)
            (fun v hv ↦ hGprev₂_max v (Finset.mem_inter.mp hv).2) hd_par
        have hC₂_card : C₂.card ≤ pOpp / 2 :=
          (Finset.card_le_card
            (hC₂_sub.trans (Finset.inter_subset_inter_left hGprev₂_cl.subset))).trans hDG₂_card
        have hdisj_G₃ : Disjoint (D ∩ G_prev₂) (G_prev₂ \ W_prev₂) :=
          game.disjoint_of_attractor_invariant hGprev₂_sub
            (hsub_le H_prev₂) hWprev₂_inv hDprev₂_dom hC₂_sub hC₂_dom hC₂_nod hC₂_dich
            (ih p.opponent H_prev₂ (pOpp / 2) pSelf hHprev₂_sub hd_sub_par hHprev₂_max).2.1 hC₂_card
        rw [Finset.disjoint_left]
        intro v hvD hvG₃
        rw [hG₃_eq_sdiff] at hvG₃
        exact Finset.disjoint_left.mp hdisj_G₃
          (Finset.mem_inter.mpr ⟨hvD, (Finset.mem_sdiff.mp hvG₃).1⟩) hvG₃

/-- Winning-region correctness for **Optimisation 5**. -/
theorem solveWarsawAttrOpt_eq_winningRegion {p : Player} {G : Finset V} {d : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    game.solveWarsawAttrOpt p G d G.card G.card = game.winningRegion p G ∧
    G \ game.solveWarsawAttrOpt p G d G.card G.card = game.winningRegion p.opponent G := by
  obtain ⟨hcl, hself, hopp⟩ :=
    game.solveWarsawAttrOpt_correct (pSelf := G.card) (pOpp := G.card) hG hd_par hd_max
  exact game.eq_winningRegion_of_dominion_bounds hG hcl.subset
    (fun D hD ↦ hself D hD (Finset.card_le_card hD.subset))
    (fun D hD ↦ hopp D hD (Finset.card_le_card hD.subset))

/-! ### Optimisation 6: Skipping Call 3 in Algorithm 1 (`main.tex:672`) -/

/-- Algorithm 1 with **Optimisation 6** (`main.tex:672`): skips the third recursive call (Line 8)
and returns `G₂` directly whenever `Attr_{p̄}(Wopp, G₁) = Wopp`. -/
def solveLiverpoolAttrOpt (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : Finset V :=
  if G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 then G
  else
    let G₁ := solveLiverpoolAttrOpt p G d pSelf (pOpp / 2)
    let Nd := G₁.filter (fun v ↦ game.priority v = d)
    let H := G₁ \ game.attractor p Nd G₁
    let Wopp := solveLiverpoolAttrOpt p.opponent H (d - 1) pOpp pSelf
    let Aopp := game.attractor p.opponent Wopp G₁
    let G₂ := G₁ \ Aopp
    if Aopp = Wopp then G₂
    else solveLiverpoolAttrOpt p G₂ d pSelf (pOpp / 2)
termination_by d + pSelf + pOpp
decreasing_by
  all_goals omega

/-- Correctness of **Optimisation 6** (`main.tex:672`): `solveLiverpoolAttrOpt` satisfies the
full Lemma 4 specification. -/
theorem solveLiverpoolAttrOpt_correct {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveLiverpoolAttrOpt p G d pSelf pOpp
    game.IsClosed p G W ∧
    (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
    (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) := by
  suffices hmain : ∀ k : ℕ, ∀ (p : Player) (G : Finset V) (d pSelf pOpp : ℕ),
      d + pSelf + pOpp ≤ k →
      game.IsSubgame G → p.hasParity d → (∀ v ∈ G, game.priority v ≤ d) →
      let W := game.solveLiverpoolAttrOpt p G d pSelf pOpp
      game.IsClosed p G W ∧
      (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
      (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) by
    exact hmain (d + pSelf + pOpp) p G d pSelf pOpp le_rfl hG hd_par hd_max
  intro k
  induction k with
  | zero =>
    intro p G d pSelf pOpp hk hG _ _
    have hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 := Or.inr (Or.inr (by omega))
    rw [solveLiverpoolAttrOpt]
    simp only [hbase, ite_true]
    refine ⟨game.isClosed_self hG, fun D hD _ ↦ hD.subset, fun D hD hcard ↦ ?_⟩
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (by have := hD.card_ne_one hG; omega)
    subst hD0
    exact Finset.disjoint_empty_left G
  | succ k ih =>
    intro p G d pSelf pOpp hk hG hd_par hd_max
    by_cases hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1
    · rw [solveLiverpoolAttrOpt]
      simp only [hbase, ite_true]
      refine ⟨game.isClosed_self hG, fun D hD _ ↦ hD.subset, fun D hD hcard ↦ ?_⟩
      rcases hbase with rfl | rfl | hp1
      · rw [Finset.subset_empty.mp hD.subset]; exact Finset.disjoint_empty_left ∅
      · have hG0 := game.eq_empty_of_priority_le_zero hd_max
        subst hG0
        rw [Finset.subset_empty.mp hD.subset]; exact Finset.disjoint_empty_left ∅
      · have hD0 : D = ∅ := Finset.card_eq_zero.mp (by have := hD.card_ne_one hG; omega)
        subst hD0; exact Finset.disjoint_empty_left G
    · have hnot : ¬ (G = ∅ ∨ d = 0 ∨ pOpp ≤ 1) := hbase
      push Not at hbase
      obtain ⟨_, hdne, hp⟩ := hbase
      rw [solveLiverpoolAttrOpt]
      simp only [hnot, ite_false]
      set G₁ := game.solveLiverpoolAttrOpt p G d pSelf (pOpp / 2)
      set Nd := G₁.filter (fun v ↦ game.priority v = d)
      set H := G₁ \ game.attractor p Nd G₁
      set Wopp := game.solveLiverpoolAttrOpt p.opponent H (d - 1) pOpp pSelf
      set Aopp := game.attractor p.opponent Wopp G₁
      set G₂ := G₁ \ Aopp
      obtain ⟨hG₁_cl, hG₁_self, hG₁_opp⟩ :=
        ih p G d pSelf (pOpp / 2) (by omega) hG hd_par hd_max
      have hG₁_sub : game.IsSubgame G₁ := hG₁_cl.isSubgame hG
      have hG₁_max : ∀ v ∈ G₁, game.priority v ≤ d := fun v hv ↦ hd_max v (hG₁_cl.subset hv)
      have hH_cl : game.IsClosed p.opponent G₁ H := game.isClosed_sdiff_attractor p Nd G₁
      have hH_sub : game.IsSubgame H := hH_cl.isSubgame hG₁_sub
      have hd_sub_par : p.opponent.hasParity (d - 1) :=
        Player.hasParity_sub_one (by omega) hd_par
      have hH_max : ∀ v ∈ H, game.priority v ≤ d - 1 := by
        intro v hvH
        obtain ⟨hvG₁, hvNotA⟩ := Finset.mem_sdiff.mp hvH
        have hle := hG₁_max v hvG₁
        have hne : game.priority v ≠ d := fun heq ↦
          hvNotA (game.subset_attractor (Finset.filter_subset _ G₁)
            (Finset.mem_filter.mpr ⟨hvG₁, heq⟩))
        omega
      obtain ⟨hW_cl, hW_opp, hW_self⟩ :=
        ih p.opponent H (d - 1) pOpp pSelf (by omega) hH_sub hd_sub_par hH_max
      have hG₂_cl_G₁ : game.IsClosed p G₁ G₂ := by
        simpa [Player.opponent_opponent] using game.isClosed_sdiff_attractor p.opponent Wopp G₁
      have hG₂_cl_G : game.IsClosed p G G₂ := hG₁_cl.trans hG₂_cl_G₁
      have hG₂_sub : game.IsSubgame G₂ := hG₂_cl_G₁.isSubgame hG₁_sub
      have hG₂_max : ∀ v ∈ G₂, game.priority v ≤ d :=
        fun v hv ↦ hG₁_max v (Finset.sdiff_subset hv)
      have hD_in_G₂ : ∀ D, game.IsDominion p G D → D.card ≤ pSelf → game.IsDominion p G₂ D := by
        intro D hD hcard
        have hD_G₁ := hD.of_subgame hG hG₁_sub (hG₁_self D hD hcard) hG₁_cl.subset
        have hDH := game.isDominion_inter_of_isClosed hG₁_sub hD_G₁ hH_cl
        have hDH_disj := hW_self (D ∩ H) (by simpa [Player.opponent_opponent] using hDH)
          ((Finset.card_le_card Finset.inter_subset_left).trans hcard)
        have hD_disj : Disjoint D Wopp := by
          rw [Finset.disjoint_left]
          intro v hvD hvW
          exact Finset.disjoint_left.mp hDH_disj
            (Finset.mem_inter.mpr ⟨hvD, hW_cl.subset hvW⟩) hvW
        exact game.isDominion_sdiff_attractor hG₁_sub hD_G₁
          (hW_cl.subset.trans Finset.sdiff_subset) hD_disj
      by_cases hA : Aopp = Wopp
      · simp only [hA, ite_true]
        refine ⟨hG₂_cl_G, fun D hD hcard ↦ (hD_in_G₂ D hD hcard).subset, fun D hD hcard ↦ ?_⟩
        have hDG₁_dom : game.IsDominion p.opponent G₁ (D ∩ G₁) :=
          game.isDominion_inter_of_isClosed hG hD
            (by simpa [Player.opponent_opponent] using hG₁_cl)
        obtain ⟨C, hC_sub, hC_dom, hC_nod, _, hC_dich⟩ :=
          game.exists_greatest_subdominion_avoiding_priority (hDG₁_dom.isSubgame hG₁_sub)
            (hDG₁_dom.isDominion_self hG₁_sub)
            (fun v hv ↦ hG₁_max v (Finset.mem_inter.mp hv).2) hd_par
        have hC_card : C.card ≤ pOpp :=
          (Finset.card_le_card (hC_sub.trans Finset.inter_subset_left)).trans hcard
        have hdisj := game.disjoint_of_attractor_invariant hG₁_sub hW_cl.subset hA
          hDG₁_dom hC_sub hC_dom hC_nod hC_dich hW_opp hC_card
        rw [Finset.disjoint_left]
        intro v hvD hvG₂
        have hvG₁W : v ∈ G₁ \ Wopp := by
          have := hvG₂
          simp only [G₂, hA] at this
          exact this
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_inter.mpr ⟨hvD, (Finset.mem_sdiff.mp hvG₁W).1⟩) hvG₁W
      · simp only [hA, ite_false]
        set G₃ := game.solveLiverpoolAttrOpt p G₂ d pSelf (pOpp / 2)
        obtain ⟨hG₃_cl_G₂, hG₃_self, hG₃_opp⟩ :=
          ih p G₂ d pSelf (pOpp / 2) (by omega) hG₂_sub hd_par hG₂_max
        refine ⟨hG₂_cl_G.trans hG₃_cl_G₂,
          fun D hD hcard ↦ hG₃_self D (hD_in_G₂ D hD hcard) hcard,
          fun D hD hcard ↦ ?_⟩
        classical
        have hD_cl := hD.isClosed hG
        have hD_sub := hD.isSubgame hG
        let smallDoms : Finset (Finset V) :=
          D.powerset.filter (fun E ↦ game.IsDominion p.opponent D E ∧ E.card ≤ pOpp / 2)
        set S : Finset V := smallDoms.biUnion id
        have hS_dom_D : game.IsDominion p.opponent D S :=
          game.isDominion_biUnion smallDoms id (fun E hE ↦ (Finset.mem_filter.mp hE).2.1)
        have hS_disj_G₁ : Disjoint S G₁ := by
          rw [Finset.disjoint_left]
          intro v hvS hvG₁
          obtain ⟨E, hE, hvE⟩ := Finset.mem_biUnion.mp hvS
          obtain ⟨_, hE_dom, hE_card⟩ := Finset.mem_filter.mp hE
          exact Finset.disjoint_left.mp
            (hG₁_opp E (hE_dom.of_isClosed_subgame hG hD_cl) hE_card) hvE hvG₁
        set A : Finset V := game.attractor p.opponent S D
        have hA_disj_G₁ : Disjoint A G₁ := by
          have hA_sub_comp : A ⊆ G \ G₁ := by
            calc
              A ⊆ game.attractor p.opponent S G :=
                game.attractor_subset_of_isClosed hD_cl hS_dom_D.subset
              _ ⊆ game.attractor p.opponent (G \ G₁) G :=
                game.attractor_mono (fun v hvS ↦ Finset.mem_sdiff.mpr
                  ⟨hD.subset (hS_dom_D.subset hvS), Finset.disjoint_left.mp hS_disj_G₁ hvS⟩)
              _ = G \ G₁ := hG₁_cl.attractor_sdiff
          rw [Finset.disjoint_left]
          intro v hvA hvG₁
          exact (Finset.mem_sdiff.mp (hA_sub_comp hvA)).2 hvG₁
        by_cases hAD : A = D
        · rw [← hAD]
          exact hA_disj_G₁.mono_right (hG₃_cl_G₂.subset.trans Finset.sdiff_subset)
        · have hDA_ne : (D \ A).Nonempty := by
            rw [Finset.sdiff_nonempty]
            intro hsub
            exact hAD (Finset.Subset.antisymm (game.attractor_subset _ _ _) hsub)
          have hDA_cl : game.IsClosed p D (D \ A) := by
            simpa [Player.opponent_opponent] using game.isClosed_sdiff_attractor p.opponent S D
          have hDA_sub : game.IsSubgame (D \ A) := hDA_cl.isSubgame hD_sub
          have hDA_dom : game.IsDominion p.opponent (D \ A) (D \ A) := by
            have h := game.isDominion_inter_of_isClosed hD_sub (hD.isDominion_self hG)
              (by simpa [Player.opponent_opponent] using hDA_cl)
            rwa [Finset.inter_eq_right.mpr Finset.sdiff_subset] at h
          have hd_not_opp : ¬ p.opponent.hasParity d := by
            rw [Player.hasParity_opponent_iff, not_not]; exact hd_par
          obtain ⟨C, hCDA, hC_ne, hC_dom, hC_nod⟩ :=
            game.exists_subdominion_avoiding_priority hDA_sub hDA_dom hDA_ne
              (fun v hv ↦ hd_max v (hD.subset (Finset.sdiff_subset hv))) hd_not_opp
          have hCA_dom_D : game.IsDominion p.opponent D (C ∪ A) :=
            game.isDominion_union_of_sdiff hDA_sub
              (game.isDominion_attractor hD_sub hS_dom_D) hC_dom
          have hCA_gt : pOpp / 2 < (C ∪ A).card := by
            by_contra hle
            push Not at hle
            have hmem : C ∪ A ∈ smallDoms := by
              rw [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨hCA_dom_D.subset, hCA_dom_D, hle⟩
            obtain ⟨c, hcC⟩ := hC_ne
            have hcS : c ∈ S :=
              Finset.mem_biUnion.mpr ⟨C ∪ A, hmem, Finset.mem_union_left A hcC⟩
            exact (Finset.mem_sdiff.mp (hCDA hcC)).2 (game.subset_attractor hS_dom_D.subset hcS)
          have hCA_G₁_dom : game.IsDominion p.opponent G₁ ((C ∪ A) ∩ G₁) :=
            game.isDominion_inter_of_isClosed hG (hCA_dom_D.of_isClosed_subgame hG hD_cl)
              (by simpa [Player.opponent_opponent] using hG₁_cl)
          have hCA_G₁_disj_Nd : Disjoint ((C ∪ A) ∩ G₁) Nd := by
            rw [Finset.disjoint_left]
            intro v hv hvNd
            obtain ⟨hvCA, hvG₁⟩ := Finset.mem_inter.mp hv
            have hvC := (Finset.mem_union.mp hvCA).resolve_right
              (fun hvA ↦ Finset.disjoint_left.mp hA_disj_G₁ hvA hvG₁)
            exact hC_nod v hvC (Finset.mem_filter.mp hvNd).2
          have hCA_G₁_H : game.IsDominion p.opponent H ((C ∪ A) ∩ G₁) := by
            have h := game.isDominion_sdiff_attractor hG₁_sub hCA_G₁_dom
              (Finset.filter_subset _ G₁) hCA_G₁_disj_Nd
            simpa [Player.opponent_opponent] using h
          have hCA_G₁_sub_W : (C ∪ A) ∩ G₁ ⊆ Wopp :=
            hW_opp _ hCA_G₁_H
              ((Finset.card_le_card Finset.inter_subset_left).trans
                ((Finset.card_le_card hCA_dom_D.subset).trans hcard))
          have hCA_disj_G₂ : Disjoint (C ∪ A) G₂ := by
            rw [Finset.disjoint_left]
            intro v hvCA hvG₂
            obtain ⟨hvG₁, hvNotAW⟩ := Finset.mem_sdiff.mp hvG₂
            exact hvNotAW (game.subset_attractor (hW_cl.subset.trans Finset.sdiff_subset)
              (hCA_G₁_sub_W (Finset.mem_inter.mpr ⟨hvCA, hvG₁⟩)))
          have hDG₂_dom : game.IsDominion p.opponent G₂ (D ∩ G₂) :=
            game.isDominion_inter_of_isClosed hG hD
              (by simpa [Player.opponent_opponent] using hG₂_cl_G)
          have hDG₂_card : (D ∩ G₂).card ≤ pOpp / 2 := by
            have hsum : (C ∪ A).card + (D ∩ G₂).card ≤ D.card := by
              rw [← Finset.card_union_of_disjoint
                (hCA_disj_G₂.mono_right Finset.inter_subset_right)]
              exact Finset.card_le_card
                (Finset.union_subset hCA_dom_D.subset Finset.inter_subset_left)
            omega
          have hDG₂_disj_G₃ := hG₃_opp (D ∩ G₂) hDG₂_dom hDG₂_card
          rw [Finset.disjoint_left]
          intro v hvD hvG₃
          exact Finset.disjoint_left.mp hDG₂_disj_G₃
            (Finset.mem_inter.mpr ⟨hvD, hG₃_cl_G₂.subset hvG₃⟩) hvG₃

/-- Winning-region correctness for **Optimisation 6**. -/
theorem solveLiverpoolAttrOpt_eq_winningRegion {p : Player} {G : Finset V} {d : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    game.solveLiverpoolAttrOpt p G d G.card G.card = game.winningRegion p G ∧
    G \ game.solveLiverpoolAttrOpt p G d G.card G.card = game.winningRegion p.opponent G := by
  obtain ⟨hcl, hself, hopp⟩ :=
    game.solveLiverpoolAttrOpt_correct (pSelf := G.card) (pOpp := G.card) hG hd_par hd_max
  exact game.eq_winningRegion_of_dominion_bounds hG hcl.subset
    (fun D hD ↦ hself D hD (Finset.card_le_card hD.subset))
    (fun D hD ↦ hopp D hD (Finset.card_le_card hD.subset))

end AttractorOptimisations

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

section JointWitness

/-- Concrete 4-vertex mixed-owner parity game witnessing joint non-vacuity of all main theorems:
* Vertices `{0, 1, 2, 3}`, owners `0, 2 ↦ even` and `1, 3 ↦ odd`.
* Distinct priorities `0 ↦ 2`, `1 ↦ 4`, `2 ↦ 1`, `3 ↦ 3` (`d = 4`).
* Edges `0 → 1`, `0 → 2`, `1 → 0`, `2 → 3`, `3 → 2`, `3 → 1` (`m = 6`, genuine choices for both
  Even at `0` and Odd at `3`).
* Exact nontrivial winning regions: `W_E = {0, 1}` and `W_O = {2, 3}`. -/
def jointWitnessGame : ParityGame (Fin 4) where
  graph :=
    { Adj := fun u v ↦
        (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
        (u = 1 ∧ v = 0) ∨
        (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ (v = 2 ∨ v = 1)) }
  owner := fun u ↦ if u.val % 2 = 0 then .even else .odd
  priority := fun u ↦ match u.val with
    | 0 => 2
    | 1 => 4
    | 2 => 1
    | _ => 3
  loopless := by
    intro u h
    fin_cases u <;> simp at h
  total := by
    intro u
    fin_cases u
    · exact ⟨1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))⟩
  priority_pos := by
    intro u
    fin_cases u <;> decide

/-- Adjacency characterization of `jointWitnessGame`. -/
theorem jointWitnessGame_adj_iff (u v : Fin 4) :
    jointWitnessGame.graph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
      (u = 1 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ (v = 2 ∨ v = 1)) := by
  rfl

instance instDecidableRelJointWitnessGame : DecidableRel jointWitnessGame.graph.Adj :=
  fun u v ↦ decidable_of_iff _ (jointWitnessGame_adj_iff u v).symm

/-- Joint non-vacuity witness: on `jointWitnessGame`, both winning regions are nonempty proper
subsets (`W_E = {0, 1}`, `W_O = {2, 3}`), and all solvers (Algorithms 1 & 2 and Optimisations
1–6) simultaneously satisfy their hypotheses and return `{0, 1}`. -/
theorem jointWitness_spec :
    jointWitnessGame.winningRegion .even Finset.univ = ({0, 1} : Finset (Fin 4)) ∧
    jointWitnessGame.winningRegion .odd Finset.univ = ({2, 3} : Finset (Fin 4)) ∧
    jointWitnessGame.solveLiverpool .even Finset.univ 4 4 4 = ({0, 1} : Finset (Fin 4)) ∧
    jointWitnessGame.solveWarsaw .even Finset.univ 4 4 4 = ({0, 1} : Finset (Fin 4)) ∧
    jointWitnessGame.solveWarsawOpt1 .even Finset.univ 4 4 4 = ({0, 1} : Finset (Fin 4)) ∧
    jointWitnessGame.solveLiverpoolOpt2 .even Finset.univ 4 4 4 = ({0, 1} : Finset (Fin 4)) ∧
    (jointWitnessGame.solveWarsawDirty .even Finset.univ 4 4 4).1 = ({0, 1} : Finset (Fin 4)) ∧
    jointWitnessGame.solveWarsawAttrOpt .even Finset.univ 4 4 4 = ({0, 1} : Finset (Fin 4)) ∧
    jointWitnessGame.solveLiverpoolAttrOpt .even Finset.univ 4 4 4 =
      ({0, 1} : Finset (Fin 4)) := by
  have hG : jointWitnessGame.IsSubgame Finset.univ := by
    rw [jointWitnessGame.isSubgame_iff]
    intro v _
    obtain ⟨u, huv⟩ := jointWitnessGame.total v
    exact ⟨u, Finset.mem_univ u, huv⟩
  have hpar : Player.even.hasParity 4 := ⟨2, rfl⟩
  have hmax : ∀ v ∈ (Finset.univ : Finset (Fin 4)), jointWitnessGame.priority v ≤ 4 := by
    intro v _
    fin_cases v <;> decide
  have hE_dom : jointWitnessGame.IsDominion .even Finset.univ ({0, 1} : Finset (Fin 4)) := by
    refine ⟨Finset.subset_univ _, fun v hv ↦ ?_⟩
    let σ : List (Fin 4) → Fin 4 := fun hist ↦ if hist.getLastD v = 0 then 1 else 3
    have hmem_of_play : ∀ ρ,
        jointWitnessGame.AgreesWithPlay .even Finset.univ v σ ρ →
        ∀ i, ρ i = 0 ∨ ρ i = 1 := by
      intro ρ hρ i
      induction i with
      | zero =>
        rw [hρ.start]
        simpa using hv
      | succ i ih =>
        rcases ih with h0 | h1
        · have hstep := hρ.step i (by simp [jointWitnessGame, h0])
          have hlast : (ParityGame.playPrefix ρ i).getLastD v = ρ i := by
            rw [ParityGame.getLastD_eq_getLast (ParityGame.playPrefix_ne_nil ρ i) v]
            exact ParityGame.playPrefix_getLast ρ i
          dsimp only [σ] at hstep
          rw [hlast, h0] at hstep
          simp only [ite_true] at hstep
          exact Or.inr hstep
        · have hadj := hρ.isPlay.adj i
          rw [h1] at hadj
          exact Or.inl (by simpa [jointWitnessGame] using hadj)
    refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
    · rw [jointWitnessGame.isStrategy_iff]
      intro hist hpath ho
      have hlast := ParityGame.getLastD_eq_getLast hpath.ne_nil v
      dsimp only [σ]
      rw [hlast]
      generalize hist.getLast hpath.ne_nil = u at ho ⊢
      fin_cases u
      · exact ⟨Finset.mem_univ _, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · simp [jointWitnessGame] at ho
      · exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · simp [jointWitnessGame] at ho
    · intro ρ hρ
      have hmem := hmem_of_play ρ hρ
      have h0_to_1 : ∀ i, ρ i = 0 → ρ (i + 1) = 1 := by
        intro i h0
        have hstep := hρ.step i (by simp [jointWitnessGame, h0])
        have hlast : (ParityGame.playPrefix ρ i).getLastD v = ρ i := by
          rw [ParityGame.getLastD_eq_getLast (ParityGame.playPrefix_ne_nil ρ i) v]
          exact ParityGame.playPrefix_getLast ρ i
        dsimp only [σ] at hstep
        rw [hlast, h0] at hstep
        simpa using hstep
      rw [jointWitnessGame.playWinsFor_iff]
      refine ⟨4, ?_, ?_, ⟨2, rfl⟩⟩
      · rw [jointWitnessGame.mem_infOftenPriorities_iff]
        intro N
        rcases hmem N with h0 | h1
        · exact ⟨N + 1, by omega, by rw [h0_to_1 N h0]; rfl⟩
        · exact ⟨N, le_rfl, by rw [h1]; rfl⟩
      · intro k hk
        rw [jointWitnessGame.mem_infOftenPriorities_iff] at hk
        obtain ⟨j, _, hj⟩ := hk 0
        rcases hmem j with h0 | h1
        · rw [h0] at hj; change (2 : ℕ) = k at hj; omega
        · rw [h1] at hj; change (4 : ℕ) = k at hj; omega
    · intro ρ hρ i
      rcases hmem_of_play ρ hρ i with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
  have hO_dom : jointWitnessGame.IsDominion .odd Finset.univ ({2, 3} : Finset (Fin 4)) := by
    refine ⟨Finset.subset_univ _, fun v hv ↦ ?_⟩
    let σ : List (Fin 4) → Fin 4 := fun hist ↦ if hist.getLastD v = 3 then 2 else 0
    have hmem_of_play : ∀ ρ,
        jointWitnessGame.AgreesWithPlay .odd Finset.univ v σ ρ →
        ∀ i, ρ i = 2 ∨ ρ i = 3 := by
      intro ρ hρ i
      induction i with
      | zero =>
        rw [hρ.start]
        simpa using hv
      | succ i ih =>
        rcases ih with h2 | h3
        · have hadj := hρ.isPlay.adj i
          rw [h2] at hadj
          exact Or.inr (by simpa [jointWitnessGame] using hadj)
        · have hstep := hρ.step i (by simp [jointWitnessGame, h3])
          have hlast : (ParityGame.playPrefix ρ i).getLastD v = ρ i := by
            rw [ParityGame.getLastD_eq_getLast (ParityGame.playPrefix_ne_nil ρ i) v]
            exact ParityGame.playPrefix_getLast ρ i
          dsimp only [σ] at hstep
          rw [hlast, h3] at hstep
          simp only [ite_true] at hstep
          exact Or.inl hstep
    refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
    · rw [jointWitnessGame.isStrategy_iff]
      intro hist hpath ho
      have hlast := ParityGame.getLastD_eq_getLast hpath.ne_nil v
      dsimp only [σ]
      rw [hlast]
      generalize hist.getLast hpath.ne_nil = u at ho ⊢
      fin_cases u
      · simp [jointWitnessGame] at ho
      · exact ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · simp [jointWitnessGame] at ho
      · exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))⟩
    · intro ρ hρ
      have hmem := hmem_of_play ρ hρ
      have h2_to_3 : ∀ i, ρ i = 2 → ρ (i + 1) = 3 := by
        intro i h2
        have hadj := hρ.isPlay.adj i
        rw [h2] at hadj
        simpa [jointWitnessGame] using hadj
      rw [jointWitnessGame.playWinsFor_iff]
      refine ⟨3, ?_, ?_, ⟨1, rfl⟩⟩
      · rw [jointWitnessGame.mem_infOftenPriorities_iff]
        intro N
        rcases hmem N with h2 | h3
        · exact ⟨N + 1, by omega, by rw [h2_to_3 N h2]; rfl⟩
        · exact ⟨N, le_rfl, by rw [h3]; rfl⟩
      · intro k hk
        rw [jointWitnessGame.mem_infOftenPriorities_iff] at hk
        obtain ⟨j, _, hj⟩ := hk 0
        rcases hmem j with h2 | h3
        · rw [h2] at hj; change (1 : ℕ) = k at hj; omega
        · rw [h3] at hj; change (3 : ℕ) = k at hj; omega
    · intro ρ hρ i
      rcases hmem_of_play ρ hρ i with h2 | h3
      · rw [h2]; decide
      · rw [h3]; decide
  have hE_sub : ({0, 1} : Finset (Fin 4)) ⊆ jointWitnessGame.winningRegion .even Finset.univ := by
    intro v hv
    rw [jointWitnessGame.mem_winningRegion_iff]
    obtain ⟨σ, hwin, _⟩ := hE_dom.exists_strategy v hv
    exact ⟨Finset.mem_univ v, σ, hwin⟩
  have hO_sub : ({2, 3} : Finset (Fin 4)) ⊆ jointWitnessGame.winningRegion .odd Finset.univ := by
    intro v hv
    rw [jointWitnessGame.mem_winningRegion_iff]
    obtain ⟨σ, hwin, _⟩ := hO_dom.exists_strategy v hv
    exact ⟨Finset.mem_univ v, σ, hwin⟩
  have hdisj := jointWitnessGame.disjoint_winningRegion .even Finset.univ
  have hWE : jointWitnessGame.winningRegion .even Finset.univ = ({0, 1} : Finset (Fin 4)) := by
    apply Finset.Subset.antisymm _ hE_sub
    intro v hv
    fin_cases v
    · decide
    · decide
    · exact absurd hv (Finset.disjoint_right.mp hdisj (hO_sub (by decide)))
    · exact absurd hv (Finset.disjoint_right.mp hdisj (hO_sub (by decide)))
  have hWO : jointWitnessGame.winningRegion .odd Finset.univ = ({2, 3} : Finset (Fin 4)) := by
    apply Finset.Subset.antisymm _ hO_sub
    intro v hv
    fin_cases v
    · exact absurd hv (Finset.disjoint_left.mp hdisj (hE_sub (by decide)))
    · exact absurd hv (Finset.disjoint_left.mp hdisj (hE_sub (by decide)))
    · decide
    · decide
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  have hliv := (jointWitnessGame.solveLiverpool_eq_winningRegion hG hpar hmax).1
  have hwaw := (jointWitnessGame.solveWarsaw_eq_winningRegion hG hpar hmax).1
  have hopt1 := (jointWitnessGame.solveWarsawOpt1_eq_winningRegion hG hpar hmax).1
  have hopt2 := (jointWitnessGame.solveLiverpoolOpt2_eq_winningRegion hG hpar hmax).1
  have hdirty := jointWitnessGame.solveWarsawDirty_eq_solveWarsaw (p := .even) (d := 4)
    (pSelf := 4) (pOpp := 4) hG
  have hattrW := (jointWitnessGame.solveWarsawAttrOpt_eq_winningRegion hG hpar hmax).1
  have hattrL := (jointWitnessGame.solveLiverpoolAttrOpt_eq_winningRegion hG hpar hmax).1
  rw [hcard, hWE] at hliv hwaw hopt1 hopt2 hattrW hattrL
  exact ⟨hWE, hWO, hliv, hwaw, hopt1, hopt2, hdirty.trans hwaw, hattrW, hattrL⟩

end JointWitness

end ParityGame

end Papers.arxiv_2104_09717
