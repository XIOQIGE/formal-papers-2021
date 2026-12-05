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

public import Papers.arxiv_2104_09717.Liverpool
public import Papers.arxiv_2104_09717.Warsaw

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Section 5 Optimisations (1–4) and Greatest Priority-`d`-Free Sub-Dominion

Formalization of Optimisations 1–4 from Section 5 (`main.tex:621-646`) of Lehtinen, Parys,
Schewe, and Wojtczak (`arXiv:2104.09717`), together with the greatest priority-`d`-free
sub-dominion theorem (`main.tex:655-662`) used by Optimisations 5 and 6 in
`AttractorOptimisations.lean`:

1. **Optimisation 1** (`main.tex:627-631`): `solveWarsawOpt1`, returning `G₁` immediately
   after the `repeat` loop when `|H₁| ≤ ⌊pOpp / 2⌋` (`solveWarsawOpt1_correct`,
   `solveWarsawOpt1_eq_winningRegion`).
2. **Optimisation 2** (`main.tex:633-634`): `solveLiverpoolOpt2`, returning `G₁` immediately
   after Line 3 when `|G| ≤ ⌊pOpp / 2⌋` (`solveLiverpoolOpt2_correct`,
   `solveLiverpoolOpt2_eq_winningRegion`).
3. **Optimisation 3** (`main.tex:636-638`): `opt3_initial_precision_spec`, proving that
   starting with `p₀ = 2^(⌊log₂ |G|⌋ + 1) - 1` preserves `⌊log₂ p₀⌋ = ⌊log₂ |G|⌋` and
   computes exact winning regions for both algorithms.
4. **Optimisation 4** (`main.tex:640-645`): `solveWarsawDirty`, tracking dirty flags for
   `pSelf ≤ 1` and `pOpp ≤ 1` and proving exact equality
   `(solveWarsawDirty p G d pSelf pOpp).1 = solveWarsaw p G d pSelf pOpp`
   (`solveWarsawDirty_eq_solveWarsaw`).
5. **Greatest Priority-`d`-Free Sub-Dominion** (`main.tex:655-662`):
   `exists_greatest_subdominion_avoiding_priority`.
-/

public section

namespace Papers.arxiv_2104_09717

namespace ParityGame

section Optimisations

variable {V : Type*} (game : ParityGame V) [DecidableEq V] [DecidableRel game.graph.Adj]

/-! ### Optimisation 1: Early Return in Algorithm 2 when `|H| ≤ ⌊pOpp / 2⌋` (`main.tex:627-631`) -/

/-- Algorithm 2 with **Optimisation 1** (`main.tex:627-631`): returns `G₁` immediately after
the `repeat` loop if `H₁.card ≤ pOpp / 2`, skipping Lines 9–15. -/
def solveWarsawOpt1 (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : Finset V :=
  match d with
  | 0 => ∅
  | d' + 1 =>
    if G = ∅ ∨ pSelf ≤ 1 then ∅
    else
      let subHalf : Finset V → Finset V :=
        fun H ↦ solveWarsawOpt1 p.opponent H d' (pOpp / 2) pSelf
      let res := game.warsawRepeatLoop p (d' + 1) subHalf G
      let G₁ := res.1
      let H₁ := res.2
      if H₁.card ≤ pOpp / 2 then G₁
      else
        let W₀ := solveWarsawOpt1 p.opponent H₁ d' pOpp pSelf ∩ H₁
        let G₂ := G₁ \ game.attractor p.opponent W₀ G₁
        if W₀ = ∅ then G₂
        else (game.warsawRepeatLoop p (d' + 1) subHalf G₂).1

/-- `solveWarsawOpt1` always returns a subset of its input `G`. -/
theorem solveWarsawOpt1_subset (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    game.solveWarsawOpt1 p G d pSelf pOpp ⊆ G := by
  cases d with
  | zero => exact Finset.empty_subset G
  | succ d' =>
    rw [solveWarsawOpt1]
    dsimp only
    split_ifs
    · exact Finset.empty_subset G
    · exact game.warsawRepeatLoop_subset p (d' + 1) _ G
    · exact Finset.sdiff_subset.trans (game.warsawRepeatLoop_subset p (d' + 1) _ G)
    · exact (game.warsawRepeatLoop_subset p (d' + 1) _ _).trans
        (Finset.sdiff_subset.trans (game.warsawRepeatLoop_subset p (d' + 1) _ G))

/-- Correctness of **Optimisation 1** (`main.tex:627-631`): `solveWarsawOpt1` satisfies the full
Lemma 5 specification. -/
theorem solveWarsawOpt1_correct {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveWarsawOpt1 p G d pSelf pOpp
    game.IsClosed p G W ∧
    (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
    (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) := by
  suffices hmain : ∀ d : ℕ, ∀ (p : Player) (G : Finset V) (pSelf pOpp : ℕ),
      game.IsSubgame G → p.hasParity d → (∀ v ∈ G, game.priority v ≤ d) →
      let W := game.solveWarsawOpt1 p G d pSelf pOpp
      game.IsClosed p G W ∧
      (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
      (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) by
    exact hmain d p G pSelf pOpp hG hd_par hd_max
  intro d
  induction d with
  | zero =>
    intro p G pSelf pOpp _ _ hd_max
    have hG0 : G = ∅ := game.eq_empty_of_priority_le_zero hd_max
    subst hG0
    rw [solveWarsawOpt1]
    exact ⟨game.isClosed_empty p ∅, fun D hD _ ↦ hD.subset,
      fun D _ _ ↦ Finset.disjoint_empty_right D⟩
  | succ d' ih =>
    intro p G pSelf pOpp hG hd_par hd_max
    by_cases hbase : G = ∅ ∨ pSelf ≤ 1
    · rw [solveWarsawOpt1]
      simp only [hbase, ite_true]
      refine ⟨game.isClosed_empty p G, fun D hD hcard ↦ ?_,
        fun D _ _ ↦ Finset.disjoint_empty_right D⟩
      rcases hbase with rfl | hp1
      · exact hD.subset
      · have hne1 := hD.card_ne_one hG
        have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hD0
        exact Finset.empty_subset ∅
    · rw [solveWarsawOpt1]
      simp only [hbase, ite_false]
      set subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsawOpt1 p.opponent H d' (pOpp / 2) pSelf
      set res := game.warsawRepeatLoop p (d' + 1) subHalf G
      set G₁ := res.1
      set H₁ := res.2
      have hd_sub_par : p.opponent.hasParity d' :=
        Player.hasParity_sub_one (Nat.succ_pos d') hd_par
      have hsub_le : ∀ H, subHalf H ⊆ H :=
        fun H ↦ game.solveWarsawOpt1_subset p.opponent H d' (pOpp / 2) pSelf
      obtain ⟨hG₁_cl, hH₁_eq, hsub_H₁_empty, hG₁_dom⟩ :=
        game.warsawRepeatLoop_spec (p := p) (d := d' + 1) (sub := subHalf) hG hsub_le hd_max
      change H₁ = G₁ \ game.attractor p
        (G₁.filter (fun v ↦ game.priority v = d' + 1)) G₁ at hH₁_eq
      change subHalf H₁ = ∅ at hsub_H₁_empty
      have hG₁_sub : game.IsSubgame G₁ := hG₁_cl.isSubgame hG
      have hG₁_max : ∀ v ∈ G₁, game.priority v ≤ d' + 1 :=
        fun v hv ↦ hd_max v (hG₁_cl.subset hv)
      have hH₁_cl : game.IsClosed p.opponent G₁ H₁ := by
        rw [hH₁_eq]
        exact game.isClosed_sdiff_attractor p _ G₁
      have hH₁_sub : game.IsSubgame H₁ := hH₁_cl.isSubgame hG₁_sub
      have hH₁_max : ∀ v ∈ H₁, game.priority v ≤ d' := by
        intro v hvH₁
        rw [hH₁_eq] at hvH₁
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
      -- Helper extracting `C ⊆ H₁` from nonempty `D ∩ G₁` with `C.card > pOpp / 2`.
      have hExtractC : ∀ D, game.IsDominion p.opponent G D → (D ∩ G₁).Nonempty →
          ∃ C, C ⊆ D ∩ G₁ ∧ C.Nonempty ∧ game.IsDominion p.opponent H₁ C ∧ pOpp / 2 < C.card := by
        intro D hD hne
        have hDG₁_dom : game.IsDominion p.opponent G₁ (D ∩ G₁) :=
          game.isDominion_inter_of_isClosed hG hD
            (by simpa [Player.opponent_opponent] using hG₁_cl)
        have hDG₁_sub : game.IsSubgame (D ∩ G₁) := hDG₁_dom.isSubgame hG₁_sub
        have hDG₁_self : game.IsDominion p.opponent (D ∩ G₁) (D ∩ G₁) :=
          hDG₁_dom.isDominion_self hG₁_sub
        have hDG₁_max : ∀ v ∈ D ∩ G₁, game.priority v ≤ d' + 1 :=
          fun v hv ↦ hG₁_max v (Finset.mem_inter.mp hv).2
        have hd_not_opp : ¬ p.opponent.hasParity (d' + 1) := by
          rw [Player.hasParity_opponent_iff, not_not]
          exact hd_par
        obtain ⟨C, hC_sub, hC_ne, hC_dom_DG₁, hC_nod⟩ :=
          game.exists_subdominion_avoiding_priority hDG₁_sub hDG₁_self hne hDG₁_max hd_not_opp
        have hC_dom_G₁ : game.IsDominion p.opponent G₁ C :=
          hC_dom_DG₁.of_isClosed_subgame hG₁_sub (hDG₁_dom.isClosed hG₁_sub)
        have hC_disj_Nd : Disjoint C (G₁.filter (fun v ↦ game.priority v = d' + 1)) := by
          rw [Finset.disjoint_left]
          intro v hvC hvNd
          exact hC_nod v hvC (Finset.mem_filter.mp hvNd).2
        have hC_dom_H₁ : game.IsDominion p.opponent H₁ C := by
          rw [hH₁_eq]
          have h := game.isDominion_sdiff_attractor hG₁_sub hC_dom_G₁
            (Finset.filter_subset _ G₁) hC_disj_Nd
          simpa [Player.opponent_opponent] using h
        have hC_gt : pOpp / 2 < C.card := by
          by_contra hle
          push Not at hle
          have hIH_half := (ih p.opponent H₁ (pOpp / 2) pSelf hH₁_sub hd_sub_par hH₁_max).2.1
          have hC_sub_empty : C ⊆ subHalf H₁ := hIH_half C hC_dom_H₁ hle
          rw [hsub_H₁_empty] at hC_sub_empty
          obtain ⟨c, hc⟩ := hC_ne
          exact Finset.notMem_empty c (hC_sub_empty hc)
        exact ⟨C, hC_sub, hC_ne, hC_dom_H₁, hC_gt⟩
      -- Branch on Optimisation 1 check `H₁.card ≤ pOpp / 2`.
      by_cases hopt1 : H₁.card ≤ pOpp / 2
      · simp only [hopt1, ite_true]
        refine ⟨hG₁_cl, fun D hD hcard ↦ (hG₁_dom D hD (hsubHalf_self_disj D hcard)).subset,
          fun D hD _ ↦ ?_⟩
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        obtain ⟨C, _, _, hC_H₁, hC_gt⟩ := hExtractC D hD (Finset.nonempty_iff_ne_empty.mpr hne)
        have hC_le_H₁ : C.card ≤ H₁.card := Finset.card_le_card hC_H₁.subset
        omega
      · simp only [hopt1, ite_false]
        have hW₀_eq : game.solveWarsawOpt1 p.opponent H₁ d' pOpp pSelf ∩ H₁ =
            game.solveWarsawOpt1 p.opponent H₁ d' pOpp pSelf :=
          Finset.inter_eq_left.mpr (game.solveWarsawOpt1_subset p.opponent H₁ d' pOpp pSelf)
        set W₀ := game.solveWarsawOpt1 p.opponent H₁ d' pOpp pSelf
        have hW₀_le : W₀ ⊆ H₁ := game.solveWarsawOpt1_subset p.opponent H₁ d' pOpp pSelf
        rw [hW₀_eq]
        set G₂ := G₁ \ game.attractor p.opponent W₀ G₁
        obtain ⟨_, hW₀_opp, hW₀_self⟩ := ih p.opponent H₁ pOpp pSelf hH₁_sub hd_sub_par hH₁_max
        have hG₂_cl_G₁ : game.IsClosed p G₁ G₂ := by
          simpa [Player.opponent_opponent] using game.isClosed_sdiff_attractor p.opponent W₀ G₁
        have hG₂_cl_G : game.IsClosed p G G₂ := hG₁_cl.trans hG₂_cl_G₁
        have hG₂_sub : game.IsSubgame G₂ := hG₂_cl_G₁.isSubgame hG₁_sub
        have hG₂_max : ∀ v ∈ G₂, game.priority v ≤ d' + 1 :=
          fun v hv ↦ hG₁_max v (Finset.sdiff_subset hv)
        have hD_in_G₂ : ∀ D, game.IsDominion p G D → D.card ≤ pSelf → game.IsDominion p G₂ D := by
          intro D hD hcard
          have hD_G₁ : game.IsDominion p G₁ D := hG₁_dom D hD (hsubHalf_self_disj D hcard)
          have hDH₁ : game.IsDominion p H₁ (D ∩ H₁) :=
            game.isDominion_inter_of_isClosed hG₁_sub hD_G₁ hH₁_cl
          have hDH₁_disj : Disjoint (D ∩ H₁) W₀ :=
            hW₀_self (D ∩ H₁) (by simpa [Player.opponent_opponent] using hDH₁)
              ((Finset.card_le_card Finset.inter_subset_left).trans hcard)
          have hD_disj_W₀ : Disjoint D W₀ := by
            rw [Finset.disjoint_left]
            intro v hvD hvW
            exact Finset.disjoint_left.mp hDH₁_disj
              (Finset.mem_inter.mpr ⟨hvD, hW₀_le hvW⟩) hvW
          exact game.isDominion_sdiff_attractor hG₁_sub hD_G₁
            (hW₀_le.trans hH₁_cl.subset) hD_disj_W₀
        have hOpp_after : ∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp →
            (W₀ = ∅ → Disjoint D G₂) ∧ (D ∩ G₂).card ≤ pOpp / 2 := by
          intro D hD hcard
          by_cases hDG₁_empty : D ∩ G₁ = ∅
          · have hdisjG₂ : Disjoint D G₂ :=
              (Finset.disjoint_iff_inter_eq_empty.mpr hDG₁_empty).mono_right Finset.sdiff_subset
            refine ⟨fun _ ↦ hdisjG₂, ?_⟩
            rw [Finset.disjoint_iff_inter_eq_empty.mp hdisjG₂, Finset.card_empty]
            exact Nat.zero_le _
          · obtain ⟨C, hC_sub, hC_ne, hC_H₁, hC_gt⟩ :=
              hExtractC D hD (Finset.nonempty_iff_ne_empty.mpr hDG₁_empty)
            have hC_sub_W₀ : C ⊆ W₀ := hW₀_opp C hC_H₁
              ((Finset.card_le_card (hC_sub.trans Finset.inter_subset_left)).trans hcard)
            refine ⟨fun hW₀_empty ↦ ?_, ?_⟩
            · rw [hW₀_empty] at hC_sub_W₀
              obtain ⟨c, hc⟩ := hC_ne
              exact absurd (hC_sub_W₀ hc) (Finset.notMem_empty c)
            · have hC_disj_G₂ : Disjoint C G₂ := by
                rw [Finset.disjoint_left]
                intro v hvC hvG₂
                exact (Finset.mem_sdiff.mp hvG₂).2
                  (game.subset_attractor (hW₀_le.trans hH₁_cl.subset) (hC_sub_W₀ hvC))
              have hsum : C.card + (D ∩ G₂).card ≤ D.card := by
                rw [← Finset.card_union_of_disjoint
                  (hC_disj_G₂.mono_right Finset.inter_subset_right)]
                exact Finset.card_le_card
                  (Finset.union_subset (hC_sub.trans Finset.inter_subset_left)
                    Finset.inter_subset_left)
              omega
        split_ifs with hW₀_empty
        · exact ⟨hG₂_cl_G, fun D hD hcard ↦ (hD_in_G₂ D hD hcard).subset,
            fun D hD hcard ↦ (hOpp_after D hD hcard).1 hW₀_empty⟩
        · obtain ⟨hG₃_cl_G₂, hH₂_eq, hsub_H₂_empty, hG₃_dom⟩ :=
            game.warsawRepeatLoop_spec (p := p) (d := d' + 1) (sub := subHalf)
              hG₂_sub hsub_le hG₂_max
          set res₂ := game.warsawRepeatLoop p (d' + 1) subHalf G₂
          set G₃ := res₂.1
          set H₂ := res₂.2
          change H₂ = G₃ \ game.attractor p
            (G₃.filter (fun v ↦ game.priority v = d' + 1)) G₃ at hH₂_eq
          change subHalf H₂ = ∅ at hsub_H₂_empty
          have hG₃_cl_G : game.IsClosed p G G₃ := hG₂_cl_G.trans hG₃_cl_G₂
          have hG₃_sub : game.IsSubgame G₃ := hG₃_cl_G₂.isSubgame hG₂_sub
          have hG₃_max : ∀ v ∈ G₃, game.priority v ≤ d' + 1 :=
            fun v hv ↦ hG₂_max v (hG₃_cl_G₂.subset hv)
          refine ⟨hG₃_cl_G, fun D hD hcard ↦
              (hG₃_dom D (hD_in_G₂ D hD hcard) (hsubHalf_self_disj D hcard)).subset,
            fun D hD hcard ↦ ?_⟩
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hDG₃_ne_empty
          have hDG₃_dom : game.IsDominion p.opponent G₃ (D ∩ G₃) :=
            game.isDominion_inter_of_isClosed hG hD
              (by simpa [Player.opponent_opponent] using hG₃_cl_G)
          have hDG₃_sub : game.IsSubgame (D ∩ G₃) := hDG₃_dom.isSubgame hG₃_sub
          have hd_not_opp : ¬ p.opponent.hasParity (d' + 1) := by
            rw [Player.hasParity_opponent_iff, not_not]
            exact hd_par
          obtain ⟨C', hC'_sub, hC'_ne, hC'_dom_DG₃, hC'_nod⟩ :=
            game.exists_subdominion_avoiding_priority hDG₃_sub (hDG₃_dom.isDominion_self hG₃_sub)
              (Finset.nonempty_iff_ne_empty.mpr hDG₃_ne_empty)
              (fun v hv ↦ hG₃_max v (Finset.mem_inter.mp hv).2) hd_not_opp
          have hC'_dom_G₃ : game.IsDominion p.opponent G₃ C' :=
            hC'_dom_DG₃.of_isClosed_subgame hG₃_sub (hDG₃_dom.isClosed hG₃_sub)
          have hC'_disj_Nd : Disjoint C' (G₃.filter (fun v ↦ game.priority v = d' + 1)) := by
            rw [Finset.disjoint_left]
            intro v hvC' hvNd
            exact hC'_nod v hvC' (Finset.mem_filter.mp hvNd).2
          have hC'_dom_H₂ : game.IsDominion p.opponent H₂ C' := by
            rw [hH₂_eq]
            have h := game.isDominion_sdiff_attractor hG₃_sub hC'_dom_G₃
              (Finset.filter_subset _ G₃) hC'_disj_Nd
            simpa [Player.opponent_opponent] using h
          have hH₂_cl : game.IsClosed p.opponent G₃ H₂ := by
            rw [hH₂_eq]
            exact game.isClosed_sdiff_attractor p _ G₃
          have hH₂_sub : game.IsSubgame H₂ := hH₂_cl.isSubgame hG₃_sub
          have hH₂_max : ∀ v ∈ H₂, game.priority v ≤ d' := by
            intro v hvH₂
            rw [hH₂_eq] at hvH₂
            obtain ⟨hvG₃, hvNotA⟩ := Finset.mem_sdiff.mp hvH₂
            have hle := hG₃_max v hvG₃
            have hne : game.priority v ≠ d' + 1 := fun heq ↦
              hvNotA (game.subset_attractor (Finset.filter_subset _ G₃)
                (Finset.mem_filter.mpr ⟨hvG₃, heq⟩))
            omega
          have hC'_card : C'.card ≤ pOpp / 2 :=
            (Finset.card_le_card
              (hC'_sub.trans (Finset.inter_subset_inter_left hG₃_cl_G₂.subset))).trans
              (hOpp_after D hD hcard).2
          have hC'_sub_empty : C' ⊆ subHalf H₂ :=
            (ih p.opponent H₂ (pOpp / 2) pSelf hH₂_sub hd_sub_par hH₂_max).2.1
              C' hC'_dom_H₂ hC'_card
          rw [hsub_H₂_empty] at hC'_sub_empty
          obtain ⟨c, hc⟩ := hC'_ne
          exact Finset.notMem_empty c (hC'_sub_empty hc)

/-- Winning-region correctness for **Optimisation 1**. -/
theorem solveWarsawOpt1_eq_winningRegion {p : Player} {G : Finset V} {d : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    game.solveWarsawOpt1 p G d G.card G.card = game.winningRegion p G ∧
    G \ game.solveWarsawOpt1 p G d G.card G.card = game.winningRegion p.opponent G := by
  obtain ⟨hcl, hself, hopp⟩ :=
    game.solveWarsawOpt1_correct (pSelf := G.card) (pOpp := G.card) hG hd_par hd_max
  exact game.eq_winningRegion_of_dominion_bounds hG hcl.subset
    (fun D hD ↦ hself D hD (Finset.card_le_card hD.subset))
    (fun D hD ↦ hopp D hD (Finset.card_le_card hD.subset))

/-! ### Optimisation 2: Early Return in Algorithm 1 when `|G| ≤ ⌊pOpp / 2⌋` (`main.tex:633-634`) -/

/-- Algorithm 1 with **Optimisation 2** (`main.tex:633-634`): returns `G₁` immediately after
Line 3 if `G.card ≤ pOpp / 2`. -/
def solveLiverpoolOpt2 (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : Finset V :=
  if G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 then G
  else
    let G₁ := solveLiverpoolOpt2 p G d pSelf (pOpp / 2)
    if G.card ≤ pOpp / 2 then G₁
    else
      let Nd := G₁.filter (fun v ↦ game.priority v = d)
      let H := G₁ \ game.attractor p Nd G₁
      let Wopp := solveLiverpoolOpt2 p.opponent H (d - 1) pOpp pSelf
      let G₂ := G₁ \ game.attractor p.opponent Wopp G₁
      solveLiverpoolOpt2 p G₂ d pSelf (pOpp / 2)
termination_by d + pSelf + pOpp
decreasing_by
  all_goals omega

/-- Correctness of **Optimisation 2** (`main.tex:633-634`): `solveLiverpoolOpt2` satisfies the
full Lemma 4 specification. -/
theorem solveLiverpoolOpt2_correct {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveLiverpoolOpt2 p G d pSelf pOpp
    game.IsClosed p G W ∧
    (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
    (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) := by
  suffices hmain : ∀ k : ℕ, ∀ (p : Player) (G : Finset V) (d pSelf pOpp : ℕ),
      d + pSelf + pOpp ≤ k →
      game.IsSubgame G → p.hasParity d → (∀ v ∈ G, game.priority v ≤ d) →
      let W := game.solveLiverpoolOpt2 p G d pSelf pOpp
      game.IsClosed p G W ∧
      (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
      (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) by
    exact hmain (d + pSelf + pOpp) p G d pSelf pOpp le_rfl hG hd_par hd_max
  intro k
  induction k with
  | zero =>
    intro p G d pSelf pOpp hk hG _ _
    have hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 := Or.inr (Or.inr (by omega))
    rw [solveLiverpoolOpt2]
    simp only [hbase, ite_true]
    refine ⟨game.isClosed_self hG, fun D hD _ ↦ hD.subset, fun D hD hcard ↦ ?_⟩
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (by have := hD.card_ne_one hG; omega)
    subst hD0
    exact Finset.disjoint_empty_left G
  | succ k ih =>
    intro p G d pSelf pOpp hk hG hd_par hd_max
    by_cases hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1
    · rw [solveLiverpoolOpt2]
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
      rw [solveLiverpoolOpt2]
      simp only [hnot, ite_false]
      set G₁ := game.solveLiverpoolOpt2 p G d pSelf (pOpp / 2)
      obtain ⟨hG₁_cl, hG₁_self, hG₁_opp⟩ :=
        ih p G d pSelf (pOpp / 2) (by omega) hG hd_par hd_max
      by_cases hopt2 : G.card ≤ pOpp / 2
      · simp only [hopt2, ite_true]
        exact ⟨hG₁_cl, hG₁_self,
          fun D hD _ ↦ hG₁_opp D hD ((Finset.card_le_card hD.subset).trans hopt2)⟩
      · simp only [hopt2, ite_false]
        set Nd := G₁.filter (fun v ↦ game.priority v = d)
        set H := G₁ \ game.attractor p Nd G₁
        set Wopp := game.solveLiverpoolOpt2 p.opponent H (d - 1) pOpp pSelf
        set G₂ := G₁ \ game.attractor p.opponent Wopp G₁
        set G₃ := game.solveLiverpoolOpt2 p G₂ d pSelf (pOpp / 2)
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
        obtain ⟨hG₃_cl_G₂, hG₃_self, hG₃_opp⟩ :=
          ih p G₂ d pSelf (pOpp / 2) (by omega) hG₂_sub hd_par hG₂_max
        refine ⟨hG₂_cl_G.trans hG₃_cl_G₂, fun D hD hcard ↦ ?_, fun D hD hcard ↦ ?_⟩
        · have hD_G₁ := hD.of_subgame hG hG₁_sub (hG₁_self D hD hcard) hG₁_cl.subset
          have hDH := game.isDominion_inter_of_isClosed hG₁_sub hD_G₁ hH_cl
          have hDH_disj := hW_self (D ∩ H) (by simpa [Player.opponent_opponent] using hDH)
            ((Finset.card_le_card Finset.inter_subset_left).trans hcard)
          have hD_disj : Disjoint D Wopp := by
            rw [Finset.disjoint_left]
            intro v hvD hvW
            exact Finset.disjoint_left.mp hDH_disj
              (Finset.mem_inter.mpr ⟨hvD, hW_cl.subset hvW⟩) hvW
          exact hG₃_self D
            (game.isDominion_sdiff_attractor hG₁_sub hD_G₁
              (hW_cl.subset.trans Finset.sdiff_subset) hD_disj)
            hcard
        · classical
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
              exact (Finset.mem_sdiff.mp (hCDA hcC)).2
                (game.subset_attractor hS_dom_D.subset hcS)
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

/-- Winning-region correctness for **Optimisation 2**. -/
theorem solveLiverpoolOpt2_eq_winningRegion {p : Player} {G : Finset V} {d : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    game.solveLiverpoolOpt2 p G d G.card G.card = game.winningRegion p G ∧
    G \ game.solveLiverpoolOpt2 p G d G.card G.card = game.winningRegion p.opponent G := by
  obtain ⟨hcl, hself, hopp⟩ :=
    game.solveLiverpoolOpt2_correct (pSelf := G.card) (pOpp := G.card) hG hd_par hd_max
  exact game.eq_winningRegion_of_dominion_bounds hG hcl.subset
    (fun D hD ↦ hself D hD (Finset.card_le_card hD.subset))
    (fun D hD ↦ hopp D hD (Finset.card_le_card hD.subset))

/-! ### Optimisation 3: Rounded Initial Precision `2^(⌊log₂ |G|⌋ + 1) - 1` (`main.tex:636-638`) -/

/-- **Optimisation 3** (`main.tex:636-638`): starting Algorithm 1 or Algorithm 2 with
`p₀ = 2^(⌊log₂ |G|⌋ + 1) - 1` instead of `|G|` satisfies `|G| ≤ p₀`, leaves `⌊log₂ p₀⌋ = ⌊log₂ |G|⌋`
(hence the combinatorial call and depth parameters `ℓ = 2 * ⌊log₂ |G|⌋`) unchanged, and
computes the exact winning regions of both players. -/
theorem opt3_initial_precision_spec {p : Player} {G : Finset V} {d : ℕ}
    (hG : game.IsSubgame G) (hGne : G.Nonempty)
    (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let p₀ := 2 ^ (Nat.log 2 G.card + 1) - 1
    G.card ≤ p₀ ∧
    Nat.log 2 p₀ = Nat.log 2 G.card ∧
    game.solveLiverpool p G d p₀ p₀ = game.winningRegion p G ∧
    game.solveWarsaw p G d p₀ p₀ = game.winningRegion p G ∧
    game.solveLiverpoolOpt2 p G d p₀ p₀ = game.winningRegion p G ∧
    game.solveWarsawOpt1 p G d p₀ p₀ = game.winningRegion p G := by
  intro p₀
  have hpos : 1 ≤ G.card := Finset.one_le_card.mpr hGne
  have hlt : G.card < 2 ^ (Nat.log 2 G.card + 1) := Nat.lt_pow_succ_log_self (by omega) G.card
  have hle : G.card ≤ p₀ := by omega
  have hpow_ge : 2 ^ Nat.log 2 G.card ≤ p₀ :=
    (Nat.pow_log_le_self 2 (by omega)).trans hle
  have hpow_lt : p₀ < 2 ^ (Nat.log 2 G.card + 1) := by
    have : 1 ≤ 2 ^ (Nat.log 2 G.card + 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  have hlog_eq : Nat.log 2 p₀ = Nat.log 2 G.card := by
    have h1 : Nat.log 2 G.card ≤ Nat.log 2 p₀ := Nat.le_log_of_pow_le (by omega) hpow_ge
    have h2 : Nat.log 2 p₀ < Nat.log 2 G.card + 1 := Nat.log_lt_of_lt_pow (by omega) hpow_lt
    omega
  have hliv := game.solveLiverpool_correct (pSelf := p₀) (pOpp := p₀) hG hd_par hd_max
  have hwaw := game.solveWarsaw_correct (pSelf := p₀) (pOpp := p₀) hG hd_par hd_max
  have hopt2 := game.solveLiverpoolOpt2_correct (pSelf := p₀) (pOpp := p₀) hG hd_par hd_max
  have hopt1 := game.solveWarsawOpt1_correct (pSelf := p₀) (pOpp := p₀) hG hd_par hd_max
  refine ⟨hle, hlog_eq,
    (game.eq_winningRegion_of_dominion_bounds hG hliv.1.subset
      (fun D hD ↦ hliv.2.1 D hD ((Finset.card_le_card hD.subset).trans hle))
      (fun D hD ↦ hliv.2.2 D hD ((Finset.card_le_card hD.subset).trans hle))).1,
    (game.eq_winningRegion_of_dominion_bounds hG hwaw.1.subset
      (fun D hD ↦ hwaw.2.1 D hD ((Finset.card_le_card hD.subset).trans hle))
      (fun D hD ↦ hwaw.2.2 D hD ((Finset.card_le_card hD.subset).trans hle))).1,
    (game.eq_winningRegion_of_dominion_bounds hG hopt2.1.subset
      (fun D hD ↦ hopt2.2.1 D hD ((Finset.card_le_card hD.subset).trans hle))
      (fun D hD ↦ hopt2.2.2 D hD ((Finset.card_le_card hD.subset).trans hle))).1,
    (game.eq_winningRegion_of_dominion_bounds hG hopt1.1.subset
      (fun D hD ↦ hopt1.2.1 D hD ((Finset.card_le_card hD.subset).trans hle))
      (fun D hD ↦ hopt1.2.2 D hD ((Finset.card_le_card hD.subset).trans hle))).1⟩

/-! ### Optimisation 4: Dirty-Flag Early Return in Algorithm 2 (`main.tex:640-645`) -/

private lemma card_sdiff_attractor_lt_opt {p : Player} {G H W : Finset V}
    (hWH : W ⊆ H) (hHG : H ⊆ G) (hW : W ≠ ∅) :
    (G \ game.attractor p W G).card < G.card := by
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hW
  have hvA : v ∈ game.attractor p W G := game.subset_attractor (hWH.trans hHG) hv
  exact Finset.card_lt_card
    (Finset.sdiff_ssubset (game.attractor_subset p W G) ⟨v, hvA⟩)

/-- Result of one `repeat`/`while` loop in Algorithm 2 with **Optimisation 4** (`main.tex:640-645`),
carrying `(G_end, H_end, lastChildDirtySelf, loopDirtySelf, loopDirtyOpp)`. -/
structure DirtyLoopResult (V : Type*) where
  /-- Remaining subgame `G` upon loop exit. -/
  remGame : Finset V
  /-- Final `H = G \ Attr_p(N_d, G)` from the exiting iteration. -/
  lastH : Finset V
  /-- Whether the exiting child call triggered its own `pSelf ≤ 1` cutoff on a nonempty game. -/
  lastChildDirtySelf : Bool
  /-- Whether any call during the loop triggered the caller's `pSelf ≤ 1` cutoff. -/
  dirtySelf : Bool
  /-- Whether any call during the loop triggered the caller's `pOpp ≤ 1` cutoff. -/
  dirtyOpp : Bool

/-- Loop helper for **Optimisation 4**, parameterized by a dirty-flag child solver
`sub : Finset V → Finset V × Bool × Bool` returning `(W, childDirtySelf, childDirtyOpp)`. -/
def warsawDirtyLoop (p : Player) (d : ℕ) (sub : Finset V → Finset V × Bool × Bool)
    (G : Finset V) : DirtyLoopResult V :=
  let Nd := G.filter (fun v ↦ game.priority v = d)
  let H := G \ game.attractor p Nd G
  let out := sub H
  let W := out.1 ∩ H
  let dOpp := out.2.1
  let dSelf := out.2.2
  if W = ∅ then ⟨G, H, dOpp, dSelf, dOpp⟩
  else
    let G' := G \ game.attractor p.opponent W G
    let next := warsawDirtyLoop p d sub G'
    ⟨next.remGame, next.lastH, next.lastChildDirtySelf,
      dSelf || next.dirtySelf, dOpp || next.dirtyOpp⟩
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt_opt Finset.inter_subset_right Finset.sdiff_subset
    (by assumption)

/-- Algorithm 2 with **Optimisation 4** (`main.tex:640-645`): returns `(W, dirtySelf, dirtyOpp)`,
skipping Lines 9–15 whenever the last call in the `repeat` loop never triggered its `pSelf ≤ 1`
cutoff (`lastChildDirtySelf = false`). -/
def solveWarsawDirty (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    Finset V × Bool × Bool :=
  match d with
  | 0 => (∅, false, false)
  | d' + 1 =>
    if G = ∅ then (∅, false, false)
    else if pSelf ≤ 1 then (∅, true, false)
    else
      let subHalf : Finset V → Finset V × Bool × Bool :=
        fun H ↦ solveWarsawDirty p.opponent H d' (pOpp / 2) pSelf
      let rep := game.warsawDirtyLoop p (d' + 1) subHalf G
      if !rep.lastChildDirtySelf then
        (rep.remGame, rep.dirtySelf, rep.dirtyOpp)
      else
        let full := solveWarsawDirty p.opponent rep.lastH d' pOpp pSelf
        let W₀ := full.1 ∩ rep.lastH
        let G₂ := rep.remGame \ game.attractor p.opponent W₀ rep.remGame
        let dSelf₁ := rep.dirtySelf || full.2.2
        let dOpp₁ := rep.dirtyOpp || full.2.1
        if W₀ = ∅ then (G₂, dSelf₁, dOpp₁)
        else
          let wh := game.warsawDirtyLoop p (d' + 1) subHalf G₂
          (wh.remGame, dSelf₁ || wh.dirtySelf, dOpp₁ || wh.dirtyOpp)

private lemma warsawDirtyLoop_isSubgame {p : Player} {d : ℕ}
    {sub : Finset V → Finset V × Bool × Bool} {G : Finset V} (hG : game.IsSubgame G) :
    game.IsSubgame (game.warsawDirtyLoop p d sub G).remGame ∧
    game.IsSubgame (game.warsawDirtyLoop p d sub G).lastH := by
  rw [warsawDirtyLoop]
  dsimp only
  set Nd := G.filter (fun v ↦ game.priority v = d)
  set H := G \ game.attractor p Nd G
  have hH_sub : game.IsSubgame H := (game.isClosed_sdiff_attractor p Nd G).isSubgame hG
  split_ifs with hW
  · exact ⟨hG, hH_sub⟩
  · have hG'_cl : game.IsClosed p G (G \ game.attractor p.opponent ((sub H).1 ∩ H) G) := by
      simpa [Player.opponent_opponent] using
        game.isClosed_sdiff_attractor p.opponent ((sub H).1 ∩ H) G
    exact warsawDirtyLoop_isSubgame (hG'_cl.isSubgame hG)
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt_opt Finset.inter_subset_right Finset.sdiff_subset hW

private lemma warsawDirtyLoop_eq_of_sub_eq {p : Player} {d : ℕ}
    {sub₁ sub₂ : Finset V → Finset V × Bool × Bool} {G : Finset V} (hG : game.IsSubgame G)
    (h : ∀ H, game.IsSubgame H → (sub₁ H).2.2 = false → sub₂ H = sub₁ H)
    (hclean : (game.warsawDirtyLoop p d sub₁ G).dirtySelf = false) :
    game.warsawDirtyLoop p d sub₂ G = game.warsawDirtyLoop p d sub₁ G := by
  rw [warsawDirtyLoop, warsawDirtyLoop]
  rw [warsawDirtyLoop] at hclean
  dsimp only at hclean ⊢
  set Nd := G.filter (fun v ↦ game.priority v = d)
  set H := G \ game.attractor p Nd G
  have hH_sub : game.IsSubgame H := (game.isClosed_sdiff_attractor p Nd G).isSubgame hG
  split_ifs at hclean with hW
  · dsimp only at hclean
    have hsub := h H hH_sub hclean
    simp only [hsub, hW, ite_true]
  · simp only [Bool.or_eq_false_iff] at hclean
    have hsub := h H hH_sub hclean.1
    have hG'_cl : game.IsClosed p G (G \ game.attractor p.opponent ((sub₁ H).1 ∩ H) G) := by
      simpa [Player.opponent_opponent] using
        game.isClosed_sdiff_attractor p.opponent ((sub₁ H).1 ∩ H) G
    have ih := warsawDirtyLoop_eq_of_sub_eq (p := p) (d := d) (sub₁ := sub₁) (sub₂ := sub₂)
      (G := G \ game.attractor p.opponent ((sub₁ H).1 ∩ H) G) (hG'_cl.isSubgame hG) h hclean.2
    simp only [hsub, hW, ite_false, ih]
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt_opt Finset.inter_subset_right Finset.sdiff_subset hW

private lemma warsawDirtyLoop_eq_of_sub_eq_opp {p : Player} {d : ℕ}
    {sub₁ sub₂ : Finset V → Finset V × Bool × Bool} {G : Finset V} (hG : game.IsSubgame G)
    (h : ∀ H, game.IsSubgame H → (sub₁ H).2.1 = false → sub₂ H = sub₁ H)
    (hclean : (game.warsawDirtyLoop p d sub₁ G).dirtyOpp = false) :
    game.warsawDirtyLoop p d sub₂ G = game.warsawDirtyLoop p d sub₁ G := by
  rw [warsawDirtyLoop, warsawDirtyLoop]
  rw [warsawDirtyLoop] at hclean
  dsimp only at hclean ⊢
  set Nd := G.filter (fun v ↦ game.priority v = d)
  set H := G \ game.attractor p Nd G
  have hH_sub : game.IsSubgame H := (game.isClosed_sdiff_attractor p Nd G).isSubgame hG
  split_ifs at hclean with hW
  · dsimp only at hclean
    have hsub := h H hH_sub hclean
    simp only [hsub, hW, ite_true]
  · simp only [Bool.or_eq_false_iff] at hclean
    have hsub := h H hH_sub hclean.1
    have hG'_cl : game.IsClosed p G (G \ game.attractor p.opponent ((sub₁ H).1 ∩ H) G) := by
      simpa [Player.opponent_opponent] using
        game.isClosed_sdiff_attractor p.opponent ((sub₁ H).1 ∩ H) G
    have ih := warsawDirtyLoop_eq_of_sub_eq_opp (p := p) (d := d) (sub₁ := sub₁) (sub₂ := sub₂)
      (G := G \ game.attractor p.opponent ((sub₁ H).1 ∩ H) G) (hG'_cl.isSubgame hG) h hclean.2
    simp only [hsub, hW, ite_false, ih]
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt_opt Finset.inter_subset_right Finset.sdiff_subset hW

private lemma warsawDirtyLoop_matches_repeat {p : Player} {d : ℕ}
    {subD : Finset V → Finset V × Bool × Bool} {sub : Finset V → Finset V} {G : Finset V}
    (hG : game.IsSubgame G) (h : ∀ H, game.IsSubgame H → (subD H).1 = sub H) :
    (game.warsawDirtyLoop p d subD G).remGame = (game.warsawRepeatLoop p d sub G).1 ∧
    (game.warsawDirtyLoop p d subD G).lastH = (game.warsawRepeatLoop p d sub G).2 ∧
    (subD (game.warsawDirtyLoop p d subD G).lastH).1 ∩
      (game.warsawDirtyLoop p d subD G).lastH = ∅ ∧
    (game.warsawDirtyLoop p d subD G).lastChildDirtySelf =
      (subD (game.warsawDirtyLoop p d subD G).lastH).2.1 := by
  rw [warsawDirtyLoop, game.warsawRepeatLoop_eq]
  dsimp only
  set Nd := G.filter (fun v ↦ game.priority v = d)
  set H := G \ game.attractor p Nd G
  have hH_sub : game.IsSubgame H := (game.isClosed_sdiff_attractor p Nd G).isSubgame hG
  have hsub : (subD H).1 = sub H := h H hH_sub
  by_cases hW : (subD H).1 ∩ H = ∅
  · have hW' : sub H ∩ H = ∅ := by rwa [← hsub]
    simp only [hW, hW', ite_true, and_self]
  · have hW' : sub H ∩ H ≠ ∅ := by rwa [← hsub]
    simp only [hsub, hW', ite_false]
    have hG'_cl : game.IsClosed p G (G \ game.attractor p.opponent (sub H ∩ H) G) := by
      simpa [Player.opponent_opponent] using
        game.isClosed_sdiff_attractor p.opponent (sub H ∩ H) G
    exact warsawDirtyLoop_matches_repeat (p := p) (d := d) (subD := subD) (sub := sub)
      (G := G \ game.attractor p.opponent (sub H ∩ H) G) (hG'_cl.isSubgame hG) h
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt_opt Finset.inter_subset_right Finset.sdiff_subset hW'

/-- Soundness of **Optimisation 4** (`main.tex:640-645`): on any valid subgame `G`,
1. If `dirtySelf = false`, increasing `pSelf` to any `pSelf' ≥ pSelf` leaves the output and flags
   identical;
2. If `dirtyOpp = false`, increasing `pOpp` to any `pOpp' ≥ pOpp` leaves the output and flags
   identical;
3. The vertex set `(solveWarsawDirty p G d pSelf pOpp).1` is **equal** to
   `solveWarsaw p G d pSelf pOpp`. -/
theorem solveWarsawDirty_spec {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) :
    ((game.solveWarsawDirty p G d pSelf pOpp).2.1 = false →
      ∀ pSelf' ≥ pSelf,
        game.solveWarsawDirty p G d pSelf' pOpp = game.solveWarsawDirty p G d pSelf pOpp) ∧
    ((game.solveWarsawDirty p G d pSelf pOpp).2.2 = false →
      ∀ pOpp' ≥ pOpp,
        game.solveWarsawDirty p G d pSelf pOpp' = game.solveWarsawDirty p G d pSelf pOpp) ∧
    (game.solveWarsawDirty p G d pSelf pOpp).1 = game.solveWarsaw p G d pSelf pOpp := by
  suffices hmain : ∀ d : ℕ, ∀ (p : Player) (G : Finset V) (pSelf pOpp : ℕ),
      game.IsSubgame G →
      ((game.solveWarsawDirty p G d pSelf pOpp).2.1 = false →
        ∀ pSelf' ≥ pSelf,
          game.solveWarsawDirty p G d pSelf' pOpp = game.solveWarsawDirty p G d pSelf pOpp) ∧
      ((game.solveWarsawDirty p G d pSelf pOpp).2.2 = false →
        ∀ pOpp' ≥ pOpp,
          game.solveWarsawDirty p G d pSelf pOpp' = game.solveWarsawDirty p G d pSelf pOpp) ∧
      (game.solveWarsawDirty p G d pSelf pOpp).1 = game.solveWarsaw p G d pSelf pOpp by
    exact hmain d p G pSelf pOpp hG
  intro d
  induction d with
  | zero =>
    intro p G pSelf pOpp _
    refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
    rw [solveWarsawDirty, game.solveWarsaw_base (Or.inr (Or.inl rfl))]
  | succ d' ih =>
    intro p G pSelf pOpp hG
    by_cases hG0 : G = ∅
    · subst hG0
      refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, ?_⟩
      · simp [solveWarsawDirty]
      · simp [solveWarsawDirty]
      · rw [solveWarsawDirty, game.solveWarsaw_base (Or.inl rfl)]
        simp only [ite_true]
    · by_cases hp1 : pSelf ≤ 1
      · refine ⟨fun h _ _ ↦ ?_, fun _ pOpp' _ ↦ ?_, ?_⟩
        · rw [solveWarsawDirty] at h
          simp [hG0, hp1] at h
        · simp [solveWarsawDirty, hG0, hp1]
        · rw [solveWarsawDirty, game.solveWarsaw_base (Or.inr (Or.inr hp1))]
          simp only [hG0, hp1, ite_false, ite_true]
      · have hp_gt : 1 < pSelf := by omega
        have hd1_ne : d' + 1 ≠ 0 := by omega
        have hpart1 : (game.solveWarsawDirty p G (d' + 1) pSelf pOpp).2.1 = false →
            ∀ pSelf' ≥ pSelf,
              game.solveWarsawDirty p G (d' + 1) pSelf' pOpp =
                game.solveWarsawDirty p G (d' + 1) pSelf pOpp := by
          intro hclean pSelf' hpS'
          have hp1' : ¬ pSelf' ≤ 1 := by omega
          rw [solveWarsawDirty] at hclean
          conv_lhs => rw [solveWarsawDirty]
          conv_rhs => rw [solveWarsawDirty]
          simp only [hG0, hp1, hp1', ite_false] at hclean ⊢
          set sub₁ : Finset V → Finset V × Bool × Bool :=
            fun H ↦ game.solveWarsawDirty p.opponent H d' (pOpp / 2) pSelf
          set sub₂ : Finset V → Finset V × Bool × Bool :=
            fun H ↦ game.solveWarsawDirty p.opponent H d' (pOpp / 2) pSelf'
          have hsub_eq : ∀ H, game.IsSubgame H → (sub₁ H).2.2 = false → sub₂ H = sub₁ H :=
            fun H hH hc ↦ (ih p.opponent H (pOpp / 2) pSelf hH).2.1 hc pSelf' hpS'
          set rep₁ := game.warsawDirtyLoop p (d' + 1) sub₁ G
          obtain ⟨hrem₁_sub, hlast₁_sub⟩ := game.warsawDirtyLoop_isSubgame (p := p) (d := d' + 1)
            (sub := sub₁) hG
          cases hflag : rep₁.lastChildDirtySelf
          · simp only [hflag, Bool.not_false, ite_true] at hclean ⊢
            have hrep_eq : game.warsawDirtyLoop p (d' + 1) sub₂ G = rep₁ :=
              game.warsawDirtyLoop_eq_of_sub_eq hG hsub_eq hclean
            simp only [hrep_eq, hflag, Bool.not_false, ite_true]
          · simp only [hflag, Bool.not_true, Bool.false_eq_true, ite_false] at hclean ⊢
            set full₁ := game.solveWarsawDirty p.opponent rep₁.lastH d' pOpp pSelf
            by_cases hW₀ : full₁.1 ∩ rep₁.lastH = ∅
            · simp only [hW₀, ite_true, Bool.or_eq_false_iff] at hclean ⊢
              have hrep_eq : game.warsawDirtyLoop p (d' + 1) sub₂ G = rep₁ :=
                game.warsawDirtyLoop_eq_of_sub_eq hG hsub_eq hclean.1
              have hfull_eq : game.solveWarsawDirty p.opponent rep₁.lastH d' pOpp pSelf' = full₁ :=
                (ih p.opponent rep₁.lastH pOpp pSelf hlast₁_sub).2.1 hclean.2 pSelf' hpS'
              simp only [hrep_eq, hflag, Bool.not_true, Bool.false_eq_true, ite_false,
                hfull_eq, hW₀, ite_true]
            · simp only [hW₀, ite_false, Bool.or_eq_false_iff] at hclean ⊢
              have hrep_eq : game.warsawDirtyLoop p (d' + 1) sub₂ G = rep₁ :=
                game.warsawDirtyLoop_eq_of_sub_eq hG hsub_eq hclean.1.1
              have hfull_eq : game.solveWarsawDirty p.opponent rep₁.lastH d' pOpp pSelf' = full₁ :=
                (ih p.opponent rep₁.lastH pOpp pSelf hlast₁_sub).2.1 hclean.1.2 pSelf' hpS'
              have hG₂_cl : game.IsClosed p rep₁.remGame
                  (rep₁.remGame \ game.attractor p.opponent (full₁.1 ∩ rep₁.lastH) rep₁.remGame) :=
                by
                  simpa [Player.opponent_opponent] using
                    game.isClosed_sdiff_attractor p.opponent (full₁.1 ∩ rep₁.lastH) rep₁.remGame
              have hwh_eq := game.warsawDirtyLoop_eq_of_sub_eq
                (hG₂_cl.isSubgame hrem₁_sub) hsub_eq hclean.2
              simp only [hrep_eq, hflag, Bool.not_true, Bool.false_eq_true, ite_false,
                hfull_eq, hW₀, hwh_eq]
        have hpart2 : (game.solveWarsawDirty p G (d' + 1) pSelf pOpp).2.2 = false →
            ∀ pOpp' ≥ pOpp,
              game.solveWarsawDirty p G (d' + 1) pSelf pOpp' =
                game.solveWarsawDirty p G (d' + 1) pSelf pOpp := by
          intro hclean pOpp' hpO'
          rw [solveWarsawDirty] at hclean
          conv_lhs => rw [solveWarsawDirty]
          conv_rhs => rw [solveWarsawDirty]
          simp only [hG0, hp1, ite_false] at hclean ⊢
          set sub₁ : Finset V → Finset V × Bool × Bool :=
            fun H ↦ game.solveWarsawDirty p.opponent H d' (pOpp / 2) pSelf
          set sub₂ : Finset V → Finset V × Bool × Bool :=
            fun H ↦ game.solveWarsawDirty p.opponent H d' (pOpp' / 2) pSelf
          have hsub_eq : ∀ H, game.IsSubgame H → (sub₁ H).2.1 = false → sub₂ H = sub₁ H :=
            fun H hH hc ↦ (ih p.opponent H (pOpp / 2) pSelf hH).1 hc (pOpp' / 2)
              (Nat.div_le_div_right hpO')
          set rep₁ := game.warsawDirtyLoop p (d' + 1) sub₁ G
          obtain ⟨hrem₁_sub, hlast₁_sub⟩ := game.warsawDirtyLoop_isSubgame (p := p) (d := d' + 1)
            (sub := sub₁) hG
          cases hflag : rep₁.lastChildDirtySelf
          · simp only [hflag, Bool.not_false, ite_true] at hclean ⊢
            have hrep_eq : game.warsawDirtyLoop p (d' + 1) sub₂ G = rep₁ :=
              game.warsawDirtyLoop_eq_of_sub_eq_opp hG hsub_eq hclean
            simp only [hrep_eq, hflag, Bool.not_false, ite_true]
          · simp only [hflag, Bool.not_true, Bool.false_eq_true, ite_false] at hclean ⊢
            set full₁ := game.solveWarsawDirty p.opponent rep₁.lastH d' pOpp pSelf
            by_cases hW₀ : full₁.1 ∩ rep₁.lastH = ∅
            · simp only [hW₀, ite_true, Bool.or_eq_false_iff] at hclean ⊢
              have hrep_eq : game.warsawDirtyLoop p (d' + 1) sub₂ G = rep₁ :=
                game.warsawDirtyLoop_eq_of_sub_eq_opp hG hsub_eq hclean.1
              have hfull_eq : game.solveWarsawDirty p.opponent rep₁.lastH d' pOpp' pSelf = full₁ :=
                (ih p.opponent rep₁.lastH pOpp pSelf hlast₁_sub).1 hclean.2 pOpp' hpO'
              simp only [hrep_eq, hflag, Bool.not_true, Bool.false_eq_true, ite_false,
                hfull_eq, hW₀, ite_true]
            · simp only [hW₀, ite_false, Bool.or_eq_false_iff] at hclean ⊢
              have hrep_eq : game.warsawDirtyLoop p (d' + 1) sub₂ G = rep₁ :=
                game.warsawDirtyLoop_eq_of_sub_eq_opp hG hsub_eq hclean.1.1
              have hfull_eq : game.solveWarsawDirty p.opponent rep₁.lastH d' pOpp' pSelf = full₁ :=
                (ih p.opponent rep₁.lastH pOpp pSelf hlast₁_sub).1 hclean.1.2 pOpp' hpO'
              have hG₂_cl : game.IsClosed p rep₁.remGame
                  (rep₁.remGame \ game.attractor p.opponent (full₁.1 ∩ rep₁.lastH) rep₁.remGame) :=
                by
                  simpa [Player.opponent_opponent] using
                    game.isClosed_sdiff_attractor p.opponent (full₁.1 ∩ rep₁.lastH) rep₁.remGame
              have hwh_eq := game.warsawDirtyLoop_eq_of_sub_eq_opp
                (hG₂_cl.isSubgame hrem₁_sub) hsub_eq hclean.2
              simp only [hrep_eq, hflag, Bool.not_true, Bool.false_eq_true, ite_false,
                hfull_eq, hW₀, hwh_eq]
        have hpart3 : (game.solveWarsawDirty p G (d' + 1) pSelf pOpp).1 =
            game.solveWarsaw p G (d' + 1) pSelf pOpp := by
          rw [solveWarsawDirty, game.solveWarsaw_step hG0 hd1_ne hp_gt]
          dsimp only
          simp only [hG0, hp1, ite_false, Nat.add_sub_cancel]
          set subD : Finset V → Finset V × Bool × Bool :=
            fun H ↦ game.solveWarsawDirty p.opponent H d' (pOpp / 2) pSelf
          set subW : Finset V → Finset V :=
            fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
          have hsub_match : ∀ H, game.IsSubgame H → (subD H).1 = subW H :=
            fun H hH ↦ (ih p.opponent H (pOpp / 2) pSelf hH).2.2
          obtain ⟨hrem, hlastH, hWlast_empty, hdirty_eq⟩ :=
            game.warsawDirtyLoop_matches_repeat (p := p) (d := d' + 1) hG hsub_match
          set rep := game.warsawDirtyLoop p (d' + 1) subD G
          set res := game.warsawRepeatLoop p (d' + 1) subW G
          obtain ⟨hrem_sub, hlast_sub⟩ := game.warsawDirtyLoop_isSubgame (p := p) (d := d' + 1)
            (sub := subD) hG
          have hres1_sub : game.IsSubgame res.1 := hrem ▸ hrem_sub
          have hfull_match : (game.solveWarsawDirty p.opponent rep.lastH d' pOpp pSelf).1 =
              game.solveWarsaw p.opponent res.2 d' pOpp pSelf := by
            rw [← hlastH]
            exact (ih p.opponent rep.lastH pOpp pSelf hlast_sub).2.2
          have hW_sub : game.solveWarsaw p.opponent res.2 d' pOpp pSelf ∩ res.2 =
              game.solveWarsaw p.opponent res.2 d' pOpp pSelf :=
            Finset.inter_eq_left.mpr (game.solveWarsaw_subset p.opponent res.2 d' pOpp pSelf)
          cases hflag : rep.lastChildDirtySelf
          · simp only [Bool.not_false, ite_true]
            have hclean_last : (subD rep.lastH).2.1 = false := by
              rw [← hdirty_eq, hflag]
            have hsame := (ih p.opponent rep.lastH (pOpp / 2) pSelf hlast_sub).1 hclean_last pOpp
              (Nat.div_le_self pOpp 2)
            have hW₀_empty : game.solveWarsaw p.opponent res.2 d' pOpp pSelf = ∅ := by
              rw [← hW_sub, ← hfull_match, ← hlastH, hsame]
              exact hWlast_empty
            rw [hW₀_empty]
            simp only [ite_true, hrem]
            rw [game.attractor_empty hres1_sub, Finset.sdiff_empty]
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            have hW₀_eq : (game.solveWarsawDirty p.opponent rep.lastH d' pOpp pSelf).1 ∩ rep.lastH =
                game.solveWarsaw p.opponent res.2 d' pOpp pSelf := by
              rw [hfull_match, hlastH, hW_sub]
            rw [hW₀_eq, hrem]
            by_cases hW₀ : game.solveWarsaw p.opponent res.2 d' pOpp pSelf = ∅
            · simp only [hW₀, ite_true]
            · simp only [hW₀, ite_false]
              have hG₂_cl : game.IsClosed p res.1
                  (res.1 \ game.attractor p.opponent
                    (game.solveWarsaw p.opponent res.2 d' pOpp pSelf) res.1) := by
                simpa [Player.opponent_opponent] using
                  game.isClosed_sdiff_attractor p.opponent
                    (game.solveWarsaw p.opponent res.2 d' pOpp pSelf) res.1
              exact (game.warsawDirtyLoop_matches_repeat (p := p) (d := d' + 1)
                (hG₂_cl.isSubgame hres1_sub) hsub_match).1
        exact ⟨hpart1, hpart2, hpart3⟩

/-- Corollary: on any valid subgame `G`, Algorithm 2 with **Optimisation 4** computes the exact
same vertex set as Algorithm 2 (`solveWarsaw`), hence computes exact winning regions. -/
theorem solveWarsawDirty_eq_solveWarsaw {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) :
    (game.solveWarsawDirty p G d pSelf pOpp).1 = game.solveWarsaw p G d pSelf pOpp :=
  (game.solveWarsawDirty_spec (p := p) (d := d) (pSelf := pSelf) (pOpp := pOpp) hG).2.2

/-! ### Greatest Priority-`d`-Free Sub-Dominion (Shared Core for Optimisations 5 & 6) -/

/-- For any nonempty `p̄`-dominion `X` (in `X`) with priorities `≤ d` where `d` has player `p`'s
parity, there exists a **greatest** `p̄`-dominion `C ⊆ X` avoiding priority `d`
(`main.tex:655-662`). Its maximality guarantees the key dichotomy: either `C = X` or
`Attr_{p̄}(C, X)` contains a vertex of priority `d`. -/
theorem exists_greatest_subdominion_avoiding_priority {p : Player} {X : Finset V} {d : ℕ}
    (hX_sub : game.IsSubgame X) (hX_dom : game.IsDominion p.opponent X X)
    (hX_max : ∀ v ∈ X, game.priority v ≤ d) (hd_par : p.hasParity d) :
    ∃ C ⊆ X,
      game.IsDominion p.opponent X C ∧
      (∀ v ∈ C, game.priority v ≠ d) ∧
      (∀ E, game.IsDominion p.opponent X E → (∀ v ∈ E, game.priority v ≠ d) → E ⊆ C) ∧
      (C = X ∨ ∃ v ∈ game.attractor p.opponent C X, game.priority v = d) := by
  classical
  let avoidDoms : Finset (Finset V) :=
    X.powerset.filter (fun E ↦ game.IsDominion p.opponent X E ∧ ∀ v ∈ E, game.priority v ≠ d)
  set C : Finset V := avoidDoms.biUnion id
  have hC_dom : game.IsDominion p.opponent X C :=
    game.isDominion_biUnion avoidDoms id (fun E hE ↦ (Finset.mem_filter.mp hE).2.1)
  have hC_nod : ∀ v ∈ C, game.priority v ≠ d := by
    intro v hv
    obtain ⟨E, hE, hvE⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hE).2.2 v hvE
  have hC_max : ∀ E, game.IsDominion p.opponent X E → (∀ v ∈ E, game.priority v ≠ d) → E ⊆ C := by
    intro E hE hEnod v hvE
    have hmem : E ∈ avoidDoms := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hE.subset, hE, hEnod⟩
    exact Finset.mem_biUnion.mpr ⟨E, hmem, hvE⟩
  refine ⟨C, hC_dom.subset, hC_dom, hC_nod, hC_max, ?_⟩
  by_cases hCX : C = X
  · exact Or.inl hCX
  · right
    by_contra hno
    push Not at hno
    set A := game.attractor p.opponent C X
    have hA_dom : game.IsDominion p.opponent X A := game.isDominion_attractor hX_sub hC_dom
    have hA_sub_C : A ⊆ C := hC_max A hA_dom hno
    have hA_eq_C : A = C := Finset.Subset.antisymm hA_sub_C (game.subset_attractor hC_dom.subset)
    have hXC_ne : (X \ A).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hCX (Finset.Subset.antisymm hC_dom.subset (hsub.trans hA_sub_C))
    have hXA_cl : game.IsClosed p X (X \ A) := by
      simpa [Player.opponent_opponent] using game.isClosed_sdiff_attractor p.opponent C X
    have hXA_sub : game.IsSubgame (X \ A) := hXA_cl.isSubgame hX_sub
    have hXA_dom : game.IsDominion p.opponent (X \ A) (X \ A) := by
      have h := game.isDominion_inter_of_isClosed hX_sub hX_dom
        (by simpa [Player.opponent_opponent] using hXA_cl)
      rwa [Finset.inter_eq_right.mpr Finset.sdiff_subset] at h
    have hd_not_opp : ¬ p.opponent.hasParity d := by
      rw [Player.hasParity_opponent_iff, not_not]
      exact hd_par
    obtain ⟨C', hC'_sub, hC'_ne, hC'_dom, hC'_nod⟩ :=
      game.exists_subdominion_avoiding_priority hXA_sub hXA_dom hXC_ne
        (fun v hv ↦ hX_max v (Finset.sdiff_subset hv)) hd_not_opp
    have hUnion_dom : game.IsDominion p.opponent X (C' ∪ A) :=
      game.isDominion_union_of_sdiff hXA_sub hA_dom hC'_dom
    have hUnion_nod : ∀ v ∈ C' ∪ A, game.priority v ≠ d := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvC' | hvA
      · exact hC'_nod v hvC'
      · exact hno v hvA
    have hUnion_sub_C : C' ∪ A ⊆ C := hC_max (C' ∪ A) hUnion_dom hUnion_nod
    obtain ⟨c, hc⟩ := hC'_ne
    have hcC : c ∈ C := hUnion_sub_C (Finset.mem_union_left A hc)
    rw [← hA_eq_C] at hcC
    exact (Finset.mem_sdiff.mp (hC'_sub hc)).2 hcC


end Optimisations

end ParityGame

end Papers.arxiv_2104_09717
