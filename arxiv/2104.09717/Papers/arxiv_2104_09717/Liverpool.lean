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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2104_09717.Determinacy
public import Papers.arxiv_2104_09717.Preliminaries

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (Liverpool Variant): Correctness and Combinatorial Complexity

Formalization of Section 3 (`main.tex:227-412`) of Lehtinen, Parys, Schewe, and Wojtczak
(`arXiv:2104.09717`):

* Algorithm 1 (`alg:simple`, `main.tex:263-276`): `solveLiverpool`, `solveLiverpoolEven`,
  `solveLiverpoolOdd`.
* Remark (`main.tex:278-285`): `solveLiverpool_lsw19_eq` (redundancy of the extra
  `Attr_O` wrapper in Line 3 from Lehtinen–Schewe–Wojtczak 2019).
* Lemma 4 (`lem:cor-liv`, `main.tex:294-310`): `solveLiverpool_correct`,
  `solveLiverpoolEven_correct`, `solveLiverpoolOdd_correct`.
* Winning-region correctness (`Theorem 1`, part 1, `main.tex:417`):
  `solveLiverpool_eq_winningRegion`.
* Exact recursive call count, worklist-based running time, recursion depth, and
  differential-stack peak space (`main.tex:375-412`): `callsLiverpool_le_choose`,
  `timeLiverpool_le`, `depthLiverpool_le`, `savedVerticesLiverpool_le`, `spaceLiverpool_le`.
-/

public section

namespace Papers.arxiv_2104_09717

namespace ParityGame

section Liverpool

variable {V : Type*} (game : ParityGame V) [DecidableEq V] [DecidableRel game.graph.Adj]

/-- Algorithm 1 (`alg:simple`, `main.tex:263-276`), unified for player `p` (`even` or `odd`):
`solveLiverpool p G d pSelf pOpp` corresponds to `Solve_E(G, d, p_E, p_O)` for `p = even`
and `Solve_O(G, d, p_O, p_E)` for `p = odd`. On valid inputs (`∀ v ∈ G, priority v ≤ d`),
`d = 0` already implies `G = ∅` since priorities are positive. -/
def solveLiverpool (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : Finset V :=
  if G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 then G
  else
    let G₁ := solveLiverpool p G d pSelf (pOpp / 2)
    let Nd := G₁.filter (fun v ↦ game.priority v = d)
    let H := G₁ \ game.attractor p Nd G₁
    let Wopp := solveLiverpool p.opponent H (d - 1) pOpp pSelf
    let G₂ := G₁ \ game.attractor p.opponent Wopp G₁
    solveLiverpool p G₂ d pSelf (pOpp / 2)
termination_by d + pSelf + pOpp
decreasing_by
  all_goals omega

/-- Even specialization `Solve_E(G, d, p_E, p_O)` of Algorithm 1 (`main.tex:264`). -/
@[expose]
def solveLiverpoolEven (G : Finset V) (d pE pO : ℕ) : Finset V :=
  game.solveLiverpool .even G d pE pO

/-- Odd specialization `Solve_O(G, d, p_O, p_E)` of Algorithm 1 (`main.tex:261`). -/
@[expose]
def solveLiverpoolOdd (G : Finset V) (d pO pE : ℕ) : Finset V :=
  game.solveLiverpool .odd G d pO pE

/-- Base-case equation for Algorithm 1 (Lines 1–2, `main.tex:266-267`). -/
theorem solveLiverpool_base {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (h : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1) :
    game.solveLiverpool p G d pSelf pOpp = G := by
  rw [solveLiverpool]
  simp only [h, ite_true]

omit [DecidableEq V] in
private lemma not_liverpool_base {G : Finset V} {d pOpp : ℕ}
    (hG : G ≠ ∅) (hd : d ≠ 0) (hp : 1 < pOpp) : ¬ (G = ∅ ∨ d = 0 ∨ pOpp ≤ 1) := by
  simp only [not_or, not_le]
  exact ⟨hG, hd, hp⟩

/-- Recursive step equation for Algorithm 1 (Lines 3–9, `main.tex:268-274`). -/
theorem solveLiverpool_step {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : G ≠ ∅) (hd : d ≠ 0) (hp : 1 < pOpp) :
    game.solveLiverpool p G d pSelf pOpp =
      let G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
      let Nd := G₁.filter (fun v ↦ game.priority v = d)
      let H := G₁ \ game.attractor p Nd G₁
      let Wopp := game.solveLiverpool p.opponent H (d - 1) pOpp pSelf
      let G₂ := G₁ \ game.attractor p.opponent Wopp G₁
      game.solveLiverpool p G₂ d pSelf (pOpp / 2) := by
  conv_lhs => rw [solveLiverpool]
  simp only [not_liverpool_base hG hd hp, ite_false]

/-- Algorithm 1 always returns a subset of the input subgame `G`. -/
theorem solveLiverpool_subset (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    game.solveLiverpool p G d pSelf pOpp ⊆ G := by
  by_cases hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1
  · rw [game.solveLiverpool_base hbase]
  · push Not at hbase
    obtain ⟨hGne, hdne, hp⟩ := hbase
    rw [game.solveLiverpool_step hGne.ne_empty hdne hp]
    dsimp only
    exact (solveLiverpool_subset p _ d pSelf (pOpp / 2)).trans
      (Finset.sdiff_subset.trans (solveLiverpool_subset p G d pSelf (pOpp / 2)))
termination_by d + pSelf + pOpp
decreasing_by
  all_goals omega

/-- **Lemma 4** (`lem:cor-liv`, `main.tex:294-310`): for any valid subgame `G` whose priorities
are at most `d` (of player `p`'s parity), `solveLiverpool p G d pSelf pOpp` returns a set that:
(i) is `p`-closed in `G`,
(ii) contains all `p`-dominions in `G` of size at most `pSelf`, and
(iii) is disjoint from all `p̄`-dominions in `G` of size at most `pOpp`. -/
theorem solveLiverpool_correct {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveLiverpool p G d pSelf pOpp
    game.IsClosed p G W ∧
    (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
    (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) := by
  suffices hmain : ∀ k : ℕ, ∀ (p : Player) (G : Finset V) (d pSelf pOpp : ℕ),
      d + pSelf + pOpp ≤ k →
      game.IsSubgame G → p.hasParity d → (∀ v ∈ G, game.priority v ≤ d) →
      let W := game.solveLiverpool p G d pSelf pOpp
      game.IsClosed p G W ∧
      (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
      (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) by
    exact hmain (d + pSelf + pOpp) p G d pSelf pOpp le_rfl hG hd_par hd_max
  intro k
  induction k with
  | zero =>
    intro p G d pSelf pOpp hk hG _ _
    have hp : pOpp ≤ 1 := by omega
    rw [game.solveLiverpool_base (Or.inr (Or.inr hp))]
    refine ⟨game.isClosed_self hG, fun D hD _ ↦ hD.subset, fun D hD hcard ↦ ?_⟩
    have hD0 : D = ∅ := by
      have hne1 := hD.card_ne_one hG
      exact Finset.card_eq_zero.mp (by omega)
    subst hD0
    exact Finset.disjoint_empty_left G
  | succ k ih =>
    intro p G d pSelf pOpp hk hG hd_par hd_max
    by_cases hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1
    · rw [game.solveLiverpool_base hbase]
      refine ⟨game.isClosed_self hG, fun D hD _ ↦ hD.subset, fun D hD hcard ↦ ?_⟩
      rcases hbase with rfl | rfl | hp1
      · have hD0 : D = ∅ := Finset.subset_empty.mp hD.subset
        subst hD0
        exact Finset.disjoint_empty_left ∅
      · have hG0 : G = ∅ := game.eq_empty_of_priority_le_zero hd_max
        subst hG0
        have hD0 : D = ∅ := Finset.subset_empty.mp hD.subset
        subst hD0
        exact Finset.disjoint_empty_left ∅
      · have hne1 := hD.card_ne_one hG
        have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hD0
        exact Finset.disjoint_empty_left G
    · push Not at hbase
      obtain ⟨hGne, hdne, hp⟩ := hbase
      rw [game.solveLiverpool_step hGne.ne_empty hdne hp]
      dsimp only
      set G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
      set Nd := G₁.filter (fun v ↦ game.priority v = d)
      set H := G₁ \ game.attractor p Nd G₁
      set Wopp := game.solveLiverpool p.opponent H (d - 1) pOpp pSelf
      set G₂ := G₁ \ game.attractor p.opponent Wopp G₁
      set G₃ := game.solveLiverpool p G₂ d pSelf (pOpp / 2)
      -- IH on Call 1 (`l4`)
      obtain ⟨hG₁_closed, hG₁_self, hG₁_opp⟩ :=
        ih p G d pSelf (pOpp / 2) (by omega) hG hd_par hd_max
      have hG₁_sub : game.IsSubgame G₁ := hG₁_closed.isSubgame hG
      have hG₁_subG : G₁ ⊆ G := hG₁_closed.subset
      have hG₁_max : ∀ v ∈ G₁, game.priority v ≤ d := fun v hv ↦ hd_max v (hG₁_subG hv)
      -- Subgame `H` (`l6`)
      have hH_closed : game.IsClosed p.opponent G₁ H := game.isClosed_sdiff_attractor p Nd G₁
      have hH_sub : game.IsSubgame H := hH_closed.isSubgame hG₁_sub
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
      -- IH on Call 2 (`l7`)
      obtain ⟨hW_closed, hW_opp, hW_self⟩ :=
        ih p.opponent H (d - 1) pOpp pSelf (by omega) hH_sub hd_sub_par hH_max
      have hW_subH : Wopp ⊆ H := hW_closed.subset
      have hW_subG₁ : Wopp ⊆ G₁ := hW_subH.trans Finset.sdiff_subset
      -- Subgame `G₂` (`l8`)
      have hG₂_closed_G₁ : game.IsClosed p G₁ G₂ := by
        simpa [Player.opponent_opponent] using game.isClosed_sdiff_attractor p.opponent Wopp G₁
      have hG₂_closed_G : game.IsClosed p G G₂ := hG₁_closed.trans hG₂_closed_G₁
      have hG₂_sub : game.IsSubgame G₂ := hG₂_closed_G₁.isSubgame hG₁_sub
      have hG₂_max : ∀ v ∈ G₂, game.priority v ≤ d := fun v hv ↦ hG₁_max v (Finset.sdiff_subset hv)
      -- IH on Call 3 (`l9`)
      obtain ⟨hG₃_closed_G₂, hG₃_self, hG₃_opp⟩ :=
        ih p G₂ d pSelf (pOpp / 2) (by omega) hG₂_sub hd_par hG₂_max
      -- Item (i): `G₃` is `p`-closed in `G`.
      have hItem1 : game.IsClosed p G G₃ := hG₂_closed_G.trans hG₃_closed_G₂
      -- Item (ii): `G₃` contains every `p`-dominion `D` in `G` of size `≤ pSelf`.
      have hItem2 : ∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ G₃ := by
        intro D hD hcard
        have hDG₁ : D ⊆ G₁ := hG₁_self D hD hcard
        have hD_in_G₁ : game.IsDominion p G₁ D := hD.of_subgame hG hG₁_sub hDG₁ hG₁_subG
        have hDH : game.IsDominion p H (D ∩ H) :=
          game.isDominion_inter_of_isClosed hG₁_sub hD_in_G₁ hH_closed
        have hDH_card : (D ∩ H).card ≤ pSelf :=
          (Finset.card_le_card Finset.inter_subset_left).trans hcard
        have hDH_disj : Disjoint (D ∩ H) Wopp := by
          have h := hW_self (D ∩ H) (by simpa [Player.opponent_opponent] using hDH) hDH_card
          exact h
        have hD_disj_W : Disjoint D Wopp := by
          rw [Finset.disjoint_left]
          intro v hvD hvW
          exact Finset.disjoint_left.mp hDH_disj
            (Finset.mem_inter.mpr ⟨hvD, hW_subH hvW⟩) hvW
        have hD_in_G₂ : game.IsDominion p G₂ D :=
          game.isDominion_sdiff_attractor hG₁_sub hD_in_G₁ hW_subG₁ hD_disj_W
        exact hG₃_self D hD_in_G₂ hcard
      -- Item (iii): `G₃` is disjoint from every `p̄`-dominion `D` in `G` of size `≤ pOpp`.
      have hItem3 : ∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D G₃ := by
        intro D hD hcard
        classical
        have hD_closed : game.IsClosed p.opponent G D := hD.isClosed hG
        have hD_sub : game.IsSubgame D := hD.isSubgame hG
        -- Let `S` be the union of all `p̄`-dominions in `D` of size `≤ pOpp / 2`.
        let smallDoms : Finset (Finset V) :=
          D.powerset.filter (fun E ↦ game.IsDominion p.opponent D E ∧ E.card ≤ pOpp / 2)
        set S : Finset V := smallDoms.biUnion id
        have hS_dom_D : game.IsDominion p.opponent D S :=
          game.isDominion_biUnion smallDoms id (fun E hE ↦ (Finset.mem_filter.mp hE).2.1)
        have hS_sub_D : S ⊆ D := hS_dom_D.subset
        -- Every constituent of `S` is a `p̄`-dominion in `G` of size `≤ pOpp / 2`, hence disjoint
        -- from `G₁`.
        have hS_disj_G₁ : Disjoint S G₁ := by
          rw [Finset.disjoint_left]
          intro v hvS hvG₁
          obtain ⟨E, hE, hvE⟩ := Finset.mem_biUnion.mp hvS
          obtain ⟨_, hE_dom_D, hE_card⟩ := Finset.mem_filter.mp hE
          have hE_dom_G : game.IsDominion p.opponent G E :=
            hE_dom_D.of_isClosed_subgame hG hD_closed
          exact Finset.disjoint_left.mp (hG₁_opp E hE_dom_G hE_card) hvE hvG₁
        set A : Finset V := game.attractor p.opponent S D
        have hA_sub_D : A ⊆ D := game.attractor_subset p.opponent S D
        have hA_disj_G₁ : Disjoint A G₁ := by
          have hA_sub_G : A ⊆ game.attractor p.opponent S G :=
            game.attractor_subset_of_isClosed hD_closed hS_sub_D
          have hS_sub_comp : S ⊆ G \ G₁ := by
            intro v hvS
            exact Finset.mem_sdiff.mpr ⟨hD.subset (hS_sub_D hvS),
              Finset.disjoint_left.mp hS_disj_G₁ hvS⟩
          have hA_sub_comp : A ⊆ G \ G₁ := by
            calc
              A ⊆ game.attractor p.opponent S G := hA_sub_G
              _ ⊆ game.attractor p.opponent (G \ G₁) G := game.attractor_mono hS_sub_comp
              _ = G \ G₁ := hG₁_closed.attractor_sdiff
          rw [Finset.disjoint_left]
          intro v hvA hvG₁
          exact (Finset.mem_sdiff.mp (hA_sub_comp hvA)).2 hvG₁
        by_cases hAD : A = D
        · have hG₃_sub_G₁ : G₃ ⊆ G₁ := hG₃_closed_G₂.subset.trans Finset.sdiff_subset
          rw [← hAD]
          exact hA_disj_G₁.mono_right hG₃_sub_G₁
        · -- `A ⊊ D`, so `D \ A` is a nonempty `p̄`-dominion in `D \ A`.
          have hDA_ne : (D \ A).Nonempty := by
            rw [Finset.sdiff_nonempty]
            intro hDA_sub
            exact hAD (Finset.Subset.antisymm hA_sub_D hDA_sub)
          have hD_self : game.IsDominion p.opponent D D := hD.isDominion_self hG
          have hDA_closed : game.IsClosed p D (D \ A) := by
            simpa [Player.opponent_opponent] using game.isClosed_sdiff_attractor p.opponent S D
          have hDA_sub : game.IsSubgame (D \ A) := hDA_closed.isSubgame hD_sub
          have hDA_dom : game.IsDominion p.opponent (D \ A) (D \ A) := by
            have h := game.isDominion_inter_of_isClosed hD_sub hD_self
              (by simpa [Player.opponent_opponent] using hDA_closed)
            rwa [Finset.inter_eq_right.mpr Finset.sdiff_subset] at h
          have hDA_max : ∀ v ∈ D \ A, game.priority v ≤ d :=
            fun v hv ↦ hd_max v (hD.subset (Finset.sdiff_subset hv))
          have hd_not_opp : ¬ p.opponent.hasParity d := by
            rw [Player.hasParity_opponent_iff, not_not]
            exact hd_par
          -- Lemma 3 (`lem:no-h`): extract nonempty `p̄`-dominion `C ⊆ D \ A` avoiding priority `d`.
          obtain ⟨C, hCDA, hC_ne, hC_dom, hC_nod⟩ :=
            game.exists_subdominion_avoiding_priority hDA_sub hDA_dom hDA_ne hDA_max hd_not_opp
          have hA_dom_D : game.IsDominion p.opponent D A :=
            game.isDominion_attractor hD_sub hS_dom_D
          have hCA_dom_D : game.IsDominion p.opponent D (C ∪ A) :=
            game.isDominion_union_of_sdiff hDA_sub hA_dom_D hC_dom
          have hCA_dom_G : game.IsDominion p.opponent G (C ∪ A) :=
            hCA_dom_D.of_isClosed_subgame hG hD_closed
          -- `C ∪ A` cannot have size `≤ pOpp / 2`, else `C ∪ A ⊆ S ⊆ A`, contradicting `C ≠ ∅`.
          have hCA_gt : pOpp / 2 < (C ∪ A).card := by
            by_contra hle
            push Not at hle
            have hmem_small : C ∪ A ∈ smallDoms := by
              rw [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨hCA_dom_D.subset, hCA_dom_D, hle⟩
            obtain ⟨c, hcC⟩ := hC_ne
            have hcS : c ∈ S :=
              Finset.mem_biUnion.mpr ⟨C ∪ A, hmem_small, Finset.mem_union_left A hcC⟩
            have hcA : c ∈ A := game.subset_attractor hS_sub_D hcS
            exact (Finset.mem_sdiff.mp (hCDA hcC)).2 hcA
          -- `(C ∪ A) ∩ G₁` is a `p̄`-dominion in `H` of size `≤ pOpp`, so it lies in `Wopp`.
          have hCA_G₁_dom : game.IsDominion p.opponent G₁ ((C ∪ A) ∩ G₁) :=
            game.isDominion_inter_of_isClosed hG hCA_dom_G
              (by simpa [Player.opponent_opponent] using hG₁_closed)
          have hCA_G₁_disj_Nd : Disjoint ((C ∪ A) ∩ G₁) Nd := by
            rw [Finset.disjoint_left]
            intro v hv hvNd
            obtain ⟨hvCA, hvG₁⟩ := Finset.mem_inter.mp hv
            have hvC : v ∈ C := (Finset.mem_union.mp hvCA).resolve_right
              (fun hvA ↦ Finset.disjoint_left.mp hA_disj_G₁ hvA hvG₁)
            exact hC_nod v hvC (Finset.mem_filter.mp hvNd).2
          have hCA_G₁_H : game.IsDominion p.opponent H ((C ∪ A) ∩ G₁) := by
            have h := game.isDominion_sdiff_attractor hG₁_sub hCA_G₁_dom
              (Finset.filter_subset _ G₁) hCA_G₁_disj_Nd
            simpa [Player.opponent_opponent] using h
          have hCA_G₁_card : ((C ∪ A) ∩ G₁).card ≤ pOpp := by
            calc
              ((C ∪ A) ∩ G₁).card ≤ (C ∪ A).card := Finset.card_le_card Finset.inter_subset_left
              _ ≤ D.card := Finset.card_le_card hCA_dom_D.subset
              _ ≤ pOpp := hcard
          have hCA_G₁_sub_W : (C ∪ A) ∩ G₁ ⊆ Wopp := hW_opp _ hCA_G₁_H hCA_G₁_card
          -- Hence `C ∪ A` is disjoint from `G₂`.
          have hCA_disj_G₂ : Disjoint (C ∪ A) G₂ := by
            rw [Finset.disjoint_left]
            intro v hvCA hvG₂
            obtain ⟨hvG₁, hvNotAW⟩ := Finset.mem_sdiff.mp hvG₂
            have hvW : v ∈ Wopp := hCA_G₁_sub_W (Finset.mem_inter.mpr ⟨hvCA, hvG₁⟩)
            exact hvNotAW (game.subset_attractor hW_subG₁ hvW)
          -- Consequently `D ∩ G₂` is a `p̄`-dominion in `G₂` of size `≤ pOpp / 2`.
          have hDG₂_dom : game.IsDominion p.opponent G₂ (D ∩ G₂) :=
            game.isDominion_inter_of_isClosed hG hD
              (by simpa [Player.opponent_opponent] using hG₂_closed_G)
          have hDG₂_card : (D ∩ G₂).card ≤ pOpp / 2 := by
            have hdisj_sub : Disjoint (C ∪ A) (D ∩ G₂) :=
              hCA_disj_G₂.mono_right Finset.inter_subset_right
            have hunion_sub : (C ∪ A) ∪ (D ∩ G₂) ⊆ D :=
              Finset.union_subset hCA_dom_D.subset Finset.inter_subset_left
            have hcard_union : (C ∪ A).card + (D ∩ G₂).card ≤ D.card := by
              rw [← Finset.card_union_of_disjoint hdisj_sub]
              exact Finset.card_le_card hunion_sub
            omega
          have hDG₂_disj_G₃ : Disjoint (D ∩ G₂) G₃ := hG₃_opp (D ∩ G₂) hDG₂_dom hDG₂_card
          rw [Finset.disjoint_left]
          intro v hvD hvG₃
          exact Finset.disjoint_left.mp hDG₂_disj_G₃
            (Finset.mem_inter.mpr ⟨hvD, hG₃_closed_G₂.subset hvG₃⟩) hvG₃
      exact ⟨hItem1, hItem2, hItem3⟩

/-- **Lemma 4** (`lem:cor-liv`, Even case, `main.tex:295-303`). -/
theorem solveLiverpoolEven_correct {G : Finset V} {d pE pO : ℕ}
    (hG : game.IsSubgame G) (hd_even : Even d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveLiverpoolEven G d pE pO
    game.IsClosed .even G W ∧
    (∀ D, game.IsDominion .even G D → D.card ≤ pE → D ⊆ W) ∧
    (∀ D, game.IsDominion .odd G D → D.card ≤ pO → Disjoint D W) :=
  game.solveLiverpool_correct hG hd_even hd_max

/-- **Lemma 4** (`lem:cor-liv`, Odd case, `main.tex:304-309`). -/
theorem solveLiverpoolOdd_correct {G : Finset V} {d pO pE : ℕ}
    (hG : game.IsSubgame G) (hd_odd : Odd d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveLiverpoolOdd G d pO pE
    game.IsClosed .odd G W ∧
    (∀ D, game.IsDominion .odd G D → D.card ≤ pO → D ⊆ W) ∧
    (∀ D, game.IsDominion .even G D → D.card ≤ pE → Disjoint D W) :=
  game.solveLiverpool_correct hG hd_odd hd_max

/-- **Remark** (`main.tex:278-285`): replacing Line 3 (`l4`) of Algorithm 1 with the LSW19
expression `G \ Attr_{p̄}(G \ Solve_p(G, d, pSelf, ⌊pOpp/2⌋), G)` computes the exact same
vertex set, because the recursive result is already `p`-closed in `G`. -/
theorem solveLiverpool_lsw19_eq {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    G \ game.attractor p.opponent (G \ game.solveLiverpool p G d pSelf (pOpp / 2)) G =
      game.solveLiverpool p G d pSelf (pOpp / 2) := by
  have hcl := (game.solveLiverpool_correct (pSelf := pSelf) (pOpp := pOpp / 2)
    hG hd_par hd_max).1
  rw [hcl.attractor_sdiff, Finset.sdiff_sdiff_eq_self hcl.subset]

/-- **Theorem 1** (Correctness part, `main.tex:292, 417`): calling Algorithm 1 with precision
parameters `pSelf = pOpp = |G|` computes the exact winning regions of both players in `G`. -/
theorem solveLiverpool_eq_winningRegion {p : Player} {G : Finset V} {d : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    game.solveLiverpool p G d G.card G.card = game.winningRegion p G ∧
    G \ game.solveLiverpool p G d G.card G.card = game.winningRegion p.opponent G := by
  obtain ⟨hcl, hself, hopp⟩ :=
    game.solveLiverpool_correct (pSelf := G.card) (pOpp := G.card) hG hd_par hd_max
  exact game.eq_winningRegion_of_dominion_bounds hG hcl.subset
    (fun D hD ↦ hself D hD (Finset.card_le_card hD.subset))
    (fun D hD ↦ hopp D hD (Finset.card_le_card hD.subset))

/-! ### Combinatorial Call Count, Worklist Time, Depth, and Differential-Stack Space -/

/-- Exact number of recursive calls to `solveLiverpool` (`R(d, ℓ)` in `main.tex:375-393`). -/
def callsLiverpool (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  if G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 then 1
  else
    let G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
    let Nd := G₁.filter (fun v ↦ game.priority v = d)
    let H := G₁ \ game.attractor p Nd G₁
    let Wopp := game.solveLiverpool p.opponent H (d - 1) pOpp pSelf
    let G₂ := G₁ \ game.attractor p.opponent Wopp G₁
    1 + callsLiverpool p G d pSelf (pOpp / 2) +
      callsLiverpool p.opponent H (d - 1) pOpp pSelf +
      callsLiverpool p G₂ d pSelf (pOpp / 2)
termination_by d + pSelf + pOpp
decreasing_by
  all_goals omega

/-- Base-case equation for `callsLiverpool`. -/
theorem callsLiverpool_base {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (h : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1) :
    game.callsLiverpool p G d pSelf pOpp = 1 := by
  rw [callsLiverpool]
  simp only [h, ite_true]

/-- Recursive step equation for `callsLiverpool`. -/
theorem callsLiverpool_step {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : G ≠ ∅) (hd : d ≠ 0) (hp : 1 < pOpp) :
    game.callsLiverpool p G d pSelf pOpp =
      let G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
      let H := G₁ \ game.attractor p (G₁.filter (fun v ↦ game.priority v = d)) G₁
      let G₂ := G₁ \ game.attractor p.opponent
        (game.solveLiverpool p.opponent H (d - 1) pOpp pSelf) G₁
      1 + game.callsLiverpool p G d pSelf (pOpp / 2) +
        game.callsLiverpool p.opponent H (d - 1) pOpp pSelf +
        game.callsLiverpool p G₂ d pSelf (pOpp / 2) := by
  conv_lhs => rw [callsLiverpool]
  simp only [not_liverpool_base hG hd hp, ite_false]

/-- Every execution performs at least `1` call. -/
theorem one_le_callsLiverpool (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    1 ≤ game.callsLiverpool p G d pSelf pOpp := by
  by_cases h : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1
  · rw [game.callsLiverpool_base h]
  · push Not at h
    rw [game.callsLiverpool_step h.1.ne_empty h.2.1 h.2.2]
    dsimp only
    omega

/-- Combinatorial call-count bound (`main.tex:379-393`):
`callsLiverpool p G d pSelf pOpp ≤ 2^(ℓ + 1) * choose(d + ℓ, ℓ) - 1`, where
`ℓ = ⌊log₂ pSelf⌋ + ⌊log₂ pOpp⌋`. -/
theorem callsLiverpool_le_choose {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hpS : 1 ≤ pSelf) (hpO : 1 ≤ pOpp) :
    let ℓ := Nat.log 2 pSelf + Nat.log 2 pOpp
    game.callsLiverpool p G d pSelf pOpp ≤ 2 ^ (ℓ + 1) * (d + ℓ).choose ℓ - 1 := by
  suffices hmain : ∀ k : ℕ, ∀ (p : Player) (G : Finset V) (d pSelf pOpp : ℕ),
      d + pSelf + pOpp ≤ k → 1 ≤ pSelf → 1 ≤ pOpp →
      let ℓ := Nat.log 2 pSelf + Nat.log 2 pOpp
      game.callsLiverpool p G d pSelf pOpp ≤ 2 ^ (ℓ + 1) * (d + ℓ).choose ℓ - 1 by
    exact hmain (d + pSelf + pOpp) p G d pSelf pOpp le_rfl hpS hpO
  intro k
  induction k with
  | zero =>
    intro p G d pSelf pOpp hk hpS _
    omega
  | succ k ih =>
    intro p G d pSelf pOpp hk hpS hpO
    dsimp only
    set ℓ := Nat.log 2 pSelf + Nat.log 2 pOpp
    by_cases hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1
    · rw [game.callsLiverpool_base hbase]
      have hpos_c : 1 ≤ (d + ℓ).choose ℓ := Nat.choose_pos (Nat.le_add_left ℓ d)
      have hpow : 2 ≤ 2 ^ (ℓ + 1) := by
        have : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by omega)
        rw [pow_succ]; omega
      have hprod : 2 ≤ 2 ^ (ℓ + 1) * (d + ℓ).choose ℓ := by nlinarith
      omega
    · push Not at hbase
      obtain ⟨hGne, hdne, hp⟩ := hbase
      rw [game.callsLiverpool_step hGne.ne_empty hdne hp]
      dsimp only
      have hpO_half_pos : 1 ≤ pOpp / 2 := by omega
      have hlog_pos : 1 ≤ Nat.log 2 pOpp :=
        Nat.le_log_of_pow_le (by omega) (show 2 ^ 1 ≤ pOpp by omega)
      have hlog_half : Nat.log 2 (pOpp / 2) = Nat.log 2 pOpp - 1 := Nat.log_div_base 2 pOpp
      have hℓ_pos : 1 ≤ ℓ := by omega
      have hℓ_half : Nat.log 2 pSelf + Nat.log 2 (pOpp / 2) = ℓ - 1 := by omega
      have hℓ_swap : Nat.log 2 pOpp + Nat.log 2 pSelf = ℓ := Nat.add_comm _ _
      have hc1 := ih p G d pSelf (pOpp / 2) (by omega) hpS hpO_half_pos
      set G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
      set H := G₁ \ game.attractor p (G₁.filter (fun v ↦ game.priority v = d)) G₁
      set G₂ := G₁ \ game.attractor p.opponent
        (game.solveLiverpool p.opponent H (d - 1) pOpp pSelf) G₁
      have hc2 := ih p.opponent H (d - 1) pOpp pSelf (by omega) hpO hpS
      have hc3 := ih p G₂ d pSelf (pOpp / 2) (by omega) hpS hpO_half_pos
      dsimp only at hc1 hc2 hc3
      rw [hℓ_half] at hc1 hc3
      rw [hℓ_swap] at hc2
      have hpow_eq : 2 * 2 ^ (ℓ - 1 + 1) = 2 ^ (ℓ + 1) := by
        have h1 : ℓ - 1 + 1 = ℓ := by omega
        rw [h1, pow_succ, mul_comm]
      have hbinom : (d + (ℓ - 1)).choose (ℓ - 1) + (d - 1 + ℓ).choose ℓ = (d + ℓ).choose ℓ := by
        have h1 : d + (ℓ - 1) = (d + ℓ - 1) := by omega
        have h2 : d - 1 + ℓ = (d + ℓ - 1) := by omega
        have h3 : d + ℓ = (d + ℓ - 1) + 1 := by omega
        have h4 : ℓ = (ℓ - 1) + 1 := by omega
        rw [h1, h2]
        conv_rhs => rw [h3, h4]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← h4]
      have hpos1 : 1 ≤ 2 ^ (ℓ - 1 + 1) * (d + (ℓ - 1)).choose (ℓ - 1) := by
        have := Nat.one_le_pow (ℓ - 1 + 1) 2 (by omega)
        have := Nat.choose_pos (Nat.le_add_left (ℓ - 1) d)
        nlinarith
      have hpos2 : 1 ≤ 2 ^ (ℓ + 1) * (d - 1 + ℓ).choose ℓ := by
        have := Nat.one_le_pow (ℓ + 1) 2 (by omega)
        have := Nat.choose_pos (Nat.le_add_left ℓ (d - 1))
        nlinarith
      have hsum :
          2 ^ (ℓ + 1) * (d + (ℓ - 1)).choose (ℓ - 1) + 2 ^ (ℓ + 1) * (d - 1 + ℓ).choose ℓ =
            2 ^ (ℓ + 1) * (d + ℓ).choose ℓ := by
        rw [← mul_add, hbinom]
      have h2eq : 2 * (2 ^ (ℓ - 1 + 1) * (d + (ℓ - 1)).choose (ℓ - 1)) =
          2 ^ (ℓ + 1) * (d + (ℓ - 1)).choose (ℓ - 1) := by
        rw [← mul_assoc, hpow_eq]
      omega

/-- Exact worklist-based primitive operation count for Algorithm 1 (`main.tex:408-409`):
counts vertex filtering (`G₁.card`), both linear-time worklist attractors
(`worklistAttractorSteps`), and `1` unit of call overhead per invocation. -/
noncomputable def timeLiverpool [Fintype V] (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  if G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 then 1
  else
    let G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
    let Nd := G₁.filter (fun v ↦ game.priority v = d)
    let H := G₁ \ game.attractor p Nd G₁
    let Wopp := game.solveLiverpool p.opponent H (d - 1) pOpp pSelf
    let G₂ := G₁ \ game.attractor p.opponent Wopp G₁
    1 + G₁.card + game.worklistAttractorSteps p Nd G₁ +
      game.worklistAttractorSteps p.opponent Wopp G₁ +
      timeLiverpool p G d pSelf (pOpp / 2) +
      timeLiverpool p.opponent H (d - 1) pOpp pSelf +
      timeLiverpool p G₂ d pSelf (pOpp / 2)
termination_by d + pSelf + pOpp
decreasing_by
  all_goals omega

/-- Total worklist-based running time of Algorithm 1 is bounded by
`(9 * m + 1) * callsLiverpool` (`main.tex:408-409`). -/
theorem timeLiverpool_le [Fintype V] {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    game.timeLiverpool p G d pSelf pOpp ≤
      (9 * game.edgeCount + 1) * game.callsLiverpool p G d pSelf pOpp := by
  suffices hmain : ∀ k : ℕ, ∀ (p : Player) (G : Finset V) (d pSelf pOpp : ℕ),
      d + pSelf + pOpp ≤ k →
      game.IsSubgame G → p.hasParity d → (∀ v ∈ G, game.priority v ≤ d) →
      game.timeLiverpool p G d pSelf pOpp ≤
        (9 * game.edgeCount + 1) * game.callsLiverpool p G d pSelf pOpp by
    exact hmain (d + pSelf + pOpp) p G d pSelf pOpp le_rfl hG hd_par hd_max
  intro k
  induction k with
  | zero =>
    intro p G d pSelf pOpp hk _ _ _
    have hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 := Or.inr (Or.inr (by omega))
    rw [timeLiverpool, game.callsLiverpool_base hbase]
    simp only [hbase, ite_true]
    omega
  | succ k ih =>
    intro p G d pSelf pOpp hk hG hd_par hd_max
    by_cases hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1
    · rw [timeLiverpool, game.callsLiverpool_base hbase]
      simp only [hbase, ite_true]
      omega
    · have hnot : ¬ (G = ∅ ∨ d = 0 ∨ pOpp ≤ 1) := hbase
      push Not at hbase
      obtain ⟨hGne, hdne, hp⟩ := hbase
      conv_lhs => rw [timeLiverpool]
      simp only [hnot, ite_false]
      rw [game.callsLiverpool_step hGne.ne_empty hdne hp]
      dsimp only
      set G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
      set Nd := G₁.filter (fun v ↦ game.priority v = d)
      set H := G₁ \ game.attractor p Nd G₁
      set Wopp := game.solveLiverpool p.opponent H (d - 1) pOpp pSelf
      set G₂ := G₁ \ game.attractor p.opponent Wopp G₁
      have hG₁_cl :=
        (game.solveLiverpool_correct (pSelf := pSelf) (pOpp := pOpp / 2) hG hd_par hd_max).1
      have hG₁_sub : game.IsSubgame G₁ := hG₁_cl.isSubgame hG
      have hH_sub : game.IsSubgame H := game.isSubgame_sdiff_attractor hG₁_sub
      have hG₂_sub : game.IsSubgame G₂ := game.isSubgame_sdiff_attractor hG₁_sub
      have hd_sub_par : p.opponent.hasParity (d - 1) :=
        Player.hasParity_sub_one (by omega) hd_par
      have hH_max : ∀ v ∈ H, game.priority v ≤ d - 1 := by
        intro v hvH
        obtain ⟨hvG₁, hvNotA⟩ := Finset.mem_sdiff.mp hvH
        have hle := hd_max v (hG₁_cl.subset hvG₁)
        have hne : game.priority v ≠ d := fun heq ↦
          hvNotA (game.subset_attractor (Finset.filter_subset _ G₁)
            (Finset.mem_filter.mpr ⟨hvG₁, heq⟩))
        omega
      have hG₂_max : ∀ v ∈ G₂, game.priority v ≤ d :=
        fun v hv ↦ hd_max v (hG₁_cl.subset (Finset.sdiff_subset hv))
      have ht1 := ih p G d pSelf (pOpp / 2) (by omega) hG hd_par hd_max
      have ht2 := ih p.opponent H (d - 1) pOpp pSelf (by omega) hH_sub hd_sub_par hH_max
      have ht3 := ih p G₂ d pSelf (pOpp / 2) (by omega) hG₂_sub hd_par hG₂_max
      have ha1 := game.worklistAttractorSteps_le (p := p) (S := Nd) hG₁_sub
      have ha2 := game.worklistAttractorSteps_le (p := p.opponent) (S := Wopp) hG₁_sub
      have hcard : G₁.card ≤ game.edgeCount :=
        (Finset.card_le_univ G₁).trans game.card_le_edgeCount
      have hmul : (9 * game.edgeCount + 1) *
          (1 + game.callsLiverpool p G d pSelf (pOpp / 2) +
            game.callsLiverpool p.opponent H (d - 1) pOpp pSelf +
            game.callsLiverpool p G₂ d pSelf (pOpp / 2)) =
          (9 * game.edgeCount + 1) +
          (9 * game.edgeCount + 1) * game.callsLiverpool p G d pSelf (pOpp / 2) +
          (9 * game.edgeCount + 1) * game.callsLiverpool p.opponent H (d - 1) pOpp pSelf +
          (9 * game.edgeCount + 1) * game.callsLiverpool p G₂ d pSelf (pOpp / 2) := by
        ring
      rw [hmul]
      omega

/-- Exact recursion depth of Algorithm 1 (maximum number of nested active calls). -/
def depthLiverpool (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  if G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 then 0
  else
    let G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
    let Nd := G₁.filter (fun v ↦ game.priority v = d)
    let H := G₁ \ game.attractor p Nd G₁
    let Wopp := game.solveLiverpool p.opponent H (d - 1) pOpp pSelf
    let G₂ := G₁ \ game.attractor p.opponent Wopp G₁
    1 + max (depthLiverpool p G d pSelf (pOpp / 2))
      (max (depthLiverpool p.opponent H (d - 1) pOpp pSelf)
        (depthLiverpool p G₂ d pSelf (pOpp / 2)))
termination_by d + pSelf + pOpp
decreasing_by
  all_goals omega

/-- Recursive step equation for `depthLiverpool`. -/
theorem depthLiverpool_step {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : G ≠ ∅) (hd : d ≠ 0) (hp : 1 < pOpp) :
    game.depthLiverpool p G d pSelf pOpp =
      let G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
      let H := G₁ \ game.attractor p (G₁.filter (fun v ↦ game.priority v = d)) G₁
      let G₂ := G₁ \ game.attractor p.opponent
        (game.solveLiverpool p.opponent H (d - 1) pOpp pSelf) G₁
      1 + max (game.depthLiverpool p G d pSelf (pOpp / 2))
        (max (game.depthLiverpool p.opponent H (d - 1) pOpp pSelf)
          (game.depthLiverpool p G₂ d pSelf (pOpp / 2))) := by
  conv_lhs => rw [depthLiverpool]
  simp only [not_liverpool_base hG hd hp, ite_false]

/-- Exact upper bound on the recursion depth of Algorithm 1:
`depthLiverpool p G d pSelf pOpp ≤ d + ⌊log₂ pSelf⌋ + ⌊log₂ pOpp⌋`. -/
theorem depthLiverpool_le {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hpS : 1 ≤ pSelf) (hpO : 1 ≤ pOpp) :
    game.depthLiverpool p G d pSelf pOpp ≤ d + Nat.log 2 pSelf + Nat.log 2 pOpp := by
  suffices hmain : ∀ k : ℕ, ∀ (p : Player) (G : Finset V) (d pSelf pOpp : ℕ),
      d + pSelf + pOpp ≤ k → 1 ≤ pSelf → 1 ≤ pOpp →
      game.depthLiverpool p G d pSelf pOpp ≤ d + Nat.log 2 pSelf + Nat.log 2 pOpp by
    exact hmain (d + pSelf + pOpp) p G d pSelf pOpp le_rfl hpS hpO
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hk hpS _; omega
  | succ k ih =>
    intro p G d pSelf pOpp hk hpS hpO
    by_cases hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1
    · rw [depthLiverpool]
      simp only [hbase, ite_true]
      omega
    · have hnot : ¬ (G = ∅ ∨ d = 0 ∨ pOpp ≤ 1) := hbase
      push Not at hbase
      obtain ⟨_, hdne, hp⟩ := hbase
      conv_lhs => rw [depthLiverpool]
      simp only [hnot, ite_false]
      have hpO_half : 1 ≤ pOpp / 2 := by omega
      have hlog_pos : 1 ≤ Nat.log 2 pOpp :=
        Nat.le_log_of_pow_le (by omega) (show 2 ^ 1 ≤ pOpp by omega)
      have hlog_half : Nat.log 2 (pOpp / 2) = Nat.log 2 pOpp - 1 := Nat.log_div_base 2 pOpp
      have h1 := ih p G d pSelf (pOpp / 2) (by omega) hpS hpO_half
      set G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
      set H := G₁ \ game.attractor p (G₁.filter (fun v ↦ game.priority v = d)) G₁
      set G₂ := G₁ \ game.attractor p.opponent
        (game.solveLiverpool p.opponent H (d - 1) pOpp pSelf) G₁
      have h2 := ih p.opponent H (d - 1) pOpp pSelf (by omega) hpO hpS
      have h3 := ih p G₂ d pSelf (pOpp / 2) (by omega) hpS hpO_half
      omega

/-- Peak total number of vertex entries simultaneously saved on the differential undo-stack
across all active Line-6 (`l7`) frames during Algorithm 1: before recursing on
`H = G₁ \ Attr_p(N_d, G₁)`, only the removed set `Attr_p(N_d, G₁)` is pushed (and restored
upon return). -/
def savedVerticesLiverpool (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  if G = ∅ ∨ d = 0 ∨ pOpp ≤ 1 then 0
  else
    let G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
    let Nd := G₁.filter (fun v ↦ game.priority v = d)
    let A := game.attractor p Nd G₁
    let H := G₁ \ A
    let Wopp := game.solveLiverpool p.opponent H (d - 1) pOpp pSelf
    let G₂ := G₁ \ game.attractor p.opponent Wopp G₁
    max (savedVerticesLiverpool p G d pSelf (pOpp / 2))
      (max (A.card + savedVerticesLiverpool p.opponent H (d - 1) pOpp pSelf)
        (savedVerticesLiverpool p G₂ d pSelf (pOpp / 2)))
termination_by d + pSelf + pOpp
decreasing_by
  all_goals omega

/-- Because the removed sets `Attr_p(N_d, G₁)` along any active call chain are pairwise disjoint
subsets of `G`, the peak differential undo-stack holds at most `|G|` vertex entries. -/
theorem savedVerticesLiverpool_le (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    game.savedVerticesLiverpool p G d pSelf pOpp ≤ G.card := by
  by_cases hbase : G = ∅ ∨ d = 0 ∨ pOpp ≤ 1
  · rw [savedVerticesLiverpool]
    simp only [hbase, ite_true]
    omega
  · have hnot : ¬ (G = ∅ ∨ d = 0 ∨ pOpp ≤ 1) := hbase
    push Not at hbase
    conv_lhs => rw [savedVerticesLiverpool]
    simp only [hnot, ite_false]
    set G₁ := game.solveLiverpool p G d pSelf (pOpp / 2)
    set Nd := G₁.filter (fun v ↦ game.priority v = d)
    set A := game.attractor p Nd G₁
    set H := G₁ \ A
    set Wopp := game.solveLiverpool p.opponent H (d - 1) pOpp pSelf
    set G₂ := G₁ \ game.attractor p.opponent Wopp G₁
    have hG₁_sub : G₁ ⊆ G := game.solveLiverpool_subset p G d pSelf (pOpp / 2)
    have hG₂_sub : G₂ ⊆ G := Finset.sdiff_subset.trans hG₁_sub
    have h1 := savedVerticesLiverpool_le p G d pSelf (pOpp / 2)
    have h2 := savedVerticesLiverpool_le p.opponent H (d - 1) pOpp pSelf
    have h3 := savedVerticesLiverpool_le p G₂ d pSelf (pOpp / 2)
    have hA_sub : A ⊆ G₁ := game.attractor_subset p Nd G₁
    have hsum : H.card + A.card = G₁.card := Finset.card_sdiff_add_card_eq_card hA_sub
    have hG₁_card : G₁.card ≤ G.card := Finset.card_le_card hG₁_sub
    have hG₂_card : G₂.card ≤ G.card := Finset.card_le_card hG₂_sub
    omega
termination_by d + pSelf + pOpp
decreasing_by
  all_goals omega

/-- Total peak memory (in words) of Algorithm 1 using differential undo-stack storage:
graph representation (`m + n`) plus `1` control word per active stack frame (`depthLiverpool`)
plus peak saved vertex entries (`savedVerticesLiverpool`). -/
def spaceLiverpool [Fintype V] (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  game.edgeCount + Fintype.card V + game.depthLiverpool p G d pSelf pOpp +
    game.savedVerticesLiverpool p G d pSelf pOpp

/-- Differential-stack peak memory bound for Algorithm 1:
`spaceLiverpool ≤ m + 2 * n + d + ⌊log₂ pSelf⌋ + ⌊log₂ pOpp⌋` (hence `O(m + n) ⊆ O(m + n log n)`
whenever `d = O(n)`). -/
theorem spaceLiverpool_le [Fintype V] {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hpS : 1 ≤ pSelf) (hpO : 1 ≤ pOpp) :
    game.spaceLiverpool p G d pSelf pOpp ≤
      game.edgeCount + 2 * Fintype.card V + d + Nat.log 2 pSelf + Nat.log 2 pOpp := by
  unfold spaceLiverpool
  have hd := game.depthLiverpool_le (p := p) (G := G) (d := d) hpS hpO
  have hs := (game.savedVerticesLiverpool_le p G d pSelf pOpp).trans (Finset.card_le_univ G)
  omega

end Liverpool

end ParityGame

end Papers.arxiv_2104_09717
