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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (Warsaw / Parys Variant): Correctness and Combinatorial Complexity

Formalization of Section 4 (`main.tex:437-603`) of Lehtinen, Parys, Schewe, and Wojtczak
(`arXiv:2104.09717`):

* Algorithm 2 (`alg:parys`, `main.tex:460-481`): `solveWarsaw`, `solveWarsawEven`,
  `solveWarsawOdd`, expressed via the helper loop `warsawRepeatLoop`.
* Lemma 5 (`lem:cor-waw`, `main.tex:498-561`): `solveWarsaw_correct`, `solveWarsawEven_correct`,
  `solveWarsawOdd_correct`.
* Winning-region correctness (`Theorem 2`, part 1, `main.tex:492, 606`):
  `solveWarsaw_eq_winningRegion`.
* Exact recursive call count, worklist-based running time, recursion depth, and
  differential-stack peak space (`main.tex:564-603`): `callsWarsaw_le_choose`,
  `timeWarsaw_le`, `depthWarsaw_le`, `savedVerticesWarsaw_le`, `spaceWarsaw_le`.
-/

public section

namespace Papers.arxiv_2104_09717

namespace ParityGame

section Warsaw

variable {V : Type*} (game : ParityGame V) [DecidableEq V] [DecidableRel game.graph.Adj]

private lemma card_sdiff_attractor_lt {p : Player} {G H W : Finset V}
    (hWH : W ⊆ H) (hHG : H ⊆ G) (hW : W ≠ ∅) :
    (G \ game.attractor p W G).card < G.card := by
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hW
  have hWG : W ⊆ G := hWH.trans hHG
  have hvA : v ∈ game.attractor p W G := game.subset_attractor hWG hv
  exact Finset.card_lt_card
    (Finset.sdiff_ssubset (game.attractor_subset p W G) ⟨v, hvA⟩)

/-- Helper loop implementing both the `repeat ... until Wopp = ∅` loop (Lines 3–7) and
the `while Wopp ≠ ∅` loop (Lines 11–15, when entered) of Algorithm 2 (`alg:parys`,
`main.tex:465-478`), parameterized by the recursive solver `sub` on `H`. Returns `(G_end, H_end)`,
where `H_end` is the subgame `H` computed in the final iteration (reused at Line 9). -/
def warsawRepeatLoop (p : Player) (d : ℕ) (sub : Finset V → Finset V) (G : Finset V) :
    Finset V × Finset V :=
  let Nd := G.filter (fun v ↦ game.priority v = d)
  let H := G \ game.attractor p Nd G
  let W := sub H ∩ H
  if W = ∅ then (G, H)
  else
    let G' := G \ game.attractor p.opponent W G
    warsawRepeatLoop p d sub G'
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset (by assumption)

/-- Algorithm 2 (`alg:parys`, `main.tex:460-481`), unified for player `p` (`even` or `odd`):
`solveWarsaw p G d pSelf pOpp` corresponds to `Solve_E(G, d, p_E, p_O)` for `p = even`
and `Solve_O(G, d, p_O, p_E)` for `p = odd`. On valid inputs (`∀ v ∈ G, priority v ≤ d`),
`d = 0` already implies `G = ∅` since priorities are positive. -/
def solveWarsaw (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : Finset V :=
  match d with
  | 0 => ∅
  | d' + 1 =>
    if G = ∅ ∨ pSelf ≤ 1 then ∅
    else
      let subHalf : Finset V → Finset V :=
        fun H ↦ solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      let res := game.warsawRepeatLoop p (d' + 1) subHalf G
      let G₁ := res.1
      let H₁ := res.2
      let W₀ := solveWarsaw p.opponent H₁ d' pOpp pSelf ∩ H₁
      let G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      if W₀ = ∅ then G₂
      else (game.warsawRepeatLoop p (d' + 1) subHalf G₂).1

/-- Even specialization `Solve_E(G, d, p_E, p_O)` of Algorithm 2 (`main.tex:461`). -/
@[expose]
def solveWarsawEven (G : Finset V) (d pE pO : ℕ) : Finset V :=
  game.solveWarsaw .even G d pE pO

/-- Odd specialization `Solve_O(G, d, p_O, p_E)` of Algorithm 2 (`main.tex:458`). -/
@[expose]
def solveWarsawOdd (G : Finset V) (d pO pE : ℕ) : Finset V :=
  game.solveWarsaw .odd G d pO pE

/-- Base-case equation for Algorithm 2 (Lines 1–2, `main.tex:463-464`). -/
theorem solveWarsaw_base {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (h : G = ∅ ∨ d = 0 ∨ pSelf ≤ 1) :
    game.solveWarsaw p G d pSelf pOpp = ∅ := by
  cases d with
  | zero => rfl
  | succ d' =>
    have h' : G = ∅ ∨ pSelf ≤ 1 := by
      rcases h with rfl | hd | hp
      · exact Or.inl rfl
      · exact absurd hd (Nat.succ_ne_zero d')
      · exact Or.inr hp
    rw [solveWarsaw]
    simp only [h', ite_true]

/-- Unfolding equation for one iteration of `warsawRepeatLoop`. -/
theorem warsawRepeatLoop_eq (p : Player) (d : ℕ) (sub : Finset V → Finset V) (G : Finset V) :
    game.warsawRepeatLoop p d sub G =
      let Nd := G.filter (fun v ↦ game.priority v = d)
      let H := G \ game.attractor p Nd G
      let W := sub H ∩ H
      if W = ∅ then (G, H)
      else game.warsawRepeatLoop p d sub (G \ game.attractor p.opponent W G) := by
  conv_lhs => rw [warsawRepeatLoop]

/-- The final subgame returned by `warsawRepeatLoop` is always a subset of the input `G`. -/
theorem warsawRepeatLoop_subset (p : Player) (d : ℕ) (sub : Finset V → Finset V) (G : Finset V) :
    (game.warsawRepeatLoop p d sub G).1 ⊆ G := by
  unfold warsawRepeatLoop
  dsimp only
  split_ifs with hW
  · exact Finset.Subset.rfl
  · exact (warsawRepeatLoop_subset p d sub _).trans Finset.sdiff_subset
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset hW

/-- The second component returned by `warsawRepeatLoop` is always `G_end \ Attr_p(N_d, G_end)`. -/
theorem warsawRepeatLoop_snd_eq (p : Player) (d : ℕ) (sub : Finset V → Finset V) (G : Finset V) :
    (game.warsawRepeatLoop p d sub G).2 =
      (game.warsawRepeatLoop p d sub G).1 \
        game.attractor p ((game.warsawRepeatLoop p d sub G).1.filter (fun v ↦ game.priority v = d))
          (game.warsawRepeatLoop p d sub G).1 := by
  unfold warsawRepeatLoop
  dsimp only
  split_ifs with hW
  · rfl
  · exact warsawRepeatLoop_snd_eq p d sub _
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset hW

/-- For any valid subgame `G`, `(warsawRepeatLoop p d sub G).1` is `p`-closed in `G`. -/
theorem warsawRepeatLoop_isClosed {p : Player} {d : ℕ} {sub : Finset V → Finset V} {G : Finset V}
    (hG : game.IsSubgame G) :
    game.IsClosed p G (game.warsawRepeatLoop p d sub G).1 := by
  unfold warsawRepeatLoop
  dsimp only
  split_ifs with hW
  · exact game.isClosed_self hG
  · set Nd := G.filter (fun v ↦ game.priority v = d)
    set H := G \ game.attractor p Nd G
    set G' := G \ game.attractor p.opponent (sub H ∩ H) G
    have hG'_cl : game.IsClosed p G G' := by
      simpa [Player.opponent_opponent] using
        game.isClosed_sdiff_attractor p.opponent (sub H ∩ H) G
    exact hG'_cl.trans (warsawRepeatLoop_isClosed (hG'_cl.isSubgame hG))
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset hW

/-- Algorithm 2 always returns a subset of its input subgame `G`. -/
theorem solveWarsaw_subset (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    game.solveWarsaw p G d pSelf pOpp ⊆ G := by
  cases d with
  | zero =>
    rw [solveWarsaw]
    exact Finset.empty_subset G
  | succ d' =>
    rw [solveWarsaw]
    dsimp only
    split_ifs with hbase hW
    · exact Finset.empty_subset G
    · exact Finset.sdiff_subset.trans (game.warsawRepeatLoop_subset p (d' + 1) _ G)
    · exact (game.warsawRepeatLoop_subset p (d' + 1) _ _).trans
        (Finset.sdiff_subset.trans (game.warsawRepeatLoop_subset p (d' + 1) _ G))

/-- Recursive step equation for Algorithm 2 (Lines 3–16, `main.tex:465-479`). -/
theorem solveWarsaw_step {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : G ≠ ∅) (hd : d ≠ 0) (hp : 1 < pSelf) :
    game.solveWarsaw p G d pSelf pOpp =
      let subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H (d - 1) (pOpp / 2) pSelf
      let res := game.warsawRepeatLoop p d subHalf G
      let G₁ := res.1
      let H₁ := res.2
      let W₀ := game.solveWarsaw p.opponent H₁ (d - 1) pOpp pSelf
      let G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      if W₀ = ∅ then G₂
      else (game.warsawRepeatLoop p d subHalf G₂).1 := by
  cases d with
  | zero => exact absurd rfl hd
  | succ d' =>
    have hnot : ¬ (G = ∅ ∨ pSelf ≤ 1) := by
      simp only [not_or, not_le]
      exact ⟨hG, hp⟩
    rw [solveWarsaw]
    simp only [hnot, ite_false, Nat.add_sub_cancel]
    set subHalf : Finset V → Finset V :=
      fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
    set res := game.warsawRepeatLoop p (d' + 1) subHalf G
    have hinter : game.solveWarsaw p.opponent res.2 d' pOpp pSelf ∩ res.2 =
        game.solveWarsaw p.opponent res.2 d' pOpp pSelf :=
      Finset.inter_eq_left.mpr (game.solveWarsaw_subset p.opponent res.2 d' pOpp pSelf)
    rw [hinter]

/-- Loop invariant for `warsawRepeatLoop`:
1. `G_end` is `p`-closed in `G`;
2. `H_end = G_end \ Attr_p(N_d(G_end), G_end)`;
3. `sub H_end = ∅` (when `∀ H, sub H ⊆ H`);
4. Any `p`-dominion `D` in `G` that stays disjoint from `sub H` on every valid subgame
   `H ⊆ G` with priorities `≤ d - 1` remains a `p`-dominion in `G_end`. -/
theorem warsawRepeatLoop_spec {p : Player} {d : ℕ} {sub : Finset V → Finset V} {G : Finset V}
    (hG : game.IsSubgame G) (hsub_le : ∀ H, sub H ⊆ H)
    (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let res := game.warsawRepeatLoop p d sub G
    let G_end := res.1
    let H_end := res.2
    game.IsClosed p G G_end ∧
    H_end = G_end \ game.attractor p (G_end.filter (fun v ↦ game.priority v = d)) G_end ∧
    sub H_end = ∅ ∧
    (∀ D, game.IsDominion p G D →
      (∀ H, game.IsSubgame H → (∀ v ∈ H, game.priority v ≤ d - 1) →
        game.IsDominion p H (D ∩ H) → Disjoint (D ∩ H) (sub H)) →
      game.IsDominion p G_end D) := by
  dsimp only
  unfold warsawRepeatLoop
  dsimp only
  set Nd := G.filter (fun v ↦ game.priority v = d)
  set H := G \ game.attractor p Nd G
  have hW_eq : sub H ∩ H = sub H := Finset.inter_eq_left.mpr (hsub_le H)
  split_ifs with hW
  · rw [hW_eq] at hW
    refine ⟨game.isClosed_self hG, rfl, hW, fun D hD _ ↦ hD⟩
  · set G' := G \ game.attractor p.opponent (sub H ∩ H) G
    have hG'_eq : G' = G \ game.attractor p.opponent (sub H) G := by
      simp only [G', hW_eq]
    have hG'_cl : game.IsClosed p G G' := by
      simpa [Player.opponent_opponent] using
        game.isClosed_sdiff_attractor p.opponent (sub H ∩ H) G
    have hG'_sub : game.IsSubgame G' := hG'_cl.isSubgame hG
    have hG'_max : ∀ v ∈ G', game.priority v ≤ d :=
      fun v hv ↦ hd_max v (Finset.sdiff_subset hv)
    obtain ⟨hEnd_cl, hEnd_H, hEnd_empty, hEnd_dom⟩ :=
      warsawRepeatLoop_spec (p := p) (d := d) (sub := sub) (G := G') hG'_sub hsub_le hG'_max
    refine ⟨hG'_cl.trans hEnd_cl, hEnd_H, hEnd_empty, fun D hD hdisj ↦ ?_⟩
    have hH_cl : game.IsClosed p.opponent G H := game.isClosed_sdiff_attractor p Nd G
    have hH_sub : game.IsSubgame H := hH_cl.isSubgame hG
    have hH_max : ∀ v ∈ H, game.priority v ≤ d - 1 := by
      intro v hvH
      obtain ⟨hvG, hvNotA⟩ := Finset.mem_sdiff.mp hvH
      have hle := hd_max v hvG
      have hne : game.priority v ≠ d := fun heq ↦
        hvNotA (game.subset_attractor (Finset.filter_subset _ G) (Finset.mem_filter.mpr ⟨hvG, heq⟩))
      omega
    have hDH : game.IsDominion p H (D ∩ H) := game.isDominion_inter_of_isClosed hG hD hH_cl
    have hDH_disj : Disjoint (D ∩ H) (sub H) := hdisj H hH_sub hH_max hDH
    have hD_disj : Disjoint D (sub H) := by
      rw [Finset.disjoint_left]
      intro v hvD hvW
      exact Finset.disjoint_left.mp hDH_disj (Finset.mem_inter.mpr ⟨hvD, hsub_le H hvW⟩) hvW
    have hD_in_G' : game.IsDominion p G' D := by
      rw [hG'_eq]
      exact game.isDominion_sdiff_attractor hG hD ((hsub_le H).trans Finset.sdiff_subset) hD_disj
    exact hEnd_dom D hD_in_G' hdisj
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset hW

/-- **Lemma 5** (`lem:cor-waw`, `main.tex:498-561`): for any valid subgame `G` whose priorities
are at most `d` (of player `p`'s parity), `solveWarsaw p G d pSelf pOpp` returns a `p`-closed
subset of `G` that:
(i) contains all `p`-dominions in `G` of size at most `pSelf`, and
(ii) is disjoint from all `p̄`-dominions in `G` of size at most `pOpp`. -/
theorem solveWarsaw_correct {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveWarsaw p G d pSelf pOpp
    game.IsClosed p G W ∧
    (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
    (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) := by
  suffices hmain : ∀ d : ℕ, ∀ (p : Player) (G : Finset V) (pSelf pOpp : ℕ),
      game.IsSubgame G → p.hasParity d → (∀ v ∈ G, game.priority v ≤ d) →
      let W := game.solveWarsaw p G d pSelf pOpp
      game.IsClosed p G W ∧
      (∀ D, game.IsDominion p G D → D.card ≤ pSelf → D ⊆ W) ∧
      (∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp → Disjoint D W) by
    exact hmain d p G pSelf pOpp hG hd_par hd_max
  intro d
  induction d with
  | zero =>
    intro p G pSelf pOpp hG _ hd_max
    have hG0 : G = ∅ := game.eq_empty_of_priority_le_zero hd_max
    subst hG0
    rw [game.solveWarsaw_base (Or.inl rfl)]
    refine ⟨game.isClosed_empty p ∅, fun D hD _ ↦ hD.subset,
      fun D _ _ ↦ Finset.disjoint_empty_right D⟩
  | succ d' ih =>
    intro p G pSelf pOpp hG hd_par hd_max
    by_cases hbase : G = ∅ ∨ pSelf ≤ 1
    · have hbase' : G = ∅ ∨ d' + 1 = 0 ∨ pSelf ≤ 1 := by
        rcases hbase with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      rw [game.solveWarsaw_base hbase']
      refine ⟨game.isClosed_empty p G, fun D hD hcard ↦ ?_,
        fun D _ _ ↦ Finset.disjoint_empty_right D⟩
      rcases hbase with rfl | hp1
      · exact hD.subset
      · have hne1 := hD.card_ne_one hG
        have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hD0
        exact Finset.empty_subset ∅
    · push Not at hbase
      obtain ⟨hGne, hp⟩ := hbase
      rw [game.solveWarsaw_step hGne.ne_empty (Nat.succ_ne_zero d') hp]
      dsimp only
      set subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      set res := game.warsawRepeatLoop p (d' + 1) subHalf G
      set G₁ := res.1
      set H₁ := res.2
      set W₀ := game.solveWarsaw p.opponent H₁ d' pOpp pSelf
      set G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      have hd_sub_par : p.opponent.hasParity d' :=
        Player.hasParity_sub_one (Nat.succ_pos d') hd_par
      have hsub_le : ∀ H, subHalf H ⊆ H :=
        fun H ↦ game.solveWarsaw_subset p.opponent H d' (pOpp / 2) pSelf
      have hW₀_le : W₀ ⊆ H₁ := game.solveWarsaw_subset p.opponent H₁ d' pOpp pSelf
      -- Spec of the `repeat` loop.
      obtain ⟨hG₁_cl, hH₁_eq, hsub_H₁_empty, hG₁_dom⟩ :=
        game.warsawRepeatLoop_spec (p := p) (d := d' + 1) (sub := subHalf) hG hsub_le hd_max
      change H₁ = G₁ \ game.attractor p (G₁.filter (fun v ↦ game.priority v = d' + 1)) G₁ at hH₁_eq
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
      -- IH for `subHalf` and `W₀`
      have hsubHalf_self_disj : ∀ (D : Finset V), D.card ≤ pSelf →
          ∀ H, game.IsSubgame H → (∀ v ∈ H, game.priority v ≤ d') →
          game.IsDominion p H (D ∩ H) → Disjoint (D ∩ H) (subHalf H) := by
        intro D hcard H hH hHmax hDH
        have hIH := (ih p.opponent H (pOpp / 2) pSelf hH hd_sub_par hHmax).2.2
        have hDH' : game.IsDominion p.opponent.opponent H (D ∩ H) := by
          simpa [Player.opponent_opponent] using hDH
        exact hIH (D ∩ H) hDH' ((Finset.card_le_card Finset.inter_subset_left).trans hcard)
      obtain ⟨_, hW₀_opp, hW₀_self⟩ := ih p.opponent H₁ pOpp pSelf hH₁_sub hd_sub_par hH₁_max
      -- Properties of `G₂ = G₁ \ Attr_{p̄}(W₀, G₁)`
      have hG₂_cl_G₁ : game.IsClosed p G₁ G₂ := by
        simpa [Player.opponent_opponent] using game.isClosed_sdiff_attractor p.opponent W₀ G₁
      have hG₂_cl_G : game.IsClosed p G G₂ := hG₁_cl.trans hG₂_cl_G₁
      have hG₂_sub : game.IsSubgame G₂ := hG₂_cl_G₁.isSubgame hG₁_sub
      have hG₂_max : ∀ v ∈ G₂, game.priority v ≤ d' + 1 :=
        fun v hv ↦ hG₁_max v (Finset.sdiff_subset hv)
      -- Helper: every `p`-dominion `D` of size `≤ pSelf` in `G` survives in `G₂`.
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
      -- Helper: any `p̄`-dominion `D` in `G` of size `≤ pOpp` satisfies `|D ∩ G₂| ≤ pOpp / 2`
      -- (and if `W₀ = ∅`, then `D ∩ G₁ = ∅`).
      have hOpp_after_line9 : ∀ D, game.IsDominion p.opponent G D → D.card ≤ pOpp →
          (W₀ = ∅ → Disjoint D G₂) ∧ (D ∩ G₂).card ≤ pOpp / 2 := by
        intro D hD hcard
        have hDG₁_dom : game.IsDominion p.opponent G₁ (D ∩ G₁) :=
          game.isDominion_inter_of_isClosed hG hD
            (by simpa [Player.opponent_opponent] using hG₁_cl)
        by_cases hDG₁_empty : D ∩ G₁ = ∅
        · have hdisjG₁ : Disjoint D G₁ := Finset.disjoint_iff_inter_eq_empty.mpr hDG₁_empty
          have hdisjG₂ : Disjoint D G₂ := hdisjG₁.mono_right Finset.sdiff_subset
          have hinterG₂ : D ∩ G₂ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisjG₂
          refine ⟨fun _ ↦ hdisjG₂, ?_⟩
          rw [hinterG₂, Finset.card_empty]
          exact Nat.zero_le _
        · have hDG₁_ne : (D ∩ G₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr hDG₁_empty
          have hDG₁_sub : game.IsSubgame (D ∩ G₁) := hDG₁_dom.isSubgame hG₁_sub
          have hDG₁_self : game.IsDominion p.opponent (D ∩ G₁) (D ∩ G₁) :=
            hDG₁_dom.isDominion_self hG₁_sub
          have hDG₁_max : ∀ v ∈ D ∩ G₁, game.priority v ≤ d' + 1 :=
            fun v hv ↦ hG₁_max v (Finset.mem_inter.mp hv).2
          have hd_not_opp : ¬ p.opponent.hasParity (d' + 1) := by
            rw [Player.hasParity_opponent_iff, not_not]
            exact hd_par
          -- Lemma 3 (`lem:no-h`): nonempty `p̄`-dominion `C ⊆ D ∩ G₁` avoiding priority `d' + 1`.
          obtain ⟨C, hC_sub, hC_ne, hC_dom_DG₁, hC_nod⟩ :=
            game.exists_subdominion_avoiding_priority hDG₁_sub hDG₁_self hDG₁_ne hDG₁_max hd_not_opp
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
          have hC_card_le : C.card ≤ pOpp :=
            (Finset.card_le_card (hC_sub.trans Finset.inter_subset_left)).trans hcard
          -- Since `subHalf H₁ = ∅`, `C` has size `> pOpp / 2`.
          have hC_gt : pOpp / 2 < C.card := by
            by_contra hle
            push Not at hle
            have hIH_half := (ih p.opponent H₁ (pOpp / 2) pSelf hH₁_sub hd_sub_par hH₁_max).2.1
            have hC_sub_empty : C ⊆ subHalf H₁ := hIH_half C hC_dom_H₁ hle
            rw [hsub_H₁_empty] at hC_sub_empty
            obtain ⟨c, hc⟩ := hC_ne
            exact Finset.notMem_empty c (hC_sub_empty hc)
          -- By IH at Line 9, `C ⊆ W₀`.
          have hC_sub_W₀ : C ⊆ W₀ := hW₀_opp C hC_dom_H₁ hC_card_le
          refine ⟨fun hW₀_empty ↦ ?_, ?_⟩
          · rw [hW₀_empty] at hC_sub_W₀
            obtain ⟨c, hc⟩ := hC_ne
            exact absurd (hC_sub_W₀ hc) (Finset.notMem_empty c)
          · have hC_disj_G₂ : Disjoint C G₂ := by
              rw [Finset.disjoint_left]
              intro v hvC hvG₂
              exact (Finset.mem_sdiff.mp hvG₂).2
                (game.subset_attractor (hW₀_le.trans hH₁_cl.subset) (hC_sub_W₀ hvC))
            have hC_disj_DG₂ : Disjoint C (D ∩ G₂) :=
              hC_disj_G₂.mono_right Finset.inter_subset_right
            have hunion_sub : C ∪ (D ∩ G₂) ⊆ D :=
              Finset.union_subset (hC_sub.trans Finset.inter_subset_left) Finset.inter_subset_left
            have hsum : C.card + (D ∩ G₂).card ≤ D.card := by
              rw [← Finset.card_union_of_disjoint hC_disj_DG₂]
              exact Finset.card_le_card hunion_sub
            omega
      -- Now split on `W₀ = ∅` (skipping vs executing the `while` loop).
      split_ifs with hW₀_empty
      · refine ⟨hG₂_cl_G, fun D hD hcard ↦ (hD_in_G₂ D hD hcard).subset,
          fun D hD hcard ↦ (hOpp_after_line9 D hD hcard).1 hW₀_empty⟩
      · obtain ⟨hG₃_cl_G₂, hH₂_eq, hsub_H₂_empty, hG₃_dom⟩ :=
          game.warsawRepeatLoop_spec (p := p) (d := d' + 1) (sub := subHalf) hG₂_sub hsub_le hG₂_max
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
        -- Assume for contradiction `(D ∩ G₃).Nonempty`.
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hDG₃_ne_empty
        have hDG₃_ne : (D ∩ G₃).Nonempty := Finset.nonempty_iff_ne_empty.mpr hDG₃_ne_empty
        have hDG₃_dom : game.IsDominion p.opponent G₃ (D ∩ G₃) :=
          game.isDominion_inter_of_isClosed hG hD
            (by simpa [Player.opponent_opponent] using hG₃_cl_G)
        have hDG₃_sub : game.IsSubgame (D ∩ G₃) := hDG₃_dom.isSubgame hG₃_sub
        have hDG₃_self : game.IsDominion p.opponent (D ∩ G₃) (D ∩ G₃) :=
          hDG₃_dom.isDominion_self hG₃_sub
        have hDG₃_max : ∀ v ∈ D ∩ G₃, game.priority v ≤ d' + 1 :=
          fun v hv ↦ hG₃_max v (Finset.mem_inter.mp hv).2
        have hd_not_opp : ¬ p.opponent.hasParity (d' + 1) := by
          rw [Player.hasParity_opponent_iff, not_not]
          exact hd_par
        obtain ⟨C', hC'_sub, hC'_ne, hC'_dom_DG₃, hC'_nod⟩ :=
          game.exists_subdominion_avoiding_priority hDG₃_sub hDG₃_self hDG₃_ne hDG₃_max hd_not_opp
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
        -- `C' ⊆ D ∩ G₃ ⊆ D ∩ G₂`, so `|C'| ≤ |D ∩ G₂| ≤ pOpp / 2`.
        have hC'_card : C'.card ≤ pOpp / 2 := by
          have hsubDG₂ : C' ⊆ D ∩ G₂ :=
            hC'_sub.trans (Finset.inter_subset_inter_left hG₃_cl_G₂.subset)
          exact (Finset.card_le_card hsubDG₂).trans (hOpp_after_line9 D hD hcard).2
        have hIH_half := (ih p.opponent H₂ (pOpp / 2) pSelf hH₂_sub hd_sub_par hH₂_max).2.1
        have hC'_sub_empty : C' ⊆ subHalf H₂ := hIH_half C' hC'_dom_H₂ hC'_card
        rw [hsub_H₂_empty] at hC'_sub_empty
        obtain ⟨c, hc⟩ := hC'_ne
        exact Finset.notMem_empty c (hC'_sub_empty hc)

/-- **Lemma 5** (`lem:cor-waw`, Even case, `main.tex:499-505`). -/
theorem solveWarsawEven_correct {G : Finset V} {d pE pO : ℕ}
    (hG : game.IsSubgame G) (hd_even : Even d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveWarsawEven G d pE pO
    (∀ D, game.IsDominion .even G D → D.card ≤ pE → D ⊆ W) ∧
    (∀ D, game.IsDominion .odd G D → D.card ≤ pO → Disjoint D W) :=
  (game.solveWarsaw_correct (p := .even) hG hd_even hd_max).2

/-- **Lemma 5** (`lem:cor-waw`, Odd case, `main.tex:506-510`). -/
theorem solveWarsawOdd_correct {G : Finset V} {d pO pE : ℕ}
    (hG : game.IsSubgame G) (hd_odd : Odd d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    let W := game.solveWarsawOdd G d pO pE
    (∀ D, game.IsDominion .odd G D → D.card ≤ pO → D ⊆ W) ∧
    (∀ D, game.IsDominion .even G D → D.card ≤ pE → Disjoint D W) :=
  (game.solveWarsaw_correct (p := .odd) hG hd_odd hd_max).2

/-- **Theorem 2** (Correctness part, `main.tex:492, 606`): calling Algorithm 2 with precision
parameters `pSelf = pOpp = |G|` computes the exact winning regions of both players in `G`. -/
theorem solveWarsaw_eq_winningRegion {p : Player} {G : Finset V} {d : ℕ}
    (hG : game.IsSubgame G) (hd_par : p.hasParity d) (hd_max : ∀ v ∈ G, game.priority v ≤ d) :
    game.solveWarsaw p G d G.card G.card = game.winningRegion p G ∧
    G \ game.solveWarsaw p G d G.card G.card = game.winningRegion p.opponent G := by
  obtain ⟨hcl, hself, hopp⟩ :=
    game.solveWarsaw_correct (pSelf := G.card) (pOpp := G.card) hG hd_par hd_max
  exact game.eq_winningRegion_of_dominion_bounds hG hcl.subset
    (fun D hD ↦ hself D hD (Finset.card_le_card hD.subset))
    (fun D hD ↦ hopp D hD (Finset.card_le_card hD.subset))

/-! ### Combinatorial Call Count, Worklist Time, Depth, and Differential-Stack Space -/

/-- Number of iterations executed by `warsawRepeatLoop`. -/
def warsawRepeatIters (p : Player) (d : ℕ) (sub : Finset V → Finset V) (G : Finset V) : ℕ :=
  let Nd := G.filter (fun v ↦ game.priority v = d)
  let H := G \ game.attractor p Nd G
  let W := sub H ∩ H
  if W = ∅ then 1
  else
    let G' := G \ game.attractor p.opponent W G
    1 + warsawRepeatIters p d sub G'
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset (by assumption)

/-- Total recursive calls aggregated across all iterations of `warsawRepeatLoop`. -/
def warsawRepeatCalls (p : Player) (d : ℕ) (sub : Finset V → Finset V)
    (subCalls : Finset V → ℕ) (G : Finset V) : ℕ :=
  let Nd := G.filter (fun v ↦ game.priority v = d)
  let H := G \ game.attractor p Nd G
  let W := sub H ∩ H
  if W = ∅ then subCalls H
  else
    let G' := G \ game.attractor p.opponent W G
    subCalls H + warsawRepeatCalls p d sub subCalls G'
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset (by assumption)

/-- Total worklist-based primitive steps aggregated across all iterations of `warsawRepeatLoop`. -/
noncomputable def warsawRepeatTime [Fintype V] (p : Player) (d : ℕ) (sub : Finset V → Finset V)
    (subTime : Finset V → ℕ) (G : Finset V) : ℕ :=
  let Nd := G.filter (fun v ↦ game.priority v = d)
  let H := G \ game.attractor p Nd G
  let W := sub H ∩ H
  let stepCost := 1 + G.card + game.worklistAttractorSteps p Nd G +
    game.worklistAttractorSteps p.opponent W G + subTime H
  if W = ∅ then stepCost
  else
    let G' := G \ game.attractor p.opponent W G
    stepCost + warsawRepeatTime p d sub subTime G'
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset (by assumption)

/-- Maximum child recursion depth across all iterations of `warsawRepeatLoop`. -/
def warsawRepeatDepth (p : Player) (d : ℕ) (sub : Finset V → Finset V)
    (subDepth : Finset V → ℕ) (G : Finset V) : ℕ :=
  let Nd := G.filter (fun v ↦ game.priority v = d)
  let H := G \ game.attractor p Nd G
  let W := sub H ∩ H
  if W = ∅ then subDepth H
  else
    let G' := G \ game.attractor p.opponent W G
    max (subDepth H) (warsawRepeatDepth p d sub subDepth G')
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset (by assumption)

/-- Peak saved differential-stack vertices across all iterations of `warsawRepeatLoop`. -/
def warsawRepeatSaved (p : Player) (d : ℕ) (sub : Finset V → Finset V)
    (subSaved : Finset V → ℕ) (G : Finset V) : ℕ :=
  let Nd := G.filter (fun v ↦ game.priority v = d)
  let A := game.attractor p Nd G
  let H := G \ A
  let W := sub H ∩ H
  let cur := A.card + subSaved H
  if W = ∅ then cur
  else
    let G' := G \ game.attractor p.opponent W G
    max cur (warsawRepeatSaved p d sub subSaved G')
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset (by assumption)

/-- Exact number of recursive calls to `solveWarsaw` (`R(d, ℓ)` in `main.tex:566-586`). -/
def callsWarsaw (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | d' + 1 =>
    if G = ∅ ∨ pSelf ≤ 1 then 1
    else
      let subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      let callsHalf : Finset V → ℕ :=
        fun H ↦ callsWarsaw p.opponent H d' (pOpp / 2) pSelf
      let res := game.warsawRepeatLoop p (d' + 1) subHalf G
      let G₁ := res.1
      let H₁ := res.2
      let W₀ := game.solveWarsaw p.opponent H₁ d' pOpp pSelf ∩ H₁
      let G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      let cRep := game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G
      let cFull := callsWarsaw p.opponent H₁ d' pOpp pSelf
      let cWhile :=
        if W₀ = ∅ then 0
        else game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G₂
      1 + cRep + cFull + cWhile

/-- Exact worklist-based primitive operation count for Algorithm 2 (`main.tex:601-602`). -/
noncomputable def timeWarsaw [Fintype V] (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | d' + 1 =>
    if G = ∅ ∨ pSelf ≤ 1 then 1
    else
      let subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      let timeHalf : Finset V → ℕ :=
        fun H ↦ timeWarsaw p.opponent H d' (pOpp / 2) pSelf
      let res := game.warsawRepeatLoop p (d' + 1) subHalf G
      let G₁ := res.1
      let H₁ := res.2
      let W₀ := game.solveWarsaw p.opponent H₁ d' pOpp pSelf ∩ H₁
      let G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      let tRep := game.warsawRepeatTime p (d' + 1) subHalf timeHalf G
      let tFull := game.worklistAttractorSteps p.opponent W₀ G₁ +
        timeWarsaw p.opponent H₁ d' pOpp pSelf
      let tWhile :=
        if W₀ = ∅ then 0
        else game.warsawRepeatTime p (d' + 1) subHalf timeHalf G₂
      1 + tRep + tFull + tWhile

/-- Exact recursion depth of Algorithm 2. -/
def depthWarsaw (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  match d with
  | 0 => 0
  | d' + 1 =>
    if G = ∅ ∨ pSelf ≤ 1 then 0
    else
      let subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      let depthHalf : Finset V → ℕ :=
        fun H ↦ depthWarsaw p.opponent H d' (pOpp / 2) pSelf
      let res := game.warsawRepeatLoop p (d' + 1) subHalf G
      let G₁ := res.1
      let H₁ := res.2
      let W₀ := game.solveWarsaw p.opponent H₁ d' pOpp pSelf ∩ H₁
      let G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      let dRep := game.warsawRepeatDepth p (d' + 1) subHalf depthHalf G
      let dFull := depthWarsaw p.opponent H₁ d' pOpp pSelf
      let dWhile :=
        if W₀ = ∅ then 0
        else game.warsawRepeatDepth p (d' + 1) subHalf depthHalf G₂
      1 + max dRep (max dFull dWhile)

/-- Peak total number of vertex entries simultaneously saved on the differential undo-stack
during Algorithm 2: before each call on `H = G \ Attr_p(N_d, G)`, only `Attr_p(N_d, G)` is
saved on the stack and restored upon return. -/
def savedVerticesWarsaw (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  match d with
  | 0 => 0
  | d' + 1 =>
    if G = ∅ ∨ pSelf ≤ 1 then 0
    else
      let subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      let savedHalf : Finset V → ℕ :=
        fun H ↦ savedVerticesWarsaw p.opponent H d' (pOpp / 2) pSelf
      let res := game.warsawRepeatLoop p (d' + 1) subHalf G
      let G₁ := res.1
      let H₁ := res.2
      let A₁ := game.attractor p (G₁.filter (fun v ↦ game.priority v = d' + 1)) G₁
      let W₀ := game.solveWarsaw p.opponent H₁ d' pOpp pSelf ∩ H₁
      let G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      let sRep := game.warsawRepeatSaved p (d' + 1) subHalf savedHalf G
      let sFull := A₁.card + savedVerticesWarsaw p.opponent H₁ d' pOpp pSelf
      let sWhile :=
        if W₀ = ∅ then 0
        else game.warsawRepeatSaved p (d' + 1) subHalf savedHalf G₂
      max sRep (max sFull sWhile)

/-- Unfolding equation for one iteration of `warsawRepeatDepth`. -/
theorem warsawRepeatDepth_eq (p : Player) (d : ℕ) (sub : Finset V → Finset V)
    (subDepth : Finset V → ℕ) (G : Finset V) :
    game.warsawRepeatDepth p d sub subDepth G =
      let Nd := G.filter (fun v ↦ game.priority v = d)
      let H := G \ game.attractor p Nd G
      let W := sub H ∩ H
      if W = ∅ then subDepth H
      else max (subDepth H)
        (game.warsawRepeatDepth p d sub subDepth (G \ game.attractor p.opponent W G)) := by
  conv_lhs => rw [warsawRepeatDepth]

/-- Recursive step equation for `depthWarsaw`. -/
theorem depthWarsaw_step {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : G ≠ ∅) (hd : d ≠ 0) (hp : 1 < pSelf) :
    game.depthWarsaw p G d pSelf pOpp =
      let subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H (d - 1) (pOpp / 2) pSelf
      let depthHalf : Finset V → ℕ :=
        fun H ↦ game.depthWarsaw p.opponent H (d - 1) (pOpp / 2) pSelf
      let res := game.warsawRepeatLoop p d subHalf G
      let G₁ := res.1
      let H₁ := res.2
      let W₀ := game.solveWarsaw p.opponent H₁ (d - 1) pOpp pSelf
      let G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      let dRep := game.warsawRepeatDepth p d subHalf depthHalf G
      let dFull := game.depthWarsaw p.opponent H₁ (d - 1) pOpp pSelf
      let dWhile :=
        if W₀ = ∅ then 0
        else game.warsawRepeatDepth p d subHalf depthHalf G₂
      1 + max dRep (max dFull dWhile) := by
  cases d with
  | zero => exact absurd rfl hd
  | succ d' =>
    have hnot : ¬ (G = ∅ ∨ pSelf ≤ 1) := by
      simp only [not_or, not_le]
      exact ⟨hG, hp⟩
    rw [depthWarsaw]
    simp only [hnot, ite_false, Nat.add_sub_cancel]
    set subHalf : Finset V → Finset V :=
      fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
    set res := game.warsawRepeatLoop p (d' + 1) subHalf G
    have hinter : game.solveWarsaw p.opponent res.2 d' pOpp pSelf ∩ res.2 =
        game.solveWarsaw p.opponent res.2 d' pOpp pSelf :=
      Finset.inter_eq_left.mpr (game.solveWarsaw_subset p.opponent res.2 d' pOpp pSelf)
    rw [hinter]

/-- Base-case equation for `callsWarsaw`. -/
theorem callsWarsaw_base {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (h : G = ∅ ∨ d = 0 ∨ pSelf ≤ 1) :
    game.callsWarsaw p G d pSelf pOpp = 1 := by
  cases d with
  | zero => rfl
  | succ d' =>
    have h' : G = ∅ ∨ pSelf ≤ 1 := by
      rcases h with rfl | hd | hp
      · exact Or.inl rfl
      · exact absurd hd (Nat.succ_ne_zero d')
      · exact Or.inr hp
    rw [callsWarsaw]
    simp only [h', ite_true]

/-- Subgame potential `pot G := if G = ∅ then 1 else G.card`: because valid subgames never have
cardinality `1`, every strict subgame drop decreases `pot` by at least `1`. -/
private def subgamePot (G : Finset V) : ℕ :=
  if G = ∅ then 1 else G.card

private lemma one_le_subgamePot (G : Finset V) : 1 ≤ subgamePot G := by
  unfold subgamePot
  split_ifs with h
  · exact le_rfl
  · exact Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h)

omit [DecidableRel game.graph.Adj] in
private lemma subgamePot_lt_of_ssubset {G G' : Finset V}
    (hG : game.IsSubgame G) (hss : G' ⊂ G) :
    subgamePot G' + 1 ≤ subgamePot G := by
  have hGne : G ≠ ∅ := by
    intro h0
    subst h0
    exact Finset.not_ssubset_empty G' hss
  have hGcard : 2 ≤ G.card :=
    game.two_le_card_of_isSubgame_nonempty hG (Finset.nonempty_iff_ne_empty.mpr hGne)
  unfold subgamePot
  simp only [hGne, ite_false]
  split_ifs with hG'0
  · omega
  · have hlt := Finset.card_lt_card hss
    omega

/-- Potential bound on `warsawRepeatIters`: `iters + pot G_end ≤ pot G + 1`. -/
private lemma warsawRepeatIters_add_pot_le {p : Player} {d : ℕ} {sub : Finset V → Finset V}
    {G : Finset V} (hG : game.IsSubgame G) :
    game.warsawRepeatIters p d sub G + subgamePot (game.warsawRepeatLoop p d sub G).1 ≤
      subgamePot G + 1 := by
  conv_lhs => rw [warsawRepeatIters, warsawRepeatLoop]
  dsimp only
  split_ifs with hW
  · dsimp only
    omega
  · set Nd := G.filter (fun v ↦ game.priority v = d)
    set H := G \ game.attractor p Nd G
    set W := sub H ∩ H
    set G' := G \ game.attractor p.opponent W G
    have hG'_sub : game.IsSubgame G' := game.isSubgame_sdiff_attractor hG
    have hG'_ss : G' ⊂ G := by
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hW
      have hvA : v ∈ game.attractor p.opponent W G :=
        game.subset_attractor (Finset.inter_subset_right.trans Finset.sdiff_subset) hv
      exact Finset.sdiff_ssubset (game.attractor_subset p.opponent W G) ⟨v, hvA⟩
    have hpot := game.subgamePot_lt_of_ssubset hG hG'_ss
    have ih := warsawRepeatIters_add_pot_le (p := p) (d := d) (sub := sub) hG'_sub
    omega
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset hW

/-- If every child call on a valid subgame `H ⊆ G` makes at most `B` calls, then
`warsawRepeatCalls` makes at most `warsawRepeatIters * B` calls. -/
private lemma warsawRepeatCalls_le {p : Player} {d : ℕ} {sub : Finset V → Finset V}
    {subCalls : Finset V → ℕ} {G : Finset V} {B : ℕ}
    (hG : game.IsSubgame G) (hB : ∀ H, game.IsSubgame H → H ⊆ G → subCalls H ≤ B) :
    game.warsawRepeatCalls p d sub subCalls G ≤
      game.warsawRepeatIters p d sub G * B := by
  rw [warsawRepeatCalls, warsawRepeatIters]
  dsimp only
  set Nd := G.filter (fun v ↦ game.priority v = d)
  set H := G \ game.attractor p Nd G
  have hH_sub : game.IsSubgame H := game.isSubgame_sdiff_attractor hG
  have hH_le : subCalls H ≤ B := hB H hH_sub Finset.sdiff_subset
  split_ifs with hW
  · simp only [one_mul]
    exact hH_le
  · set G' := G \ game.attractor p.opponent (sub H ∩ H) G
    have hG'_sub : game.IsSubgame G' := game.isSubgame_sdiff_attractor hG
    have ih := warsawRepeatCalls_le (p := p) (d := d) (sub := sub) (subCalls := subCalls)
      (B := B) hG'_sub (fun H' hH' hH'G' ↦ hB H' hH' (hH'G'.trans Finset.sdiff_subset))
    rw [Nat.add_mul, one_mul]
    omega
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset hW

/-- Combinatorial call-count bound for Algorithm 2 (`main.tex:570-586`):
`callsWarsaw p G d pSelf pOpp ≤ 2 * n^ℓ * choose(d + ℓ, ℓ) - 1`, where
`ℓ = ⌊log₂ pSelf⌋ + ⌊log₂ pOpp⌋` and `n ≥ max(1, |G|)`. -/
theorem callsWarsaw_le_choose {p : Player} {G : Finset V} {d pSelf pOpp n : ℕ}
    (hG : game.IsSubgame G) (hGn : G.card ≤ n) (hn : 1 ≤ n)
    (hpS : 1 ≤ pSelf) (hpO : 1 ≤ pOpp) :
    let ℓ := Nat.log 2 pSelf + Nat.log 2 pOpp
    game.callsWarsaw p G d pSelf pOpp ≤ 2 * n ^ ℓ * (d + ℓ).choose ℓ - 1 := by
  suffices hmain : ∀ d : ℕ, ∀ (p : Player) (G : Finset V) (pSelf pOpp : ℕ),
      game.IsSubgame G → G.card ≤ n → 1 ≤ pSelf → 1 ≤ pOpp →
      let ℓ := Nat.log 2 pSelf + Nat.log 2 pOpp
      game.callsWarsaw p G d pSelf pOpp ≤ 2 * n ^ ℓ * (d + ℓ).choose ℓ - 1 by
    exact hmain d p G pSelf pOpp hG hGn hpS hpO
  intro d
  induction d with
  | zero =>
    intro p G pSelf pOpp _ _ _ _
    dsimp only
    rw [game.callsWarsaw_base (Or.inr (Or.inl rfl))]
    set ℓ := Nat.log 2 pSelf + Nat.log 2 pOpp
    have hpow : 1 ≤ n ^ ℓ := Nat.one_le_pow ℓ n (by omega)
    have hch : 1 ≤ (0 + ℓ).choose ℓ := Nat.choose_pos (Nat.le_add_left ℓ 0)
    have hprod : 2 ≤ 2 * n ^ ℓ * (0 + ℓ).choose ℓ := by nlinarith
    omega
  | succ d' ih =>
    intro p G pSelf pOpp hG hGn hpS hpO
    dsimp only
    set ℓ := Nat.log 2 pSelf + Nat.log 2 pOpp
    by_cases hbase : G = ∅ ∨ pSelf ≤ 1
    · have hbase' : G = ∅ ∨ d' + 1 = 0 ∨ pSelf ≤ 1 := by
        rcases hbase with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      rw [game.callsWarsaw_base hbase']
      have hpow : 1 ≤ n ^ ℓ := Nat.one_le_pow ℓ n (by omega)
      have hch : 1 ≤ (d' + 1 + ℓ).choose ℓ := Nat.choose_pos (Nat.le_add_left ℓ (d' + 1))
      have hprod : 2 ≤ 2 * n ^ ℓ * (d' + 1 + ℓ).choose ℓ := by nlinarith
      omega
    · have hnot : ¬ (G = ∅ ∨ pSelf ≤ 1) := hbase
      push Not at hbase
      obtain ⟨hGne, hpS2⟩ := hbase
      conv_lhs => rw [callsWarsaw]
      simp only [hnot, ite_false]
      set subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      set callsHalf : Finset V → ℕ :=
        fun H ↦ game.callsWarsaw p.opponent H d' (pOpp / 2) pSelf
      set res := game.warsawRepeatLoop p (d' + 1) subHalf G
      set G₁ := res.1
      set H₁ := res.2
      set W₀ := game.solveWarsaw p.opponent H₁ d' pOpp pSelf ∩ H₁
      set G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      have hlogS_pos : 1 ≤ Nat.log 2 pSelf :=
        Nat.le_log_of_pow_le (by omega) (show 2 ^ 1 ≤ pSelf by omega)
      have hℓ_pos : 1 ≤ ℓ := by omega
      -- Subcase split on `pOpp = 1` vs `pOpp ≥ 2`.
      by_cases hpO1 : pOpp ≤ 1
      · -- Both `subHalf` and `W₀` hit base case `pSelf' ≤ 1` immediately, so total calls = 3.
        have hsub_empty : ∀ H, subHalf H = ∅ := fun H ↦
          game.solveWarsaw_base (Or.inr (Or.inr (by omega)))
        have hcalls_one : ∀ H, callsHalf H = 1 := fun H ↦
          game.callsWarsaw_base (Or.inr (Or.inr (by omega)))
        have hW₀_empty : W₀ = ∅ := by
          change game.solveWarsaw p.opponent H₁ d' pOpp pSelf ∩ H₁ = ∅
          rw [game.solveWarsaw_base (Or.inr (Or.inr hpO1)), Finset.empty_inter]
        have hcRep : game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G = 1 := by
          rw [warsawRepeatCalls]
          dsimp only
          simp only [hsub_empty, Finset.empty_inter, ite_true, hcalls_one]
        have hcFull : game.callsWarsaw p.opponent H₁ d' pOpp pSelf = 1 :=
          game.callsWarsaw_base (Or.inr (Or.inr hpO1))
        simp only [hW₀_empty, ite_true]
        rw [hcRep, hcFull]
        have hpow : 1 ≤ n ^ ℓ := Nat.one_le_pow ℓ n (by omega)
        have hch : 2 ≤ (d' + 1 + ℓ).choose ℓ := by
          have h1 : (1 + ℓ).choose ℓ = ℓ + 1 := by
            rw [Nat.add_comm, Nat.choose_succ_self_right]
          have h2 : (1 + ℓ).choose ℓ ≤ (d' + 1 + ℓ).choose ℓ := Nat.choose_le_choose ℓ (by omega)
          omega
        have hprod : 4 ≤ 2 * n ^ ℓ * (d' + 1 + ℓ).choose ℓ := by nlinarith
        omega
      · -- General case `pOpp ≥ 2`: apply IH with `ℓ - 1` and `ℓ`.
        have hpO_half_pos : 1 ≤ pOpp / 2 := by omega
        have hlogO_pos : 1 ≤ Nat.log 2 pOpp :=
          Nat.le_log_of_pow_le (by omega) (show 2 ^ 1 ≤ pOpp by omega)
        have hlogO_half : Nat.log 2 (pOpp / 2) = Nat.log 2 pOpp - 1 := Nat.log_div_base 2 pOpp
        have hℓ_half : Nat.log 2 (pOpp / 2) + Nat.log 2 pSelf = ℓ - 1 := by omega
        have hℓ_swap : Nat.log 2 pOpp + Nat.log 2 pSelf = ℓ := Nat.add_comm _ _
        set B := 2 * n ^ (ℓ - 1) * (d' + (ℓ - 1)).choose (ℓ - 1) - 1
        have hcallsHalf_le : ∀ H, game.IsSubgame H → H ⊆ G → callsHalf H ≤ B := by
          intro H hH hHG
          have h := ih p.opponent H (pOpp / 2) pSelf hH
            ((Finset.card_le_card hHG).trans hGn) hpO_half_pos hpS
          dsimp only at h
          rwa [hℓ_half] at h
        have hcRep_le : game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G ≤
            game.warsawRepeatIters p (d' + 1) subHalf G * B :=
          game.warsawRepeatCalls_le hG hcallsHalf_le
        have hG₁_cl : game.IsClosed p G G₁ :=
          game.warsawRepeatLoop_isClosed hG
        have hG₁_sub : game.IsSubgame G₁ := hG₁_cl.isSubgame hG
        have hG₁_subG : G₁ ⊆ G := hG₁_cl.subset
        have hH₁_eq :
            H₁ = G₁ \ game.attractor p (G₁.filter (fun v ↦ game.priority v = d' + 1)) G₁ :=
          game.warsawRepeatLoop_snd_eq p (d' + 1) subHalf G
        have hH₁_sub : game.IsSubgame H₁ := by
          rw [hH₁_eq]
          exact game.isSubgame_sdiff_attractor hG₁_sub
        have hH₁_subG : H₁ ⊆ G := by
          rw [hH₁_eq]
          exact Finset.sdiff_subset.trans hG₁_subG
        have hcFull_le : game.callsWarsaw p.opponent H₁ d' pOpp pSelf ≤
            2 * n ^ ℓ * (d' + ℓ).choose ℓ - 1 := by
          have h := ih p.opponent H₁ pOpp pSelf hH₁_sub
            ((Finset.card_le_card hH₁_subG).trans hGn) hpO hpS
          dsimp only at h
          rwa [hℓ_swap] at h
        have hpotG : subgamePot G = G.card := by
          unfold subgamePot
          simp only [hGne.ne_empty, ite_false]
        have hrep_pot := game.warsawRepeatIters_add_pot_le (p := p) (d := d' + 1)
          (sub := subHalf) hG
        change game.warsawRepeatIters p (d' + 1) subHalf G + subgamePot G₁ ≤
          subgamePot G + 1 at hrep_pot
        have hrep_while_le : game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G +
            (if W₀ = ∅ then 0 else game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G₂) ≤
            n * B := by
          split_ifs with hW₀
          · have h1 : 1 ≤ subgamePot G₁ := one_le_subgamePot G₁
            have hk_le : game.warsawRepeatIters p (d' + 1) subHalf G ≤ n := by omega
            exact hcRep_le.trans (Nat.mul_le_mul_right B hk_le)
          · have hG₂_sub : game.IsSubgame G₂ := game.isSubgame_sdiff_attractor hG₁_sub
            have hG₂_subG : G₂ ⊆ G := Finset.sdiff_subset.trans hG₁_subG
            have hcWhile_le : game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G₂ ≤
                game.warsawRepeatIters p (d' + 1) subHalf G₂ * B :=
              game.warsawRepeatCalls_le hG₂_sub
                (fun H hH hHG₂ ↦ hcallsHalf_le H hH (hHG₂.trans hG₂_subG))
            have hG₂_ss : G₂ ⊂ G₁ := by
              obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hW₀
              have hW₀_subG₁ : W₀ ⊆ G₁ := by
                have h1 : W₀ ⊆ H₁ := Finset.inter_subset_right
                rw [hH₁_eq] at h1
                exact h1.trans Finset.sdiff_subset
              have hvA : v ∈ game.attractor p.opponent W₀ G₁ :=
                game.subset_attractor hW₀_subG₁ hv
              exact Finset.sdiff_ssubset (game.attractor_subset p.opponent W₀ G₁) ⟨v, hvA⟩
            have hpot_drop := game.subgamePot_lt_of_ssubset hG₁_sub hG₂_ss
            have hwhile_pot := game.warsawRepeatIters_add_pot_le (p := p) (d := d' + 1)
              (sub := subHalf) hG₂_sub
            have h1 : 1 ≤ subgamePot (game.warsawRepeatLoop p (d' + 1) subHalf G₂).1 :=
              one_le_subgamePot _
            have hsum_iters : game.warsawRepeatIters p (d' + 1) subHalf G +
                game.warsawRepeatIters p (d' + 1) subHalf G₂ ≤ n := by omega
            calc
              game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G +
                  game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G₂
                ≤ game.warsawRepeatIters p (d' + 1) subHalf G * B +
                    game.warsawRepeatIters p (d' + 1) subHalf G₂ * B :=
                  Nat.add_le_add hcRep_le hcWhile_le
              _ = (game.warsawRepeatIters p (d' + 1) subHalf G +
                    game.warsawRepeatIters p (d' + 1) subHalf G₂) * B := (Nat.add_mul _ _ _).symm
              _ ≤ n * B := Nat.mul_le_mul_right B hsum_iters
        -- Combine `1 + n * B + cFull` via Pascal's identity (`main.tex:584-586`).
        have hposB : 1 ≤ 2 * n ^ (ℓ - 1) * (d' + (ℓ - 1)).choose (ℓ - 1) := by
          have := Nat.one_le_pow (ℓ - 1) n (by omega)
          have := Nat.choose_pos (Nat.le_add_left (ℓ - 1) d')
          nlinarith
        have hposF : 1 ≤ 2 * n ^ ℓ * (d' + ℓ).choose ℓ := by
          have := Nat.one_le_pow ℓ n (by omega)
          have := Nat.choose_pos (Nat.le_add_left ℓ d')
          nlinarith
        have hnpow : n * (2 * n ^ (ℓ - 1) * (d' + (ℓ - 1)).choose (ℓ - 1)) =
            2 * n ^ ℓ * (d' + (ℓ - 1)).choose (ℓ - 1) := by
          have h1 : n * n ^ (ℓ - 1) = n ^ ℓ := by
            have hℓ' : ℓ = (ℓ - 1) + 1 := by omega
            conv_rhs => rw [hℓ', pow_succ']
          calc
            n * (2 * n ^ (ℓ - 1) * (d' + (ℓ - 1)).choose (ℓ - 1))
              = 2 * (n * n ^ (ℓ - 1)) * (d' + (ℓ - 1)).choose (ℓ - 1) := by ring
            _ = 2 * n ^ ℓ * (d' + (ℓ - 1)).choose (ℓ - 1) := by rw [h1]
        have hnB : n * B + n = 2 * n ^ ℓ * (d' + (ℓ - 1)).choose (ℓ - 1) := by
          have hB1 : B + 1 = 2 * n ^ (ℓ - 1) * (d' + (ℓ - 1)).choose (ℓ - 1) := by omega
          calc
            n * B + n = n * (B + 1) := by ring
            _ = n * (2 * n ^ (ℓ - 1) * (d' + (ℓ - 1)).choose (ℓ - 1)) := by rw [hB1]
            _ = 2 * n ^ ℓ * (d' + (ℓ - 1)).choose (ℓ - 1) := hnpow
        have hch_mono : (d' + (ℓ - 1)).choose (ℓ - 1) ≤ (d' + ℓ).choose (ℓ - 1) :=
          Nat.choose_le_choose (ℓ - 1) (by omega)
        have hbinom : (d' + ℓ).choose (ℓ - 1) + (d' + ℓ).choose ℓ = (d' + 1 + ℓ).choose ℓ := by
          have h1 : d' + 1 + ℓ = (d' + ℓ) + 1 := by omega
          have h2 : ℓ = (ℓ - 1) + 1 := by omega
          rw [h1]
          conv_rhs => rw [h2]
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← h2]
        have hle_sum :
            2 * n ^ ℓ * (d' + (ℓ - 1)).choose (ℓ - 1) + 2 * n ^ ℓ * (d' + ℓ).choose ℓ ≤
              2 * n ^ ℓ * (d' + 1 + ℓ).choose ℓ := by
          calc
            2 * n ^ ℓ * (d' + (ℓ - 1)).choose (ℓ - 1) + 2 * n ^ ℓ * (d' + ℓ).choose ℓ
              ≤ 2 * n ^ ℓ * (d' + ℓ).choose (ℓ - 1) + 2 * n ^ ℓ * (d' + ℓ).choose ℓ := by
                gcongr
            _ = 2 * n ^ ℓ * ((d' + ℓ).choose (ℓ - 1) + (d' + ℓ).choose ℓ) := by ring
            _ = 2 * n ^ ℓ * (d' + 1 + ℓ).choose ℓ := by rw [hbinom]
        omega

private lemma warsawRepeatTime_le [Fintype V] {p : Player} {d : ℕ} {sub : Finset V → Finset V}
    {subTime subCalls : Finset V → ℕ} {G : Finset V}
    (hG : game.IsSubgame G)
    (hsub : ∀ H, game.IsSubgame H →
      subTime H + (9 * game.edgeCount + 1) ≤ (9 * game.edgeCount + 2) * subCalls H) :
    game.warsawRepeatTime p d sub subTime G ≤
      (9 * game.edgeCount + 2) * game.warsawRepeatCalls p d sub subCalls G := by
  rw [warsawRepeatTime, warsawRepeatCalls]
  dsimp only
  set Nd := G.filter (fun v ↦ game.priority v = d)
  set H := G \ game.attractor p Nd G
  set W := sub H ∩ H
  have hH_sub : game.IsSubgame H := game.isSubgame_sdiff_attractor hG
  have ha1 := game.worklistAttractorSteps_le (p := p) (S := Nd) hG
  have ha2 := game.worklistAttractorSteps_le (p := p.opponent) (S := W) hG
  have hcard : G.card ≤ game.edgeCount := (Finset.card_le_univ G).trans game.card_le_edgeCount
  have hcur : 1 + G.card + game.worklistAttractorSteps p Nd G +
      game.worklistAttractorSteps p.opponent W G + subTime H ≤
      (9 * game.edgeCount + 2) * subCalls H := by
    have hs := hsub H hH_sub
    omega
  split_ifs with hW
  · exact hcur
  · set G' := G \ game.attractor p.opponent W G
    have hG'_sub : game.IsSubgame G' := game.isSubgame_sdiff_attractor hG
    have ih := warsawRepeatTime_le (p := p) (d := d) (sub := sub)
      (subTime := subTime) (subCalls := subCalls) hG'_sub hsub
    rw [Nat.mul_add]
    omega
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset hW

/-- Total worklist-based running time of Algorithm 2 satisfies
`timeWarsaw + (9 * m + 1) ≤ (9 * m + 2) * callsWarsaw` (`main.tex:601-602`), associating
each call with its preceding and following linear-time attractor computations. -/
theorem timeWarsaw_add_le [Fintype V] {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) :
    game.timeWarsaw p G d pSelf pOpp + (9 * game.edgeCount + 1) ≤
      (9 * game.edgeCount + 2) * game.callsWarsaw p G d pSelf pOpp := by
  suffices hmain : ∀ d : ℕ, ∀ (p : Player) (G : Finset V) (pSelf pOpp : ℕ),
      game.IsSubgame G →
      game.timeWarsaw p G d pSelf pOpp + (9 * game.edgeCount + 1) ≤
        (9 * game.edgeCount + 2) * game.callsWarsaw p G d pSelf pOpp by
    exact hmain d p G pSelf pOpp hG
  intro d
  induction d with
  | zero =>
    intro p G pSelf pOpp _
    rw [timeWarsaw, callsWarsaw]
    omega
  | succ d' ih =>
    intro p G pSelf pOpp hG
    by_cases hbase : G = ∅ ∨ pSelf ≤ 1
    · rw [timeWarsaw, callsWarsaw]
      simp only [hbase, ite_true]
      omega
    · rw [timeWarsaw, callsWarsaw]
      simp only [hbase, ite_false]
      set subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      set timeHalf : Finset V → ℕ :=
        fun H ↦ game.timeWarsaw p.opponent H d' (pOpp / 2) pSelf
      set callsHalf : Finset V → ℕ :=
        fun H ↦ game.callsWarsaw p.opponent H d' (pOpp / 2) pSelf
      set res := game.warsawRepeatLoop p (d' + 1) subHalf G
      set G₁ := res.1
      set H₁ := res.2
      set W₀ := game.solveWarsaw p.opponent H₁ d' pOpp pSelf ∩ H₁
      set G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      have hG₁_cl : game.IsClosed p G G₁ :=
        game.warsawRepeatLoop_isClosed hG
      have hG₁_sub : game.IsSubgame G₁ := hG₁_cl.isSubgame hG
      have hH₁_eq : H₁ = G₁ \ game.attractor p (G₁.filter (fun v ↦ game.priority v = d' + 1)) G₁ :=
        game.warsawRepeatLoop_snd_eq p (d' + 1) subHalf G
      have hH₁_sub : game.IsSubgame H₁ := by
        rw [hH₁_eq]
        exact game.isSubgame_sdiff_attractor hG₁_sub
      have hG₂_sub : game.IsSubgame G₂ := game.isSubgame_sdiff_attractor hG₁_sub
      have htRep : game.warsawRepeatTime p (d' + 1) subHalf timeHalf G ≤
          (9 * game.edgeCount + 2) * game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G :=
        game.warsawRepeatTime_le hG (fun H hH ↦ ih p.opponent H (pOpp / 2) pSelf hH)
      have haW₀ := game.worklistAttractorSteps_le (p := p.opponent) (S := W₀) hG₁_sub
      have htFull_ih := ih p.opponent H₁ pOpp pSelf hH₁_sub
      have htFull : game.worklistAttractorSteps p.opponent W₀ G₁ +
          game.timeWarsaw p.opponent H₁ d' pOpp pSelf ≤
          (9 * game.edgeCount + 2) * game.callsWarsaw p.opponent H₁ d' pOpp pSelf := by
        omega
      have htWhile : (if W₀ = ∅ then 0
            else game.warsawRepeatTime p (d' + 1) subHalf timeHalf G₂) ≤
          (9 * game.edgeCount + 2) * (if W₀ = ∅ then 0
            else game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G₂) := by
        split_ifs
        · omega
        · exact game.warsawRepeatTime_le hG₂_sub (fun H hH ↦ ih p.opponent H (pOpp / 2) pSelf hH)
      have hmul : (9 * game.edgeCount + 2) *
          (1 + game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G +
            game.callsWarsaw p.opponent H₁ d' pOpp pSelf +
            if W₀ = ∅ then 0
            else game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G₂) =
          (9 * game.edgeCount + 2) +
          (9 * game.edgeCount + 2) * game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G +
          (9 * game.edgeCount + 2) * game.callsWarsaw p.opponent H₁ d' pOpp pSelf +
          (9 * game.edgeCount + 2) * (if W₀ = ∅ then 0
            else game.warsawRepeatCalls p (d' + 1) subHalf callsHalf G₂) := by
        ring
      rw [hmul]
      omega

/-- Corollary: `timeWarsaw ≤ (9 * m + 2) * callsWarsaw`. -/
theorem timeWarsaw_le [Fintype V] {p : Player} {G : Finset V} {d pSelf pOpp : ℕ}
    (hG : game.IsSubgame G) :
    game.timeWarsaw p G d pSelf pOpp ≤
      (9 * game.edgeCount + 2) * game.callsWarsaw p G d pSelf pOpp := by
  have h := game.timeWarsaw_add_le (p := p) (d := d) (pSelf := pSelf) (pOpp := pOpp) hG
  omega

private lemma warsawRepeatDepth_le {p : Player} {d : ℕ} {sub : Finset V → Finset V}
    {subDepth : Finset V → ℕ} {G : Finset V} {B : ℕ}
    (hB : ∀ H, subDepth H ≤ B) :
    game.warsawRepeatDepth p d sub subDepth G ≤ B := by
  rw [warsawRepeatDepth]
  dsimp only
  split_ifs with hW
  · exact hB _
  · exact max_le (hB _) (warsawRepeatDepth_le hB)
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset hW

/-- Exact recursion depth bound for Algorithm 2: `depthWarsaw p G d pSelf pOpp ≤ d`. -/
theorem depthWarsaw_le (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    game.depthWarsaw p G d pSelf pOpp ≤ d := by
  suffices hmain : ∀ d : ℕ, ∀ (p : Player) (G : Finset V) (pSelf pOpp : ℕ),
      game.depthWarsaw p G d pSelf pOpp ≤ d by
    exact hmain d p G pSelf pOpp
  intro d
  induction d with
  | zero =>
    intro p G pSelf pOpp
    rw [depthWarsaw]
  | succ d' ih =>
    intro p G pSelf pOpp
    by_cases hbase : G = ∅ ∨ pSelf ≤ 1
    · rw [depthWarsaw]
      simp only [hbase, ite_true]
      exact Nat.zero_le _
    · rw [depthWarsaw]
      simp only [hbase, ite_false]
      set subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      set depthHalf : Finset V → ℕ :=
        fun H ↦ game.depthWarsaw p.opponent H d' (pOpp / 2) pSelf
      have hRep : game.warsawRepeatDepth p (d' + 1) subHalf depthHalf G ≤ d' :=
        game.warsawRepeatDepth_le (fun H ↦ ih p.opponent H (pOpp / 2) pSelf)
      have hFull : game.depthWarsaw p.opponent
          (game.warsawRepeatLoop p (d' + 1) subHalf G).2 d' pOpp pSelf ≤ d' :=
        ih p.opponent _ pOpp pSelf
      have hWhile : ∀ S : Finset V,
          (if S = ∅ then 0
            else game.warsawRepeatDepth p (d' + 1) subHalf depthHalf
              ((game.warsawRepeatLoop p (d' + 1) subHalf G).1 \
                game.attractor p.opponent S (game.warsawRepeatLoop p (d' + 1) subHalf G).1)) ≤
            d' := by
        intro S
        split_ifs
        · exact Nat.zero_le _
        · exact game.warsawRepeatDepth_le (fun H ↦ ih p.opponent H (pOpp / 2) pSelf)
      have hW := hWhile
        (game.solveWarsaw p.opponent
          (game.warsawRepeatLoop p (d' + 1) subHalf G).2 d' pOpp pSelf ∩
          (game.warsawRepeatLoop p (d' + 1) subHalf G).2)
      omega

private lemma warsawRepeatSaved_le {p : Player} {d : ℕ} {sub : Finset V → Finset V}
    {subSaved : Finset V → ℕ} {G : Finset V}
    (hB : ∀ H, subSaved H ≤ H.card) :
    game.warsawRepeatSaved p d sub subSaved G ≤ G.card := by
  rw [warsawRepeatSaved]
  dsimp only
  set Nd := G.filter (fun v ↦ game.priority v = d)
  set A := game.attractor p Nd G
  set H := G \ A
  have hA_sub : A ⊆ G := game.attractor_subset p Nd G
  have hsum : H.card + A.card = G.card := Finset.card_sdiff_add_card_eq_card hA_sub
  have hcur : A.card + subSaved H ≤ G.card := by
    have := hB H
    omega
  split_ifs with hW
  · exact hcur
  · have ih := warsawRepeatSaved_le (p := p) (d := d) (sub := sub) (subSaved := subSaved)
      (G := G \ game.attractor p.opponent (sub H ∩ H) G) hB
    have hcard : (G \ game.attractor p.opponent (sub H ∩ H) G).card ≤ G.card :=
      Finset.card_le_card Finset.sdiff_subset
    omega
termination_by G.card
decreasing_by
  exact game.card_sdiff_attractor_lt Finset.inter_subset_right Finset.sdiff_subset hW

/-- Because the removed sets `Attr_p(N_d, G)` along any active call chain of Algorithm 2 are
pairwise disjoint subsets of `G`, the peak differential undo-stack holds at most `|G|` entries. -/
theorem savedVerticesWarsaw_le (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    game.savedVerticesWarsaw p G d pSelf pOpp ≤ G.card := by
  suffices hmain : ∀ d : ℕ, ∀ (p : Player) (G : Finset V) (pSelf pOpp : ℕ),
      game.savedVerticesWarsaw p G d pSelf pOpp ≤ G.card by
    exact hmain d p G pSelf pOpp
  intro d
  induction d with
  | zero =>
    intro p G pSelf pOpp
    rw [savedVerticesWarsaw]
    exact Nat.zero_le _
  | succ d' ih =>
    intro p G pSelf pOpp
    by_cases hbase : G = ∅ ∨ pSelf ≤ 1
    · rw [savedVerticesWarsaw]
      simp only [hbase, ite_true]
      exact Nat.zero_le _
    · rw [savedVerticesWarsaw]
      simp only [hbase, ite_false]
      set subHalf : Finset V → Finset V :=
        fun H ↦ game.solveWarsaw p.opponent H d' (pOpp / 2) pSelf
      set savedHalf : Finset V → ℕ :=
        fun H ↦ game.savedVerticesWarsaw p.opponent H d' (pOpp / 2) pSelf
      set res := game.warsawRepeatLoop p (d' + 1) subHalf G
      set G₁ := res.1
      set H₁ := res.2
      set A₁ := game.attractor p (G₁.filter (fun v ↦ game.priority v = d' + 1)) G₁
      set W₀ := game.solveWarsaw p.opponent H₁ d' pOpp pSelf ∩ H₁
      set G₂ := G₁ \ game.attractor p.opponent W₀ G₁
      have hG₁_sub : G₁ ⊆ G := game.warsawRepeatLoop_subset p (d' + 1) subHalf G
      have hG₂_sub : G₂ ⊆ G := Finset.sdiff_subset.trans hG₁_sub
      have hH₁_eq : H₁ = G₁ \ A₁ :=
        game.warsawRepeatLoop_snd_eq p (d' + 1) subHalf G
      have hsRep : game.warsawRepeatSaved p (d' + 1) subHalf savedHalf G ≤ G.card :=
        game.warsawRepeatSaved_le (fun H ↦ ih p.opponent H (pOpp / 2) pSelf)
      have hsFull : A₁.card + game.savedVerticesWarsaw p.opponent H₁ d' pOpp pSelf ≤ G.card := by
        have hA₁_sub : A₁ ⊆ G₁ := game.attractor_subset p _ G₁
        have hsum : H₁.card + A₁.card = G₁.card := by
          rw [hH₁_eq]
          exact Finset.card_sdiff_add_card_eq_card hA₁_sub
        have hih := ih p.opponent H₁ pOpp pSelf
        have hG₁_card : G₁.card ≤ G.card := Finset.card_le_card hG₁_sub
        omega
      have hsWhile : (if W₀ = ∅ then 0
            else game.warsawRepeatSaved p (d' + 1) subHalf savedHalf G₂) ≤ G.card := by
        split_ifs
        · exact Nat.zero_le _
        · exact (game.warsawRepeatSaved_le (fun H ↦ ih p.opponent H (pOpp / 2) pSelf)).trans
            (Finset.card_le_card hG₂_sub)
      omega

/-- Total peak memory (in words) of Algorithm 2 using differential undo-stack storage:
graph representation (`m + n`) plus `1` control word per active stack frame (`depthWarsaw`)
plus peak saved vertex entries (`savedVerticesWarsaw`). -/
def spaceWarsaw [Fintype V] (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) : ℕ :=
  game.edgeCount + Fintype.card V + game.depthWarsaw p G d pSelf pOpp +
    game.savedVerticesWarsaw p G d pSelf pOpp

/-- Differential-stack peak memory bound for Algorithm 2:
`spaceWarsaw ≤ m + 2 * n + d` (hence `O(m + n) ⊆ O(m + n log n)` whenever `d = O(n)`). -/
theorem spaceWarsaw_le [Fintype V] (p : Player) (G : Finset V) (d pSelf pOpp : ℕ) :
    game.spaceWarsaw p G d pSelf pOpp ≤ game.edgeCount + 2 * Fintype.card V + d := by
  unfold spaceWarsaw
  have hd := game.depthWarsaw_le p G d pSelf pOpp
  have hs := (game.savedVerticesWarsaw_le p G d pSelf pOpp).trans (Finset.card_le_univ G)
  omega

end Warsaw

end ParityGame

end Papers.arxiv_2104_09717
