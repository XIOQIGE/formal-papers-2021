module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2108_06795.Counting
public import Papers.arxiv_2108_06795.SimpleSixCycle
public import Papers.arxiv_2108_06795.ExtremalUpper

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Cyclic Chains of Edge-Deleted Blocks and Asymptotic Bounds on $T(v) / v$

Formalizes under standard Lean axioms the cyclic chain of edge-deleted Heawood graphs on $7n$
points with $20n$ triangles ($n \ge 2$), the $21_3$ witness with $60$ triangles (Figure
``), the mixed cyclic chains with an edge-deleted cyclic block on $r \in \{7,
\dots, 13\}$ points covering every $v \ge 14$, and the asymptotic sandwich theorem
$$
  \frac{20}{7} \le \liminf_{v \to \infty} \frac{T(v)}{v}
  \le \limsup_{v \to \infty} \frac{T(v)}{v} \le 3
$$
from Section 3 (``) of Erskine, Griggs, and Širáň, *"Fragments in symmetric
configurations with block size 3"* (`arXiv:2108.06795v1` / `arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.EdhChainPoint`,
  `Papers.arxiv_2108_06795.EdhChainLine`,
  `Papers.arxiv_2108_06795.isConnectedSymmetricConfig_edhChain`,
  `Papers.arxiv_2108_06795.triangleCount_edhChain`,
  `Papers.arxiv_2108_06795.twenty_mul_le_maxTriangleCount_seven_mul`:
  connected symmetric configurations $(7n)_3$ ($n \ge 2$) formed by joining $n$ copies of the
  edge-deleted Heawood graph in a cycle, having `20 * n` triangles.
- `Papers.arxiv_2108_06795.isConnectedSymmetricConfig_edhChain_three`,
  `Papers.arxiv_2108_06795.card_edhChainPoint_three`,
  `Papers.arxiv_2108_06795.triangleCount_edhChain_three`,
  `Papers.arxiv_2108_06795.sixty_le_maxTriangleCount_twenty_one`:
  the $21_3$ configuration with `60` triangles illustrated in Figure ``.
- `Papers.arxiv_2108_06795.exists_config_seven_mul_add`,
  `Papers.arxiv_2108_06795.twenty_mul_le_maxTriangleCount_seven_mul_add`,
  `Papers.arxiv_2108_06795.maxTriangleCount_ge_of_fourteen_le`:
  connected symmetric configurations $(7n + r)_3$ ($n \ge 1$, $r \ge 7$) with at least `20 * n`
  triangles, yielding `20 * ((v - 7) / 7) ≤ maxTriangleCount v` for every `v ≥ 14`.
- `Papers.arxiv_2108_06795.isBoundedUnder_le_maxTriangleCount_div`,
  `Papers.arxiv_2108_06795.isBoundedUnder_ge_maxTriangleCount_div`,
  `Papers.arxiv_2108_06795.isCoboundedUnder_le_maxTriangleCount_div`,
  `Papers.arxiv_2108_06795.isCoboundedUnder_ge_maxTriangleCount_div`,
  `Papers.arxiv_2108_06795.exists_eventually_config_triangleCount_div_ge`,
  `Papers.arxiv_2108_06795.exists_eventually_maxTriangleCount_div_ge`,
  `Papers.arxiv_2108_06795.twenty_div_seven_le_liminf_maxTriangleCount_div`,
  `Papers.arxiv_2108_06795.liminf_le_limsup_maxTriangleCount_div`,
  `Papers.arxiv_2108_06795.limsup_maxTriangleCount_div_le_three`,
  `Papers.arxiv_2108_06795.asymptotic_maxTriangleCount_div_bounds`:
  filter boundedness/coboundedness, $\varepsilon$-$v_0$ lower bounds, and the asymptotic bounds
  $20 / 7 \le \liminf_{v \to \infty} T(v) / v \le \limsup_{v \to \infty} T(v) / v \le 3$.

## Source correspondence

- `Fragments.tex`:
  - Section ``, lines 180–185: asymptotic bounds $3 \ge \limsup T(v)/v \ge
    \liminf T(v)/v \ge 20/7$, cyclic $H_1, \dots, H_n$ family on $7n$ points with $20n$
    triangles, and mixed cyclic family with one edge-deleted block on $7, \dots, 13$ points.
- `Heawood3.tex`: Figure `` ($21_3$ with $60$
  triangles).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

private def bipGraph {Pt Ln : Type*} (adj : Pt → Ln → Prop) : SimpleGraph (Pt ⊕ Ln) where
  Adj
    | Sum.inl p, Sum.inr l => adj p l
    | Sum.inr l, Sum.inl p => adj p l
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

private structure TwoPortBlock where
  Pt : Type
  Ln : Type
  [fintypePt : Fintype Pt]
  [fintypeLn : Fintype Ln]
  [decEqPt : DecidableEq Pt]
  [decEqLn : DecidableEq Ln]
  adj : Pt → Ln → Prop
  [decAdj : ∀ p l, Decidable (adj p l)]
  p₀ : Pt
  l₀ : Ln
  h_not_adj₀ : ¬ adj p₀ l₀
  h_pt_deg₀ : (@Finset.filter Ln (adj p₀) (decAdj p₀) (@Finset.univ Ln fintypeLn)).card = 2
  h_pt_deg_ne : ∀ p ≠ p₀,
    (@Finset.filter Ln (adj p) (decAdj p) (@Finset.univ Ln fintypeLn)).card = 3
  h_ln_deg₀ : (@Finset.filter Pt (adj · l₀) (fun p ↦ decAdj p l₀)
    (@Finset.univ Pt fintypePt)).card = 2
  h_ln_deg_ne : ∀ l ≠ l₀,
    (@Finset.filter Pt (adj · l) (fun p ↦ decAdj p l) (@Finset.univ Pt fintypePt)).card = 3
  h_conn : (bipGraph adj).Connected
  h_port_dist : ∀ w : (bipGraph adj).Walk (Sum.inl p₀) (Sum.inr l₀), 5 ≤ w.length
  h_cycle_six : ∀ u (w : (bipGraph adj).Walk u u), w.IsCycle → 6 ≤ w.length

attribute [local instance] TwoPortBlock.fintypePt TwoPortBlock.fintypeLn
  TwoPortBlock.decEqPt TwoPortBlock.decEqLn TwoPortBlock.decAdj

section TwoPortBlockChain

private abbrev TwoPortBlock.graph (B : TwoPortBlock) : SimpleGraph (B.Pt ⊕ B.Ln) :=
  bipGraph B.adj

private structure BlockChainPt {m : ℕ} (B : ZMod m → TwoPortBlock) where
  idx : ZMod m
  pt : (B idx).Pt

private structure BlockChainLn {m : ℕ} (B : ZMod m → TwoPortBlock) where
  idx : ZMod m
  ln : (B idx).Ln

private def blockChainPtEquiv {m : ℕ} (B : ZMod m → TwoPortBlock) :
    BlockChainPt B ≃ Σ k : ZMod m, (B k).Pt where
  toFun x := ⟨x.idx, x.pt⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

private def blockChainLnEquiv {m : ℕ} (B : ZMod m → TwoPortBlock) :
    BlockChainLn B ≃ Σ k : ZMod m, (B k).Ln where
  toFun y := ⟨y.idx, y.ln⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv y := by cases y; rfl
  right_inv y := by cases y; rfl

private instance instDecidableEqBlockChainPt {m : ℕ} (B : ZMod m → TwoPortBlock) :
    DecidableEq (BlockChainPt B) :=
  Equiv.decidableEq (blockChainPtEquiv B)

private instance instDecidableEqBlockChainLn {m : ℕ} (B : ZMod m → TwoPortBlock) :
    DecidableEq (BlockChainLn B) :=
  Equiv.decidableEq (blockChainLnEquiv B)

private instance instFintypeBlockChainPt {m : ℕ} [NeZero m] (B : ZMod m → TwoPortBlock) :
    Fintype (BlockChainPt B) :=
  Fintype.ofEquiv _ (blockChainPtEquiv B).symm

private instance instFintypeBlockChainLn {m : ℕ} [NeZero m] (B : ZMod m → TwoPortBlock) :
    Fintype (BlockChainLn B) :=
  Fintype.ofEquiv _ (blockChainLnEquiv B).symm

private instance instMembershipBlockChain {m : ℕ} (B : ZMod m → TwoPortBlock) :
    Membership (BlockChainPt B) (BlockChainLn B) where
  mem y x :=
    if h : x.idx = y.idx then (B y.idx).adj (h ▸ x.pt) y.ln
    else x.idx = y.idx + 1 ∧ x.pt = (B x.idx).p₀ ∧ y.ln = (B y.idx).l₀

private lemma mem_blockChainLn_iff {m : ℕ} {B : ZMod m → TwoPortBlock}
    {x : BlockChainPt B} {y : BlockChainLn B} :
    x ∈ y ↔
      if h : x.idx = y.idx then (B y.idx).adj (h ▸ x.pt) y.ln
      else x.idx = y.idx + 1 ∧ x.pt = (B x.idx).p₀ ∧ y.ln = (B y.idx).l₀ := Iff.rfl

private instance instDecidableMemBlockChain {m : ℕ} (B : ZMod m → TwoPortBlock)
    (x : BlockChainPt B) (y : BlockChainLn B) : Decidable (x ∈ y) :=
  inferInstanceAs (Decidable (if _ : x.idx = y.idx then _ else _))

private lemma card_blockChainPt {m : ℕ} [NeZero m] (B : ZMod m → TwoPortBlock) :
    Fintype.card (BlockChainPt B) = ∑ k : ZMod m, Fintype.card (B k).Pt := by
  rw [Fintype.card_congr (blockChainPtEquiv B), Fintype.card_sigma]

private lemma zmod_one_ne_zero_of_two_le {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h)
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma zmod_add_one_ne_self {m : ℕ} (hm : 2 ≤ m) (k : ZMod m) : k + 1 ≠ k := by
  intro h
  have h1 : (1 : ZMod m) = 0 := by linear_combination h
  exact zmod_one_ne_zero_of_two_le hm h1

private lemma zmod_sub_one_ne_self {m : ℕ} (hm : 2 ≤ m) (k : ZMod m) : k - 1 ≠ k := by
  intro h
  have h1 : (1 : ZMod m) = 0 := by linear_combination -h
  exact zmod_one_ne_zero_of_two_le hm h1

private def mkLnEmb {m : ℕ} (B : ZMod m → TwoPortBlock) (i : ZMod m) :
    (B i).Ln ↪ BlockChainLn B where
  toFun l := ⟨i, l⟩
  inj' l₁ l₂ h := by
    have hs := congrArg (blockChainLnEquiv B) h
    exact eq_of_heq (Sigma.ext_iff.mp hs).2

private def mkPtEmb {m : ℕ} (B : ZMod m → TwoPortBlock) (j : ZMod m) :
    (B j).Pt ↪ BlockChainPt B where
  toFun p := ⟨j, p⟩
  inj' p₁ p₂ h := by
    have hs := congrArg (blockChainPtEquiv B) h
    exact eq_of_heq (Sigma.ext_iff.mp hs).2

private lemma lineCount_blockChain_eq_three {m : ℕ} (hm : 2 ≤ m) (B : ZMod m → TwoPortBlock)
    (x : BlockChainPt B) : Configuration.lineCount (BlockChainLn B) x = 3 := by
  have : NeZero m := ⟨by omega⟩
  rcases x with ⟨i, p⟩
  rw [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S₀ : Finset (BlockChainLn B) :=
    (Finset.univ.filter ((B i).adj p)).map (mkLnEmb B i)
  by_cases hp : p = (B i).p₀
  · subst hp
    have hfilter :
        Finset.univ.filter (fun y : BlockChainLn B ↦ (⟨i, (B i).p₀⟩ : BlockChainPt B) ∈ y) =
          insert (⟨i - 1, (B (i - 1)).l₀⟩ : BlockChainLn B) S₀ := by
      ext ⟨j, l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockChainLn_iff,
        Finset.mem_insert, S₀, Finset.mem_map, mkLnEmb]
      by_cases hij : i = j
      · obtain rfl := hij
        simp only [↓reduceDIte]
        constructor
        · intro hadj; exact Or.inr ⟨l, hadj, rfl⟩
        · rintro (heq | ⟨l', hadj, heq⟩)
          · exfalso
            have hidx : i = i - 1 := congrArg BlockChainLn.idx heq
            exact zmod_sub_one_ne_self hm i hidx.symm
          · have hl : l' = l :=
              eq_of_heq (Sigma.ext_iff.mp (congrArg (blockChainLnEquiv B) heq)).2
            exact hl ▸ hadj
      · simp only [hij, ↓reduceDIte]
        constructor
        · rintro ⟨hij', rfl⟩
          have hj : j = i - 1 := by linear_combination -hij'
          subst hj
          exact Or.inl rfl
        · rintro (heq | ⟨l', _, heq⟩)
          · have hj : j = i - 1 := congrArg BlockChainLn.idx heq
            subst hj
            have hl : l = (B (i - 1)).l₀ :=
              eq_of_heq (Sigma.ext_iff.mp (congrArg (blockChainLnEquiv B) heq)).2
            exact ⟨by ring, hl⟩
          · exfalso
            exact hij (congrArg BlockChainLn.idx heq)
    have hnotMem : (⟨i - 1, (B (i - 1)).l₀⟩ : BlockChainLn B) ∉ S₀ := by
      simp only [S₀, Finset.mem_map, mkLnEmb]
      rintro ⟨l', _, heq⟩
      exact zmod_sub_one_ne_self hm i (congrArg BlockChainLn.idx heq).symm
    rw [hfilter, Finset.card_insert_of_notMem hnotMem, Finset.card_map, (B i).h_pt_deg₀]
  · have hfilter :
        Finset.univ.filter (fun y : BlockChainLn B ↦ (⟨i, p⟩ : BlockChainPt B) ∈ y) = S₀ := by
      ext ⟨j, l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockChainLn_iff,
        S₀, Finset.mem_map, mkLnEmb]
      by_cases hij : i = j
      · obtain rfl := hij
        simp only [↓reduceDIte]
        exact ⟨fun hadj ↦ ⟨l, hadj, rfl⟩, fun ⟨l', hadj, heq⟩ ↦ by
          have hl : l' = l := eq_of_heq (Sigma.ext_iff.mp (congrArg (blockChainLnEquiv B) heq)).2
          exact hl ▸ hadj⟩
      · simp only [hij, ↓reduceDIte, hp, false_and, and_false, false_iff]
        rintro ⟨l', _, heq⟩
        exact hij (congrArg BlockChainLn.idx heq)
    rw [hfilter, Finset.card_map, (B i).h_pt_deg_ne p hp]

private lemma pointCount_blockChain_eq_three {m : ℕ} (hm : 2 ≤ m) (B : ZMod m → TwoPortBlock)
    (y : BlockChainLn B) : Configuration.pointCount (BlockChainPt B) y = 3 := by
  have : NeZero m := ⟨by omega⟩
  rcases y with ⟨j, l⟩
  rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S₀ : Finset (BlockChainPt B) :=
    (Finset.univ.filter ((B j).adj · l)).map (mkPtEmb B j)
  by_cases hl : l = (B j).l₀
  · subst hl
    have hfilter :
        Finset.univ.filter (fun x : BlockChainPt B ↦ x ∈ (⟨j, (B j).l₀⟩ : BlockChainLn B)) =
          insert (⟨j + 1, (B (j + 1)).p₀⟩ : BlockChainPt B) S₀ := by
      ext ⟨i, p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockChainLn_iff,
        Finset.mem_insert, S₀, Finset.mem_map, mkPtEmb]
      by_cases hij : i = j
      · obtain rfl := hij
        simp only [↓reduceDIte]
        constructor
        · intro hadj; exact Or.inr ⟨p, hadj, rfl⟩
        · rintro (heq | ⟨p', hadj, heq⟩)
          · exfalso
            exact zmod_add_one_ne_self hm i (congrArg BlockChainPt.idx heq).symm
          · have hp : p' = p :=
              eq_of_heq (Sigma.ext_iff.mp (congrArg (blockChainPtEquiv B) heq)).2
            exact hp ▸ hadj
      · simp only [hij, ↓reduceDIte, and_true]
        constructor
        · rintro ⟨rfl, rfl⟩; exact Or.inl rfl
        · rintro (heq | ⟨p', _, heq⟩)
          · have hi : i = j + 1 := congrArg BlockChainPt.idx heq
            subst hi
            have hp : p = (B (j + 1)).p₀ :=
              eq_of_heq (Sigma.ext_iff.mp (congrArg (blockChainPtEquiv B) heq)).2
            exact ⟨rfl, hp⟩
          · exfalso; exact hij (congrArg BlockChainPt.idx heq).symm
    have hnotMem : (⟨j + 1, (B (j + 1)).p₀⟩ : BlockChainPt B) ∉ S₀ := by
      simp only [S₀, Finset.mem_map, mkPtEmb]
      rintro ⟨p', _, heq⟩
      exact zmod_add_one_ne_self hm j (congrArg BlockChainPt.idx heq).symm
    rw [hfilter, Finset.card_insert_of_notMem hnotMem, Finset.card_map, (B j).h_ln_deg₀]
  · have hfilter :
        Finset.univ.filter (fun x : BlockChainPt B ↦ x ∈ (⟨j, l⟩ : BlockChainLn B)) = S₀ := by
      ext ⟨i, p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockChainLn_iff,
        S₀, Finset.mem_map, mkPtEmb]
      by_cases hij : i = j
      · obtain rfl := hij
        simp only [↓reduceDIte]
        exact ⟨fun hadj ↦ ⟨p, hadj, rfl⟩, fun ⟨p', hadj, heq⟩ ↦ by
          have hp : p' = p := eq_of_heq (Sigma.ext_iff.mp (congrArg (blockChainPtEquiv B) heq)).2
          exact hp ▸ hadj⟩
      · simp only [hij, ↓reduceDIte, hl, and_false, false_iff]
        rintro ⟨p', _, heq⟩
        exact hij (congrArg BlockChainPt.idx heq).symm
    rw [hfilter, Finset.card_map, (B j).h_ln_deg_ne l hl]

private lemma isSymmetricConfig_blockChain {m : ℕ} (hm : 2 ≤ m) (B : ZMod m → TwoPortBlock) :
    Configuration.IsSymmetricConfig (BlockChainPt B) (BlockChainLn B) 3 := by
  have : NeZero m := ⟨by omega⟩
  exact
    { finite_linesThrough := fun _ ↦ inferInstance
      lineCount_eq := lineCount_blockChain_eq_three hm B
      finite_pointsOn := fun _ ↦ inferInstance
      pointCount_eq := pointCount_blockChain_eq_three hm B }

private def blockEmbed {m : ℕ} (B : ZMod m → TwoPortBlock) (k : ZMod m) :
    (B k).Pt ⊕ (B k).Ln → BlockChainPt B ⊕ BlockChainLn B
  | Sum.inl p => Sum.inl ⟨k, p⟩
  | Sum.inr l => Sum.inr ⟨k, l⟩

private lemma blockEmbed_injective {m : ℕ} (B : ZMod m → TwoPortBlock) (k : ZMod m) :
    Function.Injective (blockEmbed B k) := by
  rintro (p₁ | l₁) (p₂ | l₂) h
  · exact congrArg Sum.inl ((mkPtEmb B k).injective (Sum.inl.inj h))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr ((mkLnEmb B k).injective (Sum.inr.inj h))

private lemma leviGraph_adj_blockEmbed {m : ℕ} (B : ZMod m → TwoPortBlock) (k : ZMod m)
    (u v : (B k).Pt ⊕ (B k).Ln) :
    (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Adj
        (blockEmbed B k u) (blockEmbed B k v) ↔
      (B k).graph.Adj u v := by
  rcases u with p | l <;> rcases v with p' | l'
  · simp [blockEmbed, TwoPortBlock.graph, bipGraph]
  · simp [blockEmbed, Configuration.leviGraph_adj_inl_inr, mem_blockChainLn_iff,
      TwoPortBlock.graph, bipGraph]
  · simp [blockEmbed, Configuration.leviGraph_adj_inr_inl, mem_blockChainLn_iff,
      TwoPortBlock.graph, bipGraph]
  · simp [blockEmbed, TwoPortBlock.graph, bipGraph]

private def vIdx {m : ℕ} {B : ZMod m → TwoPortBlock} :
    BlockChainPt B ⊕ BlockChainLn B → ZMod m
  | Sum.inl x => x.idx
  | Sum.inr y => y.idx

private lemma vIdx_blockEmbed {m : ℕ} (B : ZMod m → TwoPortBlock) (k : ZMod m)
    (u : (B k).Pt ⊕ (B k).Ln) : vIdx (blockEmbed B k u) = k := by
  cases u <;> rfl

private def unembed {m : ℕ} (B : ZMod m → TwoPortBlock) {k : ZMod m} :
    (z : BlockChainPt B ⊕ BlockChainLn B) → vIdx z = k → (B k).Pt ⊕ (B k).Ln
  | Sum.inl ⟨_, p⟩, hi => Sum.inl (hi ▸ p)
  | Sum.inr ⟨_, l⟩, hj => Sum.inr (hj ▸ l)

private lemma blockEmbed_unembed {m : ℕ} (B : ZMod m → TwoPortBlock) {k : ZMod m}
    (z : BlockChainPt B ⊕ BlockChainLn B) (hz : vIdx z = k) :
    blockEmbed B k (unembed B z hz) = z := by
  rcases z with ⟨i, p⟩ | ⟨j, l⟩ <;> dsimp [vIdx] at hz <;> subst hz <;> rfl

private lemma unembed_blockEmbed {m : ℕ} (B : ZMod m → TwoPortBlock) {k : ZMod m}
    (u : (B k).Pt ⊕ (B k).Ln) :
    unembed B (blockEmbed B k u) (vIdx_blockEmbed B k u) = u := by
  cases u <;> rfl

private lemma adj_unembed {m : ℕ} (B : ZMod m → TwoPortBlock) {k : ZMod m}
    {z₁ z₂ : BlockChainPt B ⊕ BlockChainLn B} (hz₁ : vIdx z₁ = k) (hz₂ : vIdx z₂ = k)
    (hadj : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Adj z₁ z₂) :
    (B k).graph.Adj (unembed B z₁ hz₁) (unembed B z₂ hz₂) := by
  rw [← leviGraph_adj_blockEmbed B k, blockEmbed_unembed, blockEmbed_unembed]
  exact hadj

private lemma connected_blockChain {m : ℕ} (hm : 2 ≤ m) (B : ZMod m → TwoPortBlock) :
    (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Connected := by
  have : NeZero m := ⟨by omega⟩
  let G := Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)
  have hblock : ∀ (k : ZMod m) (u v : (B k).Pt ⊕ (B k).Ln),
      G.Reachable (blockEmbed B k u) (blockEmbed B k v) := by
    intro k u v
    obtain ⟨w⟩ := (B k).h_conn.preconnected u v
    exact ⟨walkLift G (blockEmbed B k) w fun a b hab ↦
      (leviGraph_adj_blockEmbed B k a b).mpr (w.edges_subset_edgeSet hab)⟩
  have hstep_k : ∀ k : ZMod m,
      G.Reachable (Sum.inl ⟨k, (B k).p₀⟩) (Sum.inl ⟨k + 1, (B (k + 1)).p₀⟩) := by
    intro k
    have hin : G.Reachable (Sum.inl ⟨k, (B k).p₀⟩) (Sum.inr ⟨k, (B k).l₀⟩) :=
      hblock k (Sum.inl (B k).p₀) (Sum.inr (B k).l₀)
    have hmem : (⟨k + 1, (B (k + 1)).p₀⟩ : BlockChainPt B) ∈
        (⟨k, (B k).l₀⟩ : BlockChainLn B) := by
      have hne := zmod_add_one_ne_self hm k
      simp [mem_blockChainLn_iff, hne]
    exact hin.trans (Configuration.leviGraph_adj_inr_inl.mpr hmem).reachable
  have hreach_nat : ∀ t : ℕ,
      G.Reachable (Sum.inl ⟨0, (B 0).p₀⟩) (Sum.inl ⟨(t : ZMod m), (B (t : ZMod m)).p₀⟩) := by
    intro t
    induction t with
    | zero =>
      have hz : ((0 : ℕ) : ZMod m) = 0 := Nat.cast_zero
      generalize ((0 : ℕ) : ZMod m) = z at hz ⊢
      subst hz
      exact SimpleGraph.Reachable.refl _
    | succ t ih =>
      have hcast : ((t + 1 : ℕ) : ZMod m) = (t : ZMod m) + 1 := by push_cast; rfl
      rw [hcast]
      exact ih.trans (hstep_k (t : ZMod m))
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl ⟨0, (B 0).p₀⟩, fun z ↦ ?_⟩
  let k := vIdx z
  have hk : G.Reachable (Sum.inl ⟨0, (B 0).p₀⟩) (Sum.inl ⟨k, (B k).p₀⟩) := by
    have h := hreach_nat (ZMod.val k)
    rwa [ZMod.natCast_zmod_val] at h
  have hz : G.Reachable (blockEmbed B k (Sum.inl (B k).p₀))
      (blockEmbed B k (unembed B z rfl)) :=
    hblock k (Sum.inl (B k).p₀) (unembed B z rfl)
  rw [blockEmbed_unembed] at hz
  exact hk.trans hz

private def projWalk {m : ℕ} (B : ZMod m → TwoPortBlock) {k : ZMod m} :
    ∀ {z₁ z₂ : BlockChainPt B ⊕ BlockChainLn B}
      (w : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Walk z₁ z₂)
      (hz₁ : vIdx z₁ = k) (hz₂ : vIdx z₂ = k),
      (∀ z ∈ w.support, vIdx z = k) →
      (B k).graph.Walk (unembed B z₁ hz₁) (unembed B z₂ hz₂)
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := z') hadj rest, hz₁, hz₂, hsup =>
      have hz' : vIdx z' = k := hsup z' (List.mem_cons_of_mem _ rest.start_mem_support)
      .cons (adj_unembed B hz₁ hz' hadj)
        (projWalk B rest hz' hz₂ fun z hz ↦ hsup z (List.mem_cons_of_mem _ hz))

private lemma projWalk_length {m : ℕ} (B : ZMod m → TwoPortBlock) {k : ZMod m} :
    ∀ {z₁ z₂ : BlockChainPt B ⊕ BlockChainLn B}
      (w : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Walk z₁ z₂)
      (hz₁ : vIdx z₁ = k) (hz₂ : vIdx z₂ = k) (hsup : ∀ z ∈ w.support, vIdx z = k),
      (projWalk B w hz₁ hz₂ hsup).length = w.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ rest, _, _, _ => by simp [projWalk, projWalk_length B rest]

private lemma projWalk_support {m : ℕ} (B : ZMod m → TwoPortBlock) {k : ZMod m} :
    ∀ {z₁ z₂ : BlockChainPt B ⊕ BlockChainLn B}
      (w : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Walk z₁ z₂)
      (hz₁ : vIdx z₁ = k) (hz₂ : vIdx z₂ = k) (hsup : ∀ z ∈ w.support, vIdx z = k),
      (projWalk B w hz₁ hz₂ hsup).support.map (blockEmbed B k) = w.support
  | _, _, .nil, _, _, _ => by simp [projWalk, blockEmbed_unembed]
  | _, _, .cons _ rest, _, _, _ => by
      simp [projWalk, blockEmbed_unembed, projWalk_support B rest]

private lemma projWalk_edges {m : ℕ} (B : ZMod m → TwoPortBlock) {k : ZMod m} :
    ∀ {z₁ z₂ : BlockChainPt B ⊕ BlockChainLn B}
      (w : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Walk z₁ z₂)
      (hz₁ : vIdx z₁ = k) (hz₂ : vIdx z₂ = k) (hsup : ∀ z ∈ w.support, vIdx z = k),
      (projWalk B w hz₁ hz₂ hsup).edges.map (Sym2.map (blockEmbed B k)) = w.edges
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ rest, _, _, _ => by
      simp [projWalk, blockEmbed_unembed, projWalk_edges B rest]

private lemma projWalk_isCycle {m : ℕ} (B : ZMod m → TwoPortBlock) {k : ZMod m}
    {z₀ : BlockChainPt B ⊕ BlockChainLn B}
    {w : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Walk z₀ z₀}
    (hz₀ : vIdx z₀ = k) (hsup : ∀ z ∈ w.support, vIdx z = k) (hw : w.IsCycle) :
    (projWalk B w hz₀ hz₀ hsup).IsCycle := by
  set q := projWalk B w hz₀ hz₀ hsup
  have hnn : ¬ q.Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff, projWalk_length]
    have h3 := hw.three_le_length
    omega
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, projWalk_length]
  refine ⟨?_, hw.three_le_length⟩
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ hnn]
  have hmap := projWalk_support B w hz₀ hz₀ hsup
  cases hqsup : q.support with
  | nil => exact absurd hqsup q.support_ne_nil
  | cons u₀ tl =>
    simp only [List.tail_cons]
    have hnd := hw.support_nodup
    rw [← hmap, hqsup, List.map_cons, List.tail_cons] at hnd
    exact hnd.of_map (blockEmbed B k)

private lemma cross_edge_eq_join {m : ℕ} {B : ZMod m → TwoPortBlock}
    {a b : BlockChainPt B ⊕ BlockChainLn B}
    (hadj : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Adj a b)
    (hne : vIdx a ≠ vIdx b) :
    ∃ k : ZMod m,
      s(a, b) = s(Sum.inl ⟨k, (B k).p₀⟩, Sum.inr ⟨k - 1, (B (k - 1)).l₀⟩) := by
  rcases a with ⟨i, p⟩ | ⟨j, l⟩ <;> rcases b with ⟨i', p'⟩ | ⟨j', l'⟩
  · exact False.elim hadj
  · have hne' : i ≠ j' := hne
    simp only [Configuration.leviGraph_adj_inl_inr, mem_blockChainLn_iff, hne', ↓reduceDIte]
      at hadj
    rcases hadj with ⟨hij, rfl, rfl⟩
    have hj' : j' = i - 1 := by linear_combination -hij
    subst hj'
    exact ⟨i, rfl⟩
  · have hne' : i' ≠ j := hne.symm
    simp only [Configuration.leviGraph_adj_inr_inl, mem_blockChainLn_iff, hne', ↓reduceDIte]
      at hadj
    rcases hadj with ⟨hij, rfl, rfl⟩
    have hj : j = i' - 1 := by linear_combination -hij
    subst hj
    exact ⟨i', Sym2.eq_swap⟩
  · exact False.elim hadj

private lemma seven_le_length_of_mem_join_edge {m : ℕ} (hm : 2 ≤ m)
    (B : ZMod m → TwoPortBlock) (k : ZMod m) {z₀ : BlockChainPt B ⊕ BlockChainLn B}
    {w : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Walk z₀ z₀}
    (hw : w.IsCycle)
    (he : s(Sum.inl ⟨k, (B k).p₀⟩, Sum.inr ⟨k - 1, (B (k - 1)).l₀⟩) ∈ w.edges) :
    7 ≤ w.length := by
  refine seven_le_length_of_isCycle_two_exits (fun z ↦ vIdx z = k)
    (u := Sum.inl ⟨k, (B k).p₀⟩) (v := Sum.inr ⟨k - 1, (B (k - 1)).l₀⟩)
    (u' := Sum.inr ⟨k, (B k).l₀⟩) rfl (zmod_sub_one_ne_self hm k) ?_ ?_ hw he
  · intro a b ha hb hadj
    have hne : vIdx a ≠ vIdx b := fun h ↦ hb (h ▸ ha)
    rcases a with ⟨i, p⟩ | ⟨j, l⟩ <;> rcases b with ⟨i', p'⟩ | ⟨j', l'⟩
    · exact False.elim hadj
    · have hne' : i ≠ j' := hne
      dsimp [vIdx] at ha
      subst ha
      simp only [Configuration.leviGraph_adj_inl_inr, mem_blockChainLn_iff, hne', ↓reduceDIte]
        at hadj
      rcases hadj with ⟨hij, rfl, rfl⟩
      have hj' : j' = i - 1 := by linear_combination -hij
      subst hj'
      exact Or.inl rfl
    · have hne' : i' ≠ j := hne.symm
      dsimp [vIdx] at ha
      subst ha
      simp only [Configuration.leviGraph_adj_inr_inl, mem_blockChainLn_iff, hne', ↓reduceDIte]
        at hadj
      rcases hadj with ⟨_, _, rfl⟩
      exact Or.inr rfl
    · exact False.elim hadj
  · intro p₁ hp₁
    let q := projWalk B p₁ rfl rfl hp₁
    have hq : q.length = p₁.length := projWalk_length B p₁ rfl rfl hp₁
    have h5 : 5 ≤ q.length := (B k).h_port_dist q
    omega

private lemma support_same_block_of_edges {m : ℕ} {B : ZMod m → TwoPortBlock}
    {z₁ z₂ : BlockChainPt B ⊕ BlockChainLn B}
    (w : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Walk z₁ z₂)
    (he : ∀ a b, s(a, b) ∈ w.edges → vIdx a = vIdx b) :
    ∀ z ∈ w.support, vIdx z = vIdx z₁ := by
  induction w with
  | nil =>
    intro z hz
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
  | cons hadj rest ih =>
    rename_i a b c
    have hab : vIdx a = vIdx b := he a b (List.mem_cons_self ..)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exact (ih (fun x y hxy ↦ he x y (List.mem_cons_of_mem _ hxy)) z hz').trans hab.symm

private lemma six_le_length_of_isCycle_blockChain {m : ℕ} (hm : 2 ≤ m)
    (B : ZMod m → TwoPortBlock) {z₀ : BlockChainPt B ⊕ BlockChainLn B}
    {w : (Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)).Walk z₀ z₀}
    (hw : w.IsCycle) : 6 ≤ w.length := by
  by_cases hcross : ∃ a b, s(a, b) ∈ w.edges ∧ vIdx a ≠ vIdx b
  · obtain ⟨a, b, hab_mem, hne⟩ := hcross
    obtain ⟨k, heq⟩ := cross_edge_eq_join (w.edges_subset_edgeSet hab_mem) hne
    rw [heq] at hab_mem
    have h7 := seven_le_length_of_mem_join_edge hm B k hw hab_mem
    omega
  · push Not at hcross
    have hsup := support_same_block_of_edges w hcross
    have hcyc := projWalk_isCycle B rfl hsup hw
    have h6 := (B (vIdx z₀)).h_cycle_six _ _ hcyc
    rw [projWalk_length] at h6
    exact h6

private lemma partialLinear_blockChain {m : ℕ} (hm : 2 ≤ m) (B : ZMod m → TwoPortBlock) :
    Configuration.PartialLinear (BlockChainPt B) (BlockChainLn B) := by
  rw [← Configuration.forall_isCycle_length_ne_four_leviGraph_iff_partialLinear]
  intro u w hw h4
  have h6 := six_le_length_of_isCycle_blockChain hm B hw
  omega

private lemma isConnectedSymmetricConfig_blockChain {m : ℕ} (hm : 2 ≤ m)
    (B : ZMod m → TwoPortBlock) :
    IsConnectedSymmetricConfig (BlockChainPt B) (BlockChainLn B) :=
  ⟨partialLinear_blockChain hm B, isSymmetricConfig_blockChain hm B, connected_blockChain hm B⟩

private def toChainSixCycle {m : ℕ} (B : ZMod m → TwoPortBlock)
    (kc : Σ k : ZMod m, SimpleSixCycle (B k).graph) :
    LeviSixCycle (BlockChainPt B) (BlockChainLn B) :=
  ⟨kc.2.1.map ⟨Sym2.map (blockEmbed B kc.1), Sym2.map.injective (blockEmbed_injective B kc.1)⟩, by
    obtain ⟨u, w, hw, hlen, hE⟩ := kc.2.2
    let G := Configuration.leviGraph (BlockChainPt B) (BlockChainLn B)
    have hadj : ∀ x y, s(x, y) ∈ w.edges → G.Adj (blockEmbed B kc.1 x) (blockEmbed B kc.1 y) :=
      fun x y hxy ↦ (leviGraph_adj_blockEmbed B kc.1 x y).mpr (w.edges_subset_edgeSet hxy)
    refine ⟨blockEmbed B kc.1 u, walkLift G (blockEmbed B kc.1) w hadj,
      walkLift_isCycle G (blockEmbed_injective B kc.1) hw hadj,
      (walkLift_length G (blockEmbed B kc.1) w hadj).trans hlen, fun e ↦ ?_⟩
    rw [walkLift_edges, Finset.mem_map, List.mem_map]
    exact ⟨fun ⟨e₀, h1, h2⟩ ↦ ⟨e₀, (hE e₀).mp h1, h2⟩,
      fun ⟨e₀, h1, h2⟩ ↦ ⟨e₀, (hE e₀).mpr h1, h2⟩⟩⟩

private lemma vIdx_of_sym2_map_blockEmbed {m : ℕ} (B : ZMod m → TwoPortBlock)
    {k₁ k₂ : ZMod m} {e₁ : Sym2 ((B k₁).Pt ⊕ (B k₁).Ln)}
    {e₂ : Sym2 ((B k₂).Pt ⊕ (B k₂).Ln)}
    (h : Sym2.map (blockEmbed B k₁) e₁ = Sym2.map (blockEmbed B k₂) e₂) :
    k₁ = k₂ := by
  refine Sym2.ind (fun u₁ v₁ ↦ ?_) e₁ h
  refine Sym2.ind (fun u₂ v₂ heq ↦ ?_) e₂
  change s(blockEmbed B k₁ u₁, blockEmbed B k₁ v₁) =
    s(blockEmbed B k₂ u₂, blockEmbed B k₂ v₂) at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hu, _⟩ | ⟨hu, _⟩
  · have hv := congrArg vIdx hu
    rwa [vIdx_blockEmbed, vIdx_blockEmbed] at hv
  · have hv := congrArg vIdx hu
    rwa [vIdx_blockEmbed, vIdx_blockEmbed] at hv

private lemma toChainSixCycle_bijective {m : ℕ} (hm : 2 ≤ m) (B : ZMod m → TwoPortBlock) :
    Function.Bijective (toChainSixCycle B) := by
  constructor
  · rintro ⟨k₁, C₁⟩ ⟨k₂, C₂⟩ heq
    have hval : (toChainSixCycle B ⟨k₁, C₁⟩).1 = (toChainSixCycle B ⟨k₂, C₂⟩).1 :=
      congrArg Subtype.val heq
    obtain ⟨u₁, w₁, _, hlen₁, hE₁⟩ := C₁.2
    have hne : w₁.edges ≠ [] := by
      intro hnil
      have hl : w₁.length = 0 := by rw [← SimpleGraph.Walk.length_edges, hnil, List.length_nil]
      omega
    obtain ⟨e₁, _, he₁_mem⟩ := List.exists_cons_of_ne_nil hne
    have he₁C : e₁ ∈ C₁.1 := (hE₁ e₁).mpr (he₁_mem ▸ List.mem_cons_self ..)
    have himg : Sym2.map (blockEmbed B k₁) e₁ ∈ (toChainSixCycle B ⟨k₂, C₂⟩).1 := by
      rw [← hval]
      exact Finset.mem_map_of_mem _ he₁C
    dsimp only [toChainSixCycle] at himg
    rw [Finset.mem_map] at himg
    obtain ⟨e₂, _, he₁₂⟩ := himg
    have hk : k₁ = k₂ := (vIdx_of_sym2_map_blockEmbed B he₁₂).symm
    subst hk
    have hC : C₁.1 = C₂.1 := by
      ext e₀
      have hm_eq := congrArg (Sym2.map (blockEmbed B k₁) e₀ ∈ ·) hval
      dsimp only [toChainSixCycle] at hm_eq
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hm_eq
      constructor
      · intro he₀
        obtain ⟨e', he', hinj⟩ := hm_eq.mp ⟨e₀, he₀, rfl⟩
        exact (Sym2.map.injective (blockEmbed_injective B k₁) hinj) ▸ he'
      · intro he₀
        obtain ⟨e', he', hinj⟩ := hm_eq.mpr ⟨e₀, he₀, rfl⟩
        exact (Sym2.map.injective (blockEmbed_injective B k₁) hinj) ▸ he'
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hC))
  · intro D
    obtain ⟨z₀, w, hw, hlen, hD⟩ := D.2
    have hno_cross : ∀ a b, s(a, b) ∈ w.edges → vIdx a = vIdx b := by
      intro a b hab_mem
      by_contra hne
      obtain ⟨k, heq⟩ := cross_edge_eq_join (w.edges_subset_edgeSet hab_mem) hne
      rw [heq] at hab_mem
      have h7 := seven_le_length_of_mem_join_edge hm B k hw hab_mem
      omega
    let k := vIdx z₀
    have hsup : ∀ z ∈ w.support, vIdx z = k := support_same_block_of_edges w hno_cross
    let q := projWalk B w rfl rfl hsup
    have hq_cyc : q.IsCycle := projWalk_isCycle B rfl hsup hw
    have hq_len : q.length = 6 := (projWalk_length B w rfl rfl hsup).trans hlen
    let C : SimpleSixCycle (B k).graph :=
      ⟨q.edges.toFinset, ⟨_, q, hq_cyc, hq_len, fun e ↦ List.mem_toFinset⟩⟩
    refine ⟨⟨k, C⟩, LeviSixCycle.ext ?_⟩
    ext e
    dsimp only [toChainSixCycle, C, k, q]
    rw [Finset.mem_map, hD, ← projWalk_edges B w rfl rfl hsup, List.mem_map]
    simp only [List.mem_toFinset, Function.Embedding.coeFn_mk]

private lemma triangleCount_blockChain {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (B : ZMod m → TwoPortBlock) :
    triangleCount (BlockChainPt B) (BlockChainLn B) =
      ∑ k : ZMod m, Fintype.card (SimpleSixCycle (B k).graph) := by
  have _ : Configuration.PartialLinear (BlockChainPt B) (BlockChainLn B) :=
    partialLinear_blockChain hm B
  rw [← card_leviSixCycleFinset, Finset.eq_univ_iff_forall.mpr (mem_leviSixCycleFinset _ _),
    Finset.card_univ, ← Fintype.card_of_bijective (toChainSixCycle_bijective hm B),
    Fintype.card_sigma]

end TwoPortBlockChain

section EdhChainFamily

private abbrev edhBlockAdj (p l : ZMod 7) : Prop :=
  p - l ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (p = 0 ∧ l = 0)

private lemma edhBipGraph_eq : bipGraph edhBlockAdj = edhGraph := by
  ext u v
  rcases u with p | l <;> rcases v with p' | l' <;> simp [bipGraph, edhBlockAdj]

private abbrev edhBlock : TwoPortBlock where
  Pt := ZMod 7
  Ln := ZMod 7
  adj := edhBlockAdj
  p₀ := 0
  l₀ := 0
  h_not_adj₀ := by decide
  h_pt_deg₀ := by decide
  h_pt_deg_ne := by decide
  h_ln_deg₀ := by decide
  h_ln_deg_ne := by decide
  h_conn := edhBipGraph_eq.symm ▸ edhGraph_connected
  h_port_dist := edhBipGraph_eq.symm ▸ edhGraph_walk_length_ge_five
  h_cycle_six := by
    rw [edhBipGraph_eq]
    exact fun _ _ hw ↦ forall_isCycle_edhGraph_length_ge_six hw

private lemma card_simpleSixCycle_edhBlock :
    Fintype.card (SimpleSixCycle edhBlock.graph) = 20 := by
  change Fintype.card (SimpleSixCycle (bipGraph edhBlockAdj)) = 20
  rw [edhBipGraph_eq]
  exact card_simpleSixCycle_edhGraph

/-- Point type of the cyclic `n`-block chain of edge-deleted Heawood graphs on `7 * n` points. -/
structure EdhChainPoint (n : ℕ) where
  /-- Index of the edge-deleted Heawood block in `ZMod n`. -/
  block : ZMod n
  /-- Point coordinate within the block in `ZMod 7`. -/
  pt : ZMod 7
  deriving DecidableEq

/-- Line type of the cyclic `n`-block chain of edge-deleted Heawood graphs on `7 * n` lines. -/
structure EdhChainLine (n : ℕ) where
  /-- Index of the edge-deleted Heawood block in `ZMod n`. -/
  block : ZMod n
  /-- Line coordinate within the block in `ZMod 7`. -/
  ln : ZMod 7
  deriving DecidableEq

/-- Incidence relation on `(EdhChainPoint n, EdhChainLine n)`: internal incidences in each copy of
`edhGraph`, joined cyclically by incidences between `(k + 1, 0)` and `(k, 0)`. -/
instance instMembershipEdhChain (n : ℕ) : Membership (EdhChainPoint n) (EdhChainLine n) where
  mem y x :=
    if x.block = y.block then
      x.pt - y.ln ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (x.pt = 0 ∧ y.ln = 0)
    else
      x.block = y.block + 1 ∧ x.pt = 0 ∧ y.ln = 0

/-- Explicit characterization of point-line incidence in `(EdhChainPoint n, EdhChainLine n)`. -/
@[simp, grind =] lemma mem_edhChainLine_iff {n : ℕ} {x : EdhChainPoint n} {y : EdhChainLine n} :
    x ∈ y ↔
      if x.block = y.block then
        x.pt - y.ln ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (x.pt = 0 ∧ y.ln = 0)
      else
        x.block = y.block + 1 ∧ x.pt = 0 ∧ y.ln = 0 := Iff.rfl

/-- Decidable incidence on `(EdhChainPoint n, EdhChainLine n)`. -/
instance instDecidableMemEdhChain (n : ℕ) (x : EdhChainPoint n) (y : EdhChainLine n) :
    Decidable (x ∈ y) :=
  inferInstanceAs (Decidable (if x.block = y.block then _ else _))

/-- Coordinate equivalence between `EdhChainPoint n` and `ZMod n × ZMod 7`. -/
def edhChainPointProdEquiv (n : ℕ) : EdhChainPoint n ≃ ZMod n × ZMod 7 where
  toFun x := (x.block, x.pt)
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

/-- Coordinate equivalence between `EdhChainLine n` and `ZMod n × ZMod 7`. -/
def edhChainLineProdEquiv (n : ℕ) : EdhChainLine n ≃ ZMod n × ZMod 7 where
  toFun y := (y.block, y.ln)
  invFun y := ⟨y.1, y.2⟩
  left_inv y := by cases y; rfl
  right_inv y := by cases y; rfl

/-- Finite point set instance for `EdhChainPoint n` when `n ≠ 0`. -/
instance instFintypeEdhChainPoint (n : ℕ) [NeZero n] : Fintype (EdhChainPoint n) :=
  Fintype.ofEquiv _ (edhChainPointProdEquiv n).symm

/-- Finite line set instance for `EdhChainLine n` when `n ≠ 0`. -/
instance instFintypeEdhChainLine (n : ℕ) [NeZero n] : Fintype (EdhChainLine n) :=
  Fintype.ofEquiv _ (edhChainLineProdEquiv n).symm

/-- `EdhChainPoint n` has `7 * n` points for `n ≠ 0`. -/
@[simp] theorem card_edhChainPoint (n : ℕ) [NeZero n] :
    Fintype.card (EdhChainPoint n) = 7 * n := by
  rw [Fintype.card_congr (edhChainPointProdEquiv n), Fintype.card_prod, ZMod.card, ZMod.card,
    mul_comm]

/-- `EdhChainLine n` has `7 * n` lines for `n ≠ 0`. -/
@[simp] theorem card_edhChainLine (n : ℕ) [NeZero n] :
    Fintype.card (EdhChainLine n) = 7 * n := by
  rw [Fintype.card_congr (edhChainLineProdEquiv n), Fintype.card_prod, ZMod.card, ZMod.card,
    mul_comm]

private def edhChainIso (n : ℕ) :
    Configuration.Iso (EdhChainPoint n) (EdhChainLine n)
      (BlockChainPt fun _ : ZMod n ↦ edhBlock)
      (BlockChainLn fun _ : ZMod n ↦ edhBlock) where
  pointEquiv :=
    { toFun := fun x ↦ ⟨x.block, x.pt⟩
      invFun := fun x ↦ ⟨x.idx, x.pt⟩
      left_inv := fun x ↦ by cases x; rfl
      right_inv := fun x ↦ by cases x; rfl }
  lineEquiv :=
    { toFun := fun y ↦ ⟨y.block, y.ln⟩
      invFun := fun y ↦ ⟨y.idx, y.ln⟩
      left_inv := fun y ↦ by cases y; rfl
      right_inv := fun y ↦ by cases y; rfl }
  mem_iff' := by
    rintro ⟨bp, xp⟩ ⟨bl, yl⟩
    by_cases h : bp = bl
    · subst h; simp [mem_blockChainLn_iff, mem_edhChainLine_iff, edhBlock, edhBlockAdj]
    · simp [mem_blockChainLn_iff, mem_edhChainLine_iff, h, edhBlock]

/-- For every `n ≥ 2`, `(EdhChainPoint n, EdhChainLine n)` is a connected symmetric configuration
`(7n)_3`. -/
theorem isConnectedSymmetricConfig_edhChain {n : ℕ} (hn : 2 ≤ n) :
    IsConnectedSymmetricConfig (EdhChainPoint n) (EdhChainLine n) :=
  (Iso.isConnectedSymmetricConfig_iff (edhChainIso n)).mpr
    (isConnectedSymmetricConfig_blockChain hn _)

/-- For every `n ≥ 2`, `(EdhChainPoint n, EdhChainLine n)` contains `20 * n` triangles. -/
theorem triangleCount_edhChain {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    triangleCount (EdhChainPoint n) (EdhChainLine n) = 20 * n := by
  have hConn := isConnectedSymmetricConfig_edhChain hn
  have _ := hConn.partialLinear
  have _ := partialLinear_blockChain hn fun _ : ZMod n ↦ edhBlock
  rw [Iso.triangleCount_eq (edhChainIso n), triangleCount_blockChain hn]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [card_simpleSixCycle_edhBlock, mul_comm]

/-- For every `n ≥ 2`, `20 * n ≤ maxTriangleCount (7 * n)`. -/
theorem twenty_mul_le_maxTriangleCount_seven_mul {n : ℕ} (hn : 2 ≤ n) :
    20 * n ≤ maxTriangleCount (7 * n) := by
  have : NeZero n := ⟨by omega⟩
  have hConn := isConnectedSymmetricConfig_edhChain hn
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have hle := triangleCount_le_maxTriangleCount (EdhChainPoint n) (EdhChainLine n)
    hConn.connected_leviGraph
  rwa [triangleCount_edhChain hn, card_edhChainPoint n] at hle

/-- The `3`-copy cyclic chain `(EdhChainPoint 3, EdhChainLine 3)` is a connected symmetric
configuration `21_3`. -/
theorem isConnectedSymmetricConfig_edhChain_three :
    IsConnectedSymmetricConfig (EdhChainPoint 3) (EdhChainLine 3) :=
  isConnectedSymmetricConfig_edhChain (by decide)

/-- `EdhChainPoint 3` has `21` points. -/
theorem card_edhChainPoint_three : Fintype.card (EdhChainPoint 3) = 21 :=
  card_edhChainPoint 3

/-- The `21_3` configuration `(EdhChainPoint 3, EdhChainLine 3)` contains `60` triangles. -/
theorem triangleCount_edhChain_three :
    triangleCount (EdhChainPoint 3) (EdhChainLine 3) = 60 :=
  triangleCount_edhChain (by decide)

/-- Lower bound `60 ≤ maxTriangleCount 21` witnessed by `(EdhChainPoint 3, EdhChainLine 3)`. -/
theorem sixty_le_maxTriangleCount_twenty_one : 60 ≤ maxTriangleCount 21 :=
  twenty_mul_le_maxTriangleCount_seven_mul (n := 3) (by decide)

end EdhChainFamily

section MixedCyclicChain

private lemma zmod_coe_inj_of_seven_le {r : ℕ} (hr : 7 ≤ r) {a b : ℕ} (ha : a < 7) (hb : b < 7)
    (h : (a : ZMod r) = (b : ZMod r)) : a = b := by
  wlog hab : b ≤ a
  · exact (this hr hb ha h.symm (Nat.le_of_not_ge hab)).symm
  have hdvd : r ∣ a - b := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hab, h, sub_self]
  rcases Nat.eq_zero_or_pos (a - b) with hz | hpos
  · omega
  · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

private lemma cyclic013_card_of_seven_le {r : ℕ} (hr : 7 ≤ r) :
    ({0, 1, 3} : Finset (ZMod r)).card = 3 := by
  have h01 : (0 : ZMod r) ≠ 1 := fun h ↦ by
    have := zmod_coe_inj_of_seven_le hr (a := 0) (b := 1) (by decide) (by decide) (by simpa using h)
    omega
  have h03 : (0 : ZMod r) ≠ 3 := fun h ↦ by
    have := zmod_coe_inj_of_seven_le hr (a := 0) (b := 3) (by decide) (by decide) (by simpa using h)
    omega
  have h13 : (1 : ZMod r) ≠ 3 := fun h ↦ by
    have := zmod_coe_inj_of_seven_le hr (a := 1) (b := 3) (by decide) (by decide) (by simpa using h)
    omega
  rw [Finset.card_insert_of_notMem, Finset.card_pair h13]
  simp [h01, h03]

private lemma cyclic013_partialLinear_of_seven_le {r : ℕ} (hr : 7 ≤ r) :
    Configuration.PartialLinear (ZMod r)
      (Configuration.CyclicLine r ({0, 1, 3} : Finset (ZMod r))) := by
  refine ⟨fun {p₁ p₂ l₁ l₂} h11 h21 h12 h22 ↦ ?_⟩
  by_cases hp : p₁ = p₂
  · exact Or.inl hp
  · refine Or.inr ?_
    rw [Configuration.CyclicLine.mem_iff] at h11 h21 h12 h22
    have hdiff : ∀ d : ZMod r, d ∈ ({0, 1, 3} : Finset (ZMod r)) →
        ∃ u : ℕ, u < 4 ∧ (u = 0 ∨ u = 1 ∨ u = 3) ∧ d = (u : ZMod r) := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨0, by decide, Or.inl rfl, by simp⟩
      · exact ⟨1, by decide, Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨3, by decide, Or.inr (Or.inr rfl), by simp⟩
    obtain ⟨u₁, hu₁_lt, hu₁, hu₁_eq⟩ := hdiff _ h11
    obtain ⟨u₂, hu₂_lt, hu₂, hu₂_eq⟩ := hdiff _ h21
    obtain ⟨w₁, hw₁_lt, hw₁, hw₁_eq⟩ := hdiff _ h12
    obtain ⟨w₂, hw₂_lt, hw₂, hw₂_eq⟩ := hdiff _ h22
    have hzmod : ((u₁ + w₂ : ℕ) : ZMod r) = ((u₂ + w₁ : ℕ) : ZMod r) := by
      push_cast
      rw [← hu₁_eq, ← hu₂_eq, ← hw₁_eq, ← hw₂_eq]
      ring
    have hnat : u₁ + w₂ = u₂ + w₁ :=
      zmod_coe_inj_of_seven_le hr (by omega) (by omega) hzmod
    rcases (by omega : u₁ = u₂ ∨ u₁ = w₁) with rfl | rfl
    · have hp_eq : p₁ = p₂ := by linear_combination hu₁_eq - hu₂_eq
      exact absurd hp_eq hp
    · have hs_eq : l₁.shift = l₂.shift := by linear_combination hw₁_eq - hu₁_eq
      ext
      exact hs_eq

private lemma cyclic013_connected_of_seven_le {r : ℕ} (hr : 7 ≤ r) :
    (Configuration.leviGraph (ZMod r)
      (Configuration.CyclicLine r ({0, 1, 3} : Finset (ZMod r)))).Connected := by
  have : NeZero r := ⟨by omega⟩
  let D : Finset (ZMod r) := {0, 1, 3}
  let G := Configuration.leviGraph (ZMod r) (Configuration.CyclicLine r D)
  have hreach_nat : ∀ n : ℕ, G.Reachable (Sum.inl (0 : ZMod r)) (Sum.inl (n : ZMod r)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let l : Configuration.CyclicLine r D := ⟨(n : ZMod r)⟩
      have h0 : (n : ZMod r) ∈ l := by
        rw [Configuration.CyclicLine.mem_iff, sub_self]
        exact Finset.mem_insert_self 0 {1, 3}
      have h1 : ((n + 1 : ℕ) : ZMod r) ∈ l := by
        rw [Configuration.CyclicLine.mem_iff]
        have hsub : ((n + 1 : ℕ) : ZMod r) - (n : ZMod r) = 1 := by push_cast; ring
        rw [hsub]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {3})
      exact ih.trans ((Configuration.leviGraph_adj_inl_inr.mpr h0).reachable.trans
        (Configuration.leviGraph_adj_inr_inl.mpr h1).reachable)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl 0, fun u ↦ ?_⟩
  rcases u with p | l
  · simpa using hreach_nat (ZMod.val p)
  · have hl : l.shift ∈ l := by
      rw [Configuration.CyclicLine.mem_iff, sub_self]
      exact Finset.mem_insert_self 0 {1, 3}
    have hrl : G.Reachable (Sum.inl (0 : ZMod r)) (Sum.inl l.shift) := by
      simpa using hreach_nat (ZMod.val l.shift)
    exact hrl.trans (Configuration.leviGraph_adj_inl_inr.mpr hl).reachable

private abbrev Cyclic013Line (r : ℕ) : Type :=
  Configuration.CyclicLine r ({0, 1, 3} : Finset (ZMod r))

private def cyclicDelAdj (r : ℕ) (p : ZMod r) (l : Cyclic013Line r) : Prop :=
  p ∈ l ∧ ¬ (p = 0 ∧ l = ⟨0⟩)

private instance instDecidableCyclicDelAdj (r : ℕ) (p : ZMod r) (l : Cyclic013Line r) :
    Decidable (cyclicDelAdj r p l) :=
  inferInstanceAs (Decidable (p ∈ l ∧ ¬ (p = 0 ∧ l = ⟨0⟩)))

private lemma cyclicDel_le_levi (r : ℕ) :
    bipGraph (cyclicDelAdj r) ≤ Configuration.leviGraph (ZMod r) (Cyclic013Line r) := by
  intro u v hadj
  rcases u with p | l <;> rcases v with p' | l'
  · exact False.elim hadj
  · exact Configuration.leviGraph_adj_inl_inr.mpr hadj.1
  · exact Configuration.leviGraph_adj_inr_inl.mpr hadj.1
  · exact False.elim hadj

private lemma six_le_length_isCycle_cyclic013 {r : ℕ} (hr : 7 ≤ r)
    {u : ZMod r ⊕ Cyclic013Line r}
    {w : (Configuration.leviGraph (ZMod r) (Cyclic013Line r)).Walk u u}
    (hw : w.IsCycle) : 6 ≤ w.length := by
  have hPL := cyclic013_partialLinear_of_seven_le hr
  have h4 : 4 ≤ w.length := Configuration.four_le_length_of_isCycle_leviGraph hw
  obtain ⟨k, hk⟩ := Configuration.even_length_walk_leviGraph_self w
  have hne4 : w.length ≠ 4 :=
    (Configuration.forall_isCycle_length_ne_four_leviGraph_iff_partialLinear.mpr hPL) u w hw
  omega

private lemma cyclicDel_cycle_six {r : ℕ} (hr : 7 ≤ r) (u : ZMod r ⊕ Cyclic013Line r)
    (w : (bipGraph (cyclicDelAdj r)).Walk u u) (hw : w.IsCycle) : 6 ≤ w.length := by
  let hom := SimpleGraph.Hom.ofLE (cyclicDel_le_levi r)
  have hw' : (w.map hom).IsCycle := hw.map Function.injective_id
  have h6 := six_le_length_isCycle_cyclic013 hr hw'
  rwa [SimpleGraph.Walk.length_map] at h6

private lemma cyclicDel_port_dist {r : ℕ} (hr : 7 ≤ r)
    (w : (bipGraph (cyclicDelAdj r)).Walk (Sum.inl 0) (Sum.inr ⟨0⟩)) :
    5 ≤ w.length := by
  have : NeZero r := ⟨by omega⟩
  let p := w.bypass
  let hom := SimpleGraph.Hom.ofLE (cyclicDel_le_levi r)
  let p' := p.map hom
  have hp'_path : p'.IsPath := w.bypass_isPath.map Function.injective_id
  have hnotMem : s(Sum.inr (⟨0⟩ : Cyclic013Line r), Sum.inl (0 : ZMod r)) ∉ p'.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, he, heq⟩ := hmem
    have he_id : Sym2.map hom e = e := congrFun Sym2.map_id e
    rw [he_id] at heq
    subst heq
    have hadj := p.edges_subset_edgeSet he
    exact hadj.2 ⟨rfl, rfl⟩
  have hadj₀ : (Configuration.leviGraph (ZMod r) (Cyclic013Line r)).Adj
      (Sum.inr ⟨0⟩) (Sum.inl 0) := by
    rw [Configuration.leviGraph_adj_inr_inl, Configuration.CyclicLine.mem_iff, sub_self]
    exact Finset.mem_insert_self 0 {1, 3}
  have hcyc : (SimpleGraph.Walk.cons hadj₀ p').IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff p' hadj₀).mpr ⟨hp'_path, hnotMem⟩
  have h6 := six_le_length_isCycle_cyclic013 hr hcyc
  have hbp : p.length ≤ w.length := w.length_bypass_le_length
  simp only [SimpleGraph.Walk.length_cons, p', SimpleGraph.Walk.length_map] at h6
  omega

private lemma cyclicDel_connected {r : ℕ} (hr : 7 ≤ r) :
    (bipGraph (cyclicDelAdj r)).Connected := by
  have : NeZero r := ⟨by omega⟩
  let H := bipGraph (cyclicDelAdj r)
  have hne1 : (1 : ZMod r) ≠ 0 := fun h ↦ by
    have := zmod_coe_inj_of_seven_le hr (a := 1) (b := 0) (by decide) (by decide)
      (by simpa using h)
    omega
  have hne2 : (-2 : ZMod r) ≠ 0 := fun h ↦ by
    have h2 : (2 : ZMod r) = 0 := by linear_combination -h
    have := zmod_coe_inj_of_seven_le hr (a := 2) (b := 0) (by decide) (by decide)
      (by simpa using h2)
    omega
  have hne3 : (-3 : ZMod r) ≠ 0 := fun h ↦ by
    have h3 : (3 : ZMod r) = 0 := by linear_combination -h
    have := zmod_coe_inj_of_seven_le hr (a := 3) (b := 0) (by decide) (by decide)
      (by simpa using h3)
    omega
  have he1 : H.Adj (Sum.inl 0) (Sum.inr ⟨-3⟩) := by
    refine ⟨?_, fun ⟨_, hl⟩ ↦ hne3 (congrArg Configuration.CyclicLine.shift hl)⟩
    rw [Configuration.CyclicLine.mem_iff]
    have hs : (0 : ZMod r) - (-3 : ZMod r) = 3 := by ring
    rw [hs]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3))
  have he2 : H.Adj (Sum.inr ⟨-3⟩) (Sum.inl (-2)) := by
    refine ⟨?_, fun ⟨hp, _⟩ ↦ hne2 hp⟩
    rw [Configuration.CyclicLine.mem_iff]
    have hs : (-2 : ZMod r) - (-3 : ZMod r) = 1 := by ring
    rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {3})
  have he3 : H.Adj (Sum.inl (-2)) (Sum.inr ⟨-2⟩) := by
    refine ⟨?_, fun ⟨hp, _⟩ ↦ hne2 hp⟩
    rw [Configuration.CyclicLine.mem_iff, sub_self]
    exact Finset.mem_insert_self 0 {1, 3}
  have he4 : H.Adj (Sum.inr ⟨-2⟩) (Sum.inl 1) := by
    refine ⟨?_, fun ⟨hp, _⟩ ↦ hne1 hp⟩
    rw [Configuration.CyclicLine.mem_iff]
    have hs : (1 : ZMod r) - (-2 : ZMod r) = 3 := by ring
    rw [hs]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3))
  have he5 : H.Adj (Sum.inl 1) (Sum.inr ⟨0⟩) := by
    refine ⟨?_, fun ⟨hp, _⟩ ↦ hne1 hp⟩
    rw [Configuration.CyclicLine.mem_iff, sub_zero]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {3})
  have hport : H.Reachable (Sum.inl 0) (Sum.inr ⟨0⟩) :=
    he1.reachable.trans (he2.reachable.trans
      (he3.reachable.trans (he4.reachable.trans he5.reachable)))
  have hadj_reach : ∀ {u v : ZMod r ⊕ Cyclic013Line r},
      (Configuration.leviGraph (ZMod r) (Cyclic013Line r)).Adj u v → H.Reachable u v := by
    intro u v hadj
    rcases u with p | l <;> rcases v with p' | l'
    · exact False.elim hadj
    · by_cases h0 : p = 0 ∧ l' = ⟨0⟩
      · rcases h0 with ⟨rfl, rfl⟩; exact hport
      · exact SimpleGraph.Adj.reachable ⟨Configuration.leviGraph_adj_inl_inr.mp hadj, h0⟩
    · by_cases h0 : p' = 0 ∧ l = ⟨0⟩
      · rcases h0 with ⟨rfl, rfl⟩; exact hport.symm
      · exact SimpleGraph.Adj.reachable ⟨Configuration.leviGraph_adj_inr_inl.mp hadj, h0⟩
    · exact False.elim hadj
  have hwalk_reach : ∀ {u v : ZMod r ⊕ Cyclic013Line r},
      (Configuration.leviGraph (ZMod r) (Cyclic013Line r)).Walk u v → H.Reachable u v := by
    intro u v w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hadj_reach hadj).trans ih
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl 0, fun u ↦ ?_⟩
  obtain ⟨w⟩ := (cyclic013_connected_of_seven_le hr).preconnected (Sum.inl 0) u
  exact hwalk_reach w

private def cyclicDelBlock {r : ℕ} (hr : 7 ≤ r) : TwoPortBlock := by
  have : NeZero r := ⟨by omega⟩
  have hcard3 : ({0, 1, 3} : Finset (ZMod r)).card = 3 := cyclic013_card_of_seven_le hr
  have hpt_all : ∀ p : ZMod r,
      (Finset.univ.filter fun l : Cyclic013Line r ↦ p ∈ l).card = 3 := by
    intro p
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Configuration.lineCount,
      Configuration.CyclicLine.lineCount_eq, hcard3]
  have hln_all : ∀ l : Cyclic013Line r,
      (Finset.univ.filter fun p : ZMod r ↦ p ∈ l).card = 3 := by
    intro l
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Configuration.pointCount,
      Configuration.CyclicLine.pointCount_eq, hcard3]
  have hmem00 : (0 : ZMod r) ∈ (⟨0⟩ : Cyclic013Line r) := by
    rw [Configuration.CyclicLine.mem_iff, sub_self]
    exact Finset.mem_insert_self 0 {1, 3}
  refine
    { Pt := ZMod r
      Ln := Cyclic013Line r
      adj := cyclicDelAdj r
      p₀ := 0
      l₀ := ⟨0⟩
      h_not_adj₀ := fun h ↦ h.2 ⟨rfl, rfl⟩
      h_pt_deg₀ := ?_
      h_pt_deg_ne := ?_
      h_ln_deg₀ := ?_
      h_ln_deg_ne := ?_
      h_conn := cyclicDel_connected hr
      h_port_dist := cyclicDel_port_dist hr
      h_cycle_six := cyclicDel_cycle_six hr }
  · have herase : (Finset.univ.filter (cyclicDelAdj r 0)) =
        (Finset.univ.filter fun l : Cyclic013Line r ↦ (0 : ZMod r) ∈ l).erase ⟨0⟩ := by
      ext l
      simp [cyclicDelAdj, and_comm]
    have hm : (⟨0⟩ : Cyclic013Line r) ∈
        Finset.univ.filter fun l : Cyclic013Line r ↦ (0 : ZMod r) ∈ l :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem00⟩
    rw [herase, Finset.card_erase_of_mem hm, hpt_all 0]
  · intro p hp
    have heq : (Finset.univ.filter (cyclicDelAdj r p)) =
        Finset.univ.filter fun l : Cyclic013Line r ↦ p ∈ l := by
      ext l
      simp [cyclicDelAdj, hp]
    rw [heq, hpt_all p]
  · have herase : (Finset.univ.filter (cyclicDelAdj r · ⟨0⟩)) =
        (Finset.univ.filter fun p : ZMod r ↦ p ∈ (⟨0⟩ : Cyclic013Line r)).erase 0 := by
      ext p
      simp [cyclicDelAdj, and_comm]
    have hm : (0 : ZMod r) ∈
        Finset.univ.filter fun p : ZMod r ↦ p ∈ (⟨0⟩ : Cyclic013Line r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem00⟩
    rw [herase, Finset.card_erase_of_mem hm, hln_all ⟨0⟩]
  · intro l hl
    have heq : (Finset.univ.filter (cyclicDelAdj r · l)) =
        Finset.univ.filter fun p : ZMod r ↦ p ∈ l := by
      ext p
      simp [cyclicDelAdj, hl]
    rw [heq, hln_all l]

private def mixedBlock (n : ℕ) {r : ℕ} (hr : 7 ≤ r) (k : ZMod (n + 1)) : TwoPortBlock :=
  if k = 0 then cyclicDelBlock hr else edhBlock

private lemma mixedBlock_zero (n : ℕ) {r : ℕ} (hr : 7 ≤ r) :
    mixedBlock n hr 0 = cyclicDelBlock hr := by
  simp [mixedBlock]

private lemma mixedBlock_of_ne_zero (n : ℕ) {r : ℕ} (hr : 7 ≤ r) {k : ZMod (n + 1)}
    (hk : k ≠ 0) : mixedBlock n hr k = edhBlock := by
  simp [mixedBlock, hk]

/-- For every `n ≥ 1` and `r ≥ 7`, gluing `n` copies of the edge-deleted Heawood graph and one
edge-deleted cyclic `r_3` block in a cycle yields a connected symmetric configuration on
`7 * n + r` points with at least `20 * n` triangles. -/
theorem exists_config_seven_mul_add {n r : ℕ} (hn : 1 ≤ n) (hr : 7 ≤ r) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ∀ p : P, ∀ l : L, Decidable (p ∈ l)),
      Fintype.card P = 7 * n + r ∧ IsConnectedSymmetricConfig P L ∧
      20 * n ≤ triangleCount P L := by
  have hm : 2 ≤ n + 1 := by omega
  have : NeZero (n + 1) := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  refine ⟨BlockChainPt (mixedBlock n hr), BlockChainLn (mixedBlock n hr),
    inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    isConnectedSymmetricConfig_blockChain hm (mixedBlock n hr), ?_⟩
  · rw [card_blockChainPt (mixedBlock n hr),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (n + 1)))]
    have h0 : Fintype.card (mixedBlock n hr 0).Pt = r := by
      rw [mixedBlock_zero]
      exact ZMod.card r
    have hne0 : ∀ k ∈ (Finset.univ : Finset (ZMod (n + 1))).erase 0,
        Fintype.card (mixedBlock n hr k).Pt = 7 := by
      intro k hk
      rw [mixedBlock_of_ne_zero n hr (Finset.ne_of_mem_erase hk)]
      exact ZMod.card 7
    rw [h0, Finset.sum_congr rfl hne0, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul]
    omega
  · rw [triangleCount_blockChain hm (mixedBlock n hr),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (n + 1)))]
    have hne0 : ∀ k ∈ (Finset.univ : Finset (ZMod (n + 1))).erase 0,
        Fintype.card (SimpleSixCycle (mixedBlock n hr k).graph) = 20 := by
      intro k hk
      rw [mixedBlock_of_ne_zero n hr (Finset.ne_of_mem_erase hk)]
      exact card_simpleSixCycle_edhBlock
    rw [Finset.sum_congr rfl hne0, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul]
    omega

/-- For every `n ≥ 1` and `r ≥ 7`, `20 * n ≤ maxTriangleCount (7 * n + r)`. -/
theorem twenty_mul_le_maxTriangleCount_seven_mul_add {n r : ℕ} (hn : 1 ≤ n) (hr : 7 ≤ r) :
    20 * n ≤ maxTriangleCount (7 * n + r) := by
  obtain ⟨P, L, _, _, _, _, hcard, hConn, htri⟩ := exists_config_seven_mul_add hn hr
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have hle := triangleCount_le_maxTriangleCount P L hConn.connected_leviGraph
  rw [hcard] at hle
  exact htri.trans hle

/-- For every `v ≥ 14`, decomposing `v = 7 * ((v - 7) / 7) + (7 + v % 7)` with remainder block size
in `{7, ..., 13}` yields `20 * ((v - 7) / 7) ≤ maxTriangleCount v`. -/
theorem maxTriangleCount_ge_of_fourteen_le {v : ℕ} (hv : 14 ≤ v) :
    20 * ((v - 7) / 7) ≤ maxTriangleCount v := by
  let n := (v - 7) / 7
  let r := 7 + v % 7
  have hn : 1 ≤ n := by omega
  have hr : 7 ≤ r := by omega
  have hv_eq : 7 * n + r = v := by omega
  simpa only [hv_eq] using twenty_mul_le_maxTriangleCount_seven_mul_add hn hr

end MixedCyclicChain

section AsymptoticBounds

private lemma eventually_maxTriangleCount_div_mem_Icc :
    ∀ᶠ v : ℕ in Filter.atTop, (maxTriangleCount v : ℝ) / (v : ℝ) ∈ Set.Icc (0 : ℝ) 3 := by
  refine Filter.eventually_atTop.mpr ⟨8, fun v hv ↦ ⟨?_, ?_⟩⟩
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
    have h3 : (maxTriangleCount v : ℝ) ≤ 3 * (v : ℝ) := by
      exact_mod_cast maxTriangleCount_le_three_mul hv
    exact (div_le_iff₀ hv_pos).mpr h3

/-- `v ↦ (maxTriangleCount v : ℝ) / v` is bounded above along `Filter.atTop`. -/
lemma isBoundedUnder_le_maxTriangleCount_div :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) :=
  Filter.isBoundedUnder_le_of_eventually_mem_Icc eventually_maxTriangleCount_div_mem_Icc

/-- `v ↦ (maxTriangleCount v : ℝ) / v` is bounded below along `Filter.atTop`. -/
lemma isBoundedUnder_ge_maxTriangleCount_div :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) :=
  Filter.isBoundedUnder_ge_of_eventually_mem_Icc eventually_maxTriangleCount_div_mem_Icc

/-- `v ↦ (maxTriangleCount v : ℝ) / v` is cobounded above along `Filter.atTop`. -/
lemma isCoboundedUnder_le_maxTriangleCount_div :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) :=
  Filter.isCoboundedUnder_le_of_eventually_mem_Icc eventually_maxTriangleCount_div_mem_Icc

/-- `v ↦ (maxTriangleCount v : ℝ) / v` is cobounded below along `Filter.atTop`. -/
lemma isCoboundedUnder_ge_maxTriangleCount_div :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_eventually_mem_Icc eventually_maxTriangleCount_div_mem_Icc

/-- For every `ε > 0`, there exists `v₀ ≥ 14` such that for every `v ≥ v₀` there is a connected
symmetric configuration `v_3` on `v` points satisfying `20 / 7 - ε ≤ t(C) / v`. -/
theorem exists_eventually_config_triangleCount_div_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ v₀ : ℕ, 14 ≤ v₀ ∧ ∀ v : ℕ, v₀ ≤ v →
      ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
        (_ : ∀ p : P, ∀ l : L, Decidable (p ∈ l)),
        Fintype.card P = v ∧ IsConnectedSymmetricConfig P L ∧
        (20 : ℝ) / 7 - ε ≤ (triangleCount P L : ℝ) / (v : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((260 : ℝ) / (7 * ε))
  refine ⟨max 14 N, le_max_left 14 N, fun v hv ↦ ?_⟩
  have hv14 : 14 ≤ v := (le_max_left 14 N).trans hv
  have hvN : N ≤ v := (le_max_right 14 N).trans hv
  let n := (v - 7) / 7
  let r := 7 + v % 7
  have hn : 1 ≤ n := by omega
  have hr : 7 ≤ r := by omega
  have hv_eq : 7 * n + r = v := by omega
  have h7n_ge : v ≤ 7 * n + 13 := by omega
  obtain ⟨P, L, iMem, iFP, iFL, iDec, hcard, hConn, htri⟩ := exists_config_seven_mul_add hn hr
  rw [hv_eq] at hcard
  refine ⟨P, L, iMem, iFP, iFL, iDec, hcard, hConn, ?_⟩
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hε7_pos : (0 : ℝ) < 7 * ε := by positivity
  have hv_real : (260 : ℝ) / (7 * ε) ≤ (v : ℝ) := hN.trans (Nat.cast_le.mpr hvN)
  have h260 : (260 : ℝ) ≤ (v : ℝ) * (7 * ε) := (div_le_iff₀ hε7_pos).mp hv_real
  have h7n_real : (v : ℝ) ≤ 7 * (n : ℝ) + 13 := by exact_mod_cast h7n_ge
  have htri_real : 20 * (n : ℝ) ≤ (triangleCount P L : ℝ) := by exact_mod_cast htri
  rw [le_div_iff₀ hv_pos]
  linarith

/-- For every `ε > 0`, there exists `v₀` such that for all `v ≥ v₀`,
`20 / 7 - ε ≤ (maxTriangleCount v : ℝ) / v`. -/
theorem exists_eventually_maxTriangleCount_div_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ v₀ : ℕ, ∀ v : ℕ, v₀ ≤ v →
      (20 : ℝ) / 7 - ε ≤ (maxTriangleCount v : ℝ) / (v : ℝ) := by
  obtain ⟨v₀, _, hv₀⟩ := exists_eventually_config_triangleCount_div_ge hε
  refine ⟨v₀, fun v hv ↦ ?_⟩
  obtain ⟨P, L, _, _, _, _, hcard, hConn, hge⟩ := hv₀ v hv
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have hle : (triangleCount P L : ℝ) ≤ (maxTriangleCount v : ℝ) := by
    have hnat := triangleCount_le_maxTriangleCount P L hConn.connected_leviGraph
    rw [hcard] at hnat
    exact_mod_cast hnat
  exact hge.trans (div_le_div_of_nonneg_right hle (Nat.cast_nonneg v))

/-- Asymptotic lower bound `20 / 7 ≤ liminf_{v → ∞} T(v) / v`. -/
theorem twenty_div_seven_le_liminf_maxTriangleCount_div :
    (20 : ℝ) / 7 ≤
      Filter.liminf (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) Filter.atTop := by
  set L := Filter.liminf (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) Filter.atTop
  by_contra hlt
  push Not at hlt
  have hε : 0 < ((20 : ℝ) / 7 - L) / 2 := by linarith
  obtain ⟨v₀, hv₀⟩ := exists_eventually_maxTriangleCount_div_ge hε
  have hev : ∀ᶠ v : ℕ in Filter.atTop,
      (maxTriangleCount v : ℝ) / (v : ℝ) ∈
        Set.Icc ((20 : ℝ) / 7 - ((20 : ℝ) / 7 - L) / 2) 3 := by
    refine Filter.eventually_atTop.mpr
      ⟨max 8 v₀, fun v hv ↦ ⟨hv₀ v ((le_max_right 8 v₀).trans hv), ?_⟩⟩
    have hv8 : 8 ≤ v := (le_max_left 8 v₀).trans hv
    have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
    have h3 : (maxTriangleCount v : ℝ) ≤ 3 * (v : ℝ) := by
      exact_mod_cast maxTriangleCount_le_three_mul hv8
    exact (div_le_iff₀ hv_pos).mpr h3
  have hle : (20 : ℝ) / 7 - ((20 : ℝ) / 7 - L) / 2 ≤ L :=
    Filter.le_liminf_of_eventually_mem_Icc hev
  linarith

/-- Ordering inequality `liminf_{v → ∞} T(v) / v ≤ limsup_{v → ∞} T(v) / v`. -/
theorem liminf_le_limsup_maxTriangleCount_div :
    Filter.liminf (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) Filter.atTop ≤
      Filter.limsup (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) Filter.atTop :=
  Filter.liminf_le_limsup_of_eventually_mem_Icc eventually_maxTriangleCount_div_mem_Icc

/-- Asymptotic upper bound `limsup_{v → ∞} T(v) / v ≤ 3`. -/
theorem limsup_maxTriangleCount_div_le_three :
    Filter.limsup (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) Filter.atTop ≤ 3 :=
  Filter.limsup_le_of_eventually_mem_Icc eventually_maxTriangleCount_div_mem_Icc

/-- Full asymptotic chain of inequalities for `T(v) / v`:
`20 / 7 ≤ liminf_{v → ∞} T(v) / v ≤ limsup_{v → ∞} T(v) / v ≤ 3`. -/
theorem asymptotic_maxTriangleCount_div_bounds :
    (20 : ℝ) / 7 ≤
        Filter.liminf (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) Filter.atTop ∧
      Filter.liminf (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) Filter.atTop ≤
        Filter.limsup (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) Filter.atTop ∧
      Filter.limsup (fun v : ℕ ↦ (maxTriangleCount v : ℝ) / (v : ℝ)) Filter.atTop ≤ 3 :=
  ⟨twenty_div_seven_le_liminf_maxTriangleCount_div,
    liminf_le_limsup_maxTriangleCount_div,
    limsup_maxTriangleCount_div_le_three⟩

end AsymptoticBounds

end Papers.arxiv_2108_06795

end
