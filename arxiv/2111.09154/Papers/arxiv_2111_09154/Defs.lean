module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Konda, David Grimsman, Jason Marden,
   "Execution Order Matters in Greedy Algorithms with Limited Information", arXiv:2111.09154,
   https://arxiv.org/abs/2111.09154. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Model and Communication Time Definitions (`arXiv:2111.09154`, Section 2)

Core mathematical definitions for Rohit Konda, David Grimsman, and Jason R. Marden,
*Execution Order Matters in Greedy Algorithms with Limited Information* (`arXiv:2111.09154`,
Section 2 `sec:model`):

## Main definitions

- `Papers.arxiv_2111_09154.IsOptimalProfile`: global maximizer of a multi-agent welfare function
  (Eq. `eq:opt`, `main.tex:127-129`).
- `Papers.arxiv_2111_09154.partialGreedyProfile`,
  `Papers.arxiv_2111_09154.IsGreedyProfile`: sequential greedy action profile under an agent
  ordering `π` with opt-out actions (Eq. `eq:choice_gre`, `main.tex:132-134`).
- `Papers.arxiv_2111_09154.commTime`, `Papers.arxiv_2111_09154.minCommTime`,
  `Papers.arxiv_2111_09154.maxCommTime`: communication time `T(G, π)`, best-order time
  `T_min(G)`, and worst-order time `T_max(G)` on an undirected communication graph `G`
  (Eqs. `eq:btord`, `eq:wtord`, `eq:gtexp`, `main.tex:140-151`).
- `Papers.arxiv_2111_09154.IsSpanningWalk`, `Papers.arxiv_2111_09154.minSpanningWalkLen`:
  spanning walks and minimum spanning walk edge-length (Eq. `eq:minspan`, `main.tex:147,361`).
- `Papers.arxiv_2111_09154.IsStronglyConnected`, `Papers.arxiv_2111_09154.dirDist`,
  `Papers.arxiv_2111_09154.dirCommTime`, `Papers.arxiv_2111_09154.dirMinCommTime`,
  `Papers.arxiv_2111_09154.dirMaxCommTime`: strong connectivity, directed shortest-path distance,
  and communication time characterizations on `Digraph V` (`main.tex:268-299`).

## Main results

- Monotonicity of `commTime`, `minCommTime`, and `maxCommTime` with respect to adding edges
  (`commTime_anti`, `minCommTime_anti`, `maxCommTime_anti`).
- Complete-graph characterization (`commTime_top`, `minCommTime_eq_maxCommTime_iff_eq_top`,
  Remark at `main.tex:144`).
- Directed distance API: triangle inequality, attainment by simple directed paths
  (`exists_isPath_length_eq_dirDist`), and length upper bound by longest simple path.
-/

public section

namespace Papers.arxiv_2111_09154

open SimpleGraph TauCeti

/-! ### Multi-Agent Decision Problem and Sequential Greedy Algorithm -/

section GreedyModel

variable {V : Type*} {A : V → Type*}

/-- A joint action profile `aOpt` is globally optimal for welfare `W` (Eq. `eq:opt`,
`main.tex:127-129`) if `W a ≤ W aOpt` for every joint action profile `a`. -/
def IsOptimalProfile (W : (∀ v : V, A v) → ℝ) (aOpt : ∀ v : V, A v) : Prop :=
  ∀ a : ∀ v : V, A v, W a ≤ W aOpt

theorem isOptimalProfile_iff (W : (∀ v : V, A v) → ℝ) (aOpt : ∀ v : V, A v) :
    IsOptimalProfile W aOpt ↔ ∀ a : ∀ v : V, A v, W a ≤ W aOpt := Iff.rfl

/-- Given an ordering `π : V ≃ Fin n`, a current profile `aGreedy`, opt-out actions `nullAction`,
an index `i : Fin n`, and a candidate action `x : A (π.symm i)` for the `i`-th agent, the reduced
profile in Eq. `eq:choice_gre` (`main.tex:133`) has agents before `i` playing `aGreedy`, agent `i`
playing `x`, and agents after `i` playing `nullAction`. -/
noncomputable def partialGreedyProfile {n : ℕ} (nullAction aGreedy : ∀ v : V, A v)
    (π : V ≃ Fin n) (i : Fin n) (x : A (π.symm i)) : ∀ v : V, A v := by
  classical
  exact fun v ↦
    if h : v = π.symm i then h ▸ x
    else if π v < i then aGreedy v
    else nullAction v

theorem partialGreedyProfile_self {n : ℕ} (nullAction aGreedy : ∀ v : V, A v)
    (π : V ≃ Fin n) (i : Fin n) (x : A (π.symm i)) :
    partialGreedyProfile nullAction aGreedy π i x (π.symm i) = x := by
  classical
  simp [partialGreedyProfile]

theorem partialGreedyProfile_of_lt {n : ℕ} (nullAction aGreedy : ∀ v : V, A v)
    (π : V ≃ Fin n) {i : Fin n} (x : A (π.symm i)) {v : V} (hv : π v < i) :
    partialGreedyProfile nullAction aGreedy π i x v = aGreedy v := by
  classical
  have hne : v ≠ π.symm i := fun h ↦ by simp [h] at hv
  simp [partialGreedyProfile, hne, hv]

theorem partialGreedyProfile_of_gt {n : ℕ} (nullAction aGreedy : ∀ v : V, A v)
    (π : V ≃ Fin n) {i : Fin n} (x : A (π.symm i)) {v : V} (hv : i < π v) :
    partialGreedyProfile nullAction aGreedy π i x v = nullAction v := by
  classical
  have hne : v ≠ π.symm i := fun h ↦ by simp [h] at hv
  have hnotlt : ¬ π v < i := not_lt.mpr (le_of_lt hv)
  simp [partialGreedyProfile, hne, hnotlt]

/-- A joint action profile `aGreedy` satisfies the sequential greedy rule under ordering
`π : V ≃ Fin n` with opt-out profile `nullAction` (Eq. `eq:choice_gre`, `main.tex:132-134`) if each
agent `π.symm i` maximizes `W` given the preceding agents' actions in `aGreedy` and the subsequent
agents opting out via `nullAction`. -/
def IsGreedyProfile {n : ℕ} (W : (∀ v : V, A v) → ℝ)
    (nullAction : ∀ v : V, A v) (π : V ≃ Fin n) (aGreedy : ∀ v : V, A v) : Prop :=
  ∀ (i : Fin n) (x : A (π.symm i)),
    W (partialGreedyProfile nullAction aGreedy π i x) ≤
      W (partialGreedyProfile nullAction aGreedy π i (aGreedy (π.symm i)))

theorem isGreedyProfile_iff {n : ℕ} (W : (∀ v : V, A v) → ℝ)
    (nullAction : ∀ v : V, A v) (π : V ≃ Fin n) (aGreedy : ∀ v : V, A v) :
    IsGreedyProfile W nullAction π aGreedy ↔
      ∀ (i : Fin n) (x : A (π.symm i)),
        W (partialGreedyProfile nullAction aGreedy π i x) ≤
          W (partialGreedyProfile nullAction aGreedy π i (aGreedy (π.symm i))) := Iff.rfl

end GreedyModel

/-! ### Undirected Communication Time -/

section UndirectedCommTime

variable {V W : Type*}

/-- Communication time `T(G, π)` for executing the greedy algorithm on an undirected graph `G`
under agent ordering `π : V ≃ Fin n` (Eq. `eq:gtexp`, `main.tex:150`). Because Mathlib's
`G.dist u v` counts edges along a shortest path (`|p| - 1` where `|p|` is the vertex count), this
matches Eq. `eq:gtexp` directly. -/
noncomputable def commTime {n : ℕ} (G : SimpleGraph V) (π : V ≃ Fin n) : ℕ :=
  ∑ i : Fin (n - 1), G.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩)

theorem commTime_eq_sum {n : ℕ} (G : SimpleGraph V) (π : V ≃ Fin n) :
    commTime G π =
      ∑ i : Fin (n - 1), G.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) := by
  rfl

/-- Best-order communication time `T_min(G) = min_π T(G, π)` (Eq. `eq:btord`, `main.tex:141`). -/
noncomputable def minCommTime [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (commTime G : (V ≃ Fin (Fintype.card V)) → ℕ))

/-- Worst-order communication time `T_max(G) = max_π T(G, π)` (Eq. `eq:wtord`, `main.tex:142`). -/
noncomputable def maxCommTime [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup (Set.range (commTime G : (V ≃ Fin (Fintype.card V)) → ℕ))

theorem commTime_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (G : SimpleGraph V) (π : V ≃ Fin n) :
    commTime G π = 0 :=
  Finset.sum_eq_zero fun i _ ↦ (by have := i.isLt; omega : False).elim

theorem minCommTime_le [Fintype V] (G : SimpleGraph V) (π : V ≃ Fin (Fintype.card V)) :
    minCommTime G ≤ commTime G π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem exists_commTime_eq_minCommTime [Fintype V] (G : SimpleGraph V) :
    ∃ π : V ≃ Fin (Fintype.card V), commTime G π = minCommTime G := by
  have hne : (Set.range (commTime G : (V ≃ Fin (Fintype.card V)) → ℕ)).Nonempty :=
    ⟨commTime G (Fintype.equivFin V), Fintype.equivFin V, rfl⟩
  exact Nat.sInf_mem hne

theorem le_maxCommTime [Fintype V] (G : SimpleGraph V) (π : V ≃ Fin (Fintype.card V)) :
    commTime G π ≤ maxCommTime G := by
  have hfin : (Set.range (commTime G : (V ≃ Fin (Fintype.card V)) → ℕ)).Finite :=
    Set.finite_range _
  exact le_csSup hfin.bddAbove ⟨π, rfl⟩

theorem exists_commTime_eq_maxCommTime [Fintype V] (G : SimpleGraph V) :
    ∃ π : V ≃ Fin (Fintype.card V), commTime G π = maxCommTime G := by
  have hne : (Set.range (commTime G : (V ≃ Fin (Fintype.card V)) → ℕ)).Nonempty :=
    ⟨commTime G (Fintype.equivFin V), Fintype.equivFin V, rfl⟩
  have hfin : (Set.range (commTime G : (V ≃ Fin (Fintype.card V)) → ℕ)).Finite :=
    Set.finite_range _
  exact Nat.sSup_mem hne hfin.bddAbove

theorem minCommTime_le_maxCommTime [Fintype V] (G : SimpleGraph V) :
    minCommTime G ≤ maxCommTime G := by
  obtain ⟨π, hπ⟩ := exists_commTime_eq_minCommTime G
  rw [← hπ]
  exact le_maxCommTime G π

theorem commTime_anti {n : ℕ} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (hconn : G₁.Connected) (π : V ≃ Fin n) :
    commTime G₂ π ≤ commTime G₁ π := by
  unfold commTime
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hreach : G₁.Reachable (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) :=
    hconn _ _
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  let hp' : G₂.Walk (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) :=
    p.map (SimpleGraph.Hom.ofLE hle)
  calc
    G₂.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩)
        ≤ hp'.length := SimpleGraph.dist_le hp'
    _ = p.length := SimpleGraph.Walk.length_map _ _
    _ = G₁.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) := hp

theorem minCommTime_anti [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (hconn : G₁.Connected) : minCommTime G₂ ≤ minCommTime G₁ := by
  obtain ⟨π, hπ⟩ := exists_commTime_eq_minCommTime G₁
  calc
    minCommTime G₂ ≤ commTime G₂ π := minCommTime_le G₂ π
    _ ≤ commTime G₁ π := commTime_anti hle hconn π
    _ = minCommTime G₁ := hπ

theorem maxCommTime_anti [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (hconn : G₁.Connected) : maxCommTime G₂ ≤ maxCommTime G₁ := by
  obtain ⟨π, hπ⟩ := exists_commTime_eq_maxCommTime G₂
  calc
    maxCommTime G₂ = commTime G₂ π := hπ.symm
    _ ≤ commTime G₁ π := commTime_anti hle hconn π
    _ ≤ maxCommTime G₁ := le_maxCommTime G₁ π

theorem commTime_iso {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (π : W ≃ Fin n) :
    commTime G (e.toEquiv.trans π) = commTime H π := by
  unfold commTime
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (e.toEquiv.trans π).symm ⟨i.val, by omega⟩ = e.symm (π.symm ⟨i.val, by omega⟩) := rfl
  have h2 : (e.toEquiv.trans π).symm ⟨i.val + 1, by omega⟩ =
      e.symm (π.symm ⟨i.val + 1, by omega⟩) := rfl
  rw [h1, h2]
  exact e.symm.dist_eq _ _

private theorem commTime_finCongr {m n : ℕ} (h : m = n) (G : SimpleGraph V) (π : V ≃ Fin m) :
    commTime G (π.trans (finCongr h)) = commTime G π := by
  subst h
  rfl

theorem minCommTime_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : minCommTime G = minCommTime H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := exists_commTime_eq_minCommTime H
    let π' : V ≃ Fin (Fintype.card V) := (e.toEquiv.trans π).trans (finCongr hcard.symm)
    have hcomm : commTime G π' = commTime H π := by
      rw [commTime_finCongr hcard.symm, commTime_iso e π]
    rw [← hπ, ← hcomm]
    exact minCommTime_le G π'
  · obtain ⟨π, hπ⟩ := exists_commTime_eq_minCommTime G
    let π' : W ≃ Fin (Fintype.card W) := (e.symm.toEquiv.trans π).trans (finCongr hcard)
    have hcomm : commTime H π' = commTime G π := by
      rw [commTime_finCongr hcard, commTime_iso e.symm π]
    rw [← hπ, ← hcomm]
    exact minCommTime_le H π'

theorem maxCommTime_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : maxCommTime G = maxCommTime H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := exists_commTime_eq_maxCommTime G
    let π' : W ≃ Fin (Fintype.card W) := (e.symm.toEquiv.trans π).trans (finCongr hcard)
    have hcomm : commTime H π' = commTime G π := by
      rw [commTime_finCongr hcard, commTime_iso e.symm π]
    rw [← hπ, ← hcomm]
    exact le_maxCommTime H π'
  · obtain ⟨π, hπ⟩ := exists_commTime_eq_maxCommTime H
    let π' : V ≃ Fin (Fintype.card V) := (e.toEquiv.trans π).trans (finCongr hcard.symm)
    have hcomm : commTime G π' = commTime H π := by
      rw [commTime_finCongr hcard.symm, commTime_iso e π]
    rw [← hπ, ← hcomm]
    exact le_maxCommTime G π'

/-- Every ordering on the complete graph `⊤` has communication time `n - 1`
(Remark at `main.tex:144`). -/
theorem commTime_top {n : ℕ} (π : V ≃ Fin n) :
    commTime (⊤ : SimpleGraph V) π = n - 1 := by
  unfold commTime
  have hterm : ∀ i : Fin (n - 1),
      (⊤ : SimpleGraph V).dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) = 1 := by
    intro i
    rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.top_adj]
    intro heq
    have h := π.symm.injective heq
    have hv : i.val = i.val + 1 := congrArg Fin.val h
    omega
  simp [hterm]

theorem minCommTime_top [Fintype V] :
    minCommTime (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  obtain ⟨π, hπ⟩ := exists_commTime_eq_minCommTime (⊤ : SimpleGraph V)
  rw [← hπ, commTime_top]

theorem maxCommTime_top [Fintype V] :
    maxCommTime (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  obtain ⟨π, hπ⟩ := exists_commTime_eq_maxCommTime (⊤ : SimpleGraph V)
  rw [← hπ, commTime_top]

/-- Lower bound `n - 1 ≤ commTime G π` for any connected graph `G` (`main.tex:144,159`). -/
theorem card_sub_one_le_commTime {n : ℕ} {G : SimpleGraph V} (hconn : G.Connected)
    (π : V ≃ Fin n) : n - 1 ≤ commTime G π := by
  calc
    n - 1 = commTime (⊤ : SimpleGraph V) π := (commTime_top π).symm
    _ ≤ commTime G π := commTime_anti le_top hconn π

/-- Among connected graphs `G`, every ordering achieves the same communication time if and only if
`G` is the complete graph `⊤` (Remark at `main.tex:144`). -/
theorem minCommTime_eq_maxCommTime_iff_eq_top [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : minCommTime G = maxCommTime G ↔ G = ⊤ := by
  classical
  constructor
  · intro heq
    have hconst : ∀ π₁ π₂ : V ≃ Fin (Fintype.card V), commTime G π₁ = commTime G π₂ := by
      intro π₁ π₂
      have h1 : minCommTime G ≤ commTime G π₁ := minCommTime_le G π₁
      have h2 : commTime G π₁ ≤ maxCommTime G := le_maxCommTime G π₁
      have h3 : minCommTime G ≤ commTime G π₂ := minCommTime_le G π₂
      have h4 : commTime G π₂ ≤ maxCommTime G := le_maxCommTime G π₂
      omega
    by_cases hcard : Fintype.card V ≤ 2
    · ext u v
      simp only [SimpleGraph.top_adj]
      constructor
      · exact fun h ↦ h.ne
      · intro huv
        obtain ⟨p, hp⟩ := hconn.exists_isPath u v
        have hlen : p.length ≤ 1 := by
          have hnodup := hp.support_nodup
          have hsub : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
          rw [List.toFinset_card_of_nodup hnodup, Walk.length_support] at hsub
          omega
        cases p with
        | nil => exact (huv rfl).elim
        | @cons a b c hab rest =>
          cases rest with
          | nil => exact hab
          | cons _ _ => simp at hlen
    · push Not at hcard
      -- For `|V| ≥ 3`, swapping the first two vertices in an ordering shows
      -- `G.dist a c = G.dist b c` for all pairwise distinct `a, b, c`.
      have hdist_eq : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → G.dist a c = G.dist b c := by
        intro a b c hab hac hbc
        let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
        -- Build an ordering π with π.symm 0 = a, π.symm 1 = b, π.symm 2 = c.
        have h0lt : 0 < Fintype.card V := by omega
        have h1lt : 1 < Fintype.card V := by omega
        have h2lt : 2 < Fintype.card V := by omega
        let i0 : Fin (Fintype.card V) := ⟨0, h0lt⟩
        let i1 : Fin (Fintype.card V) := ⟨1, h1lt⟩
        let i2 : Fin (Fintype.card V) := ⟨2, h2lt⟩
        let e1 : V ≃ Fin (Fintype.card V) := e0.trans (Equiv.swap (e0 a) i0)
        have he1a : e1 a = i0 := by simp [e1]
        have he1b_ne : e1 b ≠ i0 := by
          intro h; exact hab (e1.injective (he1a.trans h.symm))
        let e2 : V ≃ Fin (Fintype.card V) := e1.trans (Equiv.swap (e1 b) i1)
        have he2a : e2 a = i0 := by
          simp only [e2, Equiv.trans_apply, he1a]
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm he1b_ne) (by simp [i0, i1])
        have he2b : e2 b = i1 := by simp [e2]
        have he2c_ne0 : e2 c ≠ i0 := fun h ↦ hac (e2.injective (he2a.trans h.symm))
        have he2c_ne1 : e2 c ≠ i1 := fun h ↦ hbc (e2.injective (he2b.trans h.symm))
        let π₁ : V ≃ Fin (Fintype.card V) := e2.trans (Equiv.swap (e2 c) i2)
        have hπ₁a : π₁.symm i0 = a := by
          rw [Equiv.symm_apply_eq]
          simp only [π₁, Equiv.trans_apply, he2a]
          exact (Equiv.swap_apply_of_ne_of_ne (Ne.symm he2c_ne0)
            (by simp [Fin.ext_iff, i0, i2])).symm
        have hπ₁b : π₁.symm i1 = b := by
          rw [Equiv.symm_apply_eq]
          simp only [π₁, Equiv.trans_apply, he2b]
          exact (Equiv.swap_apply_of_ne_of_ne (Ne.symm he2c_ne1)
            (by simp [Fin.ext_iff, i1, i2])).symm
        have hπ₁c : π₁.symm i2 = c := by
          rw [Equiv.symm_apply_eq]
          simp [π₁]
        let π₂ : V ≃ Fin (Fintype.card V) := π₁.trans (Equiv.swap i0 i1)
        have hdiff := hconst π₁ π₂
        unfold commTime at hdiff
        -- Compare sums term by term: only `i = 1` differs between `π₁` and `π₂`!
        let j0 : Fin (Fintype.card V - 1) := ⟨0, by omega⟩
        let j1 : Fin (Fintype.card V - 1) := ⟨1, by omega⟩
        have hj01 : j0 ≠ j1 := by simp [j0, j1]
        have hrest : ∀ j : Fin (Fintype.card V - 1), j ≠ j0 → j ≠ j1 →
            G.dist (π₁.symm ⟨j.val, by omega⟩) (π₁.symm ⟨j.val + 1, by omega⟩) =
            G.dist (π₂.symm ⟨j.val, by omega⟩) (π₂.symm ⟨j.val + 1, by omega⟩) := by
          intro j hne0 hne1
          have hv : 2 ≤ j.val := by
            have h0' : j.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
            have h1' : j.val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
            omega
          have hs1 : π₂.symm ⟨j.val, by omega⟩ = π₁.symm ⟨j.val, by omega⟩ := by
            simp only [π₂, Equiv.symm_trans_apply, Equiv.symm_swap]
            rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff, i0, i1] <;> omega
          have hs2 : π₂.symm ⟨j.val + 1, by omega⟩ = π₁.symm ⟨j.val + 1, by omega⟩ := by
            simp only [π₂, Equiv.symm_trans_apply, Equiv.symm_swap]
            rw [Equiv.swap_apply_of_ne_of_ne]
            · simp [Fin.ext_iff, i0]
            · simp [Fin.ext_iff, i1]; omega
          rw [hs1, hs2]
        have hsum1 : ∑ j : Fin (Fintype.card V - 1),
              G.dist (π₁.symm ⟨j.val, by omega⟩) (π₁.symm ⟨j.val + 1, by omega⟩) =
            G.dist (π₁.symm i0) (π₁.symm i1) + G.dist (π₁.symm i1) (π₁.symm i2) +
              ∑ j ∈ (Finset.univ.erase j0).erase j1,
                G.dist (π₁.symm ⟨j.val, by omega⟩) (π₁.symm ⟨j.val + 1, by omega⟩) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
          simp [j0, j1, i0, i1, i2, add_assoc]
        have hsum2 : ∑ j : Fin (Fintype.card V - 1),
              G.dist (π₂.symm ⟨j.val, by omega⟩) (π₂.symm ⟨j.val + 1, by omega⟩) =
            G.dist (π₂.symm i0) (π₂.symm i1) + G.dist (π₂.symm i1) (π₂.symm i2) +
              ∑ j ∈ (Finset.univ.erase j0).erase j1,
                G.dist (π₂.symm ⟨j.val, by omega⟩) (π₂.symm ⟨j.val + 1, by omega⟩) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
          simp [j0, j1, i0, i1, i2, add_assoc]
        have htail : ∑ j ∈ (Finset.univ.erase j0).erase j1,
              G.dist (π₁.symm ⟨j.val, by omega⟩) (π₁.symm ⟨j.val + 1, by omega⟩) =
            ∑ j ∈ (Finset.univ.erase j0).erase j1,
              G.dist (π₂.symm ⟨j.val, by omega⟩) (π₂.symm ⟨j.val + 1, by omega⟩) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          exact hrest j hj.2.1 hj.1
        have hπ₂0 : π₂.symm i0 = b := by
          simp [π₂, hπ₁b]
        have hπ₂1 : π₂.symm i1 = a := by
          simp [π₂, hπ₁a]
        have hπ₂2 : π₂.symm i2 = c := by
          simp only [π₂, Equiv.symm_trans_apply, Equiv.symm_swap]
          rw [Equiv.swap_apply_of_ne_of_ne (by simp [i0, i2]) (by simp [i1, i2]), hπ₁c]
        rw [hsum1, hsum2, htail, hπ₁a, hπ₁b, hπ₁c, hπ₂0, hπ₂1, hπ₂2,
          SimpleGraph.dist_comm (u := b) (v := a)] at hdiff
        omega
      -- Every pair of distinct vertices has the same distance as some adjacent pair, hence `1`.
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne V
      obtain ⟨p, hp⟩ := hconn.exists_isPath x₀ y₀
      have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne hxy₀
      have hadj0 : G.Adj x₀ p.snd := p.adj_snd hnotnil
      have hdist1 : G.dist x₀ p.snd = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj0
      have hall_one : ∀ u v : V, u ≠ v → G.dist u v = 1 := by
        intro u v huv
        have hconst_pair : ∀ x y z w : V, x ≠ y → z ≠ w → G.dist x y = G.dist z w := by
          intro x y z w hxy hzw
          by_cases hxz : x = z
          · subst hxz
            by_cases hyw : y = w
            · subst hyw; rfl
            · rw [SimpleGraph.dist_comm (u := x), SimpleGraph.dist_comm (u := x)]
              exact hdist_eq y w x hyw hxy.symm hzw.symm
          · by_cases hyz : y = z
            · subst hyz
              by_cases hxw : x = w
              · subst hxw; exact SimpleGraph.dist_comm
              · rw [SimpleGraph.dist_comm (u := y) (v := w)]
                exact hdist_eq x w y hxw hxy hzw.symm
            · have h1 : G.dist x y = G.dist z y := hdist_eq x z y hxz hxy (Ne.symm hyz)
              by_cases hyw : y = w
              · subst hyw; rw [h1, SimpleGraph.dist_comm]
              · rw [h1, SimpleGraph.dist_comm (u := z) (v := y),
                  SimpleGraph.dist_comm (u := z) (v := w)]
                exact hdist_eq y w z hyw hyz hzw.symm
        rw [hconst_pair u v x₀ p.snd huv hadj0.ne, hdist1]
      ext u v
      simp only [SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.ne, fun huv ↦ SimpleGraph.dist_eq_one_iff_adj.mp (hall_one u v huv)⟩
  · rintro rfl
    rw [minCommTime_top, maxCommTime_top]

/-- A walk `w` on `G` is a *spanning walk* if its vertex support contains every vertex of `V`
(`main.tex:147`). -/
def IsSpanningWalk {G : SimpleGraph V} {u v : V} (w : G.Walk u v) : Prop :=
  ∀ x : V, x ∈ w.support

theorem isSpanningWalk_iff {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    IsSpanningWalk w ↔ ∀ x : V, x ∈ w.support := Iff.rfl

/-- The minimum edge-length of a spanning walk on `G` (`main.tex:147,361`). Note that
`main.tex:361` abuses `|γ|` for edge count when relating `T_min(G)` to `2|E| - diam(T)`. -/
noncomputable def minSpanningWalkLen (G : SimpleGraph V) : ℕ :=
  sInf {L : ℕ | ∃ (u v : V) (w : G.Walk u v), IsSpanningWalk w ∧ w.length = L}

theorem minSpanningWalkLen_le {G : SimpleGraph V} {u v : V} {w : G.Walk u v}
    (hw : IsSpanningWalk w) : minSpanningWalkLen G ≤ w.length :=
  Nat.sInf_le ⟨u, v, w, hw, rfl⟩

theorem exists_spanningWalk_length_eq_minSpanningWalkLen {G : SimpleGraph V}
    (hex : ∃ (u v : V) (w : G.Walk u v), IsSpanningWalk w) :
    ∃ (u v : V) (w : G.Walk u v), IsSpanningWalk w ∧ w.length = minSpanningWalkLen G := by
  obtain ⟨u, v, w, hw⟩ := hex
  have hne : {L : ℕ | ∃ (u v : V) (w : G.Walk u v), IsSpanningWalk w ∧ w.length = L}.Nonempty :=
    ⟨w.length, u, v, w, hw, rfl⟩
  exact Nat.sInf_mem hne

end UndirectedCommTime

/-! ### Directed Communication Graphs (`Digraph V`) -/

section DirectedCommTime

variable {V : Type*}

/-- A directed graph `D : Digraph V` is *strongly connected* if every vertex is reachable from
every other vertex along directed edges (`main.tex:290,422`). This agrees with
`TauCeti`'s `Digraph.isStronglyConnected_iff` on `D.AdjHom`. -/
def IsStronglyConnected (D : Digraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen D.Adj u v

theorem isStronglyConnected_iff (D : Digraph V) :
    IsStronglyConnected D ↔ ∀ u v : V, Relation.ReflTransGen D.Adj u v := Iff.rfl

theorem isStronglyConnected_iff_quiver (D : Digraph V) :
    IsStronglyConnected D ↔ @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ :=
  (Digraph.isStronglyConnected_iff (D := D)).symm

theorem isStronglyConnected_iff_nonempty_arrowWalk (D : Digraph V) :
    IsStronglyConnected D ↔ ∀ u v : V, Nonempty (ArrowWalk D.AdjHom u v) := by
  simp only [IsStronglyConnected, Digraph.nonempty_arrowWalk_iff_reflTransGen]

/-- Shortest directed path edge-length from `u` to `v` in `D : Digraph V` (`0` if unreachable). -/
noncomputable def dirDist (D : Digraph V) (u v : V) : ℕ :=
  sInf {L : ℕ | ∃ w : ArrowWalk D.AdjHom u v, w.length = L}

theorem dirDist_le {D : Digraph V} {u v : V} (w : ArrowWalk D.AdjHom u v) :
    dirDist D u v ≤ w.length :=
  Nat.sInf_le ⟨w, rfl⟩

theorem dirDist_self (D : Digraph V) (u : V) : dirDist D u u = 0 :=
  Nat.eq_zero_of_le_zero (dirDist_le (ArrowWalk.nil (Q := D.AdjHom) u))

theorem dirDist_le_one_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) :
    dirDist D u v ≤ 1 := by
  let w : ArrowWalk D.AdjHom u v := (ArrowWalk.nil (Q := D.AdjHom) u).cons ⟨h⟩
  have hlen : w.length = 1 := rfl
  exact hlen ▸ dirDist_le w

theorem exists_arrowWalk_length_eq_dirDist {D : Digraph V} {u v : V}
    (hr : Relation.ReflTransGen D.Adj u v) :
    ∃ w : ArrowWalk D.AdjHom u v, w.length = dirDist D u v := by
  have hne : {L : ℕ | ∃ w : ArrowWalk D.AdjHom u v, w.length = L}.Nonempty := by
    obtain ⟨w⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := D)).mpr hr
    exact ⟨w.length, w, rfl⟩
  exact Nat.sInf_mem hne

theorem dirDist_triangle {D : Digraph V} {u v w : V}
    (huv : Relation.ReflTransGen D.Adj u v) (hvw : Relation.ReflTransGen D.Adj v w) :
    dirDist D u w ≤ dirDist D u v + dirDist D v w := by
  obtain ⟨p, hp⟩ := exists_arrowWalk_length_eq_dirDist huv
  obtain ⟨q, hq⟩ := exists_arrowWalk_length_eq_dirDist hvw
  calc
    dirDist D u w ≤ (p.comp q).length := dirDist_le (p.comp q)
    _ = p.length + q.length := @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u v p w q
    _ = dirDist D u v + dirDist D v w := by rw [hp, hq]

theorem dirDist_pos_of_ne {D : Digraph V} {u v : V}
    (hr : Relation.ReflTransGen D.Adj u v) (hne : u ≠ v) :
    0 < dirDist D u v := by
  obtain ⟨p, hp⟩ := exists_arrowWalk_length_eq_dirDist hr
  rw [← hp]
  cases p with
  | nil => exact (hne rfl).elim
  | cons p' e => simp

theorem dirDist_eq_one_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) (hne : u ≠ v) :
    dirDist D u v = 1 :=
  le_antisymm (dirDist_le_one_of_adj h)
    (dirDist_pos_of_ne (Relation.ReflTransGen.single h) hne)

/-- Any directed walk can be shortened to a simple directed path (`ArrowWalk.IsPath`) of no greater
length. -/
theorem exists_isPath_length_le {D : Digraph V} {u v : V} (w : ArrowWalk D.AdjHom u v) :
    ∃ p : ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length ≤ w.length := by
  classical
  -- Induct on the walk length `k` via strong induction.
  suffices ∀ k : ℕ, ∀ (w : ArrowWalk D.AdjHom u v), w.length = k →
      ∃ p : ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length ≤ k from this w.length w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hlen
    by_cases hp : w.IsPath
    · exact ⟨w, hp, le_of_eq hlen⟩
    · rw [ArrowWalk.isPath_def] at hp
      -- `w.vertices` has a repeated vertex; excise the loop to obtain a strictly shorter walk.
      have hnotnodup : ¬ w.vertices.Nodup := hp
      obtain ⟨l₁, x, l₂, l₃, hsplit⟩ :
          ∃ l₁ x l₂ l₃, w.vertices = l₁ ++ x :: l₂ ++ x :: l₃ := by
        have aux : ∀ l : List V, ¬ l.Nodup →
            ∃ l₁ x l₂ l₃, l = l₁ ++ x :: l₂ ++ x :: l₃ := by
          intro l
          induction l with
          | nil => intro h; exact (h List.nodup_nil).elim
          | cons a t iht =>
            intro h
            rw [List.nodup_cons] at h
            by_cases ha : a ∈ t
            · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem ha
              exact ⟨[], a, l₂, l₃, rfl⟩
            · have ht : ¬ t.Nodup := fun ht' ↦ h ⟨ha, ht'⟩
              obtain ⟨l₁, x, l₂, l₃, rfl⟩ := iht ht
              exact ⟨a :: l₁, x, l₂, l₃, rfl⟩
        exact aux w.vertices hnotnodup
      let l' : List V := l₁ ++ x :: l₃
      have hchain : w.vertices.IsChain D.Adj := Digraph.isChain_vertices w
      have hchain' : l'.IsChain D.Adj := by
        rw [hsplit] at hchain
        have hchain_split : ((l₁ ++ x :: l₂) ++ x :: l₃).IsChain D.Adj := by
          simpa [List.append_assoc] using hchain
        have h1 : (l₁ ++ x :: l₂).IsChain D.Adj := List.IsChain.left_of_append hchain_split
        have hleft : (l₁ ++ [x]).IsChain D.Adj := by
          have : ((l₁ ++ [x]) ++ l₂).IsChain D.Adj := by simpa [List.append_assoc] using h1
          exact List.IsChain.left_of_append this
        have hright : (x :: l₃).IsChain D.Adj := List.IsChain.right_of_append hchain_split
        cases l₁ with
        | nil => simpa [l'] using hright
        | cons a t =>
          have hcons_eq : l' = (a :: t) ++ (x :: l₃) := rfl
          have h1' : (a :: t).IsChain D.Adj := List.IsChain.left_of_append hleft
          have hrel : D.Adj ((a :: t).getLast (List.cons_ne_nil a t)) x := by
            have ⟨_, _, hbridge⟩ := List.isChain_append.mp hleft
            exact hbridge ((a :: t).getLast (List.cons_ne_nil a t))
              (List.getLast?_eq_some_getLast (List.cons_ne_nil a t)) x rfl
          rw [hcons_eq]
          exact List.isChain_append.mpr ⟨h1', hright, fun y hy z hz ↦ by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hy
            cases hy
            cases hz
            exact hrel⟩
      have hhead : l'.head? = some u := by
        have hwhead : w.vertices.head? = some u := by
          rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
          rfl
        rw [hsplit] at hwhead
        cases l₁ with
        | nil => simpa [l'] using hwhead
        | cons a t => simpa [l'] using hwhead
      have hlast : l'.getLast? = some v := by
        have hwlast : w.vertices.getLast? = some v := ArrowWalk.vertices_getLast? w
        rw [hsplit] at hwlast
        have hne : (x :: l₃) ≠ [] := List.cons_ne_nil _ _
        have h1 : (l₁ ++ x :: l₂ ++ x :: l₃).getLast? = (x :: l₃).getLast? := by
          rw [List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp),
            List.getLast?_append_of_ne_nil _ hne]
        have h2 : (l₁ ++ x :: l₃).getLast? = (x :: l₃).getLast? :=
          List.getLast?_append_of_ne_nil _ hne
        rw [h2, ← h1]
        exact hwlast
      let w' : ArrowWalk D.AdjHom u v :=
        (Digraph.arrowWalkEquiv D u v).symm ⟨l', hchain', hhead, hlast⟩
      have hw'_verts : w'.vertices = l' := Digraph.vertices_arrowWalkEquiv_symm_apply _
      have hw_vlen : w.vertices.length = w.length + 1 := by
        rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
          ArrowWalk.length_arrows]
      have hw'_vlen : w'.vertices.length = w'.length + 1 := by
        rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
          ArrowWalk.length_arrows]
      have hlt : w'.length < k := by
        have hvlt : l'.length < w.vertices.length := by
          rw [hsplit]
          simp [l']
        rw [← hw'_verts, hw'_vlen, hw_vlen, hlen] at hvlt
        omega
      obtain ⟨p, hp_path, hp_len⟩ := ih w'.length hlt w' rfl
      exact ⟨p, hp_path, le_trans hp_len (le_of_lt hlt)⟩

/-- Every shortest directed walk between reachable vertices is attained by a simple path. -/
theorem exists_isPath_length_eq_dirDist {D : Digraph V} {u v : V}
    (hr : Relation.ReflTransGen D.Adj u v) :
    ∃ p : ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length = dirDist D u v := by
  obtain ⟨w, hw⟩ := exists_arrowWalk_length_eq_dirDist hr
  obtain ⟨p, hp_path, hp_le⟩ := exists_isPath_length_le w
  exact ⟨p, hp_path, le_antisymm (hp_le.trans (le_of_eq hw)) (dirDist_le p)⟩

/-- Any simple directed path on a finite vertex set has edge-length at most `|V| - 1`. -/
theorem ArrowWalk.IsPath.length_le_card_sub_one [Fintype V] {D : Digraph V} {u v : V}
    {p : ArrowWalk D.AdjHom u v} (hp : p.IsPath) :
    p.length ≤ Fintype.card V - 1 := by
  classical
  have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
  have hcard : p.vertices.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hnodup, ArrowWalk.vertices_eq_cons_map_target_arrows,
    List.length_cons, List.length_map, ArrowWalk.length_arrows] at hcard
  omega

/-- Communication time `T(G_dir, π)` for a directed graph `D : Digraph V` and ordering
`π : V ≃ Fin n` (`main.tex:288-296,414,424`). -/
noncomputable def dirCommTime {n : ℕ} (D : Digraph V) (π : V ≃ Fin n) : ℕ :=
  ∑ i : Fin (n - 1),
    dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩)

theorem dirCommTime_eq_sum {n : ℕ} (D : Digraph V) (π : V ≃ Fin n) :
    dirCommTime D π =
      ∑ i : Fin (n - 1),
        dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) := by
  rfl

/-- Best-order directed communication time `T_min(G_dir)` (`main.tex:292`). -/
noncomputable def dirMinCommTime [Fintype V] (D : Digraph V) : ℕ :=
  sInf (Set.range (dirCommTime D : (V ≃ Fin (Fintype.card V)) → ℕ))

/-- Worst-order directed communication time `T_max(G_dir)` (`main.tex:293`). -/
noncomputable def dirMaxCommTime [Fintype V] (D : Digraph V) : ℕ :=
  sSup (Set.range (dirCommTime D : (V ≃ Fin (Fintype.card V)) → ℕ))

theorem dirMinCommTime_le [Fintype V] (D : Digraph V) (π : V ≃ Fin (Fintype.card V)) :
    dirMinCommTime D ≤ dirCommTime D π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem exists_dirCommTime_eq_dirMinCommTime [Fintype V] (D : Digraph V) :
    ∃ π : V ≃ Fin (Fintype.card V), dirCommTime D π = dirMinCommTime D := by
  have hne : (Set.range (dirCommTime D : (V ≃ Fin (Fintype.card V)) → ℕ)).Nonempty :=
    ⟨dirCommTime D (Fintype.equivFin V), Fintype.equivFin V, rfl⟩
  exact Nat.sInf_mem hne

theorem le_dirMaxCommTime [Fintype V] (D : Digraph V) (π : V ≃ Fin (Fintype.card V)) :
    dirCommTime D π ≤ dirMaxCommTime D := by
  have hfin : (Set.range (dirCommTime D : (V ≃ Fin (Fintype.card V)) → ℕ)).Finite :=
    Set.finite_range _
  exact le_csSup hfin.bddAbove ⟨π, rfl⟩

theorem exists_dirCommTime_eq_dirMaxCommTime [Fintype V] (D : Digraph V) :
    ∃ π : V ≃ Fin (Fintype.card V), dirCommTime D π = dirMaxCommTime D := by
  have hne : (Set.range (dirCommTime D : (V ≃ Fin (Fintype.card V)) → ℕ)).Nonempty :=
    ⟨dirCommTime D (Fintype.equivFin V), Fintype.equivFin V, rfl⟩
  have hfin : (Set.range (dirCommTime D : (V ≃ Fin (Fintype.card V)) → ℕ)).Finite :=
    Set.finite_range _
  exact Nat.sSup_mem hne hfin.bddAbove

/-- Directed triangle inequality along any sub-interval `[a, b)` of an ordering `π`. -/
theorem dirDist_le_sum_filter {n : ℕ} {D : Digraph V} (hD : IsStronglyConnected D)
    (π : V ≃ Fin n) {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    dirDist D (π.symm ⟨a, by omega⟩) (π.symm ⟨b, hb⟩) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ a ≤ i.val ∧ i.val < b),
        dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    simp [dirDist_self]
  | succ d ih =>
    have hb' : a + d < n := by omega
    let idx : Fin (n - 1) := ⟨a + d, by omega⟩
    have hsplit :
        Finset.univ.filter (fun i : Fin (n - 1) ↦ a ≤ i.val ∧ i.val < a + (d + 1)) =
        insert idx (Finset.univ.filter (fun i : Fin (n - 1) ↦ a ≤ i.val ∧ i.val < a + d)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
      omega
    have hnotmem : idx ∉
        Finset.univ.filter (fun i : Fin (n - 1) ↦ a ≤ i.val ∧ i.val < a + d) := by
      simp [idx]
    rw [hsplit, Finset.sum_insert hnotmem]
    have htri := dirDist_triangle
      (hD (π.symm ⟨a, by omega⟩) (π.symm ⟨a + d, hb'⟩))
      (hD (π.symm ⟨a + d, hb'⟩) (π.symm ⟨a + (d + 1), hb⟩))
    have hih := ih (by omega) hb'
    have hidx : dirDist D (π.symm ⟨idx.val, by omega⟩) (π.symm ⟨idx.val + 1, by omega⟩) =
        dirDist D (π.symm ⟨a + d, hb'⟩) (π.symm ⟨a + (d + 1), hb⟩) := rfl
    rw [hidx]
    omega

end DirectedCommTime

end Papers.arxiv_2111_09154
