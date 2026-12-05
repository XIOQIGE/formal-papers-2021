module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Probability.GraphicalModel.JunctionFactorization
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2111_07643.SISOrderThree
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Square and Hypercubic Lattices: Geometry, Non-Chordality, and Counts

Formalization of the square-lattice and hypercubic-lattice structural results in Sections
`\ref{sec:alg:iv}`, `\ref{sec:Comparison}` (lines 1645–1649, `κ = 2d` line 1689), and Appendix
`\ref{sec:MF3}` (normalization factors `N, 4N, 12N, 24N, 8N, 28N` at lines 2603–2615) of Bert
Wuyts and Jan Sieber, *"Mean-field models of dynamics on networks via moment closure: an automated
procedure"* (`arXiv:2111.07643`):

1. **Periodic lattices (`torusGrid`, `hypercubicTorus`)**: connectedness, regularity `κ = 4` (for
   `3 ≤ L`) and `κ = 2d`, and triangle-freeness (`4 ≤ L`).
2. **Non-`d`-chordality (`lines 1645–1649`)**: `torusGrid (4 * d)` fails `IsDistChordal d` for
   every `1 ≤ d` via an isometric horizontal cycle `(i, 0)` (in particular `torusGrid 8` is not
   `2`-chordal).
3. **Exact induced subgraph counts (`5 ≤ L`, `N = L²`)**: `[K₁] = N`, `[K₂] = 4 N`, `[P₃] = 12 N`,
   `[K₁,₃] = 24 N`, `[C₄] = 8 N`, and `[P₄] = 28 N` (from `[P₄] + [C₄] = κ (κ - 1)² N = 36 N`),
   together with the general `[K₁,₃]` and `[P₄] + [C₄]` identities on `κ`-regular triangle-free
   graphs.

See `SISSquareLatticeStubs.lean` for non-uniform `P₃ → P₄` / `P₄ → P₅` stub extension counts,
the deterministic `\eqref{eq:alginv2}` counterexample, combined `P₄ + C₄` conservation, and the
degree-heterogeneous `pathGraph 3` conservation counterexample.

## Main declarations

* `Papers.arxiv_2111_07643.torusGrid`, `torusGrid_connected`, `torusGrid_isRegularOfDegree_four`,
  `torusGrid_cliqueFree_three`
* `Papers.arxiv_2111_07643.hypercubicTorus`, `hypercubicTorus_connected`,
  `hypercubicTorus_isRegularOfDegree`, `hypercubicTorus_cliqueFree_three`
* `Papers.arxiv_2111_07643.not_isDistChordal_torusGrid_four_mul`,
  `not_isDistChordal_two_torusGrid_eight`
* `Papers.arxiv_2111_07643.unlabeledCount_starThree_regular_triangleFree`,
  `unlabeledCount_path4_add_cycle4_regular_triangleFree`,
  `torusGrid_unlabeledCount_complete_one`, `torusGrid_unlabeledCount_complete_two`,
  `torusGrid_unlabeledCount_path3`, `torusGrid_unlabeledCount_starThree`,
  `torusGrid_unlabeledCount_cycle4`, `torusGrid_unlabeledCount_path4`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:alg:iv}` (lines 678–684), Section `\ref{sec:Comparison}` (lines 1645–1649,
    `κ = 2d` on line 1689), and Appendix `\ref{sec:MF3}` (lines 2603–2615).

## Formalization Notes

None in this lattice-geometry and subgraph-count module; see `SISSquareLatticeStubs.lean` for
non-uniform `P₃ → P₄` stub-extension bounds and `\eqref{eq:alginv2}` failure on `torusGrid 6`.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open SimpleGraph

/-! ### 1. Periodic Square and Hypercubic Lattices -/

section LatticeGraphs

/-- Periodic `L × L` square lattice `cycleGraph L □ cycleGraph L` (`Fin L × Fin L`). -/
def torusGrid (L : ℕ) : SimpleGraph (Fin L × Fin L) :=
  SimpleGraph.cycleGraph L □ SimpleGraph.cycleGraph L

/-- Definitional expansion of `torusGrid`. -/
theorem torusGrid_def (L : ℕ) :
    torusGrid L = (SimpleGraph.cycleGraph L □ SimpleGraph.cycleGraph L) := rfl

@[simp, grind =]
theorem torusGrid_adj {L : ℕ} {x y : Fin L × Fin L} :
    (torusGrid L).Adj x y ↔
      ((SimpleGraph.cycleGraph L).Adj x.1 y.1 ∧ x.2 = y.2) ∨
        ((SimpleGraph.cycleGraph L).Adj x.2 y.2 ∧ x.1 = y.1) := Iff.rfl

instance instDecidableRelTorusGridAdj (L : ℕ) : DecidableRel (torusGrid L).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    (((SimpleGraph.cycleGraph L).Adj x.1 y.1 ∧ x.2 = y.2) ∨
      ((SimpleGraph.cycleGraph L).Adj x.2 y.2 ∧ x.1 = y.1)))

/-- For `1 ≤ L`, `torusGrid L` is connected. -/
theorem torusGrid_connected {L : ℕ} (hL : 1 ≤ L) : (torusGrid L).Connected := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  exact (SimpleGraph.connected_cycleGraph_add_one (n := L')).boxProd
    (SimpleGraph.connected_cycleGraph_add_one (n := L'))

/-- For `3 ≤ L`, `torusGrid L` is `4`-regular (`line 678`, `\ref{sec:MF3}`). -/
theorem torusGrid_isRegularOfDegree_four {L : ℕ} (hL : 3 ≤ L) :
    (torusGrid L).IsRegularOfDegree 4 := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem : (torusGrid (L' + 3)).neighborFinset x =
      (SimpleGraph.cycleGraph (L' + 3) □ SimpleGraph.cycleGraph (L' + 3)).neighborFinset x := by
    ext y; simp [SimpleGraph.mem_neighborFinset, torusGrid_adj, SimpleGraph.boxProd_adj]
  rw [hmem, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_boxProd,
    SimpleGraph.cycleGraph_degree_three_le, SimpleGraph.cycleGraph_degree_three_le]

/-- Periodic `d`-dimensional hypercubic lattice `boxPower d (cycleGraph L)` on `Fin d → Fin L`. -/
def hypercubicTorus (d L : ℕ) : SimpleGraph (Fin d → Fin L) :=
  SimpleGraph.boxPower d (SimpleGraph.cycleGraph L)

/-- Definitional expansion of `hypercubicTorus`. -/
theorem hypercubicTorus_def (d L : ℕ) :
    hypercubicTorus d L = SimpleGraph.boxPower d (SimpleGraph.cycleGraph L) := rfl

@[simp, grind =]
theorem hypercubicTorus_adj {d L : ℕ} {x y : Fin d → Fin L} :
    (hypercubicTorus d L).Adj x y ↔
      ∃ i : Fin d, (SimpleGraph.cycleGraph L).Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j :=
  Iff.rfl

instance instDecidableRelHypercubicTorusAdj (d L : ℕ) :
    DecidableRel (hypercubicTorus d L).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.boxPower d (SimpleGraph.cycleGraph L)).Adj)

/-- For `1 ≤ L`, `hypercubicTorus d L` is connected. -/
theorem hypercubicTorus_connected (d : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (hypercubicTorus d L).Connected := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  exact SimpleGraph.boxPower_connected (SimpleGraph.connected_cycleGraph_add_one (n := L'))

/-- For `3 ≤ L`, `hypercubicTorus d L` is `(2 * d)`-regular (`κ = 2d`, line 1689). -/
theorem hypercubicTorus_isRegularOfDegree (d : ℕ) {L : ℕ} (hL : 3 ≤ L) :
    (hypercubicTorus d L).IsRegularOfDegree (2 * d) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hm : 3 ≤ L' + 3 := by omega
  have h1n1 : (1 : Fin (L' + 3)) ≠ -1 := fun h ↦ by
    have h2 : (2 : Fin (L' + 3)) = 0 := by
      have := congrArg (· + (1 : Fin (L' + 3))) h
      simpa only [neg_add_cancel, show (1 : Fin (L' + 3)) + 1 = 2 from rfl] using this
    have hv := congrArg Fin.val h2
    change 2 % (L' + 3) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h10 : (1 : Fin (L' + 3)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    change 1 % (L' + 3) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hstep : ∀ (a : Fin (L' + 3)) (b : Bool),
      (SimpleGraph.cycleGraph (L' + 3)).Adj a (a + if b then 1 else -1) := fun a b ↦ by
    cases b
    · simpa [sub_eq_add_neg, sub_add_cancel] using
        (TauCeti.cycleGraph_adj_add_one hm (a - 1)).symm
    · simpa using TauCeti.cycleGraph_adj_add_one hm a
  have hbij : ((hypercubicTorus d (L' + 3)).neighborFinset x).card =
      (Finset.univ : Finset (Fin d × Bool)).card := by
    symm
    refine Finset.card_bij
      (fun (ib : Fin d × Bool) _ ↦ Function.update x ib.1 (x ib.1 + if ib.2 then 1 else -1))
      ?_ ?_ ?_
    · rintro ⟨i, b⟩ _
      refine (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨i, ?_, fun j hj ↦ ?_⟩
      · simpa only [Function.update_self] using hstep (x i) b
      · exact (Function.update_of_ne hj _ x).symm
    · rintro ⟨i₁, b₁⟩ _ ⟨i₂, b₂⟩ _ heq
      have hi : i₁ = i₂ := by
        by_contra hne
        have hval := congrFun heq i₁
        rw [Function.update_self, Function.update_of_ne hne] at hval
        have hstep_ne : (if b₁ then (1 : Fin (L' + 3)) else -1) ≠ 0 := by
          cases b₁ <;> [exact neg_ne_zero.mpr h10; exact h10]
        exact hstep_ne (add_left_cancel (hval.trans (add_zero (x i₁)).symm))
      subst hi
      have hval := congrArg (fun f ↦ f i₁ - x i₁) heq
      simp only [Function.update_self, add_sub_cancel_left] at hval
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd hval.symm h1n1
      · exact absurd hval h1n1
      · rfl
    · intro y hy
      obtain ⟨i, hadj, hoth⟩ := hypercubicTorus_adj.mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · refine ⟨⟨i, true⟩, Finset.mem_univ _, funext fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; simpa using h.symm
        · simp [hj, hoth j hj]
      · refine ⟨⟨i, false⟩, Finset.mem_univ _, funext fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
          rw [← sub_eq_add_neg]
          exact (eq_sub_of_add_eq h.symm).symm
        · simp [hj, hoth j hj]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- `cycleGraph L` is triangle-free for `4 ≤ L`. -/
theorem cycleGraph_cliqueFree_three {L : ℕ} (hL : 4 ≤ L) :
    (SimpleGraph.cycleGraph L).CliqueFree 3 := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  intro s hs
  rcases Finset.card_eq_three.mp hs.card_eq with ⟨u, v, w, huv, huw, hvw, rfl⟩
  have hcl := hs.isClique
  have auv : (SimpleGraph.cycleGraph (L' + 4)).Adj u v := hcl (by simp) (by simp) huv
  have auw : (SimpleGraph.cycleGraph (L' + 4)).Adj u w := hcl (by simp) (by simp) huw
  have avw : (SimpleGraph.cycleGraph (L' + 4)).Adj v w := hcl (by simp) (by simp) hvw
  have h30 : (3 : Fin (L' + 4)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    change 3 % (L' + 4) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h3add (x : Fin (L' + 4)) : x + 3 = ((x + 1) + 1) + 1 := by
    ext
    change (x.1 + 3 % (L' + 4)) % (L' + 4) =
      (((x.1 + 1 % (L' + 4)) % (L' + 4) + 1 % (L' + 4)) % (L' + 4) +
        1 % (L' + 4)) % (L' + 4)
    simp only [Nat.mod_add_mod,
      Nat.mod_eq_of_lt (by omega : 3 < L' + 4), Nat.mod_eq_of_lt (by omega : 1 < L' + 4)]
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj auv with h1 | h1 <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj auw with h2 | h2
  · exact hvw (h1.trans h2.symm)
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj avw with h3 | h3
    · have hu : u + (3 : Fin (L' + 4)) = u := by rw [h3add, ← h1, ← h3]; exact h2.symm
      exact h30 (add_left_cancel (hu.trans (add_zero u).symm))
    · exact huw (add_right_cancel (h1.symm.trans h3))
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj avw with h3 | h3
    · exact huv (add_right_cancel (h2.symm.trans h3))
    · have hv : v + (3 : Fin (L' + 4)) = v := by rw [h3add, ← h1, ← h2]; exact h3.symm
      exact h30 (add_left_cancel (hv.trans (add_zero v).symm))
  · exact hvw (add_right_cancel (h1.symm.trans h2))

/-- Indexed box product of triangle-free graphs is triangle-free. -/
private lemma piBoxProd_cliqueFree_three {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).CliqueFree 3) :
    (SimpleGraph.piBoxProd G).CliqueFree 3 := by
  classical
  intro s hs
  rcases Finset.card_eq_three.mp hs.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hcl := hs.isClique
  obtain ⟨i₁, ha₁, hb₁⟩ := (SimpleGraph.piBoxProd_adj.mp (hcl (by simp) (by simp) hab))
  obtain ⟨i₂, ha₂, hc₂⟩ := (SimpleGraph.piBoxProd_adj.mp (hcl (by simp) (by simp) hac))
  obtain ⟨i₃, ha₃, hbc₃⟩ := (SimpleGraph.piBoxProd_adj.mp (hcl (by simp) (by simp) hbc))
  have hi12 : i₁ = i₂ := by
    by_contra hne
    have hbi2 : b i₂ = a i₂ := (hb₁ i₂ (Ne.symm hne)).symm
    have hci1 : c i₁ = a i₁ := (hc₂ i₁ hne).symm
    have hneq1 : b i₁ ≠ c i₁ := by rw [hci1]; exact ha₁.ne'
    have hneq2 : b i₂ ≠ c i₂ := by rw [hbi2]; exact ha₂.ne
    by_cases h31 : i₃ = i₁
    · exact hneq2 (hbc₃ i₂ (h31 ▸ Ne.symm hne))
    · exact hneq1 (hbc₃ i₁ (Ne.symm h31))
  subst i₂
  have hi13 : i₃ = i₁ := by
    by_contra hne
    have hbi3 : b i₃ = a i₃ := (hb₁ i₃ hne).symm
    have hci3 : c i₃ = a i₃ := (hc₂ i₃ hne).symm
    exact ha₃.ne (hbi3.trans hci3.symm)
  subst i₃
  have habi : a i₁ ≠ b i₁ := ha₁.ne
  have haci : a i₁ ≠ c i₁ := ha₂.ne
  have hbci : b i₁ ≠ c i₁ := ha₃.ne
  refine hG i₁ {a i₁, b i₁, c i₁} ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [(hxy rfl).elim, ha₁, ha₂, ha₁.symm, (hxy rfl).elim, ha₃,
      ha₂.symm, ha₃.symm, (hxy rfl).elim]
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbci]
    · simp [habi, haci]

/-- Box product of triangle-free graphs is triangle-free. -/
private lemma boxProd_cliqueFree_three {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3) : (G □ H).CliqueFree 3 := by
  classical
  intro s hs
  rcases Finset.card_eq_three.mp hs.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hcl := hs.isClique
  have aab := (SimpleGraph.boxProd_adj.mp (hcl (by simp) (by simp) hab))
  have aac := (SimpleGraph.boxProd_adj.mp (hcl (by simp) (by simp) hac))
  have abc := (SimpleGraph.boxProd_adj.mp (hcl (by simp) (by simp) hbc))
  rcases aab with ⟨hab1, hab2⟩ | ⟨hab2, hab1⟩ <;>
    rcases aac with ⟨hac1, hac2⟩ | ⟨hac2, hac1⟩
  · have hbc_snd : b.2 = c.2 := hab2.symm.trans hac2
    have hbc1 : G.Adj b.1 c.1 := by
      rcases abc with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact (H.loopless.irrefl _ (hbc_snd ▸ h)).elim
    refine hG {a.1, b.1, c.1} ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      exacts [(hxy rfl).elim, hab1, hac1, hab1.symm, (hxy rfl).elim, hbc1,
        hac1.symm, hbc1.symm, (hxy rfl).elim]
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc1.ne]
      · simp [hab1.ne, hac1.ne]
  · have hbc1 : b.1 ≠ c.1 := by rw [← hac1]; exact hab1.ne'
    have hbc2 : b.2 ≠ c.2 := by rw [← hab2]; exact hac2.ne
    rcases abc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> [exact hbc2 heq; exact hbc1 heq]
  · have hbc1 : b.1 ≠ c.1 := by rw [← hab1]; exact hac1.ne
    have hbc2 : b.2 ≠ c.2 := by rw [← hac2]; exact hab2.ne'
    rcases abc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> [exact hbc2 heq; exact hbc1 heq]
  · have hbc_fst : b.1 = c.1 := hab1.symm.trans hac1
    have hbc2 : H.Adj b.2 c.2 := by
      rcases abc with ⟨h, _⟩ | ⟨h, _⟩
      · exact (G.loopless.irrefl _ (hbc_fst ▸ h)).elim
      · exact h
    refine hH {a.2, b.2, c.2} ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      exacts [(hxy rfl).elim, hab2, hac2, hab2.symm, (hxy rfl).elim, hbc2,
        hac2.symm, hbc2.symm, (hxy rfl).elim]
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc2.ne]
      · simp [hab2.ne, hac2.ne]

/-- For `4 ≤ L`, `torusGrid L` is triangle-free. -/
theorem torusGrid_cliqueFree_three {L : ℕ} (hL : 4 ≤ L) : (torusGrid L).CliqueFree 3 :=
  boxProd_cliqueFree_three (cycleGraph_cliqueFree_three hL) (cycleGraph_cliqueFree_three hL)

/-- For `4 ≤ L`, `hypercubicTorus d L` is triangle-free. -/
theorem hypercubicTorus_cliqueFree_three (d : ℕ) {L : ℕ} (hL : 4 ≤ L) :
    (hypercubicTorus d L).CliqueFree 3 :=
  piBoxProd_cliqueFree_three fun _ ↦ cycleGraph_cliqueFree_three hL

end LatticeGraphs

/-! ### 2. Non-`d`-Chordality of Periodic Square Lattices (`lines 1645–1649`) -/

section NonDistChordal

private def cycleStepDisp {m : ℕ} [NeZero m] (u v : Fin m) : ℤ :=
  if v = u + 1 then 1 else -1

private lemma abs_cycleStepDisp {m : ℕ} [NeZero m] (u v : Fin m) :
    |cycleStepDisp u v| = 1 := by
  unfold cycleStepDisp
  split_ifs <;> norm_num

private lemma cycleStepDisp_modEq {m : ℕ} [NeZero m] (hm : 2 ≤ m) {u v : Fin m}
    (hadj : (SimpleGraph.cycleGraph m).Adj u v) :
    ((v.1 : ℤ) - (u.1 : ℤ)) ≡ cycleStepDisp u v [ZMOD (m : ℤ)] := by
  have h1 : (1 : Fin m).1 = 1 := Nat.mod_eq_of_lt hm
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hvu | huv
  · have hstep : cycleStepDisp u v = 1 := by simp [cycleStepDisp, hvu]
    rw [hstep, hvu]
    have hm_mod : (u + 1 : Fin m).1 ≡ u.1 + 1 [MOD m] := by
      rw [Fin.val_add, h1]; exact Nat.mod_modEq _ _
    have h1z : ((u + 1 : Fin m).1 : ℤ) ≡ (u.1 : ℤ) + 1 [ZMOD (m : ℤ)] := by
      simpa [Nat.cast_add, Nat.cast_one] using Int.natCast_modEq_iff.mpr hm_mod
    simpa [add_sub_cancel_left] using h1z.sub_right (u.1 : ℤ)
  · by_cases hvu' : v = u + 1
    · have hm2 : m = 2 := by
        have hv : ((u + 1 + 1 : Fin m).1) = u.1 := by rw [← hvu', ← huv]
        have hlt : u.1 < m := u.isLt
        have hv2 : (u.1 + 2) % m = u.1 := by
          simpa [Fin.val_add, h1, Nat.add_mod_mod, Nat.mod_eq_of_lt hlt, add_assoc] using hv
        by_cases hlt2 : u.1 + 2 < m
        · rw [Nat.mod_eq_of_lt hlt2] at hv2; omega
        · have hlt2m : u.1 + 2 - m < m := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2m] at hv2
          omega
      subst hm2
      have hstep : cycleStepDisp u v = 1 := by simp [cycleStepDisp, hvu']
      rw [hstep, hvu']
      fin_cases u <;> simp [Int.ModEq]
    · have hstep : cycleStepDisp u v = -1 := by simp [cycleStepDisp, hvu']
      rw [hstep, huv]
      have hm_mod : (v + 1 : Fin m).1 ≡ v.1 + 1 [MOD m] := by
        rw [Fin.val_add, h1]; exact Nat.mod_modEq _ _
      have hnat : ((v + 1 : Fin m).1 : ℤ) ≡ (v.1 : ℤ) + 1 [ZMOD (m : ℤ)] := by
        simpa [Nat.cast_add, Nat.cast_one] using Int.natCast_modEq_iff.mpr hm_mod
      have hsub := (hnat.sub_right (v.1 : ℤ)).neg
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsub

private noncomputable def cycleWalkDisp {m : ℕ} [NeZero m] :
    ∀ {u v : Fin m}, (SimpleGraph.cycleGraph m).Walk u v → ℤ
  | _, _, .nil => 0
  | x, _, .cons (v := y) _ q => cycleStepDisp x y + cycleWalkDisp q

private lemma abs_cycleWalkDisp_le {m : ℕ} [NeZero m] {u v : Fin m}
    (w : (SimpleGraph.cycleGraph m).Walk u v) : |cycleWalkDisp w| ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp [cycleWalkDisp]
  | cons hadj q ih =>
    rw [cycleWalkDisp, SimpleGraph.Walk.length_cons, Nat.cast_succ]
    exact (abs_add_le _ _).trans (by rw [abs_cycleStepDisp]; linarith)

private lemma cycleWalkDisp_modEq {m : ℕ} [NeZero m] (hm : 2 ≤ m) {u v : Fin m}
    (w : (SimpleGraph.cycleGraph m).Walk u v) :
    ((v.1 : ℤ) - (u.1 : ℤ)) ≡ cycleWalkDisp w [ZMOD (m : ℤ)] := by
  induction w with
  | nil => simp [cycleWalkDisp, Int.ModEq]
  | cons hadj q ih =>
    rename_i x y z
    rw [cycleWalkDisp]
    have hsub : (z.1 : ℤ) - (x.1 : ℤ) = ((y.1 : ℤ) - (x.1 : ℤ)) + ((z.1 : ℤ) - (y.1 : ℤ)) := by
      ring
    rw [hsub]
    exact (cycleStepDisp_modEq hm hadj).add ih

private lemma cycleGraph_edist_antipodal_gt {d : ℕ} (hd : 1 ≤ d) {u v : Fin (4 * d)}
    (hdiff : (v.1 : ℤ) - (u.1 : ℤ) = 2 * (d : ℤ)) :
    (d : ℕ∞) < (SimpleGraph.cycleGraph (4 * d)).edist u v := by
  by_contra! hle
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle)
  have hwlen : w.length ≤ d := by exact_mod_cast (hw ▸ hle)
  have hm : 2 ≤ 4 * d := by omega
  have : NeZero (4 * d) := ⟨by omega⟩
  have hmod := cycleWalkDisp_modEq hm w
  rw [hdiff] at hmod
  obtain ⟨k, hk⟩ := hmod.symm.dvd
  have hdisp : cycleWalkDisp w = 2 * (d : ℤ) * (1 - 2 * k) := by
    have : (2 * (d : ℤ)) - cycleWalkDisp w = ((4 * d : ℕ) : ℤ) * k := hk
    push_cast at this
    linarith
  have habs : 2 * (d : ℤ) ≤ |cycleWalkDisp w| := by
    rw [hdisp, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2),
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ))]
    have hk1 : 1 ≤ |1 - 2 * k| := by
      rcases le_total 0 (1 - 2 * k) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    nlinarith
  have hbound := habs.trans (abs_cycleWalkDisp_le w)
  omega

private def finMk {m : ℕ} [NeZero m] (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt _ (NeZero.pos m)⟩

private lemma add_finMk_zero {m : ℕ} [NeZero m] (u : Fin m) : u + finMk 0 = u := by
  ext; simp [finMk]

private lemma add_finMk_succ {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : Fin m) (k : ℕ) :
    (u + 1) + finMk k = u + finMk (k + 1) := by
  ext
  change ((u.1 + 1 % m) % m + k % m) % m = (u.1 + (k + 1) % m) % m
  simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
  ring_nf

private def cycleWalkAddOne {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : Fin m) :
    ∀ k : ℕ, (SimpleGraph.cycleGraph m).Walk u (u + finMk k)
  | 0 => SimpleGraph.Walk.copy .nil rfl (add_finMk_zero u).symm
  | k + 1 =>
    have hstep : (SimpleGraph.cycleGraph m).Adj u (u + 1) := TauCeti.cycleGraph_adj_add_one hm u
    (Walk.cons hstep (cycleWalkAddOne hm (u + 1) k)).copy rfl (add_finMk_succ hm u k)

private lemma cycleWalkAddOne_length {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : Fin m) (k : ℕ) :
    (cycleWalkAddOne hm u k).length = k := by
  induction k generalizing u with
  | zero => simp [cycleWalkAddOne]
  | succ k ih =>
    rw [cycleWalkAddOne, Walk.length_copy, Walk.length_cons, ih]

private lemma torusGrid_fourMul_step_adj {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    ((torusGrid (4 * d)).graphPower d).Adj
      (⟨(a * d) % (4 * d), Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)
      (⟨((a + 1) * d) % (4 * d), Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩) := by
  have hm : 3 ≤ 4 * d := by omega
  have : NeZero (4 * d) := ⟨by omega⟩
  let u : Fin (4 * d) := ⟨(a * d) % (4 * d), Nat.mod_lt _ (by omega)⟩
  let v : Fin (4 * d) := ⟨((a + 1) * d) % (4 * d), Nat.mod_lt _ (by omega)⟩
  have hsum : u + finMk d = v := by
    ext
    change ((a * d) % (4 * d) + d % (4 * d)) % (4 * d) = ((a + 1) * d) % (4 * d)
    rw [Nat.add_mod_mod, Nat.mod_add_mod, show a * d + d = (a + 1) * d by ring]
  have huv : u ≠ v := by
    intro h
    have h1 := congrArg Fin.val h
    have h2 : (u + finMk d).1 = u.1 := hsum ▸ h1.symm
    have hd_mod : d % (4 * d) = d := Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, show (finMk d : Fin (4 * d)).1 = d from hd_mod] at h2
    have hdvd : (4 * d) ∣ d := by
      have hmod_eq : (u.1 + d) % (4 * d) = u.1 % (4 * d) := by
        rw [h2, Nat.mod_eq_of_lt u.isLt]
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right u.1 d)).mp hmod_eq.symm
      simpa only [Nat.add_sub_cancel_left] using this
    have hle := Nat.le_of_dvd hd hdvd
    omega
  refine SimpleGraph.graphPower_adj.mpr ⟨fun h ↦ huv (congrArg Prod.fst h), ?_⟩
  rw [torusGrid_def, SimpleGraph.edist_boxProd, SimpleGraph.edist_self, add_zero]
  have hw := SimpleGraph.edist_le ((cycleWalkAddOne hm u d).copy rfl hsum)
  simpa [Walk.length_copy, cycleWalkAddOne_length] using hw

/-- **Periodic square lattices are not `d`-chordal (Section `\ref{sec:Comparison}`,
lines 1645–1649)**: for every `1 ≤ d`, `torusGrid (4 * d)` fails `IsDistChordal d` because
`(0, 0) - (d, 0) - (2d, 0) - (3d, 0) - (0, 0)` is a chordless `4`-cycle in its `d`-th distance
power. -/
theorem not_isDistChordal_torusGrid_four_mul {d : ℕ} (hd : 1 ≤ d) :
    ¬ (torusGrid (4 * d)).IsDistChordal d := by
  rw [SimpleGraph.isDistChordal_iff, SimpleGraph.isChordal_iff]
  push Not
  let z : Fin (4 * d) := ⟨0, by omega⟩
  let v0 : Fin (4 * d) × Fin (4 * d) := (⟨0, by omega⟩, z)
  let v1 : Fin (4 * d) × Fin (4 * d) := (⟨d, by omega⟩, z)
  let v2 : Fin (4 * d) × Fin (4 * d) := (⟨2 * d, by omega⟩, z)
  let v3 : Fin (4 * d) × Fin (4 * d) := (⟨3 * d, by omega⟩, z)
  have e01 : ((torusGrid (4 * d)).graphPower d).Adj v0 v1 := by
    simpa [v0, v1, z, Nat.mod_eq_of_lt (by omega : d < 4 * d)] using
      torusGrid_fourMul_step_adj hd 0
  have e12 : ((torusGrid (4 * d)).graphPower d).Adj v1 v2 := by
    simpa [v1, v2, z, Nat.mod_eq_of_lt (by omega : d < 4 * d),
      Nat.mod_eq_of_lt (by omega : 2 * d < 4 * d)] using torusGrid_fourMul_step_adj hd 1
  have e23 : ((torusGrid (4 * d)).graphPower d).Adj v2 v3 := by
    simpa [v2, v3, z, Nat.mod_eq_of_lt (by omega : 2 * d < 4 * d),
      Nat.mod_eq_of_lt (by omega : 3 * d < 4 * d)] using torusGrid_fourMul_step_adj hd 2
  have e30 : ((torusGrid (4 * d)).graphPower d).Adj v3 v0 := by
    simpa [v3, v0, z, Nat.mod_eq_of_lt (by omega : 3 * d < 4 * d)] using
      torusGrid_fourMul_step_adj hd 3
  let c : ((torusGrid (4 * d)).graphPower d).Walk v0 v0 :=
    Walk.cons e01 (Walk.cons e12 (Walk.cons e23 (Walk.cons e30 Walk.nil)))
  have h01 : v0 ≠ v1 := e01.ne
  have h12 : v1 ≠ v2 := e12.ne
  have h23 : v2 ≠ v3 := e23.ne
  have h30 : v3 ≠ v0 := e30.ne
  have h02 : v0 ≠ v2 := fun h ↦ by
    have := congrArg (fun p : Fin (4 * d) × Fin (4 * d) ↦ p.1.1) h
    dsimp [v0, v2] at this; omega
  have h13 : v1 ≠ v3 := fun h ↦ by
    have := congrArg (fun p : Fin (4 * d) × Fin (4 * d) ↦ p.1.1) h
    dsimp [v1, v3] at this; omega
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [c], ?_⟩
    · rw [Walk.isTrail_def]
      simp [c, h01.symm, h12, h23, h30.symm, h02, h02.symm, h13]
    · simp [c, h01.symm, h12, h13, h23, h02.symm, h30]
  have hna02 : ¬ ((torusGrid (4 * d)).graphPower d).Adj v0 v2 := by
    rw [SimpleGraph.graphPower_adj]
    rintro ⟨-, hed⟩
    rw [torusGrid_def, SimpleGraph.edist_boxProd, SimpleGraph.edist_self, add_zero] at hed
    have hgt := cycleGraph_edist_antipodal_gt hd
      (u := ⟨0, by omega⟩) (v := ⟨2 * d, by omega⟩) (by dsimp; omega)
    exact not_lt_of_ge hed hgt
  have hna13 : ¬ ((torusGrid (4 * d)).graphPower d).Adj v1 v3 := by
    rw [SimpleGraph.graphPower_adj]
    rintro ⟨-, hed⟩
    rw [torusGrid_def, SimpleGraph.edist_boxProd, SimpleGraph.edist_self, add_zero] at hed
    have hgt := cycleGraph_edist_antipodal_gt hd
      (u := ⟨d, by omega⟩) (v := ⟨3 * d, by omega⟩) (by dsimp; omega)
    exact not_lt_of_ge hed hgt
  have hcl : c.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro x y hx hy hadj
    simp only [c, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (hadj.ne rfl).elim
      | exact (hna02 hadj).elim
      | exact (hna02 hadj.symm).elim
      | exact (hna13 hadj).elim
      | exact (hna13 hadj.symm).elim
      | exact List.mem_cons_self
      | (rw [Sym2.eq_swap]; exact List.mem_cons_self)
      | exact List.mem_cons_of_mem _ List.mem_cons_self
      | (rw [Sym2.eq_swap]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      | (rw [Sym2.eq_swap]
         exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))
      | (rw [Sym2.eq_swap]
         exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
           List.mem_cons_self)))
  exact ⟨v0, c, hc, by simp [c], hcl⟩

/-- Concrete non-`2`-chordality witness for MF3 on the `8 × 8` periodic square lattice. -/
theorem not_isDistChordal_two_torusGrid_eight : ¬ (torusGrid 8).IsDistChordal 2 :=
  not_isDistChordal_torusGrid_four_mul (d := 2) (by norm_num)

end NonDistChordal

/-! ### 3. Regular Triangle-Free & Exact Square-Lattice Subgraph Counts -/

section SubgraphCounts

lemma not_adj_of_common_neighbor_triangleFree {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj u w := by
  intro huw
  classical
  refine htf ({u, v, w} : Finset V) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [(hxy rfl).elim, huv, huw, huv.symm, (hxy rfl).elim, hvw,
      huw.symm, hvw.symm, (hxy rfl).elim]
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw.ne]
    · simp [huv.ne, huw.ne]

/-- **3-star unlabeled count on `κ`-regular triangle-free graphs**:
`[K_{1,3}] = κ (κ - 1) (κ - 2) N`. -/
theorem unlabeledCount_starThree_regular_triangleFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ)
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    unlabeledCount G starThreeGraph = κ * (κ - 1) * (κ - 2) * Fintype.card V := by
  classical
  rw [unlabeledCount_def]
  have hcard :
      (Finset.univ.filter (graphOccursAt G starThreeGraph)).card =
        (Finset.univ.sigma fun v : V ↦
          (Finset.univ : Finset (Fin 3 ↪ G.neighborFinset v))).card := by
    refine Finset.card_bij
      (fun ι hι ↦ ⟨ι 1, ⟨![⟨ι 0, ?_⟩, ⟨ι 2, ?_⟩, ⟨ι 3, ?_⟩], fun p q h ↦ ?_⟩⟩) ?_ ?_ ?_
    · exact (G.mem_neighborFinset _ _).mpr
        (((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hι).2 1 0).mpr (by decide))
    · exact (G.mem_neighborFinset _ _).mpr
        (((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hι).2 1 2).mpr (by decide))
    · exact (G.mem_neighborFinset _ _).mpr
        (((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hι).2 1 3).mpr (by decide))
    · fin_cases p <;> fin_cases q <;> dsimp at h
      all_goals first | rfl | exact absurd (Subtype.ext_iff.mp h) (ι.injective.ne (by decide))
    · intro ι _; simp
    · intro ι₁ _ ι₂ _ heq
      have h1 : ι₁ 1 = ι₂ 1 := congrArg Sigma.fst heq
      have h0 : ι₁ 0 = ι₂ 0 :=
        congrArg (fun s : Σ v : V, Fin 3 ↪ G.neighborFinset v ↦ (s.2 0).1) heq
      have h2 : ι₁ 2 = ι₂ 2 :=
        congrArg (fun s : Σ v : V, Fin 3 ↪ G.neighborFinset v ↦ (s.2 1).1) heq
      have h3 : ι₁ 3 = ι₂ 3 :=
        congrArg (fun s : Σ v : V, Fin 3 ↪ G.neighborFinset v ↦ (s.2 2).1) heq
      ext q; fin_cases q <;> assumption
    · rintro ⟨v, f⟩ _
      have hv0 : G.Adj v (f 0).1 := (G.mem_neighborFinset _ _).mp (f 0).2
      have hv1 : G.Adj v (f 1).1 := (G.mem_neighborFinset _ _).mp (f 1).2
      have hv2 : G.Adj v (f 2).1 := (G.mem_neighborFinset _ _).mp (f 2).2
      have hna01 := not_adj_of_common_neighbor_triangleFree htf hv0.symm hv1
      have hna02 := not_adj_of_common_neighbor_triangleFree htf hv0.symm hv2
      have hna12 := not_adj_of_common_neighbor_triangleFree htf hv1.symm hv2
      have hne01 : (f 0).1 ≠ (f 1).1 :=
        fun h ↦ f.injective.ne (by decide : (0 : Fin 3) ≠ 1) (Subtype.ext h)
      have hne02 : (f 0).1 ≠ (f 2).1 :=
        fun h ↦ f.injective.ne (by decide : (0 : Fin 3) ≠ 2) (Subtype.ext h)
      have hne12 : (f 1).1 ≠ (f 2).1 :=
        fun h ↦ f.injective.ne (by decide : (1 : Fin 3) ≠ 2) (Subtype.ext h)
      let g : Fin 4 → V := fun | 0 => (f 0).1 | 1 => v | 2 => (f 1).1 | 3 => (f 2).1
      have hginj : Function.Injective g := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;>
          simp only [g, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Fin.reduceEq] at hpq ⊢
        · exact absurd hpq hv0.ne'
        · exact absurd hpq hne01
        · exact absurd hpq hne02
        · exact absurd hpq hv0.ne
        · exact absurd hpq hv1.ne
        · exact absurd hpq hv2.ne
        · exact absurd hpq hne01.symm
        · exact absurd hpq hv1.ne'
        · exact absurd hpq hne12
        · exact absurd hpq hne02.symm
        · exact absurd hpq hv2.ne'
        · exact absurd hpq hne12.symm
      refine ⟨⟨g, hginj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (graphOccursAt_iff _ _ _).mpr ?_⟩, ?_⟩
      · have hna10 : ¬ G.Adj (f 1).1 (f 0).1 := fun h ↦ hna01 h.symm
        have hna20 : ¬ G.Adj (f 2).1 (f 0).1 := fun h ↦ hna02 h.symm
        have hna21 : ¬ G.Adj (f 2).1 (f 1).1 := fun h ↦ hna12 h.symm
        intro p q
        fin_cases p <;> fin_cases q <;>
          simp [g, starThreeGraph_adj, hv0, hv0.symm, hv1, hv1.symm, hv2, hv2.symm,
            hna01, hna10, hna02, hna20, hna12, hna21]
      · refine Sigma.ext rfl (heq_of_eq ?_)
        ext p; fin_cases p <;> rfl
  rw [hcard, Finset.card_sigma]
  have hsum : (∑ v : V, (Finset.univ : Finset (Fin 3 ↪ G.neighborFinset v)).card) =
      ∑ _v : V, κ * (κ - 1) * (κ - 2) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
      SimpleGraph.card_neighborFinset_eq_degree, hreg v, Fintype.card_fin]
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma cycleGraph4_occursAt_mk {V : Type*} (G : SimpleGraph V) (f : Fin 4 ↪ V)
    (h01 : G.Adj (f 0) (f 1)) (h12 : G.Adj (f 1) (f 2)) (h23 : G.Adj (f 2) (f 3))
    (h30 : G.Adj (f 3) (f 0)) (hna02 : ¬ G.Adj (f 0) (f 2)) (hna13 : ¬ G.Adj (f 1) (f 3)) :
    graphOccursAt G (SimpleGraph.cycleGraph 4) f := by
  rw [graphOccursAt_iff]
  intro p q
  fin_cases p <;> fin_cases q
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true h01 (by decide)
  · exact iff_of_false hna02 (by decide)
  · exact iff_of_true h30.symm (by decide)
  · exact iff_of_true h01.symm (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true h12 (by decide)
  · exact iff_of_false hna13 (by decide)
  · exact iff_of_false (fun h ↦ hna02 h.symm) (by decide)
  · exact iff_of_true h12.symm (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true h23 (by decide)
  · exact iff_of_true h30 (by decide)
  · exact iff_of_false (fun h ↦ hna13 h.symm) (by decide)
  · exact iff_of_true h23.symm (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)

/-- **4-chain plus 4-cycle unlabeled count on `κ`-regular triangle-free graphs**:
`[P₄] + [C₄] = κ (κ - 1)² N`. -/
theorem unlabeledCount_path4_add_cycle4_regular_triangleFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ)
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    unlabeledCount G (SimpleGraph.pathGraph 4) + unlabeledCount G (SimpleGraph.cycleGraph 4) =
      κ * (κ - 1) ^ 2 * Fintype.card V := by
  classical
  let SP := Finset.univ.filter (graphOccursAt G (SimpleGraph.pathGraph 4))
  let SC := Finset.univ.filter (graphOccursAt G (SimpleGraph.cycleGraph 4))
  have hdisj : Disjoint SP SC := by
    rw [Finset.disjoint_left]
    intro ι hp hc
    have hp03 := ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hp).2 0 3)
    have hc03 := ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hc).2 0 3)
    have hna : ¬ (SimpleGraph.pathGraph 4).Adj 0 3 := by
      rw [SimpleGraph.pathGraph_adj]; decide
    have ha : (SimpleGraph.cycleGraph 4).Adj 0 3 := by decide
    exact hna (hp03.mp (hc03.mpr ha))
  rw [unlabeledCount_def, unlabeledCount_def, ← Finset.card_union_of_disjoint hdisj]
  let W := Σ (v₀ : V) (v₁ : G.neighborFinset v₀) (v₂ : (G.neighborFinset v₁.1).erase v₀),
    (G.neighborFinset v₂.1).erase v₁.1
  have hbij : (SP ∪ SC).card = Fintype.card W := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun ι hι ↦ by
        have h01 : G.Adj (ι 0) (ι 1) := by
          rcases Finset.mem_union.mp hι with hp | hc
          · exact ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hp).2 0 1).mpr
              (by rw [SimpleGraph.pathGraph_adj]; decide)
          · exact ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hc).2 0 1).mpr (by decide)
        have h12 : G.Adj (ι 1) (ι 2) := by
          rcases Finset.mem_union.mp hι with hp | hc
          · exact ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hp).2 1 2).mpr
              (by rw [SimpleGraph.pathGraph_adj]; decide)
          · exact ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hc).2 1 2).mpr (by decide)
        have h23 : G.Adj (ι 2) (ι 3) := by
          rcases Finset.mem_union.mp hι with hp | hc
          · exact ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hp).2 2 3).mpr
              (by rw [SimpleGraph.pathGraph_adj]; decide)
          · exact ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hc).2 2 3).mpr (by decide)
        exact ⟨ι 0, ⟨ι 1, (G.mem_neighborFinset _ _).mpr h01⟩,
          ⟨ι 2, Finset.mem_erase.mpr ⟨ι.injective.ne (by decide),
            (G.mem_neighborFinset _ _).mpr h12⟩⟩,
          ⟨ι 3, Finset.mem_erase.mpr ⟨ι.injective.ne (by decide),
            (G.mem_neighborFinset _ _).mpr h23⟩⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro ι₁ _ ι₂ _ heq
      have h0 : ι₁ 0 = ι₂ 0 := congrArg (fun s : W ↦ s.1) heq
      have h1 : ι₁ 1 = ι₂ 1 := congrArg (fun s : W ↦ s.2.1.1) heq
      have h2 : ι₁ 2 = ι₂ 2 := congrArg (fun s : W ↦ s.2.2.1.1) heq
      have h3 : ι₁ 3 = ι₂ 3 := congrArg (fun s : W ↦ s.2.2.2.1) heq
      ext q; fin_cases q <;> assumption
    · rintro ⟨v₀, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩⟩ _
      have h01 : G.Adj v₀ v₁ := (G.mem_neighborFinset _ _).mp hv₁
      have hne20 : v₂ ≠ v₀ := (Finset.mem_erase.mp hv₂).1
      have h12 : G.Adj v₁ v₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hv₂).2
      have hne31 : v₃ ≠ v₁ := (Finset.mem_erase.mp hv₃).1
      have h23 : G.Adj v₂ v₃ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hv₃).2
      have hna02 : ¬ G.Adj v₀ v₂ := not_adj_of_common_neighbor_triangleFree htf h01 h12
      have hna20 : ¬ G.Adj v₂ v₀ := fun h ↦ hna02 h.symm
      have hna13 : ¬ G.Adj v₁ v₃ := not_adj_of_common_neighbor_triangleFree htf h12 h23
      have hna31 : ¬ G.Adj v₃ v₁ := fun h ↦ hna13 h.symm
      have hne30 : v₃ ≠ v₀ := fun h ↦ hna02 (h ▸ h23.symm)
      let f : Fin 4 → V := fun | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
      have hfinj : Function.Injective f := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;>
          simp only [f, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Fin.reduceEq] at hpq ⊢
        exacts [absurd hpq h01.ne, absurd hpq hne20.symm, absurd hpq hne30.symm,
          absurd hpq h01.ne', absurd hpq h12.ne, absurd hpq hne31.symm,
          absurd hpq hne20, absurd hpq h12.ne', absurd hpq h23.ne,
          absurd hpq hne30, absurd hpq hne31, absurd hpq h23.ne']
      refine ⟨⟨f, hfinj⟩, Finset.mem_union.mpr ?_, ?_⟩
      · by_cases h03 : G.Adj v₀ v₃
        · right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            cycleGraph4_occursAt_mk G ⟨f, hfinj⟩ h01 h12 h23 h03.symm hna02 hna13⟩
        · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (graphOccursAt_iff _ _ _).mpr ?_⟩
          have h30 : ¬ G.Adj v₃ v₀ := fun h ↦ h03 h.symm
          intro p q; fin_cases p <;> fin_cases q <;>
            simp [f, SimpleGraph.pathGraph_adj, h01, h01.symm, h12, h12.symm, h23, h23.symm,
              h03, h30, hna02, hna20, hna13, hna31]
      · rfl
  rw [hbij]
  have hcardW : Fintype.card W = κ * (κ - 1) ^ 2 * Fintype.card V := by
    simp only [W, Fintype.card_sigma, Fintype.card_coe]
    have hinner : ∀ (v₀ : V) (v₁ : G.neighborFinset v₀) (v₂ : (G.neighborFinset v₁.1).erase v₀),
        ((G.neighborFinset v₂.1).erase v₁.1).card = κ - 1 := fun v₀ v₁ v₂ ↦ by
      have hv12 : v₁.1 ∈ G.neighborFinset v₂.1 := (G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp v₂.2).2).symm
      rw [Finset.card_erase_of_mem hv12, SimpleGraph.card_neighborFinset_eq_degree, hreg v₂.1]
    have hmid : ∀ (v₀ : V) (v₁ : G.neighborFinset v₀),
        ((G.neighborFinset v₁.1).erase v₀).card = κ - 1 := fun v₀ v₁ ↦ by
      have hv01 : v₀ ∈ G.neighborFinset v₁.1 := (G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp v₁.2).symm
      rw [Finset.card_erase_of_mem hv01, SimpleGraph.card_neighborFinset_eq_degree, hreg v₁.1]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hmid, smul_eq_mul]
    have htop : ∀ v₀ : V, (∑ _v₁ : G.neighborFinset v₀, (κ - 1) * (κ - 1)) =
        κ * ((κ - 1) * (κ - 1)) := fun v₀ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        SimpleGraph.card_neighborFinset_eq_degree, hreg v₀, smul_eq_mul]
    simp_rw [htop, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  exact hcardW

private lemma cycleGraph_four_not_all_same {L' : ℕ} (a : Fin 4 → Fin (L' + 5))
    (h01 : (SimpleGraph.cycleGraph (L' + 5)).Adj (a 0) (a 1))
    (h12 : (SimpleGraph.cycleGraph (L' + 5)).Adj (a 1) (a 2))
    (h23 : (SimpleGraph.cycleGraph (L' + 5)).Adj (a 2) (a 3))
    (h30 : (SimpleGraph.cycleGraph (L' + 5)).Adj (a 3) (a 0))
    (h02_ne : a 0 ≠ a 2) (h13_ne : a 1 ≠ a 3) : False := by
  have h20 : (2 : Fin (L' + 5)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    change 2 % (L' + 5) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h40 : (4 : Fin (L' + 5)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    change 4 % (L' + 5) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h4add (x : Fin (L' + 5)) : x + 4 = (((x + 1) + 1) + 1) + 1 := by
    ext
    change (x.1 + 4 % (L' + 5)) % (L' + 5) =
      ((((x.1 + 1 % (L' + 5)) % (L' + 5) + 1 % (L' + 5)) % (L' + 5) +
        1 % (L' + 5)) % (L' + 5) + 1 % (L' + 5)) % (L' + 5)
    simp only [Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : 4 < L' + 5),
      Nat.mod_eq_of_lt (by omega : 1 < L' + 5)]
  have h3add (x : Fin (L' + 5)) : x + 3 = ((x + 1) + 1) + 1 := by
    ext
    change (x.1 + 3 % (L' + 5)) % (L' + 5) =
      (((x.1 + 1 % (L' + 5)) % (L' + 5) + 1 % (L' + 5)) % (L' + 5) +
        1 % (L' + 5)) % (L' + 5)
    simp only [Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : 3 < L' + 5),
      Nat.mod_eq_of_lt (by omega : 1 < L' + 5)]
  have h2_1 (x : Fin (L' + 5)) : (x + 2) + 1 = x + 3 := by
    ext
    change ((x.1 + 2 % (L' + 5)) % (L' + 5) + 1 % (L' + 5)) % (L' + 5) =
      (x.1 + 3 % (L' + 5)) % (L' + 5)
    simp only [Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : 3 < L' + 5),
      Nat.mod_eq_of_lt (by omega : 2 < L' + 5), Nat.mod_eq_of_lt (by omega : 1 < L' + 5)]
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h01 with ha1 | ha1 <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h12 with ha2 | ha2
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h23 with ha3 | ha3
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h30 with h0 | h0
      · have heq : a 0 + (4 : Fin (L' + 5)) = a 0 := by
          rw [h4add, ← ha1, ← ha2, ← ha3, ← h0]
        exact h40 (add_left_cancel (heq.trans (add_zero (a 0)).symm))
      · have heq : a 0 + (2 : Fin (L' + 5)) = a 0 := by
          have ha3' : a 3 = a 0 + 3 := by rw [ha3, ha2, ha1, h3add]
          exact add_right_cancel ((h2_1 (a 0)).trans (ha3'.symm.trans h0))
        exact h20 (add_left_cancel (heq.trans (add_zero (a 0)).symm))
    · exact h13_ne (add_right_cancel (ha2.symm.trans ha3))
  · exact h02_ne (add_right_cancel (ha1.symm.trans ha2))
  · exact h02_ne (ha1.trans ha2.symm)
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h23 with ha3 | ha3
    · exact h13_ne (ha2.trans ha3.symm)
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h30 with h0 | h0
      · have heq : a 3 + (2 : Fin (L' + 5)) = a 3 := by
          have ha0' : a 0 = a 3 + 3 := by rw [ha1, ha2, ha3, h3add]
          exact add_right_cancel ((h2_1 (a 3)).trans (ha0'.symm.trans h0))
        exact h20 (add_left_cancel (heq.trans (add_zero (a 3)).symm))
      · have heq : a 3 + (4 : Fin (L' + 5)) = a 3 := by
          rw [h4add, ← ha3, ← ha2, ← ha1, ← h0]
        exact h40 (add_left_cancel (heq.trans (add_zero (a 3)).symm))

private lemma torusGrid_cycle4_axis_alt {L' : ℕ} (ι : Fin 4 ↪ Fin (L' + 5) × Fin (L' + 5))
    (hocc : graphOccursAt (torusGrid (L' + 5)) (SimpleGraph.cycleGraph 4) ι) :
    ((SimpleGraph.cycleGraph (L' + 5)).Adj (ι 0).1 (ι 1).1 ∧ (ι 0).2 = (ι 1).2 ∧
      (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 1).2 (ι 2).2 ∧ (ι 1).1 = (ι 2).1 ∧
      (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 2).1 (ι 3).1 ∧ (ι 2).2 = (ι 3).2 ∧
      (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 3).2 (ι 0).2 ∧ (ι 3).1 = (ι 0).1) ∨
    ((SimpleGraph.cycleGraph (L' + 5)).Adj (ι 0).2 (ι 1).2 ∧ (ι 0).1 = (ι 1).1 ∧
      (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 1).1 (ι 2).1 ∧ (ι 1).2 = (ι 2).2 ∧
      (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 2).2 (ι 3).2 ∧ (ι 2).1 = (ι 3).1 ∧
      (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 3).1 (ι 0).1 ∧ (ι 3).2 = (ι 0).2) := by
  have hc := (graphOccursAt_iff _ _ _).mp hocc
  have a01 := torusGrid_adj.mp ((hc 0 1).mpr (by decide))
  have a12 := torusGrid_adj.mp ((hc 1 2).mpr (by decide))
  have a23 := torusGrid_adj.mp ((hc 2 3).mpr (by decide))
  have a30 := torusGrid_adj.mp ((hc 3 0).mpr (by decide))
  have n13 : ¬ (torusGrid (L' + 5)).Adj (ι 1) (ι 3) := fun h ↦ by
    have := (hc 1 3).mp h; revert this; decide
  rcases a01 with ⟨h01, e01⟩ | ⟨h01, e01⟩
  · left
    have h12_v : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 1).2 (ι 2).2 ∧
        (ι 1).1 = (ι 2).1 := by
      rcases a12 with ⟨h12, e12⟩ | hok
      · exfalso
        have e2 : (ι 2).2 = (ι 0).2 := e12.symm.trans e01.symm
        rcases a23 with ⟨h23, e23⟩ | ⟨h23, e23⟩
        · rcases a30 with ⟨h30, e30⟩ | ⟨h30, e30⟩
          · have h02_1 : (ι 0).1 ≠ (ι 2).1 :=
              fun h ↦ ι.injective.ne (by decide : (0 : Fin 4) ≠ 2) (Prod.ext h e2.symm)
            have h13_1 : (ι 1).1 ≠ (ι 3).1 :=
              fun h ↦ ι.injective.ne (by decide : (1 : Fin 4) ≠ 3)
                (Prod.ext h (e01.symm.trans e30.symm))
            exact cycleGraph_four_not_all_same (fun k ↦ (ι k).1) h01 h12 h23 h30 h02_1 h13_1
          · exact (SimpleGraph.cycleGraph (L' + 5)).loopless.irrefl _ (e2.symm ▸ e23 ▸ h30)
        · rcases a30 with ⟨h30, e30⟩ | ⟨h30, e30⟩
          · exact (SimpleGraph.cycleGraph (L' + 5)).loopless.irrefl _ (e30 ▸ e2.symm ▸ h23)
          · exact absurd (Prod.ext (e23.trans e30) e2)
              (ι.injective.ne (by decide : (2 : Fin 4) ≠ 0))
      · exact hok
    have h23_h : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 2).1 (ι 3).1 ∧
        (ι 2).2 = (ι 3).2 := by
      rcases a23 with hok | ⟨h23, e23⟩
      · exact hok
      · exfalso
        rcases a30 with ⟨h30, e30⟩ | ⟨h30, e30⟩
        · exact absurd (Prod.ext (h12_v.2.trans e23) (e01.symm.trans e30.symm))
            (ι.injective.ne (by decide : (1 : Fin 4) ≠ 3))
        · exact n13 (torusGrid_adj.mpr (Or.inr
            ⟨by rw [← e01]; exact h30.symm, h12_v.2.trans e23⟩))
    have h30_v : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 3).2 (ι 0).2 ∧
        (ι 3).1 = (ι 0).1 := by
      rcases a30 with ⟨h30, e30⟩ | hok
      · exfalso
        have h13_s : (ι 1).2 = (ι 3).2 := e01.symm.trans e30.symm
        exact (SimpleGraph.cycleGraph (L' + 5)).loopless.irrefl _ (h13_s ▸ h23_h.2 ▸ h12_v.1)
      · exact hok
    exact ⟨h01, e01, h12_v.1, h12_v.2, h23_h.1, h23_h.2, h30_v.1, h30_v.2⟩
  · right
    have h12_h : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 1).1 (ι 2).1 ∧
        (ι 1).2 = (ι 2).2 := by
      rcases a12 with hok | ⟨h12, e12⟩
      · exact hok
      · exfalso
        have e2 : (ι 2).1 = (ι 0).1 := e12.symm.trans e01.symm
        rcases a23 with ⟨h23, e23⟩ | ⟨h23, e23⟩
        · rcases a30 with ⟨h30, e30⟩ | ⟨h30, e30⟩
          · exact absurd (Prod.ext e2 (e23.trans e30))
              (ι.injective.ne (by decide : (2 : Fin 4) ≠ 0))
          · exact (SimpleGraph.cycleGraph (L' + 5)).loopless.irrefl _ (e30 ▸ e2.symm ▸ h23)
        · rcases a30 with ⟨h30, e30⟩ | ⟨h30, e30⟩
          · exact (SimpleGraph.cycleGraph (L' + 5)).loopless.irrefl _ (e2.symm ▸ e23 ▸ h30)
          · have h02_2 : (ι 0).2 ≠ (ι 2).2 :=
              fun h ↦ ι.injective.ne (by decide : (0 : Fin 4) ≠ 2) (Prod.ext e2.symm h)
            have h13_2 : (ι 1).2 ≠ (ι 3).2 :=
              fun h ↦ ι.injective.ne (by decide : (1 : Fin 4) ≠ 3)
                (Prod.ext (e01.symm.trans e30.symm) h)
            exact cycleGraph_four_not_all_same (fun k ↦ (ι k).2) h01 h12 h23 h30 h02_2 h13_2
    have h23_v : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 2).2 (ι 3).2 ∧
        (ι 2).1 = (ι 3).1 := by
      rcases a23 with ⟨h23, e23⟩ | hok
      · exfalso
        rcases a30 with ⟨h30, e30⟩ | ⟨h30, e30⟩
        · exact n13 (torusGrid_adj.mpr (Or.inl
            ⟨by rw [← e01]; exact h30.symm, h12_h.2.trans e23⟩))
        · exact absurd (Prod.ext (e01.symm.trans e30.symm) (h12_h.2.trans e23))
            (ι.injective.ne (by decide : (1 : Fin 4) ≠ 3))
      · exact hok
    have h30_h : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 3).1 (ι 0).1 ∧
        (ι 3).2 = (ι 0).2 := by
      rcases a30 with hok | ⟨h30, e30⟩
      · exact hok
      · exfalso
        have h13_f : (ι 1).1 = (ι 3).1 := e01.symm.trans e30.symm
        exact (SimpleGraph.cycleGraph (L' + 5)).loopless.irrefl _ (h13_f ▸ h23_v.2 ▸ h12_h.1)
    exact ⟨h01, e01, h12_h.1, h12_h.2, h23_v.1, h23_v.2, h30_h.1, h30_h.2⟩

/-- **Exact `C₄` unlabeled count on periodic square lattices (`5 ≤ L`)**: `[C₄] = 8 L²`. -/
theorem torusGrid_unlabeledCount_cycle4 {L : ℕ} (hL : 5 ≤ L) :
    unlabeledCount (torusGrid L) (SimpleGraph.cycleGraph 4) = 8 * L ^ 2 := by
  classical
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [unlabeledCount_def]
  have hm3 : 3 ≤ L' + 5 := by omega
  have h10 : (1 : Fin (L' + 5)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    change 1 % (L' + 5) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hn10 : (-1 : Fin (L' + 5)) ≠ 0 := neg_ne_zero.mpr h10
  have h1n1 : (1 : Fin (L' + 5)) ≠ -1 := fun h ↦ by
    have h2 : (2 : Fin (L' + 5)) = 0 := by
      have := congrArg (· + (1 : Fin (L' + 5))) h
      simpa only [neg_add_cancel, show (1 : Fin (L' + 5)) + 1 = 2 from rfl] using this
    have hv := congrArg Fin.val h2
    change 2 % (L' + 5) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hstep_adj : ∀ {a : Fin (L' + 5)} {s : Fin 2},
      (SimpleGraph.cycleGraph (L' + 5)).Adj a (a + if s = 0 then 1 else -1) := fun {a s} ↦ by
    fin_cases s
    · simpa using TauCeti.cycleGraph_adj_add_one hm3 a
    · have h := TauCeti.cycleGraph_adj_add_one hm3 (a - 1)
      simpa [sub_add_cancel, sub_eq_add_neg] using h.symm
  have hstep_ne : ∀ {s : Fin 2}, (if s = 0 then (1 : Fin (L' + 5)) else -1) ≠ 0 := fun {s} ↦ by
    fin_cases s <;> simp [h10, hn10]
  let key (ι : Fin 4 ↪ Fin (L' + 5) × Fin (L' + 5)) :
      (Fin (L' + 5) × Fin (L' + 5)) × Bool × Fin 2 × Fin 2 :=
    if (SimpleGraph.cycleGraph (L' + 5)).Adj (ι 0).1 (ι 1).1 then
      (ι 0, false, if (ι 1).1 = (ι 0).1 + 1 then 0 else 1,
        if (ι 2).2 = (ι 1).2 + 1 then 0 else 1)
    else
      (ι 0, true, if (ι 1).2 = (ι 0).2 + 1 then 0 else 1,
        if (ι 2).1 = (ι 1).1 + 1 then 0 else 1)
  have hbij :
      (Finset.univ.filter (graphOccursAt (torusGrid (L' + 5)) (SimpleGraph.cycleGraph 4))).card =
      Fintype.card ((Fin (L' + 5) × Fin (L' + 5)) × Bool × Fin 2 × Fin 2) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun ι _ ↦ key ι) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro ι₁ h₁ ι₂ h₂ heq
      have h0 : ι₁ 0 = ι₂ 0 := by
        have hp := congrArg Prod.fst heq
        dsimp [key] at hp
        split_ifs at hp <;> exact hp
      have ha1 := torusGrid_cycle4_axis_alt ι₁ (Finset.mem_filter.mp h₁).2
      have ha2 := torusGrid_cycle4_axis_alt ι₂ (Finset.mem_filter.mp h₂).2
      have get_step : ∀ {a b : Fin (L' + 5)}, (SimpleGraph.cycleGraph (L' + 5)).Adj a b →
          b = a + if b = a + 1 then 1 else -1 := by
        intro a b hab
        by_cases h' : b = a + 1
        · simp [h']
        · have hsub := (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab).resolve_left h'
          simp only [h', ↓reduceIte]
          rw [← sub_eq_add_neg]
          exact eq_sub_of_add_eq hsub.symm
      have hax : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι₁ 0).1 (ι₁ 1).1 ↔
          (SimpleGraph.cycleGraph (L' + 5)).Adj (ι₂ 0).1 (ι₂ 1).1 := by
        have hb := congrArg
          (fun p : (Fin (L' + 5) × Fin (L' + 5)) × Bool × Fin 2 × Fin 2 ↦ p.2.1) heq
        dsimp [key] at hb
        by_cases c1 : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι₁ 0).1 (ι₁ 1).1 <;>
          by_cases c2 : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι₂ 0).1 (ι₂ 1).1 <;>
          simp [c1, c2] at hb ⊢
      by_cases hax1 : (SimpleGraph.cycleGraph (L' + 5)).Adj (ι₁ 0).1 (ι₁ 1).1
      · have hax2 := hax.mp hax1
        have h1a := ha1.resolve_right fun h1b ↦ hax1.ne h1b.2.1
        have h2a := ha2.resolve_right fun h2b ↦ hax2.ne h2b.2.1
        have hs1 := congrArg
          (fun p : (Fin (L' + 5) × Fin (L' + 5)) × Bool × Fin 2 × Fin 2 ↦ p.2.2.1) heq
        have hs2 := congrArg
          (fun p : (Fin (L' + 5) × Fin (L' + 5)) × Bool × Fin 2 × Fin 2 ↦ p.2.2.2) heq
        dsimp [key] at hs1 hs2
        simp only [hax1, hax2, ↓reduceIte] at hs1 hs2
        have hc1 : (ι₁ 1).1 = (ι₁ 0).1 + 1 ↔ (ι₂ 1).1 = (ι₂ 0).1 + 1 := by
          by_cases c1 : (ι₁ 1).1 = (ι₁ 0).1 + 1 <;>
            by_cases c2 : (ι₂ 1).1 = (ι₂ 0).1 + 1 <;> simp [c1, c2] at hs1 ⊢
        have h1 : ι₁ 1 = ι₂ 1 := by
          refine Prod.ext ?_ ?_
          · have hif1 : (if (ι₁ 1).1 = (ι₁ 0).1 + 1 then (1 : Fin (L' + 5)) else -1) =
                if (ι₂ 1).1 = (ι₂ 0).1 + 1 then 1 else -1 := by
              by_cases c : (ι₁ 1).1 = (ι₁ 0).1 + 1
              · rw [ite_eq_left c, ite_eq_left (hc1.mp c)]
              · rw [ite_eq_right c, ite_eq_right (mt hc1.mpr c)]
            rw [get_step h1a.1, get_step h2a.1, hif1, h0]
          · exact h1a.2.1.symm.trans ((congrArg Prod.snd h0).trans h2a.2.1)
        have hc2 : (ι₁ 2).2 = (ι₁ 1).2 + 1 ↔ (ι₂ 2).2 = (ι₂ 1).2 + 1 := by
          by_cases c1 : (ι₁ 2).2 = (ι₁ 1).2 + 1 <;>
            by_cases c2 : (ι₂ 2).2 = (ι₂ 1).2 + 1 <;> simp [c1, c2] at hs2 ⊢
        have h2 : ι₁ 2 = ι₂ 2 := by
          refine Prod.ext ?_ ?_
          · exact h1a.2.2.2.1.symm.trans ((congrArg Prod.fst h1).trans h2a.2.2.2.1)
          · have hif2 : (if (ι₁ 2).2 = (ι₁ 1).2 + 1 then (1 : Fin (L' + 5)) else -1) =
                if (ι₂ 2).2 = (ι₂ 1).2 + 1 then 1 else -1 := by
              by_cases c : (ι₁ 2).2 = (ι₁ 1).2 + 1
              · rw [ite_eq_left c, ite_eq_left (hc2.mp c)]
              · rw [ite_eq_right c, ite_eq_right (mt hc2.mpr c)]
            rw [get_step h1a.2.2.1, get_step h2a.2.2.1, hif2, h1]
        have h3 : ι₁ 3 = ι₂ 3 := Prod.ext
          (h1a.2.2.2.2.2.2.2.trans ((congrArg Prod.fst h0).trans h2a.2.2.2.2.2.2.2.symm))
          (h1a.2.2.2.2.2.1.symm.trans ((congrArg Prod.snd h2).trans h2a.2.2.2.2.2.1))
        exact DFunLike.ext ι₁ ι₂ fun q ↦ by
          fin_cases q <;> [exact h0; exact h1; exact h2; exact h3]
      · have hax2 : ¬ (SimpleGraph.cycleGraph (L' + 5)).Adj (ι₂ 0).1 (ι₂ 1).1 :=
          mt hax.mpr hax1
        have h1b := ha1.resolve_left fun h1a ↦ hax1 h1a.1
        have h2b := ha2.resolve_left fun h2a ↦ hax2 h2a.1
        have hs1 := congrArg
          (fun p : (Fin (L' + 5) × Fin (L' + 5)) × Bool × Fin 2 × Fin 2 ↦ p.2.2.1) heq
        have hs2 := congrArg
          (fun p : (Fin (L' + 5) × Fin (L' + 5)) × Bool × Fin 2 × Fin 2 ↦ p.2.2.2) heq
        dsimp [key] at hs1 hs2
        simp only [hax1, hax2, ↓reduceIte] at hs1 hs2
        have hc1 : (ι₁ 1).2 = (ι₁ 0).2 + 1 ↔ (ι₂ 1).2 = (ι₂ 0).2 + 1 := by
          by_cases c1 : (ι₁ 1).2 = (ι₁ 0).2 + 1 <;>
            by_cases c2 : (ι₂ 1).2 = (ι₂ 0).2 + 1 <;> simp [c1, c2] at hs1 ⊢
        have h1 : ι₁ 1 = ι₂ 1 := by
          refine Prod.ext ?_ ?_
          · exact h1b.2.1.symm.trans ((congrArg Prod.fst h0).trans h2b.2.1)
          · have hif1 : (if (ι₁ 1).2 = (ι₁ 0).2 + 1 then (1 : Fin (L' + 5)) else -1) =
                if (ι₂ 1).2 = (ι₂ 0).2 + 1 then 1 else -1 := by
              by_cases c : (ι₁ 1).2 = (ι₁ 0).2 + 1
              · rw [ite_eq_left c, ite_eq_left (hc1.mp c)]
              · rw [ite_eq_right c, ite_eq_right (mt hc1.mpr c)]
            rw [get_step h1b.1, get_step h2b.1, hif1, h0]
        have hc2 : (ι₁ 2).1 = (ι₁ 1).1 + 1 ↔ (ι₂ 2).1 = (ι₂ 1).1 + 1 := by
          by_cases c1 : (ι₁ 2).1 = (ι₁ 1).1 + 1 <;>
            by_cases c2 : (ι₂ 2).1 = (ι₂ 1).1 + 1 <;> simp [c1, c2] at hs2 ⊢
        have h2 : ι₁ 2 = ι₂ 2 := by
          refine Prod.ext ?_ ?_
          · have hif2 : (if (ι₁ 2).1 = (ι₁ 1).1 + 1 then (1 : Fin (L' + 5)) else -1) =
                if (ι₂ 2).1 = (ι₂ 1).1 + 1 then 1 else -1 := by
              by_cases c : (ι₁ 2).1 = (ι₁ 1).1 + 1
              · rw [ite_eq_left c, ite_eq_left (hc2.mp c)]
              · rw [ite_eq_right c, ite_eq_right (mt hc2.mpr c)]
            rw [get_step h1b.2.2.1, get_step h2b.2.2.1, hif2, h1]
          · exact h1b.2.2.2.1.symm.trans ((congrArg Prod.snd h1).trans h2b.2.2.2.1)
        have h3 : ι₁ 3 = ι₂ 3 := Prod.ext
          (h1b.2.2.2.2.2.1.symm.trans ((congrArg Prod.fst h2).trans h2b.2.2.2.2.2.1))
          (h1b.2.2.2.2.2.2.2.trans ((congrArg Prod.snd h0).trans h2b.2.2.2.2.2.2.2.symm))
        exact DFunLike.ext ι₁ ι₂ fun q ↦ by
          fin_cases q <;> [exact h0; exact h1; exact h2; exact h3]
    · rintro ⟨v, axis, s1, s2⟩ _
      let δ1 : Fin (L' + 5) := if s1 = 0 then 1 else -1
      let δ2 : Fin (L' + 5) := if s2 = 0 then 1 else -1
      let u0 := v
      let u1 : Fin (L' + 5) × Fin (L' + 5) := if axis then (v.1, v.2 + δ1) else (v.1 + δ1, v.2)
      let u2 : Fin (L' + 5) × Fin (L' + 5) :=
        if axis then (v.1 + δ2, v.2 + δ1) else (v.1 + δ1, v.2 + δ2)
      let u3 : Fin (L' + 5) × Fin (L' + 5) := if axis then (v.1 + δ2, v.2) else (v.1, v.2 + δ2)
      have hd1 : δ1 ≠ 0 := hstep_ne
      have hd2 : δ2 ≠ 0 := hstep_ne
      let u : Fin 4 → Fin (L' + 5) × Fin (L' + 5) :=
        fun | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3
      have hu_inj : Function.Injective u := by
        intro p q hpq
        have hp' := Prod.ext_iff.mp hpq
        cases axis <;> fin_cases p <;> fin_cases q <;>
          dsimp [u, u0, u1, u2, u3] at hp'
        all_goals first
          | rfl
          | exact absurd (add_left_cancel ((add_zero _).trans hp'.1)).symm hd1
          | exact absurd (add_left_cancel (hp'.1.trans (add_zero _).symm)) hd1
          | exact absurd (add_left_cancel ((add_zero _).trans hp'.2)).symm hd2
          | exact absurd (add_left_cancel (hp'.2.trans (add_zero _).symm)) hd2
          | exact absurd (add_left_cancel ((add_zero _).trans hp'.1)).symm hd2
          | exact absurd (add_left_cancel (hp'.1.trans (add_zero _).symm)) hd2
          | exact absurd (add_left_cancel ((add_zero _).trans hp'.2)).symm hd1
          | exact absurd (add_left_cancel (hp'.2.trans (add_zero _).symm)) hd1
      have hne_02_1 : u0.1 ≠ u2.1 := by cases axis <;> simp [u0, u2, hd1, hd2]
      have hne_02_2 : u0.2 ≠ u2.2 := by cases axis <;> simp [u0, u2, hd1, hd2]
      have hne_13_1 : u1.1 ≠ u3.1 := by cases axis <;> simp [u1, u3, hd1, hd2]
      have hne_13_2 : u1.2 ≠ u3.2 := by cases axis <;> simp [u1, u3, hd1, hd2]
      have a01 : (torusGrid (L' + 5)).Adj u0 u1 := by
        cases axis <;> [exact torusGrid_adj.mpr (Or.inl ⟨hstep_adj, rfl⟩);
          exact torusGrid_adj.mpr (Or.inr ⟨hstep_adj, rfl⟩)]
      have a12 : (torusGrid (L' + 5)).Adj u1 u2 := by
        cases axis <;> [exact torusGrid_adj.mpr (Or.inr ⟨hstep_adj, rfl⟩);
          exact torusGrid_adj.mpr (Or.inl ⟨hstep_adj, rfl⟩)]
      have a23 : (torusGrid (L' + 5)).Adj u2 u3 := by
        cases axis <;> [exact torusGrid_adj.mpr (Or.inl ⟨hstep_adj.symm, rfl⟩);
          exact torusGrid_adj.mpr (Or.inr ⟨hstep_adj.symm, rfl⟩)]
      have a30 : (torusGrid (L' + 5)).Adj u3 u0 := by
        cases axis <;> [exact torusGrid_adj.mpr (Or.inr ⟨hstep_adj.symm, rfl⟩);
          exact torusGrid_adj.mpr (Or.inl ⟨hstep_adj.symm, rfl⟩)]
      have n02 : ¬ (torusGrid (L' + 5)).Adj u0 u2 := by
        rw [torusGrid_adj]; rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact hne_02_2 h; exact hne_02_1 h]
      have n13 : ¬ (torusGrid (L' + 5)).Adj u1 u3 := by
        rw [torusGrid_adj]; rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact hne_13_2 h; exact hne_13_1 h]
      refine ⟨⟨u, hu_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        cycleGraph4_occursAt_mk (torusGrid (L' + 5)) ⟨u, hu_inj⟩ a01 a12 a23 a30 n02 n13⟩, ?_⟩
      · have hcoord : ∀ (x : Fin (L' + 5)) (s : Fin 2),
            (if x + (if s = 0 then (1 : Fin (L' + 5)) else -1) = x + 1 then
              (0 : Fin 2) else 1) = s := by
          intro x s
          rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;> simp [h1n1.symm]
        dsimp only [key]
        cases axis
        · have ha : (SimpleGraph.cycleGraph (L' + 5)).Adj v.1 (v.1 + δ1) := hstep_adj
          change (if (SimpleGraph.cycleGraph (L' + 5)).Adj v.1 (v.1 + δ1) then
            (v, false, if v.1 + δ1 = v.1 + 1 then 0 else 1,
              if v.2 + δ2 = v.2 + 1 then 0 else 1)
            else _) = (v, false, s1, s2)
          rw [ite_eq_left ha]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext (hcoord v.1 s1) (hcoord v.2 s2)))
        · have hna : ¬ (SimpleGraph.cycleGraph (L' + 5)).Adj v.1 v.1 :=
            (SimpleGraph.cycleGraph (L' + 5)).loopless.irrefl _
          change (if (SimpleGraph.cycleGraph (L' + 5)).Adj v.1 v.1 then _ else
            (v, true, if v.2 + δ1 = v.2 + 1 then 0 else 1,
              if v.1 + δ2 = v.1 + 1 then 0 else 1)) = (v, true, s1, s2)
          rw [ite_eq_right hna]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext (hcoord v.2 s1) (hcoord v.1 s2)))
  rw [hbij]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- Square-lattice `[K₁] = L²`. -/
theorem torusGrid_unlabeledCount_complete_one (L : ℕ) :
    unlabeledCount (torusGrid L) (⊤ : SimpleGraph (Fin 1)) = L ^ 2 := by
  rw [unlabeledCount_complete_one, Fintype.card_prod, Fintype.card_fin, sq]

/-- Square-lattice `[K₂] = 4 L²` (`3 ≤ L`). -/
theorem torusGrid_unlabeledCount_complete_two {L : ℕ} (hL : 3 ≤ L) :
    unlabeledCount (torusGrid L) (⊤ : SimpleGraph (Fin 2)) = 4 * L ^ 2 := by
  rw [unlabeledCount_complete_two_eq_sum_degree]
  simp_rw [torusGrid_isRegularOfDegree_four hL _, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, sq, mul_comm]

/-- Square-lattice `[P₃] = 12 L²` (`4 ≤ L`). -/
theorem torusGrid_unlabeledCount_path3 {L : ℕ} (hL : 4 ≤ L) :
    unlabeledCount (torusGrid L) (SimpleGraph.pathGraph 3) = 12 * L ^ 2 := by
  rw [path3_eq_regular_triangleFree (torusGrid L) 4
    (torusGrid_isRegularOfDegree_four (by omega)) (torusGrid_cliqueFree_three hL),
    Fintype.card_prod, Fintype.card_fin, sq]

/-- Square-lattice `[K_{1,3}] = 24 L²` (`4 ≤ L`). -/
theorem torusGrid_unlabeledCount_starThree {L : ℕ} (hL : 4 ≤ L) :
    unlabeledCount (torusGrid L) starThreeGraph = 24 * L ^ 2 := by
  rw [unlabeledCount_starThree_regular_triangleFree (torusGrid L) 4
    (torusGrid_isRegularOfDegree_four (by omega)) (torusGrid_cliqueFree_three hL),
    Fintype.card_prod, Fintype.card_fin, sq]

/-- Square-lattice `[P₄] = 28 L²` (`5 ≤ L`). -/
theorem torusGrid_unlabeledCount_path4 {L : ℕ} (hL : 5 ≤ L) :
    unlabeledCount (torusGrid L) (SimpleGraph.pathGraph 4) = 28 * L ^ 2 := by
  have hsum := unlabeledCount_path4_add_cycle4_regular_triangleFree (torusGrid L) 4
    (torusGrid_isRegularOfDegree_four (by omega)) (torusGrid_cliqueFree_three (by omega))
  rw [torusGrid_unlabeledCount_cycle4 hL, Fintype.card_prod, Fintype.card_fin, sq] at hsum
  linarith

end SubgraphCounts

end Papers.arxiv_2111_07643
