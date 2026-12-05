module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci and Jean Paul Zerafa,
   "On two graph isomorphism problems", arXiv:2111.05725 (arXiv:2111.05725v1),
   https://arxiv.org/abs/2111.05725. Original paper copyright (c) 2021 John Baptist Gauci and
   Jean Paul Zerafa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Papers.arxiv_2111_05725.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2111_05725.CartesianDrawing
import Papers.arxiv_2111_05725.FourCycles
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Isomorphisms in the Class of Accordion Graphs

Complete characterization of when two accordion graphs $A[n, k_1]$ and $A[n, k_2]$ with
$1 \le k_1 < k_2 \le n / 2$ are isomorphic, triangle characterization ($k = 1$), uniqueness of an
isomorphic partner parameter, and concrete non-vacuity witnesses, following Section 2.1 of Gauci
and Zerafa (`arXiv:2111.05725v1`).

## Main declarations

- `Papers.arxiv_2111_05725.cliqueFree_three_accordionGraph_iff`,
  `Papers.arxiv_2111_05725.cycleGraph_three_isContained_accordionGraph_iff`: for $3 \le n$ and
  $1 \le k \le n / 2$, $A[n, k]$ is triangle-free iff $k \ne 1$ (contains $C_3$ iff $k = 1$).
- `Papers.arxiv_2111_05725.accordionGraph_iso_iff`: for $1 \le k_1 < k_2 \le n / 2$,
  $A[n, k_1] \simeq A[n, k_2]$ iff $\gcd(n, k_1) = \gcd(n, k_2) = 2$ and
  $k_1 k_2 / 2 \equiv \pm 2 \pmod{n}$.
- `Papers.arxiv_2111_05725.accordionGraph_iso_unique_right`: at most one $k_2 \ne k_1$ in
  $[1, n / 2]$ satisfies $A[n, k_1] \simeq A[n, k_2]$.
- `Papers.arxiv_2111_05725.accordionGraph_fourteen_four_iso_six`,
  `Papers.arxiv_2111_05725.accordionGraph_twentytwo_six_iso_eight`: concrete intended-domain
  isomorphism witnesses realizing both congruence signs ($-2$ and $+2$).

## Source correspondence

- `` triangle remark (line 144):
  `cliqueFree_three_accordionGraph_iff`, `cycleGraph_three_isContained_accordionGraph_iff`.
- `` (lines 128–134): `accordionGraph_iso_iff`,
  `accordionGraph_fourteen_four_iso_six`, `accordionGraph_twentytwo_six_iso_eight`.
- Section 2.1 uniqueness corollary (lines 199–205): `accordionGraph_iso_unique_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_05725

open SimpleGraph

/-! ### Cycle-step helpers and triangle characterization ($k = 1$) -/

private lemma cycleGraph_adj_step_iff {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} :
    (SimpleGraph.cycleGraph m).Adj i j ↔ j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have hstep (x y : Fin (r + 3)) : y = x + 1 ↔ y.val = (x.val + 1) % (r + 3) := by
    rw [Fin.ext_iff, Fin.val_add]; rfl
  refine ⟨fun h ↦ (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h).imp
    (hstep i j).mp (hstep j i).mp, fun h ↦ ?_⟩
  rcases h with h1 | h2
  · rw [(hstep i j).mpr h1]; exact TauCeti.cycleGraph_adj_add_one (by omega) i
  · rw [(hstep j i).mpr h2]; exact (TauCeti.cycleGraph_adj_add_one (by omega) j).symm

private lemma cycleGraph_adj_zmod_iff {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} :
    (SimpleGraph.cycleGraph n).Adj i j ↔
      ((j.val : ℕ) : ZMod n) - ((i.val : ℕ) : ZMod n) = 1 ∨
        ((j.val : ℕ) : ZMod n) - ((i.val : ℕ) : ZMod n) = -1 := by
  have heq_iff (a b : ℕ) (ha : a < n) (hb : b < n) : a = b ↔ (a : ZMod n) = (b : ZMod n) :=
    ⟨fun h ↦ h ▸ rfl, fun h ↦ by rw [← ZMod.val_natCast_of_lt ha, h, ZMod.val_natCast_of_lt hb]⟩
  rw [cycleGraph_adj_step_iff hn, heq_iff _ _ j.isLt (Nat.mod_lt _ (by omega)),
    heq_iff _ _ i.isLt (Nat.mod_lt _ (by omega))]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  exact or_congr ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

private lemma zmod_natCast_ne_zero_of_pos_lt {n a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < n) :
    (a : ZMod n) ≠ 0 :=
  fun h ↦ absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a n).mp h)) (by omega)

private lemma not_cycleGraph_triangle {n : ℕ} (hn : 4 ≤ n) {a b c : Fin n}
    (hab : (SimpleGraph.cycleGraph n).Adj a b) (hbc : (SimpleGraph.cycleGraph n).Adj b c)
    (hca : (SimpleGraph.cycleGraph n).Adj c a) : False := by
  have h1 := (cycleGraph_adj_zmod_iff (by omega)).mp hab
  have h2 := (cycleGraph_adj_zmod_iff (by omega)).mp hbc
  have h3 := (cycleGraph_adj_zmod_iff (by omega)).mp hca
  have hne1 : ((1 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hne3 : ((3 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hsum : (0 : ZMod n) = (((b.val : ℕ) : ZMod n) - a.val) +
      (((c.val : ℕ) : ZMod n) - b.val) + (((a.val : ℕ) : ZMod n) - c.val) := by abel
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rw [h1, h2, h3] at hsum
  · exact hne3 (by push_cast; linear_combination -hsum)
  · exact hne1 (by push_cast; linear_combination -hsum)
  · exact hne1 (by push_cast; linear_combination -hsum)
  · exact hne1 (by push_cast; linear_combination hsum)
  · exact hne1 (by push_cast; linear_combination -hsum)
  · exact hne1 (by push_cast; linear_combination hsum)
  · exact hne1 (by push_cast; linear_combination hsum)
  · exact hne3 (by push_cast; linear_combination hsum)

private lemma eq_one_of_two_inl_one_inr {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    {i₁ i₂ j : Fin n} (hij : (SimpleGraph.cycleGraph n).Adj i₁ i₂)
    (hs1 : j.val = i₁.val ∨ j.val = (i₁.val + k) % n)
    (hs2 : j.val = i₂.val ∨ j.val = (i₂.val + k) % n) : k = 1 := by
  have hne : i₁ ≠ i₂ := (SimpleGraph.cycleGraph n).ne_of_adj hij
  have hz_step := (cycleGraph_adj_zmod_iff (by omega)).mp hij
  have hs1z : ((j.val : ℕ) : ZMod n) = i₁.val ∨ ((j.val : ℕ) : ZMod n) = i₁.val + k := by
    rcases hs1 with h | h
    · exact Or.inl (by rw [h])
    · right; rw [h, ZMod.natCast_mod, Nat.cast_add]
  have hs2z : ((j.val : ℕ) : ZMod n) = i₂.val ∨ ((j.val : ℕ) : ZMod n) = i₂.val + k := by
    rcases hs2 with h | h
    · exact Or.inl (by rw [h])
    · right; rw [h, ZMod.natCast_mod, Nat.cast_add]
  have hdiff_ne : ((i₂.val : ℕ) : ZMod n) ≠ ((i₁.val : ℕ) : ZMod n) := fun h ↦
    hne (Fin.ext (by rw [← ZMod.val_natCast_of_lt i₂.isLt, h, ZMod.val_natCast_of_lt i₁.isLt]))
  rcases hs1z with h1 | h1 <;> rcases hs2z with h2 | h2
  · exact absurd (h2.symm.trans h1) hdiff_ne
  · have hk_eq : (k : ZMod n) = -(((i₂.val : ℕ) : ZMod n) - ((i₁.val : ℕ) : ZMod n)) := by
      linear_combination h1 - h2
    rcases hz_step with hs | hs <;> rw [hs] at hk_eq
    · exfalso; exact zmod_natCast_ne_zero_of_pos_lt (n := n) (a := k + 1) (by omega) (by omega)
        (by push_cast; rw [hk_eq]; ring)
    · have hk1z : (k : ZMod n) = ((1 : ℕ) : ZMod n) := by push_cast; rw [hk_eq]; ring
      rw [← ZMod.val_natCast_of_lt (by omega : k < n), hk1z,
        ZMod.val_natCast_of_lt (by omega : 1 < n)]
  · have hk_eq : (k : ZMod n) = ((i₂.val : ℕ) : ZMod n) - ((i₁.val : ℕ) : ZMod n) := by
      linear_combination h2 - h1
    rcases hz_step with hs | hs <;> rw [hs] at hk_eq
    · have hk1z : (k : ZMod n) = ((1 : ℕ) : ZMod n) := by push_cast; rw [hk_eq]
      rw [← ZMod.val_natCast_of_lt (by omega : k < n), hk1z,
        ZMod.val_natCast_of_lt (by omega : 1 < n)]
    · exfalso; exact zmod_natCast_ne_zero_of_pos_lt (n := n) (a := k + 1) (by omega) (by omega)
        (by push_cast; rw [hk_eq]; ring)
  · exact absurd (add_right_cancel (h2.symm.trans h1)) hdiff_ne

private lemma cycleGraph_three_eq_top :
    SimpleGraph.cycleGraph 3 = (⊤ : SimpleGraph (Fin 3)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- For `3 ≤ n` and `1 ≤ k ≤ n / 2`, the accordion graph `accordionGraph n k` is triangle-free
(`CliqueFree 3`) if and only if `k ≠ 1`. -/
theorem cliqueFree_three_accordionGraph_iff {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    (accordionGraph n k).CliqueFree 3 ↔ k ≠ 1 := by
  refine ⟨fun hcf hk_eq ↦ ?_, fun hk_ne s hs ↦ ?_⟩
  · subst hk_eq
    let u₀ : Fin n ⊕ Fin n := .inl ⟨0, by omega⟩
    let u₁ : Fin n ⊕ Fin n := .inl ⟨1, by omega⟩
    let v₁ : Fin n ⊕ Fin n := .inr ⟨1, by omega⟩
    have h01 : (accordionGraph n 1).Adj u₀ u₁ :=
      (accordionGraph_adj_inl_inl _ _).mpr
        ((cycleGraph_adj_step_iff hn).mpr (Or.inl (Nat.mod_eq_of_lt (by omega)).symm))
    have h11 : (accordionGraph n 1).Adj u₁ v₁ := (accordionGraph_adj_inl_inr _ _).mpr (Or.inl rfl)
    have h0v1 : (accordionGraph n 1).Adj u₀ v₁ :=
      (accordionGraph_adj_inl_inr _ _).mpr (Or.inr (Nat.mod_eq_of_lt (by omega)).symm)
    have hne01 : u₀ ≠ u₁ := Sum.inl_injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
    have hcl : (accordionGraph n 1).IsNClique 3 {u₀, u₁, v₁} := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact h01
        · exact h0v1
        · exact h01.symm
        · exact absurd rfl hxy
        · exact h11
        · exact h0v1.symm
        · exact h11.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp
        · simp [hne01]
    exact hcf _ hcl
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨hcl, hcard⟩ := hs
    obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := Finset.card_eq_three.mp hcard
    have hab : (accordionGraph n k).Adj a b := hcl (by simp) (by simp) hab_ne
    have hbc : (accordionGraph n k).Adj b c := hcl (by simp) (by simp) hbc_ne
    have hca : (accordionGraph n k).Adj c a := hcl (by simp) (by simp) hac_ne.symm
    rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂ <;> rcases c with i₃ | j₃ <;>
      simp only [accordionGraph_adj_inl_inl, accordionGraph_adj_inr_inr,
        accordionGraph_adj_inl_inr, accordionGraph_adj_inr_inl] at hab hbc hca
    · exact not_cycleGraph_triangle hn4 hab hbc hca
    · exact hk_ne (eq_one_of_two_inl_one_inr hn4 hk1 hk2 hab hca hbc)
    · exact hk_ne (eq_one_of_two_inl_one_inr hn4 hk1 hk2 hca hbc hab)
    · have hj_adj : (SimpleGraph.cycleGraph n).Adj
          ⟨(n - j₂.val) % n, Nat.mod_lt _ (by omega)⟩
          ⟨(n - j₃.val) % n, Nat.mod_lt _ (by omega)⟩ := by
        simpa using (accordionSwapIso n k).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inr j₂ j₃).mpr hbc)
      have hs1 : ((n - i₁.val) % n = (n - j₂.val) % n ∨
          (n - i₁.val) % n = ((n - j₂.val) % n + k) % n) := by
        simpa using (accordionSwapIso n k).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inl j₂ i₁).mpr hab)
      have hs2 : ((n - i₁.val) % n = (n - j₃.val) % n ∨
          (n - i₁.val) % n = ((n - j₃.val) % n + k) % n) := by
        simpa using (accordionSwapIso n k).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inl j₃ i₁).mpr hca)
      exact hk_ne (eq_one_of_two_inl_one_inr hn4 hk1 hk2
        (j := ⟨(n - i₁.val) % n, Nat.mod_lt _ (by omega)⟩) hj_adj hs1 hs2)
    · exact hk_ne (eq_one_of_two_inl_one_inr hn4 hk1 hk2 hbc hab hca)
    · have hj_adj : (SimpleGraph.cycleGraph n).Adj
          ⟨(n - j₁.val) % n, Nat.mod_lt _ (by omega)⟩
          ⟨(n - j₃.val) % n, Nat.mod_lt _ (by omega)⟩ := by
        simpa using (accordionSwapIso n k).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inr j₁ j₃).mpr hca.symm)
      have hs1 : ((n - i₂.val) % n = (n - j₁.val) % n ∨
          (n - i₂.val) % n = ((n - j₁.val) % n + k) % n) := by
        simpa using (accordionSwapIso n k).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inl j₁ i₂).mpr hab)
      have hs2 : ((n - i₂.val) % n = (n - j₃.val) % n ∨
          (n - i₂.val) % n = ((n - j₃.val) % n + k) % n) := by
        simpa using (accordionSwapIso n k).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inl j₃ i₂).mpr hbc)
      exact hk_ne (eq_one_of_two_inl_one_inr hn4 hk1 hk2
        (j := ⟨(n - i₂.val) % n, Nat.mod_lt _ (by omega)⟩) hj_adj hs1 hs2)
    · have hj_adj : (SimpleGraph.cycleGraph n).Adj
          ⟨(n - j₁.val) % n, Nat.mod_lt _ (by omega)⟩
          ⟨(n - j₂.val) % n, Nat.mod_lt _ (by omega)⟩ := by
        simpa using (accordionSwapIso n k).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inr j₁ j₂).mpr hab)
      have hs1 : ((n - i₃.val) % n = (n - j₁.val) % n ∨
          (n - i₃.val) % n = ((n - j₁.val) % n + k) % n) := by
        simpa using (accordionSwapIso n k).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inl j₁ i₃).mpr hca)
      have hs2 : ((n - i₃.val) % n = (n - j₂.val) % n ∨
          (n - i₃.val) % n = ((n - j₂.val) % n + k) % n) := by
        simpa using (accordionSwapIso n k).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inl j₂ i₃).mpr hbc)
      exact hk_ne (eq_one_of_two_inl_one_inr hn4 hk1 hk2
        (j := ⟨(n - i₃.val) % n, Nat.mod_lt _ (by omega)⟩) hj_adj hs1 hs2)
    · exact not_cycleGraph_triangle hn4 hab hbc hca

/-- Equivalent subgraph-containment formulation: for `3 ≤ n` and `1 ≤ k ≤ n / 2`,
`accordionGraph n k` contains a $3$-cycle `SimpleGraph.cycleGraph 3` if and only if `k = 1`. -/
theorem cycleGraph_three_isContained_accordionGraph_iff {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    SimpleGraph.cycleGraph 3 ⊑ accordionGraph n k ↔ k = 1 := by
  rw [cycleGraph_three_eq_top, ← SimpleGraph.not_cliqueFree_iff_top_isContained,
    cliqueFree_three_accordionGraph_iff hn hk1 hk2, not_not]

/-! ### Helper lemmas for necessity in `` -/

private def vertIdx {n : ℕ} : Fin n ⊕ Fin n → ZMod n
  | .inl i => i.val
  | .inr j => j.val

private lemma card_connectedComponent_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent := by
  let ec : G.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := ConnectedComponent.lift (fun v ↦ H.connectedComponentMk (e v))
        fun _ _ p _ ↦ ConnectedComponent.eq.mpr (p.map e.toHom).reachable
      invFun := ConnectedComponent.lift (fun w ↦ G.connectedComponentMk (e.symm w))
        fun _ _ p _ ↦ ConnectedComponent.eq.mpr (p.map e.symm.toHom).reachable
      left_inv := ConnectedComponent.ind fun v ↦ by simp
      right_inv := ConnectedComponent.ind fun w ↦ by simp }
  exact Nat.card_congr ec

private lemma zmod_sub_of_cycleSubgraph_walk {n : ℕ} (hn : 3 ≤ n) {u v : Fin n ⊕ Fin n}
    (w : (accordionCycleSubgraph n).Walk u v) :
    ∃ s : ℤ, Int.natAbs s ≤ w.length ∧ vertIdx v - vertIdx u = (s : ZMod n) := by
  induction w with
  | nil => exact ⟨0, by simp, by simp⟩
  | @cons a b c hadj p ih =>
    obtain ⟨s', hs'_len, hs'_eq⟩ := ih
    have hstep : vertIdx b - vertIdx a = 1 ∨ vertIdx b - vertIdx a = -1 := by
      rcases a with i | i <;> rcases b with j | j <;> try (simp_all; done)
      · exact (cycleGraph_adj_zmod_iff hn).mp ((accordionCycleSubgraph_adj_inl_inl i j).mp hadj)
      · exact (cycleGraph_adj_zmod_iff hn).mp ((accordionCycleSubgraph_adj_inr_inr i j).mp hadj)
    rcases hstep with h1 | h1
    · refine ⟨s' + 1, ?_, by push_cast; linear_combination hs'_eq + h1⟩
      simp only [SimpleGraph.Walk.length_cons]; omega
    · refine ⟨s' - 1, ?_, by push_cast; linear_combination hs'_eq + h1⟩
      simp only [SimpleGraph.Walk.length_cons]; omega

private lemma exists_cycleSubgraph_walk_inr {n : ℕ} (hn : 3 ≤ n) :
    ∀ t : ℕ, (ht : t < n) →
      ∃ w : (accordionCycleSubgraph n).Walk (.inr ⟨0, by omega⟩) (.inr ⟨t, ht⟩), w.length = t
  | 0, _ => ⟨.nil, rfl⟩
  | t + 1, ht => by
    obtain ⟨w₀, hw₀⟩ := exists_cycleSubgraph_walk_inr hn t (by omega)
    have hadj : (accordionCycleSubgraph n).Adj (.inr ⟨t, by omega⟩) (.inr ⟨t + 1, ht⟩) :=
      (accordionCycleSubgraph_adj_inr_inr _ _).mpr
        ((cycleGraph_adj_step_iff hn).mpr (Or.inl (Nat.mod_eq_of_lt ht).symm))
    exact ⟨w₀.concat hadj, by rw [SimpleGraph.Walk.length_concat, hw₀]⟩

private lemma spoke_neighbors_diff_zmod {n k : ℕ}
    {w y₁ y₂ : Fin n ⊕ Fin n} (hne : y₁ ≠ y₂)
    (h1 : (accordionSpokeSubgraph n k).Adj w y₁) (h2 : (accordionSpokeSubgraph n k).Adj w y₂) :
    vertIdx y₂ - vertIdx y₁ = (k : ZMod n) ∨ vertIdx y₂ - vertIdx y₁ = -(k : ZMod n) := by
  have hfin_eq {a b : Fin n} (h : ((a.val : ℕ) : ZMod n) = b.val) : a = b :=
    Fin.ext (by rw [← ZMod.val_natCast_of_lt a.isLt, h, ZMod.val_natCast_of_lt b.isLt])
  rcases w with i | j
  · rcases y₁ with a | j₁ <;> [exact (accordionSpokeSubgraph_adj_inl_inl i a h1).elim; skip]
    rcases y₂ with b | j₂ <;> [exact (accordionSpokeSubgraph_adj_inl_inl i b h2).elim; skip]
    have hj1 : ((j₁.val : ℕ) : ZMod n) = i.val ∨ ((j₁.val : ℕ) : ZMod n) = i.val + k := by
      rcases (accordionSpokeSubgraph_adj_inl_inr i j₁).mp h1 with h | h
      · exact Or.inl (by rw [h])
      · right; rw [h, ZMod.natCast_mod, Nat.cast_add]
    have hj2 : ((j₂.val : ℕ) : ZMod n) = i.val ∨ ((j₂.val : ℕ) : ZMod n) = i.val + k := by
      rcases (accordionSpokeSubgraph_adj_inl_inr i j₂).mp h2 with h | h
      · exact Or.inl (by rw [h])
      · right; rw [h, ZMod.natCast_mod, Nat.cast_add]
    dsimp only [vertIdx]
    rcases hj1 with h1' | h1' <;> rcases hj2 with h2' | h2'
    · exact absurd (congrArg Sum.inr (hfin_eq (h1'.trans h2'.symm))) hne
    · exact Or.inl (by linear_combination h2' - h1')
    · exact Or.inr (by linear_combination h2' - h1')
    · exact absurd (congrArg Sum.inr (hfin_eq (h1'.trans h2'.symm))) hne
  · rcases y₁ with i₁ | a <;> [skip; exact (accordionSpokeSubgraph_adj_inr_inr j a h1).elim]
    rcases y₂ with i₂ | b <;> [skip; exact (accordionSpokeSubgraph_adj_inr_inr j b h2).elim]
    have hi1 : ((j.val : ℕ) : ZMod n) = i₁.val ∨ ((j.val : ℕ) : ZMod n) = i₁.val + k := by
      rcases (accordionSpokeSubgraph_adj_inr_inl j i₁).mp h1 with h | h
      · exact Or.inl (by rw [h])
      · right; rw [h, ZMod.natCast_mod, Nat.cast_add]
    have hi2 : ((j.val : ℕ) : ZMod n) = i₂.val ∨ ((j.val : ℕ) : ZMod n) = i₂.val + k := by
      rcases (accordionSpokeSubgraph_adj_inr_inl j i₂).mp h2 with h | h
      · exact Or.inl (by rw [h])
      · right; rw [h, ZMod.natCast_mod, Nat.cast_add]
    dsimp only [vertIdx]
    rcases hi1 with h1' | h1' <;> rcases hi2 with h2' | h2'
    · exact absurd (congrArg Sum.inl (hfin_eq (h1'.symm.trans h2'))) hne
    · exact Or.inr (by linear_combination h1' - h2')
    · exact Or.inl (by linear_combination h1' - h2')
    · exact absurd (congrArg Sum.inl (hfin_eq (by linear_combination h2' - h1'))) hne

private lemma not_preserve_factors_of_lt {n k₁ k₂ : ℕ}
    (hn : 4 ≤ n) (hk1 : 1 ≤ k₁) (hk12 : k₁ < k₂) (hk2 : k₂ ≤ n / 2)
    (φ : accordionGraph n k₁ ≃g accordionGraph n k₂)
    (hCyc : ∀ u v, (accordionCycleSubgraph n).Adj u v ↔
      (accordionCycleSubgraph n).Adj (φ u) (φ v))
    (hSpk : ∀ u v, (accordionSpokeSubgraph n k₁).Adj u v ↔
      (accordionSpokeSubgraph n k₂).Adj (φ u) (φ v)) : False := by
  let φc : accordionCycleSubgraph n ≃g accordionCycleSubgraph n :=
    restrictIsoOfAdjIff φ.toEquiv hCyc
  obtain ⟨w, hw_len⟩ := exists_cycleSubgraph_walk_inr (by omega : 3 ≤ n) k₁ (by omega)
  obtain ⟨s, hs_abs, hs_eq⟩ := zmod_sub_of_cycleSubgraph_walk (by omega) (w.map φc.toHom)
  rw [SimpleGraph.Walk.length_map, hw_len] at hs_abs
  have hv0 : (accordionSpokeSubgraph n k₂).Adj (φ (.inl ⟨0, by omega⟩))
      (φ (.inr ⟨0, by omega⟩)) :=
    (hSpk _ _).mp ((accordionSpokeSubgraph_adj_inl_inr _ _).mpr (Or.inl rfl))
  have hvk : (accordionSpokeSubgraph n k₂).Adj (φ (.inl ⟨0, by omega⟩))
      (φ (.inr ⟨k₁, by omega⟩)) :=
    (hSpk _ _).mp ((accordionSpokeSubgraph_adj_inl_inr _ _).mpr
      (Or.inr (by rw [zero_add, Nat.mod_eq_of_lt (by omega)])))
  have hne_img : φ (.inr ⟨0, by omega⟩) ≠ φ (.inr ⟨k₁, by omega⟩) :=
    φ.injective.ne (Sum.inr_injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
  have hdiff := spoke_neighbors_diff_zmod hne_img hv0 hvk
  have hcast_zero {m : ℤ} (hm0 : m ≠ 0) (hm_lt : m.natAbs < n) (hz : (m : ZMod n) = 0) : False := by
    have hdvd : (n : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mp hz
    have hdvd_nat : n ∣ m.natAbs := Int.natCast_dvd.mp hdvd
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hdvd_nat) (by omega)
  have hs_eq' : vertIdx (φ (.inr ⟨k₁, by omega⟩)) - vertIdx (φ (.inr ⟨0, by omega⟩)) =
      (s : ZMod n) := by simpa [φc] using hs_eq
  rcases hdiff with hd | hd
  · exact hcast_zero (m := s - k₂) (by omega) (by omega)
      (by push_cast; linear_combination hs_eq'.symm.trans hd)
  · exact hcast_zero (m := s + k₂) (by omega) (by omega)
      (by push_cast; linear_combination hs_eq'.symm.trans hd)

private def PosSpoke {n : ℕ} (k : ℕ) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | .inl i, .inr j => j.val = (i.val + k) % n
  | .inr j, .inl i => i.val = j.val
  | _, _ => False

private def NegSpoke {n : ℕ} (k : ℕ) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | .inl i, .inr j => j.val = i.val
  | .inr j, .inl i => j.val = (i.val + k) % n
  | _, _ => False

private lemma posSpoke_or_negSpoke {n k : ℕ} {u v : Fin n ⊕ Fin n}
    (h : (accordionSpokeSubgraph n k).Adj u v) : PosSpoke k u v ∨ NegSpoke k u v := by
  rcases u with i | j <;> rcases v with i' | j' <;> try (simp_all; done)
  · exact ((accordionSpokeSubgraph_adj_inl_inr i j').mp h).elim Or.inr Or.inl
  · exact ((accordionSpokeSubgraph_adj_inr_inl j i').mp h).elim (fun h' ↦ Or.inl h'.symm) Or.inr

private lemma posSpoke_step {n k : ℕ} {u v w : Fin n ⊕ Fin n}
    (hp : PosSpoke k u v) (hvw : (accordionSpokeSubgraph n k).Adj v w) (hne : w ≠ u) :
    PosSpoke k v w ∧ vertIdx w = vertIdx u + (k : ZMod n) := by
  have hfin_eq {a b : Fin n} (h : ((a.val : ℕ) : ZMod n) = b.val) : a = b :=
    Fin.ext (by rw [← ZMod.val_natCast_of_lt a.isLt, h, ZMod.val_natCast_of_lt b.isLt])
  rcases u with i | j <;> rcases v with a | b <;> try exact hp.elim
  · rcases w with i' | b' <;> [skip; exact (accordionSpokeSubgraph_adj_inr_inr b b' hvw).elim]
    change b.val = (i.val + k) % n at hp
    rcases (accordionSpokeSubgraph_adj_inr_inl b i').mp hvw with h1 | h2
    · refine ⟨h1.symm, ?_⟩
      dsimp only [vertIdx]; rw [← h1, hp, ZMod.natCast_mod, Nat.cast_add]
    · exfalso; apply hne; apply congrArg Sum.inl; apply hfin_eq
      have hz1 : ((b.val : ℕ) : ZMod n) = i.val + k := by rw [hp, ZMod.natCast_mod, Nat.cast_add]
      have hz2 : ((b.val : ℕ) : ZMod n) = i'.val + k := by rw [h2, ZMod.natCast_mod, Nat.cast_add]
      linear_combination hz2.symm.trans hz1
  · rcases w with a' | j' <;> [exact (accordionSpokeSubgraph_adj_inl_inl a a' hvw).elim; skip]
    change a.val = j.val at hp
    rcases (accordionSpokeSubgraph_adj_inl_inr a j').mp hvw with h1 | h2
    · exfalso; exact hne (congrArg Sum.inr (Fin.ext (h1.trans hp)))
    · refine ⟨h2, ?_⟩
      dsimp only [vertIdx]; rw [h2, hp, ZMod.natCast_mod, Nat.cast_add]

private lemma negSpoke_step {n k : ℕ} {u v w : Fin n ⊕ Fin n}
    (hn_sp : NegSpoke k u v) (hvw : (accordionSpokeSubgraph n k).Adj v w) (hne : w ≠ u) :
    NegSpoke k v w ∧ vertIdx w = vertIdx u - (k : ZMod n) := by
  have hfin_eq {a b : Fin n} (h : ((a.val : ℕ) : ZMod n) = b.val) : a = b :=
    Fin.ext (by rw [← ZMod.val_natCast_of_lt a.isLt, h, ZMod.val_natCast_of_lt b.isLt])
  rcases u with i | j <;> rcases v with a | b <;> try exact hn_sp.elim
  · rcases w with i' | b' <;> [skip; exact (accordionSpokeSubgraph_adj_inr_inr b b' hvw).elim]
    change b.val = i.val at hn_sp
    rcases (accordionSpokeSubgraph_adj_inr_inl b i').mp hvw with h1 | h2
    · exfalso; exact hne (congrArg Sum.inl (Fin.ext (h1.symm.trans hn_sp)))
    · refine ⟨h2, ?_⟩
      have hz : ((b.val : ℕ) : ZMod n) = i'.val + k := by rw [h2, ZMod.natCast_mod, Nat.cast_add]
      dsimp only [vertIdx]; rw [hn_sp] at hz; linear_combination -hz
  · rcases w with a' | j' <;> [exact (accordionSpokeSubgraph_adj_inl_inl a a' hvw).elim; skip]
    change j.val = (a.val + k) % n at hn_sp
    rcases (accordionSpokeSubgraph_adj_inl_inr a j').mp hvw with h1 | h2
    · refine ⟨h1, ?_⟩
      have hz : ((j.val : ℕ) : ZMod n) = a.val + k := by rw [hn_sp, ZMod.natCast_mod, Nat.cast_add]
      dsimp only [vertIdx]; rw [h1]; linear_combination -hz
    · exfalso; apply hne; apply congrArg Sum.inr; apply hfin_eq
      rw [h2, ← hn_sp]

private lemma cycle_common_neighbors_diff_zmod {n : ℕ} (hn : 4 ≤ n)
    {c x y : Fin n ⊕ Fin n} (hne : x ≠ y)
    (hx : (accordionCycleSubgraph n).Adj c x) (hy : (accordionCycleSubgraph n).Adj c y) :
    vertIdx y - vertIdx x = 2 ∨ vertIdx y - vertIdx x = -2 := by
  have hfin_eq {a b : Fin n} (h : ((a.val : ℕ) : ZMod n) = b.val) : a = b :=
    Fin.ext (by rw [← ZMod.val_natCast_of_lt a.isLt, h, ZMod.val_natCast_of_lt b.isLt])
  rcases c with ic | jc
  · rcases x with ix | jx <;> [skip; exact (accordionCycleSubgraph_adj_inl_inr ic jx hx).elim]
    rcases y with iy | jy <;> [skip; exact (accordionCycleSubgraph_adj_inl_inr ic jy hy).elim]
    have hx' := (cycleGraph_adj_zmod_iff (by omega)).mp
      ((accordionCycleSubgraph_adj_inl_inl ic ix).mp hx)
    have hy' := (cycleGraph_adj_zmod_iff (by omega)).mp
      ((accordionCycleSubgraph_adj_inl_inl ic iy).mp hy)
    dsimp only [vertIdx]
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
    · exact absurd (congrArg Sum.inl (hfin_eq (by linear_combination hx' - hy'))) hne
    · exact Or.inr (by linear_combination hy' - hx')
    · exact Or.inl (by linear_combination hy' - hx')
    · exact absurd (congrArg Sum.inl (hfin_eq (by linear_combination hx' - hy'))) hne
  · rcases x with ix | jx <;> [exact (accordionCycleSubgraph_adj_inr_inl jc ix hx).elim; skip]
    rcases y with iy | jy <;> [exact (accordionCycleSubgraph_adj_inr_inl jc iy hy).elim; skip]
    have hx' := (cycleGraph_adj_zmod_iff (by omega)).mp
      ((accordionCycleSubgraph_adj_inr_inr jc jx).mp hx)
    have hy' := (cycleGraph_adj_zmod_iff (by omega)).mp
      ((accordionCycleSubgraph_adj_inr_inr jc jy).mp hy)
    dsimp only [vertIdx]
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
    · exact absurd (congrArg Sum.inr (hfin_eq (by linear_combination hx' - hy'))) hne
    · exact Or.inr (by linear_combination hy' - hx')
    · exact Or.inl (by linear_combination hy' - hx')
    · exact absurd (congrArg Sum.inr (hfin_eq (by linear_combination hx' - hy'))) hne

private lemma necessity_of_swap_factors {n k₁ k₂ : ℕ}
    (hn : 8 ≤ n) (hk1 : 3 ≤ k₁) (hk12 : k₁ < k₂) (hk2 : 2 * k₂ < n)
    (φ : accordionGraph n k₁ ≃g accordionGraph n k₂)
    (hCS : ∀ u v, (accordionCycleSubgraph n).Adj u v ↔
      (accordionSpokeSubgraph n k₂).Adj (φ u) (φ v))
    (hSC : ∀ u v, (accordionSpokeSubgraph n k₁).Adj u v ↔
      (accordionCycleSubgraph n).Adj (φ u) (φ v)) :
    (Nat.gcd n k₁ = 2 ∧ Nat.gcd n k₂ = 2) ∧
      (((k₁ * k₂ / 2 : ℕ) : ZMod n) = 2 ∨ ((k₁ * k₂ / 2 : ℕ) : ZMod n) = -2) := by
  have hg1 : Nat.gcd n k₁ = 2 := by
    rw [← card_connectedComponent_accordionSpokeSubgraph (by omega),
      card_connectedComponent_congr (restrictIsoOfAdjIff φ.toEquiv hSC),
      card_connectedComponent_accordionCycleSubgraph (by omega)]
  have hg2 : Nat.gcd n k₂ = 2 := by
    rw [← card_connectedComponent_accordionSpokeSubgraph (by omega),
      ← card_connectedComponent_congr (restrictIsoOfAdjIff φ.toEquiv hCS),
      card_connectedComponent_accordionCycleSubgraph (by omega)]
  refine ⟨⟨hg1, hg2⟩, ?_⟩
  let ψ := φ.symm
  let seq (t : ℕ) : Fin n ⊕ Fin n := ψ (.inr ⟨t % n, Nat.mod_lt _ (by omega)⟩)
  have hseq_spk (t : ℕ) : (accordionSpokeSubgraph n k₁).Adj (seq t) (seq (t + 1)) := by
    have hcyc : (accordionCycleSubgraph n).Adj (.inr ⟨t % n, Nat.mod_lt _ (by omega)⟩)
        (.inr ⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩) :=
      (accordionCycleSubgraph_adj_inr_inr _ _).mpr
        ((cycleGraph_adj_step_iff (by omega)).mpr (Or.inl (by rw [Nat.mod_add_mod])))
    exact (hSC _ _).mpr (by simpa [seq, ψ] using hcyc)
  have hseq_ne (t : ℕ) : seq (t + 2) ≠ seq t := by
    refine ψ.injective.ne (Sum.inr_injective.ne (Fin.ne_of_val_ne ?_))
    dsimp only; intro hmod
    have hz : ((2 : ℕ) : ZMod n) = 0 := by
      have h1 : (((t + 2) % n : ℕ) : ZMod n) = ((t % n : ℕ) : ZMod n) := by rw [hmod]
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add] at h1
      linear_combination h1
    exact zmod_natCast_ne_zero_of_pos_lt (n := n) (a := 2) (by omega) (by omega) hz
  have hk2_even : 2 ∣ k₂ := hg2 ▸ Nat.gcd_dvd_right n k₂
  let m := k₂ / 2
  have hm_eq : 2 * m = k₂ := Nat.mul_div_cancel' hk2_even
  have hprod_eq : m * k₁ = k₁ * k₂ / 2 := by
    calc m * k₁ = (k₁ * (2 * m)) / 2 := by
          rw [show k₁ * (2 * m) = (m * k₁) * 2 by ring, Nat.mul_div_cancel _ zero_lt_two]
      _ = k₁ * k₂ / 2 := by rw [hm_eq]
  have hseq_k2 : seq (2 * m) = ψ (.inr ⟨k₂, by omega⟩) := by
    dsimp only [seq]; rw [hm_eq]; congr 3; exact Nat.mod_eq_of_lt (by omega)
  have hseq_0 : seq 0 = ψ (.inr ⟨0, by omega⟩) := by
    dsimp only [seq]; congr 3
  have hc0 : (accordionCycleSubgraph n).Adj (ψ (.inl ⟨0, by omega⟩)) (seq 0) := by
    rw [hseq_0]; apply (hCS _ _).mpr
    simp only [ψ, RelIso.apply_symm_apply, accordionSpokeSubgraph_adj_inl_inr, true_or]
  have hck2 : (accordionCycleSubgraph n).Adj (ψ (.inl ⟨0, by omega⟩)) (seq (2 * m)) := by
    rw [hseq_k2]; apply (hCS _ _).mpr
    simp only [ψ, RelIso.apply_symm_apply, accordionSpokeSubgraph_adj_inl_inr]
    exact Or.inr (by rw [zero_add, Nat.mod_eq_of_lt (by omega)])
  have h0_ne_k2 : seq 0 ≠ seq (2 * m) := by
    rw [hseq_0, hseq_k2]
    exact ψ.injective.ne (Sum.inr_injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
  have hc_diff := cycle_common_neighbors_diff_zmod (by omega) h0_ne_k2 hc0 hck2
  rcases posSpoke_or_negSpoke (hseq_spk 0) with hpos0 | hneg0
  · have hpos_ind : ∀ r : ℕ, PosSpoke k₁ (seq (2 * r)) (seq (2 * r + 1)) ∧
        vertIdx (seq (2 * r)) = vertIdx (seq 0) + ((r * k₁ : ℕ) : ZMod n) := by
      intro r; induction r with
      | zero => exact ⟨hpos0, by simp⟩
      | succ r ih =>
        obtain ⟨hp1, hidx1⟩ := posSpoke_step ih.1 (hseq_spk (2 * r + 1)) (hseq_ne (2 * r))
        obtain ⟨hp2, _⟩ := posSpoke_step hp1 (hseq_spk (2 * r + 2)) (hseq_ne (2 * r + 1))
        refine ⟨by simpa [Nat.mul_succ] using hp2, ?_⟩
        rw [show 2 * (r + 1) = 2 * r + 2 by ring, hidx1, ih.2,
          show (r + 1) * k₁ = r * k₁ + k₁ by ring, Nat.cast_add, add_assoc]
    have hidx_m := (hpos_ind m).2
    rw [hprod_eq] at hidx_m
    rcases hc_diff with hd | hd <;> rw [hidx_m] at hd
    · exact Or.inl (by linear_combination hd)
    · exact Or.inr (by linear_combination hd)
  · have hneg_ind : ∀ r : ℕ, NegSpoke k₁ (seq (2 * r)) (seq (2 * r + 1)) ∧
        vertIdx (seq (2 * r)) = vertIdx (seq 0) - ((r * k₁ : ℕ) : ZMod n) := by
      intro r; induction r with
      | zero => exact ⟨hneg0, by simp⟩
      | succ r ih =>
        obtain ⟨hn1, hidx1⟩ := negSpoke_step ih.1 (hseq_spk (2 * r + 1)) (hseq_ne (2 * r))
        obtain ⟨hn2, _⟩ := negSpoke_step hn1 (hseq_spk (2 * r + 2)) (hseq_ne (2 * r + 1))
        refine ⟨by simpa [Nat.mul_succ] using hn2, ?_⟩
        rw [show 2 * (r + 1) = 2 * r + 2 by ring, hidx1, ih.2,
          show (r + 1) * k₁ = r * k₁ + k₁ by ring, Nat.cast_add]; abel
    have hidx_m := (hneg_ind m).2
    rw [hprod_eq] at hidx_m
    rcases hc_diff with hd | hd <;> rw [hidx_m] at hd
    · exact Or.inr (by linear_combination -hd)
    · exact Or.inl (by linear_combination -hd)

/-! ### Helper lemmas for sufficiency in `` -/

private def sumFinTwoEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Fin 2 where
  toFun | .inl t => (t, 0) | .inr t => (t, 1)
  invFun p := if p.2.val = 0 then .inl p.1 else .inr p.1
  left_inv := by rintro (t | t) <;> rfl
  right_inv := by rintro ⟨t, j⟩; fin_cases j <;> rfl

private noncomputable def spokeCycleEquiv {n k₁ : ℕ} (hn : 4 ≤ n) (hg1 : Nat.gcd n k₁ = 2) :
    Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := by
  have hdiv : 2 * n / Nat.gcd n k₁ = n := by rw [hg1, Nat.mul_div_right _ zero_lt_two]
  exact (sumFinTwoEquiv n).trans
    ((Equiv.prodCongr (finCongr hdiv.symm) (finCongr hg1.symm)).trans
      (cartesianAccordionEquiv (n := n) (k := k₁) (by omega)))

private lemma spokeCycleEquiv_inl {n k₁ : ℕ} (hn : 4 ≤ n) (hg1 : Nat.gcd n k₁ = 2) (t : Fin n) :
    spokeCycleEquiv hn hg1 (.inl t) =
      if t.val % 2 = 0 then .inr ⟨((t.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
      else .inl ⟨((t.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩ := by
  simp [spokeCycleEquiv, sumFinTwoEquiv]

private lemma spokeCycleEquiv_inr {n k₁ : ℕ} (hn : 4 ≤ n) (hg1 : Nat.gcd n k₁ = 2) (t : Fin n) :
    spokeCycleEquiv hn hg1 (.inr t) =
      if t.val % 2 = 0 then .inr ⟨(1 + (t.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
      else .inl ⟨(1 + (t.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩ := by
  simp [spokeCycleEquiv, sumFinTwoEquiv]

private lemma half_mul_even_mod_zero {n k₁ : ℕ} (hn_even : 2 ∣ n) (hk1_even : 2 ∣ k₁) :
    ((n / 2) * k₁) % n = 0 := by
  obtain ⟨m, rfl⟩ := hn_even; obtain ⟨r, rfl⟩ := hk1_even
  rw [Nat.mul_div_right _ zero_lt_two, show m * (2 * r) = (2 * m) * r by ring, Nat.mul_mod_right]

private lemma spokeCycle_adj_step {n k₁ : ℕ} (hn : 4 ≤ n) (hg1 : Nat.gcd n k₁ = 2)
    (c : ℕ) (t : Fin n) :
    (accordionGraph n k₁).Adj
      (if t.val % 2 = 0 then .inr ⟨(c + (t.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
        else .inl ⟨(c + (t.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩)
      (if ((t.val + 1) % n) % 2 = 0 then
          .inr ⟨(c + (((t.val + 1) % n) / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
        else .inl ⟨(c + (((t.val + 1) % n) / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩) := by
  have hn_even : 2 ∣ n := hg1 ▸ Nat.gcd_dvd_left n k₁
  have hk1_even : 2 ∣ k₁ := hg1 ▸ Nat.gcd_dvd_right n k₁
  by_cases ht_par : t.val % 2 = 0
  · have hlt : t.val + 1 < n := by obtain ⟨m, hm⟩ := hn_even; have := t.isLt; omega
    have hmod : (t.val + 1) % n = t.val + 1 := Nat.mod_eq_of_lt hlt
    have hpar1 : (t.val + 1) % 2 ≠ 0 := by omega
    have hdiv1 : (t.val + 1) / 2 = t.val / 2 := by omega
    simp only [ht_par, hmod, hpar1, hdiv1, ↓reduceIte, accordionGraph_adj_inr_inl, Or.inl]
  · by_cases hlt : t.val + 1 < n
    · have hmod : (t.val + 1) % n = t.val + 1 := Nat.mod_eq_of_lt hlt
      have hpar1 : (t.val + 1) % 2 = 0 := by omega
      have hdiv1 : (t.val + 1) / 2 = t.val / 2 + 1 := by omega
      simp only [ht_par, hmod, hpar1, hdiv1, ↓reduceIte, accordionGraph_adj_inl_inr]
      right; rw [Nat.mod_add_mod, show c + (t.val / 2 + 1) * k₁ = c + t.val / 2 * k₁ + k₁ by ring]
    · have htn : t.val + 1 = n := by have := t.isLt; omega
      have hdiv_n : t.val / 2 + 1 = n / 2 := by obtain ⟨m, hm⟩ := hn_even; omega
      simp only [ht_par, htn, Nat.mod_self, Nat.zero_mod, ↓reduceIte, Nat.zero_div, zero_mul,
        add_zero, accordionGraph_adj_inl_inr]
      right; rw [Nat.mod_add_mod, show c + t.val / 2 * k₁ + k₁ = c + (t.val / 2 + 1) * k₁ by ring,
        hdiv_n, Nat.add_mod c, half_mul_even_mod_zero hn_even hk1_even, add_zero, Nat.mod_mod]

private lemma spokeCycle_adj_vert {n k₁ : ℕ} (hn : 4 ≤ n) (hg1 : Nat.gcd n k₁ = 2) (t : Fin n) :
    (accordionGraph n k₁).Adj (spokeCycleEquiv hn hg1 (.inl t))
      (spokeCycleEquiv hn hg1 (.inr t)) := by
  rw [spokeCycleEquiv_inl, spokeCycleEquiv_inr]
  have hstep : (SimpleGraph.cycleGraph n).Adj
      ⟨((t.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
      ⟨(1 + (t.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩ :=
    (cycleGraph_adj_step_iff (by omega)).mpr
      (Or.inl (by dsimp only; rw [Nat.mod_add_mod, add_comm 1]))
  split_ifs
  · exact (accordionGraph_adj_inr_inr _ _).mpr hstep
  · exact (accordionGraph_adj_inl_inl _ _).mpr hstep

private lemma spokeCycle_adj_diag_neg_two {n k₁ d : ℕ} (hn : 4 ≤ n) (hg1 : Nat.gcd n k₁ = 2)
    (hd_lt : d < n) (hd_even : 2 ∣ d) (hcongr : (((d / 2) * k₁ : ℕ) : ZMod n) = -2)
    (t : Fin n) :
    (accordionGraph n k₁).Adj (spokeCycleEquiv hn hg1 (.inl t))
      (spokeCycleEquiv hn hg1 (.inr ⟨(t.val + d) % n, Nat.mod_lt _ (by omega)⟩)) := by
  have hn_even : 2 ∣ n := hg1 ▸ Nat.gcd_dvd_left n k₁
  have hk1_even : 2 ∣ k₁ := hg1 ▸ Nat.gcd_dvd_right n k₁
  rw [spokeCycleEquiv_inl, spokeCycleEquiv_inr]
  dsimp only
  have hpar_eq : ((t.val + d) % n) % 2 = t.val % 2 := by
    obtain ⟨m, hm⟩ := id hn_even; obtain ⟨r, hr⟩ := id hd_even
    rw [Nat.mod_mod_of_dvd _ ⟨m, hm⟩, hr, Nat.add_mul_mod_self_left]
  have hhalf_zmod : (((((t.val + d) % n) / 2) * k₁ : ℕ) : ZMod n) =
      (((t.val / 2) * k₁ : ℕ) : ZMod n) - 2 := by
    obtain ⟨r, hr⟩ := id hd_even
    have hr_div : d / 2 = r := by rw [hr, Nat.mul_div_right _ zero_lt_two]
    by_cases hlt : t.val + d < n
    · rw [Nat.mod_eq_of_lt hlt, show (t.val + d) / 2 = t.val / 2 + r by omega,
        add_mul, Nat.cast_add, ← hr_div, hcongr]; ring
    · obtain ⟨m, hm⟩ := id hn_even
      have hsub_lt : t.val + d - n < n := by have := t.isLt; omega
      have hmod_sub : (t.val + d) % n = t.val + d - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
      have hdiv_eq : (t.val + d - n) / 2 + n / 2 = t.val / 2 + r := by omega
      have hmul_zero : (((n / 2) * k₁ : ℕ) : ZMod n) = 0 :=
        (ZMod.natCast_eq_zero_iff _ n).mpr
          (Nat.dvd_of_mod_eq_zero (half_mul_even_mod_zero hn_even hk1_even))
      have hsum_z : (((((t.val + d - n) / 2) * k₁ : ℕ) : ZMod n) +
          (((n / 2) * k₁ : ℕ) : ZMod n)) =
          (((t.val / 2) * k₁ : ℕ) : ZMod n) + (((d / 2) * k₁ : ℕ) : ZMod n) := by
        rw [← Nat.cast_add, ← add_mul, hdiv_eq, add_mul, Nat.cast_add, hr_div]
      rw [hmod_sub]; rw [hmul_zero, add_zero, hcongr] at hsum_z; linear_combination hsum_z
  have hcyc : (SimpleGraph.cycleGraph n).Adj
      ⟨((t.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
      ⟨(1 + (((t.val + d) % n) / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩ := by
    refine (cycleGraph_adj_zmod_iff (by omega)).mpr (Or.inr ?_)
    dsimp only; rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, hhalf_zmod]
    ring
  rw [hpar_eq]
  split_ifs
  · exact (accordionGraph_adj_inr_inr _ _).mpr hcyc
  · exact (accordionGraph_adj_inl_inl _ _).mpr hcyc

private def isoOfBijectiveAdjOfRegular {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hH : H.IsRegularOfDegree d) (e : V ≃ W)
    (hfwd : ∀ u v, G.Adj u v → H.Adj (e u) (e v)) : G ≃g H where
  toEquiv := e
  map_rel_iff' {u v} := by
    classical
    refine ⟨fun hadj ↦ ?_, hfwd u v⟩
    have hsub : (G.neighborFinset u).map e.toEmbedding ⊆ H.neighborFinset (e u) := fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
      exact (mem_neighborFinset H (e u) (e x)).mpr (hfwd u x ((mem_neighborFinset G u x).mp hx))
    have hcard : (H.neighborFinset (e u)).card ≤ ((G.neighborFinset u).map e.toEmbedding).card := by
      rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        hH (e u), hG u]
    have hmem : e v ∈ (G.neighborFinset u).map e.toEmbedding := by
      rw [Finset.eq_of_subset_of_card_le hsub hcard, mem_neighborFinset]; exact hadj
    obtain ⟨x, hx, hxv⟩ := Finset.mem_map.mp hmem
    exact e.injective hxv ▸ (mem_neighborFinset G u x).mp hx

private noncomputable def accordionIsoOfSpokeCycleNegTwo {n k₁ k₂ : ℕ}
    (hn : 4 ≤ n) (hk1 : 1 ≤ k₁) (hk1_le : k₁ ≤ n / 2)
    (hk2 : 1 ≤ k₂) (hk2_le : k₂ ≤ n / 2)
    (hg1 : Nat.gcd n k₁ = 2) (hk2_even : 2 ∣ k₂)
    (hcongr : (((k₂ / 2) * k₁ : ℕ) : ZMod n) = -2) :
    accordionGraph n k₂ ≃g accordionGraph n k₁ := by
  refine isoOfBijectiveAdjOfRegular
    (isRegularOfDegree_accordionGraph (by omega) hk2 hk2_le)
    (isRegularOfDegree_accordionGraph (by omega) hk1 hk1_le)
    (spokeCycleEquiv hn hg1) fun u v huv ↦ ?_
  have hcyc_step (c : ℕ) {i j : Fin n} (hij : (SimpleGraph.cycleGraph n).Adj i j) :
      (accordionGraph n k₁).Adj
        (if i.val % 2 = 0 then .inr ⟨(c + (i.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
          else .inl ⟨(c + (i.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩)
        (if j.val % 2 = 0 then .inr ⟨(c + (j.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
          else .inl ⟨(c + (j.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩) := by
    rcases (cycleGraph_adj_step_iff (by omega)).mp hij with h | h
    · rw [show j = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext h]
      exact spokeCycle_adj_step hn hg1 c i
    · rw [show i = ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext h]
      exact (spokeCycle_adj_step hn hg1 c j).symm
  rcases u with i | j <;> rcases v with i' | j'
  · rw [spokeCycleEquiv_inl, spokeCycleEquiv_inl]
    simpa using hcyc_step 0 ((accordionGraph_adj_inl_inl i i').mp huv)
  · rcases (accordionGraph_adj_inl_inr i j').mp huv with hj | hj
    · rw [show j' = i from Fin.ext hj]; exact spokeCycle_adj_vert hn hg1 i
    · rw [show j' = ⟨(i.val + k₂) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext hj]
      exact spokeCycle_adj_diag_neg_two hn hg1 (by omega) hk2_even hcongr i
  · rcases (accordionGraph_adj_inr_inl j i').mp huv with hj | hj
    · rw [show j = i' from Fin.ext hj]; exact (spokeCycle_adj_vert hn hg1 i').symm
    · rw [show j = ⟨(i'.val + k₂) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext hj]
      exact (spokeCycle_adj_diag_neg_two hn hg1 (by omega) hk2_even hcongr i').symm
  · rw [spokeCycleEquiv_inr, spokeCycleEquiv_inr]
    exact hcyc_step 1 ((accordionGraph_adj_inr_inr j j').mp huv)

private def accordionComplementEquiv {n : ℕ} (hn : 1 ≤ n) : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n :=
  let rev : Fin n ≃ Fin n :=
    { toFun := fun t ↦ ⟨(n - t.val) % n, Nat.mod_lt _ hn⟩
      invFun := fun t ↦ ⟨(n - t.val) % n, Nat.mod_lt _ hn⟩
      left_inv := fun t ↦ Fin.ext (by
        dsimp only
        by_cases ht : t.val = 0
        · simp [ht]
        · rw [Nat.mod_eq_of_lt (by omega : n - t.val < n),
            show n - (n - t.val) = t.val by omega, Nat.mod_eq_of_lt t.isLt])
      right_inv := fun t ↦ Fin.ext (by
        dsimp only
        by_cases ht : t.val = 0
        · simp [ht]
        · rw [Nat.mod_eq_of_lt (by omega : n - t.val < n),
            show n - (n - t.val) = t.val by omega, Nat.mod_eq_of_lt t.isLt]) }
  Equiv.sumCongr rev rev

@[simp]
private lemma accordionComplementEquiv_inl {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    accordionComplementEquiv hn (.inl i) = .inl ⟨(n - i.val) % n, Nat.mod_lt _ hn⟩ := rfl

@[simp]
private lemma accordionComplementEquiv_inr {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    accordionComplementEquiv hn (.inr j) = .inr ⟨(n - j.val) % n, Nat.mod_lt _ hn⟩ := rfl

/-! ### Main isomorphism theorem and uniqueness corollary -/

/-- Complete characterization of isomorphic accordion graphs (``):
for `1 ≤ k₁ < k₂ ≤ n / 2`, `accordionGraph n k₁` and `accordionGraph n k₂` are isomorphic if and
only if `Nat.gcd n k₁ = 2`, `Nat.gcd n k₂ = 2`, and `((k₁ * k₂ / 2 : ℕ) : ZMod n) = ±2`. -/
theorem accordionGraph_iso_iff {n k₁ k₂ : ℕ}
    (hk1 : 1 ≤ k₁) (hk12 : k₁ < k₂) (hk2 : k₂ ≤ n / 2) :
    Nonempty (accordionGraph n k₁ ≃g accordionGraph n k₂) ↔
      (Nat.gcd n k₁ = 2 ∧ Nat.gcd n k₂ = 2) ∧
        (((k₁ * k₂ / 2 : ℕ) : ZMod n) = 2 ∨ ((k₁ * k₂ / 2 : ℕ) : ZMod n) = -2) := by
  have hn4 : 4 ≤ n := by omega
  have hk1_le : k₁ ≤ n / 2 := le_of_lt (lt_of_lt_of_le hk12 hk2)
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨⟨hg1, hg2⟩, hcongr⟩ ↦ ?_⟩
  · have hk1_ne1 : k₁ ≠ 1 := by
      intro h1; subst h1
      have hcf2 : (accordionGraph n k₂).CliqueFree 3 :=
        (cliqueFree_three_accordionGraph_iff (by omega) (by omega) hk2).mpr (by omega)
      have hcf1 : (accordionGraph n 1).CliqueFree 3 :=
        hcf2.comap ⟨φ.toCopy⟩
      exact (cliqueFree_three_accordionGraph_iff (by omega) le_rfl (by omega)).mp hcf1 rfl
    have hn6 : 6 ≤ n := by omega
    let u0 : Fin n ⊕ Fin n := .inl ⟨0, by omega⟩
    have hc4_vert := c4AtVert_map φ u0
    have hk1_ne2 : k₁ ≠ 2 := by
      intro h2; subst h2
      rw [c4AtVert_accordionGraph_two (by omega)] at hc4_vert
      by_cases h2k2 : 2 * k₂ = n
      · rw [c4AtVert_accordionGraph_half hn6 h2k2] at hc4_vert; omega
      · have hc8 := c4AtVert_accordionGraph_eq_eight (n := n) (k := k₂) (by omega) (by omega)
          (by omega) (by omega) (φ u0)
        omega
    have hn8 : 8 ≤ n := by omega
    have h2k1_lt : 2 * k₁ < n := by omega
    have h2k2_lt : 2 * k₂ < n := by
      by_contra hge
      have heq : 2 * k₂ = n := by omega
      rw [c4AtVert_accordionGraph_eq_eight (by omega) hk1 h2k1_lt hk1_ne2,
        c4AtVert_accordionGraph_half hn6 heq] at hc4_vert
      omega
    have hAlt1 := hasAlternatingSquares_accordionGraph (by omega) hk1 hk1_le
    have hAlt2 := hasAlternatingSquares_accordionGraph (by omega) (by omega) hk2
    have hc4_1 := fun u v (h : (accordionGraph n k₁).Adj u v) ↦
      c4OnEdge_accordionGraph_eq_two (by omega) hk1 h2k1_lt hk1_ne2 h
    have hc4_2 := fun u v (h : (accordionGraph n k₂).Adj u v) ↦
      c4OnEdge_accordionGraph_eq_two (by omega) (by omega) h2k2_lt (by omega) h
    rcases iso_maps_factors_of_alternating_squares (connected_accordionGraph (by omega))
        hAlt1 hAlt2 hc4_1 hc4_2 φ with ⟨hCyc, hSpk⟩ | ⟨hCS, hSC⟩
    · exact (not_preserve_factors_of_lt hn4 hk1 hk12 hk2 φ hCyc hSpk).elim
    · exact necessity_of_swap_factors hn8 (by omega) hk12 h2k2_lt φ hCS hSC
  · have hn_even : 2 ∣ n := hg1 ▸ Nat.gcd_dvd_left n k₁
    have hk1_even : 2 ∣ k₁ := hg1 ▸ Nat.gcd_dvd_right n k₁
    have hk2_even : 2 ∣ k₂ := hg2 ▸ Nat.gcd_dvd_right n k₂
    have hprod_eq : (k₂ / 2) * k₁ = k₁ * k₂ / 2 := by
      obtain ⟨m, rfl⟩ := id hk2_even
      rw [Nat.mul_div_right _ zero_lt_two, show k₁ * (2 * m) = (m * k₁) * 2 by ring,
        Nat.mul_div_cancel _ zero_lt_two]
    rcases hcongr with hpos | hneg
    · let d := n - k₂
      have hd_even : 2 ∣ d := by
        obtain ⟨m₁, hm₁⟩ := id hn_even; obtain ⟨m₂, hm₂⟩ := id hk2_even
        exact ⟨m₁ - m₂, by dsimp only [d]; omega⟩
      have hd_congr : (((d / 2) * k₁ : ℕ) : ZMod n) = -2 := by
        have hdiv_sum : d / 2 + k₂ / 2 = n / 2 := by
          obtain ⟨m₁, hm₁⟩ := id hn_even; obtain ⟨m₂, hm₂⟩ := id hk2_even
          dsimp only [d]; omega
        have hn_half_zero : (((n / 2) * k₁ : ℕ) : ZMod n) = 0 :=
          (ZMod.natCast_eq_zero_iff _ n).mpr
            (Nat.dvd_of_mod_eq_zero (half_mul_even_mod_zero hn_even hk1_even))
        have hsum_z : (((d / 2) * k₁ : ℕ) : ZMod n) + (((k₂ / 2) * k₁ : ℕ) : ZMod n) = 0 := by
          rw [← Nat.cast_add, ← add_mul, hdiv_sum, hn_half_zero]
        rw [hprod_eq, hpos] at hsum_z
        linear_combination hsum_z
      let eB := (accordionComplementEquiv (by omega : 1 ≤ n)).trans (spokeCycleEquiv hn4 hg1)
      refine ⟨(isoOfBijectiveAdjOfRegular
        (isRegularOfDegree_accordionGraph (by omega) (by omega) hk2)
        (isRegularOfDegree_accordionGraph (by omega) hk1 hk1_le) eB fun u v huv ↦ ?_).symm⟩
      have hrev_cyc {i j : Fin n} (hij : (SimpleGraph.cycleGraph n).Adj i j) :
          (SimpleGraph.cycleGraph n).Adj ⟨(n - i.val) % n, Nat.mod_lt _ (by omega)⟩
            ⟨(n - j.val) % n, Nat.mod_lt _ (by omega)⟩ := by
        simpa using (accordionSwapIso n 0).map_rel_iff.mpr
          ((accordionGraph_adj_inr_inr i j).mpr hij)
      have hcyc_step (c : ℕ) {i j : Fin n} (hij : (SimpleGraph.cycleGraph n).Adj i j) :
          (accordionGraph n k₁).Adj
            (if i.val % 2 = 0 then .inr ⟨(c + (i.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
              else .inl ⟨(c + (i.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩)
            (if j.val % 2 = 0 then .inr ⟨(c + (j.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩
              else .inl ⟨(c + (j.val / 2) * k₁) % n, Nat.mod_lt _ (by omega)⟩) := by
        rcases (cycleGraph_adj_step_iff (by omega)).mp hij with h | h
        · rw [show j = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext h]
          exact spokeCycle_adj_step hn4 hg1 c i
        · rw [show i = ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext h]
          exact (spokeCycle_adj_step hn4 hg1 c j).symm
      have hdiag_rev (i : Fin n) :
          (n - (i.val + k₂) % n) % n = ((n - i.val) % n + d) % n := by
        have hlt1 := Nat.mod_lt (n - (i.val + k₂) % n) (by omega : 0 < n)
        have hlt2 := Nat.mod_lt ((n - i.val) % n + d) (by omega : 0 < n)
        rw [← ZMod.val_natCast_of_lt hlt1, ← ZMod.val_natCast_of_lt hlt2]
        congr 1
        dsimp only [d]
        rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod,
          Nat.cast_sub (le_of_lt (Nat.mod_lt _ (by omega))),
          Nat.cast_sub (le_of_lt i.isLt), Nat.cast_sub (by omega : k₂ ≤ n),
          ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_self]
        ring
      rcases u with i | j <;> rcases v with i' | j' <;>
        simp only [eB, Equiv.trans_apply, accordionComplementEquiv_inl,
          accordionComplementEquiv_inr]
      · rw [spokeCycleEquiv_inl, spokeCycleEquiv_inl]
        simpa using hcyc_step 0 (hrev_cyc ((accordionGraph_adj_inl_inl i i').mp huv))
      · rcases (accordionGraph_adj_inl_inr i j').mp huv with hj | hj
        · rw [show j' = i from Fin.ext hj]; exact spokeCycle_adj_vert hn4 hg1 _
        · have hj_eq : (⟨(n - j'.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
              ⟨(((n - i.val) % n) + d) % n, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only; rw [hj, hdiag_rev i])
          rw [hj_eq]
          exact spokeCycle_adj_diag_neg_two hn4 hg1 (by dsimp [d]; omega) hd_even hd_congr _
      · rcases (accordionGraph_adj_inr_inl j i').mp huv with hj | hj
        · rw [show j = i' from Fin.ext hj]; exact (spokeCycle_adj_vert hn4 hg1 _).symm
        · have hj_eq : (⟨(n - j.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
              ⟨(((n - i'.val) % n) + d) % n, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only; rw [hj, hdiag_rev i'])
          rw [hj_eq]
          exact (spokeCycle_adj_diag_neg_two hn4 hg1 (by dsimp [d]; omega) hd_even hd_congr
            ⟨(n - i'.val) % n, Nat.mod_lt _ (by omega)⟩).symm
      · rw [spokeCycleEquiv_inr, spokeCycleEquiv_inr]
        exact hcyc_step 1 (hrev_cyc ((accordionGraph_adj_inr_inr j j').mp huv))
    · exact ⟨(accordionIsoOfSpokeCycleNegTwo hn4 hk1 hk1_le (by omega) hk2 hg1 hk2_even
        (by rwa [hprod_eq])).symm⟩

private lemma accordionGraph_iso_cond_of_ne {n k₁ k₂ : ℕ}
    (hk1 : 1 ≤ k₁) (hk1_le : k₁ ≤ n / 2) (hk2 : 1 ≤ k₂) (hk2_le : k₂ ≤ n / 2)
    (hne : k₁ ≠ k₂) (hiso : Nonempty (accordionGraph n k₁ ≃g accordionGraph n k₂)) :
    (Nat.gcd n k₁ = 2 ∧ Nat.gcd n k₂ = 2) ∧
      (((k₁ * k₂ / 2 : ℕ) : ZMod n) = 2 ∨ ((k₁ * k₂ / 2 : ℕ) : ZMod n) = -2) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (accordionGraph_iso_iff hk1 hlt hk2_le).mp hiso
  · obtain ⟨e⟩ := hiso
    obtain ⟨⟨hg2, hg1⟩, hc⟩ := (accordionGraph_iso_iff hk2 hgt hk1_le).mp ⟨e.symm⟩
    rw [mul_comm k₂ k₁] at hc
    exact ⟨⟨hg1, hg2⟩, hc⟩

/-- Uniqueness of an isomorphic accordion partner parameter (Section 2.1 corollary): for
`1 ≤ k₁, k₂, k₃ ≤ n / 2` with `k₁ ≠ k₂` and `k₁ ≠ k₃`, if `accordionGraph n k₁` is isomorphic to
both `accordionGraph n k₂` and `accordionGraph n k₃`, then `k₂ = k₃`. -/
theorem accordionGraph_iso_unique_right {n k₁ k₂ k₃ : ℕ}
    (hk1 : 1 ≤ k₁) (hk1_le : k₁ ≤ n / 2)
    (hk2 : 1 ≤ k₂) (hk2_le : k₂ ≤ n / 2)
    (hk3 : 1 ≤ k₃) (hk3_le : k₃ ≤ n / 2)
    (hne12 : k₁ ≠ k₂) (hne13 : k₁ ≠ k₃)
    (hiso12 : Nonempty (accordionGraph n k₁ ≃g accordionGraph n k₂))
    (hiso13 : Nonempty (accordionGraph n k₁ ≃g accordionGraph n k₃)) :
    k₂ = k₃ := by
  obtain ⟨⟨hg1, hg2⟩, hc12⟩ := accordionGraph_iso_cond_of_ne hk1 hk1_le hk2 hk2_le hne12 hiso12
  obtain ⟨⟨_, hg3⟩, hc13⟩ := accordionGraph_iso_cond_of_ne hk1 hk1_le hk3 hk3_le hne13 hiso13
  by_contra hne23
  have hn_even : 2 ∣ n := hg1 ▸ Nat.gcd_dvd_left n k₁
  have hk1_even : 2 ∣ k₁ := hg1 ▸ Nat.gcd_dvd_right n k₁
  have hk2_even : 2 ∣ k₂ := hg2 ▸ Nat.gcd_dvd_right n k₂
  have hk3_even : 2 ∣ k₃ := hg3 ▸ Nat.gcd_dvd_right n k₃
  have hcop : Nat.Coprime (n / 2) (k₁ / 2) := by
    simpa only [hg1] using
      Nat.coprime_div_gcd_div_gcd (m := n) (n := k₁) (Nat.gcd_pos_of_pos_right n hk1)
  have hno_small_mult {d : ℕ} (hd_pos : 0 < d) (hd_lt : d < n / 2)
      (hz : ((k₁ * d : ℕ) : ZMod n) = 0) : False := by
    have hdvd : n ∣ k₁ * d := (ZMod.natCast_eq_zero_iff _ n).mp hz
    have hdvd2 : 2 * (n / 2) ∣ 2 * ((k₁ / 2) * d) := by
      rwa [Nat.mul_div_cancel' hn_even, ← mul_assoc, Nat.mul_div_cancel' hk1_even]
    have hdvd_half : n / 2 ∣ (k₁ / 2) * d := (Nat.mul_dvd_mul_iff_left zero_lt_two).mp hdvd2
    exact absurd (Nat.le_of_dvd hd_pos (hcop.dvd_of_dvd_mul_left hdvd_half)) (by omega)
  obtain ⟨m₂, rfl⟩ := hk2_even
  obtain ⟨m₃, rfl⟩ := hk3_even
  have hm12 : k₁ * (2 * m₂) / 2 = k₁ * m₂ := by
    rw [show k₁ * (2 * m₂) = (k₁ * m₂) * 2 by ring, Nat.mul_div_cancel _ zero_lt_two]
  have hm13 : k₁ * (2 * m₃) / 2 = k₁ * m₃ := by
    rw [show k₁ * (2 * m₃) = (k₁ * m₃) * 2 by ring, Nat.mul_div_cancel _ zero_lt_two]
  rw [hm12] at hc12; rw [hm13] at hc13
  have hm_ne : m₂ ≠ m₃ := fun h ↦ hne23 (by rw [h])
  have hdiff_zero (hz_eq : ((k₁ * m₂ : ℕ) : ZMod n) = ((k₁ * m₃ : ℕ) : ZMod n)) : False := by
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · refine hno_small_mult (d := m₃ - m₂) (by omega) (by omega) ?_
      rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left k₁ (le_of_lt hlt)), hz_eq, sub_self]
    · refine hno_small_mult (d := m₂ - m₃) (by omega) (by omega) ?_
      rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left k₁ (le_of_lt hgt)), hz_eq, sub_self]
  have hsum_zero (hz_sum : ((k₁ * m₂ : ℕ) : ZMod n) + ((k₁ * m₃ : ℕ) : ZMod n) = 0) : False := by
    refine hno_small_mult (d := m₂ + m₃) (by omega) (by omega) ?_
    rw [mul_add, Nat.cast_add, hz_sum]
  rcases hc12 with h12 | h12 <;> rcases hc13 with h13 | h13
  · exact hdiff_zero (h12.trans h13.symm)
  · exact hsum_zero (by rw [h12, h13]; ring)
  · exact hsum_zero (by rw [h12, h13]; ring)
  · exact hdiff_zero (h12.trans h13.symm)

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- Non-vacuity witness for `` in the `-2` congruence branch:
$A[14, 4] \simeq A[14, 6]$ ($\gcd(14, 4) = \gcd(14, 6) = 2$ and $4 \cdot 6 / 2 = 12 \equiv -2
\pmod{14}$). -/
theorem accordionGraph_fourteen_four_iso_six :
    Nonempty (accordionGraph 14 4 ≃g accordionGraph 14 6) :=
  (accordionGraph_iso_iff (n := 14) (k₁ := 4) (k₂ := 6) (by omega) (by omega) (by omega)).mpr
    ⟨⟨by decide, by decide⟩, Or.inr (by decide)⟩

/-- Non-vacuity witness for `` in the `+2` congruence branch:
$A[22, 6] \simeq A[22, 8]$ ($\gcd(22, 6) = \gcd(22, 8) = 2$ and $6 \cdot 8 / 2 = 24 \equiv 2
\pmod{22}$). -/
theorem accordionGraph_twentytwo_six_iso_eight :
    Nonempty (accordionGraph 22 6 ≃g accordionGraph 22 8) :=
  (accordionGraph_iso_iff (n := 22) (k₁ := 6) (k₂ := 8) (by omega) (by omega) (by omega)).mpr
    ⟨⟨by decide, by decide⟩, Or.inl (by decide)⟩

end Papers.arxiv_2111_05725
