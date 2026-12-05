module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import TauCeti.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Non-Hamiltonian Families and Stanley's Spectral Bound

This module formalizes the extremal non-Hamiltonian graphs $M_k(n) = K_k \vee (K_{n - 2k} \cup
\overline{K_k})$ and $L_k(n) = K_1 \vee (K_{n - k - 1} \cup K_k)$, their edge-deletion families
$\mathcal{M}_1(n, k)$ and $\mathcal{L}_1(n, k)$ from Section 1 of `arXiv:2109.07656v1`, and
Stanley's spectral edge bound $\lambda(G)(\lambda(G) + 1) \le 2 |E(G)|$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph Finset

/-! ### Extremal non-Hamiltonian graph $M_k(n)$ -/

section GraphMk

/-- Canonical vertex type `Fin k ⊕ (Fin (n - 2 * k) ⊕ Fin k)` for the extremal non-Hamiltonian
graph $M_k(n) = K_k \vee (K_{n - 2k} \cup \overline{K_k})$. -/
abbrev ExtVertMk (k n : ℕ) : Type := Fin k ⊕ (Fin (n - 2 * k) ⊕ Fin k)

/-- Total vertex cardinality of `ExtVertMk k n` is `n` whenever `2 * k ≤ n`. -/
theorem card_extVertMk {k n : ℕ} (h : 2 * k ≤ n) : Fintype.card (ExtVertMk k n) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- The extremal non-Hamiltonian graph $M_k(n) = K_k \vee (K_{n - 2k} \cup \overline{K_k})$ on
`ExtVertMk k n`. -/
def graphMk (k n : ℕ) : SimpleGraph (ExtVertMk k n) :=
  (⊤ : SimpleGraph (Fin k)).join
    ((⊤ : SimpleGraph (Fin (n - 2 * k))) ⊕g (⊥ : SimpleGraph (Fin k)))

/-- Definitional expansion of `graphMk`. -/
theorem graphMk_def (k n : ℕ) :
    graphMk k n = (⊤ : SimpleGraph (Fin k)).join
      ((⊤ : SimpleGraph (Fin (n - 2 * k))) ⊕g (⊥ : SimpleGraph (Fin k))) := (rfl)

/-- Decidable adjacency on `graphMk k n`. -/
instance instDecidableRelGraphMkAdj (k n : ℕ) : DecidableRel (graphMk k n).Adj :=
  graphMk_def k n ▸ inferInstance

/-- Two vertices in the dominating $K_k$ part of `graphMk k n` are adjacent iff distinct. -/
@[simp] theorem graphMk_adj_inl {k n : ℕ} {u v : Fin k} :
    (graphMk k n).Adj (.inl u) (.inl v) ↔ u ≠ v := by simp [graphMk_def]

/-- Every vertex in the dominating $K_k$ part of `graphMk k n` is adjacent to the right summand. -/
@[simp] theorem graphMk_adj_inl_inr {k n : ℕ} (u : Fin k) (v : Fin (n - 2 * k) ⊕ Fin k) :
    (graphMk k n).Adj (.inl u) (.inr v) := by simp [graphMk_def]

/-- Every vertex in the right summand of `graphMk k n` is adjacent to the dominating $K_k$ part. -/
@[simp] theorem graphMk_adj_inr_inl {k n : ℕ} (v : Fin (n - 2 * k) ⊕ Fin k) (u : Fin k) :
    (graphMk k n).Adj (.inr v) (.inl u) := by simp [graphMk_def]

/-- Two vertices in the $K_{n - 2k}$ clique part of `graphMk k n` are adjacent iff distinct. -/
@[simp] theorem graphMk_adj_inr_inl_inr_inl {k n : ℕ} {u v : Fin (n - 2 * k)} :
    (graphMk k n).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ u ≠ v := by simp [graphMk_def]

/-- No two vertices in the independent $\overline{K_k}$ part of `graphMk k n` are adjacent. -/
@[simp] theorem not_graphMk_adj_inr_inr_inr_inr {k n : ℕ} (u v : Fin k) :
    ¬ (graphMk k n).Adj (.inr (.inr u)) (.inr (.inr v)) := by simp [graphMk_def]

/-- No vertex in $K_{n - 2k}$ is adjacent in `graphMk k n` to any vertex in $\overline{K_k}$. -/
@[simp] theorem not_graphMk_adj_inr_inl_inr_inr {k n : ℕ} (u : Fin (n - 2 * k)) (v : Fin k) :
    ¬ (graphMk k n).Adj (.inr (.inl u)) (.inr (.inr v)) := by simp [graphMk_def]

/-- No vertex in $\overline{K_k}$ is adjacent in `graphMk k n` to any vertex in $K_{n - 2k}$. -/
@[simp] theorem not_graphMk_adj_inr_inr_inr_inl {k n : ℕ} (u : Fin k) (v : Fin (n - 2 * k)) :
    ¬ (graphMk k n).Adj (.inr (.inr u)) (.inr (.inl v)) := by simp [graphMk_def]

/-- Every vertex `.inl u` in `graphMk k n` has degree `n - 1` when `2 * k ≤ n`. -/
theorem degree_graphMk_inl {k n : ℕ} (h : 2 * k ≤ n) (u : Fin k) :
    (graphMk k n).degree (.inl u) = n - 1 := by
  have hnb : (graphMk k n).neighborFinset (.inl u) =
      (Finset.univ.erase u).disjSum Finset.univ := by ext (w | w) <;> simp [ne_comm]
  rw [← card_neighborFinset_eq_degree, hnb]
  simp only [card_disjSum, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_sum,
    Fintype.card_fin]
  have := Fin.pos u; omega

/-- Every vertex `.inr (.inl u)` in `graphMk k n` has degree `n - k - 1`. -/
theorem degree_graphMk_inr_inl {k n : ℕ} (u : Fin (n - 2 * k)) :
    (graphMk k n).degree (.inr (.inl u)) = n - k - 1 := by
  have hnb : (graphMk k n).neighborFinset (.inr (.inl u)) =
      Finset.univ.disjSum ((Finset.univ.erase u).disjSum (∅ : Finset (Fin k))) := by
    ext (w | w | w) <;> simp [ne_comm]
  rw [← card_neighborFinset_eq_degree, hnb]
  simp only [card_disjSum, card_erase_of_mem (mem_univ u), card_univ, card_empty,
    Fintype.card_fin]
  have := Fin.pos u; omega

/-- Every vertex `.inr (.inr u)` in `graphMk k n` has degree `k`. -/
@[simp] theorem degree_graphMk_inr_inr {k n : ℕ} (u : Fin k) :
    (graphMk k n).degree (.inr (.inr u)) = k := by
  have hnb : (graphMk k n).neighborFinset (.inr (.inr u)) =
      Finset.univ.disjSum ((∅ : Finset (Fin (n - 2 * k))).disjSum (∅ : Finset (Fin k))) := by
    ext (w | w | w) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb]; simp

/-- Twice the number of edges of `graphMk k n` equals `(n - k) * (n - k - 1) + 2 * k ^ 2` when
`2 * k ≤ n`. -/
theorem two_mul_card_edgeFinset_graphMk {k n : ℕ} (h : 2 * k ≤ n) :
    2 * (graphMk k n).edgeFinset.card = (n - k) * (n - k - 1) + 2 * k ^ 2 := by
  rw [← sum_degrees_eq_twice_card_edges]
  simp only [Fintype.sum_sum_type]
  have h1 : ∑ x : Fin k, (graphMk k n).degree (.inl x) = k * (n - 1) := by
    rw [sum_congr rfl fun x _ ↦ degree_graphMk_inl h x, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have h2 : ∑ x : Fin (n - 2 * k), (graphMk k n).degree (.inr (.inl x)) =
      (n - 2 * k) * (n - k - 1) := by
    rw [sum_congr rfl fun x _ ↦ degree_graphMk_inr_inl x, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have h3 : ∑ x : Fin k, (graphMk k n).degree (.inr (.inr x)) = k * k := by simp [sum_const]
  rw [h1, h2, h3]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · zify [h, (by omega : k ≤ n), (by omega : 1 ≤ n), (by omega : 1 ≤ n - k)]; ring

/-- For `1 ≤ k` and `2 * k + 1 ≤ n`, the graph `graphMk k n` is not Hamiltonian. -/
theorem not_isHamiltonian_graphMk {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ¬ (graphMk k n).IsHamiltonian := by
  let S : Finset (ExtVertMk k n) :=
    Finset.univ.map ⟨fun u ↦ .inr (.inr u), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  let T : Finset (ExtVertMk k n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hcard : 3 ≤ Fintype.card (ExtVertMk k n) := by rw [card_extVertMk (by omega)]; omega
  have hS : S.Nonempty := ⟨.inr (.inr ⟨0, hk⟩), mem_map.mpr ⟨⟨0, hk⟩, mem_univ _, rfl⟩⟩
  have hN : ∀ u ∈ S, ∀ v : ExtVertMk k n, (graphMk k n).Adj u v → v ∈ T := by
    intro u hu v huv
    obtain ⟨u₀, -, rfl⟩ := mem_map.mp hu
    rcases v with w | w | w
    · exact mem_map.mpr ⟨w, mem_univ _, rfl⟩
    · exact (not_graphMk_adj_inr_inr_inr_inl u₀ w huv).elim
    · exact (not_graphMk_adj_inr_inr_inr_inr u₀ w huv).elim
  let z : ExtVertMk k n := .inr (.inl ⟨0, by omega⟩)
  have hzS : z ∉ S := fun hz ↦ by obtain ⟨_, -, h⟩ := mem_map.mp hz; dsimp [z] at h; nomatch h
  have hzT : z ∉ T := fun hz ↦ by obtain ⟨_, -, h⟩ := mem_map.mp hz; dsimp [z] at h; nomatch h
  exact not_isHamiltonian_of_neighbor_subset hcard hS hN (.inr ⟨by simp [S, T], z, hzS, hzT⟩)

end GraphMk

/-! ### Extremal non-Hamiltonian graph $L_k(n)$ -/

section GraphLk

/-- Canonical vertex type `Fin 1 ⊕ (Fin (n - k - 1) ⊕ Fin k)` for the extremal non-Hamiltonian
graph $L_k(n) = K_1 \vee (K_{n - k - 1} \cup K_k)$. -/
abbrev ExtVertLk (k n : ℕ) : Type := Fin 1 ⊕ (Fin (n - k - 1) ⊕ Fin k)

/-- Total vertex cardinality of `ExtVertLk k n` is `n` whenever `k + 1 ≤ n`. -/
theorem card_extVertLk {k n : ℕ} (h : k + 1 ≤ n) : Fintype.card (ExtVertLk k n) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- The extremal non-Hamiltonian graph $L_k(n) = K_1 \vee (K_{n - k - 1} \cup K_k)$ on
`ExtVertLk k n`. -/
def graphLk (k n : ℕ) : SimpleGraph (ExtVertLk k n) :=
  (⊤ : SimpleGraph (Fin 1)).join
    ((⊤ : SimpleGraph (Fin (n - k - 1))) ⊕g (⊤ : SimpleGraph (Fin k)))

/-- Definitional expansion of `graphLk`. -/
theorem graphLk_def (k n : ℕ) :
    graphLk k n = (⊤ : SimpleGraph (Fin 1)).join
      ((⊤ : SimpleGraph (Fin (n - k - 1))) ⊕g (⊤ : SimpleGraph (Fin k))) := (rfl)

/-- Decidable adjacency on `graphLk k n`. -/
instance instDecidableRelGraphLkAdj (k n : ℕ) : DecidableRel (graphLk k n).Adj :=
  graphLk_def k n ▸ inferInstance

/-- No two vertices in the singleton $K_1$ part of `graphLk k n` are adjacent. -/
@[simp] theorem not_graphLk_adj_inl {k n : ℕ} (u v : Fin 1) :
    ¬ (graphLk k n).Adj (.inl u) (.inl v) := by simp [graphLk_def, Subsingleton.elim u v]

/-- The dominating vertex `.inl u` in `graphLk k n` is adjacent to the right summand. -/
@[simp] theorem graphLk_adj_inl_inr {k n : ℕ} (u : Fin 1) (v : Fin (n - k - 1) ⊕ Fin k) :
    (graphLk k n).Adj (.inl u) (.inr v) := by simp [graphLk_def]

/-- Every vertex in the right summand of `graphLk k n` is adjacent to `.inl u`. -/
@[simp] theorem graphLk_adj_inr_inl {k n : ℕ} (v : Fin (n - k - 1) ⊕ Fin k) (u : Fin 1) :
    (graphLk k n).Adj (.inr v) (.inl u) := by simp [graphLk_def]

/-- Two vertices in the $K_{n - k - 1}$ clique part of `graphLk k n` are adjacent iff distinct. -/
@[simp] theorem graphLk_adj_inr_inl_inr_inl {k n : ℕ} {u v : Fin (n - k - 1)} :
    (graphLk k n).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ u ≠ v := by simp [graphLk_def]

/-- Two vertices in the $K_k$ clique part of `graphLk k n` are adjacent iff distinct. -/
@[simp] theorem graphLk_adj_inr_inr_inr_inr {k n : ℕ} {u v : Fin k} :
    (graphLk k n).Adj (.inr (.inr u)) (.inr (.inr v)) ↔ u ≠ v := by simp [graphLk_def]

/-- No vertex in $K_{n - k - 1}$ is adjacent in `graphLk k n` to any vertex in $K_k$. -/
@[simp] theorem not_graphLk_adj_inr_inl_inr_inr {k n : ℕ} (u : Fin (n - k - 1)) (v : Fin k) :
    ¬ (graphLk k n).Adj (.inr (.inl u)) (.inr (.inr v)) := by simp [graphLk_def]

/-- No vertex in $K_k$ is adjacent in `graphLk k n` to any vertex in $K_{n - k - 1}$. -/
@[simp] theorem not_graphLk_adj_inr_inr_inr_inl {k n : ℕ} (u : Fin k) (v : Fin (n - k - 1)) :
    ¬ (graphLk k n).Adj (.inr (.inr u)) (.inr (.inl v)) := by simp [graphLk_def]

/-- The dominating vertex `.inl u` in `graphLk k n` has degree `n - 1` when `k + 1 ≤ n`. -/
theorem degree_graphLk_inl {k n : ℕ} (h : k + 1 ≤ n) (u : Fin 1) :
    (graphLk k n).degree (.inl u) = n - 1 := by
  have hnb : (graphLk k n).neighborFinset (.inl u) =
      (∅ : Finset (Fin 1)).disjSum Finset.univ := by ext (w | w) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb]
  simp only [card_disjSum, card_empty, card_univ, Fintype.card_sum, Fintype.card_fin]; omega

/-- Every vertex `.inr (.inl u)` in `graphLk k n` has degree `n - k - 1`. -/
theorem degree_graphLk_inr_inl {k n : ℕ} (u : Fin (n - k - 1)) :
    (graphLk k n).degree (.inr (.inl u)) = n - k - 1 := by
  have hnb : (graphLk k n).neighborFinset (.inr (.inl u)) =
      Finset.univ.disjSum ((Finset.univ.erase u).disjSum (∅ : Finset (Fin k))) := by
    ext (w | w | w)
    · simp [Subsingleton.elim w 0]
    · simp [ne_comm]
    · simp
  rw [← card_neighborFinset_eq_degree, hnb]
  simp only [card_disjSum, card_erase_of_mem (mem_univ u), card_univ, card_empty,
    Fintype.card_fin]
  have := Fin.pos u; omega

/-- Every vertex `.inr (.inr u)` in `graphLk k n` has degree `k`. -/
@[simp] theorem degree_graphLk_inr_inr {k n : ℕ} (u : Fin k) :
    (graphLk k n).degree (.inr (.inr u)) = k := by
  have hnb : (graphLk k n).neighborFinset (.inr (.inr u)) =
      Finset.univ.disjSum ((∅ : Finset (Fin (n - k - 1))).disjSum (Finset.univ.erase u)) := by
    ext (w | w | w)
    · simp [Subsingleton.elim w 0]
    · simp
    · simp [ne_comm]
  rw [← card_neighborFinset_eq_degree, hnb]
  simp only [card_disjSum, card_erase_of_mem (mem_univ u), card_univ, card_empty,
    Fintype.card_fin]
  have := Fin.pos u; omega

/-- Twice the number of edges of `graphLk k n` equals `(n - k) * (n - k - 1) + k * (k + 1)` when
`k + 1 ≤ n`. -/
theorem two_mul_card_edgeFinset_graphLk {k n : ℕ} (h : k + 1 ≤ n) :
    2 * (graphLk k n).edgeFinset.card = (n - k) * (n - k - 1) + k * (k + 1) := by
  rw [← sum_degrees_eq_twice_card_edges]
  simp only [Fintype.sum_sum_type]
  have h1 : ∑ x : Fin 1, (graphLk k n).degree (.inl x) = n - 1 := by
    rw [sum_congr rfl fun x _ ↦ degree_graphLk_inl h x, sum_const, card_univ, Fintype.card_fin,
      one_smul]
  have h2 : ∑ x : Fin (n - k - 1), (graphLk k n).degree (.inr (.inl x)) =
      (n - k - 1) * (n - k - 1) := by
    rw [sum_congr rfl fun x _ ↦ degree_graphLk_inr_inl x, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have h3 : ∑ x : Fin k, (graphLk k n).degree (.inr (.inr x)) = k * k := by simp [sum_const]
  rw [h1, h2, h3]
  zify [h, (by omega : k ≤ n), (by omega : 1 ≤ n), (by omega : 1 ≤ n - k)]; ring

private lemma graphLk_walk_same_side {k n : ℕ} {a b : ExtVertLk k n}
    (w : (graphLk k n).Walk a b) (hw : ∀ u : Fin 1, .inl u ∉ w.support) :
    ∀ z ∈ w.support, (∃ x, z = .inr (.inl x)) ↔ (∃ x, a = .inr (.inl x)) := by
  induction w with
  | nil => simp
  | @cons a b₀ c hadj w' ih =>
    have ha : ∀ u : Fin 1, a ≠ .inl u := fun u h ↦ hw u (h ▸ Walk.start_mem_support _)
    have hw' : ∀ u : Fin 1, .inl u ∉ w'.support := fun u h ↦ hw u (List.mem_cons_of_mem _ h)
    have hb₀ : ∀ u : Fin 1, b₀ ≠ .inl u := fun u h ↦ hw' u (h ▸ Walk.start_mem_support _)
    have hstep : (∃ x, b₀ = .inr (.inl x)) ↔ (∃ x, a = .inr (.inl x)) := by
      rcases a with u | u | u
      · exact (ha u rfl).elim
      · rcases b₀ with v | v | v
        · exact (hb₀ v rfl).elim
        · simp
        · exact (not_graphLk_adj_inr_inl_inr_inr u v hadj).elim
      · rcases b₀ with v | v | v
        · exact (hb₀ v rfl).elim
        · exact (not_graphLk_adj_inr_inr_inr_inl u v hadj).elim
        · simp
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exact (ih hw' z hz').trans hstep

/-- For `1 ≤ k` and `k + 2 ≤ n`, the graph `graphLk k n` is not Hamiltonian. -/
theorem not_isHamiltonian_graphLk {k n : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n) :
    ¬ (graphLk k n).IsHamiltonian := by
  intro hH
  have hcard : Fintype.card (ExtVertLk k n) = n := card_extVertLk (by omega)
  have : Nontrivial (ExtVertLk k n) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let v₀ : ExtVertLk k n := Sum.inl 0
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle v₀
  have hlen_c : c.length = n := by rw [hc.length_eq, hcard]
  have hnot_nil_tail : ¬ c.tail.Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.length_tail, hlen_c]; omega
  let q := c.tail.dropLast
  have htail_supp : c.tail.support = q.support ++ [v₀] := by
    simpa [q, List.concat_eq_append] using (c.tail.support_dropLast_concat hnot_nil_tail).symm
  have hnd_tail : (q.support ++ [v₀]).Nodup := htail_supp ▸ hc.isCycle.isPath_tail.support_nodup
  have hno_inl : ∀ u : Fin 1, .inl u ∉ q.support := by
    intro u hmem
    have heq : (Sum.inl u : ExtVertLk k n) = v₀ := congrArg Sum.inl (Subsingleton.elim u 0)
    rw [heq] at hmem
    exact (List.nodup_append.mp hnd_tail).2.2 _ hmem _ (List.mem_singleton_self _) rfl
  have hmem_q : ∀ z : ExtVertLk k n, z ≠ v₀ → z ∈ q.support := by
    intro z hz
    have hmem_t : z ∈ c.tail.support := hc.isHamiltonian_tail.mem_support z
    rw [htail_supp, List.mem_append, List.mem_singleton] at hmem_t
    exact hmem_t.resolve_right hz
  have hz₁ := (graphLk_walk_same_side q hno_inl (.inr (.inl ⟨0, by omega⟩))
    (hmem_q _ (by simp [v₀]))).mp ⟨⟨0, by omega⟩, rfl⟩
  have hz₂ := (graphLk_walk_same_side q hno_inl (.inr (.inr ⟨0, hk⟩))
    (hmem_q _ (by simp [v₀]))).mpr hz₁
  nomatch hz₂

end GraphLk

/-! ### Edge sets `yzEdgesMk`, `yzEdgesLk` and non-Hamiltonian families -/

section EdgeDeletionFamilies

/-- Decidable adjacency after deleting a finite set of edges from `graphMk k n`. -/
instance instDecidableRelDeleteEdgesGraphMk (k n : ℕ) (E' : Finset (Sym2 (ExtVertMk k n))) :
    DecidableRel ((graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n)))).Adj :=
  fun u v ↦ decidable_of_iff ((graphMk k n).Adj u v ∧ s(u, v) ∉ E') (by simp)

/-- Decidable adjacency after deleting a finite set of edges from `graphLk k n`. -/
instance instDecidableRelDeleteEdgesGraphLk (k n : ℕ) (E' : Finset (Sym2 (ExtVertLk k n))) :
    DecidableRel ((graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n)))).Adj :=
  fun u v ↦ decidable_of_iff ((graphLk k n).Adj u v ∧ s(u, v) ∉ E') (by simp)

/-- Edges of `graphMk k n` with no endpoint in `.inr (.inr _)`. -/
def yzEdgesMk (k n : ℕ) : Finset (Sym2 (ExtVertMk k n)) :=
  (graphMk k n).edgeFinset.filter fun e ↦ ∀ u : Fin k, .inr (.inr u) ∉ e

/-- Definitional expansion of `yzEdgesMk`. -/
theorem yzEdgesMk_def (k n : ℕ) :
    yzEdgesMk k n = (graphMk k n).edgeFinset.filter fun e ↦ ∀ u : Fin k, .inr (.inr u) ∉ e :=
  (rfl)

/-- Membership characterization for `yzEdgesMk k n`. -/
@[simp] theorem mem_yzEdgesMk_iff {k n : ℕ} {e : Sym2 (ExtVertMk k n)} :
    e ∈ yzEdgesMk k n ↔ e ∈ (graphMk k n).edgeFinset ∧ ∀ u : Fin k, .inr (.inr u) ∉ e := by
  simp [yzEdgesMk_def]

/-- Every edge in `yzEdgesMk k n` is an edge of `graphMk k n`. -/
theorem yzEdgesMk_subset_edgeFinset (k n : ℕ) :
    yzEdgesMk k n ⊆ (graphMk k n).edgeFinset := filter_subset _ _

/-- Deleting any subset `E' ⊆ yzEdgesMk k n` preserves the degree `k` of `.inr (.inr u)`. -/
theorem degree_deleteEdges_graphMk_inr_inr {k n : ℕ} {E' : Finset (Sym2 (ExtVertMk k n))}
    (hE' : E' ⊆ yzEdgesMk k n) (u : Fin k) :
    ((graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n)))).degree (.inr (.inr u)) = k := by
  have hnb : ((graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n)))).neighborFinset
      (.inr (.inr u)) = (graphMk k n).neighborFinset (.inr (.inr u)) := by
    ext v
    simp only [mem_neighborFinset, deleteEdges_adj, mem_coe, and_iff_left_iff_imp]
    exact fun _ he ↦ (mem_yzEdgesMk_iff.mp (hE' he)).2 u (Sym2.mem_mk_left _ _)
  rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree,
    degree_graphMk_inr_inr]

/-- Edges of `graphLk k n` with no endpoint in `.inr (.inr _)`. -/
def yzEdgesLk (k n : ℕ) : Finset (Sym2 (ExtVertLk k n)) :=
  (graphLk k n).edgeFinset.filter fun e ↦ ∀ u : Fin k, .inr (.inr u) ∉ e

/-- Definitional expansion of `yzEdgesLk`. -/
theorem yzEdgesLk_def (k n : ℕ) :
    yzEdgesLk k n = (graphLk k n).edgeFinset.filter fun e ↦ ∀ u : Fin k, .inr (.inr u) ∉ e :=
  (rfl)

/-- Membership characterization for `yzEdgesLk k n`. -/
@[simp] theorem mem_yzEdgesLk_iff {k n : ℕ} {e : Sym2 (ExtVertLk k n)} :
    e ∈ yzEdgesLk k n ↔ e ∈ (graphLk k n).edgeFinset ∧ ∀ u : Fin k, .inr (.inr u) ∉ e := by
  simp [yzEdgesLk_def]

/-- Every edge in `yzEdgesLk k n` is an edge of `graphLk k n`. -/
theorem yzEdgesLk_subset_edgeFinset (k n : ℕ) :
    yzEdgesLk k n ⊆ (graphLk k n).edgeFinset := filter_subset _ _

/-- Deleting any subset `E' ⊆ yzEdgesLk k n` preserves the degree `k` of `.inr (.inr u)`. -/
theorem degree_deleteEdges_graphLk_inr_inr {k n : ℕ} {E' : Finset (Sym2 (ExtVertLk k n))}
    (hE' : E' ⊆ yzEdgesLk k n) (u : Fin k) :
    ((graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n)))).degree (.inr (.inr u)) = k := by
  have hnb : ((graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n)))).neighborFinset
      (.inr (.inr u)) = (graphLk k n).neighborFinset (.inr (.inr u)) := by
    ext v
    simp only [mem_neighborFinset, deleteEdges_adj, mem_coe, and_iff_left_iff_imp]
    exact fun _ he ↦ (mem_yzEdgesLk_iff.mp (hE' he)).2 u (Sym2.mem_mk_left _ _)
  rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree,
    degree_graphLk_inr_inr]

/-- Membership in the extremal non-Hamiltonian edge-deletion family $\mathcal{M}_1(n, k)$. -/
def InFamilyM1 (n k : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ E' ⊆ yzEdgesMk k n, E'.card ≤ k ^ 2 / 4 ∧
    Nonempty (G ≃g (graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n))))

/-- Membership in the extremal non-Hamiltonian edge-deletion family $\mathcal{L}_1(n, k)$. -/
def InFamilyL1 (n k : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ E' ⊆ yzEdgesLk k n, E'.card ≤ k ^ 2 / 4 ∧
    Nonempty (G ≃g (graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n))))

/-- Definitional expansion of `InFamilyM1`. -/
theorem inFamilyM1_def (n k : ℕ) {V : Type*} (G : SimpleGraph V) :
    InFamilyM1 n k G = (∃ E' ⊆ yzEdgesMk k n, E'.card ≤ k ^ 2 / 4 ∧
      Nonempty (G ≃g (graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n))))) := (rfl)

/-- Logical characterization of `InFamilyM1`. -/
theorem inFamilyM1_iff {n k : ℕ} {V : Type*} {G : SimpleGraph V} :
    InFamilyM1 n k G ↔ ∃ E' ⊆ yzEdgesMk k n, E'.card ≤ k ^ 2 / 4 ∧
      Nonempty (G ≃g (graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n)))) := by rfl

/-- Definitional expansion of `InFamilyL1`. -/
theorem inFamilyL1_def (n k : ℕ) {V : Type*} (G : SimpleGraph V) :
    InFamilyL1 n k G = (∃ E' ⊆ yzEdgesLk k n, E'.card ≤ k ^ 2 / 4 ∧
      Nonempty (G ≃g (graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n))))) := (rfl)

/-- Logical characterization of `InFamilyL1`. -/
theorem inFamilyL1_iff {n k : ℕ} {V : Type*} {G : SimpleGraph V} :
    InFamilyL1 n k G ↔ ∃ E' ⊆ yzEdgesLk k n, E'.card ≤ k ^ 2 / 4 ∧
      Nonempty (G ≃g (graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n)))) := by rfl

/-- Isomorphism invariance of `InFamilyM1`. -/
theorem Iso.inFamilyM1_iff {n k : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InFamilyM1 n k G ↔ InFamilyM1 n k H :=
  ⟨fun ⟨E', hE', hc, ⟨f⟩⟩ ↦ ⟨E', hE', hc, ⟨e.symm.trans f⟩⟩,
   fun ⟨E', hE', hc, ⟨f⟩⟩ ↦ ⟨E', hE', hc, ⟨e.trans f⟩⟩⟩

/-- Isomorphism invariance of `InFamilyL1`. -/
theorem Iso.inFamilyL1_iff {n k : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InFamilyL1 n k G ↔ InFamilyL1 n k H :=
  ⟨fun ⟨E', hE', hc, ⟨f⟩⟩ ↦ ⟨E', hE', hc, ⟨e.symm.trans f⟩⟩,
   fun ⟨E', hE', hc, ⟨f⟩⟩ ↦ ⟨E', hE', hc, ⟨e.trans f⟩⟩⟩

private lemma isHamiltonian_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (hG : G.IsHamiltonian) : H.IsHamiltonian :=
  fun hW ↦
    let ⟨a, p, hp⟩ := hG (by rwa [Fintype.card_congr f.toEquiv])
    ⟨f a, p.map f.toHom, hp.map f.bijective⟩

/-- No graph in `InFamilyM1 n k` (`1 ≤ k`, `2 * k + 1 ≤ n`) is Hamiltonian. -/
theorem not_isHamiltonian_of_inFamilyM1 {n k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) (hG : InFamilyM1 n k G) :
    ¬ G.IsHamiltonian := by
  obtain ⟨E', _, _, ⟨f⟩⟩ := hG
  exact fun hham ↦ not_isHamiltonian_graphMk hk hn
    ((isHamiltonian_of_iso f hham).mono (deleteEdges_le _))

/-- No graph in `InFamilyL1 n k` (`1 ≤ k`, `k + 2 ≤ n`) is Hamiltonian. -/
theorem not_isHamiltonian_of_inFamilyL1 {n k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hk : 1 ≤ k) (hn : k + 2 ≤ n) (hG : InFamilyL1 n k G) :
    ¬ G.IsHamiltonian := by
  obtain ⟨E', _, _, ⟨f⟩⟩ := hG
  exact fun hham ↦ not_isHamiltonian_graphLk hk hn
    ((isHamiltonian_of_iso f hham).mono (deleteEdges_le _))

end EdgeDeletionFamilies

/-! ### Stanley's spectral edge bound -/

section StanleyBound

/-- **Stanley's spectral edge bound**: for every finite simple graph `G`, the adjacency spectral
radius `G.adjSpectralRadius` satisfies
`G.adjSpectralRadius * (G.adjSpectralRadius + 1) ≤ 2 * G.edgeFinset.card`. -/
theorem adjSpectralRadius_mul_add_one_le_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius * (G.adjSpectralRadius + 1) ≤ 2 * (G.edgeFinset.card : ℝ) := by
  by_cases hV : IsEmpty V
  · have := hV; rw [G.adjSpectralRadius_isEmpty, zero_mul]; positivity
  · classical
    have : Nonempty V := not_isEmpty_iff.mp hV
    obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hvi₀_pos : 0 < v i₀ := by
      by_contra hle
      push Not at hle
      have hv_zero : ∀ w : V, v w = 0 := fun w ↦
        le_antisymm ((hi₀_max w (mem_univ w)).trans hle) (hv_nn w)
      have hdot : v ⬝ᵥ v = 0 := by simp [dotProduct, hv_zero]
      linarith
    let x : V → ℝ := (v i₀)⁻¹ • v
    have hx_le : ∀ w : V, x w ≤ 1 := fun w ↦ by
      dsimp [x]; rw [inv_mul_le_iff₀ hvi₀_pos, mul_one]; exact hi₀_max w (mem_univ w)
    have hx_i₀ : x i₀ = 1 := inv_mul_cancel₀ hvi₀_pos.ne'
    have hx_eig : ∀ j : V, G.adjSpectralRadius * x j = ∑ w ∈ G.neighborFinset j, x w := by
      intro j
      have hj := congrFun heig j
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
        ite_mul, one_mul, zero_mul, sum_ite, sum_const_zero, add_zero] at hj
      dsimp [x]
      rw [← mul_left_comm, ← hj, mul_sum]
      exact sum_congr (by ext w; simp) fun _ _ ↦ rfl
    have hx_deg : ∀ j : V, G.adjSpectralRadius * x j ≤ (G.degree j : ℝ) := by
      intro j
      rw [hx_eig j, ← card_neighborFinset_eq_degree]
      exact (sum_le_sum fun w _ ↦ hx_le w).trans (by simp)
    have hρ_le : G.adjSpectralRadius ≤ (G.degree i₀ : ℝ) := by
      simpa [hx_i₀] using hx_deg i₀
    have hρ_sq : G.adjSpectralRadius ^ 2 ≤ ∑ j ∈ G.neighborFinset i₀, (G.degree j : ℝ) := by
      calc G.adjSpectralRadius ^ 2
          = G.adjSpectralRadius * (G.adjSpectralRadius * x i₀) := by rw [hx_i₀, mul_one, sq]
        _ = G.adjSpectralRadius * ∑ j ∈ G.neighborFinset i₀, x j := by rw [hx_eig i₀]
        _ = ∑ j ∈ G.neighborFinset i₀, G.adjSpectralRadius * x j := mul_sum _ _ _
        _ ≤ ∑ j ∈ G.neighborFinset i₀, (G.degree j : ℝ) := sum_le_sum fun j _ ↦ hx_deg j
    have hsum_nat :
        G.degree i₀ + ∑ j ∈ G.neighborFinset i₀, G.degree j ≤ 2 * G.edgeFinset.card := by
      have hins := sum_insert (f := fun u ↦ G.degree u) (G.notMem_neighborFinset_self i₀)
      rw [← hins, ← G.sum_degrees_eq_twice_card_edges]
      exact sum_le_sum_of_subset (subset_univ _)
    have hsum_real :
        (G.degree i₀ : ℝ) + ∑ j ∈ G.neighborFinset i₀, (G.degree j : ℝ) ≤
          2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hsum_nat
    nlinarith

end StanleyBound

end Papers.arxiv_2109_07656
