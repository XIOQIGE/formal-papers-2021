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

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import TauCeti.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Families and Threshold Definitions for `arXiv:2109.07656`

This module defines the order threshold $F(k, \delta)$, the extremal non-$k$-connected graph
$A(n, k, \delta) = K_{k-1} \vee (K_{\delta - k + 2} \cup K_{n - \delta - 1})$, its vertex
partition $V = Y \sqcup X \sqcup Z$, the $Y \cup Z$ edge set, the deletion threshold
$\lfloor (\delta - k + 2)(k - 1) / 4 \rfloor$, and the extremal families
$\mathcal{A}_1(n, k, \delta)$ and $\mathcal{A}_2(n, k, \delta)$ from Zhang, Feng, Liu, and
Zhang ("The $Q$-index and connectivity of graphs", `arXiv:2109.07656v1`).

We establish the arithmetic bounds implied by $n \ge F(k, \delta)$ and compute vertex
cardinalities, neighbor sets, degrees, connectedness, minimum degree, and
non-$k$-vertex-connectedness of $A(n, k, \delta)$, together with edge-count and nonemptiness
properties of the deletion families. All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph

/-! ### Order threshold `F(k, δ)` and deletion threshold -/

section Thresholds

/-- The order threshold $F(k, \delta)$ from the paper, represented in `ℤ` to avoid
natural-number subtraction underflow. -/
def thresholdOrder (k δ : ℕ) : ℤ :=
  ((k : ℤ) ^ 2 + 2 * k - 3) * δ ^ 2 - (2 * k ^ 3 - k ^ 2 - 17 * k + 8) * δ +
    k ^ 4 - 3 * k ^ 3 - 8 * k ^ 2 + 23 * k + 4

/-- Definitional unfolding of `thresholdOrder`. -/
theorem thresholdOrder_def (k δ : ℕ) :
    thresholdOrder k δ =
      ((k : ℤ) ^ 2 + 2 * k - 3) * δ ^ 2 - (2 * k ^ 3 - k ^ 2 - 17 * k + 8) * δ +
        k ^ 4 - 3 * k ^ 3 - 8 * k ^ 2 + 23 * k + 4 := (rfl)

/-- Polynomial reparametrization of `thresholdOrder k δ` in terms of `a = δ - k + 2` and
`b = k - 1`. -/
theorem thresholdOrder_eq_ab {k δ : ℕ} (hk : 1 ≤ k) (hkδ : k ≤ δ) :
    thresholdOrder k δ =
      ((δ - k + 2 : ℕ) : ℤ) ^ 2 * (((k - 1 : ℕ) : ℤ) ^ 2 + 4 * ((k - 1 : ℕ) : ℤ)) +
        ((δ - k + 2 : ℕ) : ℤ) * (((k - 1 : ℕ) : ℤ) ^ 2 + 5 * ((k - 1 : ℕ) : ℤ) + 8) +
        ((k - 1 : ℕ) : ℤ) + 9 := by
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hkδ' : (k : ℤ) ≤ δ := by exact_mod_cast hkδ
  have ha : ((δ - k + 2 : ℕ) : ℤ) = (δ : ℤ) - k + 2 := by omega
  have hb : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [thresholdOrder_def, ha, hb]
  ring

/-- For `3 ≤ k ≤ δ`, we have `2 * δ - k + 5 ≤ thresholdOrder k δ`. -/
theorem two_mul_sub_add_five_le_thresholdOrder {k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ) :
    ((2 * δ - k + 5 : ℕ) : ℤ) ≤ thresholdOrder k δ := by
  rw [thresholdOrder_eq_ab (by omega) hkδ]
  set a : ℤ := ((δ - k + 2 : ℕ) : ℤ)
  set b : ℤ := ((k - 1 : ℕ) : ℤ)
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have h25 : ((2 * δ - k + 5 : ℕ) : ℤ) = 2 * a + b + 2 := by dsimp [a, b]; omega
  rw [h25]
  nlinarith [mul_nonneg (by omega : 0 ≤ a - 2) (by omega : 0 ≤ b - 2), sq_nonneg a, sq_nonneg b]

/-- For `3 ≤ k ≤ δ`, the order threshold `thresholdOrder k δ` is at least `103`. -/
theorem thresholdOrder_ge_103 {k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ) :
    103 ≤ thresholdOrder k δ := by
  rw [thresholdOrder_eq_ab (by omega) hkδ]
  set a : ℤ := ((δ - k + 2 : ℕ) : ℤ)
  set b : ℤ := ((k - 1 : ℕ) : ℤ)
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have h1 : 4 ≤ a ^ 2 := by nlinarith
  have h2 : 4 ≤ b ^ 2 := by nlinarith
  have h3 : 12 ≤ b ^ 2 + 4 * b := by nlinarith
  have h4 : 22 ≤ b ^ 2 + 5 * b + 8 := by nlinarith
  nlinarith

/-- For `3 ≤ k ≤ δ` and `thresholdOrder k δ ≤ n`, we have `2 * δ + 5 ≤ n + k`. -/
theorem two_mul_add_five_le_add_of_thresholdOrder_le {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) : 2 * δ + 5 ≤ n + k := by
  have h := (two_mul_sub_add_five_le_thresholdOrder hk hkδ).trans hn
  omega

/-- For `3 ≤ k ≤ δ` and `thresholdOrder k δ ≤ n`, we have `δ + 2 ≤ n`. -/
theorem add_two_le_of_thresholdOrder_le {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) : δ + 2 ≤ n := by
  have h := two_mul_add_five_le_add_of_thresholdOrder_le hk hkδ hn
  omega

/-- The edge deletion threshold `⌊(δ - k + 2) * (k - 1) / 4⌋`. -/
def delThreshold (k δ : ℕ) : ℕ := (δ - k + 2) * (k - 1) / 4

/-- Definitional unfolding of `delThreshold`. -/
theorem delThreshold_def (k δ : ℕ) : delThreshold k δ = (δ - k + 2) * (k - 1) / 4 := (rfl)

/-- Upper bound `4 * delThreshold k δ ≤ (δ - k + 2) * (k - 1)`. -/
theorem four_mul_delThreshold_le (k δ : ℕ) :
    4 * delThreshold k δ ≤ (δ - k + 2) * (k - 1) := by
  rw [delThreshold_def]
  exact Nat.mul_div_le _ 4

/-- Lower bound `(δ - k + 2) * (k - 1) + 1 ≤ 4 * (delThreshold k δ + 1)`. -/
theorem add_one_le_four_mul_delThreshold_add_one (k δ : ℕ) :
    (δ - k + 2) * (k - 1) + 1 ≤ 4 * (delThreshold k δ + 1) := by
  rw [delThreshold_def]; omega

/-- For `3 ≤ k ≤ δ` and `thresholdOrder k δ ≤ n`, the size `n - δ - 1` of `Z` exceeds
`2 * (delThreshold k δ + 1) + 1`. -/
theorem two_mul_floor_add_one_lt_Z {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) :
    2 * ((δ - k + 2) * (k - 1) / 4 + 1) + 1 < n - δ - 1 := by
  have hF := hn
  rw [thresholdOrder_eq_ab (by omega) hkδ] at hF
  set a : ℤ := ((δ - k + 2 : ℕ) : ℤ)
  set b : ℤ := ((k - 1 : ℕ) : ℤ)
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have h4 : 4 * (((δ - k + 2) * (k - 1) / 4 : ℕ) : ℤ) ≤ a * b := by
    dsimp [a, b]; exact_mod_cast Nat.mul_div_le ((δ - k + 2) * (k - 1)) 4
  have hpoly : a * b + 2 * (a + b + 3) <
      2 * (a ^ 2 * (b ^ 2 + 4 * b) + a * (b ^ 2 + 5 * b + 8) + b + 9) := by
    have hsq : 4 ≤ a ^ 2 := by nlinarith
    have hbq : 4 ≤ b ^ 2 := by nlinarith
    nlinarith
  have hδn : δ + 1 ≤ n := by have := add_two_le_of_thresholdOrder_le hk hkδ hn; omega
  have hnZ : ((n - δ - 1 : ℕ) : ℤ) = (n : ℤ) - (a + b) := by dsimp [a, b]; omega
  omega

/-- For `3 ≤ k ≤ δ` and `thresholdOrder k δ ≤ n`, we have `(δ - k + 2) * (δ + 1) < n - δ - 2`,
used in the non-$k$-connected edge-count lower bound. -/
theorem add_two_add_mul_lt {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) :
    (δ - k + 2) * (δ + 1) < n - δ - 2 := by
  have hF := hn
  rw [thresholdOrder_eq_ab (by omega) hkδ] at hF
  set a : ℤ := ((δ - k + 2 : ℕ) : ℤ)
  set b : ℤ := ((k - 1 : ℕ) : ℤ)
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hpoly : a * (a + b) + (a + b + 1) <
      a ^ 2 * (b ^ 2 + 4 * b) + a * (b ^ 2 + 5 * b + 8) + b + 9 := by
    have hbq : 4 ≤ b ^ 2 := by nlinarith
    have hab : 4 * a ^ 2 ≤ a ^ 2 * b ^ 2 := by nlinarith
    nlinarith
  have ha' : ((δ - k + 2 : ℕ) : ℤ) = a := rfl
  have hb' : ((δ + 1 : ℕ) : ℤ) = a + b := by dsimp [a, b]; omega
  have hmul : (((δ - k + 2) * (δ + 1) : ℕ) : ℤ) = a * (a + b) := by rw [Nat.cast_mul, ha', hb']
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  have hrhs : ((n - δ - 2 : ℕ) : ℤ) = (n : ℤ) - (a + b + 1) := by dsimp [a, b]; omega
  omega

end Thresholds

/-! ### The extremal graph `A(n, k, δ)` and its vertex partition `Y ⊔ X ⊔ Z` -/

section ExtremalGraph

/-- Canonical vertex type for the extremal graph `A(n, k, δ) = K_{k-1} ∨ (K_{δ-k+2} ∪ K_{n-δ-1})`.
The left summand is `Y`, the right-left summand is `X`, and the right-right summand is `Z`. -/
abbrev ExtVert (n k δ : ℕ) : Type := Fin (k - 1) ⊕ (Fin (δ - k + 2) ⊕ Fin (n - δ - 1))

/-- Total vertex cardinality of `ExtVert n k δ` is `n` whenever `1 ≤ k ≤ δ` and `δ + 1 ≤ n`. -/
theorem card_extVert {n k δ : ℕ} (hk : 1 ≤ k) (hkδ : k ≤ δ) (hδn : δ + 1 ≤ n) :
    Fintype.card (ExtVert n k δ) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- The extremal graph $A(n, k, \delta)$ defined as
$K_{k-1} \vee (K_{\delta - k + 2} \cup K_{n - \delta - 1})$ on `ExtVert n k δ`. -/
def extGraphA (n k δ : ℕ) : SimpleGraph (ExtVert n k δ) :=
  (⊤ : SimpleGraph (Fin (k - 1))).join
    ((⊤ : SimpleGraph (Fin (δ - k + 2))) ⊕g (⊤ : SimpleGraph (Fin (n - δ - 1))))

/-- Definitional unfolding of `extGraphA`. -/
theorem extGraphA_def (n k δ : ℕ) :
    extGraphA n k δ =
      (⊤ : SimpleGraph (Fin (k - 1))).join
        ((⊤ : SimpleGraph (Fin (δ - k + 2))) ⊕g (⊤ : SimpleGraph (Fin (n - δ - 1)))) := (rfl)

/-- Decidability of adjacency in `extGraphA n k δ`. -/
instance instDecidableRelExtGraphAAdj (n k δ : ℕ) : DecidableRel (extGraphA n k δ).Adj :=
  extGraphA_def n k δ ▸ inferInstance

@[simp]
theorem extGraphA_adj_inl {n k δ : ℕ} {u v : Fin (k - 1)} :
    (extGraphA n k δ).Adj (.inl u) (.inl v) ↔ u ≠ v := by simp [extGraphA_def]

@[simp]
theorem extGraphA_adj_inl_inr {n k δ : ℕ} (u : Fin (k - 1))
    (v : Fin (δ - k + 2) ⊕ Fin (n - δ - 1)) :
    (extGraphA n k δ).Adj (.inl u) (.inr v) := by simp [extGraphA_def]

@[simp]
theorem extGraphA_adj_inr_inl {n k δ : ℕ}
    (v : Fin (δ - k + 2) ⊕ Fin (n - δ - 1)) (u : Fin (k - 1)) :
    (extGraphA n k δ).Adj (.inr v) (.inl u) := by simp [extGraphA_def]

@[simp]
theorem extGraphA_adj_inr_inl_inr_inl {n k δ : ℕ} {u v : Fin (δ - k + 2)} :
    (extGraphA n k δ).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ u ≠ v := by simp [extGraphA_def]

@[simp]
theorem extGraphA_adj_inr_inr_inr_inr {n k δ : ℕ} {u v : Fin (n - δ - 1)} :
    (extGraphA n k δ).Adj (.inr (.inr u)) (.inr (.inr v)) ↔ u ≠ v := by simp [extGraphA_def]

@[simp]
theorem not_extGraphA_adj_inr_inl_inr_inr {n k δ : ℕ}
    (u : Fin (δ - k + 2)) (v : Fin (n - δ - 1)) :
    ¬ (extGraphA n k δ).Adj (.inr (.inl u)) (.inr (.inr v)) := by simp [extGraphA_def]

@[simp]
theorem not_extGraphA_adj_inr_inr_inr_inl {n k δ : ℕ}
    (u : Fin (n - δ - 1)) (v : Fin (δ - k + 2)) :
    ¬ (extGraphA n k δ).Adj (.inr (.inr u)) (.inr (.inl v)) := by simp [extGraphA_def]

/-- The dominating clique part $Y \subseteq V(A(n, k, \delta))$ corresponding to `Fin (k - 1)`. -/
def vertY (n k δ : ℕ) : Finset (ExtVert n k δ) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- The small clique part $X \subseteq V(A(n, k, \delta))$ corresponding to `Fin (δ - k + 2)`. -/
def vertX (n k δ : ℕ) : Finset (ExtVert n k δ) :=
  Finset.univ.map ⟨fun u ↦ Sum.inr (Sum.inl u), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩

/-- The large clique part $Z \subseteq V(A(n, k, \delta))$ corresponding to `Fin (n - δ - 1)`. -/
def vertZ (n k δ : ℕ) : Finset (ExtVert n k δ) :=
  Finset.univ.map ⟨fun u ↦ Sum.inr (Sum.inr u), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩

/-- The union $Y \cup Z$ inside `ExtVert n k δ`. -/
def vertYZ (n k δ : ℕ) : Finset (ExtVert n k δ) := vertY n k δ ∪ vertZ n k δ

theorem vertY_def (n k δ : ℕ) :
    vertY n k δ = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := (rfl)

theorem vertX_def (n k δ : ℕ) :
    vertX n k δ = Finset.univ.map
      ⟨fun u ↦ Sum.inr (Sum.inl u), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩ := (rfl)

theorem vertZ_def (n k δ : ℕ) :
    vertZ n k δ = Finset.univ.map
      ⟨fun u ↦ Sum.inr (Sum.inr u), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩ := (rfl)

theorem vertYZ_def (n k δ : ℕ) : vertYZ n k δ = vertY n k δ ∪ vertZ n k δ := (rfl)

@[simp]
theorem mem_vertY_iff {n k δ : ℕ} {v : ExtVert n k δ} :
    v ∈ vertY n k δ ↔ ∃ u : Fin (k - 1), v = .inl u := by simp [vertY_def, eq_comm]

@[simp]
theorem mem_vertX_iff {n k δ : ℕ} {v : ExtVert n k δ} :
    v ∈ vertX n k δ ↔ ∃ u : Fin (δ - k + 2), v = .inr (.inl u) := by
  simp [vertX_def, eq_comm]; rfl

@[simp]
theorem mem_vertZ_iff {n k δ : ℕ} {v : ExtVert n k δ} :
    v ∈ vertZ n k δ ↔ ∃ u : Fin (n - δ - 1), v = .inr (.inr u) := by
  simp [vertZ_def, eq_comm]; rfl

@[simp]
theorem mem_vertYZ_iff {n k δ : ℕ} {v : ExtVert n k δ} :
    v ∈ vertYZ n k δ ↔ v ∈ vertY n k δ ∨ v ∈ vertZ n k δ := by simp [vertYZ_def]

theorem notMem_vertX_iff_mem_vertYZ {n k δ : ℕ} {v : ExtVert n k δ} :
    v ∉ vertX n k δ ↔ v ∈ vertYZ n k δ := by rcases v with u | u | u <;> simp

@[simp] theorem card_vertY (n k δ : ℕ) : (vertY n k δ).card = k - 1 := by simp [vertY_def]
@[simp] theorem card_vertX (n k δ : ℕ) : (vertX n k δ).card = δ - k + 2 := by simp [vertX_def]
@[simp] theorem card_vertZ (n k δ : ℕ) : (vertZ n k δ).card = n - δ - 1 := by simp [vertZ_def]

theorem disjoint_vertY_vertX (n k δ : ℕ) : Disjoint (vertY n k δ) (vertX n k δ) := by
  rw [Finset.disjoint_left]; intro v hv hx; rcases v with u | u | u <;> simp at hv hx

theorem disjoint_vertY_vertZ (n k δ : ℕ) : Disjoint (vertY n k δ) (vertZ n k δ) := by
  rw [Finset.disjoint_left]; intro v hv hz; rcases v with u | u | u <;> simp at hv hz

theorem disjoint_vertX_vertZ (n k δ : ℕ) : Disjoint (vertX n k δ) (vertZ n k δ) := by
  rw [Finset.disjoint_left]; intro v hx hz; rcases v with u | u | u <;> simp at hx hz

theorem disjoint_vertX_vertYZ (n k δ : ℕ) : Disjoint (vertX n k δ) (vertYZ n k δ) := by
  rw [Finset.disjoint_left]; intro v hx hyz; exact (notMem_vertX_iff_mem_vertYZ.mpr hyz) hx

theorem card_vertYZ {n k δ : ℕ} (hk : 1 ≤ k) (hδn : δ + 1 ≤ n) :
    (vertYZ n k δ).card = n - δ + k - 2 := by
  rw [vertYZ_def, Finset.card_union_of_disjoint (disjoint_vertY_vertZ n k δ), card_vertY,
    card_vertZ]; omega

theorem vertY_union_vertX_union_vertZ (n k δ : ℕ) :
    vertY n k δ ∪ vertX n k δ ∪ vertZ n k δ = Finset.univ := by
  ext v; rcases v with u | u | u <;> simp

theorem vertX_union_vertYZ (n k δ : ℕ) : vertX n k δ ∪ vertYZ n k δ = Finset.univ := by
  ext v; rcases v with u | u | u <;> simp

/-- Characterization of adjacency in `extGraphA n k δ` in terms of the vertex parts
`vertY`, `vertX`, and `vertZ`. -/
theorem extGraphA_adj_iff {n k δ : ℕ} {u v : ExtVert n k δ} :
    (extGraphA n k δ).Adj u v ↔
      u ≠ v ∧ (u ∈ vertY n k δ ∨ v ∈ vertY n k δ ∨
        (u ∈ vertX n k δ ∧ v ∈ vertX n k δ) ∨ (u ∈ vertZ n k δ ∧ v ∈ vertZ n k δ)) := by
  rcases u with u | u | u <;> rcases v with v | v | v <;> simp

/-- Neighbor set of a vertex `v ∈ vertY n k δ` in `extGraphA n k δ`. -/
theorem neighborFinset_extGraphA_vertY {n k δ : ℕ} {v : ExtVert n k δ}
    (hv : v ∈ vertY n k δ) :
    (extGraphA n k δ).neighborFinset v = Finset.univ.erase v := by
  obtain ⟨u, rfl⟩ := mem_vertY_iff.mp hv
  ext (w | w) <;> simp [ne_comm]

/-- Neighbor set of a vertex `v ∈ vertX n k δ` in `extGraphA n k δ`. -/
theorem neighborFinset_extGraphA_vertX {n k δ : ℕ} {v : ExtVert n k δ}
    (hv : v ∈ vertX n k δ) :
    (extGraphA n k δ).neighborFinset v = (vertX n k δ).erase v ∪ vertY n k δ := by
  obtain ⟨u, rfl⟩ := mem_vertX_iff.mp hv
  ext (w | w | w) <;> simp [ne_comm]

/-- Neighbor set of a vertex `v ∈ vertZ n k δ` in `extGraphA n k δ`. -/
theorem neighborFinset_extGraphA_vertZ {n k δ : ℕ} {v : ExtVert n k δ}
    (hv : v ∈ vertZ n k δ) :
    (extGraphA n k δ).neighborFinset v = (vertZ n k δ).erase v ∪ vertY n k δ := by
  obtain ⟨u, rfl⟩ := mem_vertZ_iff.mp hv
  ext (w | w | w) <;> simp [ne_comm]

/-- Every vertex in `vertY n k δ` has degree `n - 1` in `extGraphA n k δ`. -/
theorem degree_extGraphA_vertY {n k δ : ℕ} (hkδ : k ≤ δ) (hδn : δ + 1 ≤ n)
    {v : ExtVert n k δ} (hv : v ∈ vertY n k δ) :
    (extGraphA n k δ).degree v = n - 1 := by
  obtain ⟨u, rfl⟩ := mem_vertY_iff.mp hv
  have hnb : (extGraphA n k δ).neighborFinset (.inl u) =
      (Finset.univ.erase u).disjSum Finset.univ := by ext (w | w) <;> simp [ne_comm]
  rw [← card_neighborFinset_eq_degree, hnb]
  simp only [Finset.card_disjSum, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  have hu : 1 ≤ k - 1 := Fin.pos u
  omega

/-- Every vertex in `vertX n k δ` has degree `δ` in `extGraphA n k δ`. -/
theorem degree_extGraphA_vertX {n k δ : ℕ} (hk : 1 ≤ k) (hkδ : k ≤ δ)
    {v : ExtVert n k δ} (hv : v ∈ vertX n k δ) :
    (extGraphA n k δ).degree v = δ := by
  obtain ⟨u, rfl⟩ := mem_vertX_iff.mp hv
  have hnb : (extGraphA n k δ).neighborFinset (.inr (.inl u)) =
      Finset.univ.disjSum ((Finset.univ.erase u).disjSum (∅ : Finset (Fin (n - δ - 1)))) := by
    ext (w | w | w) <;> simp [ne_comm]
  rw [← card_neighborFinset_eq_degree, hnb]
  simp only [Finset.card_disjSum, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Finset.card_empty, Fintype.card_fin]
  have hu : 1 ≤ δ - k + 2 := Fin.pos u
  omega

/-- Every vertex in `vertZ n k δ` has degree `n - δ + k - 3` in `extGraphA n k δ`. -/
theorem degree_extGraphA_vertZ {n k δ : ℕ} (hk : 1 ≤ k)
    {v : ExtVert n k δ} (hv : v ∈ vertZ n k δ) :
    (extGraphA n k δ).degree v = n - δ + k - 3 := by
  obtain ⟨u, rfl⟩ := mem_vertZ_iff.mp hv
  have hnb : (extGraphA n k δ).neighborFinset (.inr (.inr u)) =
      Finset.univ.disjSum ((∅ : Finset (Fin (δ - k + 2))).disjSum (Finset.univ.erase u)) := by
    ext (w | w | w) <;> simp [ne_comm]
  rw [← card_neighborFinset_eq_degree, hnb]
  simp only [Finset.card_disjSum, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Finset.card_empty, Fintype.card_fin]
  have hu : 1 ≤ n - δ - 1 := Fin.pos u
  omega

/-- Characterization of `vertX` by degree `δ` in `extGraphA`. -/
theorem vertX_eq_filter_degree {n k δ : ℕ} (hk : 2 ≤ k) (hkδ : k ≤ δ)
    (hn : 2 * δ - k + 5 ≤ n) :
    vertX n k δ = Finset.univ.filter fun v ↦ (extGraphA n k δ).degree v = δ := by
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hδn : δ + 1 ≤ n := by omega
  rcases v with u | u | u
  · have := degree_extGraphA_vertY (n := n) hkδ hδn (mem_vertY_iff.mpr ⟨u, rfl⟩)
    simp only [mem_vertX_iff, reduceCtorEq, exists_false, false_iff]; omega
  · simp [degree_extGraphA_vertX (n := n) (by omega) hkδ (mem_vertX_iff.mpr ⟨u, rfl⟩)]
  · have := degree_extGraphA_vertZ (n := n) (k := k) (δ := δ) (by omega)
      (mem_vertZ_iff.mpr ⟨u, rfl⟩)
    simp only [mem_vertX_iff, Sum.inr.injEq, reduceCtorEq, exists_false, false_iff]; omega

/-- Characterization of `vertY` by degree `n - 1` in `extGraphA`. -/
theorem vertY_eq_filter_degree {n k δ : ℕ} (hk : 2 ≤ k) (hkδ : k ≤ δ)
    (hn : 2 * δ - k + 5 ≤ n) :
    vertY n k δ = Finset.univ.filter fun v ↦ (extGraphA n k δ).degree v = n - 1 := by
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hδn : δ + 1 ≤ n := by omega
  rcases v with u | u | u
  · simp [degree_extGraphA_vertY (n := n) hkδ hδn (mem_vertY_iff.mpr ⟨u, rfl⟩)]
  · have := degree_extGraphA_vertX (n := n) (by omega) hkδ (mem_vertX_iff.mpr ⟨u, rfl⟩)
    simp only [mem_vertY_iff, reduceCtorEq, exists_false, false_iff]; omega
  · have := degree_extGraphA_vertZ (n := n) (k := k) (δ := δ) (by omega)
      (mem_vertZ_iff.mpr ⟨u, rfl⟩)
    simp only [mem_vertY_iff, reduceCtorEq, exists_false, false_iff]; omega

/-- Characterization of `vertZ` by degree `n - δ + k - 3` in `extGraphA`. -/
theorem vertZ_eq_filter_degree {n k δ : ℕ} (hk : 2 ≤ k) (hkδ : k ≤ δ)
    (hn : 2 * δ - k + 5 ≤ n) :
    vertZ n k δ = Finset.univ.filter fun v ↦ (extGraphA n k δ).degree v = n - δ + k - 3 := by
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hδn : δ + 1 ≤ n := by omega
  rcases v with u | u | u
  · have := degree_extGraphA_vertY (n := n) hkδ hδn (mem_vertY_iff.mpr ⟨u, rfl⟩)
    simp only [mem_vertZ_iff, reduceCtorEq, exists_false, false_iff]; omega
  · have := degree_extGraphA_vertX (n := n) (by omega) hkδ (mem_vertX_iff.mpr ⟨u, rfl⟩)
    simp only [mem_vertZ_iff, Sum.inr.injEq, reduceCtorEq, exists_false, false_iff]; omega
  · simp [degree_extGraphA_vertZ (n := n) (k := k) (δ := δ) (by omega)
      (mem_vertZ_iff.mpr ⟨u, rfl⟩)]

/-- `extGraphA n k δ` is connected whenever `2 ≤ k`. -/
theorem connected_extGraphA {n k δ : ℕ} (hk : 2 ≤ k) : (extGraphA n k δ).Connected := by
  have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
  rw [extGraphA_def]
  exact connected_join_of_left connected_top

/-- Minimum degree of `extGraphA n k δ` is `δ` when `2 ≤ k ≤ δ` and `2 * δ - k + 5 ≤ n`. -/
theorem minDegree_extGraphA {n k δ : ℕ} (hk : 2 ≤ k) (hkδ : k ≤ δ) (hn : 2 * δ - k + 5 ≤ n) :
    (extGraphA n k δ).minDegree = δ := by
  have hx0 : (Sum.inr (Sum.inl ⟨0, by omega⟩) : ExtVert n k δ) ∈ vertX n k δ := by simp
  have hle : (extGraphA n k δ).minDegree ≤ δ :=
    ((extGraphA n k δ).minDegree_le_degree _).trans_eq
      (degree_extGraphA_vertX (by omega) hkδ hx0)
  have : Nonempty (ExtVert n k δ) := ⟨.inr (.inl ⟨0, by omega⟩)⟩
  obtain ⟨v, hv⟩ := (extGraphA n k δ).exists_minimal_degree_vertex
  have hge : δ ≤ (extGraphA n k δ).degree v := by
    rcases v with u | u | u
    · rw [degree_extGraphA_vertY (n := n) hkδ (by omega) (mem_vertY_iff.mpr ⟨u, rfl⟩)]; omega
    · rw [degree_extGraphA_vertX (n := n) (by omega) hkδ (mem_vertX_iff.mpr ⟨u, rfl⟩)]
    · rw [degree_extGraphA_vertZ (n := n) (k := k) (δ := δ) (by omega)
        (mem_vertZ_iff.mpr ⟨u, rfl⟩)]; omega
  omega

/-- For `1 ≤ k` and `δ + 2 ≤ n`, `extGraphA n k δ` is not `k`-vertex-connected:
deleting `vertY` of cardinality `k - 1 < k` separates `vertX` from `vertZ`. -/
theorem not_isVertexConnected_extGraphA {n k δ : ℕ} (hk : 1 ≤ k) (hδn : δ + 2 ≤ n) :
    ¬ (extGraphA n k δ).IsVertexConnected k := by
  intro hconn
  rw [isVertexConnected_iff] at hconn
  let s : Set (ExtVert n k δ) := (vertY n k δ : Set (ExtVert n k δ))
  have hs : s.encard < (k : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, card_vertY]
    exact_mod_cast (by omega : k - 1 < k)
  let x : ↥(sᶜ) := ⟨.inr (.inl ⟨0, by omega⟩), by simp [s]⟩
  let z : ↥(sᶜ) := ⟨.inr (.inr ⟨0, by omega⟩), by simp [s]⟩
  obtain ⟨p⟩ := hconn.2 hs x z
  have hstay : ∀ {a b : ↥(sᶜ)} (w : ((extGraphA n k δ).induce sᶜ).Walk a b),
      (∃ u, a.1 = .inr (.inl u)) → (∃ v, b.1 = .inr (.inl v)) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a c b hadj _ ih =>
      rintro ⟨u, hu⟩
      apply ih
      have hA : (extGraphA n k δ).Adj a.1 c.1 := hadj
      rcases hc : c.1 with u' | u' | u'
      · exfalso; have hc_mem := c.2; simp [s, hc] at hc_mem
      · exact ⟨u', rfl⟩
      · exfalso; rw [hu, hc] at hA; exact not_extGraphA_adj_inr_inl_inr_inr u u' hA
  obtain ⟨v, hv⟩ := hstay p ⟨⟨0, by omega⟩, rfl⟩
  simp [z] at hv

end ExtremalGraph

/-! ### Edge sets `yzEdges`, deletion families `A₁(n, k, δ)` and `A₂(n, k, δ)` -/

section Families

/-- The set of edges of `extGraphA n k δ` with both endpoints in `vertYZ n k δ`. -/
def yzEdges (n k δ : ℕ) : Finset (Sym2 (ExtVert n k δ)) :=
  (extGraphA n k δ).edgeFinset.filter fun e ↦ e.toFinset ⊆ vertYZ n k δ

/-- Definitional unfolding of `yzEdges`. -/
theorem yzEdges_def (n k δ : ℕ) :
    yzEdges n k δ =
      (extGraphA n k δ).edgeFinset.filter fun e ↦ e.toFinset ⊆ vertYZ n k δ := (rfl)

@[simp]
theorem mem_yzEdges_iff {n k δ : ℕ} {e : Sym2 (ExtVert n k δ)} :
    e ∈ yzEdges n k δ ↔ e ∈ (extGraphA n k δ).edgeFinset ∧ ∀ v ∈ e, v ∈ vertYZ n k δ := by
  simp [yzEdges_def, Finset.subset_iff, Sym2.mem_toFinset]

theorem yzEdges_subset_edgeFinset (n k δ : ℕ) :
    yzEdges n k δ ⊆ (extGraphA n k δ).edgeFinset := Finset.filter_subset _ _

theorem notMem_vertX_of_mem_yzEdges {n k δ : ℕ} {e : Sym2 (ExtVert n k δ)}
    (he : e ∈ yzEdges n k δ) {v : ExtVert n k δ} (hv : v ∈ e) :
    v ∉ vertX n k δ :=
  notMem_vertX_iff_mem_vertYZ.mpr ((mem_yzEdges_iff.mp he).2 v hv)

/-- Every pair of distinct vertices in `vertYZ n k δ` is adjacent in `extGraphA n k δ`, so
`(yzEdges n k δ).card = ((k - 1) + (n - δ - 1)).choose 2`. -/
theorem card_yzEdges (n k δ : ℕ) :
    (yzEdges n k δ).card = ((k - 1) + (n - δ - 1)).choose 2 := by
  let f : Fin (k - 1) ⊕ Fin (n - δ - 1) → ExtVert n k δ
    | .inl u => .inl u
    | .inr w => .inr (.inr w)
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Sum.inl.inj hab)
    · nomatch hab
    · nomatch hab
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj hab))
  let emb : Sym2 (Fin (k - 1) ⊕ Fin (n - δ - 1)) ↪ Sym2 (ExtVert n k δ) :=
    ⟨Sym2.map f, Sym2.map.injective hf⟩
  have hmem_range : ∀ v : ExtVert n k δ, v ∈ vertYZ n k δ ↔ ∃ a, f a = v := by
    intro v; rcases v with u | u | u
    · exact ⟨fun _ ↦ ⟨.inl u, rfl⟩, fun _ ↦ by simp⟩
    · simp [f]
    · exact ⟨fun _ ↦ ⟨.inr u, rfl⟩, fun _ ↦ by simp⟩
  have hadj_top : ∀ a b : Fin (k - 1) ⊕ Fin (n - δ - 1),
      a ≠ b → (extGraphA n k δ).Adj (f a) (f b) := by
    rintro (a | a) (b | b) hab
    · exact extGraphA_adj_inl.mpr (fun h ↦ hab (congrArg Sum.inl h))
    · exact extGraphA_adj_inl_inr a (.inr b)
    · exact extGraphA_adj_inr_inl (.inr a) b
    · exact extGraphA_adj_inr_inr_inr_inr.mpr (fun h ↦ hab (congrArg Sum.inr h))
  have heq : yzEdges n k δ =
      (⊤ : SimpleGraph (Fin (k - 1) ⊕ Fin (n - δ - 1))).edgeFinset.map emb := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mem_yzEdges_iff, mem_edgeFinset, Finset.mem_map, emb]
    constructor
    · rintro ⟨hxy, hall⟩
      have hx := hall x (Sym2.mem_mk_left x y)
      have hy := hall y (Sym2.mem_mk_right x y)
      obtain ⟨a, rfl⟩ := (hmem_range x).mp hx
      obtain ⟨b, rfl⟩ := (hmem_range y).mp hy
      refine ⟨s(a, b), ?_, rfl⟩
      simp only [mem_edgeSet, top_adj]
      intro hab; rw [hab] at hxy; exact (extGraphA n k δ).ne_of_adj hxy rfl
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with | _ a b =>
      simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at hmap
      have hab : a ≠ b := by simpa using he'
      have hadj : (extGraphA n k δ).Adj (f a) (f b) := hadj_top a b hab
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hadj, fun v hv ↦ ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact (hmem_range _).mpr ⟨_, rfl⟩
      · refine ⟨hadj.symm, fun v hv ↦ ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact (hmem_range _).mpr ⟨_, rfl⟩
  rw [heq, Finset.card_map, card_edgeFinset_top_eq_card_choose_two, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

/-- Edge deletion subsets in `yzEdges n k δ` of size at most `delThreshold k δ`. -/
def validEdgesA1 (n k δ : ℕ) : Finset (Finset (Sym2 (ExtVert n k δ))) :=
  (yzEdges n k δ).powerset.filter fun E' ↦ E'.card ≤ delThreshold k δ

/-- Edge deletion subsets in `yzEdges n k δ` of size `delThreshold k δ + 1`. -/
def validEdgesA2 (n k δ : ℕ) : Finset (Finset (Sym2 (ExtVert n k δ))) :=
  (yzEdges n k δ).powerset.filter fun E' ↦ E'.card = delThreshold k δ + 1

theorem validEdgesA1_def (n k δ : ℕ) :
    validEdgesA1 n k δ =
      (yzEdges n k δ).powerset.filter fun E' ↦ E'.card ≤ delThreshold k δ := (rfl)

theorem validEdgesA2_def (n k δ : ℕ) :
    validEdgesA2 n k δ =
      (yzEdges n k δ).powerset.filter fun E' ↦ E'.card = delThreshold k δ + 1 := (rfl)

@[simp]
theorem mem_validEdgesA1_iff {n k δ : ℕ} {E' : Finset (Sym2 (ExtVert n k δ))} :
    E' ∈ validEdgesA1 n k δ ↔ E' ⊆ yzEdges n k δ ∧ E'.card ≤ delThreshold k δ := by
  simp [validEdgesA1_def]

@[simp]
theorem mem_validEdgesA2_iff {n k δ : ℕ} {E' : Finset (Sym2 (ExtVert n k δ))} :
    E' ∈ validEdgesA2 n k δ ↔ E' ⊆ yzEdges n k δ ∧ E'.card = delThreshold k δ + 1 := by
  simp [validEdgesA2_def]

theorem validEdgesA1_nonempty (n k δ : ℕ) : (validEdgesA1 n k δ).Nonempty := ⟨∅, by simp⟩

theorem validEdgesA2_nonempty {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) : (validEdgesA2 n k δ).Nonempty := by
  have hlt : 2 * (delThreshold k δ + 1) + 1 < n - δ - 1 :=
    two_mul_floor_add_one_lt_Z hk hkδ hn
  have hle : delThreshold k δ + 1 ≤ (yzEdges n k δ).card := by
    rw [card_yzEdges]
    set m : ℕ := (k - 1) + (n - δ - 1)
    have hm : 3 ≤ m := by dsimp [m]; omega
    have hchoose : m ≤ m.choose 2 := by
      rw [Nat.choose_two_right]
      have hm1 : 2 ≤ m - 1 := by omega
      have hmul : 2 * m ≤ m * (m - 1) :=
        (Nat.mul_le_mul_right m hm1).trans_eq (mul_comm _ _)
      omega
    have hm2 : delThreshold k δ + 1 ≤ m := by dsimp [m]; omega
    exact hm2.trans hchoose
  obtain ⟨E', hsub, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨E', mem_validEdgesA2_iff.mpr ⟨hsub, hcard⟩⟩

/-- Membership of a graph `G` in the extremal family $\mathcal{A}_1(n, k, \delta)$:
`G` is isomorphic to `(extGraphA n k δ).deleteEdges (E' : Set _)` for some `E' ∈ validEdgesA1`. -/
def InFamilyA1 (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ E' ∈ validEdgesA1 n k δ,
    Nonempty (G ≃g (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ))))

/-- Membership of a graph `G` in the extremal family $\mathcal{A}_2(n, k, \delta)$:
`G` is isomorphic to `(extGraphA n k δ).deleteEdges (E' : Set _)` for some `E' ∈ validEdgesA2`. -/
def InFamilyA2 (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ E' ∈ validEdgesA2 n k δ,
    Nonempty (G ≃g (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ))))

theorem inFamilyA1_def (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) :
    InFamilyA1 n k δ G ↔ ∃ E' ∈ validEdgesA1 n k δ,
      Nonempty (G ≃g (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) := by rfl

theorem inFamilyA2_def (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) :
    InFamilyA2 n k δ G ↔ ∃ E' ∈ validEdgesA2 n k δ,
      Nonempty (G ≃g (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) := by rfl

theorem inFamilyA1_iff (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) :
    InFamilyA1 n k δ G ↔ ∃ E' ⊆ yzEdges n k δ, E'.card ≤ delThreshold k δ ∧
      Nonempty (G ≃g (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) := by
  simp [inFamilyA1_def, and_assoc]

theorem inFamilyA2_iff (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) :
    InFamilyA2 n k δ G ↔ ∃ E' ⊆ yzEdges n k δ, E'.card = delThreshold k δ + 1 ∧
      Nonempty (G ≃g (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) := by
  simp [inFamilyA2_def, and_assoc]

theorem Iso.inFamilyA1_iff {n k δ : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InFamilyA1 n k δ G ↔ InFamilyA1 n k δ H :=
  ⟨fun ⟨E', hE', ⟨f⟩⟩ ↦ ⟨E', hE', ⟨e.symm.trans f⟩⟩,
   fun ⟨E', hE', ⟨f⟩⟩ ↦ ⟨E', hE', ⟨e.trans f⟩⟩⟩

theorem Iso.inFamilyA2_iff {n k δ : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InFamilyA2 n k δ G ↔ InFamilyA2 n k δ H :=
  ⟨fun ⟨E', hE', ⟨f⟩⟩ ↦ ⟨E', hE', ⟨e.symm.trans f⟩⟩,
   fun ⟨E', hE', ⟨f⟩⟩ ↦ ⟨E', hE', ⟨e.trans f⟩⟩⟩

end Families

end Papers.arxiv_2109_07656
