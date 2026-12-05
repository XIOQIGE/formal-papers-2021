module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Mari E. Ortega, Rolito G. Eballe,
   "Harmonic Centrality in Some Graph Families", arXiv:2111.12239 (v2),
   https://arxiv.org/abs/2111.12239, DOI: https://doi.org/10.5281/zenodo.6396942. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12239.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harmonic Centrality of Complete Bipartite, Crown, Ladder, and Prism Graphs

This file formalizes closed-form formulas for the unnormalized and normalized harmonic centrality
of complete bipartite graphs $K_{m,n}$, ladder graphs $L_m = P_m \square P_2$, crown graphs
$Cr_m$, and prism graphs $Y_m = C_m \square P_2$ under standard Lean axioms.

## Main declarations

- **Complete bipartite graphs**: `rawHarmonic_completeBipartiteGraph_inl_type`,
  `rawHarmonic_completeBipartiteGraph_inr_type`,
  `harmonicCentrality_completeBipartiteGraph_inl_type`,
  `harmonicCentrality_completeBipartiteGraph_inr_type`,
  `rawHarmonic_completeBipartiteGraph_inl`, `rawHarmonic_completeBipartiteGraph_inr`,
  `harmonicCentrality_completeBipartiteGraph_inl`,
  `harmonicCentrality_completeBipartiteGraph_inr`,
  `harmonicCentrality_completeBipartiteGraph`.
- **Ladder graphs**: `rawHarmonic_ladderGraph_eq`, `rawHarmonic_ladderGraph_endpoint`,
  `rawHarmonic_ladderGraph_cast`, `harmonicCentrality_ladderGraph`,
  `harmonicCentrality_ladderGraph_oneBased`.
- **Crown graphs**: `connected_crownGraph`, `rawHarmonic_crownGraph`,
  `harmonicCentrality_crownGraph`, `harmonicCentrality_crownGraph_two_ne`,
  `harmonicCentrality_crownGraph_one_ne`.
- **Prism graphs**: `rawHarmonic_prismGraph_odd`, `rawHarmonic_prismGraph_even`,
  `harmonicCentrality_prismGraph_odd`, `harmonicCentrality_prismGraph_even`,
  `harmonicCentrality_prismGraph`.

## Source correspondence

- Theorem 3.8: `harmonicCentrality_completeBipartiteGraph`,
  `harmonicCentrality_completeBipartiteGraph_inl`, and
  `harmonicCentrality_completeBipartiteGraph_inr` (with polymorphic generalizations on
  `completeBipartiteGraph α β`), holding for all $m, n > 0$.
- Theorem 3.9: `harmonicCentrality_ladderGraph` and
  `harmonicCentrality_ladderGraph_oneBased`, holding for all $m \ge 1$.
- Theorem 3.10: `harmonicCentrality_crownGraph` on `crownGraph m` under the sharp
  connectivity hypothesis `3 ≤ m` (omitted in `1_AAMS_Harm.tex`), paired with boundary
  counterexamples `harmonicCentrality_crownGraph_two_ne` ($m = 2$, disconnected $2 K_2$ with
  centrality $1 / 3 \neq 11 / 18$) and `harmonicCentrality_crownGraph_one_ne` ($m = 1$, edgeless
  $2 K_1$ with centrality $0 \neq 1 / 3$).
- Theorem 3.11: `harmonicCentrality_prismGraph_odd`, `harmonicCentrality_prismGraph_even`,
  and unified `harmonicCentrality_prismGraph` on `prismGraph m` for `3 ≤ m`.
-/

public section

namespace Papers.arxiv_2111_12239

open SimpleGraph

/-! ### Complete Bipartite Graph $K_{m,n}$ -/

/-- Unnormalized harmonic centrality of a left-part vertex `.inl a` in
`completeBipartiteGraph α β` when the right part `β` is nonempty. -/
theorem rawHarmonic_completeBipartiteGraph_inl_type {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] (a : α) :
    (completeBipartiteGraph α β).rawHarmonic (.inl a) =
      ((Fintype.card α : ℝ) - 1) / 2 + (Fintype.card β : ℝ) := by
  classical
  rw [rawHarmonic_def, Fintype.sum_sum_type]
  have hleft : (∑ x : α, (((completeBipartiteGraph α β).dist (.inl x) (.inl a) : ℝ))⁻¹) =
      ((Fintype.card α : ℝ) - 1) / 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), dist_self, Nat.cast_zero, inv_zero,
      add_zero]
    have hcongr : ∀ x ∈ Finset.univ.erase a,
        (((completeBipartiteGraph α β).dist (.inl x) (.inl a) : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
      intro x hx
      rw [dist_completeBipartiteGraph_inl_inl_of_ne (Finset.ne_of_mem_erase hx)]
      norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, nsmul_eq_mul]
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
    ring
  have hright : (∑ y : β, (((completeBipartiteGraph α β).dist (.inr y) (.inl a) : ℝ))⁻¹) =
      (Fintype.card β : ℝ) := by
    simp
  rw [hleft, hright]

/-- Unnormalized harmonic centrality of a right-part vertex `.inr b` in
`completeBipartiteGraph α β` when the left part `α` is nonempty. -/
theorem rawHarmonic_completeBipartiteGraph_inr_type {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] (b : β) :
    (completeBipartiteGraph α β).rawHarmonic (.inr b) =
      (Fintype.card α : ℝ) + ((Fintype.card β : ℝ) - 1) / 2 := by
  classical
  rw [rawHarmonic_def, Fintype.sum_sum_type]
  have hleft : (∑ x : α, (((completeBipartiteGraph α β).dist (.inl x) (.inr b) : ℝ))⁻¹) =
      (Fintype.card α : ℝ) := by
    simp
  have hright : (∑ y : β, (((completeBipartiteGraph α β).dist (.inr y) (.inr b) : ℝ))⁻¹) =
      ((Fintype.card β : ℝ) - 1) / 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), dist_self, Nat.cast_zero, inv_zero,
      add_zero]
    have hcongr : ∀ y ∈ Finset.univ.erase b,
        (((completeBipartiteGraph α β).dist (.inr y) (.inr b) : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
      intro y hy
      rw [dist_completeBipartiteGraph_inr_inr_of_ne (Finset.ne_of_mem_erase hy)]
      norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, nsmul_eq_mul]
    have hpos : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨b⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
    ring
  rw [hleft, hright]

/-- Normalized harmonic centrality of a left-part vertex `.inl a` in
`completeBipartiteGraph α β` when the right part `β` is nonempty. -/
theorem harmonicCentrality_completeBipartiteGraph_inl_type {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] (a : α) :
    (completeBipartiteGraph α β).harmonicCentrality (.inl a) =
      ((Fintype.card α : ℝ) + 2 * (Fintype.card β : ℝ) - 1) /
        (2 * ((Fintype.card α : ℝ) + (Fintype.card β : ℝ) - 1)) := by
  rw [harmonicCentrality_def, rawHarmonic_completeBipartiteGraph_inl_type, Fintype.card_sum,
    Nat.cast_add]
  have ha : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  have hb : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hden : (Fintype.card α : ℝ) + (Fintype.card β : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Normalized harmonic centrality of a right-part vertex `.inr b` in
`completeBipartiteGraph α β` when the left part `α` is nonempty. -/
theorem harmonicCentrality_completeBipartiteGraph_inr_type {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] (b : β) :
    (completeBipartiteGraph α β).harmonicCentrality (.inr b) =
      (2 * (Fintype.card α : ℝ) + (Fintype.card β : ℝ) - 1) /
        (2 * ((Fintype.card α : ℝ) + (Fintype.card β : ℝ) - 1)) := by
  rw [harmonicCentrality_def, rawHarmonic_completeBipartiteGraph_inr_type, Fintype.card_sum,
    Nat.cast_add]
  have ha : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hb : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨b⟩
  have hden : (Fintype.card α : ℝ) + (Fintype.card β : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Unnormalized harmonic centrality of a left-part vertex `.inl i` in $K_{m,n}$ for $n > 0$. -/
theorem rawHarmonic_completeBipartiteGraph_inl {m n : ℕ} (hn : 0 < n) (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).rawHarmonic (.inl i) =
      ((m : ℝ) - 1) / 2 + (n : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using rawHarmonic_completeBipartiteGraph_inl_type (β := Fin n) i

/-- Unnormalized harmonic centrality of a right-part vertex `.inr j` in $K_{m,n}$ for $m > 0$. -/
theorem rawHarmonic_completeBipartiteGraph_inr {m n : ℕ} (hm : 0 < m) (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).rawHarmonic (.inr j) =
      (m : ℝ) + ((n : ℝ) - 1) / 2 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simpa using rawHarmonic_completeBipartiteGraph_inr_type (α := Fin m) j

/-- Normalized harmonic centrality of a left-part vertex `.inl i` in $K_{m,n}$ for $n > 0$:
$\mathcal{H}_{K_{m,n}}(u_i) = \frac{m + 2n - 1}{2(m + n - 1)}$. -/
theorem harmonicCentrality_completeBipartiteGraph_inl {m n : ℕ} (hn : 0 < n) (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).harmonicCentrality (.inl i) =
      ((m : ℝ) + 2 * (n : ℝ) - 1) / (2 * ((m : ℝ) + (n : ℝ) - 1)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using harmonicCentrality_completeBipartiteGraph_inl_type (β := Fin n) i

/-- Normalized harmonic centrality of a right-part vertex `.inr j` in $K_{m,n}$ for $m > 0$:
$\mathcal{H}_{K_{m,n}}(v_j) = \frac{2m + n - 1}{2(m + n - 1)}$. -/
theorem harmonicCentrality_completeBipartiteGraph_inr {m n : ℕ} (hm : 0 < m) (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).harmonicCentrality (.inr j) =
      (2 * (m : ℝ) + (n : ℝ) - 1) / (2 * ((m : ℝ) + (n : ℝ) - 1)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simpa using harmonicCentrality_completeBipartiteGraph_inr_type (α := Fin m) j

/-- Combined normalized harmonic centrality formulas for both partite sets of $K_{m,n}$ when
$m > 0$ and $n > 0$. -/
theorem harmonicCentrality_completeBipartiteGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∀ i : Fin m, (completeBipartiteGraph (Fin m) (Fin n)).harmonicCentrality (.inl i) =
      ((m : ℝ) + 2 * (n : ℝ) - 1) / (2 * ((m : ℝ) + (n : ℝ) - 1))) ∧
    (∀ j : Fin n, (completeBipartiteGraph (Fin m) (Fin n)).harmonicCentrality (.inr j) =
      (2 * (m : ℝ) + (n : ℝ) - 1) / (2 * ((m : ℝ) + (n : ℝ) - 1))) :=
  ⟨harmonicCentrality_completeBipartiteGraph_inl hn,
    harmonicCentrality_completeBipartiteGraph_inr hm⟩

/-! ### Ladder Graph $L_m = P_m \square P_2$ -/

/-- Summing a function of path-graph distance from `u : Fin m` over all other vertices splits
into prefix distances $1, \dots, u$ and suffix distances $1, \dots, m - 1 - u$. -/
private theorem sum_erase_pathGraph_dist {m : ℕ} (u : Fin m) (g : ℕ → ℝ) :
    ∑ x ∈ Finset.univ.erase u, g ((pathGraph m).dist x u) =
      (∑ k ∈ Finset.range u.val, g (k + 1)) +
        ∑ k ∈ Finset.range (m - 1 - u.val), g (k + 1) := by
  let Slt : Finset (Fin m) := Finset.univ.filter fun x ↦ x.val < u.val
  let Sgt : Finset (Fin m) := Finset.univ.filter fun x ↦ u.val < x.val
  have hunion : Finset.univ.erase u = Slt ∪ Sgt := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, Slt, Sgt]
    omega
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · refine (Finset.sum_bij (fun (k : ℕ) (hk : k ∈ Finset.range u.val) ↦
        (⟨u.val - 1 - k, by have := Finset.mem_range.mp hk; omega⟩ : Fin m))
      ?_ ?_ ?_ ?_).symm
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := Finset.mem_range.mp hk₁
      have h2 := Finset.mem_range.mp hk₂
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt] at hx
      refine ⟨u.val - 1 - x.val, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      dsimp only
      omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [dist_pathGraph_eq_natDist]
      have hd : Nat.dist (u.val - 1 - k) u.val = k + 1 := by
        simp only [Nat.dist]
        omega
      rw [hd]
  · refine (Finset.sum_bij (fun (k : ℕ) (hk : k ∈ Finset.range (m - 1 - u.val)) ↦
        (⟨u.val + 1 + k, by have := Finset.mem_range.mp hk; omega⟩ : Fin m))
      ?_ ?_ ?_ ?_).symm
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sgt]
      omega
    · intro k₁ _ k₂ _ heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sgt] at hx
      have hxm := x.isLt
      refine ⟨x.val - 1 - u.val, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      dsimp only
      omega
    · intro k _
      rw [dist_pathGraph_eq_natDist]
      have hd : Nat.dist (u.val + 1 + k) u.val = k + 1 := by
        simp only [Nat.dist]
        omega
      rw [hd]

private theorem sum_range_inv_add_two (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 + 1 : ℕ) : ℝ)⁻¹ =
      harmonicReal n + ((n + 1 : ℕ) : ℝ)⁻¹ - 1 := by
  have h := harmonicReal_eq_sum_range (n + 1)
  rw [Finset.sum_range_succ'] at h
  rw [harmonicReal_succ] at h
  simp only [ zero_add, Nat.cast_one, inv_one] at h
  linarith

private theorem rawHarmonic_pathGraph_local {m : ℕ} (u : Fin m) :
    (pathGraph m).rawHarmonic u = harmonicReal u.val + harmonicReal (m - 1 - u.val) := by
  rw [rawHarmonic_eq_sum_erase]
  have h := sum_erase_pathGraph_dist u (fun d : ℕ ↦ ((d : ℝ))⁻¹)
  simpa [harmonicReal_eq_sum_range] using h

/-- Unified unnormalized harmonic centrality of any vertex `(u, j)` in the ladder graph
`ladderGraph m`. -/
theorem rawHarmonic_ladderGraph_eq {m : ℕ} (u : Fin m) (j : Fin 2) :
    (ladderGraph m).rawHarmonic (u, j) =
      2 * (harmonicReal u.val + harmonicReal (m - 1 - u.val)) +
        ((u.val + 1 : ℕ) : ℝ)⁻¹ + ((m - u.val : ℕ) : ℝ)⁻¹ - 1 := by
  have hm : 1 ≤ m := Nat.one_le_of_lt u.isLt
  have hconn : (pathGraph m).Connected := connected_pathGraph.mpr (by omega)
  rw [ladderGraph_eq_boxProd_top, rawHarmonic_boxProd_fin_two hconn, rawHarmonic_pathGraph_local]
  have hshift := sum_erase_pathGraph_dist u (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)⁻¹)
  rw [hshift, sum_range_inv_add_two, sum_range_inv_add_two]
  have hsub : m - 1 - u.val + 1 = m - u.val := by
    have hu := u.isLt
    omega
  rw [hsub]
  ring

/-- Unnormalized harmonic centrality of an endpoint rung vertex (`u.val = 0` or `u.val = m - 1`)
in `ladderGraph m`: $\mathcal{R}_{L_m}(u, v_j) = 2 H_{m-1} + \frac{1}{m}$. -/
theorem rawHarmonic_ladderGraph_endpoint {m : ℕ} {u : Fin m}
    (hu : u.val = 0 ∨ u.val = m - 1) (j : Fin 2) :
    (ladderGraph m).rawHarmonic (u, j) = 2 * harmonicReal (m - 1) + (m : ℝ)⁻¹ := by
  rw [rawHarmonic_ladderGraph_eq]
  have hlt := u.isLt
  rcases hu with h0 | hlast
  · rw [h0]
    simp only [Nat.sub_zero, zero_add, harmonicReal_zero, Nat.cast_one, inv_one]
    ring
  · have hsub1 : m - 1 - u.val = 0 := by omega
    have hsub2 : m - u.val = 1 := by omega
    have hadd : u.val + 1 = m := by omega
    rw [hsub1, hsub2, hadd, hlast]
    simp only [harmonicReal_zero, add_zero, Nat.cast_one, inv_one]
    ring

/-- Real-cast form of the unnormalized harmonic centrality of `(u, j)` in `ladderGraph m`. -/
theorem rawHarmonic_ladderGraph_cast {m : ℕ} (u : Fin m) (j : Fin 2) :
    (ladderGraph m).rawHarmonic (u, j) =
      2 * (harmonicReal u.val + harmonicReal (m - 1 - u.val)) +
        1 / ((u.val : ℝ) + 1) + 1 / ((m : ℝ) - (u.val : ℝ)) - 1 := by
  rw [rawHarmonic_ladderGraph_eq]
  have hle : u.val ≤ m := u.isLt.le
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle, one_div]

/-- Normalized harmonic centrality of any vertex `(u, j)` in `ladderGraph m`
($L_m = P_m \square P_2$), splitting into endpoint rungs (`u.val = 0 ∨ u.val = m - 1`) and
interior rungs. -/
theorem harmonicCentrality_ladderGraph {m : ℕ} (u : Fin m) (j : Fin 2) :
    (ladderGraph m).harmonicCentrality (u, j) =
      if u.val = 0 ∨ u.val = m - 1 then
        (1 / (2 * (m : ℝ) - 1)) * (2 * harmonicReal (m - 1) + 1 / (m : ℝ))
      else
        (1 / (2 * (m : ℝ) - 1)) *
          (2 * (harmonicReal u.val + harmonicReal (m - 1 - u.val)) +
            1 / ((u.val : ℝ) + 1) + 1 / ((m : ℝ) - (u.val : ℝ)) - 1) := by
  rw [harmonicCentrality_def, card_ladderGraph_verts, Nat.cast_mul, Nat.cast_ofNat]
  split_ifs with hu
  · rw [rawHarmonic_ladderGraph_endpoint hu]
    simp only [one_div]
    ring
  · rw [rawHarmonic_ladderGraph_cast]
    ring

/-- Normalized harmonic centrality of `(u_i, v_j)` in `ladderGraph m` written in $1$-based path
indexing $1 \le i \le m$. -/
theorem harmonicCentrality_ladderGraph_oneBased {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (j : Fin 2) :
    (ladderGraph m).harmonicCentrality (⟨i - 1, by omega⟩, j) =
      if i = 1 ∨ i = m then
        (1 / (2 * (m : ℝ) - 1)) * (2 * harmonicReal (m - 1) + 1 / (m : ℝ))
      else
        (1 / (2 * (m : ℝ) - 1)) *
          (2 * (harmonicReal (i - 1) + harmonicReal (m - i)) +
            1 / (i : ℝ) + 1 / ((m : ℝ) - (i : ℝ) + 1) - 1) := by
  rw [harmonicCentrality_ladderGraph]
  have hcond : (i - 1 = 0 ∨ i - 1 = m - 1) ↔ (i = 1 ∨ i = m) := by omega
  have hsub : m - 1 - (i - 1) = m - i := by omega
  have hi_cast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
    rw [Nat.cast_sub hi1, Nat.cast_one, sub_add_cancel]
  have hm_cast : (m : ℝ) - ((i - 1 : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) + 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
    ring
  simp only [hcond, hsub, hi_cast, hm_cast]

/-! ### Crown Graph $Cr_m$ and Small-$m$ Counterexamples -/

private theorem exists_fin_ne_ne {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
  by_cases h0 : (⟨0, by omega⟩ : Fin m) ≠ i ∧ (⟨0, by omega⟩ : Fin m) ≠ j
  · exact ⟨⟨0, by omega⟩, h0⟩
  · by_cases h1 : (⟨1, by omega⟩ : Fin m) ≠ i ∧ (⟨1, by omega⟩ : Fin m) ≠ j
    · exact ⟨⟨1, by omega⟩, h1⟩
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;>
        simp only [ne_eq, Fin.ext_iff, not_and_or, not_not] at h0 h1 ⊢ <;> omega

private theorem crownGraph_walk_fst_eq_iff_even {m : ℕ} {x y : Fin 2 × Fin m}
    (p : (crownGraph m).Walk x y) : x.1 = y.1 ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    have huv1 : u.1 ≠ v.1 := (crownGraph_adj.mp huv).1
    have hvw : (u.1 = w.1) ↔ ¬ (v.1 = w.1) := by
      generalize u.1 = a, v.1 = b, w.1 = c at huv1 ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    rw [Walk.length_cons, Nat.even_add_one, hvw, ih]

private theorem dist_crownGraph_same_part_of_ne {m : ℕ} (hm : 3 ≤ m) (b : Fin 2)
    {i j : Fin m} (hij : j ≠ i) :
    (crownGraph m).dist (b, j) (b, i) = 2 := by
  obtain ⟨k, hkj, hki⟩ := exists_fin_ne_ne hm j i
  have hb : b ≠ 1 - b := by fin_cases b <;> decide
  have hadj1 : (crownGraph m).Adj (b, j) (1 - b, k) :=
    crownGraph_adj.mpr ⟨hb, hkj.symm⟩
  have hadj2 : (crownGraph m).Adj (1 - b, k) (b, i) :=
    crownGraph_adj.mpr ⟨hb.symm, hki⟩
  have hle : (crownGraph m).dist (b, j) (b, i) ≤ 2 := by
    simpa using dist_le (Walk.cons hadj1 (Walk.cons hadj2 Walk.nil))
  have hne : (b, j) ≠ (b, i) := fun h ↦ hij (Prod.mk.inj h).2
  have hnadj : ¬ (crownGraph m).Adj (b, j) (b, i) := by simp
  have hgt : 1 < (crownGraph m).dist (b, j) (b, i) :=
    (hadj1.reachable.trans hadj2.reachable).one_lt_dist_of_ne_of_not_adj hne hnadj
  omega

private theorem dist_crownGraph_opp_part_same_idx {m : ℕ} (hm : 3 ≤ m) {b c : Fin 2}
    (hbc : c ≠ b) (i : Fin m) :
    (crownGraph m).dist (c, i) (b, i) = 3 := by
  obtain ⟨j, hji, _⟩ := exists_fin_ne_ne hm i i
  obtain ⟨k, hki, hkj⟩ := exists_fin_ne_ne hm i j
  have hadj1 : (crownGraph m).Adj (c, i) (b, j) := crownGraph_adj.mpr ⟨hbc, hji.symm⟩
  have hadj2 : (crownGraph m).Adj (b, j) (c, k) := crownGraph_adj.mpr ⟨hbc.symm, hkj.symm⟩
  have hadj3 : (crownGraph m).Adj (c, k) (b, i) := crownGraph_adj.mpr ⟨hbc, hki⟩
  let w₀ : (crownGraph m).Walk (c, i) (b, i) :=
    Walk.cons hadj1 (Walk.cons hadj2 (Walk.cons hadj3 Walk.nil))
  have hle : (crownGraph m).dist (c, i) (b, i) ≤ 3 := by simpa [w₀] using dist_le w₀
  obtain ⟨p, hp⟩ := w₀.reachable.exists_walk_length_eq_dist
  have hodd : ¬ Even p.length := (crownGraph_walk_fst_eq_iff_even p).not.mp hbc
  have hlen1 : p.length ≠ 1 := by
    intro h1
    cases p with
    | nil => simp at h1
    | @cons _ z _ hxz q =>
      cases q with
      | nil => exact (crownGraph_adj.mp hxz).2 rfl
      | cons _ _ => simp at h1
  have hlen0 : p.length ≠ 0 := by intro h0; rw [h0] at hodd; exact hodd Even.zero
  have hlen2 : p.length ≠ 2 := by intro h2; rw [h2] at hodd; exact hodd ⟨1, rfl⟩
  omega

/-- For `3 ≤ m`, the crown graph `crownGraph m` is connected. -/
theorem connected_crownGraph {m : ℕ} (hm : 3 ≤ m) : (crownGraph m).Connected where
  preconnected x y := by
    have hreach (z : Fin 2 × Fin m) :
        (crownGraph m).Reachable z (0, ⟨0, by omega⟩) := by
      rcases z with ⟨c, j⟩
      let i₀ : Fin m := ⟨0, by omega⟩
      by_cases hc : c = 0
      · subst hc
        rcases eq_or_ne j i₀ with rfl | hj
        · exact Reachable.refl _
        · have hd := dist_crownGraph_same_part_of_ne hm 0 hj
          exact Reachable.of_dist_ne_zero (by rw [hd]; decide)
      · rcases eq_or_ne j i₀ with rfl | hj
        · have hd := dist_crownGraph_opp_part_same_idx hm hc i₀
          exact Reachable.of_dist_ne_zero (by rw [hd]; decide)
        · exact Adj.reachable (crownGraph_adj.mpr ⟨hc, hj⟩)
    exact (hreach x).trans (hreach y).symm
  nonempty := ⟨(0, ⟨0, by omega⟩)⟩

/-- For `3 ≤ m`, every vertex of `crownGraph m` has unnormalized harmonic centrality
$\frac{9m - 7}{6}$. -/
theorem rawHarmonic_crownGraph {m : ℕ} (hm : 3 ≤ m) (u : Fin 2 × Fin m) :
    (crownGraph m).rawHarmonic u = (9 * (m : ℝ) - 7) / 6 := by
  rcases u with ⟨b, i⟩
  rw [rawHarmonic_def, Fintype.sum_prod_type]
  have hpart_same (b' : Fin 2) :
      (∑ j : Fin m, (((crownGraph m).dist (b', j) (b', i) : ℝ))⁻¹) = ((m : ℝ) - 1) / 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), dist_self, Nat.cast_zero, inv_zero,
      add_zero]
    have hcongr : ∀ j ∈ Finset.univ.erase i,
        (((crownGraph m).dist (b', j) (b', i) : ℝ))⁻¹ = (2 : ℝ)⁻¹ := fun j hj ↦ by
      rw [dist_crownGraph_same_part_of_ne hm b' (Finset.ne_of_mem_erase hj)]; norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  have hpart_opp (c b' : Fin 2) (hcb : c ≠ b') :
      (∑ j : Fin m, (((crownGraph m).dist (c, j) (b', i) : ℝ))⁻¹) =
        ((m : ℝ) - 1) + (3 : ℝ)⁻¹ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      dist_crownGraph_opp_part_same_idx hm hcb i]
    have hcongr : ∀ j ∈ Finset.univ.erase i,
        (((crownGraph m).dist (c, j) (b', i) : ℝ))⁻¹ = 1 := fun j hj ↦ by
      rw [dist_eq_one_iff_adj.mpr (crownGraph_adj.mpr ⟨hcb, Finset.ne_of_mem_erase hj⟩)]
      norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    norm_num
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl
  · rw [Fin.sum_univ_two, hpart_same 0, hpart_opp 1 0 (by decide)]; ring
  · rw [Fin.sum_univ_two, hpart_opp 0 1 (by decide), hpart_same 1]; ring

/-- For `3 ≤ m`, every vertex of `crownGraph m` ($Cr_m$) has normalized harmonic centrality
$\mathcal{H}_{Cr_m}(u) = \frac{9m - 7}{12m - 6}$. -/
theorem harmonicCentrality_crownGraph {m : ℕ} (hm : 3 ≤ m) (u : Fin 2 × Fin m) :
    (crownGraph m).harmonicCentrality u = (9 * (m : ℝ) - 7) / (12 * (m : ℝ) - 6) := by
  rw [harmonicCentrality_def, rawHarmonic_crownGraph hm, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, div_div]
  congr 1; ring

private theorem crownGraph_two_walk_eq_iff {x y : Fin 2 × Fin 2}
    (p : (crownGraph 2).Walk x y) : (x.1 = x.2) ↔ (y.1 = y.2) := by
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have hstep : (a.1 = a.2) ↔ (b.1 = b.2) := by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp_all
    exact hstep.trans ih

/-- At `m = 2`, `crownGraph 2` consists of two disjoint edges ($2 K_2$), so every vertex has
normalized harmonic centrality `1 / 3`, refuting the formula `(9 * 2 - 7) / (12 * 2 - 6) = 11 / 18`
when `3 ≤ m` is omitted. -/
theorem harmonicCentrality_crownGraph_two_ne (u : Fin 2 × Fin 2) :
    (crownGraph 2).harmonicCentrality u = 1 / 3 ∧
      (crownGraph 2).harmonicCentrality u ≠ (9 * (2 : ℝ) - 7) / (12 * (2 : ℝ) - 6) := by
  have hval : (crownGraph 2).harmonicCentrality u = 1 / 3 := by
    rw [harmonicCentrality_def, rawHarmonic_def, Fintype.sum_prod_type]
    have hunreach (x w : Fin 2 × Fin 2) (hx : ¬ ((x.1 = x.2) ↔ (w.1 = w.2))) :
        (crownGraph 2).dist x w = 0 := by
      by_contra hne
      obtain ⟨p⟩ := Reachable.of_dist_ne_zero hne
      exact hx (crownGraph_two_walk_eq_iff p)
    rcases u with ⟨b, i⟩
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hb with rfl | rfl <;> rcases hi with rfl | rfl <;>
      simp only [Fin.sum_univ_two, Fintype.card_prod, Fintype.card_fin]
    · rw [dist_self, hunreach (0, 1) (0, 0) (by decide), hunreach (1, 0) (0, 0) (by decide),
        dist_eq_one_iff_adj.mpr (by simp)]; norm_num
    · rw [hunreach (0, 0) (0, 1) (by decide), dist_self, dist_eq_one_iff_adj.mpr (by simp),
        hunreach (1, 1) (0, 1) (by decide)]; norm_num
    · rw [hunreach (0, 0) (1, 0) (by decide), dist_eq_one_iff_adj.mpr (by simp), dist_self,
        hunreach (1, 1) (1, 0) (by decide)]; norm_num
    · rw [dist_eq_one_iff_adj.mpr (by simp), hunreach (0, 1) (1, 1) (by decide),
        hunreach (1, 0) (1, 1) (by decide), dist_self]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- At `m = 1`, `crownGraph 1` is edgeless ($2 K_1$), so every vertex has normalized harmonic
centrality `0`, refuting `(9 * 1 - 7) / (12 * 1 - 6) = 1 / 3`. -/
theorem harmonicCentrality_crownGraph_one_ne (u : Fin 2 × Fin 1) :
    (crownGraph 1).harmonicCentrality u = 0 ∧
      (crownGraph 1).harmonicCentrality u ≠ (9 * (1 : ℝ) - 7) / (12 * (1 : ℝ) - 6) := by
  have hbot : crownGraph 1 = ⊥ := (crownGraph_eq_bot_iff 1).mpr le_rfl
  have hval : (crownGraph 1).harmonicCentrality u = 0 := by
    rw [hbot, harmonicCentrality_bot]
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

/-! ### Prism Graph $Y_m = C_m \square P_2$ -/

/-- Reindexing the sum of a function of `cycleGraph m` distance from `u : Fin m` over all
`x ≠ u` onto `Finset.Icc 1 (m - 1)` via circular distance `min k (m - k)`. -/
private theorem sum_erase_cycleGraph_dist {m : ℕ} (hm : 3 ≤ m) (u : Fin m) (g : ℕ → ℝ) :
    ∑ x ∈ Finset.univ.erase u, g ((cycleGraph m).dist x u) =
      ∑ k ∈ Finset.Icc 1 (m - 1), g (min k (m - k)) := by
  have : NeZero m := ⟨by omega⟩
  have hshift : ∑ x ∈ Finset.univ.erase u, g ((cycleGraph m).dist x u) =
      ∑ y ∈ Finset.univ.erase (0 : Fin m), g (min y.val (-y).val) := by
    refine Finset.sum_bij (fun x _ ↦ x - u) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.ne_of_mem_erase hx), Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ heq
      exact sub_left_inj.mp heq
    · intro y hy
      refine ⟨y + u, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, add_sub_cancel_right y u⟩
      intro heq
      have hy0 : y = 0 := by
        have := congrArg (· - u) heq
        simpa using this
      exact (Finset.ne_of_mem_erase hy) hy0
    · intro x _
      rw [dist_cycleGraph, cycleDist_def]
      have hneg : -(x - u) = u - x := by abel
      rw [hneg, Nat.min_comm]
  rw [hshift]
  refine (Finset.sum_bij (fun (k : ℕ) (hk : k ∈ Finset.Icc 1 (m - 1)) ↦
      (⟨k, by have := Finset.mem_Icc.mp hk; omega⟩ : Fin m)) ?_ ?_ ?_ ?_).symm
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hv := congrArg Fin.val h0
    simp at hv
    omega
  · intro k₁ _ k₂ _ heq
    exact congrArg Fin.val heq
  · intro y hy
    have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
    have hypos : 1 ≤ y.val := by
      have : y.val ≠ 0 := fun h ↦ hy0 (Fin.ext h)
      omega
    have hylt := y.isLt
    refine ⟨y.val, Finset.mem_Icc.mpr ⟨hypos, by omega⟩, Fin.ext rfl⟩
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    let y : Fin m := ⟨k, by omega⟩
    have hy0 : y ≠ 0 := by
      intro h0
      have hv := congrArg Fin.val h0
      simp [y] at hv
      omega
    have hneg : (-y).val = m - k := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ (hy0 h).elim)]
    change g (min k (m - k)) = g (min y.val (-y).val)
    rw [hneg]

private theorem sum_Icc_min_odd (r : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (2 * r), g (min k (2 * r + 1 - k)) =
      2 * ∑ k ∈ Finset.Icc 1 r, g k := by
  have hunion : Finset.Icc 1 (2 * r) = Finset.Icc 1 r ∪ Finset.Icc (r + 1) (2 * r) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (2 * r)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_Icc] at ha hb
    omega
  rw [hunion, Finset.sum_union hdisj]
  have h1 : ∑ k ∈ Finset.Icc 1 r, g (min k (2 * r + 1 - k)) = ∑ k ∈ Finset.Icc 1 r, g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [Nat.min_eq_left (by omega)]
  have h2 : ∑ k ∈ Finset.Icc (r + 1) (2 * r), g (min k (2 * r + 1 - k)) =
      ∑ j ∈ Finset.Icc 1 r, g j := by
    refine Finset.sum_bij (fun k _ ↦ 2 * r + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1' := Finset.mem_Icc.mp hk₁
      have h2' := Finset.mem_Icc.mp hk₂
      omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      refine ⟨2 * r + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [Nat.min_eq_right (by omega)]
  rw [h1, h2, two_mul]

private theorem sum_Icc_min_even {r : ℕ} (hr : 1 ≤ r) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (2 * r - 1), g (min k (2 * r - k)) =
      2 * (∑ k ∈ Finset.Icc 1 r, g k) - g r := by
  have hunion1 : Finset.Icc 1 (2 * r - 1) =
      Finset.Icc 1 r ∪ Finset.Icc (r + 1) (2 * r - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (2 * r - 1)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_Icc] at ha hb
    omega
  rw [hunion1, Finset.sum_union hdisj1]
  have hleft : ∑ k ∈ Finset.Icc 1 r, g (min k (2 * r - k)) = ∑ k ∈ Finset.Icc 1 r, g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [Nat.min_eq_left (by omega)]
  have hright : ∑ k ∈ Finset.Icc (r + 1) (2 * r - 1), g (min k (2 * r - k)) =
      ∑ j ∈ Finset.Icc 1 (r - 1), g j := by
    refine Finset.sum_bij (fun k _ ↦ 2 * r - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1' := Finset.mem_Icc.mp hk₁
      have h2' := Finset.mem_Icc.mp hk₂
      omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      refine ⟨2 * r - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [Nat.min_eq_right (by omega)]
  have htop : ∑ k ∈ Finset.Icc 1 r, g k = (∑ k ∈ Finset.Icc 1 (r - 1), g k) + g r := by
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    simpa using Finset.sum_Icc_succ_top (a := 1) (b := t) (by omega) g
  rw [hleft, hright, htop]
  ring

private theorem sum_Icc_inv_add_one (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 r, ((k + 1 : ℕ) : ℝ)⁻¹ =
      harmonicReal r + ((r + 1 : ℕ) : ℝ)⁻¹ - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), ih, harmonicReal_succ]
    ring

/-- Unnormalized harmonic centrality of any vertex in `prismGraph m` ($Y_m = C_m \square P_2$)
when $m \ge 3$ is odd: $\mathcal{R}_{Y_m}(v) = 4 H_{(m-1)/2} - \frac{m - 3}{m + 1}$. -/
theorem rawHarmonic_prismGraph_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (v : Fin m × Fin 2) :
    (prismGraph m).rawHarmonic v =
      4 * harmonicReal ((m - 1) / 2) - ((m : ℝ) - 3) / ((m : ℝ) + 1) := by
  rcases v with ⟨u, j⟩
  obtain ⟨r, rfl⟩ := hodd
  have hconn : (cycleGraph (2 * r + 1)).Connected := connected_cycleGraph (by omega)
  rw [prismGraph_eq_boxProd_top, rawHarmonic_boxProd_fin_two hconn, rawHarmonic_eq_sum_erase]
  have hV1 := sum_erase_cycleGraph_dist hm u (fun d : ℕ ↦ ((d : ℝ))⁻¹)
  have hV2 := sum_erase_cycleGraph_dist hm u (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)⁻¹)
  have hsub : 2 * r + 1 - 1 = 2 * r := by omega
  have hdiv : 2 * r / 2 = r := by omega
  rw [hV1, hV2, hsub, hdiv,
    sum_Icc_min_odd r (fun d : ℕ ↦ ((d : ℝ))⁻¹),
    sum_Icc_min_odd r (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)⁻¹),
    ← harmonicReal_eq_sum_Icc, sum_Icc_inv_add_one]
  push_cast
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hden1 : (r : ℝ) + 1 ≠ 0 := by linarith
  have hden2 : 2 * (r : ℝ) + 1 + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Unnormalized harmonic centrality of any vertex in `prismGraph m` ($Y_m = C_m \square P_2$)
when $m \ge 3$ is even:
$\mathcal{R}_{Y_m}(v) = 4 H_{m/2} + \frac{2}{m + 2} - \frac{m + 2}{m}$. -/
theorem rawHarmonic_prismGraph_even {m : ℕ} (hm : 3 ≤ m) (heven : Even m) (v : Fin m × Fin 2) :
    (prismGraph m).rawHarmonic v =
      4 * harmonicReal (m / 2) + 2 / ((m : ℝ) + 2) - ((m : ℝ) + 2) / (m : ℝ) := by
  rcases v with ⟨u, j⟩
  obtain ⟨r, hr⟩ := heven
  have hm_eq : m = 2 * r := by omega
  subst hm_eq
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hconn : (cycleGraph (2 * r)).Connected := connected_cycleGraph (by omega)
  rw [prismGraph_eq_boxProd_top, rawHarmonic_boxProd_fin_two hconn, rawHarmonic_eq_sum_erase]
  have hV1 := sum_erase_cycleGraph_dist hm u (fun d : ℕ ↦ ((d : ℝ))⁻¹)
  have hV2 := sum_erase_cycleGraph_dist hm u (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)⁻¹)
  have hdiv : 2 * r / 2 = r := by omega
  rw [hV1, hV2, hdiv,
    sum_Icc_min_even hr1 (fun d : ℕ ↦ ((d : ℝ))⁻¹),
    sum_Icc_min_even hr1 (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)⁻¹),
    ← harmonicReal_eq_sum_Icc, sum_Icc_inv_add_one]
  push_cast
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hden1 : (r : ℝ) ≠ 0 := by linarith
  have hden2 : (r : ℝ) + 1 ≠ 0 := by linarith
  have hden3 : 2 * (r : ℝ) + 2 ≠ 0 := by linarith
  have hden4 : 2 * (r : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- Normalized harmonic centrality of any vertex in `prismGraph m` ($Y_m = C_m \square P_2$)
when $m \ge 3$ is odd. -/
theorem harmonicCentrality_prismGraph_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (v : Fin m × Fin 2) :
    (prismGraph m).harmonicCentrality v =
      (1 / (2 * (m : ℝ) - 1)) *
        (4 * harmonicReal ((m - 1) / 2) - ((m : ℝ) - 3) / ((m : ℝ) + 1)) := by
  rw [harmonicCentrality_def, rawHarmonic_prismGraph_odd hm hodd, card_prismGraph_verts,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Normalized harmonic centrality of any vertex in `prismGraph m` ($Y_m = C_m \square P_2$)
when $m \ge 3$ is even. -/
theorem harmonicCentrality_prismGraph_even {m : ℕ} (hm : 3 ≤ m) (heven : Even m)
    (v : Fin m × Fin 2) :
    (prismGraph m).harmonicCentrality v =
      (1 / (2 * (m : ℝ) - 1)) *
        (4 * harmonicReal (m / 2) + 2 / ((m : ℝ) + 2) - ((m : ℝ) + 2) / (m : ℝ)) := by
  rw [harmonicCentrality_def, rawHarmonic_prismGraph_even hm heven, card_prismGraph_verts,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Unified piecewise normalized harmonic centrality of any vertex in `prismGraph m`
($Y_m = C_m \square P_2$) for $m \ge 3$, branching on the parity of $m$. -/
theorem harmonicCentrality_prismGraph {m : ℕ} (hm : 3 ≤ m) (v : Fin m × Fin 2) :
    (prismGraph m).harmonicCentrality v =
      if Odd m then
        (1 / (2 * (m : ℝ) - 1)) *
          (4 * harmonicReal ((m - 1) / 2) - ((m : ℝ) - 3) / ((m : ℝ) + 1))
      else
        (1 / (2 * (m : ℝ) - 1)) *
          (4 * harmonicReal (m / 2) + 2 / ((m : ℝ) + 2) - ((m : ℝ) + 2) / (m : ℝ)) := by
  split_ifs with hodd
  · exact harmonicCentrality_prismGraph_odd hm hodd v
  · exact harmonicCentrality_prismGraph_even hm (Nat.not_odd_iff_even.mp hodd) v

end Papers.arxiv_2111_12239
