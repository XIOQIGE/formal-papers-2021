module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.Defs

/-!
# Construction and Tree Structure of $\widetilde{S}_{\beta, k}$

This module constructs the tree family $\widetilde{S}_{\beta, k}$ ($\beta \ge 1$, $k \ge 1$) from
Section 5.3 of Richard C. Tillquist, Rafael M. Frongillo, and Manuel E. Lladser, *Truncated Metric
Dimension for Finite Graphs* (`arXiv:2106.14314v1`), and proves its basic combinatorial and
tree-structural properties:

1. **Bridge and sub-branch lengths**:
   `Papers.arxiv_2106_14314.tildeStarBridgeLen` ($L(1) = 2$ and $L(k) = k$ for $k \ge 2$) and
   `Papers.arxiv_2106_14314.tildeStarSubBranchLen` ($k - \max(i, L(k) - i)$).
2. **Vertex type and exact order**:
   `Papers.arxiv_2106_14314.TildeStarVert`, `Papers.arxiv_2106_14314.tildeStarVertEquiv`,
   `Papers.arxiv_2106_14314.instFintypeTildeStarVert`,
   `Papers.arxiv_2106_14314.sum_tildeStarSubBranchLen` ($\lfloor k^2 / 4 \rfloor$ for $k \ge 2$),
   `Papers.arxiv_2106_14314.card_tildeStarVert` ($3\beta$ for $k = 1$ and
   $1 + \beta(k + 1) + (\beta - 1)(k - 1 + \lfloor k^2 / 4 \rfloor)$ for $k \ge 2$), and
   `Papers.arxiv_2106_14314.card_tildeStarVert_one_counterexample`.
3. **Rooted parent, depth, and tree structure**:
   `Papers.arxiv_2106_14314.tildeStarParent`, `Papers.arxiv_2106_14314.tildeStarDepth`,
   `Papers.arxiv_2106_14314.tildeStarDepth_parent`, `Papers.arxiv_2106_14314.tildeStarTree`,
   and `Papers.arxiv_2106_14314.isTree_tildeStarTree`.

## Main declarations

* `Papers.arxiv_2106_14314.tildeStarBridgeLen`,
  `Papers.arxiv_2106_14314.tildeStarSubBranchLen`,
  `Papers.arxiv_2106_14314.TildeStarVert`,
  `Papers.arxiv_2106_14314.tildeStarVertEquiv`,
  `Papers.arxiv_2106_14314.instFintypeTildeStarVert`.
* `Papers.arxiv_2106_14314.sum_tildeStarSubBranchLen`,
  `Papers.arxiv_2106_14314.card_tildeStarVert`,
  `Papers.arxiv_2106_14314.card_tildeStarVert_one_counterexample`.
* `Papers.arxiv_2106_14314.tildeStarParent`, `Papers.arxiv_2106_14314.tildeStarDepth`,
  `Papers.arxiv_2106_14314.tildeStarDepth_parent`,
  `Papers.arxiv_2106_14314.tildeStarTree`, `Papers.arxiv_2106_14314.isTree_tildeStarTree`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Section 5.3 (``) $\widetilde{S}_{\beta, k}$ construction and order
    $\widetilde{s}(\beta, k)$: `Papers.arxiv_2106_14314.tildeStarBridgeLen`,
    `Papers.arxiv_2106_14314.tildeStarSubBranchLen`,
    `Papers.arxiv_2106_14314.TildeStarVert`, `Papers.arxiv_2106_14314.tildeStarParent`,
    `Papers.arxiv_2106_14314.tildeStarDepth`, `Papers.arxiv_2106_14314.tildeStarTree`,
    `Papers.arxiv_2106_14314.isTree_tildeStarTree`,
    `Papers.arxiv_2106_14314.sum_tildeStarSubBranchLen`,
    `Papers.arxiv_2106_14314.card_tildeStarVert`,
    `Papers.arxiv_2106_14314.card_tildeStarVert_one_counterexample`.

## Formalization Notes

* Section 5.3 vertex-count display for $\widetilde{S}_{\beta, k}$: the prose explicitly specifies
  connecting $r_j$ ($j \ge 2$) to $r_1$ by a path of length $k + 1$ when $k = 1$ (contributing
  $1$ internal vertex per branch) and length $k$ when $k \ge 2$ (contributing $k - 1$ internal
  vertices). The displayed formula $\widetilde{s}(\beta, k) = 1 + \beta(k + 1) + (\beta - 1)(k - 1
  + \lfloor k^2 / 4 \rfloor)$ substitutes $k - 1 = 0$ instead of $1$ when $k = 1$, giving
  $1 + 2\beta$ instead of $3\beta$ (e.g. $5$ vs. $6$ at $\beta = 2, k = 1$). The formula holds
  verbatim for all $k \ge 2$ and $\beta \ge 1$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Bridge Lengths, Vertices, and Cardinality of $\widetilde{S}_{\beta, k}$ -/

section TildeStarDefs

/-- Path length $L(k)$ between $r_1$ and $r_j$ ($j \ge 2$) in $\widetilde{S}_{\beta, k}$:
$2$ when $k = 1$, and $k$ when $k \ge 2$. -/
def tildeStarBridgeLen (k : ℕ) : ℕ := if k = 1 then 2 else k

/-- Definitional expansion of `Papers.arxiv_2106_14314.tildeStarBridgeLen`. -/
theorem tildeStarBridgeLen_def (k : ℕ) :
    tildeStarBridgeLen k = if k = 1 then 2 else k := by rfl

@[simp, grind =]
theorem tildeStarBridgeLen_one : tildeStarBridgeLen 1 = 2 := by rfl

/-- For `k ≠ 1`, the bridge path length `tildeStarBridgeLen k` equals `k`. -/
theorem tildeStarBridgeLen_of_ne_one {k : ℕ} (hk : k ≠ 1) : tildeStarBridgeLen k = k := by
  simp [tildeStarBridgeLen_def, hk]

/-- Length of the pendant path attached at the $i$-th internal vertex ($1 \le i < L(k)$) on the
bridge between $r_1$ and $r_j$: $k - \max\{i, L(k) - i\}$. -/
def tildeStarSubBranchLen (k i : ℕ) : ℕ :=
  k - max i (tildeStarBridgeLen k - i)

/-- Definitional expansion of `Papers.arxiv_2106_14314.tildeStarSubBranchLen`. -/
theorem tildeStarSubBranchLen_def (k i : ℕ) :
    tildeStarSubBranchLen k i = k - max i (tildeStarBridgeLen k - i) := by rfl

/-- Vertex type of the tree $\widetilde{S}_{\beta, k}$ ($\beta \ge 1$, $k \ge 1$):
- `hub j`: the resolving landmark $r_{j + 1}$ for $j \in \mathrm{Fin}\,\beta$;
- `pendant0 d`: the $d$-th vertex ($1 \le d \le k + 1$, indexed by `Fin (k + 1)` as `d - 1`) on
  the length-$(k + 1)$ pendant path from $r_1$;
- `pendant j d`: the $d$-th vertex ($1 \le d \le k$, indexed by `Fin k` as `d - 1`) on the
  length-$k$ pendant path from $r_{j + 2}$ for $j \in \mathrm{Fin}\,(\beta - 1)$;
- `bridge j i`: the $i$-th internal vertex ($1 \le i \le L(k) - 1$, indexed by
  `i : Fin (tildeStarBridgeLen k - 1)` as `i.val + 1`) on the path of length $L(k)$ between
  $r_1$ and $r_{j + 2}$;
- `branch j i d`: the $d$-th vertex ($1 \le d \le k - \max(i + 1, L(k) - (i + 1))$) on the
  pendant branch attached to `bridge j i`. -/
inductive TildeStarVert (β k : ℕ) : Type
  /-- Resolving landmark vertex $r_{j + 1}$ for $j \in \mathrm{Fin}\,\beta$. -/
  | hub : Fin β → TildeStarVert β k
  /-- Vertex on the length-$(k + 1)$ pendant path attached to $r_1$. -/
  | pendant0 : Fin (k + 1) → TildeStarVert β k
  /-- Vertex on the length-$k$ pendant path attached to $r_{j + 2}$. -/
  | pendant : Fin (β - 1) → Fin k → TildeStarVert β k
  /-- Internal vertex on the bridge path between $r_1$ and $r_{j + 2}$. -/
  | bridge : Fin (β - 1) → Fin (tildeStarBridgeLen k - 1) → TildeStarVert β k
  /-- Vertex on the pendant sub-branch attached to `bridge j i`. -/
  | branch : Fin (β - 1) → (i : Fin (tildeStarBridgeLen k - 1)) →
      Fin (tildeStarSubBranchLen k (i.val + 1)) → TildeStarVert β k
  deriving DecidableEq

/-- Equivalence between `TildeStarVert β k` and an explicit finite sum type. -/
def tildeStarVertEquiv (β k : ℕ) :
    TildeStarVert β k ≃
      Fin β ⊕ Fin (k + 1) ⊕ (Fin (β - 1) × Fin k) ⊕
      (Fin (β - 1) × Fin (tildeStarBridgeLen k - 1)) ⊕
      (Fin (β - 1) × Σ i : Fin (tildeStarBridgeLen k - 1),
        Fin (tildeStarSubBranchLen k (i.val + 1))) where
  toFun
    | .hub j => .inl j
    | .pendant0 d => .inr (.inl d)
    | .pendant j d => .inr (.inr (.inl (j, d)))
    | .bridge j i => .inr (.inr (.inr (.inl (j, i))))
    | .branch j i d => .inr (.inr (.inr (.inr (j, ⟨i, d⟩))))
  invFun
    | .inl j => .hub j
    | .inr (.inl d) => .pendant0 d
    | .inr (.inr (.inl (j, d))) => .pendant j d
    | .inr (.inr (.inr (.inl (j, i)))) => .bridge j i
    | .inr (.inr (.inr (.inr (j, ⟨i, d⟩)))) => .branch j i d
  left_inv := fun v ↦ by cases v <;> rfl
  right_inv := fun x ↦ by
    rcases x with j | d | ⟨j, d⟩ | ⟨j, i⟩ | ⟨j, ⟨i, d⟩⟩ <;> rfl

@[simp, grind =]
theorem tildeStarVertEquiv_hub (β k : ℕ) (j : Fin β) :
    tildeStarVertEquiv β k (.hub j) = .inl j := by rfl

@[simp, grind =]
theorem tildeStarVertEquiv_pendant0 (β k : ℕ) (d : Fin (k + 1)) :
    tildeStarVertEquiv β k (.pendant0 d) = .inr (.inl d) := by rfl

@[simp, grind =]
theorem tildeStarVertEquiv_pendant (β k : ℕ) (j : Fin (β - 1)) (d : Fin k) :
    tildeStarVertEquiv β k (.pendant j d) = .inr (.inr (.inl (j, d))) := by rfl

@[simp, grind =]
theorem tildeStarVertEquiv_bridge (β k : ℕ) (j : Fin (β - 1))
    (i : Fin (tildeStarBridgeLen k - 1)) :
    tildeStarVertEquiv β k (.bridge j i) = .inr (.inr (.inr (.inl (j, i)))) := by rfl

@[simp, grind =]
theorem tildeStarVertEquiv_branch (β k : ℕ) (j : Fin (β - 1))
    (i : Fin (tildeStarBridgeLen k - 1)) (d : Fin (tildeStarSubBranchLen k (i.val + 1))) :
    tildeStarVertEquiv β k (.branch j i d) = .inr (.inr (.inr (.inr (j, ⟨i, d⟩)))) := by rfl

@[simp, grind =]
theorem tildeStarVertEquiv_symm_inl (β k : ℕ) (j : Fin β) :
    (tildeStarVertEquiv β k).symm (.inl j) = .hub j := by rfl

@[simp, grind =]
theorem tildeStarVertEquiv_symm_inr_inl (β k : ℕ) (d : Fin (k + 1)) :
    (tildeStarVertEquiv β k).symm (.inr (.inl d)) = .pendant0 d := by rfl

@[simp, grind =]
theorem tildeStarVertEquiv_symm_inr_inr_inl (β k : ℕ) (p : Fin (β - 1) × Fin k) :
    (tildeStarVertEquiv β k).symm (.inr (.inr (.inl p))) = .pendant p.1 p.2 := by rfl

@[simp, grind =]
theorem tildeStarVertEquiv_symm_inr_inr_inr_inl (β k : ℕ)
    (p : Fin (β - 1) × Fin (tildeStarBridgeLen k - 1)) :
    (tildeStarVertEquiv β k).symm (.inr (.inr (.inr (.inl p)))) = .bridge p.1 p.2 := by rfl

@[simp, grind =]
theorem tildeStarVertEquiv_symm_inr_inr_inr_inr (β k : ℕ)
    (p : Fin (β - 1) × Σ i : Fin (tildeStarBridgeLen k - 1),
      Fin (tildeStarSubBranchLen k (i.val + 1))) :
    (tildeStarVertEquiv β k).symm (.inr (.inr (.inr (.inr p)))) =
      .branch p.1 p.2.1 p.2.2 := by rfl

/-- Finite vertex type instance for `Papers.arxiv_2106_14314.TildeStarVert`. -/
instance instFintypeTildeStarVert (β k : ℕ) : Fintype (TildeStarVert β k) :=
  Fintype.ofEquiv _ (tildeStarVertEquiv β k).symm

/-- Arithmetic sum of sub-branch lengths along a single bridge for $k \ge 2$:
$\sum_{i = 1}^{k - 1} (k - \max(i, k - i)) = \lfloor k^2 / 4 \rfloor$. -/
theorem sum_tildeStarSubBranchLen {k : ℕ} (hk : 2 ≤ k) :
    ∑ i : Fin (tildeStarBridgeLen k - 1), tildeStarSubBranchLen k (i.val + 1) = k ^ 2 / 4 := by
  have hL : tildeStarBridgeLen k = k := tildeStarBridgeLen_of_ne_one (by omega)
  have hsum_eq : ∑ i : Fin (tildeStarBridgeLen k - 1), tildeStarSubBranchLen k (i.val + 1) =
      ∑ i ∈ Finset.range (k - 1), (k - max (i + 1) (k - (i + 1))) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ tildeStarSubBranchLen k (m + 1))]
    simp only [tildeStarSubBranchLen_def, hL]
  rw [hsum_eq]
  clear hsum_eq hL
  suffices h : ∀ n : ℕ, 2 ≤ n →
      ∑ i ∈ Finset.range (n - 1), (n - max (i + 1) (n - (i + 1))) = n ^ 2 / 4 from h k hk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hgt2
    · decide
    · rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hgt3
      · decide
      · set m := n - 2
        have hm2 : 2 ≤ m := by omega
        have hn_eq : n = m + 2 := by omega
        rw [hn_eq]
        have hih := ih m (by omega) hm2
        have hrange : m + 2 - 1 = (m - 1) + 2 := by omega
        rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ']
        have hfirst : m + 2 - max (0 + 1) (m + 2 - (0 + 1)) = 1 := by omega
        have hlast : m + 2 - max ((m - 1 + 1) + 1) (m + 2 - ((m - 1 + 1) + 1)) = 1 := by omega
        rw [hfirst, hlast]
        have hmid : ∑ i ∈ Finset.range (m - 1),
            (m + 2 - max (i + 1 + 1) (m + 2 - (i + 1 + 1))) =
            ∑ i ∈ Finset.range (m - 1), ((m - max (i + 1) (m - (i + 1))) + 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi; omega
        rw [hmid, Finset.sum_add_distrib, hih, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one]
        have hsq : (m + 2) ^ 2 = m ^ 2 + 4 * (m + 1) := by ring
        rw [hsq, show m ^ 2 + 4 * (m + 1) = m ^ 2 + (m + 1) * 4 by ring,
          Nat.add_mul_div_right _ _ (by omega)]
        omega

/-- Exact vertex count of $\widetilde{S}_{\beta, k}$ for $\beta \ge 1$ and $k \ge 1$:
- For $k \ge 2$: $1 + \beta(k + 1) + (\beta - 1)(k - 1 + \lfloor k^2 / 4 \rfloor)$.
- For $k = 1$: $3\beta$. -/
theorem card_tildeStarVert {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) :
    Fintype.card (TildeStarVert β k) =
      if k = 1 then 3 * β
      else 1 + β * (k + 1) + (β - 1) * (k - 1 + k ^ 2 / 4) := by
  have hcard : Fintype.card (TildeStarVert β k) =
      β + (k + 1) + (β - 1) * k + (β - 1) * (tildeStarBridgeLen k - 1) +
        (β - 1) * ∑ i : Fin (tildeStarBridgeLen k - 1), tildeStarSubBranchLen k (i.val + 1) := by
    rw [Fintype.card_congr (tildeStarVertEquiv β k)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    ring
  rw [hcard]
  split_ifs with hk1
  · subst hk1
    have hL : tildeStarBridgeLen 1 = 2 := rfl
    have hsum : ∑ i : Fin (tildeStarBridgeLen 1 - 1), tildeStarSubBranchLen 1 (i.val + 1) = 0 := by
      decide
    rw [hsum, hL]
    omega
  · have hk2 : 2 ≤ k := by omega
    have hL : tildeStarBridgeLen k = k := tildeStarBridgeLen_of_ne_one hk1
    rw [sum_tildeStarSubBranchLen hk2, hL]
    have hβ_eq : β = (β - 1) + 1 := by omega
    nlinarith

/-- When $k = 1$ and $\beta = 2$, the tree $\widetilde{S}_{2, 1}$ has $6$ vertices (since the
bridge between $r_1$ and $r_2$ has length $k + 1 = 2$, adding $1$ internal vertex), whereas the
unified polynomial expression $1 + \beta(k + 1) + (\beta - 1)(k - 1 + \lfloor k^2 / 4 \rfloor)$
evaluates to $5$. -/
theorem card_tildeStarVert_one_counterexample :
    Fintype.card (TildeStarVert 2 1) = 6 ∧
      1 + 2 * (1 + 1) + (2 - 1) * (1 - 1 + 1 ^ 2 / 4) = 5 := by
  rw [card_tildeStarVert (by omega) (by omega)]
  decide

/-! ### Rooted Parent, Depth, and Tree Structure -/

/-- Rooted parent function on `TildeStarVert β k` rooted at `hub ⟨0, _⟩` ($r_1$). -/
def tildeStarParent {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) :
    TildeStarVert β k → Option (TildeStarVert β k)
  | .hub j =>
      if h : j.val = 0 then none
      else some (.bridge ⟨j.val - 1, by omega⟩
        ⟨tildeStarBridgeLen k - 2, by simp only [tildeStarBridgeLen_def]; split_ifs <;> omega⟩)
  | .pendant0 d =>
      if d.val = 0 then some (.hub ⟨0, by omega⟩)
      else some (.pendant0 ⟨d.val - 1, by omega⟩)
  | .pendant j d =>
      if d.val = 0 then some (.hub ⟨j.val + 1, by omega⟩)
      else some (.pendant j ⟨d.val - 1, by omega⟩)
  | .bridge j i =>
      if i.val = 0 then some (.hub ⟨0, by omega⟩)
      else some (.bridge j ⟨i.val - 1, by omega⟩)
  | .branch j i d =>
      if d.val = 0 then some (.bridge j i)
      else some (.branch j i ⟨d.val - 1, by omega⟩)

/-- Definitional expansion of `Papers.arxiv_2106_14314.tildeStarParent`. -/
theorem tildeStarParent_def {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) (v : TildeStarVert β k) :
    tildeStarParent hβ hk v = match v with
      | .hub j =>
          if h : j.val = 0 then none
          else some (.bridge ⟨j.val - 1, by omega⟩
            ⟨tildeStarBridgeLen k - 2, by
              simp only [tildeStarBridgeLen_def]; split_ifs <;> omega⟩)
      | .pendant0 d =>
          if d.val = 0 then some (.hub ⟨0, by omega⟩)
          else some (.pendant0 ⟨d.val - 1, by omega⟩)
      | .pendant j d =>
          if d.val = 0 then some (.hub ⟨j.val + 1, by omega⟩)
          else some (.pendant j ⟨d.val - 1, by omega⟩)
      | .bridge j i =>
          if i.val = 0 then some (.hub ⟨0, by omega⟩)
          else some (.bridge j ⟨i.val - 1, by omega⟩)
      | .branch j i d =>
          if d.val = 0 then some (.bridge j i)
          else some (.branch j i ⟨d.val - 1, by omega⟩) := by
  cases v <;> rfl

@[simp, grind =]
theorem tildeStarParent_hub {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) (j : Fin β) :
    tildeStarParent hβ hk (.hub j) =
      if h : j.val = 0 then none
      else some (.bridge ⟨j.val - 1, by omega⟩
        ⟨tildeStarBridgeLen k - 2, by
          simp only [tildeStarBridgeLen_def]; split_ifs <;> omega⟩) := by rfl

@[simp, grind =]
theorem tildeStarParent_pendant0 {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) (d : Fin (k + 1)) :
    tildeStarParent hβ hk (.pendant0 d) =
      if d.val = 0 then some (.hub ⟨0, by omega⟩)
      else some (.pendant0 ⟨d.val - 1, by omega⟩) := by rfl

@[simp, grind =]
theorem tildeStarParent_pendant {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) (j : Fin (β - 1))
    (d : Fin k) :
    tildeStarParent hβ hk (.pendant j d) =
      if d.val = 0 then some (.hub ⟨j.val + 1, by omega⟩)
      else some (.pendant j ⟨d.val - 1, by omega⟩) := by rfl

@[simp, grind =]
theorem tildeStarParent_bridge {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) (j : Fin (β - 1))
    (i : Fin (tildeStarBridgeLen k - 1)) :
    tildeStarParent hβ hk (.bridge j i) =
      if i.val = 0 then some (.hub ⟨0, by omega⟩)
      else some (.bridge j ⟨i.val - 1, by omega⟩) := by rfl

@[simp, grind =]
theorem tildeStarParent_branch {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) (j : Fin (β - 1))
    (i : Fin (tildeStarBridgeLen k - 1)) (d : Fin (tildeStarSubBranchLen k (i.val + 1))) :
    tildeStarParent hβ hk (.branch j i d) =
      if d.val = 0 then some (.bridge j i)
      else some (.branch j i ⟨d.val - 1, by omega⟩) := by rfl

/-- Exact depth (distance to the root $r_1 = \mathrm{hub}\,0$) of every vertex in
$\widetilde{S}_{\beta, k}$. -/
def tildeStarDepth {β k : ℕ} : TildeStarVert β k → ℕ
  | .hub j => if j.val = 0 then 0 else tildeStarBridgeLen k
  | .pendant0 d => d.val + 1
  | .pendant _ d => tildeStarBridgeLen k + d.val + 1
  | .bridge _ i => i.val + 1
  | .branch _ i d => (i.val + 1) + (d.val + 1)

/-- Definitional expansion of `Papers.arxiv_2106_14314.tildeStarDepth`. -/
theorem tildeStarDepth_def {β k : ℕ} (v : TildeStarVert β k) :
    tildeStarDepth v = match v with
      | .hub j => if j.val = 0 then 0 else tildeStarBridgeLen k
      | .pendant0 d => d.val + 1
      | .pendant _ d => tildeStarBridgeLen k + d.val + 1
      | .bridge _ i => i.val + 1
      | .branch _ i d => (i.val + 1) + (d.val + 1) := by
  cases v <;> rfl

@[simp, grind =]
theorem tildeStarDepth_hub {β k : ℕ} (j : Fin β) :
    tildeStarDepth (k := k) (.hub j) = if j.val = 0 then 0 else tildeStarBridgeLen k := by rfl

@[simp, grind =]
theorem tildeStarDepth_pendant0 {β k : ℕ} (d : Fin (k + 1)) :
    tildeStarDepth (β := β) (.pendant0 d) = d.val + 1 := by rfl

@[simp, grind =]
theorem tildeStarDepth_pendant {β k : ℕ} (j : Fin (β - 1)) (d : Fin k) :
    tildeStarDepth (.pendant j d) = tildeStarBridgeLen k + d.val + 1 := by rfl

@[simp, grind =]
theorem tildeStarDepth_bridge {β k : ℕ} (j : Fin (β - 1))
    (i : Fin (tildeStarBridgeLen k - 1)) :
    tildeStarDepth (.bridge j i) = i.val + 1 := by rfl

@[simp, grind =]
theorem tildeStarDepth_branch {β k : ℕ} (j : Fin (β - 1))
    (i : Fin (tildeStarBridgeLen k - 1)) (d : Fin (tildeStarSubBranchLen k (i.val + 1))) :
    tildeStarDepth (.branch j i d) = (i.val + 1) + (d.val + 1) := by rfl

/-- The parent of every non-root vertex strictly decreases `tildeStarDepth` by `1`. -/
theorem tildeStarDepth_parent {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k)
    (v p : TildeStarVert β k) (hp : tildeStarParent hβ hk v = some p) :
    tildeStarDepth p + 1 = tildeStarDepth v := by
  cases v with
  | hub j =>
    simp only [tildeStarParent_hub] at hp
    split_ifs at hp with hj
    cases hp
    simp only [tildeStarDepth_bridge, tildeStarDepth_hub, hj, ↓reduceIte]
    simp only [tildeStarBridgeLen_def]
    split_ifs <;> omega
  | pendant0 d =>
    simp only [tildeStarParent_pendant0] at hp
    split_ifs at hp with hd
    · cases hp; simp [hd]
    · cases hp; simp only [tildeStarDepth_pendant0]; omega
  | pendant j d =>
    simp only [tildeStarParent_pendant] at hp
    split_ifs at hp with hd
    · cases hp; simp [hd]
    · cases hp; simp only [tildeStarDepth_pendant]; omega
  | bridge j i =>
    simp only [tildeStarParent_bridge] at hp
    split_ifs at hp with hi
    · cases hp; simp [hi]
    · cases hp; simp only [tildeStarDepth_bridge]; omega
  | branch j i d =>
    simp only [tildeStarParent_branch] at hp
    split_ifs at hp with hd
    · cases hp; simp [hd]
    · cases hp; simp only [tildeStarDepth_branch]; omega

/-- The tree $\widetilde{S}_{\beta, k}$ ($\beta \ge 1$, $k \ge 1$) constructed as the undirected
parent-child graph of `tildeStarParent hβ hk`. -/
def tildeStarTree {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) : SimpleGraph (TildeStarVert β k) where
  Adj u v := tildeStarParent hβ hk u = some v ∨ tildeStarParent hβ hk v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with h | h <;> have := tildeStarDepth_parent hβ hk v v h <;> omega⟩

/-- Definitional expansion of the adjacency relation of
`Papers.arxiv_2106_14314.tildeStarTree`. -/
theorem tildeStarTree_def {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) :
    (tildeStarTree hβ hk).Adj =
      fun u v ↦ tildeStarParent hβ hk u = some v ∨ tildeStarParent hβ hk v = some u := by rfl

/-- Adjacency characterization of `Papers.arxiv_2106_14314.tildeStarTree`. -/
@[simp, grind =]
theorem tildeStarTree_adj {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) (u v : TildeStarVert β k) :
    (tildeStarTree hβ hk).Adj u v ↔
      tildeStarParent hβ hk u = some v ∨ tildeStarParent hβ hk v = some u := Iff.rfl

/-- The graph $\widetilde{S}_{\beta, k}$ is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_tildeStarTree {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) :
    (tildeStarTree hβ hk).IsTree := by
  let root : TildeStarVert β k := .hub ⟨0, by omega⟩
  have : Nonempty (TildeStarVert β k) := ⟨root⟩
  have hnone_iff : ∀ v : TildeStarVert β k, tildeStarParent hβ hk v = none ↔ v = root := by
    intro v; cases v with
    | hub j =>
      simp only [tildeStarParent_hub, root]
      split_ifs with h <;> simp [Fin.ext_iff, h]
    | pendant0 d => simp only [tildeStarParent_pendant0, root]; split_ifs <;> simp
    | pendant j d => simp only [tildeStarParent_pendant, root]; split_ifs <;> simp
    | bridge j i => simp only [tildeStarParent_bridge, root]; split_ifs <;> simp
    | branch j i d => simp only [tildeStarParent_branch, root]; split_ifs <;> simp
  have hreach_root : ∀ v : TildeStarVert β k, (tildeStarTree hβ hk).Reachable v root := by
    intro v
    suffices h : ∀ d : ℕ, ∀ x : TildeStarVert β k, tildeStarDepth x = d →
        (tildeStarTree hβ hk).Reachable x root from h (tildeStarDepth v) v rfl
    intro d
    induction d with
    | zero =>
      intro x hx
      cases hp : tildeStarParent hβ hk x with
      | none => rw [(hnone_iff x).mp hp]
      | some p => have := tildeStarDepth_parent hβ hk x p hp; omega
    | succ d ih =>
      intro x hx
      cases hp : tildeStarParent hβ hk x with
      | none => rw [(hnone_iff x).mp hp]
      | some p =>
        have hdp := tildeStarDepth_parent hβ hk x p hp
        exact (Adj.reachable ((tildeStarTree_adj hβ hk x p).mpr (Or.inl hp))).trans
          (ih p (by omega))
  have hconn : (tildeStarTree hβ hk).Connected :=
    ⟨fun u v ↦ (hreach_root u).trans (hreach_root v).symm⟩
  have hacyc : (tildeStarTree hβ hk).IsAcyclic := by
    intro v c hc
    obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image c.support.toFinset tildeStarDepth
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
    let c' := c.rotate w hw
    have hc' : c'.IsCycle := hc.rotate hw
    have hpar_of_adj : ∀ u ∈ c.support, (tildeStarTree hβ hk).Adj w u →
        tildeStarParent hβ hk w = some u := by
      intro u hu hadj
      rcases (tildeStarTree_adj hβ hk w u).mp hadj with h | h
      · exact h
      · have hd := tildeStarDepth_parent hβ hk u w h
        have hle := hw_max u (List.mem_toFinset.mpr hu)
        omega
    have hsnd_mem : c'.snd ∈ c.support :=
      (c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support 1)
    have hpen_mem : c'.penultimate ∈ c.support :=
      (c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support (c'.length - 1))
    have h1 := hpar_of_adj c'.snd hsnd_mem (c'.adj_snd hc'.not_nil)
    have h2 := hpar_of_adj c'.penultimate hpen_mem (c'.adj_penultimate hc'.not_nil).symm
    exact hc'.snd_ne_penultimate (Option.some.inj (h1.symm.trans h2))
  exact ⟨hconn, hacyc⟩

end TildeStarDefs

end Papers.arxiv_2106_14314
