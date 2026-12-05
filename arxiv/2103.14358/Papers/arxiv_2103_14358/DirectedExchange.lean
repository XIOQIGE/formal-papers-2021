module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, János Pach, Dömötör
   Pálvölgyi, "Exchange properties of finite set-systems", arXiv:2103.14358v3,
   https://arxiv.org/abs/2103.14358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2103_14358.Basic

/-!
# Directed Exchange, Recursive Tree Embeddings, and Subexponential Lower Bounds

This module formalizes Section 3 and the main lower bound for directed-exchange set-systems from
*Exchange properties of finite set-systems* (Frankl, Pach, and Pálvölgyi) under standard Lean
axioms inside `namespace Papers.arxiv_2103_14358`. Given an atomic set-system `ℱ` on a finite
ground type `α` satisfying `HasDirectedExchange`, we prove the single-step branching extension
lemma, construct the recursive `s`-ary tree embedding of depth `t` into `ℱ` on
`Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)`, deduce the exact non-asymptotic sum-of-powers
cardinality bound `∑ i ∈ range (t + 1), s ^ i ≤ #ℱ`, and derive both the sharp base-`n` /
`1 / √2` asymptotic bound and the `1 / 2` asymptotic formulations, together with non-vacuity
witnesses on `Fin 6`.

## Main declarations (in `Papers.arxiv_2103_14358`)

1. **Branching extension step**:
   - `mul_add_choose_two_le_of_sq_div_two_add_mul_le`: sufficient real quadratic inequality
     `(t : ℝ) ^ 2 / 2 + (t : ℝ) * (s : ℝ) ≤ (Fintype.card α : ℝ) →
     t * s + t.choose 2 ≤ Fintype.card α`.
   - `exists_disjoint_card_eq_forall_insert_mem`: for any `F ∈ ℱ` and `Z : Finset α` with
     `F ⊆ Z`, `#F < t`, and `#Z ≤ (t - 1) * s`, there exists an `s`-element subset `S` disjoint
     from `Z` whose single-element extensions of `F` all lie in `ℱ`.
2. **Recursive `s`-ary tree construction and exact cardinality bounds**:
   - `card_sigma_fin_arrow_fin`: cardinality `∑ i ∈ range (t + 1), s ^ i` of the `s`-ary
     tree carrier `Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)`.
   - `directedTreeSet`, `directedTreeBranch`, `directedTreeAncUnion`:
     recursive root-to-node edge-label set `F(v)`, internal-node branching set `X(v)`, and strict
     ancestor union `Z(v)` on `Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)`, together with
     `directedTreeSet_zero`, `directedTreeAncUnion_zero`, `directedTreeAncUnion_succ`,
     `directedTreeAncUnion_eq_biUnion`, `directedTreeSet_prefix_subset`,
     `directedTreeSet_prefix_ssubset`, `directedTreeSet_mem`, `card_directedTreeSet`,
     `directedTreeSet_subset_directedTreeAncUnion`, `card_directedTreeAncUnion`,
     `card_directedTreeBranch`, `disjoint_directedTreeBranch_directedTreeAncUnion`,
     `insert_mem_of_mem_directedTreeBranch`, `exists_embedding_directedTreeBranch_snoc`, and
     `directedTreeSet_injective`.
   - `sum_pow_le_card_of_hasDirectedExchange` and `pow_le_card_of_hasDirectedExchange`: exact
     non-asymptotic bounds `∑ i ∈ range (t + 1), s ^ i ≤ #ℱ` and `s ^ t ≤ #ℱ`.
3. **Asymptotic parameter choice and subexponential lower bounds**:
   - `directedBranching` (`⌊√n / (log₂ n)^2⌋₊`), `directedTreeDepth`
     (`⌊(1 - 1 / log₂ n) * √(2n)⌋₊`), and `eventually_sq_div_two_add_mul_directedBranching_le`.
   - Sharp bounds: `eventually_rpow_sqrt_and_two_rpow_inv_sqrt_two_sub_le_card` and
     `exists_tendsto_zero_eventually_rpow_sqrt_half_add_le_card`.
   - `1 / 2` bounds: `eventually_two_rpow_half_sub_le_card_of_hasDirectedExchange`,
     `eventually_two_rpow_half_le_card_of_hasDirectedExchange`, and
     `exists_tendsto_zero_eventually_two_rpow_half_add_le_card`.
4. **Non-vacuity witnesses on `Fin 6`**:
   - `seven_le_card_of_hasDirectedExchange_fin_six` and
     `exists_proper_hasDirectedExchange_fin_six`.

## Source correspondence

From `main.tex` (`arXiv:2103.14358v3`):

* Section 1 (Theorem 2, lines 175–177):
  `eventually_two_rpow_half_sub_le_card_of_hasDirectedExchange`,
  `eventually_two_rpow_half_le_card_of_hasDirectedExchange`,
  `exists_tendsto_zero_eventually_two_rpow_half_add_le_card`.
* Section 3 (`s`-ary tree construction, lines 261–274):
  `card_sigma_fin_arrow_fin`, `directedTreeSet`, `directedTreeBranch`, `directedTreeAncUnion`,
  `directedTreeSet_prefix_ssubset`, `directedTreeSet_injective`.
* Section 3 (Lemma 3.1, lines 324–346):
  `exists_disjoint_card_eq_forall_insert_mem`, `mul_add_choose_two_le_of_sq_div_two_add_mul_le`.
* Section 3 (asymptotic bound, lines 349–351):
  `directedBranching`, `directedTreeDepth`,
  `eventually_sq_div_two_add_mul_directedBranching_le`,
  `sum_pow_le_card_of_hasDirectedExchange`, `pow_le_card_of_hasDirectedExchange`,
  `eventually_rpow_sqrt_and_two_rpow_inv_sqrt_two_sub_le_card`,
  `exists_tendsto_zero_eventually_rpow_sqrt_half_add_le_card`.
-/

public section

namespace Papers.arxiv_2103_14358

open Finset

/-! ### 1. Branching Extension Step -/

section ExtensionStep

private lemma mul_add_choose_two_le_nat_of_sq_div_two_add_mul_le {s t n : ℕ}
    (h : (t : ℝ) ^ 2 / 2 + (t : ℝ) * (s : ℝ) ≤ (n : ℝ)) :
    t * s + t.choose 2 ≤ n := by
  have hchoose_nat : 2 * t.choose 2 ≤ t ^ 2 := by
    rw [Nat.choose_two_right]
    calc
      2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le (t * (t - 1)) 2
      _ ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      _ = t ^ 2 := (sq t).symm
  have hchoose_real : (t.choose 2 : ℝ) ≤ (t : ℝ) ^ 2 / 2 := by
    have hcast : (2 : ℝ) * (t.choose 2 : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast hchoose_nat
    linarith
  have hsum : ((t * s + t.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact_mod_cast hsum

/-- Sufficient real quadratic condition for the discrete capacity bound
`t * s + t.choose 2 ≤ Fintype.card α`. -/
theorem mul_add_choose_two_le_of_sq_div_two_add_mul_le {α : Type*} [Fintype α] {s t : ℕ}
    (h : (t : ℝ) ^ 2 / 2 + (t : ℝ) * (s : ℝ) ≤ (Fintype.card α : ℝ)) :
    t * s + t.choose 2 ≤ Fintype.card α :=
  mul_add_choose_two_le_nat_of_sq_div_two_add_mul_le h

/-- In an atomic finite set-system `ℱ` on `α` satisfying directed exchange, if `1 ≤ t` and
`t * s + t.choose 2 ≤ Fintype.card α`, then for every `F ∈ ℱ` and excluded set `Z` with `F ⊆ Z`,
`#F < t`, and `#Z ≤ (t - 1) * s`, there exists an `s`-element subset `S` disjoint from `Z` such
that `insert x F ∈ ℱ` for every `x ∈ S`. -/
theorem exists_disjoint_card_eq_forall_insert_mem {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    {F Z : Finset α} (hF : F ∈ ℱ) (hFZ : F ⊆ Z) (hFcard : #F < t)
    (hZcard : #Z ≤ (t - 1) * s) :
    ∃ S : Finset α, Disjoint S Z ∧ #S = s ∧ ∀ x ∈ S, insert x F ∈ ℱ := by
  let Y : Finset α := (univ \ Z).filter fun y ↦ insert y F ∉ ℱ
  have hY : #Y ≤ t.choose 2 := by
    by_contra! hlt
    obtain ⟨B, hB, hBY, hBt⟩ :=
      exists_mem_subset_card_eq_of_choose_two_lt ht hlt hatom hex.hasWeakExchange
    have hdisj : Disjoint F B := disjoint_left.mpr fun x hxF hxB ↦ by
      have hxY : x ∈ Y := hBY hxB
      rw [mem_filter, mem_sdiff] at hxY
      exact hxY.1.2 (hFZ hxF)
    obtain ⟨b, hbB, hbF⟩ := hatom.exists_insert_of_hasDirectedExchange_of_card_lt
      hex hF hB hdisj (hBt ▸ hFcard)
    exact (mem_filter.mp (hBY hbB)).2 hbF
  let W : Finset α := (univ \ Z) \ Y
  have hWcard_eq : #W = Fintype.card α - #Z - #Y := by
    rw [card_sdiff_of_subset (filter_subset _ _), card_sdiff_of_subset (subset_univ Z), card_univ]
  have hts : (t - 1) * s + s = t * s := by
    cases t with
    | zero => omega
    | succ _ => simp [Nat.succ_mul]
  obtain ⟨S, hSW, hScard⟩ := exists_subset_card_eq (s := W) (n := s) (by omega)
  refine ⟨S, disjoint_left.mpr fun x hxS hxZ ↦ ?_, hScard, fun x hxS ↦ ?_⟩
  · have hxW : x ∈ W := hSW hxS
    rw [mem_sdiff, mem_sdiff] at hxW
    exact hxW.1.2 hxZ
  · have hxW : x ∈ W := hSW hxS
    rw [mem_sdiff] at hxW
    by_contra hxnot
    exact hxW.2 (mem_filter.mpr ⟨hxW.1, hxnot⟩)

end ExtensionStep

/-! ### 2. Recursive `s`-ary Tree Construction and Exact Sum-of-Powers Bound -/

section TreeEmbedding

/-- The total number of nodes in the complete `s`-ary tree of depth `t`, modeled as
`Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)`, equals `∑ i ∈ range (t + 1), s ^ i`. -/
theorem card_sigma_fin_arrow_fin (s t : ℕ) :
    Fintype.card (Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) = ∑ i ∈ range (t + 1), s ^ i := by
  simp [Fintype.card_sigma, Fin.sum_univ_eq_sum_range]

private lemma exists_branchEmb_of_exists_finset {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {s : ℕ} {F Z : Finset α}
    (h : ∃ S : Finset α, Disjoint S Z ∧ #S = s ∧ ∀ x ∈ S, insert x F ∈ ℱ) :
    ∃ e : Fin s ↪ α, Disjoint (univ.map e) Z ∧ ∀ c : Fin s, insert (e c) F ∈ ℱ := by
  obtain ⟨S, hdisj, hcard, hmem⟩ := h
  let eqv : Fin s ≃ ↥S := Fintype.equivOfCardEq (by simp [hcard])
  let e : Fin s ↪ α := eqv.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have hmap : univ.map e = S := by
    ext x
    simp only [e, mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨by rintro ⟨c, rfl⟩; exact (eqv c).2, fun hx ↦ ⟨eqv.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨e, hmap.symm ▸ hdisj, fun c ↦ hmem (e c) ?_⟩
  rw [← hmap]
  exact mem_map_of_mem e (mem_univ c)

private noncomputable def chooseBranchEmb? {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s : ℕ) (F Z : Finset α) : Option (Fin s ↪ α) :=
  @dite (Option (Fin s ↪ α))
    (∃ e : Fin s ↪ α, Disjoint (univ.map e) Z ∧ ∀ c : Fin s, insert (e c) F ∈ ℱ)
    (Classical.propDecidable _) (fun h ↦ some (Classical.choose h)) (fun _ ↦ none)

private lemma chooseBranchEmb?_eq_some {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {s : ℕ} {F Z : Finset α}
    (h : ∃ e : Fin s ↪ α, Disjoint (univ.map e) Z ∧ ∀ c : Fin s, insert (e c) F ∈ ℱ) :
    ∃ e : Fin s ↪ α,
      chooseBranchEmb? ℱ s F Z = some e ∧
        Disjoint (univ.map e) Z ∧ ∀ c : Fin s, insert (e c) F ∈ ℱ := by
  refine ⟨Classical.choose h, ?_, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
  unfold chooseBranchEmb?
  split_ifs
  rfl

private noncomputable def treePair {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s : ℕ) : ∀ l : ℕ, (Fin l → Fin s) → Finset α × Finset α
  | 0, _ => (∅, ∅)
  | l + 1, w =>
    let p := treePair ℱ s l (Fin.init w)
    match chooseBranchEmb? ℱ s p.1 p.2 with
    | some e => (insert (e (w (Fin.last l))) p.1, p.2 ∪ univ.map e)
    | none => p

private noncomputable def rawBranch {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s l : ℕ) (w : Fin l → Fin s) : Finset α :=
  let p := treePair ℱ s l w
  match chooseBranchEmb? ℱ s p.1 p.2 with
  | some e => univ.map e
  | none => ∅

/-- The edge-label set `F(v)` assigned to a node `v` of the depth-`t` `s`-ary tree
`Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)` by recursive directed-exchange extension from `∅`. -/
noncomputable def directedTreeSet {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s t : ℕ)
    (v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) : Finset α :=
  (treePair ℱ s (v.1 : ℕ) v.2).1

/-- At the root of the depth-`t` `s`-ary tree (`l = 0`), `directedTreeSet` equals `∅`. -/
@[simp]
theorem directedTreeSet_zero {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s t : ℕ) (w : Fin ((0 : Fin (t + 1)) : ℕ) → Fin s) :
    directedTreeSet ℱ s t ⟨0, w⟩ = ∅ := by
  change (treePair ℱ s ((0 : Fin (t + 1)) : ℕ) w).1 = ∅
  generalize hw : ((0 : Fin (t + 1)) : ℕ) = n at w
  have hn : n = 0 := hw.symm.trans (Fin.val_zero (t + 1))
  subst hn; rfl

/-- The union `Z(v) = ⋃_{u < v} X(u)` of branching sets along all strict ancestors of `v` in the
depth-`t` `s`-ary tree. -/
noncomputable def directedTreeAncUnion {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s t : ℕ)
    (v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) : Finset α :=
  (treePair ℱ s (v.1 : ℕ) v.2).2

/-- At the root of the depth-`t` `s`-ary tree (`l = 0`), `directedTreeAncUnion` equals `∅`. -/
@[simp]
theorem directedTreeAncUnion_zero {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s t : ℕ) (w : Fin ((0 : Fin (t + 1)) : ℕ) → Fin s) :
    directedTreeAncUnion ℱ s t ⟨0, w⟩ = ∅ := by
  change (treePair ℱ s ((0 : Fin (t + 1)) : ℕ) w).2 = ∅
  generalize hw : ((0 : Fin (t + 1)) : ℕ) = n at w
  have hn : n = 0 := hw.symm.trans (Fin.val_zero (t + 1))
  subst hn; rfl

/-- The branching subset `X(v)` of `α` assigned to a node `v` of the depth-`t` `s`-ary tree. -/
noncomputable def directedTreeBranch {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s t : ℕ)
    (v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) : Finset α :=
  rawBranch ℱ s (v.1 : ℕ) v.2

private lemma castLE_eq_init {s l : ℕ} (w : Fin (l + 1) → Fin s) (h : l ≤ l + 1) :
    (fun i : Fin l ↦ w (Fin.castLE h i)) = Fin.init w := by
  funext i; rfl

private lemma castLE_castSucc_eq_init_castLE {s l : ℕ} (w : Fin (l + 1) → Fin s)
    (k : Fin l) (h₁ : (k.castSucc : ℕ) ≤ l + 1) (h₂ : (k : ℕ) ≤ l) :
    (fun i : Fin (k : ℕ) ↦ w (Fin.castLE h₁ i)) =
      (fun i : Fin (k : ℕ) ↦ Fin.init w (Fin.castLE h₂ i)) := by
  funext i; rfl

private lemma rawSet_prefix_subset {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s : ℕ) :
    ∀ {l k : ℕ} (hk : k ≤ l) (w : Fin l → Fin s),
      (treePair ℱ s k (fun i ↦ w (Fin.castLE hk i))).1 ⊆ (treePair ℱ s l w).1
  | 0, k, hk, w => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact Subset.rfl
  | l + 1, k, hk, w => by
    rcases Nat.of_le_succ hk with hle | rfl
    · have hih : (treePair ℱ s k (fun i ↦ w (Fin.castLE hk i))).1 ⊆
          (treePair ℱ s l (Fin.init w)).1 := by
        have hfun : (fun i : Fin k ↦ w (Fin.castLE hk i)) =
            (fun i : Fin k ↦ Fin.init w (Fin.castLE hle i)) := by funext i; rfl
        rw [hfun]
        exact rawSet_prefix_subset ℱ s hle (Fin.init w)
      simp only [treePair]
      cases chooseBranchEmb? ℱ s (treePair ℱ s l (Fin.init w)).1
          (treePair ℱ s l (Fin.init w)).2 with
      | some e => exact hih.trans (subset_insert _ _)
      | none => exact hih
    · have hfun : (fun i : Fin (l + 1) ↦ w (Fin.castLE hk i)) = w := by funext i; rfl
      rw [hfun]

/-- Prefix monotonicity along root-to-node paths: if `k ≤ l`, the ancestor of `⟨l, w⟩` at depth
`k` has its edge-label set contained in `directedTreeSet ℱ s t ⟨l, w⟩`. -/
theorem directedTreeSet_prefix_subset {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s t : ℕ) {k l : Fin (t + 1)} (hk : (k : ℕ) ≤ (l : ℕ))
    (w : Fin (l : ℕ) → Fin s) :
    directedTreeSet ℱ s t ⟨k, fun i ↦ w (Fin.castLE hk i)⟩ ⊆
      directedTreeSet ℱ s t ⟨l, w⟩ :=
  rawSet_prefix_subset ℱ s hk w

private lemma rawAnc_succ {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s l : ℕ) (w : Fin (l + 1) → Fin s) :
    (treePair ℱ s (l + 1) w).2 =
      (treePair ℱ s l (Fin.init w)).2 ∪ rawBranch ℱ s l (Fin.init w) := by
  simp only [treePair, rawBranch]
  cases chooseBranchEmb? ℱ s (treePair ℱ s l (Fin.init w)).1 (treePair ℱ s l (Fin.init w)).2 <;>
    simp

/-- Recursive step for `directedTreeAncUnion`: at level `l.succ`, the ancestor union adds
the parent's branching set `directedTreeBranch` to the parent's ancestor union. -/
theorem directedTreeAncUnion_succ {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s t : ℕ) (l : Fin t) (w : Fin ((l.succ : Fin (t + 1)) : ℕ) → Fin s) :
    directedTreeAncUnion ℱ s t ⟨l.succ, w⟩ =
      directedTreeAncUnion ℱ s t ⟨l.castSucc, Fin.init w⟩ ∪
        directedTreeBranch ℱ s t ⟨l.castSucc, Fin.init w⟩ := by
  simpa [directedTreeAncUnion, directedTreeBranch, Fin.val_castSucc] using
    rawAnc_succ ℱ s (l : ℕ) w

private lemma rawAnc_eq_biUnion {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s : ℕ) :
    ∀ (l : ℕ) (w : Fin l → Fin s),
      (treePair ℱ s l w).2 =
        (univ : Finset (Fin l)).biUnion fun k ↦
          rawBranch ℱ s (k : ℕ) (fun i ↦ w (Fin.castLE k.2.le i))
  | 0, _ => by simp [treePair]
  | l + 1, w => by
    rw [rawAnc_succ, rawAnc_eq_biUnion ℱ s l (Fin.init w)]
    ext x
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro (⟨k, hk⟩ | hlast)
      · exact ⟨k.castSucc, by simpa [castLE_castSucc_eq_init_castLE] using hk⟩
      · exact ⟨Fin.last l, by simpa [Fin.val_last, castLE_eq_init] using hlast⟩
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · intro hk; exact Or.inr (by simpa [Fin.val_last, castLE_eq_init] using hk)
      · intro hk; exact Or.inl ⟨k', by simpa [Fin.val_castSucc, castLE_castSucc_eq_init_castLE]
          using hk⟩

/-- For every node `v = ⟨l, w⟩`, `directedTreeAncUnion ℱ s t v` equals the union of
`directedTreeBranch` over all strict ancestors along the root-to-`v` path. -/
theorem directedTreeAncUnion_eq_biUnion {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s t : ℕ) (l : Fin (t + 1)) (w : Fin (l : ℕ) → Fin s) :
    directedTreeAncUnion ℱ s t ⟨l, w⟩ =
      (univ : Finset (Fin (l : ℕ))).biUnion fun k ↦
        directedTreeBranch ℱ s t
          ⟨⟨(k : ℕ), k.2.trans l.2⟩, fun i ↦ w (Fin.castLE k.2.le i)⟩ :=
  rawAnc_eq_biUnion ℱ s (l : ℕ) w

private lemma treePair_invariant {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α) :
    ∀ {l : ℕ}, l ≤ t → ∀ w : Fin l → Fin s,
      (treePair ℱ s l w).1 ∈ ℱ ∧
        #(treePair ℱ s l w).1 = l ∧
        (treePair ℱ s l w).1 ⊆ (treePair ℱ s l w).2 ∧
        #(treePair ℱ s l w).2 = l * s
  | 0, _, _ => ⟨hatom.empty_mem, by simp [treePair], Subset.rfl, by simp [treePair]⟩
  | l + 1, hl1, w => by
    have hlt : l < t := hl1
    obtain ⟨hF, hFcard, hFZ, hZcard⟩ :=
      treePair_invariant hatom hex ht hn hlt.le (Fin.init w)
    have hZle : #(treePair ℱ s l (Fin.init w)).2 ≤ (t - 1) * s :=
      hZcard ▸ Nat.mul_le_mul_right s (Nat.le_sub_one_of_lt hlt)
    obtain ⟨e, he_eq, hdisj, hins⟩ := chooseBranchEmb?_eq_some
      (exists_branchEmb_of_exists_finset
        (exists_disjoint_card_eq_forall_insert_mem hatom hex ht hn hF hFZ
          (hFcard.trans_lt hlt) hZle))
    have he_notMem_F : e (w (Fin.last l)) ∉ (treePair ℱ s l (Fin.init w)).1 :=
      fun hx ↦ disjoint_left.mp hdisj (mem_map_of_mem e (mem_univ _)) (hFZ hx)
    simp only [treePair, he_eq]
    refine ⟨hins (w (Fin.last l)), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem he_notMem_F, hFcard]
    · exact insert_subset (mem_union_right _ (mem_map_of_mem e (mem_univ _)))
        (hFZ.trans subset_union_left)
    · rw [card_union_of_disjoint hdisj.symm, hZcard, card_map, card_univ,
        Fintype.card_fin, Nat.succ_mul]

private lemma chooseBranchEmb?_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    {l : ℕ} (hl : l < t) (w : Fin l → Fin s) :
    ∃ e : Fin s ↪ α,
      chooseBranchEmb? ℱ s (treePair ℱ s l w).1 (treePair ℱ s l w).2 = some e ∧
        rawBranch ℱ s l w = univ.map e ∧
        Disjoint (univ.map e) (treePair ℱ s l w).2 ∧
        ∀ c : Fin s, insert (e c) (treePair ℱ s l w).1 ∈ ℱ := by
  obtain ⟨hF, hFcard, hFZ, hZcard⟩ := treePair_invariant hatom hex ht hn hl.le w
  have hZle : #(treePair ℱ s l w).2 ≤ (t - 1) * s :=
    hZcard ▸ Nat.mul_le_mul_right s (Nat.le_sub_one_of_lt hl)
  obtain ⟨e, he_eq, hdisj, hins⟩ := chooseBranchEmb?_eq_some
    (exists_branchEmb_of_exists_finset
      (exists_disjoint_card_eq_forall_insert_mem hatom hex ht hn hF hFZ (hFcard.trans_lt hl) hZle))
  exact ⟨e, he_eq, by simp [rawBranch, he_eq], hdisj, hins⟩

/-- Every node `v` in the depth-`t` `s`-ary tree is assigned a member `directedTreeSet ℱ s t v`
belonging to `ℱ`. -/
theorem directedTreeSet_mem {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    (v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) :
    directedTreeSet ℱ s t v ∈ ℱ :=
  (treePair_invariant hatom hex ht hn (Fin.is_le v.1) v.2).1

/-- For every node `v` at level `l`, `#(directedTreeSet ℱ s t v) = l`. -/
theorem card_directedTreeSet {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    (v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) :
    #(directedTreeSet ℱ s t v) = (v.1 : ℕ) :=
  (treePair_invariant hatom hex ht hn (Fin.is_le v.1) v.2).2.1

/-- Strict prefix monotonicity along root-to-node paths: if `k < l`, the strict ancestor of
`⟨l, w⟩` at depth `k` has a strictly smaller edge-label set `F(u) ⊂ F(v)`. -/
theorem directedTreeSet_prefix_ssubset {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    {k l : Fin (t + 1)} (hk : (k : ℕ) < (l : ℕ)) (w : Fin (l : ℕ) → Fin s) :
    directedTreeSet ℱ s t ⟨k, fun i ↦ w (Fin.castLE hk.le i)⟩ ⊂
      directedTreeSet ℱ s t ⟨l, w⟩ := by
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨directedTreeSet_prefix_subset ℱ s t hk.le w, fun hEq ↦ ?_⟩
  have hcard := congrArg Finset.card hEq
  rw [card_directedTreeSet hatom hex ht hn, card_directedTreeSet hatom hex ht hn] at hcard
  exact hk.ne hcard

/-- For every node `v`, `directedTreeSet ℱ s t v` is contained in its ancestor union
`directedTreeAncUnion ℱ s t v`. -/
theorem directedTreeSet_subset_directedTreeAncUnion {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    (v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) :
    directedTreeSet ℱ s t v ⊆ directedTreeAncUnion ℱ s t v :=
  (treePair_invariant hatom hex ht hn (Fin.is_le v.1) v.2).2.2.1

/-- For every node `v` at level `l`, `#(directedTreeAncUnion ℱ s t v) = l * s`. -/
theorem card_directedTreeAncUnion {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    (v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) :
    #(directedTreeAncUnion ℱ s t v) = (v.1 : ℕ) * s :=
  (treePair_invariant hatom hex ht hn (Fin.is_le v.1) v.2).2.2.2

/-- Every internal node `v` (`(v.1 : ℕ) < t`) is assigned an `s`-element branching subset
`directedTreeBranch ℱ s t v`. -/
theorem card_directedTreeBranch {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    {v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)} (hl : (v.1 : ℕ) < t) :
    #(directedTreeBranch ℱ s t v) = s := by
  obtain ⟨e, -, hbr, -, -⟩ := chooseBranchEmb?_of_lt hatom hex ht hn hl v.2
  simp [directedTreeBranch, hbr]

/-- At every internal node `v` (`(v.1 : ℕ) < t`), `directedTreeBranch ℱ s t v` is disjoint from
the ancestor union `directedTreeAncUnion ℱ s t v`. -/
theorem disjoint_directedTreeBranch_directedTreeAncUnion {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    {v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)} (hl : (v.1 : ℕ) < t) :
    Disjoint (directedTreeBranch ℱ s t v) (directedTreeAncUnion ℱ s t v) := by
  obtain ⟨e, -, hbr, hdisj, -⟩ := chooseBranchEmb?_of_lt hatom hex ht hn hl v.2
  simpa [directedTreeBranch, directedTreeAncUnion, hbr] using hdisj

/-- At every internal node `v` (`(v.1 : ℕ) < t`), adding any element of
`directedTreeBranch ℱ s t v` to `directedTreeSet ℱ s t v` produces a member of `ℱ`. -/
theorem insert_mem_of_mem_directedTreeBranch {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    {v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)} (hl : (v.1 : ℕ) < t)
    {x : α} (hx : x ∈ directedTreeBranch ℱ s t v) :
    insert x (directedTreeSet ℱ s t v) ∈ ℱ := by
  obtain ⟨e, -, hbr, -, hins⟩ := chooseBranchEmb?_of_lt hatom hex ht hn hl v.2
  rw [directedTreeBranch, hbr, mem_map] at hx
  obtain ⟨c, -, rfl⟩ := hx
  exact hins c

/-- At every internal node `v` (`(v.1 : ℕ) < t`), `directedTreeBranch ℱ s t v` is indexed
bijectively by an embedding `e : Fin s ↪ α` such that the `c`-th child `Fin.snoc v.2 c` has
edge-label set `insert (e c) (directedTreeSet ℱ s t v)`. -/
theorem exists_embedding_directedTreeBranch_snoc {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α)
    {v : Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)} (hl : (v.1 : ℕ) < t) :
    ∃ e : Fin s ↪ α,
      univ.map e = directedTreeBranch ℱ s t v ∧
        ∀ c : Fin s,
          directedTreeSet ℱ s t ⟨⟨(v.1 : ℕ) + 1, Nat.succ_lt_succ hl⟩, Fin.snoc v.2 c⟩ =
            insert (e c) (directedTreeSet ℱ s t v) := by
  obtain ⟨e, he_eq, hbr, -, -⟩ := chooseBranchEmb?_of_lt hatom hex ht hn hl v.2
  refine ⟨e, hbr.symm, fun c ↦ ?_⟩
  simp [directedTreeSet, treePair, Fin.init_snoc, Fin.snoc_last, he_eq]

private lemma edge_mem_treePair_fst {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {s : ℕ} :
    ∀ {l : ℕ} (w : Fin l → Fin s) (k : Fin l) {e : Fin s ↪ α},
      chooseBranchEmb? ℱ s (treePair ℱ s (k : ℕ) (fun i ↦ w (Fin.castLE k.2.le i))).1
        (treePair ℱ s (k : ℕ) (fun i ↦ w (Fin.castLE k.2.le i))).2 = some e →
      e (w k) ∈ (treePair ℱ s l w).1
  | 0, _, k, _, _ => Fin.elim0 k
  | l + 1, w, k, e, he => by
    revert he
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · intro he_last
      have he_init : chooseBranchEmb? ℱ s (treePair ℱ s l (Fin.init w)).1
          (treePair ℱ s l (Fin.init w)).2 = some e := by
        simpa [Fin.val_last, castLE_eq_init] using he_last
      simp [treePair, he_init]
    · intro he_cast
      have hmem : e (w k'.castSucc) ∈ (treePair ℱ s l (Fin.init w)).1 :=
        edge_mem_treePair_fst (Fin.init w) k'
          (by simpa [Fin.val_castSucc, castLE_castSucc_eq_init_castLE] using he_cast)
      simp only [treePair]
      cases chooseBranchEmb? ℱ s (treePair ℱ s l (Fin.init w)).1
          (treePair ℱ s l (Fin.init w)).2 with
      | some _ => exact mem_insert_of_mem hmem
      | none => exact hmem

private lemma exists_step_of_mem_treePair_fst {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {s : ℕ} :
    ∀ {l : ℕ} (w : Fin l → Fin s) {x : α},
      x ∈ (treePair ℱ s l w).1 →
      ∃ (k : Fin l) (e : Fin s ↪ α),
        chooseBranchEmb? ℱ s (treePair ℱ s (k : ℕ) (fun i ↦ w (Fin.castLE k.2.le i))).1
          (treePair ℱ s (k : ℕ) (fun i ↦ w (Fin.castLE k.2.le i))).2 = some e ∧
        x = e (w k)
  | 0, _, _, hx => by simp [treePair] at hx
  | l + 1, w, x, hx => by
    simp only [treePair] at hx
    cases hch : chooseBranchEmb? ℱ s (treePair ℱ s l (Fin.init w)).1
        (treePair ℱ s l (Fin.init w)).2 with
    | some e =>
      rw [hch, mem_insert] at hx
      rcases hx with rfl | hx'
      · exact ⟨Fin.last l, e, by simpa [Fin.val_last, castLE_eq_init] using hch, rfl⟩
      · obtain ⟨k', e', he', rfl⟩ := exists_step_of_mem_treePair_fst (Fin.init w) hx'
        exact ⟨k'.castSucc, e',
          by simpa [Fin.val_castSucc, castLE_castSucc_eq_init_castLE] using he', rfl⟩
    | none =>
      rw [hch] at hx
      obtain ⟨k', e', he', rfl⟩ := exists_step_of_mem_treePair_fst (Fin.init w) hx
      exact ⟨k'.castSucc, e',
        by simpa [Fin.val_castSucc, castLE_castSucc_eq_init_castLE] using he', rfl⟩

/-- Injectivity of `directedTreeSet` on the complete `s`-ary tree of depth `t`: distinct
nodes have distinct edge-label sets (by cardinality/prefix comparison across distinct depths and
lowest-common-ancestor edge divergence at equal depth). -/
theorem directedTreeSet_injective {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α) :
    Function.Injective (directedTreeSet ℱ s t) := by
  rintro ⟨l₁, w₁⟩ ⟨l₂, w₂⟩ hEq
  have hl_eq : l₁ = l₂ := Fin.ext <| by
    rw [← card_directedTreeSet hatom hex ht hn ⟨l₁, w₁⟩,
      ← card_directedTreeSet hatom hex ht hn ⟨l₂, w₂⟩, hEq]
  subst hl_eq
  congr 1
  by_contra hne
  let diffSet : Finset (Fin (l₁ : ℕ)) := univ.filter fun k ↦ w₁ k ≠ w₂ k
  have hdiff_ne : diffSet.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    exact ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
  let k₀ : Fin (l₁ : ℕ) := diffSet.min' hdiff_ne
  have hk₀_diff : w₁ k₀ ≠ w₂ k₀ := (mem_filter.mp (min'_mem diffSet hdiff_ne)).2
  have hk₀_min : ∀ i : Fin (k₀ : ℕ),
      w₁ (Fin.castLE k₀.2.le i) = w₂ (Fin.castLE k₀.2.le i) := fun i ↦ by
    by_contra hi_ne
    have hle := min'_le diffSet _ (mem_filter.mpr ⟨mem_univ _, hi_ne⟩)
    exact (Nat.not_le_of_lt i.2) (Fin.le_def.mp hle)
  have hpref_eq : (fun i : Fin (k₀ : ℕ) ↦ w₁ (Fin.castLE k₀.2.le i)) =
      (fun i : Fin (k₀ : ℕ) ↦ w₂ (Fin.castLE k₀.2.le i)) := funext hk₀_min
  obtain ⟨e₀, he₀, hbr₀, hdisj₀, -⟩ := chooseBranchEmb?_of_lt hatom hex ht hn
    (k₀.2.trans_le (Fin.is_le l₁)) (fun i : Fin (k₀ : ℕ) ↦ w₁ (Fin.castLE k₀.2.le i))
  have hEq_raw : (treePair ℱ s (l₁ : ℕ) w₁).1 = (treePair ℱ s (l₁ : ℕ) w₂).1 := hEq
  have hx_mem₂ : e₀ (w₁ k₀) ∈ (treePair ℱ s (l₁ : ℕ) w₂).1 :=
    hEq_raw ▸ edge_mem_treePair_fst w₁ k₀ he₀
  obtain ⟨k, e, he, hx_eq⟩ := exists_step_of_mem_treePair_fst w₂ hx_mem₂
  rcases lt_trichotomy k k₀ with hlt | rfl | hgt
  · have hx_in_br : e (w₂ k) ∈ rawBranch ℱ s (k : ℕ) (fun i ↦ w₂ (Fin.castLE k.2.le i)) := by
      simp [rawBranch, he]
    have hpref_sub : (fun i : Fin (k : ℕ) ↦ w₂ (Fin.castLE k.2.le i)) =
        fun i : Fin (k : ℕ) ↦ (fun j : Fin (k₀ : ℕ) ↦ w₁ (Fin.castLE k₀.2.le j))
          (Fin.castLE (Fin.lt_def.mp hlt).le i) :=
      funext fun i ↦ (hk₀_min ⟨i.1, i.2.trans (Fin.lt_def.mp hlt)⟩).symm
    have hx_in_anc₀ : e₀ (w₁ k₀) ∈
        (treePair ℱ s (k₀ : ℕ) (fun i ↦ w₁ (Fin.castLE k₀.2.le i))).2 := by
      rw [hx_eq, rawAnc_eq_biUnion]
      refine mem_biUnion.mpr ⟨⟨k.1, Fin.lt_def.mp hlt⟩, mem_univ _, ?_⟩
      dsimp only; rwa [← hpref_sub]
    exact disjoint_left.mp hdisj₀ (mem_map_of_mem e₀ (mem_univ _)) hx_in_anc₀
  · cases Option.some.inj (by rw [← he₀, hpref_eq, he] : some e₀ = some e)
    exact hk₀_diff (e₀.injective hx_eq)
  · obtain ⟨e', he', -, hdisj', -⟩ := chooseBranchEmb?_of_lt hatom hex ht hn
      (k.2.trans_le (Fin.is_le l₁)) (fun i : Fin (k : ℕ) ↦ w₂ (Fin.castLE k.2.le i))
    cases Option.some.inj (he.symm.trans he')
    have hx_in_br₀ : e₀ (w₁ k₀) ∈
        rawBranch ℱ s (k₀ : ℕ) (fun i ↦ w₂ (Fin.castLE k₀.2.le i)) := by
      rw [← hpref_eq, hbr₀]; exact mem_map_of_mem e₀ (mem_univ _)
    have hx_in_anc : e (w₂ k) ∈
        (treePair ℱ s (k : ℕ) (fun i ↦ w₂ (Fin.castLE k.2.le i))).2 := by
      rw [← hx_eq, rawAnc_eq_biUnion]
      exact mem_biUnion.mpr ⟨⟨k₀.1, Fin.lt_def.mp hgt⟩, mem_univ _, hx_in_br₀⟩
    exact disjoint_left.mp hdisj' (mem_map_of_mem e (mem_univ _)) hx_in_anc

/-- Exact non-asymptotic cardinality lower bound for atomic directed-exchange families: whenever
`1 ≤ t` and `t * s + t.choose 2 ≤ Fintype.card α`, `ℱ` contains at least
`∑ i ∈ range (t + 1), s ^ i` distinct members. -/
theorem sum_pow_le_card_of_hasDirectedExchange {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α) :
    ∑ i ∈ range (t + 1), s ^ i ≤ #ℱ := by
  let emb : (Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) ↪ Finset α :=
    ⟨directedTreeSet ℱ s t, directedTreeSet_injective hatom hex ht hn⟩
  have hsub : univ.map emb ⊆ ℱ := fun A hA ↦ by
    obtain ⟨v, -, rfl⟩ := mem_map.mp hA
    exact directedTreeSet_mem hatom hex ht hn v
  calc
    ∑ i ∈ range (t + 1), s ^ i
      = Fintype.card (Σ l : Fin (t + 1), (Fin (l : ℕ) → Fin s)) :=
        (card_sigma_fin_arrow_fin s t).symm
    _ = #(univ.map emb) := by simp
    _ ≤ #ℱ := card_le_card hsub

/-- Monomial non-asymptotic cardinality lower bound `s ^ t ≤ #ℱ` for atomic directed-exchange
families whenever `1 ≤ t` and `t * s + t.choose 2 ≤ Fintype.card α`. -/
theorem pow_le_card_of_hasDirectedExchange {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {s t : ℕ} (ht : 1 ≤ t) (hn : t * s + t.choose 2 ≤ Fintype.card α) :
    s ^ t ≤ #ℱ :=
  (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self t))).trans
    (sum_pow_le_card_of_hasDirectedExchange hatom hex ht hn)

end TreeEmbedding

/-! ### 3. Parameter Choice and Asymptotic Lower Bounds -/

section AsymptoticBounds

/-- The branching parameter `⌊√n / (log₂ n)^2⌋₊` used for directed-exchange lower bounds on
`Fin n`. -/
noncomputable def directedBranching (n : ℕ) : ℕ :=
  ⌊Real.sqrt (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2⌋₊

/-- Definitional unfolding of `directedBranching`. -/
theorem directedBranching_def (n : ℕ) :
    directedBranching n = ⌊Real.sqrt (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2⌋₊ := by
  rw [directedBranching]

/-- The tree-depth parameter `⌊(1 - 1 / log₂ n) * √(2n)⌋₊` used for directed-exchange lower bounds
on `Fin n`. -/
noncomputable def directedTreeDepth (n : ℕ) : ℕ :=
  ⌊(1 - 1 / Real.logb 2 (n : ℝ)) * Real.sqrt (2 * (n : ℝ))⌋₊

/-- Definitional unfolding of `directedTreeDepth`. -/
theorem directedTreeDepth_def (n : ℕ) :
    directedTreeDepth n = ⌊(1 - 1 / Real.logb 2 (n : ℝ)) * Real.sqrt (2 * (n : ℝ))⌋₊ := by
  rw [directedTreeDepth]

private lemma sq_div_two_add_mul_directedBranching_le_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ directedTreeDepth n ∧
      (directedTreeDepth n : ℝ) ^ 2 / 2 +
        (directedTreeDepth n : ℝ) * (directedBranching n : ℝ) ≤ (n : ℝ) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL : 2 ≤ L := hlog4 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hn_real
  have hL_pos : 0 < L := by linarith
  have hinv_le : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL
  have hcoeff_ge : 1 / 2 ≤ 1 - 1 / L := by linarith
  have hcoeff_le : 1 - 1 / L ≤ 1 := by
    have hpos : 0 ≤ 1 / L := by positivity
    linarith
  have hsqrt_ge : 2 ≤ Real.sqrt (2 * (n : ℝ)) := by
    calc
      (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq two_pos.le).symm
      _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have ht_ge : 1 ≤ directedTreeDepth n := Nat.le_floor (by simpa [L] using (by nlinarith :
    1 ≤ (1 - 1 / L) * Real.sqrt (2 * (n : ℝ))))
  have ht_le : (directedTreeDepth n : ℝ) ≤ (1 - 1 / L) * Real.sqrt (2 * (n : ℝ)) :=
    Nat.floor_le (by nlinarith)
  have hs_le : (directedBranching n : ℝ) ≤ Real.sqrt (n : ℝ) / L ^ 2 :=
    Nat.floor_le (by positivity)
  have ht_sq : (directedTreeDepth n : ℝ) ^ 2 / 2 ≤ (1 - 1 / L) ^ 2 * (n : ℝ) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hsqrt2n_le : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
    calc
      Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt ((2 * Real.sqrt (n : ℝ)) ^ 2) := by
        congr 1; rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
      _ = 2 * Real.sqrt (n : ℝ) := Real.sqrt_sq (by positivity)
  have ht_le_two_sqrt : (directedTreeDepth n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by nlinarith
  have hts_le : (directedTreeDepth n : ℝ) * (directedBranching n : ℝ) ≤
      2 * (n : ℝ) / L ^ 2 := by
    calc
      (directedTreeDepth n : ℝ) * (directedBranching n : ℝ)
        ≤ (2 * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / L ^ 2) :=
          mul_le_mul ht_le_two_sqrt hs_le (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / L ^ 2 := by ring
      _ = 2 * (n : ℝ) / L ^ 2 := by rw [Real.mul_self_sqrt hn_pos.le]
  refine ⟨ht_ge, ?_⟩
  have hquad_mul :
      ((1 - 1 / L) ^ 2 * (n : ℝ) + 2 * (n : ℝ) / L ^ 2) * L ^ 2 ≤ (n : ℝ) * L ^ 2 := by
    have hident : ((1 - 1 / L) ^ 2 * (n : ℝ) + 2 * (n : ℝ) / L ^ 2) * L ^ 2 =
        ((L - 1) ^ 2 + 2) * (n : ℝ) := by field_simp [hL_pos.ne']
    rw [hident]
    nlinarith [show (L - 1) ^ 2 + 2 ≤ L ^ 2 by nlinarith]
  have hquad := le_of_mul_le_mul_right hquad_mul (sq_pos_of_pos hL_pos)
  linarith

/-- For all sufficiently large `n`, the parameters `s = directedBranching n` and
`t = directedTreeDepth n` satisfy `1 ≤ t` and the quadratic capacity condition
`(t : ℝ) ^ 2 / 2 + (t : ℝ) * (s : ℝ) ≤ (n : ℝ)`. -/
theorem eventually_sq_div_two_add_mul_directedBranching_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ directedTreeDepth n ∧
        (directedTreeDepth n : ℝ) ^ 2 / 2 +
          (directedTreeDepth n : ℝ) * (directedBranching n : ℝ) ≤ (n : ℝ) :=
  Filter.eventually_atTop.mpr ⟨4, fun _ hn ↦ sq_div_two_add_mul_directedBranching_le_of_four_le hn⟩

private lemma tendsto_sqrt_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  by_cases hb : b ≤ 0
  · exact Filter.Eventually.of_forall fun n ↦ hb.trans (Real.sqrt_nonneg _)
  · push Not at hb
    refine Filter.eventually_atTop.mpr ⟨⌈b ^ 2⌉₊, fun n hn ↦ ?_⟩
    have hn_real : b ^ 2 ≤ (n : ℝ) := (Nat.le_ceil (b ^ 2)).trans (by exact_mod_cast hn)
    exact (Real.sqrt_sq hb.le).symm.trans_le (Real.sqrt_le_sqrt hn_real)

private lemma tendsto_logb_two_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

private lemma logb_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (Real.sqrt x) = Real.logb 2 x / 2 := by
  have hsq : Real.logb 2 x = 2 * Real.logb 2 (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx]
    simpa using Real.logb_pow 2 (Real.sqrt x) 2
  linarith

private lemma tendsto_sq_logb_div_sqrt_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hcomp := ((Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero).comp
    tendsto_sqrt_natCast_atTop).const_mul 4
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  dsimp only [Function.comp_apply]
  rw [logb_two_sqrt (Nat.cast_nonneg n)]
  ring

private lemma tendsto_one_add_two_logb_logb_div_logb_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 + 2 * Real.logb 2 (Real.logb 2 (n : ℝ))) / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.logb 2 (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_logb_two_natCast_atTop.inv_tendsto_atTop).congr fun _ ↦ (one_div _).symm
  have h2 : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using ((Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
      tendsto_logb_two_natCast_atTop).const_mul 2
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ by ring

private noncomputable def depthFactor (n : ℕ) : ℝ :=
  1 - 1 / Real.logb 2 (n : ℝ) - 1 / (Real.sqrt 2 * Real.sqrt (n : ℝ))

private noncomputable def branchLogFactor (n : ℕ) : ℝ :=
  1 / 2 - (1 + 2 * Real.logb 2 (Real.logb 2 (n : ℝ))) / Real.logb 2 (n : ℝ)

private noncomputable def sharpErrorSeq (n : ℕ) : ℝ :=
  1 / Real.sqrt 2 - Real.sqrt 2 * depthFactor n * branchLogFactor n

private lemma tendsto_depthFactor_one :
    Filter.Tendsto depthFactor Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.logb 2 (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_logb_two_natCast_atTop.inv_tendsto_atTop).congr fun _ ↦ (one_div _).symm
  have hsqrt2 := Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr two_pos)
    tendsto_sqrt_natCast_atTop
  have h2 : Filter.Tendsto
      (fun n : ℕ ↦ 1 / (Real.sqrt 2 * Real.sqrt (n : ℝ))) Filter.atTop (nhds 0) :=
    (hsqrt2.inv_tendsto_atTop).congr fun _ ↦ (one_div _).symm
  have hsub := (tendsto_const_nhds (x := (1 : ℝ)).sub h1).sub h2
  unfold depthFactor
  simpa only [sub_zero] using hsub

private lemma tendsto_branchLogFactor_half :
    Filter.Tendsto branchLogFactor Filter.atTop (nhds (1 / 2)) := by
  have hsub :=
    tendsto_const_nhds (x := (1 / 2 : ℝ)).sub tendsto_one_add_two_logb_logb_div_logb_zero
  unfold branchLogFactor
  simpa only [sub_zero] using hsub

private lemma tendsto_sharpErrorSeq_zero :
    Filter.Tendsto sharpErrorSeq Filter.atTop (nhds 0) := by
  have hsqrt_id : Real.sqrt 2 * 1 * (1 / 2) = 1 / Real.sqrt 2 := by
    rw [eq_div_iff (Real.sqrt_pos.mpr two_pos).ne']
    calc
      Real.sqrt 2 * 1 * (1 / 2) * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
      _ = 1 := by rw [Real.mul_self_sqrt two_pos.le]; norm_num
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt 2 * depthFactor n * branchLogFactor n)
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
    rw [← hsqrt_id]
    exact (tendsto_depthFactor_one.const_mul (Real.sqrt 2)).mul tendsto_branchLogFactor_half
  have hsub := tendsto_const_nhds (x := 1 / Real.sqrt 2).sub hprod
  unfold sharpErrorSeq
  simpa only [sub_self] using hsub

private lemma eventually_two_rpow_sharpErrorSeq_le_card :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
      IsAtomicFamily ℱ → HasDirectedExchange ℱ →
        (2 : ℝ) ^ ((1 / Real.sqrt 2 - sharpErrorSeq n) * Real.sqrt (n : ℝ) *
          Real.logb 2 (n : ℝ)) ≤ (#ℱ : ℝ) := by
  have h_ratio_lt : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.logb 2 (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) < 1 / 2 :=
    (tendsto_order.mp tendsto_sq_logb_div_sqrt_zero).2 (1 / 2) (by norm_num)
  have h_df_pos := (tendsto_order.mp tendsto_depthFactor_one).1 0 zero_lt_one
  have h_bf_pos := (tendsto_order.mp tendsto_branchLogFactor_half).1 0 (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 4, h_ratio_lt, h_df_pos, h_bf_pos] with
    n hn4 hratio hdf hbf ℱ hatom hex
  obtain ⟨ht_ge, hquad⟩ := sq_div_two_add_mul_directedBranching_le_of_four_le hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn4)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL_pos : 0 < L := Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
  have hlog_ne : Real.logb 2 (n : ℝ) ≠ 0 := hL_pos.ne'
  have htwo_Lsq_lt : 2 * L ^ 2 < Real.sqrt (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hratio hsqrt_pos
    rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    linarith
  have hs_half_le : Real.sqrt (n : ℝ) / (2 * L ^ 2) ≤ (directedBranching n : ℝ) := by
    have hsub_ge : Real.sqrt (n : ℝ) / (2 * L ^ 2) ≤ Real.sqrt (n : ℝ) / L ^ 2 - 1 := by
      rw [le_sub_iff_add_le]
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * L ^ 2)
      have hlhs : (Real.sqrt (n : ℝ) / (2 * L ^ 2) + 1) * (2 * L ^ 2) =
          Real.sqrt (n : ℝ) + 2 * L ^ 2 := by field_simp [hL_pos.ne']
      have hrhs : (Real.sqrt (n : ℝ) / L ^ 2) * (2 * L ^ 2) = 2 * Real.sqrt (n : ℝ) := by
        field_simp [hL_pos.ne']
      linarith
    exact hsub_ge.trans (Nat.sub_one_lt_floor _).le
  have hs_half_pos : 0 < Real.sqrt (n : ℝ) / (2 * L ^ 2) := by positivity
  have hs_pos : 0 < (directedBranching n : ℝ) := hs_half_pos.trans_le hs_half_le
  have hlog_s_ge : branchLogFactor n * L ≤ Real.logb 2 (directedBranching n : ℝ) := by
    have hmono := Real.logb_le_logb_of_le one_lt_two hs_half_pos hs_half_le
    have hdiv_eq : Real.logb 2 (Real.sqrt (n : ℝ) / (2 * L ^ 2)) = branchLogFactor n * L := by
      rw [Real.logb_div hsqrt_pos.ne' (by positivity), logb_two_sqrt hn_pos.le,
        Real.logb_mul two_ne_zero (pow_ne_zero 2 hL_pos.ne'),
        Real.logb_self_eq_one one_lt_two, Real.logb_pow]
      dsimp only [branchLogFactor, L]
      field_simp [hlog_ne]; ring
    rwa [← hdiv_eq]
  have ht_ge_real :
      Real.sqrt 2 * depthFactor n * Real.sqrt (n : ℝ) ≤ (directedTreeDepth n : ℝ) := by
    have hident : Real.sqrt 2 * depthFactor n * Real.sqrt (n : ℝ) =
        (1 - 1 / L) * Real.sqrt (2 * (n : ℝ)) - 1 := by
      have hprod_ne : Real.sqrt 2 * Real.sqrt (n : ℝ) ≠ 0 := by positivity
      rw [Real.sqrt_mul two_pos.le (n : ℝ)]
      dsimp only [depthFactor, L]
      field_simp [hlog_ne, hprod_ne]
    exact (hident ▸ Nat.sub_one_lt_floor _).le
  have hexp_le :
      (1 / Real.sqrt 2 - sharpErrorSeq n) * Real.sqrt (n : ℝ) * L ≤
        Real.logb 2 (directedBranching n : ℝ) * (directedTreeDepth n : ℝ) := by
    calc
      (1 / Real.sqrt 2 - sharpErrorSeq n) * Real.sqrt (n : ℝ) * L
        = (Real.sqrt 2 * depthFactor n * Real.sqrt (n : ℝ)) * (branchLogFactor n * L) := by
          dsimp only [sharpErrorSeq]; ring
      _ ≤ (directedTreeDepth n : ℝ) * Real.logb 2 (directedBranching n : ℝ) :=
          mul_le_mul ht_ge_real hlog_s_ge (by positivity) (Nat.cast_nonneg _)
      _ = Real.logb 2 (directedBranching n : ℝ) * (directedTreeDepth n : ℝ) := mul_comm _ _
  have hrpow_le :
      (2 : ℝ) ^ ((1 / Real.sqrt 2 - sharpErrorSeq n) * Real.sqrt (n : ℝ) * L) ≤
        ((directedBranching n ^ directedTreeDepth n : ℕ) : ℝ) := by
    calc
      (2 : ℝ) ^ ((1 / Real.sqrt 2 - sharpErrorSeq n) * Real.sqrt (n : ℝ) * L)
        ≤ (2 : ℝ) ^ (Real.logb 2 (directedBranching n : ℝ) * (directedTreeDepth n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = ((2 : ℝ) ^ Real.logb 2 (directedBranching n : ℝ)) ^ (directedTreeDepth n : ℝ) :=
          Real.rpow_mul two_pos.le _ _
      _ = (directedBranching n : ℝ) ^ (directedTreeDepth n : ℝ) := by
          rw [Real.rpow_logb two_pos (by norm_num) hs_pos]
      _ = ((directedBranching n ^ directedTreeDepth n : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_pow]
  have hcap : directedTreeDepth n * directedBranching n + (directedTreeDepth n).choose 2 ≤
      Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact mul_add_choose_two_le_nat_of_sq_div_two_add_mul_le hquad
  exact hrpow_le.trans (by exact_mod_cast pow_le_card_of_hasDirectedExchange hatom hex ht_ge hcap)

/-- Explicit `o(1)` sequence form of the sharp base-`n` lower bound: there exists a sequence
`o_fn : ℕ → ℝ` tending to `0` (independent of `ℱ`) such that eventually every atomic
directed-exchange family `ℱ` on `Fin n` satisfies
`(n : ℝ) ^ Real.sqrt ((1 / 2 + o_fn n) * (n : ℝ)) ≤ (#ℱ : ℝ)`. -/
theorem exists_tendsto_zero_eventually_rpow_sqrt_half_add_le_card :
    ∃ o_fn : ℕ → ℝ, Filter.Tendsto o_fn Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
        IsAtomicFamily ℱ → HasDirectedExchange ℱ →
          (n : ℝ) ^ Real.sqrt ((1 / 2 + o_fn n) * (n : ℝ)) ≤ (#ℱ : ℝ) := by
  let o_fn : ℕ → ℝ := fun n ↦ (max 0 (1 / Real.sqrt 2 - sharpErrorSeq n)) ^ 2 - 1 / 2
  have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hdiff_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ 1 / Real.sqrt 2 - sharpErrorSeq n)
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
    have hsub := tendsto_const_nhds (x := 1 / Real.sqrt 2).sub tendsto_sharpErrorSeq_zero
    simpa only [sub_zero] using hsub
  have hmax_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ max 0 (1 / Real.sqrt 2 - sharpErrorSeq n))
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
    have hmax := tendsto_const_nhds (x := (0 : ℝ)).max hdiff_tendsto
    rwa [max_eq_right hinv_pos.le] at hmax
  have ho_tendsto : Filter.Tendsto o_fn Filter.atTop (nhds 0) := by
    have hpow := hmax_tendsto.pow 2
    rw [show (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) by
      rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]] at hpow
    have hsub := hpow.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    simpa only [sub_self] using hsub
  refine ⟨o_fn, ho_tendsto, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2, (tendsto_order.mp hdiff_tendsto).1 0 hinv_pos,
    eventually_two_rpow_sharpErrorSeq_le_card] with n hn2 hpos hbound ℱ hatom hex
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn2)
  set c : ℝ := 1 / Real.sqrt 2 - sharpErrorSeq n
  have hsqrt_eq : Real.sqrt ((1 / 2 + o_fn n) * (n : ℝ)) = c * Real.sqrt (n : ℝ) := by
    have harg : (1 / 2 + o_fn n) * (n : ℝ) = (c * Real.sqrt (n : ℝ)) ^ 2 := by
      dsimp only [o_fn, c]
      rw [max_eq_right hpos.le, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    rw [harg, Real.sqrt_sq (by positivity)]
  have hrpow_ident :
      (n : ℝ) ^ Real.sqrt ((1 / 2 + o_fn n) * (n : ℝ)) =
        (2 : ℝ) ^ (c * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    calc
      (n : ℝ) ^ Real.sqrt ((1 / 2 + o_fn n) * (n : ℝ))
        = (n : ℝ) ^ (c * Real.sqrt (n : ℝ)) := by rw [hsqrt_eq]
      _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (c * Real.sqrt (n : ℝ)) := by
          rw [Real.rpow_logb two_pos (by norm_num) hn_pos]
      _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * (c * Real.sqrt (n : ℝ))) := by
          rw [← Real.rpow_mul two_pos.le]
      _ = (2 : ℝ) ^ (c * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by congr 1; ring
  rw [hrpow_ident]
  exact hbound ℱ hatom hex

/-- Sharp universal `ε`-form lower bound: for every `ε > 0`, eventually every atomic
directed-exchange family `ℱ` on `Fin n` satisfies both
`(n : ℝ) ^ Real.sqrt ((1 / 2 - ε) * (n : ℝ)) ≤ (#ℱ : ℝ)` and
`(2 : ℝ) ^ ((1 / Real.sqrt 2 - ε) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (#ℱ : ℝ)`. -/
theorem eventually_rpow_sqrt_and_two_rpow_inv_sqrt_two_sub_le_card :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ ℱ : Finset (Finset (Fin n)), IsAtomicFamily ℱ → HasDirectedExchange ℱ →
        ((n : ℝ) ^ Real.sqrt ((1 / 2 - ε) * (n : ℝ)) ≤ (#ℱ : ℝ)) ∧
          ((2 : ℝ) ^ ((1 / Real.sqrt 2 - ε) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ≤
            (#ℱ : ℝ)) := by
  intro ε hε
  obtain ⟨o_fn, ho_tendsto, ho_bound⟩ := exists_tendsto_zero_eventually_rpow_sqrt_half_add_le_card
  filter_upwards [Filter.eventually_ge_atTop 2,
    (tendsto_order.mp ho_tendsto).1 (-ε) (by linarith),
    (tendsto_order.mp tendsto_sharpErrorSeq_zero).2 ε hε, ho_bound,
    eventually_two_rpow_sharpErrorSeq_le_card] with n hn2 ho hsh hbase_n hbase_2 ℱ hatom hex
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨?_, ?_⟩
  · have hsqrt_le :
        Real.sqrt ((1 / 2 - ε) * (n : ℝ)) ≤ Real.sqrt ((1 / 2 + o_fn n) * (n : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    exact (Real.rpow_le_rpow_of_exponent_le hn_ge_one hsqrt_le).trans (hbase_n ℱ hatom hex)
  · have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two hn_ge_one
    have hexp_le :
        (1 / Real.sqrt 2 - ε) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) ≤
          (1 / Real.sqrt 2 - sharpErrorSeq n) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (by linarith : 1 / Real.sqrt 2 - ε ≤ 1 / Real.sqrt 2 - sharpErrorSeq n)
        (by positivity : 0 ≤ Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ))
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le).trans (hbase_2 ℱ hatom hex)

private lemma half_lt_one_div_sqrt_two : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
  refine one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr two_pos) ?_
  calc
    Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt two_pos.le (by norm_num)
    _ = 2 := Real.sqrt_sq two_pos.le

/-- Unconditional `1 / 2`-exponent lower bound for atomic directed-exchange families on `Fin n`
(using `1 / 2 < 1 / √2`): eventually every atomic directed-exchange family `ℱ` on `Fin n`
satisfies `(2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (#ℱ : ℝ)`. -/
theorem eventually_two_rpow_half_le_card_of_hasDirectedExchange :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
      IsAtomicFamily ℱ → HasDirectedExchange ℱ →
        (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (#ℱ : ℝ) := by
  filter_upwards [eventually_rpow_sqrt_and_two_rpow_inv_sqrt_two_sub_le_card
    (1 / Real.sqrt 2 - 1 / 2) (sub_pos.mpr half_lt_one_div_sqrt_two)] with n hn ℱ hatom hex
  have h2 := (hn ℱ hatom hex).2
  rwa [show 1 / Real.sqrt 2 - (1 / Real.sqrt 2 - 1 / 2) = (1 / 2 : ℝ) by ring] at h2

/-- Universal `ε`-form of the `(1 / 2 - ε) √n log₂ n` lower bound: for every `ε > 0`, eventually
every atomic directed-exchange family `ℱ` on `Fin n` satisfies
`(2 : ℝ) ^ ((1 / 2 - ε) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (#ℱ : ℝ)`. -/
theorem eventually_two_rpow_half_sub_le_card_of_hasDirectedExchange :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ ℱ : Finset (Finset (Fin n)), IsAtomicFamily ℱ → HasDirectedExchange ℱ →
        (2 : ℝ) ^ ((1 / 2 - ε) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (#ℱ : ℝ) := by
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_two_rpow_half_le_card_of_hasDirectedExchange] with n hn1 hhalf ℱ hatom hex
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hn1)
  have hexp_le :
      (1 / 2 - ε) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) ≤
        (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (by linarith : 1 / 2 - ε ≤ (1 / 2 : ℝ))
      (by positivity : 0 ≤ Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ))
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le).trans (hhalf ℱ hatom hex)

/-- Explicit `o(1)` sequence form of the `(1 / 2 + o(1)) √n log₂ n` lower bound: there exists a
sequence `o_fn : ℕ → ℝ` tending to `0` (independent of `ℱ`) such that eventually every atomic
directed-exchange family `ℱ` on `Fin n` satisfies
`(2 : ℝ) ^ ((1 / 2 + o_fn n) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (#ℱ : ℝ)`. -/
theorem exists_tendsto_zero_eventually_two_rpow_half_add_le_card :
    ∃ o_fn : ℕ → ℝ, Filter.Tendsto o_fn Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
        IsAtomicFamily ℱ → HasDirectedExchange ℱ →
          (2 : ℝ) ^ ((1 / 2 + o_fn n) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (#ℱ : ℝ) := by
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
  filter_upwards [eventually_two_rpow_half_le_card_of_hasDirectedExchange] with n hn ℱ hatom hex
  simpa using hn ℱ hatom hex

end AsymptoticBounds

/-! ### 4. Concrete Non-Vacuity Witnesses on `Fin 6` -/

section NonVacuity

/-- Non-vacuity specialization on `Fin 6` (`s = 2`, `t = 2`, `2 * 2 + 2.choose 2 = 5 ≤ 6`): every
atomic directed-exchange family `ℱ` on `Fin 6` has cardinality at least `1 + 2 + 4 = 7`. -/
theorem seven_le_card_of_hasDirectedExchange_fin_six {ℱ : Finset (Finset (Fin 6))}
    (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ) :
    7 ≤ #ℱ := by
  have hsum := sum_pow_le_card_of_hasDirectedExchange (s := 2) (t := 2) hatom hex
    (by decide) (by decide)
  simpa [sum_range_succ] using hsum

private def leFourFinSix : Finset (Finset (Fin 6)) :=
  univ.filter fun A ↦ #A ≤ 4

private lemma mem_leFourFinSix_iff {A : Finset (Fin 6)} :
    A ∈ leFourFinSix ↔ #A ≤ 4 := by
  simp [leFourFinSix]

/-- Joint non-vacuity witness on `Fin 6`: the family of subsets of `Fin 6` of cardinality at most
`4` is a proper (`#ℱ < 2 ^ 6`), non-bilateral atomic directed-exchange family of rank `4`
satisfying `7 ≤ #ℱ`. -/
theorem exists_proper_hasDirectedExchange_fin_six :
    ∃ ℱ : Finset (Finset (Fin 6)),
      IsAtomicFamily ℱ ∧ HasDirectedExchange ℱ ∧ ¬ HasBilateralExchange ℱ ∧
        setSystemRank ℱ = 4 ∧ 7 ≤ #ℱ ∧ #ℱ < 2 ^ 6 := by
  have hatom : IsAtomicFamily leFourFinSix :=
    ⟨by simp [mem_leFourFinSix_iff], fun a ↦ by simp [mem_leFourFinSix_iff]⟩
  have hsize : HasSizeExchange leFourFinSix := fun A hA B _ _ hBne hdisj hle ↦ by
    rw [mem_leFourFinSix_iff] at hA
    have hsum : #A + #B ≤ 6 := by
      rw [← card_union_of_disjoint hdisj]
      simpa [Fintype.card_fin] using card_le_univ (A ∪ B)
    obtain ⟨b, hb⟩ := hBne
    refine ⟨b, hb, ?_⟩
    rw [mem_leFourFinSix_iff, card_insert_of_notMem (disjoint_right.mp hdisj hb)]
    omega
  have hex : HasDirectedExchange leFourFinSix := hsize.hasDirectedExchange
  refine ⟨leFourFinSix, hatom, hex, ?_, ?_,
    seven_le_card_of_hasDirectedExchange_fin_six hatom hex, ?_⟩
  · intro hbi
    have h0 : ({0} : Finset (Fin 6)) ∈ leFourFinSix := by simp [mem_leFourFinSix_iff]
    have hB : ({1, 2, 3, 4} : Finset (Fin 6)) ∈ leFourFinSix := by
      rw [mem_leFourFinSix_iff]; decide
    obtain ⟨⟨a, ha, haB⟩, -⟩ :=
      hbi {0} h0 {1, 2, 3, 4} hB (singleton_nonempty 0) ⟨1, by simp⟩ (by decide)
    rw [mem_singleton.mp ha, mem_leFourFinSix_iff] at haB
    revert haB; decide
  · refine le_antisymm (setSystemRank_le_iff.mpr fun A hA ↦ mem_leFourFinSix_iff.mp hA) ?_
    have hB : ({1, 2, 3, 4} : Finset (Fin 6)) ∈ leFourFinSix := by
      rw [mem_leFourFinSix_iff]; decide
    exact (by decide : #({1, 2, 3, 4} : Finset (Fin 6)) = 4) ▸ card_le_setSystemRank hB
  · have hstrict : leFourFinSix ⊂ (univ : Finset (Finset (Fin 6))) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦ ?_⟩
      have huniv : (univ : Finset (Fin 6)) ∈ leFourFinSix := hEq ▸ mem_univ _
      rw [mem_leFourFinSix_iff, card_univ, Fintype.card_fin] at huniv
      omega
    simpa [Fintype.card_fin] using card_lt_card hstrict

end NonVacuity

end Papers.arxiv_2103_14358
