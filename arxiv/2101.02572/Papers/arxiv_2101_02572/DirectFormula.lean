module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Levasseur, ""Pass the Buck" on a
   Rooted Tree", arXiv:2101.02572, https://arxiv.org/abs/2101.02572. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02572.Defs
public import Mathlib.Algebra.GCDMonoid.Finset

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorems 1 and 2: Direct Computation of the Period and Restoration Function

This module formalizes Section 3 (`x:section:s-direct-computation`, lines 554–586) of
Kenneth Levasseur's *"Pass the Buck" on a Rooted Tree* (`arXiv:2101.02572`):

1. **Theorem 1 (`x:men:eq-0`, `theorem_one_period`)**: for any rooted finite graph/tree `(T, v)`,
   `P(T) = (m + 2) * R_T(v) - ∑_{i=1}^m R_T(v_i)` (equivalently `P(T) = T.restorationTotal v +
   R_T(v)`), together with the single-child extension identity
   `R_{T'}(some u) = R_T(u)` and trivial-tree base case `R(ε) = 1, P(ε) = 2`.
2. **Theorem 2 (`x:men:eq-1`, `x:men:eq-2`)**: proved both for constructive subtree joining
   (`theorem_two_rootedJoin_root`, `theorem_two_rootedJoin_child`) and internally on any rooted
   tree `(T, hT, v)` via child sectors (`theorem_two_tree_root`, `theorem_two_tree_sector`), along
   with the induced Pass-the-Buck winning probability formulas and the Section 3 worked example `𝒯`.

## Source correspondence

Formalizes Theorem 1 (`x:men:eq-0`, lines 554–562), Theorem 2 (`x:men:eq-1`, `x:men:eq-2`,
lines 564–578), and the worked example (lines 579–585) in
`PassTheBuckRootedTree_source.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_02572

open Finset Matrix ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### 1. Theorem 1: Period of a Rooted Tree -/

section TheoremOne

variable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]

private lemma optionSingleton_neighborFinset_none (r : V) :
    (SimpleGraph.optionTreeOfForest T {r}).neighborFinset none = {some r} := by
  ext x
  cases x with
  | none =>
    simp only [mem_neighborFinset, Finset.mem_singleton, reduceCtorEq, iff_false]
    exact SimpleGraph.optionTreeOfForest_adj_none T {r}
  | some u =>
    simp [mem_neighborFinset, SimpleGraph.optionTreeOfForest_adj_none_some, Set.mem_singleton_iff]

private lemma optionSingleton_degree_none (r : V) :
    (SimpleGraph.optionTreeOfForest T {r}).degree none = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, optionSingleton_neighborFinset_none,
    Finset.card_singleton]

private lemma optionSingleton_neighborFinset_some_root (r : V) :
    (SimpleGraph.optionTreeOfForest T {r}).neighborFinset (some r) =
      insert none ((T.neighborFinset r).image Option.some) := by
  ext x
  cases x with
  | none => simp [mem_neighborFinset]
  | some u =>
    simp [mem_neighborFinset, SimpleGraph.optionTreeOfForest_adj_some]

private lemma optionSingleton_degree_some_root (r : V) :
    (SimpleGraph.optionTreeOfForest T {r}).degree (some r) = T.degree r + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, optionSingleton_neighborFinset_some_root,
    Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective (α := V)),
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma optionSingleton_neighborFinset_some_ne {r u : V} (hu : u ≠ r) :
    (SimpleGraph.optionTreeOfForest T {r}).neighborFinset (some u) =
      (T.neighborFinset u).image Option.some := by
  ext x
  cases x with
  | none => simp [mem_neighborFinset, hu]
  | some w => simp [mem_neighborFinset, SimpleGraph.optionTreeOfForest_adj_some]

private lemma optionSingleton_degree_some_ne {r u : V} (hu : u ≠ r) :
    (SimpleGraph.optionTreeOfForest T {r}).degree (some u) = T.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, optionSingleton_neighborFinset_some_ne T hu,
    Finset.card_image_of_injective _ (Option.some_injective (α := V)),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- On the single-child extension `T' = optionTreeOfForest T {r}`, the restoration vector at
`none` equals `T.restorationTotal r + R_T(r)` at `none` and `R_T(u)` at `some u`. -/
theorem abacusRestoration_optionTreeOfForest_singleton (r : V) :
    (SimpleGraph.optionTreeOfForest T {r}).abacusRestoration none = fun
      | none => T.restorationTotal r + restorationNumber T r
      | some u => restorationFun T r u := by
  let T' := SimpleGraph.optionTreeOfForest T {r}
  let g : Option V → ℕ := fun
    | none => T.restorationTotal r + restorationNumber T r
    | some u => restorationFun T r u
  have hg_pos : 0 < g none := Nat.add_pos_left (T.restorationTotal_pos r) _
  have hrow_some : ∀ u : V, (T'.augLaplacian ℤ *ᵥ fun x ↦ (g x : ℤ)) (some u) = 0 := by
    intro u
    rw [T'.augLaplacian_mulVec_apply]
    by_cases hu : u = r
    · subst hu
      rw [optionSingleton_degree_some_root, optionSingleton_neighborFinset_some_root,
        Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
      have hbal := congrFun (T.augLaplacian_mulVec_abacusRestoration u) u
      rw [T.augLaplacian_mulVec_apply, Pi.smul_apply, Pi.single_apply] at hbal
      simp only [↓reduceIte, smul_eq_mul, mul_one] at hbal
      simp only [g, restorationNumber_def, restorationFun_apply]
      push_cast
      linarith
    · rw [optionSingleton_degree_some_ne T hu, optionSingleton_neighborFinset_some_ne T hu,
        Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
      have hbal := congrFun (T.augLaplacian_mulVec_abacusRestoration r) u
      rw [T.augLaplacian_mulVec_apply, Pi.smul_apply, Pi.single_apply] at hbal
      simp only [hu, ↓reduceIte, smul_eq_mul, mul_zero] at hbal
      simp only [g, restorationFun_apply]
      exact hbal
  have hrow_none : (T'.augLaplacian ℤ *ᵥ fun x ↦ (g x : ℤ)) none =
      ((∑ x : Option V, g x : ℕ) : ℤ) := by
    rw [T'.augLaplacian_mulVec_apply, optionSingleton_degree_none,
      optionSingleton_neighborFinset_none, Finset.sum_singleton, Fintype.sum_option]
    simp only [g, restorationNumber_def, restorationFun_apply]
    rw [T.restorationTotal_def]
    push_cast
    ring
  have hg_mul : T'.augLaplacian ℤ *ᵥ (fun x ↦ (g x : ℤ)) =
      ((∑ x : Option V, g x : ℕ) : ℤ) • Pi.single none 1 := by
    ext x
    cases x with
    | none => simp [hrow_none]
    | some u => simp [hrow_some u]
  have hg_res : T'.IsRestorationVector none g :=
    (T'.isRestorationVector_iff none g).mpr ⟨hg_pos, ∑ x : Option V, g x, hg_mul⟩
  have hmin : g none ≤ T'.abacusRestoration none none := by
    let f' := T'.abacusRestoration none
    let fSub : V → ℕ := fun u ↦ f' (some u)
    have hf'_row_some : ∀ u : V, (T'.augLaplacian ℤ *ᵥ fun x ↦ (f' x : ℤ)) (some u) = 0 := by
      intro u
      have h := congrFun (T'.augLaplacian_mulVec_abacusRestoration none) (some u)
      simpa using h
    have hf'_row_none : (T'.augLaplacian ℤ *ᵥ fun x ↦ (f' x : ℤ)) none =
        ((T'.restorationTotal none : ℕ) : ℤ) := by
      have h := congrFun (T'.augLaplacian_mulVec_abacusRestoration none) none
      simpa using h
    have hf'_sum : (f' none : ℤ) - (f' (some r) : ℤ) = ∑ u : V, (f' (some u) : ℤ) := by
      rw [T'.augLaplacian_mulVec_apply, optionSingleton_degree_none,
        optionSingleton_neighborFinset_none, Finset.sum_singleton] at hf'_row_none
      rw [T'.restorationTotal_def, Fintype.sum_option] at hf'_row_none
      push_cast at hf'_row_none
      linarith
    have hfSub_pos : 0 < fSub r := by
      rcases Nat.eq_zero_or_pos (fSub r) with h0 | hpos
      · have hsr := hf'_row_some r
        rw [T'.augLaplacian_mulVec_apply, optionSingleton_degree_some_root,
          optionSingleton_neighborFinset_some_root, Finset.sum_insert (by simp),
          Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)] at hsr
        have hf0 : f' (some r) = 0 := h0
        have hsum_nn : 0 ≤ ∑ u ∈ T.neighborFinset r, (f' (some u) : ℤ) :=
          Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
        have hnone_pos : 0 < f' none := T'.abacusRestoration_root_pos none
        rw [hf0] at hsr
        push_cast at hsr
        omega
      · exact hpos
    let Nsub : ℕ := f' none - f' (some r)
    have hle_nr : f' (some r) ≤ f' none := by
      have hsum_nn : 0 ≤ ∑ u : V, (f' (some u) : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      omega
    have hfSub_mul : T.augLaplacian ℤ *ᵥ (fun u ↦ (fSub u : ℤ)) =
        (Nsub : ℤ) • Pi.single r 1 := by
      ext u
      by_cases hu : u = r
      · subst hu
        have hsr := hf'_row_some u
        rw [T'.augLaplacian_mulVec_apply, optionSingleton_degree_some_root,
          optionSingleton_neighborFinset_some_root, Finset.sum_insert (by simp),
          Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)] at hsr
        rw [T.augLaplacian_mulVec_apply, Pi.smul_apply, Pi.single_apply]
        dsimp only [Nsub, fSub]
        simp only [↓reduceIte, smul_eq_mul, mul_one, Int.ofNat_sub hle_nr]
        push_cast at hsr ⊢
        linarith
      · have hsu := hf'_row_some u
        rw [T'.augLaplacian_mulVec_apply, optionSingleton_degree_some_ne T hu,
          optionSingleton_neighborFinset_some_ne T hu,
          Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)] at hsu
        rw [T.augLaplacian_mulVec_apply, Pi.smul_apply, Pi.single_apply]
        simp only [hu, ↓reduceIte, smul_eq_mul, mul_zero]
        exact hsu
    have hfSub_res : T.IsRestorationVector r fSub :=
      (T.isRestorationVector_iff r fSub).mpr ⟨hfSub_pos, Nsub, hfSub_mul⟩
    obtain ⟨q, hqpos, hfq⟩ :=
      SimpleGraph.exists_smul_abacusRestoration_of_isRestorationVector hfSub_res
    have hsum_eq : ∑ u : V, fSub u = q * T.restorationTotal r := by
      have hcon : ∀ u : V, fSub u = q * T.abacusRestoration r u := fun u ↦ by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hfq u
      simp_rw [hcon, ← Finset.mul_sum, ← T.restorationTotal_def]
    have hfr_eq : f' (some r) = q * restorationNumber T r := by
      simpa [fSub, restorationNumber_def, Pi.smul_apply, smul_eq_mul] using congrFun hfq r
    have hnone_eq : f' none = q * g none := by
      have h1 : f' none = (∑ u : V, fSub u) + f' (some r) := by
        exact_mod_cast (by
          linarith : (f' none : ℤ) = ∑ u : V, (f' (some u) : ℤ) + (f' (some r) : ℤ))
      rw [h1, hsum_eq, hfr_eq]
      dsimp only [g]
      ring
    change g none ≤ f' none
    rw [hnone_eq]
    exact Nat.le_mul_of_pos_left _ hqpos
  exact (SimpleGraph.abacusRestoration_eq_of_isRestorationVector_le hg_res hmin).symm

/-- Exact period-total relation: `P(T) = T.restorationTotal r + R_T(r)`. -/
theorem treePeriod_eq_restorationTotal_add (r : V) :
    treePeriod T r = T.restorationTotal r + restorationNumber T r := by
  rw [treePeriod_def, restorationNumber_def]
  exact congrFun (abacusRestoration_optionTreeOfForest_singleton T r) none

/-- In the single-child extension `T' = optionTreeOfForest T {r}`, every vertex `u` of `T`
retains its restoration value: `R_{T'}(some u) = R_T(u)`. -/
theorem restorationFun_optionTreeOfForest_some (r u : V) :
    restorationFun (SimpleGraph.optionTreeOfForest T {r}) none (some u) =
      restorationFun T r u := by
  rw [restorationFun_apply]
  exact congrFun (abacusRestoration_optionTreeOfForest_singleton T r) (some u)

/-- Every rooted finite graph has `2 ≤ treePeriod T r`. -/
theorem two_le_treePeriod (r : V) : 2 ≤ treePeriod T r := by
  rw [treePeriod_eq_restorationTotal_add]
  have h1 := T.restorationTotal_pos r
  have h2 := restorationNumber_pos T r
  omega

/-- Every rooted finite graph satisfies `restorationNumber T r < treePeriod T r`. -/
theorem restorationNumber_lt_treePeriod (r : V) :
    restorationNumber T r < treePeriod T r := by
  rw [treePeriod_eq_restorationTotal_add]
  have h1 := T.restorationTotal_pos r
  omega

/-- **Theorem 1 (`x:men:eq-0`, integer form)**:
`P(T) = (m + 2) * R_T(v) - ∑_{i=1}^m R_T(v_i)`. -/
theorem theorem_one_period_int (v : V) :
    (treePeriod T v : ℤ) =
      ((T.degree v : ℤ) + 2) * (restorationNumber T v : ℤ) -
        ∑ w ∈ T.neighborFinset v, (restorationFun T v w : ℤ) := by
  rw [treePeriod_eq_restorationTotal_add, restorationNumber_def]
  have hbal := congrFun (T.augLaplacian_mulVec_abacusRestoration v) v
  rw [T.augLaplacian_mulVec_apply, Pi.smul_apply, Pi.single_apply] at hbal
  simp only [↓reduceIte, smul_eq_mul, mul_one, restorationFun_apply] at hbal ⊢
  push_cast
  linarith

/-- Neighbor-sum bound accompanying Theorem 1:
`∑_{w ~ v} R_T(w) ≤ (deg_T(v) + 2) * R_T(v)`. -/
theorem sum_neighbors_restorationFun_le (v : V) :
    ∑ w ∈ T.neighborFinset v, restorationFun T v w ≤
      (T.degree v + 2) * restorationNumber T v := by
  have h := theorem_one_period_int T v
  have hp : 0 ≤ (treePeriod T v : ℤ) := Int.natCast_nonneg _
  exact_mod_cast (by linarith :
    ∑ w ∈ T.neighborFinset v, (restorationFun T v w : ℤ) ≤
      ((T.degree v : ℤ) + 2) * (restorationNumber T v : ℤ))

/-- **Theorem 1 (`x:men:eq-0`, `ℕ` form)**:
`P(T) = (m + 2) * R_T(v) - ∑_{w ∈ N_T(v)} R_T(w)`. -/
theorem theorem_one_period (v : V) :
    treePeriod T v =
      (T.degree v + 2) * restorationNumber T v -
        ∑ w ∈ T.neighborFinset v, restorationFun T v w := by
  have h := theorem_one_period_int T v
  have hle := sum_neighbors_restorationFun_le T v
  exact_mod_cast (show (treePeriod T v : ℤ) =
      (((T.degree v + 2) * restorationNumber T v -
        ∑ w ∈ T.neighborFinset v, restorationFun T v w : ℕ) : ℤ) by
    rw [Int.ofNat_sub hle]
    push_cast
    exact h)

/-- **Theorem 1 (`x:men:eq-0`, rooted-tree child form)**: on a rooted tree `(T, hT, v)` with
children `v₁, ..., vₘ ∈ hT.childrenFinset v v`,
`P(T) = (m + 2) * R_T(v) - ∑_{i=1}^m R_T(v_i)`. -/
theorem theorem_one_period_tree (hT : T.IsTree) (v : V) :
    treePeriod T v =
      (#(hT.childrenFinset v v) + 2) * restorationNumber T v -
        ∑ c ∈ hT.childrenFinset v v, restorationFun T v c := by
  rw [childrenFinset_root_eq_neighborFinset T hT v,
    SimpleGraph.card_neighborFinset_eq_degree]
  exact theorem_one_period T v

/-- Base case (`m = 0`, Section 3 line 579): the trivial one-vertex tree `ε(v)` has
`R(ε) = 1`, `P(ε) = 2`, and `passTheBuckWinProb v v = 1`. -/
theorem trivial_tree_restoration_and_period {U : Type*} [Fintype U] [DecidableEq U]
    [Subsingleton U] (G : SimpleGraph U) [DecidableRel G.Adj] (r : U) :
    restorationNumber G r = 1 ∧ treePeriod G r = 2 ∧ G.passTheBuckWinProb r r = 1 := by
  have hdeg : G.degree r = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_neighborFinset] at hw
    exact hw.ne (Subsingleton.elim r w)
  have htot : G.restorationTotal r = restorationNumber G r := by
    rw [G.restorationTotal_def, restorationNumber_def]
    exact Fintype.sum_subsingleton _ r
  have hmul1 : G.augLaplacian ℤ *ᵥ (fun _ ↦ (1 : ℤ)) = (1 : ℤ) • Pi.single r 1 := by
    ext u
    have hur : u = r := Subsingleton.elim u r
    subst hur
    rw [G.augLaplacian_mulVec_apply, hdeg]
    have hnb : ∑ x ∈ G.neighborFinset u, (1 : ℤ) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [mem_neighborFinset] at hx
      exact False.elim (hx.ne (Subsingleton.elim u x))
    rw [hnb]
    simp
  have hres1 : G.IsRestorationVector r (fun _ ↦ 1) :=
    (G.isRestorationVector_iff r (fun _ ↦ 1)).mpr ⟨Nat.zero_lt_one, 1, hmul1⟩
  have hle : restorationNumber G r ≤ 1 := by
    rw [restorationNumber_def]
    exact G.abacusRestoration_root_le r hres1
  have hpos := restorationNumber_pos G r
  have h1 : restorationNumber G r = 1 := by omega
  have h2 : treePeriod G r = 2 := by
    rw [treePeriod_eq_restorationTotal_add, htot, h1]
  have h3 : G.passTheBuckWinProb r r = 1 := by
    rw [G.passTheBuckWinProb_eq_abacusRestoration, ← restorationNumber_def, htot, h1]
    norm_num
  exact ⟨h1, h2, h3⟩

end TheoremOne

/-! ### 2. Theorem 2: Combining Rooted Subtrees -/

section TheoremTwoRootedJoin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : ι → Type*} [∀ i : ι, Fintype (W i)] [∀ i : ι, DecidableEq (W i)]
variable (F : ∀ i : ι, SimpleGraph (W i)) [∀ i : ι, DecidableRel (F i).Adj]
variable (roots : ∀ i : ι, W i)

/-- **Theorem 2 (`x:men:eq-1` and `x:men:eq-2`, constructive `rootedJoin` form)**:
In `T' = RootedTree(none, F₁, ..., Fₘ)`:
1. `R_{T'}(none) = lcm_{i} P(F_i)`,
2. for every `k` and vertex `w` of `F_k`,
   `R_{T'}(some ⟨k, w⟩) = (R_{T'}(none) / P(F_k)) * R_{F_k}(w)`. -/
theorem abacusRestoration_rootedJoin :
    let T' := rootedJoin F roots
    let L : ℕ := (Finset.univ : Finset ι).lcm fun i ↦ treePeriod (F i) (roots i)
    T'.abacusRestoration none = fun
      | none => L
      | some ⟨k, w⟩ => (L / treePeriod (F k) (roots k)) * restorationFun (F k) (roots k) w := by
  intro T' L
  have hL_pos : 0 < L := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    intro i _
    exact (treePeriod_pos (F i) (roots i)).ne'
  have hP_dvd : ∀ k : ι, treePeriod (F k) (roots k) ∣ L := fun k ↦
    Finset.dvd_lcm (Finset.mem_univ k)
  let q : ι → ℕ := fun k ↦ L / treePeriod (F k) (roots k)
  have hq_mul : ∀ k : ι, q k * treePeriod (F k) (roots k) = L := fun k ↦
    Nat.div_mul_cancel (hP_dvd k)
  let g : Option (Σ i : ι, W i) → ℕ := fun
    | none => L
    | some ⟨k, w⟩ => q k * restorationFun (F k) (roots k) w
  have hg_pos : 0 < g none := hL_pos
  have hrow_some_ne : ∀ (k : ι) (w : W k), w ≠ roots k →
      (T'.augLaplacian ℤ *ᵥ fun x ↦ (g x : ℤ)) (some ⟨k, w⟩) = 0 := by
    intro k w hw
    rw [T'.augLaplacian_mulVec_apply, rootedJoin_degree_some_ne F roots k hw,
      rootedJoin_neighborFinset_some_ne F roots k hw,
      Finset.sum_image (fun _ _ _ _ h ↦
        eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2)]
    have hbal := congrFun ((F k).augLaplacian_mulVec_abacusRestoration (roots k)) w
    rw [(F k).augLaplacian_mulVec_apply, Pi.smul_apply, Pi.single_apply] at hbal
    simp only [hw, ↓reduceIte, smul_eq_mul, mul_zero] at hbal
    simp only [g, restorationFun_apply]
    push_cast
    calc (((F k).degree w : ℤ) + 1) * ((q k : ℤ) * ((F k).abacusRestoration (roots k) w : ℤ)) -
          ∑ u ∈ (F k).neighborFinset w, (q k : ℤ) * ((F k).abacusRestoration (roots k) u : ℤ)
        = (q k : ℤ) * ((((F k).degree w : ℤ) + 1) * ((F k).abacusRestoration (roots k) w : ℤ) -
            ∑ u ∈ (F k).neighborFinset w, ((F k).abacusRestoration (roots k) u : ℤ)) := by
          rw [← Finset.mul_sum]; ring
      _ = (q k : ℤ) * 0 := by rw [hbal]
      _ = 0 := mul_zero _
  have hrow_some_root : ∀ k : ι,
      (T'.augLaplacian ℤ *ᵥ fun x ↦ (g x : ℤ)) (some ⟨k, roots k⟩) = 0 := by
    intro k
    rw [T'.augLaplacian_mulVec_apply, rootedJoin_degree_some_root F roots k,
      rootedJoin_neighborFinset_some_root F roots k,
      Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦
        eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2)]
    have ht1 := theorem_one_period_int (F k) (roots k)
    simp only [g, restorationNumber_def, restorationFun_apply] at ht1 ⊢
    have hmulZ : (q k : ℤ) * (treePeriod (F k) (roots k) : ℤ) = (L : ℤ) := by
      exact_mod_cast hq_mul k
    push_cast
    calc ((((F k).degree (roots k) : ℤ) + 1 + 1) *
            ((q k : ℤ) * ((F k).abacusRestoration (roots k) (roots k) : ℤ)) -
            ((L : ℤ) + ∑ u ∈ (F k).neighborFinset (roots k),
              (q k : ℤ) * ((F k).abacusRestoration (roots k) u : ℤ)))
        = (q k : ℤ) * ((((F k).degree (roots k) : ℤ) + 2) *
            ((F k).abacusRestoration (roots k) (roots k) : ℤ) -
            ∑ u ∈ (F k).neighborFinset (roots k), ((F k).abacusRestoration (roots k) u : ℤ)) -
            (L : ℤ) := by
          rw [← Finset.mul_sum]; ring
      _ = (q k : ℤ) * (treePeriod (F k) (roots k) : ℤ) - (L : ℤ) := by rw [← ht1]
      _ = 0 := by rw [hmulZ, sub_self]
  have hrow_none : (T'.augLaplacian ℤ *ᵥ fun x ↦ (g x : ℤ)) none =
      ((∑ x : Option (Σ i : ι, W i), g x : ℕ) : ℤ) := by
    rw [T'.augLaplacian_mulVec_apply, rootedJoin_degree_none F roots,
      rootedJoin_neighborFinset_none F roots,
      Finset.sum_image (fun _ _ _ _ h ↦ (Sigma.mk.inj_iff.mp (Option.some.inj h)).1)]
    rw [Fintype.sum_option, Fintype.sum_sigma]
    have hsplit : ∀ k : ι,
        (q k : ℤ) * ((F k).abacusRestoration (roots k) (roots k) : ℤ) =
          (L : ℤ) - (q k : ℤ) * ∑ w : W k, ((F k).abacusRestoration (roots k) w : ℤ) := by
      intro k
      have ht := treePeriod_eq_restorationTotal_add (F k) (roots k)
      rw [(F k).restorationTotal_def, restorationNumber_def] at ht
      have hmulZ : (q k : ℤ) * (treePeriod (F k) (roots k) : ℤ) = (L : ℤ) := by
        exact_mod_cast hq_mul k
      have htZ : (treePeriod (F k) (roots k) : ℤ) =
          (∑ w : W k, ((F k).abacusRestoration (roots k) w : ℤ)) +
            ((F k).abacusRestoration (roots k) (roots k) : ℤ) := by
        exact_mod_cast ht
      nlinarith
    simp only [g, restorationFun_apply]
    push_cast
    have hsum1 : ∑ k : ι, (q k : ℤ) * ((F k).abacusRestoration (roots k) (roots k) : ℤ) =
        (Fintype.card ι : ℤ) * (L : ℤ) -
          ∑ k : ι, ∑ w : W k, (q k : ℤ) * ((F k).abacusRestoration (roots k) w : ℤ) := by
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [hsum1]
    ring
  have hg_mul : T'.augLaplacian ℤ *ᵥ (fun x ↦ (g x : ℤ)) =
      ((∑ x : Option (Σ i : ι, W i), g x : ℕ) : ℤ) • Pi.single none 1 := by
    ext x
    rcases x with _ | ⟨k, w⟩
    · simp [hrow_none]
    · by_cases hw : w = roots k
      · subst hw; simp [hrow_some_root k]
      · simp [hrow_some_ne k w hw]
  have hg_res : T'.IsRestorationVector none g :=
    (T'.isRestorationVector_iff none g).mpr ⟨hg_pos, ∑ x : Option (Σ i : ι, W i), g x, hg_mul⟩
  have hmin : g none ≤ T'.abacusRestoration none none := by
    let f' := T'.abacusRestoration none
    have hdvd : ∀ k : ι, treePeriod (F k) (roots k) ∣ f' none := by
      intro k
      let hkVec : Option (W k) → ℕ := fun
        | none => f' none
        | some w => f' (some ⟨k, w⟩)
      have hk_pos : 0 < hkVec none := T'.abacusRestoration_root_pos none
      let Sk := SimpleGraph.optionTreeOfForest (F k) {roots k}
      have hk_some : ∀ w : W k,
          (Sk.augLaplacian ℤ *ᵥ fun z ↦ (hkVec z : ℤ)) (some w) = 0 := by
        intro w
        have hstep := congrFun (T'.augLaplacian_mulVec_abacusRestoration none) (some ⟨k, w⟩)
        simp only [Pi.smul_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul,
          mul_zero] at hstep
        rw [Sk.augLaplacian_mulVec_apply]
        rw [T'.augLaplacian_mulVec_apply] at hstep
        by_cases hw : w = roots k
        · subst hw
          rw [optionSingleton_degree_some_root, optionSingleton_neighborFinset_some_root,
            Finset.sum_insert (by simp),
            Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
          rw [rootedJoin_degree_some_root, rootedJoin_neighborFinset_some_root,
            Finset.sum_insert (by simp),
            Finset.sum_image (fun _ _ _ _ h ↦
              eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2)] at hstep
          exact hstep
        · rw [optionSingleton_degree_some_ne (F k) hw,
            optionSingleton_neighborFinset_some_ne (F k) hw,
            Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
          rw [rootedJoin_degree_some_ne F roots k hw,
            rootedJoin_neighborFinset_some_ne F roots k hw,
            Finset.sum_image (fun _ _ _ _ h ↦
              eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2)] at hstep
          exact hstep
      have hfk_sum : (f' none : ℤ) - (f' (some ⟨k, roots k⟩) : ℤ) =
          ∑ w : W k, (f' (some ⟨k, w⟩) : ℤ) := by
        have hsum_Fk := (F k).sum_augLaplacian_mulVec ℤ (fun w ↦ (f' (some ⟨k, w⟩) : ℤ))
        have hsplit_Fk : ∀ w : W k,
            ((F k).augLaplacian ℤ *ᵥ fun u ↦ (f' (some ⟨k, u⟩) : ℤ)) w =
              if w = roots k then (f' none : ℤ) - (f' (some ⟨k, roots k⟩) : ℤ) else 0 := by
          intro w
          have hs := hk_some w
          rw [Sk.augLaplacian_mulVec_apply] at hs
          by_cases hw : w = roots k
          · subst hw
            rw [optionSingleton_degree_some_root, optionSingleton_neighborFinset_some_root,
              Finset.sum_insert (by simp),
              Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)] at hs
            rw [(F k).augLaplacian_mulVec_apply]
            simp only [↓reduceIte]
            simp only [hkVec] at hs
            push_cast at hs ⊢
            linarith
          · rw [optionSingleton_degree_some_ne (F k) hw,
              optionSingleton_neighborFinset_some_ne (F k) hw,
              Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)] at hs
            rw [(F k).augLaplacian_mulVec_apply]
            simp only [hw, ↓reduceIte]
            exact hs
        simp only [hsplit_Fk, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_Fk
        exact hsum_Fk
      have hk_none : (Sk.augLaplacian ℤ *ᵥ fun z ↦ (hkVec z : ℤ)) none =
          ((∑ z : Option (W k), hkVec z : ℕ) : ℤ) := by
        rw [Sk.augLaplacian_mulVec_apply, optionSingleton_degree_none,
          optionSingleton_neighborFinset_none, Finset.sum_singleton, Fintype.sum_option]
        simp only [hkVec]
        push_cast
        linarith
      have hk_mul : Sk.augLaplacian ℤ *ᵥ (fun z ↦ (hkVec z : ℤ)) =
          ((∑ z : Option (W k), hkVec z : ℕ) : ℤ) • Pi.single none 1 := by
        ext z
        cases z with
        | none => simp [hk_none]
        | some w => simp [hk_some w]
      have hk_res : Sk.IsRestorationVector none hkVec :=
        (Sk.isRestorationVector_iff none hkVec).mpr ⟨hk_pos, ∑ z : Option (W k), hkVec z, hk_mul⟩
      obtain ⟨qk, _, hqk⟩ :=
        SimpleGraph.exists_smul_abacusRestoration_of_isRestorationVector hk_res
      have hnone_eq : f' none = qk * treePeriod (F k) (roots k) := by
        simpa [hkVec, treePeriod_def, restorationNumber_def, Pi.smul_apply, smul_eq_mul] using
          congrFun hqk none
      exact ⟨qk, by rw [hnone_eq, mul_comm]⟩
    exact Nat.le_of_dvd (T'.abacusRestoration_root_pos none) (Finset.lcm_dvd fun k _ ↦ hdvd k)
  exact (SimpleGraph.abacusRestoration_eq_of_isRestorationVector_le hg_res hmin).symm

/-- **Theorem 2 (`x:men:eq-1`, constructive `rootedJoin` form)**:
`R_{T'}(none) = lcm_{i} P(F_i)`. -/
theorem theorem_two_rootedJoin_root :
    restorationNumber (rootedJoin F roots) none =
      (Finset.univ : Finset ι).lcm fun i ↦ treePeriod (F i) (roots i) := by
  rw [restorationNumber_def]
  exact congrFun (abacusRestoration_rootedJoin F roots) none

/-- Every subtree period `P(F_k)` divides the joined root restoration number `R_{T'}(none)`. -/
theorem treePeriod_dvd_restorationNumber_rootedJoin (k : ι) :
    treePeriod (F k) (roots k) ∣ restorationNumber (rootedJoin F roots) none := by
  rw [theorem_two_rootedJoin_root]
  exact Finset.dvd_lcm (Finset.mem_univ k)

/-- **Theorem 2 (`x:men:eq-2`, constructive `rootedJoin` form)**:
For every child `k` and vertex `w` of `F_k`,
`R_{T'}(some ⟨k, w⟩) = (R_{T'}(none) / P(F_k)) * R_{F_k}(w)`. -/
theorem theorem_two_rootedJoin_child (k : ι) (w : W k) :
    restorationFun (rootedJoin F roots) none (some ⟨k, w⟩) =
      (restorationNumber (rootedJoin F roots) none / treePeriod (F k) (roots k)) *
        restorationFun (F k) (roots k) w := by
  rw [restorationFun_apply, theorem_two_rootedJoin_root F roots]
  exact congrFun (abacusRestoration_rootedJoin F roots) (some ⟨k, w⟩)

/-- Exact multiplication version of Theorem 2 (`x:men:eq-2`):
`P(F_k) * R_{T'}(some ⟨k, w⟩) = R_{T'}(none) * R_{F_k}(w)`. -/
theorem theorem_two_rootedJoin_child_mul (k : ι) (w : W k) :
    treePeriod (F k) (roots k) * restorationFun (rootedJoin F roots) none (some ⟨k, w⟩) =
      restorationNumber (rootedJoin F roots) none * restorationFun (F k) (roots k) w := by
  rw [theorem_two_rootedJoin_child F roots k w, ← mul_assoc,
    Nat.mul_div_cancel' (treePeriod_dvd_restorationNumber_rootedJoin F roots k)]

/-- Total restoration sum for `rootedJoin F roots` in terms of child periods and totals. -/
theorem sum_restorationFun_rootedJoin :
    ∑ x : Option (Σ i : ι, W i), restorationFun (rootedJoin F roots) none x =
      restorationNumber (rootedJoin F roots) none +
        ∑ k : ι, (restorationNumber (rootedJoin F roots) none / treePeriod (F k) (roots k)) *
          ∑ w : W k, restorationFun (F k) (roots k) w := by
  conv_lhs => rw [Fintype.sum_option, Fintype.sum_sigma, ← restorationNumber_eq_restorationFun]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [theorem_two_rootedJoin_child F roots k, Finset.mul_sum]

/-- Pass-the-Buck winning probability at the root and at subtree vertices of
`rootedJoin F roots`. -/
theorem passTheBuckWinProb_rootedJoin (k : ι) (w : W k) :
    (rootedJoin F roots).passTheBuckWinProb none none =
      (restorationNumber (rootedJoin F roots) none : ℝ) /
        ∑ x : Option (Σ i : ι, W i), (restorationFun (rootedJoin F roots) none x : ℝ) ∧
    (rootedJoin F roots).passTheBuckWinProb none (some ⟨k, w⟩) =
      ((restorationNumber (rootedJoin F roots) none / treePeriod (F k) (roots k) : ℕ) : ℝ) *
        (restorationFun (F k) (roots k) w : ℝ) /
        ∑ x : Option (Σ i : ι, W i), (restorationFun (rootedJoin F roots) none x : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [passTheBuckWinProb_eq_restorationFun, restorationNumber_eq_restorationFun]
  · rw [passTheBuckWinProb_eq_restorationFun, theorem_two_rootedJoin_child F roots k w]
    push_cast; rfl

end TheoremTwoRootedJoin

/-! ### 3. Internal Child-Sector Formulation of Theorem 2 on Any Rooted Tree -/

section TheoremTwoInternal

private lemma restorationNumber_dec_eq {V : Type*} (T : SimpleGraph V)
    (hf1 hf2 : Fintype V) (hd1 hd2 : DecidableEq V)
    (ha1 ha2 : DecidableRel T.Adj) (r : V) :
    @restorationNumber V hf1 hd1 T ha1 r = @restorationNumber V hf2 hd2 T ha2 r := by
  have h1 : hf1 = hf2 := Subsingleton.elim _ _
  have h2 : hd1 = hd2 := Subsingleton.elim _ _
  have h3 : ha1 = ha2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst h1 h2 h3; rfl

private lemma restorationFun_dec_eq {V : Type*} (T : SimpleGraph V)
    (hf1 hf2 : Fintype V) (hd1 hd2 : DecidableEq V)
    (ha1 ha2 : DecidableRel T.Adj) (r w : V) :
    @restorationFun V hf1 hd1 T ha1 r w = @restorationFun V hf2 hd2 T ha2 r w := by
  have h1 : hf1 = hf2 := Subsingleton.elim _ _
  have h2 : hd1 = hd2 := Subsingleton.elim _ _
  have h3 : ha1 = ha2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst h1 h2 h3; rfl

private lemma treePeriod_dec_eq {V : Type*} (T : SimpleGraph V)
    (hf1 hf2 : Fintype V) (hd1 hd2 : DecidableEq V)
    (ha1 ha2 : DecidableRel T.Adj) (r : V) :
    @treePeriod V hf1 hd1 T ha1 r = @treePeriod V hf2 hd2 T ha2 r := by
  have h1 : hf1 = hf2 := Subsingleton.elim _ _
  have h2 : hd1 = hd2 := Subsingleton.elim _ _
  have h3 : ha1 = ha2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst h1 h2 h3; rfl

private lemma restorationTotal_dec_eq {V : Type*} (T : SimpleGraph V)
    (hf1 hf2 : Fintype V) (hd1 hd2 : DecidableEq V)
    (ha1 ha2 : DecidableRel T.Adj) (r : V) :
    @SimpleGraph.restorationTotal V hf1 hd1 T ha1 r =
      @SimpleGraph.restorationTotal V hf2 hd2 T ha2 r := by
  have h1 : hf1 = hf2 := Subsingleton.elim _ _
  have h2 : hd1 = hd2 := Subsingleton.elim _ _
  have h3 : ha1 = ha2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst h1 h2 h3; rfl

private lemma passTheBuckWinProb_dec_eq {V : Type*} (T : SimpleGraph V)
    (hf1 hf2 : Fintype V) (hd1 hd2 : DecidableEq V)
    (ha1 ha2 : DecidableRel T.Adj) (r v : V) :
    @SimpleGraph.passTheBuckWinProb V hf1 hd1 T ha1 r v =
      @SimpleGraph.passTheBuckWinProb V hf2 hd2 T ha2 r v := by
  have h1 : hf1 = hf2 := Subsingleton.elim _ _
  have h2 : hd1 = hd2 := Subsingleton.elim _ _
  have h3 : ha1 = ha2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst h1 h2 h3; rfl

/-- Period `P(T_c)` of the rooted child-sector subtree `T.induce (hT.sector v c)` rooted at `c`. -/
noncomputable def sectorTreePeriod {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (v c : V) : ℕ := by
  classical
  exact treePeriod (T.induce (hT.sector v c)) ⟨c, hT.self_mem_sector v c⟩

/-- Restoration function `R_{T_c}(w)` of the rooted child-sector subtree
`T.induce (hT.sector v c)` rooted at `c`. -/
noncomputable def sectorRestorationFun {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (v c : V)
    (w : hT.sector v c) : ℕ := by
  classical
  exact restorationFun (T.induce (hT.sector v c)) ⟨c, hT.self_mem_sector v c⟩ w

/-- Evaluation lemma matching `sectorTreePeriod` to `treePeriod` under any decidability/fintype
instances on `hT.sector v c`. -/
theorem sectorTreePeriod_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (v c : V)
    [Fintype (hT.sector v c)] [DecidableEq (hT.sector v c)]
    [DecidableRel (T.induce (hT.sector v c)).Adj] :
    sectorTreePeriod T hT v c = treePeriod (T.induce (hT.sector v c)) ⟨c, hT.self_mem_sector v c⟩ :=
  treePeriod_dec_eq _ _ _ _ _ _ _ _

/-- Evaluation lemma matching `sectorRestorationFun` to `restorationFun` under any
decidability/fintype instances on `hT.sector v c`. -/
theorem sectorRestorationFun_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (v c : V) (w : hT.sector v c)
    [Fintype (hT.sector v c)] [DecidableEq (hT.sector v c)]
    [DecidableRel (T.induce (hT.sector v c)).Adj] :
    sectorRestorationFun T hT v c w =
      restorationFun (T.induce (hT.sector v c)) ⟨c, hT.self_mem_sector v c⟩ w :=
  restorationFun_dec_eq _ _ _ _ _ _ _ _ _

/-- Every `sectorTreePeriod T hT v c` is strictly positive. -/
theorem sectorTreePeriod_pos {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (v c : V) :
    0 < sectorTreePeriod T hT v c := by
  classical
  rw [sectorTreePeriod_eq]
  exact treePeriod_pos (T.induce (hT.sector v c)) ⟨c, hT.self_mem_sector v c⟩

/-- **Theorem 2 (`x:men:eq-1`, internal rooted-tree form)**:
For any finite rooted tree `(T, hT, v)`,
`R_T(v) = lcm_{c ∈ N_T(v)} P(T_c)` where `T_c` is the sector subtree below `c`. -/
theorem theorem_two_tree_root {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (v : V) :
    restorationNumber T v = (T.neighborFinset v).lcm (sectorTreePeriod T hT v) := by
  classical
  let e := rootedJoinChildSectorsIso T hT v
  have hiso := restorationNumber_comp_iso e none
  rw [rootedJoinChildSectorsIso_none] at hiso
  rw [hiso, theorem_two_rootedJoin_root]
  have heq : (Finset.univ : Finset (hT.children v v)).image Subtype.val = T.neighborFinset v := by
    ext c
    simp [IsTree.isChild_def, mem_neighborFinset]
  rw [← heq, Finset.lcm_image]
  refine Finset.lcm_congr rfl fun c _ ↦ ?_
  exact (sectorTreePeriod_eq T hT v c.1).symm

/-- **Theorem 2 (`x:men:eq-2`, internal rooted-tree form)**:
For any child `c` of root `v` and any vertex `w ∈ hT.sector v c`,
`R_T(w) = (R_T(v) / P(T_c)) * R_{T_c}(w)`. -/
theorem theorem_two_tree_sector {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (v c : V)
    (hc : hT.IsChild v v c) (w : V) (hw : w ∈ hT.sector v c) :
    restorationFun T v w =
      (restorationNumber T v / sectorTreePeriod T hT v c) *
        sectorRestorationFun T hT v c ⟨w, hw⟩ := by
  classical
  let c' : hT.children v v := ⟨c, hc⟩
  let w' : hT.sector v c'.1 := ⟨w, hw⟩
  have hiso_w := restorationFun_comp_iso (rootedJoinChildSectorsIso T hT v) none (some ⟨c', w'⟩)
  have hiso_r := restorationNumber_comp_iso (rootedJoinChildSectorsIso T hT v) none
  rw [rootedJoinChildSectorsIso_none, rootedJoinChildSectorsIso_some] at hiso_w
  rw [rootedJoinChildSectorsIso_none] at hiso_r
  change restorationFun T v w = _ at hiso_w
  rw [hiso_w, hiso_r, theorem_two_rootedJoin_child, sectorTreePeriod_eq, sectorRestorationFun_eq]

end TheoremTwoInternal

/-! ### 4. Section 3 Worked Example (`𝒯`, lines 579–585) -/

section WorkedExample

/-- Left subtree `τ₁ = RootedTree(v; ε(v₁), ε(v₂), ε(v₃))` in Section 3 (line 579). -/
@[expose] def exampleTau1 : SimpleGraph (Option (Σ _ : Fin 3, Unit)) :=
  rootedJoin (fun _ : Fin 3 ↦ (⊥ : SimpleGraph Unit)) (fun _ ↦ ())

/-- Scoped decidable adjacency on `exampleTau1`. -/
scoped instance instDecidableRelExampleTau1 : DecidableRel exampleTau1.Adj := by
  unfold exampleTau1; classical infer_instance

/-- Right subtree `τ₂ = RootedTree(v₆; RootedTree(v₅; ε(v₄)))` in Section 3 (line 579). -/
@[expose] def exampleTau2 : SimpleGraph (Option (Option Unit)) :=
  SimpleGraph.optionTreeOfForest (SimpleGraph.optionTreeOfForest (⊥ : SimpleGraph Unit) {()})
    {none}

/-- Scoped decidable adjacency on `exampleTau2`. -/
scoped instance instDecidableRelExampleTau2 : DecidableRel exampleTau2.Adj := by
  unfold exampleTau2; classical infer_instance

/-- Dependent child vertex type for `exampleMathcalT`. -/
@[expose] def ExampleChildVertex : Bool → Type
  | true => Option (Σ _ : Fin 3, Unit)
  | false => Option (Option Unit)

/-- Scoped `Fintype` instance on `ExampleChildVertex b`. -/
scoped instance instFintypeExampleChildVertex : ∀ b : Bool, Fintype (ExampleChildVertex b)
  | true => inferInstanceAs (Fintype (Option (Σ _ : Fin 3, Unit)))
  | false => inferInstanceAs (Fintype (Option (Option Unit)))

/-- Scoped `DecidableEq` instance on `ExampleChildVertex b`. -/
scoped instance instDecidableEqExampleChildVertex : ∀ b : Bool, DecidableEq (ExampleChildVertex b)
  | true => inferInstanceAs (DecidableEq (Option (Σ _ : Fin 3, Unit)))
  | false => inferInstanceAs (DecidableEq (Option (Option Unit)))

/-- Dependent child subtree graphs for `exampleMathcalT`. -/
@[expose] def exampleChildTree : ∀ b : Bool, SimpleGraph (ExampleChildVertex b)
  | true => exampleTau1
  | false => exampleTau2

/-- Scoped decidable adjacency on `exampleChildTree b`. -/
scoped instance instDecidableRelExampleChildTree :
    ∀ b : Bool, DecidableRel (exampleChildTree b).Adj
  | true => instDecidableRelExampleTau1
  | false => instDecidableRelExampleTau2

/-- Root of each child subtree in `exampleMathcalT`. -/
@[expose] def exampleChildRoot : ∀ b : Bool, ExampleChildVertex b
  | true => none
  | false => none

/-- Full Section 3 example tree `𝒯 = RootedTree(v₇; τ₁, τ₂)` (lines 579–585). -/
@[expose] def exampleMathcalT : SimpleGraph (Option (Σ b : Bool, ExampleChildVertex b)) :=
  rootedJoin exampleChildTree exampleChildRoot

/-- Scoped decidable adjacency on `exampleMathcalT`. -/
scoped instance instDecidableRelExampleMathcalT : DecidableRel exampleMathcalT.Adj := by
  unfold exampleMathcalT; classical infer_instance

/-- `τ₁` has `R(τ₁) = 2` and `P(τ₁) = 7` (Section 3 line 579). -/
theorem exampleTau1_values :
    restorationNumber exampleTau1 none = 2 ∧ treePeriod exampleTau1 none = 7 := by
  have hleaf : ∀ i : Fin 3, restorationNumber (⊥ : SimpleGraph Unit) () = 1 ∧
      treePeriod (⊥ : SimpleGraph Unit) () = 2 := fun _ ↦
    ⟨(trivial_tree_restoration_and_period (⊥ : SimpleGraph Unit) ()).1,
     (trivial_tree_restoration_and_period (⊥ : SimpleGraph Unit) ()).2.1⟩
  let G1 := rootedJoin (fun _ : Fin 3 ↦ (⊥ : SimpleGraph Unit)) (fun _ ↦ ())
  have hR0 : restorationNumber G1 none = 2 := by
    dsimp only [G1]
    rw [theorem_two_rootedJoin_root]
    have hcon : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        treePeriod (⊥ : SimpleGraph Unit) () = 2 := fun i _ ↦ (hleaf i).2
    rw [Finset.lcm_congr rfl hcon]
    decide
  have hdeg0 : G1.degree none = 3 := by
    dsimp only [G1]
    rw [rootedJoin_degree_none, Fintype.card_fin]
  have hsum0 : ∑ w ∈ G1.neighborFinset none, restorationFun G1 none w = 3 := by
    dsimp only [G1]
    rw [rootedJoin_neighborFinset_none,
      Finset.sum_image (fun _ _ _ _ h ↦ (Sigma.mk.inj_iff.mp (Option.some.inj h)).1)]
    have hch : ∀ i : Fin 3,
        restorationFun (rootedJoin (fun _ : Fin 3 ↦ (⊥ : SimpleGraph Unit)) (fun _ ↦ ()))
          none (some ⟨i, ()⟩) = 1 := fun i ↦ by
      rw [theorem_two_rootedJoin_child, hR0, (hleaf i).2, restorationFun_apply,
        ← restorationNumber_def, (hleaf i).1]
    simp_rw [hch]
    norm_num
  have hP0 : treePeriod G1 none = 7 := by
    rw [theorem_one_period G1 none, hdeg0, hR0, hsum0]
  exact ⟨(restorationNumber_dec_eq exampleTau1 _ _ _ _ _ _ none).trans hR0,
    (treePeriod_dec_eq exampleTau1 _ _ _ _ _ _ none).trans hP0⟩

/-- `τ₂` has `R_{τ₂}(v₄) = 1`, `R_{τ₂}(v₅) = 2`, `R_{τ₂}(v₆) = 5`, and `P(τ₂) = 13` (line 579). -/
theorem exampleTau2_values :
    restorationFun exampleTau2 none (some (some ())) = 1 ∧
      restorationFun exampleTau2 none (some none) = 2 ∧
      restorationNumber exampleTau2 none = 5 ∧
      treePeriod exampleTau2 none = 13 := by
  classical
  have hbot := trivial_tree_restoration_and_period (⊥ : SimpleGraph Unit) ()
  let T1 := SimpleGraph.optionTreeOfForest (⊥ : SimpleGraph Unit) {()}
  let T2 := SimpleGraph.optionTreeOfForest T1 {none}
  have hT1_R : restorationNumber T1 none = 2 := by
    rw [← treePeriod_def]; exact hbot.2.1
  have hT1_some : restorationFun T1 none (some ()) = 1 := by
    rw [restorationFun_optionTreeOfForest_some, ← restorationNumber_eq_restorationFun]; exact hbot.1
  have hT1_tot : T1.restorationTotal none = 3 := by
    rw [← sum_restorationFun_eq_restorationTotal, Fintype.sum_option,
      Fintype.sum_unique, ← restorationNumber_eq_restorationFun, hT1_R, hT1_some]
  have hT1_P : treePeriod T1 none = 5 := by
    rw [treePeriod_eq_restorationTotal_add, hT1_tot, hT1_R]
  have hR0 : restorationNumber T2 none = 5 := by
    rw [← treePeriod_def]; exact hT1_P
  have hv5_0 : restorationFun T2 none (some none) = 2 := by
    rw [restorationFun_optionTreeOfForest_some, ← restorationNumber_eq_restorationFun]
    exact hT1_R
  have hv4_0 : restorationFun T2 none (some (some ())) = 1 := by
    rw [restorationFun_optionTreeOfForest_some]; exact hT1_some
  have hR : restorationNumber exampleTau2 none = 5 :=
    (restorationNumber_dec_eq exampleTau2 _ _ _ _ _ _ none).trans hR0
  have hv5 : restorationFun exampleTau2 none (some none) = 2 :=
    (restorationFun_dec_eq exampleTau2 _ _ _ _ _ _ none (some none)).trans hv5_0
  have hv4 : restorationFun exampleTau2 none (some (some ())) = 1 :=
    (restorationFun_dec_eq exampleTau2 _ _ _ _ _ _ none (some (some ()))).trans hv4_0
  have htot : exampleTau2.restorationTotal none = 8 := by
    rw [← sum_restorationFun_eq_restorationTotal, Fintype.sum_option, Fintype.sum_option,
      Fintype.sum_unique, ← restorationNumber_eq_restorationFun, hR, hv5, hv4]
    norm_num
  have hP : treePeriod exampleTau2 none = 13 := by
    rw [treePeriod_eq_restorationTotal_add, htot, hR]
  exact ⟨hv4, hv5, hR, hP⟩

/-- Full Section 3 worked example `𝒯` (lines 581–585):
`R_𝒯(v₇) = lcm(7, 13) = 91`, total `212`, and root win probability `91 / 212`. -/
theorem exampleMathcalT_values :
    restorationNumber exampleMathcalT none = 91 ∧
      exampleMathcalT.restorationTotal none = 212 ∧
      exampleMathcalT.passTheBuckWinProb none none = 91 / 212 := by
  have h1 := exampleTau1_values
  have h2 := exampleTau2_values
  have htot1 : exampleTau1.restorationTotal none = 5 := by
    have h := h1.2
    rw [treePeriod_eq_restorationTotal_add, h1.1] at h
    omega
  have htot2 : exampleTau2.restorationTotal none = 8 := by
    have h := h2.2.2.2
    rw [treePeriod_eq_restorationTotal_add, h2.2.2.1] at h
    omega
  have hP_true : treePeriod (exampleChildTree true) (exampleChildRoot true) = 7 :=
    (treePeriod_dec_eq exampleTau1 _ _ _ _ _ _ none).trans h1.2
  have hP_false : treePeriod (exampleChildTree false) (exampleChildRoot false) = 13 :=
    (treePeriod_dec_eq exampleTau2 _ _ _ _ _ _ none).trans h2.2.2.2
  have hS_true : ∑ w, restorationFun (exampleChildTree true) (exampleChildRoot true) w = 5 := by
    rw [sum_restorationFun_eq_restorationTotal]
    exact (restorationTotal_dec_eq exampleTau1 _ _ _ _ _ _ none).trans htot1
  have hS_false : ∑ w, restorationFun (exampleChildTree false) (exampleChildRoot false) w = 8 := by
    rw [sum_restorationFun_eq_restorationTotal]
    exact (restorationTotal_dec_eq exampleTau2 _ _ _ _ _ _ none).trans htot2
  let GT := rootedJoin exampleChildTree exampleChildRoot
  have hR0 : restorationNumber GT none = 91 := by
    dsimp only [GT]
    rw [theorem_two_rootedJoin_root]
    have hlcm : ((Finset.univ : Finset Bool).lcm fun b : Bool ↦
        treePeriod (exampleChildTree b) (exampleChildRoot b)) = Nat.lcm 7 13 := by
      have hpair : (Finset.univ : Finset Bool) = {true, false} := rfl
      rw [hpair, Finset.lcm_insert, Finset.lcm_singleton]
      simp only [normalize_eq, hP_true, hP_false]
      rfl
    rw [hlcm]
    norm_num
  have htot0 : GT.restorationTotal none = 212 := by
    dsimp only [GT]
    rw [← sum_restorationFun_eq_restorationTotal, sum_restorationFun_rootedJoin]
    have hR0' : restorationNumber (rootedJoin exampleChildTree exampleChildRoot) none = 91 := hR0
    rw [hR0', Fintype.sum_bool, hP_true, hP_false, hS_true, hS_false]
    norm_num
  have hprob0 : GT.passTheBuckWinProb none none = 91 / 212 := by
    rw [GT.passTheBuckWinProb_eq_abacusRestoration, ← restorationNumber_def, hR0, htot0]
    norm_num
  exact ⟨(restorationNumber_dec_eq exampleMathcalT _ _ _ _ _ _ none).trans hR0,
    (restorationTotal_dec_eq exampleMathcalT _ _ _ _ _ _ none).trans htot0,
    (passTheBuckWinProb_dec_eq exampleMathcalT _ _ _ _ _ _ none none).trans hprob0⟩

/-- On `𝒯`, `R_𝒯` multiplies `R_{τ₁}` by `13` and `R_{τ₂}` by `7` (lines 584–585). -/
theorem exampleMathcalT_scaled_subtrees :
    (∀ w : ExampleChildVertex true,
      restorationFun exampleMathcalT none (some ⟨true, w⟩) =
        13 * restorationFun (exampleChildTree true) (exampleChildRoot true) w) ∧
    (∀ w : ExampleChildVertex false,
      restorationFun exampleMathcalT none (some ⟨false, w⟩) =
        7 * restorationFun (exampleChildTree false) (exampleChildRoot false) w) := by
  have h1 := exampleTau1_values
  have h2 := exampleTau2_values
  have hR := exampleMathcalT_values.1
  have hP_true : treePeriod (exampleChildTree true) (exampleChildRoot true) = 7 :=
    (treePeriod_dec_eq exampleTau1 _ _ _ _ _ _ none).trans h1.2
  have hP_false : treePeriod (exampleChildTree false) (exampleChildRoot false) = 13 :=
    (treePeriod_dec_eq exampleTau2 _ _ _ _ _ _ none).trans h2.2.2.2
  let GT := rootedJoin exampleChildTree exampleChildRoot
  have hR0 : restorationNumber GT none = 91 :=
    (restorationNumber_dec_eq exampleMathcalT _ _ _ _ _ _ none).symm.trans hR
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · have h := theorem_two_rootedJoin_child exampleChildTree exampleChildRoot true w
    change restorationFun GT none (some ⟨true, w⟩) =
      (restorationNumber GT none / treePeriod (exampleChildTree true) (exampleChildRoot true)) *
        restorationFun (exampleChildTree true) (exampleChildRoot true) w at h
    rw [hR0, hP_true, show (91 / 7 : ℕ) = 13 by decide] at h
    exact (restorationFun_dec_eq exampleMathcalT _ _ _ _ _ _ none (some ⟨true, w⟩)).trans h
  · have h := theorem_two_rootedJoin_child exampleChildTree exampleChildRoot false w
    change restorationFun GT none (some ⟨false, w⟩) =
      (restorationNumber GT none / treePeriod (exampleChildTree false) (exampleChildRoot false)) *
        restorationFun (exampleChildTree false) (exampleChildRoot false) w at h
    rw [hR0, hP_false, show (91 / 13 : ℕ) = 7 by decide] at h
    exact (restorationFun_dec_eq exampleMathcalT _ _ _ _ _ _ none (some ⟨false, w⟩)).trans h

end WorkedExample

end Papers.arxiv_2101_02572
