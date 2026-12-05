module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13728.TruncatedCrossCov

import Mathlib.Probability.Independence.Integration

/-!
# Tree-Excursion Contraction and Type 1 Tree-Pair Expectation Asymptotics

This module establishes the algebraic tree-excursion contraction on leading cycle walks and the
uniform asymptotic expectation of centered walk pairs `𝔼[Z_{w₁} Z_{w₂}]` on Type 1 tree pairs
in arXiv:2112.13728v1 (Section 2):

1. `walkMonomial_eq_prod_norm_sq_mul_cycle_of_isLeadingCycleWalk`: for any leading cycle walk
   `w` on an injective cycle `c`, the attached planar tree excursions collapse to the product
   of squared norms over `w.edgeFinset \ c.edgeFinset` times the cycle walk monomial.
2. `tendsto_treePair_centeredWalkMonomial_cov`: uniform convergence
   `𝔼[Z_{w₁} Z_{w₂}] → c₂(i, j) - 1` across all Type 1 tree pairs `(w₁, w₂)`.

## Main declarations

- `Papers.arxiv_2112_13728.walkMonomial_eq_prod_norm_sq_mul_cycle_of_isLeadingCycleWalk`:
  exact algebraic contraction of planar tree excursions along leading cycle walks.
- `Papers.arxiv_2112_13728.tendsto_treePair_centeredWalkMonomial_cov`: uniform Type 1 tree-pair
  covariance limit `c₂(i, j) - 1`.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 2, evaluation of
  `𝔼[Z_{w₁} Z_{w₂}]` on Type 1 tree pairs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Algebraic Tree-Excursion Contraction on Leading Cycle Walks -/

section TreeExcursionCollapse

mutual
private def treeWalkFactorsRow {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → 𝔽)
    (r₀ : ℕ) : {k : ℕ} → PlanarTree ℕ ℕ true k → List 𝔽
  | _, .nil true => []
  | _, .consRow _ child sub rest =>
      A r₀ child ::
        (treeWalkFactorsCol A child sub ++ star (A r₀ child) :: treeWalkFactorsRow A r₀ rest)

private def treeWalkFactorsCol {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → 𝔽)
    (c₀ : ℕ) : {k : ℕ} → PlanarTree ℕ ℕ false k → List 𝔽
  | _, .nil false => []
  | _, .consCol _ child sub rest =>
      A child c₀ ::
        (treeWalkFactorsRow A child sub ++ star (A child c₀) :: treeWalkFactorsCol A c₀ rest)
end

private lemma prod_treeWalkFactors_aux {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → 𝔽) :
    ∀ k : ℕ,
      (∀ (r₀ : ℕ) (t : PlanarTree ℕ ℕ true k),
        (treeWalkFactorsRow A r₀ t).prod =
          algebraMap ℝ 𝔽 ((PlanarTree.treeEdgesRow r₀ t).map fun e ↦ ‖A e.1 e.2‖ ^ 2).prod) ∧
      (∀ (c₀ : ℕ) (t : PlanarTree ℕ ℕ false k),
        (treeWalkFactorsCol A c₀ t).prod =
          algebraMap ℝ 𝔽 ((PlanarTree.treeEdgesCol c₀ t).map fun e ↦ ‖A e.1 e.2‖ ^ 2).prod) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨fun r₀ t ↦ by cases t; simp [treeWalkFactorsRow],
        fun c₀ t ↦ by cases t; simp [treeWalkFactorsCol]⟩
    | succ m =>
      refine ⟨fun r₀ t ↦ ?_, fun c₀ t ↦ ?_⟩
      · cases t with
        | consRow j child sub rest =>
          have hsub := (ih j.1 j.2).2 child sub
          have hrest := (ih (m - j.1) (by omega)).1 r₀ rest
          simp only [treeWalkFactorsRow, PlanarTree.treeEdgesRow_consRow, List.map_cons,
            List.map_append, List.prod_cons, List.prod_append, hsub, hrest]
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            Algebra.mul_smul_comm, ← mul_assoc (A r₀ child),
            mul_star_self_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, smul_smul, smul_smul]
          congr 1; ring
      · cases t with
        | consCol j child sub rest =>
          have hsub := (ih j.1 j.2).1 child sub
          have hrest := (ih (m - j.1) (by omega)).2 c₀ rest
          simp only [treeWalkFactorsCol, PlanarTree.treeEdgesCol_consCol, List.map_cons,
            List.map_append, List.prod_cons, List.prod_append, hsub, hrest]
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            Algebra.mul_smul_comm, ← mul_assoc (A child c₀),
            mul_star_self_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, smul_smul, smul_smul]
          congr 1; ring

private def zipEvenOdd {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → 𝔽) :
    List ℕ → List ℕ → List ℕ → List 𝔽
  | r :: rs, c :: cs, nc :: ncs => star (A r c) :: A r nc :: zipEvenOdd A rs cs ncs
  | _, _, _ => []

private lemma zipEvenOdd_append {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → 𝔽) :
    ∀ (rs₁ cs₁ ncs₁ rs₂ cs₂ ncs₂ : List ℕ),
      rs₁.length = cs₁.length → cs₁.length = ncs₁.length →
      zipEvenOdd A (rs₁ ++ rs₂) (cs₁ ++ cs₂) (ncs₁ ++ ncs₂) =
        zipEvenOdd A rs₁ cs₁ ncs₁ ++ zipEvenOdd A rs₂ cs₂ ncs₂
  | [], [], [], _, _, _, _, _ => rfl
  | r :: rs₁, c :: cs₁, nc :: ncs₁, rs₂, cs₂, ncs₂, h1, h2 => by
      simp only [List.length_cons, Nat.succ.injEq] at h1 h2
      simp only [List.cons_append, zipEvenOdd]
      rw [zipEvenOdd_append A rs₁ cs₁ ncs₁ rs₂ cs₂ ncs₂ h1 h2]
  | [], _ :: _, _, _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, _, _, h1, _ => by simp at h1
  | _, [], _ :: _, _, _, _, _, h2 => by simp at h2
  | _, _ :: _, [], _, _, _, _, h2 => by simp at h2

private lemma zipEvenOdd_flatten_ofFn {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → 𝔽)
    {r : ℕ} (f g h : Fin r → List ℕ)
    (hfg : ∀ i : Fin r, (f i).length = (g i).length)
    (hgh : ∀ i : Fin r, (g i).length = (h i).length) :
    zipEvenOdd A (List.ofFn f).flatten (List.ofFn g).flatten (List.ofFn h).flatten =
      (List.ofFn fun i : Fin r ↦ zipEvenOdd A (f i) (g i) (h i)).flatten := by
  induction r with
  | zero => simp [zipEvenOdd]
  | succ r ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    rw [zipEvenOdd_append A _ _ _ _ _ _ (hfg 0) (hgh 0),
      ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ h i.succ)
        (fun i ↦ hfg i.succ) (fun i ↦ hgh i.succ)]

private lemma prod_zipEvenOdd_planarTree_aux {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (A : ℕ → ℕ → 𝔽) :
    ∀ k : ℕ,
      (∀ (r₀ c₀ c₁ : ℕ) (t : PlanarTree ℕ ℕ true k) (rs₂ cs₂ ncs₂ : List ℕ),
        cs₂ ++ [c₁] = c₁ :: ncs₂ → rs₂.length = ncs₂.length →
        (zipEvenOdd A
          (r₀ :: (PlanarTree.rowsFromRow r₀ t ++ rs₂))
          (c₀ :: (PlanarTree.colsFromRow r₀ t ++ cs₂))
          (PlanarTree.colsFromRow r₀ t ++ c₁ :: ncs₂)).prod =
        (star (A r₀ c₀) ::
          (treeWalkFactorsRow A r₀ t ++ A r₀ c₁ :: zipEvenOdd A rs₂ cs₂ ncs₂)).prod) ∧
      (∀ (c₀ : ℕ) (t : PlanarTree ℕ ℕ false k),
        (zipEvenOdd A
          (PlanarTree.rowsFromCol c₀ t)
          ((c₀ :: PlanarTree.colsFromCol c₀ t).dropLast)
          (PlanarTree.colsFromCol c₀ t)).prod =
        (treeWalkFactorsCol A c₀ t).prod) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨fun r₀ c₀ c₁ t rs₂ cs₂ ncs₂ _ _ ↦ by cases t; simp [zipEvenOdd, treeWalkFactorsRow],
        fun c₀ t ↦ by cases t; simp [zipEvenOdd, treeWalkFactorsCol]⟩
    | succ m =>
      refine ⟨fun r₀ c₀ c₁ t rs₂ cs₂ ncs₂ hcs hlen ↦ ?_, fun c₀ t ↦ ?_⟩
      · cases t with
        | consRow j child sub rest =>
          have hsub := (ih j.1 j.2).2 child sub
          have hrest := (ih (m - j.1) (by omega)).1 r₀ child c₁ rest rs₂ cs₂ ncs₂ hcs hlen
          have hlast := List.dropLast_append_getLast
            (List.cons_ne_nil child (PlanarTree.colsFromCol child sub))
          rw [PlanarTree.getLast_cons_colsFromCol] at hlast
          have hcol_split :
              child :: (PlanarTree.colsFromCol child sub ++
                (PlanarTree.colsFromRow r₀ rest ++ cs₂)) =
                (child :: PlanarTree.colsFromCol child sub).dropLast ++
                  (child :: (PlanarTree.colsFromRow r₀ rest ++ cs₂)) := by
            rw [← List.cons_append]
            conv_lhs => rw [← hlast]
            rw [List.append_assoc, List.singleton_append]
          simp only [PlanarTree.rowsFromRow_consRow, PlanarTree.colsFromRow_consRow,
            List.append_assoc, List.cons_append]
          rw [zipEvenOdd, List.prod_cons, List.prod_cons, hcol_split,
            zipEvenOdd_append A (PlanarTree.rowsFromCol child sub)
              ((child :: PlanarTree.colsFromCol child sub).dropLast)
              (PlanarTree.colsFromCol child sub)
              (r₀ :: (PlanarTree.rowsFromRow r₀ rest ++ rs₂))
              (child :: (PlanarTree.colsFromRow r₀ rest ++ cs₂))
              (PlanarTree.colsFromRow r₀ rest ++ c₁ :: ncs₂)
              (by simp [List.length_dropLast]) (by simp [List.length_dropLast]),
            List.prod_append, hsub, hrest]
          simp only [treeWalkFactorsRow, List.prod_cons, List.prod_append, mul_assoc]
      · cases t with
        | consCol j child sub rest =>
          have hne : c₀ :: PlanarTree.colsFromCol c₀ rest ≠ [] := List.cons_ne_nil _ _
          have hlast := List.dropLast_append_getLast hne
          rw [PlanarTree.getLast_cons_colsFromCol] at hlast
          have hrest_ih := (ih (m - j.1) (by omega)).2 c₀ rest
          have hsub_ih := (ih j.1 j.2).1 child c₀ c₀ sub
            (PlanarTree.rowsFromCol c₀ rest)
            ((c₀ :: PlanarTree.colsFromCol c₀ rest).dropLast)
            (PlanarTree.colsFromCol c₀ rest)
            hlast (by simp)
          have hdrop :
              (c₀ :: (PlanarTree.colsFromRow child sub ++
                c₀ :: PlanarTree.colsFromCol c₀ rest)).dropLast =
                c₀ :: (PlanarTree.colsFromRow child sub ++
                  (c₀ :: PlanarTree.colsFromCol c₀ rest).dropLast) := by
            rw [← List.cons_append, List.dropLast_append_of_ne_nil hne, List.cons_append]
          simp only [PlanarTree.rowsFromCol_consCol, PlanarTree.colsFromCol_consCol, hdrop]
          rw [hsub_ih]
          simp only [treeWalkFactorsCol, List.prod_cons, List.prod_append, hrest_ih]
          have hsub_alg := (prod_treeWalkFactors_aux A j.1).1 child sub
          rw [hsub_alg, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            Algebra.mul_smul_comm, smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
            ← mul_assoc (star (A child c₀)), star_mul_self_eq_algebraMap,
            ← mul_assoc (A child c₀), mul_star_self_eq_algebraMap]

private def colMid {R C : Type*} {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) : List C :=
  PlanarTree.colsFromRow (c.row i) (f.rowTrees i) ++
    (c.col (nextIdx i) ::
      PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).dropLast

private def colPredBlock {R C : Type*} {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) : List C :=
  c.col i :: colMid c f i

private lemma colBlock_eq_colMid_append {R C : Type*} {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) :
    colBlock c f i = colMid c f i ++ [c.col (nextIdx i)] := by
  have hne : c.col (nextIdx i) ::
      PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)) ≠ [] :=
    List.cons_ne_nil _ _
  have hlast := List.dropLast_append_getLast hne
  rw [PlanarTree.getLast_cons_colsFromCol] at hlast
  simp only [colBlock_def, colMid, List.append_assoc, hlast]

private lemma length_rowBlock {R C : Type*} {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) :
    (rowBlock c f i).length = 1 + (f.rowSize i).1 + (f.colSize (nextIdx i)).1 := by
  simp [rowBlock_def]; omega

private lemma length_colBlock {R C : Type*} {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) :
    (colBlock c f i).length = 1 + (f.rowSize i).1 + (f.colSize (nextIdx i)).1 := by
  simp [colBlock_def]; omega

private lemma length_colPredBlock {R C : Type*} {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) :
    (colPredBlock c f i).length = 1 + (f.rowSize i).1 + (f.colSize (nextIdx i)).1 := by
  have h := congrArg List.length (colBlock_eq_colMid_append c f i)
  rw [length_colBlock, List.length_append, List.length_singleton] at h
  simp only [colPredBlock, List.length_cons]; omega

private lemma length_flatten_blocks {α : Type*} {R C : Type*} {p r : ℕ} (hrp : r ≤ p)
    (f : CycleTreeForest R C r (p - r)) (b : Fin r → List α)
    (hb : ∀ i, (b i).length = 1 + (f.rowSize i).1 + (f.colSize (nextIdx i)).1) :
    (List.ofFn b).flatten.length = p := by
  simp only [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn, hb,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  have hshift := Equiv.sum_comp (nextIdxEquiv r) (fun i ↦ (f.colSize i).1)
  simp only [nextIdxEquiv_apply] at hshift
  rw [hshift, add_assoc, f.sum_eq]; omega

private lemma cons_colBlock_eq {R C : Type*} {r m : ℕ} (hr : 1 ≤ r)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m) :
    c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten =
      (List.ofFn (colPredBlock c f)).flatten ++ [c.col ⟨0, hr⟩] := by
  rw [show colBlock c f = fun i ↦ colMid c f i ++ [c.col (nextIdx i)] from
      funext (colBlock_eq_colMid_append c f),
    show colPredBlock c f = fun i ↦ c.col i :: colMid c f i from rfl]
  exact cons_flatten_cycle hr c.col (colMid c f)

private lemma build_col_nextIdx_eq {R C : Type*} {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) (t : Fin p) :
    (buildAnchoredCycleWalk hr hrp c f).col (nextIdx t) =
      (List.ofFn (colBlock c f)).flatten[t.1]'
        (by rw [length_flatten_blocks hrp f _ (length_colBlock c f)]; exact t.2) := by
  rw [buildAnchoredCycleWalk_col]
  by_cases htm : t.1 + 1 < p
  · rw [nextIdx_eq_add_one t htm]; simp
  · have htop : t.1 + 1 = p := by have := t.2; omega
    rw [nextIdx_eq_zero t htop]
    have hpred : (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten)[p]'
        (by rw [List.length_cons, length_flatten_blocks hrp f _ (length_colBlock c f)]
            exact Nat.lt_succ_self p) = c.col ⟨0, hr⟩ := by
      simp_rw [cons_colBlock_eq hr c f]
      rw [List.getElem_append_right
        (by rw [length_flatten_blocks hrp f _ (length_colPredBlock c f)])]
      simp [length_flatten_blocks hrp f _ (length_colPredBlock c f)]
    have hcons : (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten)[p]'
        (by rw [List.length_cons, length_flatten_blocks hrp f _ (length_colBlock c f)]
            exact Nat.lt_succ_self p) =
        (List.ofFn (colBlock c f)).flatten[t.1]'
          (by rw [length_flatten_blocks hrp f _ (length_colBlock c f)]; exact t.2) := by
      have hg : ∀ (k : ℕ)
          (hk1 : k < (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten).length)
          (_ : k = t.1 + 1),
          (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten)[k]'hk1 =
            (List.ofFn (colBlock c f)).flatten[t.1]'
              (by rw [length_flatten_blocks hrp f _ (length_colBlock c f)]; exact t.2) := by
        rintro k hk1 rfl; exact List.getElem_cons_succ _ _ _ _
      exact hg p _ htop.symm
    exact hpred.symm.trans hcons

private lemma edgeFinset_sdiff_eq_toFinset_forestEdges {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk ℕ ℕ r) (hrow : Function.Injective c.row)
    (hcol : Function.Injective c.col) (f : CycleTreeForest ℕ ℕ r (p - r))
    (hR : f.newRows.Nodup) (hC : f.newCols.Nodup)
    (hRc : ∀ x ∈ f.newRows, x ∉ c.rowFinset) (hCc : ∀ y ∈ f.newCols, y ∉ c.colFinset) :
    (buildAnchoredCycleWalk hr hrp c f).edgeFinset \ c.edgeFinset =
      (CycleTreeForest.forestEdges c f).toFinset := by
  set w := buildAnchoredCycleWalk hr hrp c f
  have hw := isAnchoredLeadingCycleWalk_build hr hrp c hrow hcol f hR hC hRc hCc
  rcases (isLeadingCycleWalk_def c w).mp hw.1 with ⟨_, _, hcE, hmult_c, hmult_out, _, _⟩
  have hsum_c : ∑ e ∈ c.edgeFinset, w.edgeMult e = 2 * r := by
    by_cases hr1 : r = 1
    · subst hr1
      have hc1 : c.edgeFinset = {c.evenEdge ⟨0, hr⟩} := by
        ext e
        simp only [BipartiteClosedWalk.edgeFinset_def, BipartiteClosedWalk.evenEdge_apply,
          BipartiteClosedWalk.oddEdge_apply, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> rfl
        · rintro rfl; exact Or.inl ⟨⟨0, hr⟩, rfl⟩
      rw [hc1, Finset.sum_singleton, hmult_c _ (hc1 ▸ Finset.mem_singleton_self _)]
      simp
    · have hcard_c : c.edgeFinset.card = 2 * r :=
        c.card_edgeFinset_of_injective (by omega) hrow hcol
      calc
        ∑ e ∈ c.edgeFinset, w.edgeMult e = ∑ _e ∈ c.edgeFinset, 1 :=
          Finset.sum_congr rfl fun e he ↦ by simp [hmult_c e he, hr1]
        _ = 2 * r := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_c]
  have hsum_out : 2 * (w.edgeFinset \ c.edgeFinset).card ≤
      ∑ e ∈ w.edgeFinset \ c.edgeFinset, w.edgeMult e := by
    calc
      2 * (w.edgeFinset \ c.edgeFinset).card =
          ∑ _e ∈ w.edgeFinset \ c.edgeFinset, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ w.edgeFinset \ c.edgeFinset, w.edgeMult e :=
        Finset.sum_le_sum fun e he ↦
          hmult_out e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2
  have htot := w.sum_edgeMult_eq
  rw [← Finset.sum_sdiff hcE, hsum_c] at htot
  have hcard_sdiff : (w.edgeFinset \ c.edgeFinset).card ≤ p - r := by omega
  have hnodup_f := CycleTreeForest.nodup_forestEdges c f hR hC hRc hCc
  have hlen_f : (CycleTreeForest.forestEdges c f).length = p - r := by
    simp only [CycleTreeForest.forestEdges_def, List.length_flatten, List.map_ofFn,
      Function.comp_def, List.sum_ofFn, List.length_append, PlanarTree.length_treeEdgesRow,
      PlanarTree.length_treeEdgesCol, Finset.sum_add_distrib]
    have hshift := Equiv.sum_comp (nextIdxEquiv r) (fun i ↦ (f.colSize i).1)
    simp only [nextIdxEquiv_apply] at hshift
    rw [hshift]; exact f.sum_eq
  have hsub : (CycleTreeForest.forestEdges c f).toFinset ⊆ w.edgeFinset \ c.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    refine Finset.mem_sdiff.mpr ⟨?_, CycleTreeForest.mem_forestEdges_not_mem_cycle hRc hCc he⟩
    rw [CycleTreeForest.forestEdges_def, List.mem_flatten] at he
    rcases he with ⟨l, hl, hel⟩
    rw [List.mem_ofFn] at hl; rcases hl with ⟨i, rfl⟩
    have hmem_blk : e ∈ (rowBlock c f i).zip (colPredBlock c f i) := by
      have hblk : ((rowBlock c f i).zip (colPredBlock c f i)).Perm
          (c.evenEdge i :: (PlanarTree.treeEdgesRow (c.row i) (f.rowTrees i) ++
            PlanarTree.treeEdgesCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)))) := by
        simp only [rowBlock_def, colPredBlock, List.zip_cons_cons]
        refine List.Perm.cons _ ?_
        rw [colMid, List.zip_append (by simp)]
        have hne : c.col (nextIdx i) ::
            PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)) ≠ [] :=
          List.cons_ne_nil _ _
        have hzip2 : (PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).zip
            (c.col (nextIdx i) :: PlanarTree.colsFromCol (c.col (nextIdx i))
              (f.colTrees (nextIdx i))).dropLast =
            (PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).zip
              (c.col (nextIdx i) :: PlanarTree.colsFromCol (c.col (nextIdx i))
                (f.colTrees (nextIdx i))) := by
          have hlast := List.dropLast_append_getLast hne
          conv_rhs => rw [← hlast, ← List.append_nil (PlanarTree.rowsFromCol _ _)]
          rw [List.zip_append (by simp [List.length_dropLast])]
          simp
        rw [hzip2]
        exact (PlanarTree.perm_zip_rowsFromRow_colsFromRow _ _).1.append
          (PlanarTree.perm_zip_rowsFromCol_colsFromCol _ _).1
      exact hblk.mem_iff.mpr (List.mem_cons_of_mem _ hel)
    have hmem_fl :
        e ∈ (List.ofFn (rowBlock c f)).flatten.zip (List.ofFn (colPredBlock c f)).flatten := by
      rw [zip_flatten_ofFn (rowBlock c f) (colPredBlock c f)
        (fun j ↦ by rw [length_rowBlock, length_colPredBlock])]
      exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hmem_blk⟩
    have heq_ev : List.ofFn w.evenEdge =
        (List.ofFn (rowBlock c f)).flatten.zip (List.ofFn (colPredBlock c f)).flatten := by
      refine List.ext_getElem (by
        simp [length_flatten_blocks hrp f _ (length_rowBlock c f),
          length_flatten_blocks hrp f _ (length_colPredBlock c f)]) fun idx hi _ ↦ ?_
      rw [List.length_ofFn] at hi
      rw [List.getElem_ofFn, List.getElem_zip, BipartiteClosedWalk.evenEdge_apply]
      congr 1; dsimp only [w]; rw [buildAnchoredCycleWalk_col]
      simp_rw [cons_colBlock_eq hr c f]
      exact List.getElem_append_left
        (by rw [length_flatten_blocks hrp f _ (length_colPredBlock c f)]; exact hi)
    rw [← heq_ev, List.mem_ofFn] at hmem_fl
    rcases hmem_fl with ⟨s, rfl⟩
    exact w.evenEdge_mem_edgeFinset s
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [List.toFinset_card_of_nodup hnodup_f, hlen_f]; exact hcard_sdiff)).symm

/-- **Algebraic tree-excursion contraction**: for any leading cycle walk `w` on an injective cycle
`c`, the walk monomial factors into the product of squared entry norms on
`w.edgeFinset \ c.edgeFinset`
multiplied by the cycle walk monomial on `c`. -/
theorem walkMonomial_eq_prod_norm_sq_mul_cycle_of_isLeadingCycleWalk {𝔽 : Type*}
    [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → 𝔽) {p r : ℕ}
    {c : BipartiteClosedWalk ℕ ℕ r} (hrow : Function.Injective c.row)
    (hcol : Function.Injective c.col) {w : BipartiteClosedWalk ℕ ℕ p}
    (hw : IsLeadingCycleWalk c w) :
    dysonRe (List.ofFn fun j : Fin (2 * p) ↦
        if j.1 % 2 = 0 then star (A ((w.edgeAt j).1) ((w.edgeAt j).2))
        else A ((w.edgeAt j).1) ((w.edgeAt j).2)).prod =
      (∏ e ∈ w.edgeFinset \ c.edgeFinset, ‖A e.1 e.2‖ ^ 2) *
        dysonRe (List.ofFn fun k : Fin (2 * r) ↦
          if k.1 % 2 = 0 then star (A ((c.edgeAt k).1) ((c.edgeAt k).2))
          else A ((c.edgeAt k).1) ((c.edgeAt k).2)).prod := by
  obtain ⟨hr, hrp, _, _, _, _, _⟩ := (isLeadingCycleWalk_def c w).mp hw
  have hp : 0 < p := lt_of_lt_of_le hr hrp
  let sw := (leadingCycleWalkEquivShiftAnchor c hrow hcol) ⟨w, hw⟩
  have hshift_re :
      dysonRe (List.ofFn fun j : Fin (2 * p) ↦
          if j.1 % 2 = 0 then star (A ((w.edgeAt j).1) ((w.edgeAt j).2))
          else A ((w.edgeAt j).1) ((w.edgeAt j).2)).prod =
        dysonRe (List.ofFn fun j : Fin (2 * p) ↦
          if j.1 % 2 = 0 then star (A (((w.shift sw.1).edgeAt j).1) (((w.shift sw.1).edgeAt j).2))
          else A (((w.shift sw.1).edgeAt j).1) (((w.shift sw.1).edgeAt j).2)).prod := by
    let g : Fin (2 * p) → 𝔽 := fun k ↦
      if k.1 % 2 = 0 then star (A ((w.edgeAt k).1) ((w.edgeAt k).2))
      else A ((w.edgeAt k).1) ((w.edgeAt k).2)
    have heq : (List.ofFn fun j : Fin (2 * p) ↦
        if j.1 % 2 = 0 then star (A (((w.shift sw.1).edgeAt j).1) (((w.shift sw.1).edgeAt j).2))
        else A (((w.shift sw.1).edgeAt j).1) (((w.shift sw.1).edgeAt j).2)) =
      List.ofFn fun j : Fin (2 * p) ↦
        g ⟨(j.1 + 2 * sw.1.1) % (2 * p), Nat.mod_lt _ (by omega)⟩ := by
      apply List.ofFn_inj.mpr; ext j
      have hpar : ((j.1 + 2 * sw.1.1) % (2 * p)) % 2 = j.1 % 2 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 p)]; omega
      dsimp only [g]
      rw [BipartiteClosedWalk.shift_edgeAt, hpar]
    rw [heq, dysonRe_ofFn_prod_shift (by omega : 0 < 2 * p) g (2 * sw.1.1)]
  rw [hshift_re, ← BipartiteClosedWalk.edgeFinset_shift w sw.1]
  have hw0 : IsAnchoredLeadingCycleWalk c (w.shift sw.1) := sw.2.2
  obtain ⟨f, hR, hC, hRc, hCc, hbuild⟩ := decomposeAnchoredCycleWalk hr hrp c hrow hcol hw0
  rw [← hbuild]
  set w' := buildAnchoredCycleWalk hr hrp c f
  have hzip_len : ∀ (rs cs ncs : List ℕ),
      rs.length = cs.length → cs.length = ncs.length →
      (zipEvenOdd A rs cs ncs).length = 2 * rs.length := by
    intro rs
    induction rs with
    | nil =>
      intro cs ncs _ _
      simp [zipEvenOdd]
    | cons r₀ rs ih =>
      intro cs ncs h1 h2
      cases cs with
      | nil => simp at h1
      | cons c₀ cs =>
        cases ncs with
        | nil => simp at h2
        | cons nc₀ ncs =>
          simp only [List.length_cons, Nat.succ.injEq] at h1 h2
          simp only [zipEvenOdd, List.length_cons, ih cs ncs h1 h2]
          omega
  have hzip_get : ∀ (rs cs ncs : List ℕ) (h1 : rs.length = cs.length) (h2 : cs.length = ncs.length)
      (k : ℕ) (hk : k < 2 * rs.length),
      (zipEvenOdd A rs cs ncs)[k]'(by rw [hzip_len rs cs ncs h1 h2]; exact hk) =
        if k % 2 = 0 then star (A (rs[k / 2]'(by omega)) (cs[k / 2]'(by omega)))
        else A (rs[k / 2]'(by omega)) (ncs[k / 2]'(by omega)) := by
    intro rs
    induction rs with
    | nil => intro _ _ _ _ k hk; simp at hk
    | cons r₀ rs ih =>
      intro cs ncs h1 h2 k hk
      cases cs with
      | nil => simp at h1
      | cons c₀ cs =>
        cases ncs with
        | nil => simp at h2
        | cons nc₀ ncs =>
          simp only [List.length_cons, Nat.succ.injEq] at h1 h2
          cases k with
          | zero => simp [zipEvenOdd]
          | succ k =>
            cases k with
            | zero => simp [zipEvenOdd]
            | succ k =>
              have hk' : k < 2 * rs.length := by simp at hk; omega
              have hpar : (k + 2) % 2 = k % 2 := by omega
              have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
              simp only [zipEvenOdd, List.getElem_cons_succ,
                ih cs ncs h1 h2 k hk', hpar, hdiv]
  have hzip_w' : ∀ {m : ℕ} (u : BipartiteClosedWalk ℕ ℕ m),
      (List.ofFn fun j : Fin (2 * m) ↦
        if j.1 % 2 = 0 then star (A ((u.edgeAt j).1) ((u.edgeAt j).2))
        else A ((u.edgeAt j).1) ((u.edgeAt j).2)) =
      zipEvenOdd A (List.ofFn u.row) (List.ofFn u.col)
        (List.ofFn fun t : Fin m ↦ u.col (nextIdx t)) := by
    intro m u
    apply List.ext_getElem
    · simp [hzip_len (List.ofFn u.row) (List.ofFn u.col)
        (List.ofFn fun t : Fin m ↦ u.col (nextIdx t)) (by simp) (by simp)]
    · intro k hk1 hk2
      rw [List.length_ofFn] at hk1
      rw [List.getElem_ofFn, hzip_get (List.ofFn u.row) (List.ofFn u.col)
        (List.ofFn fun t : Fin m ↦ u.col (nextIdx t)) (by simp) (by simp) k (by simpa using hk1)]
      by_cases hk : k % 2 = 0
      · simp [hk, BipartiteClosedWalk.edgeAt_def, BipartiteClosedWalk.evenEdge_apply]
      · simp [hk, BipartiteClosedWalk.edgeAt_def, BipartiteClosedWalk.oddEdge_apply]
  have hrow_list : List.ofFn w'.row = (List.ofFn (rowBlock c f)).flatten := by
    apply List.ext_getElem
    · simp [length_flatten_blocks hrp f _ (length_rowBlock c f)]
    · intro idx h1 h2
      rw [List.getElem_ofFn]; rfl
  have hcol_list : List.ofFn w'.col = (List.ofFn (colPredBlock c f)).flatten := by
    apply List.ext_getElem
    · simp [length_flatten_blocks hrp f _ (length_colPredBlock c f)]
    · intro idx h1 h2
      rw [List.length_ofFn] at h1
      rw [List.getElem_ofFn]; dsimp only [w']; rw [buildAnchoredCycleWalk_col]
      simp_rw [cons_colBlock_eq hr c f]
      exact List.getElem_append_left
        (by rw [length_flatten_blocks hrp f _ (length_colPredBlock c f)]; exact h1)
  have hncol_list : (List.ofFn fun t : Fin p ↦ w'.col (nextIdx t)) =
      (List.ofFn (colBlock c f)).flatten := by
    apply List.ext_getElem
    · simp [length_flatten_blocks hrp f _ (length_colBlock c f)]
    · intro idx h1 h2
      rw [List.length_ofFn] at h1
      rw [List.getElem_ofFn, build_col_nextIdx_eq hr hrp c f ⟨idx, h1⟩]
  rw [hzip_w' w', hzip_w' c, hrow_list, hcol_list, hncol_list,
    zipEvenOdd_flatten_ofFn A _ _ _
      (fun i ↦ by rw [length_rowBlock, length_colPredBlock])
      (fun i ↦ by rw [length_colPredBlock, length_colBlock])]
  have hblk_prod (i : Fin r) :
      (zipEvenOdd A (rowBlock c f i) (colPredBlock c f i) (colBlock c f i)).prod =
        (((PlanarTree.treeEdgesRow (c.row i) (f.rowTrees i) ++
            PlanarTree.treeEdgesCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).map
          fun e ↦ ‖A e.1 e.2‖ ^ 2).prod) •
        (star (A (c.row i) (c.col i)) * A (c.row i) (c.col (nextIdx i))) := by
    have hne : c.col (nextIdx i) ::
        PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)) ≠ [] :=
      List.cons_ne_nil _ _
    have hlast := List.dropLast_append_getLast hne
    rw [PlanarTree.getLast_cons_colsFromCol] at hlast
    have hrow_p := (prod_zipEvenOdd_planarTree_aux A (f.rowSize i).1).1
      (c.row i) (c.col i) (c.col (nextIdx i)) (f.rowTrees i)
      (PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)))
      ((c.col (nextIdx i) ::
        PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).dropLast)
      (PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)))
      hlast (by simp)
    have hcol_p := (prod_zipEvenOdd_planarTree_aux A (f.colSize (nextIdx i)).1).2
      (c.col (nextIdx i)) (f.colTrees (nextIdx i))
    change (zipEvenOdd A
      (c.row i :: (PlanarTree.rowsFromRow (c.row i) (f.rowTrees i) ++
        PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))))
      (c.col i :: (PlanarTree.colsFromRow (c.row i) (f.rowTrees i) ++
        (c.col (nextIdx i) ::
          PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).dropLast))
      (PlanarTree.colsFromRow (c.row i) (f.rowTrees i) ++
        c.col (nextIdx i) ::
          PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)))).prod = _
    rw [hrow_p]
    simp only [List.prod_cons, List.prod_append, hcol_p, List.map_append]
    rw [(prod_treeWalkFactors_aux A (f.rowSize i).1).1 (c.row i) (f.rowTrees i),
      (prod_treeWalkFactors_aux A (f.colSize (nextIdx i)).1).2
        (c.col (nextIdx i)) (f.colTrees (nextIdx i)),
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm, smul_smul]
  have hprod_ofFn_smul : ∀ {m : ℕ} (sc : Fin m → ℝ) (el : Fin m → 𝔽),
      (List.ofFn fun i : Fin m ↦ sc i • el i).prod = (∏ i : Fin m, sc i) • (List.ofFn el).prod := by
    intro m sc el
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, ih, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
        smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [List.prod_flatten, List.map_ofFn]
  simp_rw [Function.comp_def, hblk_prod]
  rw [hprod_ofFn_smul, map_smul, smul_eq_mul]
  congr 1
  · have hfe_prod :
        ((CycleTreeForest.forestEdges c f).map fun e ↦ ‖A e.1 e.2‖ ^ 2).prod =
          ∏ i : Fin r,
            ((PlanarTree.treeEdgesRow (c.row i) (f.rowTrees i) ++
              PlanarTree.treeEdgesCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).map
                fun e ↦ ‖A e.1 e.2‖ ^ 2).prod := by
      rw [CycleTreeForest.forestEdges_def, List.map_flatten, List.prod_flatten, List.map_ofFn]
      simp [List.prod_ofFn, Function.comp_def]
    have hnodup_f := CycleTreeForest.nodup_forestEdges c f hR hC hRc hCc
    have hsdiff := edgeFinset_sdiff_eq_toFinset_forestEdges hr hrp c hrow hcol f hR hC hRc hCc
    change _ = ∏ e ∈ (buildAnchoredCycleWalk hr hrp c f).edgeFinset \ c.edgeFinset, ‖A e.1 e.2‖ ^ 2
    rw [← hfe_prod, hsdiff, ← List.prod_toFinset _ hnodup_f]
  · congr 1
    have hcyc_list :
        (List.ofFn fun i : Fin r ↦
          star (A (c.row i) (c.col i)) * A (c.row i) (c.col (nextIdx i))).prod =
          (zipEvenOdd A (List.ofFn c.row) (List.ofFn c.col)
            (List.ofFn fun t : Fin r ↦ c.col (nextIdx t))).prod := by
      have hprod2 : ∀ (rs cs ncs : List ℕ),
          rs.length = cs.length → cs.length = ncs.length →
          (zipEvenOdd A rs cs ncs).prod =
            ((rs.zip (cs.zip ncs)).map fun x ↦ star (A x.1 x.2.1) * A x.1 x.2.2).prod := by
        intro rs
        induction rs with
        | nil => intro _ _ _ _; simp [zipEvenOdd]
        | cons r₀ rs ih =>
          intro cs ncs h1 h2
          cases cs with
          | nil => simp at h1
          | cons c₀ cs =>
            cases ncs with
            | nil => simp at h2
            | cons nc₀ ncs =>
              simp only [List.length_cons, Nat.succ.injEq] at h1 h2
              simp only [zipEvenOdd, List.zip_cons_cons, List.map_cons, List.prod_cons,
                ih cs ncs h1 h2, mul_assoc]
      rw [hprod2 _ _ _ (by simp) (by simp)]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp [List.getElem_ofFn]
    rw [hcyc_list]

end TreeExcursionCollapse

/-! ### Uniform Walk-Pair Expectation Asymptotics (Type 1 and Type 2) -/

section PairExpectationAsymptotics

lemma prod_sub_limit_bound {n : ℕ} (a b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdiff : ∀ i, |a i - b i| ≤ δ) :
    |∏ i : Fin n, a i - ∏ i : Fin n, b i| ≤ (n : ℝ) * δ * (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have ha0 : |a 0| ≤ 1 + δ := by
      have := abs_sub_le (a 0) (b 0) 0
      simp only [sub_zero] at this
      linarith [hb 0, hdiff 0]
    have hprod_b : |∏ i : Fin n, b i.succ| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun (i : Fin n) _ ↦ abs_nonneg (b i.succ))
        fun (i : Fin n) _ ↦ hb i.succ
    have hsplit : a 0 * (∏ i : Fin n, a i.succ) - b 0 * (∏ i : Fin n, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin n, b i.succ) +
          a 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ) := by ring
    rw [hsplit]
    have h1 : |(a 0 - b 0) * (∏ i : Fin n, b i.succ)| ≤ δ := by
      rw [abs_mul]
      calc
        |a 0 - b 0| * |∏ i : Fin n, b i.succ| ≤ δ * 1 :=
          mul_le_mul (hdiff 0) hprod_b (abs_nonneg _) hδ
        _ = δ := mul_one δ
    have h2 : |a 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)| ≤
        (1 + δ) * ((n : ℝ) * δ * (1 + δ) ^ n) := by
      rw [abs_mul]
      exact mul_le_mul ha0 (ih (fun i ↦ a i.succ) (fun i ↦ b i.succ) (fun i ↦ hb i.succ)
        (fun i ↦ hdiff i.succ)) (abs_nonneg _) (by positivity)
    have h1_le : δ ≤ δ * (1 + δ) ^ n :=
      le_mul_of_one_le_right hδ (one_le_pow₀ (by linarith))
    have h1_le2 : δ * (1 + δ) ^ n ≤ δ * (1 + δ) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ n)) hδ
    calc
      |(a 0 - b 0) * (∏ i : Fin n, b i.succ) +
          a 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)|
          ≤ |(a 0 - b 0) * (∏ i : Fin n, b i.succ)| +
            |a 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)| := abs_add_le _ _
      _ ≤ δ + (1 + δ) * ((n : ℝ) * δ * (1 + δ) ^ n) := add_le_add h1 h2
      _ = δ + (n : ℝ) * δ * (1 + δ) ^ (n + 1) := by ring
      _ ≤ δ * (1 + δ) ^ (n + 1) + (n : ℝ) * δ * (1 + δ) ^ (n + 1) := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * δ * (1 + δ) ^ (n + 1) := by push_cast; ring

lemma prod_concat_sub_one_bound {m n : ℕ} (f : Fin m → ℝ) (g : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ i, |f i - 1| ≤ δ) (hg : ∀ j, |g j - 1| ≤ δ) :
    |(∏ i : Fin m, f i) * (∏ j : Fin n, g j) - 1| ≤
      ((m + n : ℕ) : ℝ) * δ * (1 + δ) ^ (m + n) := by
  let h : Fin (m + n) → ℝ := Fin.addCases f g
  have hprod : (∏ k : Fin (m + n), h k) = (∏ i : Fin m, f i) * (∏ j : Fin n, g j) := by
    simp [h, Fin.prod_univ_add]
  have h1 : (∏ _k : Fin (m + n), (1 : ℝ)) = 1 := by simp
  have hgoal := prod_sub_limit_bound h (fun _ ↦ 1) (fun _ ↦ by simp) hδ fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa [h] using hf i
    · simpa [h] using hg j
  rwa [hprod, h1] at hgoal

lemma integral_finset_prod_eq_prod_integral_of_iIndepFun {Ω ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {X : ι → Ω → β}
    (hind : iIndepFun X P) (hmeas : ∀ e, Measurable (X e)) (S : Finset ι)
    (f : ι → β → ℝ) (hf : ∀ e, Measurable (f e)) :
    ∫ ω, (∏ e ∈ S, f e (X e ω)) ∂P = ∏ e ∈ S, ∫ ω, f e (X e ω) ∂P := by
  have hind_sub : iIndepFun (fun e : S ↦ X e.1) P :=
    hind.precomp Subtype.val_injective
  have h1 : (fun ω ↦ ∏ e ∈ S, f e (X e ω)) = fun ω ↦ ∏ e : S, f e.1 (X e.1 ω) := by
    ext ω; exact (Finset.prod_coe_sort S (fun e ↦ f e (X e ω))).symm
  rw [h1, hind_sub.integral_fun_prod_comp (fun e ↦ (hmeas e.1).aemeasurable)
    (fun e ↦ (hf e.1).aestronglyMeasurable)]
  exact Finset.prod_coe_sort S (fun e ↦ ∫ ω, f e (X e ω) ∂P)

/-- **Uniform Type 1 (tree pair) walk covariance limit**: for `1 ≤ p₁, p₂`, uniformly over all
`IsTreePair w₁ w₂`, the covariance `𝔼[Z_{w₁} Z_{w₂}]` under recentered truncation converges to
`c₂(i, j) - 1`. -/
theorem tendsto_treePair_centeredWalkMonomial_cov {k p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : Fin k → Fin k → ℝ} {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ ρ) (i j : Fin k) :
    ∀ δ > 0, ∀ᶠ L : ℕ in atTop,
      ∀ (w₁ : BipartiteClosedWalk ℕ ℕ p₁) (w₂ : BipartiteClosedWalk ℕ ℕ p₂),
        IsTreePair w₁ w₂ →
          |∫ ω, centeredWalkMonomial P (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε)) w₁ ω *
              centeredWalkMonomial P (recenteredTruncArray (Z j) P (L : ℝ) (truncTau ε)) w₂ ω ∂P -
            (c₂ i j - 1)| < δ := by
  intro δ hδ
  have hε : 0 < ε := (hZ_mom i).1
  let τ := truncTau ε
  have hτ_pos : 0 < τ := truncTau_pos hε
  let M₁_top : ℕ := (p₁ - 1) + (p₂ - 1)
  let Cscale : ℝ := 1 + (1 + |c₂ i j|) * ((M₁_top : ℝ) * 2 ^ M₁_top) +
    ((p₁ + p₂ : ℕ) : ℝ) * 2 ^ (p₁ + p₂)
  have hC_pos : 0 < Cscale := by positivity
  let η : ℝ := min 1 (δ / (2 * Cscale))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hlim_i := tendsto_recenteredTruncArray_norm_sq hZ_mom hZ_cov i
  have hlim_j := tendsto_recenteredTruncArray_norm_sq hZ_mom hZ_cov j
  have hlim_ij := tendsto_recenteredTruncArray_norm_sq_cov hZ_mom hZ_cov i j
  have ev_i := (Metric.tendsto_nhds.mp hlim_i η hη_pos).and (eventually_ge_atTop 1)
  have ev_j := Metric.tendsto_nhds.mp hlim_j η hη_pos
  have ev_ij := Metric.tendsto_nhds.mp hlim_ij η hη_pos
  filter_upwards [ev_i, ev_j, ev_ij] with L ⟨hi_η, hL1_nat⟩ hj_η hij_η
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1_nat
  let B : ℝ := 2 * (L : ℝ) ^ τ
  have hB : 0 ≤ B := by positivity
  let Ai : ℕ → ℕ → Ω → 𝔽 := recenteredTruncArray (Z i) P (L : ℝ) τ
  let Aj : ℕ → ℕ → Ω → 𝔽 := recenteredTruncArray (Z j) P (L : ℝ) τ
  have hAi_bd : ∀ a b ω, ‖Ai a b ω‖ ≤ B := (hZ_mom i).norm_recenteredTruncArray_le hL1 hτ_pos.le
  have hAj_bd : ∀ a b ω, ‖Aj a b ω‖ ≤ B := (hZ_mom j).norm_recenteredTruncArray_le hL1 hτ_pos.le
  have hAi_meas : ∀ a b, Measurable (Ai a b) :=
    fun a b ↦ measurable_recenteredTruncArray (hZ_mom i).2.2.1 P (L : ℝ) τ a b
  have hAj_meas : ∀ a b, Measurable (Aj a b) :=
    fun a b ↦ measurable_recenteredTruncArray (hZ_mom j).2.2.1 P (L : ℝ) τ a b
  have hA_ind :
      IsJointDysonEntryArray (fun idx : Fin k ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ) P :=
    IsJointDysonEntryArray.recenteredTruncArray hZ_ind (L : ℝ) τ
  have hint_bound_sq : ∀ {A' : ℕ → ℕ → Ω → 𝔽}, (∀ a b, Measurable (A' a b)) →
      (∀ a b ω, ‖A' a b ω‖ ≤ B) → ∀ a b, |∫ ω, ‖A' a b ω‖ ^ 2 ∂P - 1| ≤ B ^ 2 + 1 := by
    intro A' hmeas hbd a b
    have hm : Measurable fun ω ↦ |‖A' a b ω‖ ^ 2| :=
      continuous_abs.measurable.comp ((continuous_norm.pow 2).measurable.comp (hmeas a b))
    have hint_b : Integrable (fun ω ↦ |‖A' a b ω‖ ^ 2|) P :=
      (integrable_const (B ^ 2)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd a b ω) 2)
    have h1 : |∫ ω, ‖A' a b ω‖ ^ 2 ∂P| ≤ B ^ 2 := by
      calc
        _ ≤ ∫ ω, |‖A' a b ω‖ ^ 2| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ω : Ω, B ^ 2 ∂P :=
          integral_mono hint_b (integrable_const _) fun ω ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hbd a b ω) 2
        _ = B ^ 2 := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have htri := abs_sub_le (∫ ω, ‖A' a b ω‖ ^ 2 ∂P) 0 1
    rw [sub_zero, zero_sub, abs_neg, abs_one] at htri; linarith
  have hint_bound_prod : ∀ a b,
      |∫ ω, ‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2 ∂P - c₂ i j| ≤ B ^ 4 + |c₂ i j| + 1 := by
    intro a b
    have hm : Measurable fun ω ↦ |‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2| :=
      continuous_abs.measurable.comp
        (((continuous_norm.pow 2).measurable.comp (hAi_meas a b)).mul
          ((continuous_norm.pow 2).measurable.comp (hAj_meas a b)))
    have hint_b : Integrable (fun ω ↦ |‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2|) P :=
      (integrable_const (B ^ 4)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity)]
          calc
            ‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2 ≤ B ^ 2 * B ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hAi_bd a b ω) 2)
                (pow_le_pow_left₀ (norm_nonneg _) (hAj_bd a b ω) 2)
                (sq_nonneg _) (by positivity)
            _ = B ^ 4 := by ring)
    have h1 : |∫ ω, ‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2 ∂P| ≤ B ^ 4 := by
      calc
        _ ≤ ∫ ω, |‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ω : Ω, B ^ 4 ∂P :=
          integral_mono hint_b (integrable_const _) fun ω ↦ by
            rw [abs_of_nonneg (by positivity)]
            calc
              ‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2 ≤ B ^ 2 * B ^ 2 :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hAi_bd a b ω) 2)
                  (pow_le_pow_left₀ (norm_nonneg _) (hAj_bd a b ω) 2)
                  (sq_nonneg _) (by positivity)
              _ = B ^ 4 := by ring
        _ = B ^ 4 := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have htri := abs_sub_le (∫ ω, ‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2 ∂P) 0 (c₂ i j)
    rw [sub_zero, zero_sub, abs_neg] at htri; linarith
  have h_bdd_i (a : ℕ) : BddAbove (Set.range fun b : ℕ ↦ |∫ ω, ‖Ai a b ω‖ ^ 2 ∂P - 1|) :=
    ⟨B ^ 2 + 1, by rintro _ ⟨b, rfl⟩; exact hint_bound_sq hAi_meas hAi_bd a b⟩
  have h_bdd_i_out : BddAbove (Set.range fun a : ℕ ↦ ⨆ b : ℕ, |∫ ω, ‖Ai a b ω‖ ^ 2 ∂P - 1|) :=
    ⟨B ^ 2 + 1, by rintro _ ⟨a, rfl⟩; exact ciSup_le fun b ↦ hint_bound_sq hAi_meas hAi_bd a b⟩
  have h_bdd_j (a : ℕ) : BddAbove (Set.range fun b : ℕ ↦ |∫ ω, ‖Aj a b ω‖ ^ 2 ∂P - 1|) :=
    ⟨B ^ 2 + 1, by rintro _ ⟨b, rfl⟩; exact hint_bound_sq hAj_meas hAj_bd a b⟩
  have h_bdd_j_out : BddAbove (Set.range fun a : ℕ ↦ ⨆ b : ℕ, |∫ ω, ‖Aj a b ω‖ ^ 2 ∂P - 1|) :=
    ⟨B ^ 2 + 1, by rintro _ ⟨a, rfl⟩; exact ciSup_le fun b ↦ hint_bound_sq hAj_meas hAj_bd a b⟩
  have h_bdd_ij (a : ℕ) : BddAbove (Set.range fun b : ℕ ↦
      |∫ ω, ‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2 ∂P - c₂ i j|) :=
    ⟨B ^ 4 + |c₂ i j| + 1, by rintro _ ⟨b, rfl⟩; exact hint_bound_prod a b⟩
  have h_bdd_ij_out : BddAbove (Set.range fun a : ℕ ↦ ⨆ b : ℕ,
      |∫ ω, ‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2 ∂P - c₂ i j|) :=
    ⟨B ^ 4 + |c₂ i j| + 1, by rintro _ ⟨a, rfl⟩; exact ciSup_le fun b ↦ hint_bound_prod a b⟩
  have h_each_i (a b : ℕ) : |∫ ω, ‖Ai a b ω‖ ^ 2 ∂P - 1| ≤ η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hi_η
    exact ((le_ciSup (h_bdd_i a) b).trans (le_ciSup h_bdd_i_out a)).trans hi_η.le
  have h_each_j (a b : ℕ) : |∫ ω, ‖Aj a b ω‖ ^ 2 ∂P - 1| ≤ η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hj_η
    exact ((le_ciSup (h_bdd_j a) b).trans (le_ciSup h_bdd_j_out a)).trans hj_η.le
  have h_each_ij (a b : ℕ) : |∫ ω, ‖Ai a b ω‖ ^ 2 * ‖Aj a b ω‖ ^ 2 ∂P - c₂ i j| ≤ η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hij_η
    exact ((le_ciSup (h_bdd_ij a) b).trans (le_ciSup h_bdd_ij_out a)).trans hij_η.le
  intro w₁ w₂ htree
  obtain ⟨e₀, ⟨hw₁, hw₂, hinterV⟩, _⟩ :=
    (isTreePair_iff_existsUnique_leading hp₁ hp₂ w₁ w₂).mp htree
  let c₀ := singleEdgeWalk e₀.1 e₀.2
  have hc₀_row : Function.Injective c₀.row := fun a b _ ↦ Subsingleton.elim a b
  have hc₀_col : Function.Injective c₀.col := fun a b _ ↦ Subsingleton.elim a b
  have hc₀_E : c₀.edgeFinset = {e₀} := singleEdgeWalk_edgeFinset e₀.1 e₀.2
  have he₀_w₁ : e₀ ∈ w₁.edgeFinset :=
    ((isLeadingCycleWalk_def c₀ w₁).mp hw₁).2.2.1 (hc₀_E ▸ Finset.mem_singleton_self e₀)
  have he₀_w₂ : e₀ ∈ w₂.edgeFinset :=
    ((isLeadingCycleWalk_def c₀ w₂).mp hw₂).2.2.1 (hc₀_E ▸ Finset.mem_singleton_self e₀)
  have hE1_card : w₁.edgeFinset.card = p₁ := by
    rcases (isLeadingCycleWalk_def c₀ w₁).mp hw₁ with ⟨_, _, _, hmc1, hmo1, hV1, _⟩
    have hEV : edgeEndpoints w₁.edgeFinset ⊆ w₁.vertexFinset := by rw [edgeEndpoints_edgeFinset]
    have hle :=
      card_le_card_edgeFinset_add_one_of_connected hEV (w₁.connected_induce_vertexFinset hp₁)
    have hsum : 2 * w₁.edgeFinset.card ≤ 2 * p₁ := by
      rw [← w₁.sum_edgeMult_eq]
      calc
        2 * w₁.edgeFinset.card = ∑ _e ∈ w₁.edgeFinset, 2 := by simp [mul_comm]
        _ ≤ ∑ e ∈ w₁.edgeFinset, w₁.edgeMult e :=
          Finset.sum_le_sum fun e he ↦ by
            by_cases hec : e ∈ c₀.edgeFinset
            · simp [hmc1 e hec]
            · exact hmo1 e he hec
    omega
  have hE2_card : w₂.edgeFinset.card = p₂ := by
    rcases (isLeadingCycleWalk_def c₀ w₂).mp hw₂ with ⟨_, _, _, hmc2, hmo2, hV2, _⟩
    have hEV : edgeEndpoints w₂.edgeFinset ⊆ w₂.vertexFinset := by rw [edgeEndpoints_edgeFinset]
    have hle :=
      card_le_card_edgeFinset_add_one_of_connected hEV (w₂.connected_induce_vertexFinset hp₂)
    have hsum : 2 * w₂.edgeFinset.card ≤ 2 * p₂ := by
      rw [← w₂.sum_edgeMult_eq]
      calc
        2 * w₂.edgeFinset.card = ∑ _e ∈ w₂.edgeFinset, 2 := by simp [mul_comm]
        _ ≤ ∑ e ∈ w₂.edgeFinset, w₂.edgeMult e :=
          Finset.sum_le_sum fun e he ↦ by
            by_cases hec : e ∈ c₀.edgeFinset
            · simp [hmc2 e hec]
            · exact hmo2 e he hec
    omega
  have hinterE : w₁.edgeFinset ∩ w₂.edgeFinset = {e₀} := by
    ext e; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨he1, he2⟩
      have h1 : Sum.inl e.1 ∈ ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (ℕ ⊕ ℕ)) :=
        hinterV ▸ Finset.mem_inter.mpr ⟨w₁.inl_mem_vertexFinset_of_mem_edgeFinset he1,
          w₂.inl_mem_vertexFinset_of_mem_edgeFinset he2⟩
      have h2 : Sum.inr e.2 ∈ ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (ℕ ⊕ ℕ)) :=
        hinterV ▸ Finset.mem_inter.mpr ⟨w₁.inr_mem_vertexFinset_of_mem_edgeFinset he1,
          w₂.inr_mem_vertexFinset_of_mem_edgeFinset he2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or] at h1 h2
      exact Prod.ext h1 h2
    · rintro rfl; exact ⟨he₀_w₁, he₀_w₂⟩
  have hsingle_val : ∀ (A₀ : ℕ → ℕ → 𝔽),
      dysonRe (List.ofFn fun j : Fin (2 * 1) ↦
        if j.1 % 2 = 0 then star (A₀ ((c₀.edgeAt j).1) ((c₀.edgeAt j).2))
        else A₀ ((c₀.edgeAt j).1) ((c₀.edgeAt j).2)).prod = ‖A₀ e₀.1 e₀.2‖ ^ 2 := by
    intro A₀
    have hlist : (List.ofFn fun j : Fin (2 * 1) ↦
        if j.1 % 2 = 0 then star (A₀ ((c₀.edgeAt j).1) ((c₀.edgeAt j).2))
        else A₀ ((c₀.edgeAt j).1) ((c₀.edgeAt j).2)) =
        [star (A₀ e₀.1 e₀.2), A₀ e₀.1 e₀.2] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp [c₀, BipartiteClosedWalk.edgeAt_def]
    rw [hlist, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, dysonRe_star_mul_self]
  have hwalk1 (ω : Ω) : walkMonomial Ai w₁ ω =
      ∏ e ∈ w₁.edgeFinset, ‖Ai e.1 e.2 ω‖ ^ 2 := by
    have hc := walkMonomial_eq_prod_norm_sq_mul_cycle_of_isLeadingCycleWalk
      (fun a b ↦ Ai a b ω) hc₀_row hc₀_col hw₁
    rw [hsingle_val (fun a b ↦ Ai a b ω), hc₀_E, ← Finset.erase_eq,
      Finset.prod_erase_mul _ _ he₀_w₁] at hc
    simpa [walkMonomial_def, walkStep_def] using hc
  have hwalk2 (ω : Ω) : walkMonomial Aj w₂ ω =
      ∏ e ∈ w₂.edgeFinset, ‖Aj e.1 e.2 ω‖ ^ 2 := by
    have hc := walkMonomial_eq_prod_norm_sq_mul_cycle_of_isLeadingCycleWalk
      (fun a b ↦ Aj a b ω) hc₀_row hc₀_col hw₂
    rw [hsingle_val (fun a b ↦ Aj a b ω), hc₀_E, ← Finset.erase_eq,
      Finset.prod_erase_mul _ _ he₀_w₂] at hc
    simpa [walkMonomial_def, walkStep_def] using hc
  let E₁' := w₁.edgeFinset.erase e₀
  let E₂' := w₂.edgeFinset.erase e₀
  have hE1'_card : E₁'.card = p₁ - 1 := by
    rw [Finset.card_erase_of_mem he₀_w₁, hE1_card]
  have hE2'_card : E₂'.card = p₂ - 1 := by
    rw [Finset.card_erase_of_mem he₀_w₂, hE2_card]
  have hdisj_12 : Disjoint E₁' E₂' := by
    rw [Finset.disjoint_left]; intro e he1 he2
    have hmem : e ∈ w₁.edgeFinset ∩ w₂.edgeFinset :=
      Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase he1, Finset.mem_of_mem_erase he2⟩
    rw [hinterE, Finset.mem_singleton] at hmem
    exact (Finset.ne_of_mem_erase he1) hmem
  have hdisj_01 : e₀ ∉ E₁' := Finset.notMem_erase e₀ _
  have hdisj_02 : e₀ ∉ E₂' := Finset.notMem_erase e₀ _
  have hprod_factor (ω : Ω) :
      walkMonomial Ai w₁ ω * walkMonomial Aj w₂ ω =
        (‖Ai e₀.1 e₀.2 ω‖ ^ 2 * ‖Aj e₀.1 e₀.2 ω‖ ^ 2) *
          (∏ e ∈ E₁', ‖Ai e.1 e.2 ω‖ ^ 2) * (∏ e ∈ E₂', ‖Aj e.1 e.2 ω‖ ^ 2) := by
    rw [hwalk1, hwalk2, ← Finset.mul_prod_erase w₁.edgeFinset _ he₀_w₁,
      ← Finset.mul_prod_erase w₂.edgeFinset _ he₀_w₂]
    dsimp [E₁', E₂']; ring
  -- Factor expectations across the disjoint edge sets `{e₀}`, `E₁'`, and `E₂'`
  let Eall : Finset (ℕ × ℕ) := insert e₀ (E₁' ∪ E₂')
  let facAll : (ℕ × ℕ) → (Fin k → 𝔽) → ℝ := fun e y ↦
    if e = e₀ then ‖y i‖ ^ 2 * ‖y j‖ ^ 2
    else if e ∈ E₁' then ‖y i‖ ^ 2
    else ‖y j‖ ^ 2
  have hfacAll_meas (e : ℕ × ℕ) : Measurable (facAll e) := by
    dsimp [facAll]; split_ifs
    · exact ((continuous_norm.pow 2).measurable.comp (measurable_pi_apply i)).mul
        ((continuous_norm.pow 2).measurable.comp (measurable_pi_apply j))
    · exact (continuous_norm.pow 2).measurable.comp (measurable_pi_apply i)
    · exact (continuous_norm.pow 2).measurable.comp (measurable_pi_apply j)
  have heq_all (ω : Ω) :
      walkMonomial Ai w₁ ω * walkMonomial Aj w₂ ω =
        ∏ e ∈ Eall, facAll e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) := by
    rw [hprod_factor]
    have hnot : e₀ ∉ E₁' ∪ E₂' := by simp [hdisj_01, hdisj_02]
    change _ = ∏ e ∈ insert e₀ (E₁' ∪ E₂'),
      facAll e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω)
    rw [Finset.prod_insert hnot, Finset.prod_union hdisj_12]
    have h0 : facAll e₀ (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e₀.1 e₀.2 ω) =
        ‖Ai e₀.1 e₀.2 ω‖ ^ 2 * ‖Aj e₀.1 e₀.2 ω‖ ^ 2 := by simp [facAll, Ai, Aj]
    have h1 : ∏ e ∈ E₁', facAll e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) =
        ∏ e ∈ E₁', ‖Ai e.1 e.2 ω‖ ^ 2 :=
      Finset.prod_congr rfl fun e he ↦ by
        have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
        simp [facAll, hne, he, Ai]
    have h2 : ∏ e ∈ E₂', facAll e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) =
        ∏ e ∈ E₂', ‖Aj e.1 e.2 ω‖ ^ 2 :=
      Finset.prod_congr rfl fun e he ↦ by
        have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
        have hnot1 : e ∉ E₁' := Finset.disjoint_right.mp hdisj_12 he
        simp [facAll, hne, hnot1, Aj]
    rw [h0, h1, h2, mul_assoc]
  have hint_prod_all :
      ∫ ω, walkMonomial Ai w₁ ω * walkMonomial Aj w₂ ω ∂P =
        (∫ ω, ‖Ai e₀.1 e₀.2 ω‖ ^ 2 * ‖Aj e₀.1 e₀.2 ω‖ ^ 2 ∂P) *
          (∏ e ∈ E₁', ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P) *
          (∏ e ∈ E₂', ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P) := by
    simp_rw [heq_all]
    rw [integral_finset_prod_eq_prod_integral_of_iIndepFun hA_ind.2.2
      (fun e ↦ measurable_pi_iff.mpr fun idx ↦ hA_ind.2.1 idx e.1 e.2)
      Eall facAll hfacAll_meas]
    have hnot : e₀ ∉ E₁' ∪ E₂' := by simp [hdisj_01, hdisj_02]
    change (∏ e ∈ insert e₀ (E₁' ∪ E₂'),
      ∫ ω, facAll e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) ∂P) = _
    rw [Finset.prod_insert hnot, Finset.prod_union hdisj_12]
    have h0 : ∫ ω, facAll e₀ (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e₀.1 e₀.2 ω) ∂P =
        ∫ ω, ‖Ai e₀.1 e₀.2 ω‖ ^ 2 * ‖Aj e₀.1 e₀.2 ω‖ ^ 2 ∂P := by simp [facAll, Ai, Aj]
    have h1 : ∏ e ∈ E₁', ∫ ω, facAll e
        (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) ∂P =
        ∏ e ∈ E₁', ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P :=
      Finset.prod_congr rfl fun e he ↦ by
        have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
        simp [facAll, hne, he, Ai]
    have h2 : ∏ e ∈ E₂', ∫ ω, facAll e
        (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) ∂P =
        ∏ e ∈ E₂', ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P :=
      Finset.prod_congr rfl fun e he ↦ by
        have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
        have hnot1 : e ∉ E₁' := Finset.disjoint_right.mp hdisj_12 he
        simp [facAll, hne, hnot1, Aj]
    rw [h0, h1, h2, mul_assoc]
  have hint_w1 :
      ∫ ω, walkMonomial Ai w₁ ω ∂P = ∏ e ∈ w₁.edgeFinset, ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P := by
    have hw1_eq (ω : Ω) : walkMonomial Ai w₁ ω =
        ∏ e ∈ w₁.edgeFinset, (fun (_ : ℕ × ℕ) (y : Fin k → 𝔽) ↦ ‖y i‖ ^ 2) e
          (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) := hwalk1 ω
    simp_rw [hw1_eq]
    exact integral_finset_prod_eq_prod_integral_of_iIndepFun hA_ind.2.2
      (fun e ↦ measurable_pi_iff.mpr fun idx ↦ hA_ind.2.1 idx e.1 e.2)
      w₁.edgeFinset (fun _ y ↦ ‖y i‖ ^ 2)
      (fun _ ↦ (continuous_norm.pow 2).measurable.comp (measurable_pi_apply i))
  have hint_w2 :
      ∫ ω, walkMonomial Aj w₂ ω ∂P = ∏ e ∈ w₂.edgeFinset, ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P := by
    have hw2_eq (ω : Ω) : walkMonomial Aj w₂ ω =
        ∏ e ∈ w₂.edgeFinset, (fun (_ : ℕ × ℕ) (y : Fin k → 𝔽) ↦ ‖y j‖ ^ 2) e
          (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) := hwalk2 ω
    simp_rw [hw2_eq]
    exact integral_finset_prod_eq_prod_integral_of_iIndepFun hA_ind.2.2
      (fun e ↦ measurable_pi_iff.mpr fun idx ↦ hA_ind.2.1 idx e.1 e.2)
      w₂.edgeFinset (fun _ y ↦ ‖y j‖ ^ 2)
      (fun _ ↦ (continuous_norm.pow 2).measurable.comp (measurable_pi_apply j))
  have hint_centered :
      ∫ ω, centeredWalkMonomial P Ai w₁ ω * centeredWalkMonomial P Aj w₂ ω ∂P =
        (∫ ω, walkMonomial Ai w₁ ω * walkMonomial Aj w₂ ω ∂P) -
          (∫ ω, walkMonomial Ai w₁ ω ∂P) * (∫ ω, walkMonomial Aj w₂ ω ∂P) := by
    have hm1 : Integrable (walkMonomial Ai w₁) P :=
      Integrable.of_bound (measurable_walkMonomial (hAi_meas) w₁).aestronglyMeasurable
        (B ^ (2 * p₁)) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_walkMonomial_le hAi_bd w₁ ω)
    have hm2 : Integrable (walkMonomial Aj w₂) P :=
      Integrable.of_bound (measurable_walkMonomial (hAj_meas) w₂).aestronglyMeasurable
        (B ^ (2 * p₂)) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_walkMonomial_le hAj_bd w₂ ω)
    have hprod_int : Integrable (fun ω ↦ walkMonomial Ai w₁ ω * walkMonomial Aj w₂ ω) P :=
      Integrable.of_bound
        ((measurable_walkMonomial hAi_meas w₁).mul
          (measurable_walkMonomial hAj_meas w₂)).aestronglyMeasurable
        (B ^ (2 * p₁) * B ^ (2 * p₂)) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (abs_walkMonomial_le hAi_bd w₁ ω) (abs_walkMonomial_le hAj_bd w₂ ω)
            (abs_nonneg _) (by positivity))
    let c₁ := ∫ ω', walkMonomial Ai w₁ ω' ∂P
    let c₂' := ∫ ω', walkMonomial Aj w₂ ω' ∂P
    have hexp : (fun ω ↦ centeredWalkMonomial P Ai w₁ ω * centeredWalkMonomial P Aj w₂ ω) =
        fun ω ↦ walkMonomial Ai w₁ ω * walkMonomial Aj w₂ ω -
          c₁ * walkMonomial Aj w₂ ω - c₂' * walkMonomial Ai w₁ ω + c₁ * c₂' := by
      ext ω; change (walkMonomial Ai w₁ ω - c₁) * (walkMonomial Aj w₂ ω - c₂') = _; ring
    have hi_sub1 := integral_sub hprod_int (hm2.const_mul c₁)
    have hi_sub2 := integral_sub (hprod_int.sub (hm2.const_mul c₁)) (hm1.const_mul c₂')
    have hi_add := integral_add ((hprod_int.sub (hm2.const_mul c₁)).sub (hm1.const_mul c₂'))
      (integrable_const (c₁ * c₂'))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hi_sub1 hi_sub2 hi_add
    rw [hexp, hi_add, hi_sub2, hi_sub1, integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    dsimp [c₁, c₂']; ring
  -- Bound the product approximations via `prod_concat_sub_one_bound`
  let M₁ : ℕ := (p₁ - 1) + (p₂ - 1)
  have h12_sub_approx :
      |(∏ e ∈ E₁', ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P) * (∏ e ∈ E₂', ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P) - 1| ≤
        (M₁ : ℝ) * η * 2 ^ M₁ := by
    let eq1 := E₁'.equivFin
    let eq2 := E₂'.equivFin
    have hrew1 : ∏ e ∈ E₁', ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P =
        ∏ x : Fin (p₁ - 1), ∫ ω, ‖Ai ((eq1.symm (Fin.cast hE1'_card.symm x)).1.1)
          ((eq1.symm (Fin.cast hE1'_card.symm x)).1.2) ω‖ ^ 2 ∂P := by
      rw [← Finset.prod_coe_sort E₁']
      exact Fintype.prod_equiv (eq1.trans (finCongr hE1'_card)) _ _ fun x ↦ by simp
    have hrew2 : ∏ e ∈ E₂', ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P =
        ∏ y : Fin (p₂ - 1), ∫ ω, ‖Aj ((eq2.symm (Fin.cast hE2'_card.symm y)).1.1)
          ((eq2.symm (Fin.cast hE2'_card.symm y)).1.2) ω‖ ^ 2 ∂P := by
      rw [← Finset.prod_coe_sort E₂']
      exact Fintype.prod_equiv (eq2.trans (finCongr hE2'_card)) _ _ fun y ↦ by simp
    rw [hrew1, hrew2]
    refine (prod_concat_sub_one_bound _ _ hη_pos.le (fun x ↦ h_each_i _ _)
      (fun y ↦ h_each_j _ _)).trans ?_
    dsimp [M₁]
    gcongr
    linarith
  have hw12_approx :
      |(∏ e ∈ w₁.edgeFinset, ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P) *
          (∏ e ∈ w₂.edgeFinset, ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P) - 1| ≤
        ((p₁ + p₂ : ℕ) : ℝ) * η * 2 ^ (p₁ + p₂) := by
    let eq1 := w₁.edgeFinset.equivFin
    let eq2 := w₂.edgeFinset.equivFin
    have hrew1 : ∏ e ∈ w₁.edgeFinset, ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P =
        ∏ x : Fin p₁, ∫ ω, ‖Ai ((eq1.symm (Fin.cast hE1_card.symm x)).1.1)
          ((eq1.symm (Fin.cast hE1_card.symm x)).1.2) ω‖ ^ 2 ∂P := by
      rw [← Finset.prod_coe_sort w₁.edgeFinset]
      exact Fintype.prod_equiv (eq1.trans (finCongr hE1_card)) _ _ fun x ↦ by simp
    have hrew2 : ∏ e ∈ w₂.edgeFinset, ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P =
        ∏ y : Fin p₂, ∫ ω, ‖Aj ((eq2.symm (Fin.cast hE2_card.symm y)).1.1)
          ((eq2.symm (Fin.cast hE2_card.symm y)).1.2) ω‖ ^ 2 ∂P := by
      rw [← Finset.prod_coe_sort w₂.edgeFinset]
      exact Fintype.prod_equiv (eq2.trans (finCongr hE2_card)) _ _ fun y ↦ by simp
    rw [hrew1, hrew2]
    refine (prod_concat_sub_one_bound _ _ hη_pos.le (fun x ↦ h_each_i _ _)
      (fun y ↦ h_each_j _ _)).trans ?_
    gcongr
    linarith
  let X₀ : ℝ := ∫ ω, ‖Ai e₀.1 e₀.2 ω‖ ^ 2 * ‖Aj e₀.1 e₀.2 ω‖ ^ 2 ∂P
  let P₁₂ : ℝ := (∏ e ∈ E₁', ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P) *
    (∏ e ∈ E₂', ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P)
  let W₁₂ : ℝ := (∏ e ∈ w₁.edgeFinset, ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P) *
    (∏ e ∈ w₂.edgeFinset, ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P)
  have hP₁₂_abs : |P₁₂| ≤ 1 + (M₁ : ℝ) * η * 2 ^ M₁ := by
    have htri := abs_sub_le P₁₂ 1 0
    simp only [sub_zero, abs_one] at htri
    linarith [show |P₁₂ - 1| ≤ (M₁ : ℝ) * η * 2 ^ M₁ from h12_sub_approx]
  have hmain_eq :
      (∫ ω, centeredWalkMonomial P (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε)) w₁ ω *
          centeredWalkMonomial P (recenteredTruncArray (Z j) P (L : ℝ) (truncTau ε)) w₂ ω ∂P) -
        (c₂ i j - 1) =
      (X₀ - c₂ i j) * P₁₂ + c₂ i j * (P₁₂ - 1) - (W₁₂ - 1) := by
    change (∫ ω, centeredWalkMonomial P Ai w₁ ω * centeredWalkMonomial P Aj w₂ ω ∂P) -
      (c₂ i j - 1) = _
    rw [hint_centered, hint_prod_all, hint_w1, hint_w2]
    dsimp [X₀, P₁₂, W₁₂]
    ring
  rw [hmain_eq]
  have hterm1 : |(X₀ - c₂ i j) * P₁₂| ≤ η * (1 + (M₁ : ℝ) * η * 2 ^ M₁) := by
    rw [abs_mul]
    exact mul_le_mul (h_each_ij e₀.1 e₀.2) hP₁₂_abs (abs_nonneg _) hη_pos.le
  have hterm2 : |c₂ i j * (P₁₂ - 1)| ≤ |c₂ i j| * ((M₁ : ℝ) * η * 2 ^ M₁) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h12_sub_approx (abs_nonneg _)
  have hterm3 : |W₁₂ - 1| ≤ ((p₁ + p₂ : ℕ) : ℝ) * η * 2 ^ (p₁ + p₂) := hw12_approx
  have hη_sq : η * ((M₁ : ℝ) * η * 2 ^ M₁) ≤ η * ((M₁ : ℝ) * 2 ^ M₁) := by
    have : (M₁ : ℝ) * η * 2 ^ M₁ ≤ (M₁ : ℝ) * 2 ^ M₁ := by
      have hnn : 0 ≤ (M₁ : ℝ) * 2 ^ M₁ := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left this hη_pos.le
  calc
    |(X₀ - c₂ i j) * P₁₂ + c₂ i j * (P₁₂ - 1) - (W₁₂ - 1)|
        ≤ |(X₀ - c₂ i j) * P₁₂| + |c₂ i j * (P₁₂ - 1)| + |W₁₂ - 1| := by
          have hsub_tri := abs_sub_le ((X₀ - c₂ i j) * P₁₂ + c₂ i j * (P₁₂ - 1)) 0 (W₁₂ - 1)
          rw [sub_zero, zero_sub, abs_neg] at hsub_tri
          linarith [abs_add_le ((X₀ - c₂ i j) * P₁₂) (c₂ i j * (P₁₂ - 1))]
    _ ≤ η * (1 + (M₁ : ℝ) * η * 2 ^ M₁) + |c₂ i j| * ((M₁ : ℝ) * η * 2 ^ M₁) +
          ((p₁ + p₂ : ℕ) : ℝ) * η * 2 ^ (p₁ + p₂) := by linarith
    _ ≤ Cscale * η := by
          dsimp [Cscale, M₁_top, M₁]
          have : η * (1 + (((p₁ - 1) + (p₂ - 1) : ℕ) : ℝ) * η * 2 ^ ((p₁ - 1) + (p₂ - 1))) =
              η + η * ((((p₁ - 1) + (p₂ - 1) : ℕ) : ℝ) * η * 2 ^ ((p₁ - 1) + (p₂ - 1))) := by ring
          linarith [hη_sq]
    _ ≤ Cscale * (δ / (2 * Cscale)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    _ = δ / 2 := by field_simp [hC_pos.ne']
    _ < δ := half_lt_self hδ

end PairExpectationAsymptotics

end Papers.arxiv_2112_13728
