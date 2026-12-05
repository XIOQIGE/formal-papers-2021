module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03771.GroebnerDeg2AndN2

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Tail Factorization and Hybrid Orbit Coverage Helpers for Three-Variable Ferns

This module provides computable tail-factorization and hybrid `(tail, full)` orbit-covering
lemmas for three-variable fern elements `rootLeafSum (genericMatrix 3) (fernTree d 3) μ`, used in
Section 5 (``, `main.tex:452-473`) of Mario DeFranco, *"On the Jacobian Conjecture
and ideal membership for degree $d$-linear maps"* (`arXiv:2111.03771`), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Because the leftmost edge factor `tupleScaledMatrix A (t 0) 0 x` equals
`A 0 x * ∏ q, A 0 (t 0 q)`, the factor `∏ q, paramVar 0 (t 0 q)` pulls out of the entire sum,
reducing non-exceptional ideal membership at degrees `d = 3, 4` primarily to two-factor tails
`fernTailProdSparse vn (List.ofFn (t 1)) (List.ofFn (t 2))`.

## Source correspondence

- Supporting reflection infrastructure for `main.tex`
  (`main.tex:452-473`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03771

section TailAndCover

/-- Canonical key `(l₁, vn, l₂)` for the first-tuple-factored tail `fernTailProdSparse`. -/
abbrev Fin3TailKey : Type := List (Fin 3) × Fin 3 × List (Fin 3)

/-- Lexicographic comparison on `Fin3TailKey`. -/
@[expose] def ltFin3TailKey (a b : Fin3TailKey) : Bool :=
  if a.1 != b.1 then ltFin3List a.1 b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else ltFin3List a.2.2 b.2.2

/-- Sub-linear sorted-list membership test (`sortedContains lt x ys = true → x ∈ ys`). -/
@[expose] def sortedContains {α : Type*} [BEq α] (lt : α → α → Bool) (x : α) :
    List α → Bool
  | [] => false
  | y :: ys =>
    if x == y then true else if lt y x then sortedContains lt x ys else false

/-- Soundness of `sortedContains`: `sortedContains lt x ys = true` implies `x ∈ ys`. -/
theorem mem_of_sortedContains {α : Type*} [BEq α] [LawfulBEq α] (lt : α → α → Bool)
    (x : α) : ∀ {ys : List α}, sortedContains lt x ys = true → x ∈ ys
  | [], h => by simp [sortedContains] at h
  | y :: ys, h => by
    rw [sortedContains] at h
    split_ifs at h with hxy hlt
    · exact (beq_iff_eq.mp hxy) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem y (mem_of_sortedContains lt x h)

/-- Computable two-step fern tail `∑ x y, a_{0,x} * M(t₁)_{x,y} * M(t₂)_{y,vn}` in
`SparsePoly`. -/
@[expose] def fernTailProdSparse (vn : Fin 3) (t₁ t₂ : List (Fin 3)) : SparsePoly :=
  let m1 (u v : Fin 3) := tupleScaledSparse t₁ u v
  let m2 (u v : Fin 3) := tupleScaledSparse t₂ u v
  sumPolys (List.finRange 3 |>.flatMap fun x ↦ List.finRange 3 |>.map fun y ↦
    mulPoly [(varMon 0 x, 1)] (mulPoly (m1 x y) (m2 y vn)))

/-- Sparse polynomial `fernTailProdSparse` attached to a `Fin3TailKey`. -/
@[expose] def fernTailOfKey (k : Fin3TailKey) : SparsePoly :=
  fernTailProdSparse k.2.1 k.1 k.2.2

/-- Definitional characterization of `fernTailOfKey`. -/
theorem fernTailOfKey_def (k : Fin3TailKey) :
    fernTailOfKey k = fernTailProdSparse k.2.1 k.1 k.2.2 := rfl

/-- Definitional characterization of `fernTripleOfKey`. -/
theorem fernTripleOfKey_eq (k : Fin3Key) :
    fernTripleOfKey k = fernTripleProdSparse 0 k.2.2.1 k.1 k.2.1 k.2.2.2 := rfl

/-- Evaluation and coordinate digit bound of `fernTailProdSparse vn (List.ofFn t₁)
(List.ofFn t₂)`. -/
theorem evalPoly_fernTailProdSparse {d : ℕ} (hd1 : 1 ≤ d) (hd20 : d ≤ 20)
    (vn : Fin 3) (t₁ t₂ : Fin (d - 1) → Fin 3) :
    evalPoly (fernTailProdSparse vn (List.ofFn t₁) (List.ofFn t₂)) =
      (∑ x : Fin 3, ∑ y : Fin 3,
        paramVar 0 x *
          (tupleScaledMatrix (genericMatrix 3) t₁ x y *
            tupleScaledMatrix (genericMatrix 3) t₂ y vn)) ∧
      polyMaxDigit (2 * d + 1) (fernTailProdSparse vn (List.ofFn t₁) (List.ofFn t₂)) = true := by
  have hev₁ : ∀ u v, evalPoly (tupleScaledSparse (List.ofFn t₁) u v) =
      tupleScaledMatrix (genericMatrix 3) t₁ u v :=
    fun u v ↦ (evalPoly_tupleScaledSparse hd1 hd20 t₁ u v).1
  have hbd₁ : ∀ u v, polyMaxDigit d (tupleScaledSparse (List.ofFn t₁) u v) = true :=
    fun u v ↦ (evalPoly_tupleScaledSparse hd1 hd20 t₁ u v).2
  have hev₂ : ∀ u v, evalPoly (tupleScaledSparse (List.ofFn t₂) u v) =
      tupleScaledMatrix (genericMatrix 3) t₂ u v :=
    fun u v ↦ (evalPoly_tupleScaledSparse hd1 hd20 t₂ u v).1
  have hbd₂ : ∀ u v, polyMaxDigit d (tupleScaledSparse (List.ofFn t₂) u v) = true :=
    fun u v ↦ (evalPoly_tupleScaledSparse hd1 hd20 t₂ u v).2
  have hvar_bd (x : Fin 3) : polyMaxDigit 1 [(varMon 0 x, 1)] = true := by
    rw [polyMaxDigit_cons]
    exact ⟨monMaxDigit_varMon 0 x, polyMaxDigit_nil _⟩
  have hvar_ev (x : Fin 3) : evalPoly [(varMon 0 x, 1)] = paramVar 0 x := by
    simp [evalMon_varMon]
  refine ⟨?_, ?_⟩
  · rw [fernTailProdSparse, evalPoly_sumPolys]
    have hterm : ∀ x y : Fin 3,
        evalPoly (mulPoly [(varMon 0 x, 1)]
          (mulPoly (tupleScaledSparse (List.ofFn t₁) x y)
            (tupleScaledSparse (List.ofFn t₂) y vn))) =
          paramVar 0 x *
            (tupleScaledMatrix (genericMatrix 3) t₁ x y *
              tupleScaledMatrix (genericMatrix 3) t₂ y vn) := by
      intro x y
      have h12 := evalPoly_mulPoly (hbd₁ x y) (hbd₂ y vn) (by omega)
      have hb12 := polyMaxDigit_mulPoly (hbd₁ x y) (hbd₂ y vn) (by omega)
      rw [evalPoly_mulPoly (hvar_bd x) hb12 (by omega), hvar_ev, h12, hev₁, hev₂]
    rw [List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero, hterm,
      Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  · rw [fernTailProdSparse]
    refine polyMaxDigit_sumPolys _ fun p hp ↦ ?_
    rcases List.mem_flatMap.mp hp with ⟨x, _, hpx⟩
    rcases List.mem_map.mp hpx with ⟨y, _, rfl⟩
    have hb12 := polyMaxDigit_mulPoly (hbd₁ x y) (hbd₂ y vn) (by omega)
    rw [show 2 * d + 1 = 1 + (d + d) by omega]
    exact polyMaxDigit_mulPoly (hvar_bd x) hb12 (by omega)

/-- Row-`0` factorization of `rootLeafSum (genericMatrix 3) (fernTree d 3)` in terms of
`fernTailProdSparse`. -/
theorem rootLeafSum_fernTupleRootLeaf_zero_eq_mul_fernTailProdSparse {d : ℕ}
    (hd1 : 1 ≤ d) (hd20 : d ≤ 20) (vn : Fin 3) (t : Fin 3 → Fin (d - 1) → Fin 3) :
    rootLeafSum (genericMatrix 3) (fernTree d 3) (fernTupleRootLeaf d 3 0 t vn) =
      (∏ q : Fin (d - 1), paramVar 0 (t 0 q)) *
        evalPoly (fernTailProdSparse vn (List.ofFn (t 1)) (List.ofFn (t 2))) := by
  rw [(evalPoly_fernTailProdSparse hd1 hd20 vn (t 1) (t 2)).1,
    rootLeafSum_fernTupleRootLeaf hd1 (by omega : 1 ≤ 3) (genericMatrix 3) 0 t vn,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
  simp only [Matrix.mul_apply, tupleScaledMatrix_apply, genericMatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Check that every non-exceptional `S_3`-orbit representative in `allFin3OrbitReps d` is
covered either by its tail key in `tailCovered` or by its full key in `fullCovered`. -/
@[expose] def checkTailOrFullCover (d : ℕ) (tailCovered : List Fin3TailKey)
    (fullCovered : List Fin3Key) : Bool :=
  let ts := fastSort (fun a b ↦ !ltFin3TailKey b a) tailCovered
  let fs := fastSort (fun a b ↦ !ltFin3Key b a) fullCovered
  ((allFin3OrbitReps d).filter (· != fernExceptionalKey d)).all fun k ↦
    sortedContains ltFin3TailKey (k.2.1, k.2.2.1, k.2.2.2) ts ||
      sortedContains ltFin3Key k fs

/-- Cover all non-exceptional `S_3`-orbits of `fernTree d 3` using a combination of certified
two-step tails `tailCovered` and full three-step certificates `fullCovered`. -/
theorem rootLeafSum_fernTree_fin3_mem_of_tail_or_full_cover {d : ℕ} (hd : 2 ≤ d) (hd20 : d ≤ 20)
    (tailCovered : List Fin3TailKey) (fullCovered : List Fin3Key)
    (hcover : checkTailOrFullCover d tailCovered fullCovered = true)
    (htail : ∀ tk ∈ tailCovered, evalPoly (fernTailOfKey tk) ∈ jacobianIdeal d 3)
    (hfull : ∀ k ∈ fullCovered, evalPoly (fernTripleOfKey k) ∈ jacobianIdeal d 3)
    (μ : RootLeafLabeledTree (fernTree d 3) 3)
    (hμ : ∀ σ : Equiv.Perm (Fin 3), μ ≠ fun v ↦ σ (fernExceptionalRep1 d v)) :
    rootLeafSum (genericMatrix 3) (fernTree d 3) μ ∈ jacobianIdeal d 3 := by
  refine rootLeafSum_fernTree_fin3_mem_jacobianIdeal_except hd ?_ μ hμ
  intro t vn hrep hne
  let k : Fin3Key := (List.ofFn (t 0), List.ofFn (t 1), vn, List.ofFn (t 2))
  have hmem_filt : k ∈ (allFin3OrbitReps d).filter (· != fernExceptionalKey d) := by
    rw [List.mem_filter, bne_iff_ne]
    exact ⟨mem_allFin3OrbitReps (by omega) hrep, hne⟩
  rw [checkTailOrFullCover, List.all_eq_true] at hcover
  have hcov := hcover k hmem_filt
  rw [Bool.or_eq_true] at hcov
  rcases hcov with htk | hfk
  · have hm_ts := mem_of_sortedContains ltFin3TailKey (k.2.1, k.2.2.1, k.2.2.2) htk
    have hm_tail := mem_of_mem_fastSort (fun a b ↦ !ltFin3TailKey b a) hm_ts
    have hmem_tail := htail (k.2.1, k.2.2.1, k.2.2.2) hm_tail
    rw [fernTailOfKey_def] at hmem_tail
    rw [rootLeafSum_fernTupleRootLeaf_zero_eq_mul_fernTailProdSparse (by omega) hd20 vn t]
    exact Ideal.mul_mem_left _ _ hmem_tail
  · have hm_fs := mem_of_sortedContains ltFin3Key k hfk
    have hm_full := mem_of_mem_fastSort (fun a b ↦ !ltFin3Key b a) hm_fs
    have hk_mem := hfull k hm_full
    rw [fernTripleOfKey_eq] at hk_mem
    rwa [(evalPoly_fernTripleProdSparse (by omega) hd20 0 vn t).1] at hk_mem

/-- Verify `evalPoly (fernTailOfKey tk) ∈ jacobianIdeal d 3` for every item in a batch. -/
theorem evalPoly_fernTailOfKey_mem_of_checkIdealBatch {d : ℕ} (hd : 2 ≤ d) (hd10 : d ≤ 10)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true)
    (gens : Array SparsePoly)
    (hgens : (gens == ((jacGenList d).map Prod.snd).toArray) = true)
    (items : List (Fin3TailKey × ℤ × List (ℤ × ℕ × ℕ)))
    (hbatch : checkIdealBatch gens
      (items.map fun it ↦ (fernTailOfKey it.1, it.2.1, it.2.2)) = true) :
    ∀ it ∈ items, evalPoly (fernTailOfKey it.1) ∈ jacobianIdeal d 3 := by
  have heq : gens = ((jacGenList d).map Prod.snd).toArray := beq_iff_eq.mp hgens
  subst heq
  obtain ⟨hgm, hgb⟩ := jacGenList_spec hd hd10 hs
  have hmem := evalPoly_mem_of_checkIdealBatch ((jacGenList d).map Prod.snd).toArray
    (by simpa using hgm) (by simpa using hgb) _ hbatch
  intro it hit
  exact hmem (fernTailOfKey it.1, it.2.1, it.2.2) (List.mem_map.mpr ⟨it, hit, rfl⟩)

/-- Verify `evalPoly target ∈ jacobianIdeal d 3` via `checkIdealCert` against `gens`. -/
theorem evalPoly_mem_jacobianIdeal_of_checkIdealCert {d : ℕ} (hd : 2 ≤ d) (hd10 : d ≤ 10)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true)
    (gens : Array SparsePoly)
    (hgens : (gens == ((jacGenList d).map Prod.snd).toArray) = true)
    (target : SparsePoly) (scale : ℤ) (terms : List (ℤ × ℕ × ℕ))
    (hcheck : checkIdealCert gens target scale terms = true) :
    evalPoly target ∈ jacobianIdeal d 3 := by
  have heq : gens = ((jacGenList d).map Prod.snd).toArray := beq_iff_eq.mp hgens
  subst heq
  obtain ⟨hgm, hgb⟩ := jacGenList_spec hd hd10 hs
  exact evalPoly_mem_of_checkIdealCert ((jacGenList d).map Prod.snd).toArray
    (by simpa using hgm) (by simpa using hgb) target scale terms hcheck

/-- Verify `evalPoly target ∈ jacobianIdeal d 3` via `checkIdealCertChunked` against `gens`. -/
theorem evalPoly_mem_jacobianIdeal_of_checkIdealCertChunked {d : ℕ} (hd : 2 ≤ d) (hd10 : d ≤ 10)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true)
    (gens : Array SparsePoly)
    (hgens : (gens == ((jacGenList d).map Prod.snd).toArray) = true)
    (target : SparsePoly) (scale : ℤ) (chunks : List (List (ℤ × ℕ × ℕ) × SparsePoly))
    (hcheck : checkIdealCertChunked gens target scale chunks = true) :
    evalPoly target ∈ jacobianIdeal d 3 := by
  have heq : gens = ((jacGenList d).map Prod.snd).toArray := beq_iff_eq.mp hgens
  subst heq
  obtain ⟨hgm, hgb⟩ := jacGenList_spec hd hd10 hs
  exact evalPoly_mem_of_checkIdealCertChunked ((jacGenList d).map Prod.snd).toArray
    (by simpa using hgm) (by simpa using hgb) target scale chunks hcheck

end TailAndCover

end Papers.arxiv_2111_03771

end
