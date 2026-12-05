module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl,
   "Sign-restricted matrices of 0's, 1's, and −1's", arXiv:2101.04150 (arXiv:2101.04150v1),
   https://arxiv.org/abs/2101.04150, DOI: https://doi.org/10.1016/j.laa.2021.01.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_2101_04150.Defs

/-!
# Generalized Digraph Incidence Matrices and Sign-Restrictedness

Incidence matrices and generalized vertex-loop incidence matrices $M(S)$ of finite loopless
directed graphs, formalizing Example 2.4 (``) and the acyclicity and
degree-balance characterization of Theorem 2.5 (``) via topological
vertex ordering and inductive maximal-path peeling (Brualdi and Dahl, 2021, `arXiv:2101.04150v1`,
Section 2).

## Main declarations

* Generalized digraph incidence matrices: `incidenceMatrix`,
  `not_isSignRestricted_incidenceMatrix`, `genIncidenceMatrix`,
  `isSignRestricted_genIncidenceMatrix_iff_of_sOrder`, `rowSum_genIncidenceMatrix`,
  `exIncDigraph`, `exIncLoopSet`, `exIncSOrder`, `exIncEOrder`,
  `exIncTargetMatrix`, `genIncidenceMatrix_exIncDigraph`,
  `exists_genIncidenceMatrix_isSignRestricted_iff`,
  `forall_sOrder_exists_genIncidenceMatrix_isSignRestricted_iff`,
  `nonempty_of_genIncidenceMatrix_isSignRestricted`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`), Section 2
(``):
* Lines 271--325, ``, and ``:
  `incidenceMatrix`, `not_isSignRestricted_incidenceMatrix`,
  `genIncidenceMatrix`, `isSignRestricted_genIncidenceMatrix_iff_of_sOrder`,
  `rowSum_genIncidenceMatrix`, `exIncDigraph`,
  `genIncidenceMatrix_exIncDigraph`,
  `exists_genIncidenceMatrix_isSignRestricted_iff`,
  `forall_sOrder_exists_genIncidenceMatrix_isSignRestricted_iff`,
  `nonempty_of_genIncidenceMatrix_isSignRestricted`.

## Formalization Notes

* None in Theorem 2.5 (``); note that having at least one arc is sharp
  for plain $M$ and $M(\emptyset)$ never being sign-restricted
  (`not_isSignRestricted_incidenceMatrix`, `nonempty_of_genIncidenceMatrix_isSignRestricted`),
  whereas the $M(S)$ characterization holds for all finite loopless digraphs
  (`exists_genIncidenceMatrix_isSignRestricted_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2101_04150

open Finset Matrix Digraph

/-! ### 5. Incidence matrices and generalized incidence matrices of directed graphs -/

section IncidenceMatrix
variable {V : Type*}

/-- The $m \times e$ vertex-arc incidence matrix of a digraph `D` under vertex numbering
`vOrder : Fin m ≃ V` and arc numbering `eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}`, placing
`+1` at the tail row and `-1` at the head row of each non-loop arc. -/
def incidenceMatrix (D : Digraph V) {m eCard : ℕ}
    (vOrder : Fin m ≃ V) (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) :
    Matrix (Fin m) (Fin eCard) ℤ :=
  Matrix.of fun i j ↦ (if i = vOrder.symm (eOrder j).1.1 then 1 else 0) -
    (if i = vOrder.symm (eOrder j).1.2 then 1 else 0)
theorem incidenceMatrix_def (D : Digraph V) {m eCard : ℕ}
    (vOrder : Fin m ≃ V) (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) :
    (incidenceMatrix D) vOrder eOrder = Matrix.of fun i j ↦
      (if i = vOrder.symm (eOrder j).1.1 then 1 else 0) -
        (if i = vOrder.symm (eOrder j).1.2 then 1 else 0) := rfl
@[simp, grind =] theorem incidenceMatrix_apply (D : Digraph V) {m eCard : ℕ}
    (vOrder : Fin m ≃ V) (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2})
    (i : Fin m) (j : Fin eCard) :
    (incidenceMatrix D) vOrder eOrder i j = (if i = vOrder.symm (eOrder j).1.1 then 1 else 0) -
      (if i = vOrder.symm (eOrder j).1.2 then 1 else 0) := rfl
@[simp, grind =] theorem colSum_incidenceMatrix (D : Digraph V) {m eCard : ℕ}
    (vOrder : Fin m ≃ V) (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) (j : Fin eCard) :
    ((incidenceMatrix D) vOrder eOrder).colSum j = 0 := by
  rw [Matrix.colSum_apply]
  simp only [incidenceMatrix_apply, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sub_self]

/-- For any loopless digraph `D` with at least one arc, no vertex and arc ordering makes the plain
incidence matrix sign-restricted, because its first column contains `-1`. -/
theorem not_isSignRestricted_incidenceMatrix {D : Digraph V}
    (hLoop : D.IsLoopless) (hEdge : ∃ u v, D.Adj u v) {m eCard : ℕ}
    (vOrder : Fin m ≃ V) (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) :
    ¬ (IsSignRestricted ((incidenceMatrix D) vOrder eOrder)) := by
  intro hSRM; obtain ⟨u, v, huv⟩ := hEdge
  have he : 0 < eCard := Fin.pos (eOrder.symm ⟨(u, v), huv⟩)
  let i₀ : Fin m := vOrder.symm (eOrder ⟨0, he⟩).1.2
  have hi_ne : i₀ ≠ vOrder.symm (eOrder ⟨0, he⟩).1.1 :=
    fun h ↦ hLoop.ne_of_adj (eOrder ⟨0, he⟩).2 (vOrder.symm.injective h).symm
  have hentry : (incidenceMatrix D) vOrder eOrder i₀ ⟨0, he⟩ = -1 := by
    simp [incidenceMatrix_apply, i₀, hi_ne]
  rcases hSRM.apply_first_col_eq_zero_or_one he i₀ with h0 | h1 <;> omega

/-- The $m \times (s + e)$ **generalized incidence matrix** $M(S)$ associated with `D` and
loop-vertex set `S : Set V`, placing distinct unit columns for `S` first (via `sOrder`) followed by
`D.incidenceMatrix vOrder eOrder`. -/
def genIncidenceMatrix (D : Digraph V) (S : Set V) {m sCard eCard : ℕ}
    (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S)
    (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) :
    Matrix (Fin m) (Fin (sCard + eCard)) ℤ :=
  Matrix.of fun i ↦ Fin.addCases
    (fun k ↦ if i = vOrder.symm (sOrder k).1 then 1 else 0)
    (fun j ↦ (incidenceMatrix D) vOrder eOrder i j)
theorem genIncidenceMatrix_def (D : Digraph V) (S : Set V) {m sCard eCard : ℕ}
    (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S)
    (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) :
    (genIncidenceMatrix D) S vOrder sOrder eOrder = Matrix.of fun i ↦ Fin.addCases
      (fun k ↦ if i = vOrder.symm (sOrder k).1 then 1 else 0)
      (fun j ↦ (incidenceMatrix D) vOrder eOrder i j) := rfl
@[simp, grind =] theorem genIncidenceMatrix_castAdd (D : Digraph V) (S : Set V)
    {m sCard eCard : ℕ} (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S)
    (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) (i : Fin m) (k : Fin sCard) :
    (genIncidenceMatrix D) S vOrder sOrder eOrder i (Fin.castAdd eCard k) =
      if i = vOrder.symm (sOrder k).1 then 1 else 0 := by simp [genIncidenceMatrix_def]
@[simp, grind =] theorem genIncidenceMatrix_natAdd (D : Digraph V) (S : Set V)
    {m sCard eCard : ℕ} (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S)
    (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) (i : Fin m) (j : Fin eCard) :
    (genIncidenceMatrix D) S vOrder sOrder eOrder i (Fin.natAdd sCard j) =
      (incidenceMatrix D) vOrder eOrder i j := by simp [genIncidenceMatrix_def]

private lemma sum_le_ite_eq {m : ℕ} (i p₀ : Fin m) :
    (∑ p : Fin m with p ≤ i, if p = p₀ then (1 : ℤ) else 0) = if p₀ ≤ i then 1 else 0 := by
  by_cases h : p₀ ≤ i
  · rw [sum_eq_single p₀ (fun p _ hp ↦ by simp [hp])
      (fun hp ↦ absurd (mem_filter.mpr ⟨mem_univ p₀, h⟩) hp)]
    simp [h]
  · simp only [h, ↓reduceIte]
    exact sum_eq_zero fun p hp ↦ by simp [show p ≠ p₀ from fun heq ↦ h (heq ▸ (mem_filter.mp hp).2)]
private lemma sum_loopCols_eq {S : Set V} {m sCard : ℕ}
    (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S) (i : Fin m) :
    (∑ k : Fin sCard, if i = vOrder.symm (sOrder k).1 then (1 : ℤ) else 0) =
      by classical exact if vOrder i ∈ S then 1 else 0 := by
  classical
  by_cases hmem : vOrder i ∈ S
  · simp only [hmem, ↓reduceIte]
    let k₀ : Fin sCard := sOrder.symm ⟨vOrder i, hmem⟩
    have hk₀ : (sOrder k₀).1 = vOrder i := congrArg Subtype.val (sOrder.apply_symm_apply _)
    rw [sum_eq_single k₀ (fun k _ hne ↦ ?_) (by simp)]
    · simp [hk₀]
    · simp [show i ≠ vOrder.symm (sOrder k).1 from fun heq ↦
        hne (sOrder.injective (Subtype.ext ((vOrder.eq_symm_apply.mp heq).symm.trans hk₀.symm)))]
  · simp only [hmem, ↓reduceIte]
    exact sum_eq_zero fun k _ ↦ by
      simp [show i ≠ vOrder.symm (sOrder k).1 from
        fun heq ↦ hmem ((vOrder.eq_symm_apply.mp heq) ▸ (sOrder k).2)]
private lemma partialRowSum_genIncidenceMatrix_castAdd_nonneg (D : Digraph V) (S : Set V)
    {m sCard eCard : ℕ} (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S)
    (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) (i : Fin m) (k : Fin sCard) :
    0 ≤ partialRowSum (genIncidenceMatrix D S vOrder sOrder eOrder) i (Fin.castAdd eCard k) := by
  rw [partialRowSum_apply, sum_filter, Fin.sum_univ_add]
  refine add_nonneg (sum_nonneg fun k' _ ↦ ?_) (sum_nonneg fun j' _ ↦ ?_)
  · simp only [genIncidenceMatrix_castAdd]; split_ifs <;> omega
  · simp [show ¬ Fin.natAdd sCard j' ≤ Fin.castAdd eCard k by
      simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd]; omega]
private lemma partialRowSum_genIncidenceMatrix_natAdd (D : Digraph V) (S : Set V)
    {m sCard eCard : ℕ} (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S)
    (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) (i : Fin m) (j : Fin eCard) :
    (partialRowSum ((genIncidenceMatrix D) S vOrder sOrder eOrder)) i (Fin.natAdd sCard j) =
      (by classical exact if vOrder i ∈ S then 1 else 0) +
        (partialRowSum ((incidenceMatrix D) vOrder eOrder)) i j := by
  rw [partialRowSum_apply, sum_filter, Fin.sum_univ_add]
  have hleft : (∑ x : Fin sCard,
        if Fin.castAdd eCard x ≤ Fin.natAdd sCard j then
          (genIncidenceMatrix D) S vOrder sOrder eOrder i (Fin.castAdd eCard x) else 0) =
      ∑ x : Fin sCard, if i = vOrder.symm (sOrder x).1 then (1 : ℤ) else 0 :=
    sum_congr rfl fun x _ ↦ by
      simp [show Fin.castAdd eCard x ≤ Fin.natAdd sCard j by
        simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega]
  have hright : (∑ x : Fin eCard,
        if Fin.natAdd sCard x ≤ Fin.natAdd sCard j then
          (genIncidenceMatrix D) S vOrder sOrder eOrder i (Fin.natAdd sCard x) else 0) =
      (partialRowSum ((incidenceMatrix D) vOrder eOrder)) i j := by
    rw [partialRowSum_apply, sum_filter]
    exact sum_congr rfl fun x _ ↦ by
      simp [show Fin.natAdd sCard x ≤ Fin.natAdd sCard j ↔ x ≤ j by
        simp only [Fin.le_def, Fin.val_natAdd]; omega]
  rw [hleft, sum_loopCols_eq, hright]

/-- Whether `D.genIncidenceMatrix S vOrder sOrder eOrder` is sign-restricted is independent of
which bijection `sOrder` orders the initial unit columns for `S`. -/
theorem isSignRestricted_genIncidenceMatrix_iff_of_sOrder (D : Digraph V) (S : Set V)
    {m sCard₁ sCard₂ eCard : ℕ} (vOrder : Fin m ≃ V)
    (sOrder₁ : Fin sCard₁ ≃ S) (sOrder₂ : Fin sCard₂ ≃ S)
    (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) :
    (IsSignRestricted ((genIncidenceMatrix D) S vOrder sOrder₁ eOrder)) ↔
      (IsSignRestricted ((genIncidenceMatrix D) S vOrder sOrder₂ eOrder)) := by
  suffices ∀ {s₁ s₂ : ℕ} (so₁ : Fin s₁ ≃ S) (so₂ : Fin s₂ ≃ S),
      (IsSignRestricted ((genIncidenceMatrix D) S vOrder so₁ eOrder)) →
      (IsSignRestricted ((genIncidenceMatrix D) S vOrder so₂ eOrder)) from
    ⟨this sOrder₁ sOrder₂, this sOrder₂ sOrder₁⟩
  intro s₁ s₂ so₁ so₂ h₁; rw [isSignRestricted_iff_partialSums] at h₁ ⊢
  refine ⟨fun i q ↦ Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) q,
    fun i q ↦ Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) q⟩
  · rw [partialColSum_apply]; simp only [genIncidenceMatrix_castAdd, sum_le_ite_eq]
    split_ifs <;> omega
  · rw [show (partialColSum ((genIncidenceMatrix D) S vOrder so₂ eOrder)) i (Fin.natAdd s₂ j) =
        (partialColSum ((genIncidenceMatrix D) S vOrder so₁ eOrder)) i (Fin.natAdd s₁ j) by
      simp [partialColSum_apply]]
    exact h₁.1 i (Fin.natAdd s₁ j)
  · exact partialRowSum_genIncidenceMatrix_castAdd_nonneg D S vOrder so₂ eOrder i k
  · rw [partialRowSum_genIncidenceMatrix_natAdd,
      ← partialRowSum_genIncidenceMatrix_natAdd D S vOrder so₁ eOrder i j]
    exact h₁.2 i (Fin.natAdd s₁ j)

private lemma sum_tail_eq_outDegree [Fintype V] (D : Digraph V) {m eCard : ℕ}
    (vOrder : Fin m ≃ V) (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) (i : Fin m) :
    (∑ j : Fin eCard, if i = vOrder.symm (eOrder j).1.1 then (1 : ℤ) else 0) =
      (D.outDegree (vOrder i) : ℤ) := by
  classical
  set v := vOrder i
  simp_rw [show ∀ j : Fin eCard, (i = vOrder.symm (eOrder j).1.1) ↔ (eOrder j).1.1 = v from
    fun _ ↦ vOrder.eq_symm_apply.trans eq_comm]
  rw [eOrder.sum_comp (fun e : {e : V × V // D.Adj e.1 e.2} ↦ if e.1.1 = v then (1 : ℤ) else 0),
    sum_boole]
  congr 1; rw [outDegree_eq_card_filter]
  exact card_bij (fun e _ ↦ e.1.2)
    (fun e he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.2⟩)
    (fun _ he₁ _ he₂ h ↦ Subtype.ext
      (Prod.ext ((mem_filter.mp he₁).2.trans (mem_filter.mp he₂).2.symm) h))
    fun w hw ↦ ⟨⟨(v, w), (mem_filter.mp hw).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

/-- Full row sum of `D.genIncidenceMatrix S vOrder sOrder eOrder` at row `i`, expressed via
membership `vOrder i ∈ S`, `D.outDegree (vOrder i)`, and `D.inDegree (vOrder i)`. -/
theorem rowSum_genIncidenceMatrix [Fintype V] (D : Digraph V) (S : Set V)
    {m sCard eCard : ℕ} (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S)
    (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}) (i : Fin m) :
    ((genIncidenceMatrix D) S vOrder sOrder eOrder).rowSum i =
      (by classical exact if vOrder i ∈ S then 1 else 0) +
        (D.outDegree (vOrder i) : ℤ) - (D.inDegree (vOrder i) : ℤ) := by
  classical
  rw [Matrix.rowSum_apply, Fin.sum_univ_add]
  simp only [genIncidenceMatrix_castAdd, genIncidenceMatrix_natAdd, incidenceMatrix_apply,
    sum_sub_distrib]
  let revArc : {e : V × V // D.Adj e.1 e.2} ≃ {e : V × V // D.reverse.Adj e.1 e.2} :=
    ⟨fun e ↦ ⟨e.1.swap, e.2⟩, fun e ↦ ⟨e.1.swap, e.2⟩,
      fun e ↦ Subtype.ext (Prod.swap_swap e.1), fun e ↦ Subtype.ext (Prod.swap_swap e.1)⟩
  have hin : (∑ j : Fin eCard, if i = vOrder.symm (eOrder j).1.2 then (1 : ℤ) else 0) =
      (D.inDegree (vOrder i) : ℤ) := by
    rw [← outDegree_reverse]; exact sum_tail_eq_outDegree D.reverse vOrder (eOrder.trans revArc) i
  rw [sum_loopCols_eq, sum_tail_eq_outDegree, hin, add_sub_assoc]

end IncidenceMatrix

/-! ### 6. Concrete 4-vertex benchmark generalized incidence matrix -/

section ExampleIncidenceMatrix

/-- Concrete 4-vertex benchmark digraph on `Fin 4` with arcs `(0, 1)`, `(1, 2)`, and `(1, 3)`. -/
def exIncDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)
/-- Loop-vertex subset `{2, 3}` (corresponding to `{v_3, v_4}`) for `exIncDigraph`. -/
def exIncLoopSet : Set (Fin 4) := {2, 3}
/-- Explicit ordering `(2, 3)` of `exIncLoopSet`. -/
def exIncSOrder : Fin 2 ≃ exIncLoopSet where
  toFun k := if k = 0 then ⟨2, by simp [exIncLoopSet]⟩ else ⟨3, by simp [exIncLoopSet]⟩
  invFun x := if x.1 = 2 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv := by rintro ⟨v, hv⟩; fin_cases v <;> (dsimp only at hv ⊢; simp [exIncLoopSet] at hv ⊢)
/-- Explicit arc ordering `((1, 2), (0, 1), (1, 3))` of `exIncDigraph`. -/
def exIncEOrder : Fin 3 ≃ {e : Fin 4 × Fin 4 // exIncDigraph.Adj e.1 e.2} where
  toFun
    | ⟨0, _⟩ => ⟨(1, 2), by simp [exIncDigraph]⟩
    | ⟨1, _⟩ => ⟨(0, 1), by simp [exIncDigraph]⟩
    | ⟨2, _⟩ => ⟨(1, 3), by simp [exIncDigraph]⟩
  invFun e := if e.1 = (1, 2) then 0 else if e.1 = (0, 1) then 1 else 2
  left_inv j := by fin_cases j <;> rfl
  right_inv := by
    rintro ⟨⟨u, v⟩, h⟩; fin_cases u <;> fin_cases v <;>
      (dsimp only at h ⊢; simp [exIncDigraph] at h ⊢)
/-- Explicit $4 \times 5$ sign-restricted generalized incidence matrix for `exIncDigraph`. -/
def exIncTargetMatrix : Matrix (Fin 4) (Fin 5) ℤ :=
  Matrix.of ![![0, 0, 0, 1, 0], ![0, 0, 1, -1, 1], ![1, 0, -1, 0, 0], ![0, 1, 0, 0, -1]]
/-- With natural vertex order, loop order `(2, 3)`, and arc order `((1, 2), (0, 1), (1, 3))`, the
generalized incidence matrix of `exIncDigraph` equals `exIncTargetMatrix` and is sign-restricted.
-/
theorem genIncidenceMatrix_exIncDigraph :
    (genIncidenceMatrix exIncDigraph) exIncLoopSet (Equiv.refl (Fin 4)) exIncSOrder exIncEOrder =
      exIncTargetMatrix ∧
    (IsSignRestricted ((genIncidenceMatrix exIncDigraph) exIncLoopSet
      (Equiv.refl (Fin 4)) exIncSOrder exIncEOrder)) := ⟨by decide, by decide⟩

end ExampleIncidenceMatrix

/-! ### 7. Acyclicity and degree-balance characterization of sign-restricted $M(S)$ -/

section IncidenceMatrixCharacterization

private lemma partialColSum_genIncidenceMatrix_of_topological {V : Type*} {D : Digraph V}
    (S : Set V) {m sCard eCard : ℕ} (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S)
    (eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2})
    (htopo : ∀ ⦃u w : V⦄, D.Adj u w → vOrder.symm u < vOrder.symm w)
    (i : Fin m) (q : Fin (sCard + eCard)) :
    0 ≤ (partialColSum ((genIncidenceMatrix D) S vOrder sOrder eOrder)) i q ∧
      (partialColSum ((genIncidenceMatrix D) S vOrder sOrder eOrder)) i q ≤ 1 := by
  refine Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) q
  · rw [partialColSum_apply]; simp only [genIncidenceMatrix_castAdd, sum_le_ite_eq]
    split_ifs <;> omega
  · rw [partialColSum_apply]
    simp only [genIncidenceMatrix_natAdd, incidenceMatrix_apply, sum_sub_distrib, sum_le_ite_eq]
    have hlt : vOrder.symm (eOrder j).1.1 < vOrder.symm (eOrder j).1.2 := htopo (eOrder j).2
    split_ifs with h1 _ h2' <;>
      [omega; omega; exact (h1 (le_of_lt (lt_of_lt_of_le hlt h2'))).elim; omega]
private lemma fin_le_last_of_step {q : ℕ} (f : Fin (q + 1) → ℕ)
    (hstep : ∀ r : Fin q, f r.castSucc < f r.succ) (t : Fin (q + 1)) :
    f t ≤ f (Fin.last q) := by
  induction q with
  | zero => rw [show t = Fin.last 0 from Fin.ext (by have := t.2; omega)]
  | succ q ih =>
    refine Fin.lastCases le_rfl (fun t' ↦ ?_) t
    have h1 := ih (fun x ↦ f x.castSucc)
      (fun r ↦ by rw [← Fin.succ_castSucc]; exact hstep r.castSucc) t'
    have h2 : f (Fin.last q).castSucc < f (Fin.last (q + 1)) := hstep (Fin.last q); omega
private lemma exists_source_path_ending_at {V : Type*} {H : Digraph V} {m : ℕ}
    (vOrder : Fin m ≃ V) (htopo : ∀ ⦃u w : V⦄, H.Adj u w → vOrder.symm u < vOrder.symm w) (y : V) :
    ∃ (p : ℕ) (u : Fin (p + 1) → V), Function.Injective u ∧ H.IsSource (u 0) ∧
      u (Fin.last p) = y ∧ ∀ r : Fin p, H.Adj (u r.castSucc) (u r.succ) := by
  suffices ∀ idx : ℕ, ∀ z : V, (vOrder.symm z).1 = idx →
      ∃ (p : ℕ) (u : Fin (p + 1) → V), Function.Injective u ∧ H.IsSource (u 0) ∧
        u (Fin.last p) = z ∧ ∀ r : Fin p, H.Adj (u r.castSucc) (u r.succ) from
    this (vOrder.symm y).1 y rfl
  intro idx; induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro z hz; classical
    by_cases hsrc : H.IsSource z
    · exact ⟨0, fun _ ↦ z,
        fun a b _ ↦ Fin.ext (by have := a.2; have := b.2; omega), hsrc, rfl, fun r ↦ r.elim0⟩
    · rw [isSource_iff] at hsrc; push Not at hsrc; obtain ⟨x, hxz⟩ := hsrc
      have hlt : (vOrder.symm x).1 < idx := hz ▸ Fin.lt_def.mp (htopo hxz)
      obtain ⟨q, u', hu'_inj, hu'_src, hu'_last, hu'_adj⟩ := ih (vOrder.symm x).1 hlt x rfl
      have hu'_ne_z : ∀ t : Fin (q + 1), u' t ≠ z := fun t htz ↦ by
        have hle := fin_le_last_of_step (fun s ↦ (vOrder.symm (u' s)).1)
          (fun r ↦ Fin.lt_def.mp (htopo (hu'_adj r))) t
        rw [hu'_last, htz, hz] at hle; omega
      refine ⟨q + 1, Fin.snoc u' z, ?_, ?_, by simp, ?_⟩
      · intro a b hab; refine Fin.lastCases (fun ha ↦ ?_) (fun a' ha ↦ ?_) a hab
        · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hb ↦ ?_) b ha
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hb; exact (hu'_ne_z b' hb.symm).elim
        · refine Fin.lastCases (fun hb ↦ ?_) (fun b' hb ↦ ?_) b ha
          · rw [Fin.snoc_castSucc, Fin.snoc_last] at hb; exact (hu'_ne_z a' hb).elim
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hb
            exact congrArg Fin.castSucc (hu'_inj hb)
      · have h0 : (0 : Fin (q + 2)) = (0 : Fin (q + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc]; exact hu'_src
      · intro r; refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hu'_last] using hxz
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hu'_adj r'
private lemma sum_ge_telescoping {p : ℕ} (g : Fin (p + 1) → ℤ) (a : Fin p) :
    (∑ r : Fin p with a ≤ r, (g r.castSucc - g r.succ)) = g a.castSucc - g (Fin.last p) := by
  induction p with
  | zero => exact a.elim0
  | succ p ih =>
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · have hset : univ.filter (fun r : Fin (p + 1) ↦ Fin.last p ≤ r) = {Fin.last p} := by
        ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.val_last,
          Fin.ext_iff]; have := r.2; omega
      rw [hset, sum_singleton, Fin.succ_last]
    · rw [sum_filter, Fin.sum_univ_castSucc]
      have hcongr : (∑ x : Fin p,
            if a'.castSucc ≤ x.castSucc then g x.castSucc.castSucc - g x.castSucc.succ else 0) =
          ∑ x : Fin p with a' ≤ x, (g x.castSucc.castSucc - g x.succ.castSucc) := by
        rw [sum_filter]
        exact sum_congr rfl fun _ _ ↦ by simp only [Fin.succ_castSucc, Fin.castSucc_le_castSucc_iff]
      rw [hcongr, ih (fun x ↦ g x.castSucc) a']
      simp only [Fin.le_last a'.castSucc, ↓reduceIte, Fin.succ_last]; ring
private lemma sum_rev_le_telescoping {p : ℕ} (g : Fin (p + 1) → ℤ) (t : Fin p) :
    (∑ s : Fin p with s ≤ t, (g s.rev.castSucc - g s.rev.succ)) =
      g t.rev.castSucc - g (Fin.last p) := by
  rw [← sum_ge_telescoping g t.rev]
  refine sum_bij (fun s _ ↦ s.rev)
    (fun s hs ↦ by simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact Fin.rev_le_rev.mpr hs)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun r hr ↦ ⟨r.rev, by
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hr, Fin.rev_rev r⟩) fun _ _ ↦ rfl
private lemma sum_rev_univ_telescoping {p : ℕ} (hp : 0 < p) (g : Fin (p + 1) → ℤ) :
    (∑ s : Fin p, (g s.rev.castSucc - g s.rev.succ)) = g 0 - g (Fin.last p) := by
  let tMax : Fin p := ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
  have huniv : univ.filter (fun s : Fin p ↦ s ≤ tMax) = univ := by
    ext s; simp only [mem_filter, mem_univ, true_and, iff_true, Fin.le_def, tMax]
    have := s.2; omega
  have hrev : tMax.rev.castSucc = 0 := by ext; simp [Fin.val_rev, tMax]; omega
  rw [← huniv, sum_rev_le_telescoping, hrev]
private def deletePathArcs {V : Type*} (H : Digraph V) {p : ℕ} (u : Fin (p + 1) → V) :
    Digraph V where
  Adj x y := H.Adj x y ∧ ∀ r : Fin p, ¬ (x = u r.castSucc ∧ y = u r.succ)

private lemma deletePathArcs_properties {V : Type*} [Fintype V] {H : Digraph V} {S : Set V}
    {p : ℕ} (hp_pos : 0 < p) {u : Fin (p + 1) → V} (hu_inj : Function.Injective u)
    (hu_src : H.IsSource (u 0)) {v : V} (hu_last : u (Fin.last p) = v)
    (hu_adj : ∀ r : Fin p, H.Adj (u r.castSucc) (u r.succ))
    (hv_out : H.outDegree v = 0) (hv_in : H.inDegree v = 1)
    (hDeg : ∀ w : V, (H.inDegree w : ℤ) - (H.outDegree w : ℤ) ≤ 1)
    (hMem : ∀ w : V, (H.inDegree w : ℤ) = (H.outDegree w : ℤ) + 1 → w ∈ S) :
    let H' := deletePathArcs H u
    H'.arcCount < H.arcCount ∧ H'.inDegree v = 0 ∧ H'.outDegree v = 0 ∧
      (∀ w : V, (H'.inDegree w : ℤ) - (H'.outDegree w : ℤ) ≤ 1) ∧
      ∀ w : V, (H'.inDegree w : ℤ) = (H'.outDegree w : ℤ) + 1 → w ∈ S := by
  classical
  set H' := deletePathArcs H u
  have hlt : H'.arcCount < H.arcCount := by
    rw [arcCount_def, arcCount_def]; let r₀ : Fin p := ⟨0, hp_pos⟩
    have hmem : (u r₀.castSucc, u r₀.succ) ∈ H.arcSet := hu_adj r₀
    exact Set.ncard_lt_ncard ⟨fun _ he ↦ he.1, fun hsub ↦ (hsub hmem).2 r₀ ⟨rfl, rfl⟩⟩
      (Set.toFinite _)
  have hout_drop : ∀ w, (∃ r : Fin p, w = u r.castSucc) → H.outDegree w = H'.outDegree w + 1 := by
    rintro _ ⟨r, rfl⟩; rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
    have herase : (univ.filter fun z ↦ H'.Adj (u r.castSucc) z) =
        (univ.filter fun z ↦ H.Adj (u r.castSucc) z).erase (u r.succ) := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, H', deletePathArcs]
      exact ⟨fun ⟨hz, hn⟩ ↦ ⟨fun h ↦ hn r ⟨rfl, h⟩, hz⟩, fun ⟨hne, hz⟩ ↦ ⟨hz, fun r' ⟨hr', hzr⟩ ↦
        hne (hzr.trans (congrArg (fun x : Fin p ↦ u x.succ)
          (Fin.castSucc_injective p (hu_inj hr'.symm))))⟩⟩
    rw [herase]
    exact (card_erase_add_one (mem_filter.mpr ⟨mem_univ (u r.succ), hu_adj r⟩)).symm
  have hout_same : ∀ w, (¬ ∃ r : Fin p, w = u r.castSucc) → H'.outDegree w = H.outDegree w := by
    intro w hn; rw [outDegree_eq_card_filter, outDegree_eq_card_filter]; congr 1; ext z
    simp only [mem_filter, mem_univ, true_and, H', deletePathArcs]
    exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun r ⟨hr, _⟩ ↦ hn ⟨r, hr⟩⟩⟩
  have hin_drop : ∀ w, (∃ r : Fin p, w = u r.succ) → H.inDegree w = H'.inDegree w + 1 := by
    rintro _ ⟨r, rfl⟩; rw [inDegree_eq_card_filter, inDegree_eq_card_filter]
    have herase : (univ.filter fun x ↦ H'.Adj x (u r.succ)) =
        (univ.filter fun x ↦ H.Adj x (u r.succ)).erase (u r.castSucc) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, H', deletePathArcs]
      exact ⟨fun ⟨hx, hn⟩ ↦ ⟨fun h ↦ hn r ⟨h, rfl⟩, hx⟩, fun ⟨hne, hx⟩ ↦ ⟨hx, fun r' ⟨hxr, hr'⟩ ↦
        hne (hxr.trans (congrArg (fun t : Fin p ↦ u t.castSucc)
          (Fin.succ_injective p (hu_inj hr'.symm))))⟩⟩
    rw [herase]
    exact (card_erase_add_one (mem_filter.mpr ⟨mem_univ (u r.castSucc), hu_adj r⟩)).symm
  have hin_same : ∀ w, (¬ ∃ r : Fin p, w = u r.succ) → H'.inDegree w = H.inDegree w := by
    intro w hn; rw [inDegree_eq_card_filter, inDegree_eq_card_filter]; congr 1; ext x
    simp only [mem_filter, mem_univ, true_and, H', deletePathArcs]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun r ⟨_, hr⟩ ↦ hn ⟨r, hr⟩⟩⟩
  have hv_H'_in : H'.inDegree v = 0 := by
    have hr_last : (⟨p - 1, Nat.sub_lt hp_pos zero_lt_one⟩ : Fin p).succ = Fin.last p :=
      Fin.ext (Nat.sub_add_cancel hp_pos)
    have hd := hin_drop v ⟨⟨p - 1, Nat.sub_lt hp_pos zero_lt_one⟩,
      ((congrArg u hr_last).trans hu_last).symm⟩
    omega
  have hv_H'_out : H'.outDegree v = 0 :=
    le_antisymm (hv_out ▸ outDegree_mono (D₁ := H') (D₂ := H) (fun _ _ h ↦ h.1) v) (Nat.zero_le _)
  have hcond : ∀ w : V, ((H'.inDegree w : ℤ) - (H'.outDegree w : ℤ) ≤ 1) ∧
      ((H'.inDegree w : ℤ) = (H'.outDegree w : ℤ) + 1 → w ∈ S) := fun w ↦ by
    by_cases hw_in : ∃ r : Fin p, w = u r.succ <;> by_cases hw_out : ∃ r : Fin p, w = u r.castSucc
    · have := hin_drop w hw_in; have := hout_drop w hw_out
      have := hDeg w; have hm := hMem w; exact ⟨by omega, fun _ ↦ hm (by omega)⟩
    · obtain ⟨r, rfl⟩ := hw_in
      have hr_last : r.succ = Fin.last p := by
        by_contra hne
        exact hw_out ⟨⟨r.succ.1, lt_of_le_of_ne (Nat.le_of_lt_succ r.succ.2)
          fun hv_eq ↦ hne (Fin.ext hv_eq)⟩, rfl⟩
      rw [hr_last, hu_last, hv_H'_in, hv_H'_out]; exact ⟨by omega, fun _ ↦ by omega⟩
    · obtain ⟨r, rfl⟩ := hw_out
      have hr_zero : r.castSucc = 0 := by
        by_contra hne
        have hpos : 0 < r.castSucc.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
        exact hw_in ⟨⟨r.castSucc.1 - 1, lt_of_lt_of_le (Nat.sub_lt hpos zero_lt_one)
          (Nat.le_of_lt_succ r.castSucc.2)⟩,
          congrArg u (Fin.ext (Nat.sub_add_cancel hpos)).symm⟩
      have hw_eq : u r.castSucc = u 0 := congrArg u hr_zero
      rw [hw_eq, hin_same (u 0) (hw_eq ▸ hw_in), isSource_iff_inDegree_eq_zero.mp hu_src]
      exact ⟨by omega, fun _ ↦ by omega⟩
    · rw [hin_same w hw_in, hout_same w hw_out]; exact ⟨hDeg w, hMem w⟩
  exact ⟨hlt, hv_H'_in, hv_H'_out, fun w ↦ (hcond w).1, fun w ↦ (hcond w).2⟩

private noncomputable def deletePathArcEquiv {V : Type*} {H : Digraph V} {p k' : ℕ}
    {u : Fin (p + 1) → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ r : Fin p, H.Adj (u r.castSucc) (u r.succ))
    (eOrder' : Fin k' ≃ {e : V × V // (deletePathArcs H u).Adj e.1 e.2}) :
    Fin (p + k') ≃ {e : V × V // H.Adj e.1 e.2} where
  toFun := Fin.addCases (fun t ↦ ⟨(u t.rev.castSucc, u t.rev.succ), hu_adj t.rev⟩)
    fun j' ↦ ⟨(eOrder' j').1, (eOrder' j').2.1⟩
  invFun e := by
    classical
    exact if h : ∃ r : Fin p, e.1 = (u r.castSucc, u r.succ)
      then Fin.castAdd k' (Classical.choose h).rev
      else Fin.natAdd p (eOrder'.symm ⟨e.1, ⟨e.2, fun r hr ↦ h ⟨r, Prod.ext hr.1 hr.2⟩⟩⟩)
  left_inv q := by
    classical
    refine Fin.addCases (fun t ↦ ?_) (fun j' ↦ ?_) q
    · have hex : ∃ r : Fin p, (u t.rev.castSucc, u t.rev.succ) = (u r.castSucc, u r.succ) :=
        ⟨t.rev, rfl⟩
      simp only [Fin.addCases_left, hex, ↓reduceDIte]
      have hch := congrArg Prod.fst (Classical.choose_spec hex)
      exact congrArg (Fin.castAdd k')
        ((Fin.rev_eq_iff.mpr (Fin.castSucc_injective p (hu_inj hch)).symm))
    · have hnot : ¬ ∃ r : Fin p, (eOrder' j').1 = (u r.castSucc, u r.succ) :=
        fun ⟨r, hr⟩ ↦ (eOrder' j').2.2 r ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩
      simp only [Fin.addCases_right, hnot, ↓reduceDIte]
      exact congrArg (Fin.natAdd p) (eOrder'.symm_apply_apply j')
  right_inv e := by
    classical
    by_cases hex : ∃ r : Fin p, e.1 = (u r.castSucc, u r.succ)
    · simp only [hex, ↓reduceDIte, Fin.addCases_left, Fin.rev_rev]
      exact Subtype.ext (Classical.choose_spec hex).symm
    · simp only [hex, ↓reduceDIte, Fin.addCases_right]
      apply Subtype.ext
      exact congrArg (fun z ↦ z.1)
        (eOrder'.apply_symm_apply ⟨e.1, ⟨e.2, fun r hr ↦ hex ⟨r, Prod.ext hr.1 hr.2⟩⟩⟩)

private lemma exists_eOrder_of_topological {V : Type*} [Fintype V] (S : Set V)
    {m sCard : ℕ} (vOrder : Fin m ≃ V) (sOrder : Fin sCard ≃ S) :
    ∀ (k : ℕ) (H : Digraph V), H.arcCount = k →
      (∀ ⦃u w : V⦄, H.Adj u w → vOrder.symm u < vOrder.symm w) →
      (∀ v : V, (H.inDegree v : ℤ) - (H.outDegree v : ℤ) ≤ 1) →
      (∀ v : V, (H.inDegree v : ℤ) = (H.outDegree v : ℤ) + 1 → v ∈ S) →
      ∃ eOrder : Fin k ≃ {e : V × V // H.Adj e.1 e.2},
        (IsSignRestricted ((genIncidenceMatrix H) S vOrder sOrder eOrder)) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hHcard htopo hDeg hMem; classical
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hbot : H = ⊥ := arcCount_eq_zero_iff.mp hHcard; subst hbot
      have hemp : IsEmpty {e : V × V // (⊥ : Digraph V).Adj e.1 e.2} := ⟨fun e ↦ e.2⟩
      let eOrder : Fin 0 ≃ {e : V × V // (⊥ : Digraph V).Adj e.1 e.2} := Equiv.equivOfIsEmpty _ _
      exact ⟨eOrder, (isSignRestricted_iff_partialSums _).mpr
        ⟨partialColSum_genIncidenceMatrix_of_topological S vOrder sOrder eOrder htopo,
          fun i q ↦ Fin.addCases
            (fun k' ↦ partialRowSum_genIncidenceMatrix_castAdd_nonneg _ S vOrder sOrder eOrder i k')
            (fun j ↦ j.elim0) q⟩⟩
    · obtain ⟨u₀, w₀, huw₀⟩ := arcCount_pos_iff.mp (hHcard ▸ hk_pos)
      let Act : Finset (Fin m) := univ.filter fun idx : Fin m ↦ ∃ u : V, H.Adj u (vOrder idx)
      have hAct_ne : Act.Nonempty :=
        ⟨vOrder.symm w₀, mem_filter.mpr ⟨mem_univ _, u₀, by simpa using huw₀⟩⟩
      let idxMax := Act.max' hAct_ne; let v := vOrder idxMax
      have hv_in_pos : 0 < H.inDegree v :=
        inDegree_pos_iff.mpr (mem_filter.mp (max'_mem Act hAct_ne)).2
      have hv_out_zero : H.outDegree v = 0 := outDegree_eq_zero_iff.mpr fun w hvw ↦ by
        have hw_mem : vOrder.symm w ∈ Act := mem_filter.mpr
          ⟨mem_univ (vOrder.symm w), v, by rw [vOrder.apply_symm_apply]; exact hvw⟩
        have hlt : idxMax < vOrder.symm w := by simpa [v] using htopo hvw
        exact not_lt_of_ge (le_max' Act (vOrder.symm w) hw_mem) hlt
      have hv_in_one : H.inDegree v = 1 := by have h1 := hDeg v; rw [hv_out_zero] at h1; omega
      have hv_memS : v ∈ S := hMem v (by rw [hv_in_one, hv_out_zero]; rfl)
      obtain ⟨p, u, hu_inj, hu_src, hu_last, hu_adj⟩ := exists_source_path_ending_at vOrder htopo v
      have hp_pos : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by
        subst hp0; have h0 : u 0 = v := hu_last
        rw [h0, isSource_iff_inDegree_eq_zero, hv_in_one] at hu_src; exact one_ne_zero hu_src
      let H' := deletePathArcs H u
      obtain ⟨hH'_lt_arc, hv_H'_in, hv_H'_out, hH'_deg, hH'_mem⟩ :=
        deletePathArcs_properties hp_pos hu_inj hu_src hu_last hu_adj hv_out_zero hv_in_one
          hDeg hMem
      obtain ⟨eOrder', hSRM'⟩ := ih H'.arcCount (hHcard ▸ hH'_lt_arc) H' rfl
        (fun _ _ h ↦ htopo h.1) hH'_deg hH'_mem
      let k' := H'.arcCount
      let combEquiv : Fin (p + k') ≃ {e : V × V // H.Adj e.1 e.2} :=
        deletePathArcEquiv hu_inj hu_adj eOrder'
      have hcombL : ∀ s : Fin p,
          (combEquiv (Fin.castAdd k' s)).1 = (u s.rev.castSucc, u s.rev.succ) := fun s ↦ by
        dsimp only [combEquiv, deletePathArcEquiv, Equiv.coe_fn_mk]; rw [Fin.addCases_left]
      have hcombR : ∀ x : Fin k', (combEquiv (Fin.natAdd p x)).1 = (eOrder' x).1 := fun x ↦ by
        dsimp only [combEquiv, deletePathArcEquiv, Equiv.coe_fn_mk]; rw [Fin.addCases_right]
      have hk_eq : p + k' = k := by
        have hc1 : Fintype.card {e : V × V // H.Adj e.1 e.2} = p + k' := by
          simpa using Fintype.card_congr combEquiv.symm
        have hc2 : Fintype.card {e : V × V // H.Adj e.1 e.2} = k := by
          rw [← hHcard, arcCount_eq_card_filter]; exact Fintype.card_subtype _
        omega
      refine ⟨(finCongr hk_eq).symm.trans combEquiv, ?_⟩
      suffices (IsSignRestricted ((genIncidenceMatrix H) S vOrder sOrder combEquiv)) by
        cases hk_eq; exact this
      refine (isSignRestricted_iff_partialSums _).mpr
        ⟨partialColSum_genIncidenceMatrix_of_topological S vOrder sOrder combEquiv htopo,
          fun i q ↦ Fin.addCases
            (fun k_s ↦ partialRowSum_genIncidenceMatrix_castAdd_nonneg H S vOrder sOrder
              combEquiv i k_s) (fun j ↦ ?_) q⟩
      rw [partialRowSum_genIncidenceMatrix_natAdd]
      let g : Fin (p + 1) → ℤ := fun t ↦ if i = vOrder.symm (u t) then 1 else 0
      have hg_last : g (Fin.last p) = if vOrder i = v then 1 else 0 := by
        dsimp only [g]; rw [hu_last]; simp only [vOrder.eq_symm_apply]
      refine Fin.addCases (fun t ↦ ?_) (fun j' ↦ ?_) j
      · have hinc : (partialRowSum ((incidenceMatrix H) vOrder combEquiv)) i (Fin.castAdd k' t) =
            ∑ s : Fin p with s ≤ t, (g s.rev.castSucc - g s.rev.succ) := by
          rw [partialRowSum_apply, sum_filter, Fin.sum_univ_add]
          have hr0 : (∑ x : Fin k',
                if Fin.natAdd p x ≤ Fin.castAdd k' t then
                  (incidenceMatrix H) vOrder combEquiv i (Fin.natAdd p x) else 0) = 0 :=
            sum_eq_zero fun x _ ↦ by
              simp [show ¬ Fin.natAdd p x ≤ Fin.castAdd k' t by
                simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd]; omega]
          rw [hr0, add_zero, sum_filter]
          refine sum_congr rfl fun s _ ↦ ?_
          have hle : Fin.castAdd k' s ≤ Fin.castAdd k' t ↔ s ≤ t := by
            simp only [Fin.le_def, Fin.val_castAdd]
          by_cases hs : s ≤ t
          · have hs' := hle.mpr hs
            simp only [hs', hs, ↓reduceIte, incidenceMatrix_apply, hcombL]; rfl
          · have hs' := hle.not.mpr hs; simp only [hs', hs, ↓reduceIte]
        rw [hinc, sum_rev_le_telescoping, hg_last]
        have hg_nn : 0 ≤ g t.rev.castSucc := by dsimp only [g]; split_ifs <;> omega
        by_cases hiv : vOrder i = v <;> simp only [hiv, hv_memS, ↓reduceIte] <;>
          (try split_ifs) <;> omega
      · have hinc : (partialRowSum ((incidenceMatrix H) vOrder combEquiv)) i (Fin.natAdd p j') =
            (g 0 - g (Fin.last p)) + partialRowSum (incidenceMatrix H' vOrder eOrder') i j' := by
          rw [partialRowSum_apply, sum_filter, Fin.sum_univ_add]
          have hl : (∑ s : Fin p,
                if Fin.castAdd k' s ≤ Fin.natAdd p j' then
                  (incidenceMatrix H) vOrder combEquiv i (Fin.castAdd k' s) else 0) =
              ∑ s : Fin p, (g s.rev.castSucc - g s.rev.succ) :=
            sum_congr rfl fun s _ ↦ by
              have hle : Fin.castAdd k' s ≤ Fin.natAdd p j' := by
                simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              simp only [hle, ↓reduceIte, incidenceMatrix_apply, hcombL]; rfl
          have hr : (∑ x : Fin k',
                if Fin.natAdd p x ≤ Fin.natAdd p j' then
                  (incidenceMatrix H) vOrder combEquiv i (Fin.natAdd p x) else 0) =
              (partialRowSum ((incidenceMatrix H') vOrder eOrder')) i j' := by
            rw [partialRowSum_apply, sum_filter]
            refine sum_congr rfl fun x _ ↦ ?_
            have hle : Fin.natAdd p x ≤ Fin.natAdd p j' ↔ x ≤ j' := by
              simp only [Fin.le_def, Fin.val_natAdd]; omega
            by_cases hx : x ≤ j'
            · have hx' := hle.mpr hx
              simp only [hx', hx, ↓reduceIte, incidenceMatrix_apply, hcombR]
            · have hx' := hle.not.mpr hx
              simp only [hx', hx, ↓reduceIte]
          rw [hl, sum_rev_univ_telescoping hp_pos, hr]
        rw [hinc, hg_last]
        have hg0_nn : 0 ≤ g 0 := by dsimp only [g]; split_ifs <;> omega
        by_cases hiv : vOrder i = v
        · have hp0 : (partialRowSum ((incidenceMatrix H') vOrder eOrder')) i j' = 0 := by
            rw [partialRowSum_apply]
            refine sum_eq_zero fun x _ ↦ ?_
            have hno : i ≠ vOrder.symm (eOrder' x).1.1 := fun heq ↦
              outDegree_eq_zero_iff.mp hv_H'_out _
                (((vOrder.eq_symm_apply.mp heq).symm.trans hiv) ▸ (eOrder' x).2)
            have hni : i ≠ vOrder.symm (eOrder' x).1.2 := fun heq ↦
              inDegree_eq_zero_iff.mp hv_H'_in _
                (((vOrder.eq_symm_apply.mp heq).symm.trans hiv) ▸ (eOrder' x).2)
            simp [incidenceMatrix_apply, hno, hni]
          simp only [hiv, hv_memS, ↓reduceIte, hp0]; omega
        · have hprev := hSRM'.partialRowSum_nonneg i (Fin.natAdd sCard j')
          rw [partialRowSum_genIncidenceMatrix_natAdd] at hprev
          simp only [hiv, ↓reduceIte] at hprev ⊢; omega

/-- **Sign-restricted generalized incidence matrix characterization** (fixed loop order `sOrder`):
on a finite loopless digraph `D` and `S : Set V`, `vOrder` and `eOrder` exist making
`D.genIncidenceMatrix S vOrder sOrder eOrder` sign-restricted if and only if `D` is acyclic,
`(D.inDegree v : ℤ) - (D.outDegree v : ℤ) ≤ 1` for every vertex `v`, and every vertex with
`D.inDegree v = D.outDegree v + 1` belongs to `S`. -/
theorem forall_sOrder_exists_genIncidenceMatrix_isSignRestricted_iff {V : Type*} [Fintype V]
    {D : Digraph V} (hLoop : D.IsLoopless) (S : Set V) {sCard : ℕ} (sOrder : Fin sCard ≃ S) :
    (∃ (vOrder : Fin (Fintype.card V) ≃ V)
        (eOrder : Fin D.arcCount ≃ {e : V × V // D.Adj e.1 e.2}),
        (IsSignRestricted ((genIncidenceMatrix D) S vOrder sOrder eOrder))) ↔
      D.IsAcyclic ∧
        (∀ v : V, (D.inDegree v : ℤ) - (D.outDegree v : ℤ) ≤ 1) ∧
        ∀ v : V, (D.inDegree v : ℤ) = (D.outDegree v : ℤ) + 1 → v ∈ S := by
  refine ⟨?_, fun ⟨hAcyc, hDeg, hMem⟩ ↦ ?_⟩
  · rintro ⟨vOrder, eOrder, hSRM⟩
    have htopo : ∀ ⦃u w : V⦄, D.Adj u w → vOrder.symm u < vOrder.symm w := fun u w huw ↦ by
      rcases lt_or_gt_of_ne (vOrder.symm.injective.ne (hLoop.ne_of_adj huw)) with hlt | hgt
      · exact hlt
      · let j := eOrder.symm ⟨(u, w), huw⟩
        have hj_eq : (eOrder j).1 = (u, w) :=
          congrArg Subtype.val (eOrder.apply_symm_apply ⟨(u, w), huw⟩)
        have hpcs : (partialColSum ((genIncidenceMatrix D) S vOrder sOrder eOrder))
            (vOrder.symm w) (Fin.natAdd sCard j) = -1 := by
          rw [partialColSum_apply]
          simp only [genIncidenceMatrix_natAdd, incidenceMatrix_apply, hj_eq, sum_sub_distrib,
            sum_le_ite_eq, not_le_of_gt hgt, le_rfl, ↓reduceIte]; norm_num
        have hnn := hSRM.partialColSum_nonneg (vOrder.symm w) (Fin.natAdd sCard j); omega
    refine ⟨isAcyclic_iff_exists_equiv_fin.mpr ⟨vOrder.symm, htopo⟩, fun v ↦ ?_, fun v hv_eq ↦ ?_⟩
    · classical
      have hrow := hSRM.rowSum_nonneg (vOrder.symm v)
      rw [rowSum_genIncidenceMatrix, vOrder.apply_symm_apply] at hrow; split_ifs at hrow <;> omega
    · classical
      have hrow := hSRM.rowSum_nonneg (vOrder.symm v)
      rw [rowSum_genIncidenceMatrix, vOrder.apply_symm_apply] at hrow
      by_contra hnS; simp only [hnS, ↓reduceIte] at hrow; omega
  · obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hAcyc
    obtain ⟨eOrder, hSRM⟩ := exists_eOrder_of_topological S σ.symm sOrder D.arcCount D rfl
      (fun u w huw ↦ by simpa using hσ huw) hDeg hMem
    exact ⟨σ.symm, eOrder, hSRM⟩

/-- **Sign-restricted generalized incidence matrix characterization**: for any finite loopless
digraph `D` and `S : Set V`, there exist orderings `vOrder`, `sOrder`, and `eOrder` making
`D.genIncidenceMatrix S vOrder sOrder eOrder` sign-restricted if and only if:
(i) `D` is acyclic, and
(ii) `(D.inDegree v : ℤ) - (D.outDegree v : ℤ) ≤ 1` for every vertex `v`, with `v ∈ S` whenever
`(D.inDegree v : ℤ) = (D.outDegree v : ℤ) + 1`. -/
theorem exists_genIncidenceMatrix_isSignRestricted_iff {V : Type*} [Fintype V] {D : Digraph V}
    (hLoop : D.IsLoopless) (S : Set V) :
    (∃ (vOrder : Fin (Fintype.card V) ≃ V) (sOrder : Fin S.ncard ≃ S)
        (eOrder : Fin D.arcCount ≃ {e : V × V // D.Adj e.1 e.2}),
        (IsSignRestricted ((genIncidenceMatrix D) S vOrder sOrder eOrder))) ↔
      D.IsAcyclic ∧
        (∀ v : V, (D.inDegree v : ℤ) - (D.outDegree v : ℤ) ≤ 1) ∧
        ∀ v : V, (D.inDegree v : ℤ) = (D.outDegree v : ℤ) + 1 → v ∈ S := by
  classical
  have hcard : Fintype.card S = S.ncard := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let sOrder₀ : Fin S.ncard ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  rw [← forall_sOrder_exists_genIncidenceMatrix_isSignRestricted_iff hLoop S sOrder₀]
  exact ⟨fun ⟨vOrder, sOrder, eOrder, h⟩ ↦ ⟨vOrder, eOrder,
      (isSignRestricted_genIncidenceMatrix_iff_of_sOrder D S vOrder sOrder sOrder₀ eOrder).mp h⟩,
    fun ⟨vOrder, eOrder, h⟩ ↦ ⟨vOrder, sOrder₀, eOrder, h⟩⟩

/-- When a loopless digraph `D` has at least one arc, any subset `S : Set V` admitting a
sign-restricted generalized incidence matrix `M(S)` must be nonempty. -/
theorem nonempty_of_genIncidenceMatrix_isSignRestricted {V : Type*} {D : Digraph V}
    (hLoop : D.IsLoopless) (hEdge : ∃ u v, D.Adj u v) {S : Set V} {m sCard eCard : ℕ}
    {vOrder : Fin m ≃ V} {sOrder : Fin sCard ≃ S}
    {eOrder : Fin eCard ≃ {e : V × V // D.Adj e.1 e.2}}
    (hSRM : (IsSignRestricted ((genIncidenceMatrix D) S vOrder sOrder eOrder))) :
    S.Nonempty := by
  classical
  obtain ⟨u, v, huv⟩ := hEdge
  have he : 0 < eCard := Fin.pos (eOrder.symm ⟨(u, v), huv⟩)
  let j₀ : Fin eCard := ⟨0, he⟩; let i₀ : Fin m := vOrder.symm (eOrder j₀).1.2
  have hi_ne : i₀ ≠ vOrder.symm (eOrder j₀).1.1 :=
    fun h ↦ hLoop.ne_of_adj (eOrder j₀).2 (vOrder.symm.injective h).symm
  have hset : univ.filter (fun q : Fin eCard ↦ q ≤ j₀) = {j₀} := by
    ext q; simp [j₀, Fin.le_def, Fin.ext_iff]
  have hprs : (partialRowSum ((incidenceMatrix D) vOrder eOrder)) i₀ j₀ = -1 := by
    rw [partialRowSum_apply, hset, sum_singleton]
    simp [incidenceMatrix_apply, i₀, j₀, hi_ne]
  have hnn := hSRM.partialRowSum_nonneg i₀ (Fin.natAdd sCard j₀)
  rw [partialRowSum_genIncidenceMatrix_natAdd, hprs] at hnn
  by_cases hmem : vOrder i₀ ∈ S
  · exact ⟨vOrder i₀, hmem⟩
  · simp only [hmem, ↓reduceIte] at hnn; omega

end IncidenceMatrixCharacterization


end Papers.arxiv_2101_04150
