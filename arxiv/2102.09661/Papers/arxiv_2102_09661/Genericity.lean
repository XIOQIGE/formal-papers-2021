module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09661.Defs
public import Papers.arxiv_2102_09661.CayleySurjectivity
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Topological and Algebraic Genericity on Orthogonal/Stiefel Factor Manifolds

This module formalizes the "generic matrices `(A, B, C)`" framework used throughout
`arXiv:2102.09661` (`draft.tex`, Section `\ref{sec:statement}`, Lemmas `\ref{lemma:count}`,
`\ref{lemma:lemma_proof}`, `\ref{lemma:unique2nd}`, `\ref{lemma:full_rank}`, and
`\ref{lemma:solve3d}`):

1. `IsGenericOnSpace`, `FactorTriple`, `StiefelFactorSet`, `IsGenericOnStiefel`: open-dense
   loci closed under finite intersection and inhabited whenever `r ≤ n`.
2. `isOpen_dense_mvPolynomial_eval_ne_zero`, `isGenericOnSpace_mvPolynomial_eval_ne_zero`:
   open-dense polynomial nonvanishing on Euclidean spaces via
   `MvPolynomial.zariskiClosure_pi_eq_univ`.
3. `FactorVar`, `evalFactorPoly`, `varA`, `varB`, `varC`, `truncCols`, `colFlip0`: multivariate
   polynomials in `(A, B, C)` and Stiefel column maps.
4. `isOpen_dense_evalFactorPoly_specialOrthogonal`,
   `isGenericOnStiefel_evalFactorPoly_ne_zero_of_lt`, `isGenericOnStiefel_evalFactorPoly_ne_zero`,
   `isGenericOnStiefel_evalFactorPoly_ne_zero_of_flip`: denominator clearing on three-factor Cayley
   lifts nonvanishing witnesses on `SO(n)` (`r < n`) and on all four `(det A, det B) ∈ {±1}²`
   components (`r = n`) to open-dense genericity on `StiefelFactorSet n r`.
5. `mulVec_injective_iff_exists_submatrix_det_ne_zero`: full-column-rank witness equivalence for
   constructing `r × r` minor polynomials.
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix Topology

/-! ### 1. Generic properties on Euclidean and Stiefel parameter spaces -/

section GenericPredicates

/-- Ambient triple `(A, B, C)` of `n × r` real factor matrices. -/
abbrev FactorTriple (n r : ℕ) : Type :=
  Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ

/-- Subset of `FactorTriple n r` satisfying Assumption `\ref{ass:ON}` (`AssumpON A B`). -/
def StiefelFactorSet (n r : ℕ) : Set (FactorTriple n r) :=
  {x | AssumpON x.1 x.2.1}

/-- Definitional unfolding of `StiefelFactorSet`. -/
theorem stiefelFactorSet_def (n r : ℕ) :
    StiefelFactorSet n r = {x : FactorTriple n r | AssumpON x.1 x.2.1} := by rfl

@[simp, grind =] theorem mem_stiefelFactorSet_iff {n r : ℕ} {x : FactorTriple n r} :
    x ∈ StiefelFactorSet n r ↔ AssumpON x.1 x.2.1 := Iff.rfl

/-- A predicate holds generically on a topological space if it holds on an open dense subset. -/
def IsGenericOnSpace {α : Type*} [TopologicalSpace α] (P : α → Prop) : Prop :=
  ∃ U : Set α, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, P x

/-- A predicate holds generically on `StiefelFactorSet n r` if it holds on an open dense subset in
the subspace topology. -/
def IsGenericOnStiefel (n r : ℕ) (P : FactorTriple n r → Prop) : Prop :=
  IsGenericOnSpace (α := StiefelFactorSet n r) (fun x ↦ P x.1)

theorem isGenericOnSpace_of_open_dense {α : Type*} [TopologicalSpace α] {U : Set α}
    (ho : IsOpen U) (hd : Dense U) : IsGenericOnSpace (fun x ↦ x ∈ U) :=
  ⟨U, ho, hd, fun _ hx ↦ hx⟩

theorem IsGenericOnSpace.mono {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsGenericOnSpace P) (hPQ : ∀ x, P x → Q x) : IsGenericOnSpace Q := by
  obtain ⟨U, ho, hd, hU⟩ := hP
  exact ⟨U, ho, hd, fun x hx ↦ hPQ x (hU x hx)⟩

theorem IsGenericOnSpace.and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsGenericOnSpace P) (hQ : IsGenericOnSpace Q) :
    IsGenericOnSpace (fun x ↦ P x ∧ Q x) := by
  obtain ⟨U, hUo, hUd, hUP⟩ := hP
  obtain ⟨V, hVo, hVd, hVQ⟩ := hQ
  exact ⟨U ∩ V, hUo.inter hVo, hUd.inter_of_isOpen_left hVd hUo,
    fun x hx ↦ ⟨hUP x hx.1, hVQ x hx.2⟩⟩

theorem IsGenericOnSpace.iInter_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {P : ι → α → Prop} (hP : ∀ i ∈ s, IsGenericOnSpace (P i)) :
    IsGenericOnSpace (fun x ↦ ∀ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ _ hi ↦ by simp at hi⟩
  | @insert a t ha ih =>
    have haP : IsGenericOnSpace (P a) := hP a (Finset.mem_insert_self a t)
    have htP : IsGenericOnSpace (fun x ↦ ∀ i ∈ t, P i x) :=
      ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    refine (haP.and htP).mono fun x ⟨h1, h2⟩ i hi ↦ ?_
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact h1
    · exact h2 i hit

theorem IsGenericOnStiefel.mono {n r : ℕ} {P Q : FactorTriple n r → Prop}
    (hP : IsGenericOnStiefel n r P) (hPQ : ∀ x, AssumpON x.1 x.2.1 → P x → Q x) :
    IsGenericOnStiefel n r Q := by
  obtain ⟨U, ho, hd, hU⟩ := hP
  exact ⟨U, ho, hd, fun x hx ↦ hPQ x.1 x.2 (hU x hx)⟩

theorem IsGenericOnStiefel.and {n r : ℕ} {P Q : FactorTriple n r → Prop}
    (hP : IsGenericOnStiefel n r P) (hQ : IsGenericOnStiefel n r Q) :
    IsGenericOnStiefel n r (fun x ↦ P x ∧ Q x) :=
  IsGenericOnSpace.and hP hQ

theorem IsGenericOnStiefel.iInter_finset {n r : ℕ} {ι : Type*} (s : Finset ι)
    {P : ι → FactorTriple n r → Prop} (hP : ∀ i ∈ s, IsGenericOnStiefel n r (P i)) :
    IsGenericOnStiefel n r (fun x ↦ ∀ i ∈ s, P i x) :=
  IsGenericOnSpace.iInter_finset s hP

/-- When `r ≤ n`, the Stiefel factor manifold `StiefelFactorSet n r` is nonempty. -/
theorem nonempty_stiefelFactorSet_of_le {n r : ℕ} (hr : r ≤ n) :
    Nonempty (StiefelFactorSet n r) := by
  let E : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0
  have hE : E.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [E, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨k.1, k.2.trans_le hr⟩]
    · by_cases hkl : k = l
      · subst hkl; simp
      · have hne : (k.1 : ℕ) ≠ l.1 := fun h ↦ hkl (Fin.ext h)
        simp [hkl, hne]
    · intro i _ hi
      have hne : i.1 ≠ k.1 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact ⟨⟨(E, E, 0), assumpON_iff.mpr ⟨hE, hE⟩⟩⟩

/-- Any generic property on `StiefelFactorSet n r` (`r ≤ n`) is inhabited. -/
theorem IsGenericOnStiefel.exists {n r : ℕ} (hr : r ≤ n) {P : FactorTriple n r → Prop}
    (hP : IsGenericOnStiefel n r P) :
    ∃ x : FactorTriple n r, AssumpON x.1 x.2.1 ∧ P x := by
  have : Nonempty (StiefelFactorSet n r) := nonempty_stiefelFactorSet_of_le hr
  obtain ⟨_, _, hd, hU⟩ := hP
  obtain ⟨x, hx⟩ := hd.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  exact ⟨x.1, x.2, hU x hx.2⟩

end GenericPredicates

/-! ### 2. Open-dense polynomial nonvanishing on Euclidean space -/

section EuclideanZariski

/-- On any finite-dimensional Euclidean space `ι → ℝ`, if a polynomial `p : MvPolynomial ι ℝ` is
nonzero at some point `x₀`, then `{x | MvPolynomial.eval x p ≠ 0}` is open and dense. -/
theorem isOpen_dense_mvPolynomial_eval_ne_zero {ι : Type*}
    {p : MvPolynomial ι ℝ} (hne : ∃ x₀ : ι → ℝ, MvPolynomial.eval x₀ p ≠ 0) :
    IsOpen {x : ι → ℝ | MvPolynomial.eval x p ≠ 0} ∧
      Dense {x : ι → ℝ | MvPolynomial.eval x p ≠ 0} := by
  classical
  have hcont : Continuous fun x : ι → ℝ ↦ MvPolynomial.eval x p :=
    MvPolynomial.continuous_eval (p := p)
  have ho : IsOpen {x : ι → ℝ | MvPolynomial.eval x p ≠ 0} :=
    (isOpen_compl_singleton (x := (0 : ℝ))).preimage hcont
  refine ⟨ho, ?_⟩
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨x₁, hx₁⟩ := hUne
  have hUmem : U ∈ 𝓝 x₁ := hUo.mem_nhds hx₁
  rw [nhds_pi, Filter.mem_pi] at hUmem
  obtain ⟨I, _, t, ht, hsub⟩ := hUmem
  let s : ι → Set ℝ := fun i ↦ if i ∈ I then t i else Set.univ
  have hsinf : ∀ i : ι, (s i).Infinite := by
    intro i
    by_cases hi : i ∈ I
    · simp only [s, hi, ↓reduceIte]
      obtain ⟨δ, hδ, hsub'⟩ := Metric.mem_nhds_iff.mp (ht i)
      refine (Set.Ioo_infinite (by linarith : x₁ i - δ < x₁ i + δ)).mono fun y hy ↦ hsub' ?_
      simpa [Real.dist_eq, abs_lt] using ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · simp only [s, hi, ↓reduceIte]
      exact Set.infinite_univ
  have hpi : Set.univ.pi s ⊆ U := by
    refine Set.Subset.trans ?_ hsub
    intro x hx i hi
    simpa [s, hi] using hx i (Set.mem_univ i)
  by_contra hinter
  have hvan : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x p = 0 := by
    intro x hx
    by_contra hnz
    exact hinter ⟨x, ⟨hpi hx, hnz⟩⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hmem : x₀ ∈ MvPolynomial.zariskiClosure ℝ (Set.univ.pi s) := by
    rw [MvPolynomial.zariskiClosure_pi_eq_univ hsinf]
    exact Set.mem_univ x₀
  rw [MvPolynomial.mem_zariskiClosure_iff] at hmem
  have hz : MvPolynomial.aeval x₀ p = 0 := hmem p fun y hy ↦ by
    simpa [MvPolynomial.aeval_eq_eval₂Hom] using hvan y hy
  exact hx₀ (by simpa [MvPolynomial.aeval_eq_eval₂Hom] using hz)

theorem isGenericOnSpace_mvPolynomial_eval_ne_zero {ι : Type*}
    {p : MvPolynomial ι ℝ} (hne : ∃ x₀ : ι → ℝ, MvPolynomial.eval x₀ p ≠ 0) :
    IsGenericOnSpace (fun x : ι → ℝ ↦ MvPolynomial.eval x p ≠ 0) :=
  let h := isOpen_dense_mvPolynomial_eval_ne_zero hne
  ⟨_, h.1, h.2, fun _ hx ↦ hx⟩

end EuclideanZariski

/-! ### 3. Polynomial coordinates on `FactorTriple` and column maps -/

section FactorPolynomials

/-- Variable index type for entries of `(A, B, C) : FactorTriple n r`. -/
abbrev FactorVar (n r : ℕ) : Type := Fin 3 × Fin n × Fin r

/-- Coordinate flattening `(A, B, C) ↦ (FactorVar n r → ℝ)`. -/
def factorToCoords {n r : ℕ} (x : FactorTriple n r) : FactorVar n r → ℝ
  | (0, i, j) => x.1 i j
  | (1, i, j) => x.2.1 i j
  | (2, i, j) => x.2.2 i j

@[simp, grind =] theorem factorToCoords_zero {n r : ℕ} (x : FactorTriple n r)
    (i : Fin n) (j : Fin r) : factorToCoords x (0, i, j) = x.1 i j := by rfl

@[simp, grind =] theorem factorToCoords_one {n r : ℕ} (x : FactorTriple n r)
    (i : Fin n) (j : Fin r) : factorToCoords x (1, i, j) = x.2.1 i j := by rfl

@[simp, grind =] theorem factorToCoords_two {n r : ℕ} (x : FactorTriple n r)
    (i : Fin n) (j : Fin r) : factorToCoords x (2, i, j) = x.2.2 i j := by rfl

theorem continuous_factorToCoords {n r : ℕ} :
    Continuous (factorToCoords (n := n) (r := r)) := by
  refine continuous_pi fun v ↦ ?_
  rcases v with ⟨k, i, j⟩
  fin_cases k
  · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  · exact (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst.comp continuous_snd))
  · exact (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_snd.comp continuous_snd))

/-- Evaluation of a polynomial `p : MvPolynomial (FactorVar n r) ℝ` on `x : FactorTriple n r`. -/
noncomputable def evalFactorPoly {n r : ℕ} (p : MvPolynomial (FactorVar n r) ℝ)
    (x : FactorTriple n r) : ℝ :=
  MvPolynomial.eval (factorToCoords x) p

theorem evalFactorPoly_def {n r : ℕ} (p : MvPolynomial (FactorVar n r) ℝ)
    (x : FactorTriple n r) :
    evalFactorPoly p x = MvPolynomial.eval (factorToCoords x) p := by rfl

/-- Coordinate polynomial for entry `A i j` in `MvPolynomial (FactorVar n r) ℝ`. -/
noncomputable def varA {n r : ℕ} (i : Fin n) (j : Fin r) : MvPolynomial (FactorVar n r) ℝ :=
  MvPolynomial.X (0, i, j)

/-- Coordinate polynomial for entry `B i j` in `MvPolynomial (FactorVar n r) ℝ`. -/
noncomputable def varB {n r : ℕ} (i : Fin n) (j : Fin r) : MvPolynomial (FactorVar n r) ℝ :=
  MvPolynomial.X (1, i, j)

/-- Coordinate polynomial for entry `C i j` in `MvPolynomial (FactorVar n r) ℝ`. -/
noncomputable def varC {n r : ℕ} (i : Fin n) (j : Fin r) : MvPolynomial (FactorVar n r) ℝ :=
  MvPolynomial.X (2, i, j)

@[simp] theorem evalFactorPoly_varA {n r : ℕ} (i : Fin n) (j : Fin r) (x : FactorTriple n r) :
    evalFactorPoly (varA i j) x = x.1 i j := by
  simp [evalFactorPoly, varA]

@[simp] theorem evalFactorPoly_varB {n r : ℕ} (i : Fin n) (j : Fin r) (x : FactorTriple n r) :
    evalFactorPoly (varB i j) x = x.2.1 i j := by
  simp [evalFactorPoly, varB]

@[simp] theorem evalFactorPoly_varC {n r : ℕ} (i : Fin n) (j : Fin r) (x : FactorTriple n r) :
    evalFactorPoly (varC i j) x = x.2.2 i j := by
  simp [evalFactorPoly, varC]

@[simp] theorem evalFactorPoly_C {n r : ℕ} (c : ℝ) (x : FactorTriple n r) :
    evalFactorPoly (MvPolynomial.C c) x = c := by
  simp [evalFactorPoly]

@[simp] theorem evalFactorPoly_add {n r : ℕ} (p q : MvPolynomial (FactorVar n r) ℝ)
    (x : FactorTriple n r) :
    evalFactorPoly (p + q) x = evalFactorPoly p x + evalFactorPoly q x := by
  simp [evalFactorPoly]

@[simp] theorem evalFactorPoly_sub {n r : ℕ} (p q : MvPolynomial (FactorVar n r) ℝ)
    (x : FactorTriple n r) :
    evalFactorPoly (p - q) x = evalFactorPoly p x - evalFactorPoly q x := by
  simp [evalFactorPoly]

@[simp] theorem evalFactorPoly_neg {n r : ℕ} (p : MvPolynomial (FactorVar n r) ℝ)
    (x : FactorTriple n r) :
    evalFactorPoly (-p) x = -evalFactorPoly p x := by
  simp [evalFactorPoly]

@[simp] theorem evalFactorPoly_mul {n r : ℕ} (p q : MvPolynomial (FactorVar n r) ℝ)
    (x : FactorTriple n r) :
    evalFactorPoly (p * q) x = evalFactorPoly p x * evalFactorPoly q x := by
  simp [evalFactorPoly]

@[simp] theorem evalFactorPoly_sum {n r : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (FactorVar n r) ℝ) (x : FactorTriple n r) :
    evalFactorPoly (∑ i ∈ s, f i) x = ∑ i ∈ s, evalFactorPoly (f i) x := by
  simp [evalFactorPoly]

theorem evalFactorPoly_matrix_det {n r k : ℕ}
    (P : Matrix (Fin k) (Fin k) (MvPolynomial (FactorVar n r) ℝ)) (x : FactorTriple n r) :
    (P.map fun p ↦ evalFactorPoly p x).det = evalFactorPoly P.det x := by
  simpa [evalFactorPoly] using ((MvPolynomial.eval (factorToCoords x)).map_det P).symm

theorem continuous_evalFactorPoly {n r : ℕ} (p : MvPolynomial (FactorVar n r) ℝ) :
    Continuous (evalFactorPoly p) :=
  (MvPolynomial.continuous_eval (p := p)).comp continuous_factorToCoords

/-- Truncate an `n × n` matrix `Q` to its first `r` columns (`r ≤ n`). -/
def truncCols {n r : ℕ} (hr : r ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i (j : Fin r) ↦ Q i ⟨j.1, j.2.trans_le hr⟩

@[simp, grind =] theorem truncCols_apply {n r : ℕ} (hr : r ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin r) :
    truncCols hr Q i j = Q i ⟨j.1, j.2.trans_le hr⟩ := by rfl

theorem truncCols_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    truncCols le_rfl Q = Q := by
  ext i j; rfl

theorem continuous_truncCols {n r : ℕ} (hr : r ≤ n) :
    Continuous (truncCols hr) :=
  continuous_matrix fun i j ↦
    (continuous_apply (⟨j.1, j.2.trans_le hr⟩ : Fin n)).comp (continuous_apply i)

theorem isOrthonormalCols_truncCols {n r : ℕ} (hr : r ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (truncCols hr Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hjk := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
    M ⟨j.1, j.2.trans_le hr⟩ ⟨k.1, k.2.trans_le hr⟩) hQQ
  rw [Matrix.mul_apply, Matrix.one_apply] at hjk
  simpa [Fin.ext_iff] using hjk

/-- Negate column `0` of an `n × r` matrix (leaves `0`-column matrices unchanged). -/
def colFlip0 {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 0 then -M i j else M i j

@[simp, grind =] theorem colFlip0_apply {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ)
    (i : Fin n) (j : Fin r) :
    colFlip0 M i j = if j.1 = 0 then -M i j else M i j := by rfl

theorem colFlip0_colFlip0 {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    colFlip0 (colFlip0 M) = M := by
  ext i j; by_cases hj : j.1 = 0 <;> simp [hj]

theorem continuous_colFlip0 {n r : ℕ} : Continuous (colFlip0 (n := n) (r := r)) := by
  refine continuous_matrix fun i j ↦ ?_
  have hElem : Continuous fun M : Matrix (Fin n) (Fin r) ℝ ↦ M i j :=
    continuous_id.matrix_elem i j
  simp only [colFlip0_apply]
  by_cases hj : j.1 = 0
  · simp only [hj, ↓reduceIte]; exact hElem.neg
  · simp only [hj, ↓reduceIte]; exact hElem

theorem isOrthonormalCols_colFlip0 {n r : ℕ} {M : Matrix (Fin n) (Fin r) ℝ}
    (hM : M.IsOrthonormalCols) : (colFlip0 M).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hM ⊢
  ext j k
  have hjk := congrArg (fun X : Matrix (Fin r) (Fin r) ℝ ↦ X j k) hM
  rw [Matrix.mul_apply, Matrix.one_apply] at hjk ⊢
  by_cases hj : j.1 = 0 <;> by_cases hk : k.1 = 0
  · have heq : j = k := Fin.ext (hj.trans hk.symm)
    subst heq
    simpa [hj] using hjk
  · have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp only [hne, ↓reduceIte] at hjk ⊢
    simp only [Matrix.transpose_apply] at hjk
    simp only [Matrix.transpose_apply, colFlip0_apply, hj, hk, ↓reduceIte, neg_mul]
    rw [Finset.sum_neg_distrib, hjk, neg_zero]
  · have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
    simp only [hne, ↓reduceIte] at hjk ⊢
    simp only [Matrix.transpose_apply] at hjk
    simp only [Matrix.transpose_apply, colFlip0_apply, hj, hk, ↓reduceIte, mul_neg]
    rw [Finset.sum_neg_distrib, hjk, neg_zero]
  · simpa [hj, hk] using hjk

theorem det_colFlip0 {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (colFlip0 M).det = -M.det := by
  have hmul : colFlip0 M = M * diagSign ({⟨0, hn⟩} : Finset (Fin n)) := by
    ext i j
    rw [colFlip0_apply, Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
        subst hj0; simp
      · have hne : j ≠ ⟨0, hn⟩ := fun h ↦ hj (congrArg Fin.val h)
        simp [hj, hne]
    · intro k _ hkj
      simp [diagSign_apply, hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hcard : ({⟨0, hn⟩} : Finset (Fin n)).card = 1 := Finset.card_singleton _
  rw [hmul, Matrix.det_mul, det_diagSign, hcard]
  simp

/-- Flipping column `0` of `A` or `B` inside a polynomial `p : MvPolynomial (FactorVar n r) ℝ`. -/
noncomputable def flipFactorPoly {n r : ℕ} (fA fB : Bool)
    (p : MvPolynomial (FactorVar n r) ℝ) : MvPolynomial (FactorVar n r) ℝ :=
  MvPolynomial.aeval (fun v : FactorVar n r ↦
    if (v.1 = 0 ∧ fA ∧ v.2.2.1 = 0) ∨ (v.1 = 1 ∧ fB ∧ v.2.2.1 = 0)
    then -MvPolynomial.X v else MvPolynomial.X v) p

theorem evalFactorPoly_flipFactorPoly {n r : ℕ} (fA fB : Bool)
    (p : MvPolynomial (FactorVar n r) ℝ) (A B C : Matrix (Fin n) (Fin r) ℝ) :
    evalFactorPoly (flipFactorPoly fA fB p) (A, B, C) =
      evalFactorPoly p (if fA then colFlip0 A else A, if fB then colFlip0 B else B, C) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalFactorPoly, flipFactorPoly]
  | add p q hp hq =>
    simp only [flipFactorPoly, map_add, evalFactorPoly_add]
    rw [← flipFactorPoly, ← flipFactorPoly, hp, hq]
  | mul_X p v hp =>
    simp only [flipFactorPoly, map_mul, evalFactorPoly_mul]
    rw [← flipFactorPoly, hp]
    congr 1
    simp only [evalFactorPoly, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    rcases v with ⟨k, i, j⟩
    fin_cases k
    · by_cases hf : fA <;> by_cases hj : j.1 = 0 <;> simp [hf, hj]
    · by_cases hf : fB <;> by_cases hj : j.1 = 0 <;> simp [hf, hj]
    · simp

end FactorPolynomials

/-! ### 4. Cayley denominator clearing and Stiefel lifting -/

section CayleyLifting

private abbrev StrictUpperIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

private abbrev CayleyParamVar (n r : ℕ) : Type :=
  (Fin 6 × StrictUpperIdx n) ⊕ (Fin n × Fin r)

private noncomputable def skewPolyMat {n r : ℕ} (k : Fin 6) :
    Matrix (Fin n) (Fin n) (MvPolynomial (CayleyParamVar n r) ℝ) :=
  Matrix.of fun i j ↦
    if h : i < j then MvPolynomial.X (Sum.inl (k, ⟨(i, j), h⟩))
    else if h' : j < i then -MvPolynomial.X (Sum.inl (k, ⟨(j, i), h'⟩)) else 0

private noncomputable def cayleyFactorNum {n r : ℕ} (k : Fin 6) :
    Matrix (Fin n) (Fin n) (MvPolynomial (CayleyParamVar n r) ℝ) :=
  (1 - skewPolyMat k) * (1 + skewPolyMat k).adjugate

private noncomputable def cayleyFactorDen {n r : ℕ} (k : Fin 6) :
    MvPolynomial (CayleyParamVar n r) ℝ :=
  (1 + skewPolyMat k).det

private noncomputable def cayleyTripleDenA {n r : ℕ} :
    MvPolynomial (CayleyParamVar n r) ℝ :=
  cayleyFactorDen 0 * cayleyFactorDen 1 * cayleyFactorDen 2

private noncomputable def cayleyTripleDenB {n r : ℕ} :
    MvPolynomial (CayleyParamVar n r) ℝ :=
  cayleyFactorDen 3 * cayleyFactorDen 4 * cayleyFactorDen 5

private noncomputable def cayleyTripleNumA {n r : ℕ} :
    Matrix (Fin n) (Fin n) (MvPolynomial (CayleyParamVar n r) ℝ) :=
  cayleyFactorNum 0 * cayleyFactorNum 1 * cayleyFactorNum 2

private noncomputable def cayleyTripleNumB {n r : ℕ} :
    Matrix (Fin n) (Fin n) (MvPolynomial (CayleyParamVar n r) ℝ) :=
  cayleyFactorNum 3 * cayleyFactorNum 4 * cayleyFactorNum 5

private noncomputable def clearedScalePoly {ι κ R : Type*} [CommRing R]
    (p : MvPolynomial ι R) (den : MvPolynomial κ R) (x : ι → MvPolynomial κ R) :
    MvPolynomial κ R :=
  ∑ s ∈ p.support, MvPolynomial.C (p.coeff s) *
    den ^ (p.totalDegree - s.sum fun _ e ↦ e) *
    ∏ i ∈ s.support, x i ^ s i

private lemma eval_clearedScalePoly {ι κ : Type*} (p : MvPolynomial ι ℝ)
    (den : MvPolynomial κ ℝ) (x : ι → MvPolynomial κ ℝ) (y : κ → ℝ)
    (hden : MvPolynomial.eval y den ≠ 0) :
    MvPolynomial.eval y (clearedScalePoly p den x) =
      (MvPolynomial.eval y den) ^ p.totalDegree *
        MvPolynomial.eval (fun i ↦ (MvPolynomial.eval y den)⁻¹ * MvPolynomial.eval y (x i)) p := by
  classical
  set Δ := MvPolynomial.eval y den
  rw [clearedScalePoly, map_sum]
  conv_rhs => rhs; rw [p.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : (s.sum fun _ e ↦ e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
  simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_monomial]
  have hprod : (s.prod fun i e ↦ (Δ⁻¹ * MvPolynomial.eval y (x i)) ^ e) =
      (Δ⁻¹) ^ (s.sum fun _ e ↦ e) * ∏ i ∈ s.support, (MvPolynomial.eval y (x i)) ^ s i := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod]
  have hcancel : Δ ^ p.totalDegree * ((Δ⁻¹) ^ (s.sum fun _ e ↦ e)) =
      Δ ^ (p.totalDegree - s.sum fun _ e ↦ e) := by
    have hpow : Δ ^ p.totalDegree =
        Δ ^ (p.totalDegree - s.sum fun _ e ↦ e) * Δ ^ (s.sum fun _ e ↦ e) := by
      rw [← pow_add, Nat.sub_add_cancel hdeg]
    rw [hpow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hden, one_pow, mul_one]
  change p.coeff s * Δ ^ (p.totalDegree - s.sum fun _ e ↦ e) *
      ∏ i ∈ s.support, (MvPolynomial.eval y (x i)) ^ s i =
    Δ ^ p.totalDegree * (p.coeff s *
      ((Δ⁻¹) ^ (s.sum fun _ e ↦ e) * ∏ i ∈ s.support, (MvPolynomial.eval y (x i)) ^ s i))
  calc p.coeff s * Δ ^ (p.totalDegree - s.sum fun _ e ↦ e) *
        ∏ i ∈ s.support, (MvPolynomial.eval y (x i)) ^ s i
      = p.coeff s * (Δ ^ p.totalDegree * (Δ⁻¹) ^ (s.sum fun _ e ↦ e)) *
          ∏ i ∈ s.support, (MvPolynomial.eval y (x i)) ^ s i := by rw [hcancel]
    _ = Δ ^ p.totalDegree * (p.coeff s *
          ((Δ⁻¹) ^ (s.sum fun _ e ↦ e) * ∏ i ∈ s.support, (MvPolynomial.eval y (x i)) ^ s i)) := by
        ring

private noncomputable def cayleySkewOfCoords {n r : ℕ} (y : CayleyParamVar n r → ℝ) (k : Fin 6) :
    skewAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  (Matrix.skewStrictUpperLinearEquiv (Fin n)).symm fun q ↦ y (Sum.inl (k, q))

private lemma continuous_cayleySkewOfCoords {n r : ℕ} (k : Fin 6) :
    Continuous fun y : CayleyParamVar n r → ℝ ↦ cayleySkewOfCoords y k := by
  have hfn : (fun y : CayleyParamVar n r → ℝ ↦
        ((cayleySkewOfCoords y k : skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
          Matrix (Fin n) (Fin n) ℝ)) =
      fun y ↦ Matrix.ofStrictUpper fun q ↦ y (Sum.inl (k, q)) := by
    ext y i j
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
      (Matrix.skewStrictUpperLinearEquiv_symm_apply fun q ↦ y (Sum.inl (k, q)))
  have hcont : Continuous fun y : CayleyParamVar n r → ℝ ↦
      Matrix.ofStrictUpper fun q ↦ y (Sum.inl (k, q)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.ofStrictUpper_apply]
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).neg
    · exact continuous_const
  refine Continuous.subtype_mk ?_ _
  change Continuous fun y : CayleyParamVar n r → ℝ ↦
    ((cayleySkewOfCoords y k : skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ)
  simpa only [hfn] using hcont

private lemma skewPolyMat_eval {n r : ℕ} (y : CayleyParamVar n r → ℝ) (k : Fin 6) :
    (skewPolyMat k).map (MvPolynomial.eval y) =
      ((cayleySkewOfCoords y k : _) : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [Matrix.map_apply, skewPolyMat, Matrix.of_apply, cayleySkewOfCoords,
    Matrix.skewStrictUpperLinearEquiv_symm_apply, Matrix.ofStrictUpper_apply]
  split_ifs with h1 h2 <;> simp

private lemma cayleyFactorNum_eval {n r : ℕ} (y : CayleyParamVar n r → ℝ) (k : Fin 6) :
    (cayleyFactorNum k).map (MvPolynomial.eval y) =
      (1 - ((cayleySkewOfCoords y k : _) : Matrix (Fin n) (Fin n) ℝ)) *
        (1 + ((cayleySkewOfCoords y k : _) : Matrix (Fin n) (Fin n) ℝ)).adjugate := by
  simp only [cayleyFactorNum]
  rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one, RingHom.map_adjugate, map_add,
    map_one, RingHom.mapMatrix_apply, skewPolyMat_eval]

private lemma cayleyFactorDen_eval {n r : ℕ} (y : CayleyParamVar n r → ℝ) (k : Fin 6) :
    MvPolynomial.eval y (cayleyFactorDen k) =
      (1 + ((cayleySkewOfCoords y k : _) : Matrix (Fin n) (Fin n) ℝ)).det := by
  rw [cayleyFactorDen, RingHom.map_det, map_add, map_one, RingHom.mapMatrix_apply, skewPolyMat_eval]

private lemma cayleyFactorDen_eval_ne_zero {n r : ℕ} (y : CayleyParamVar n r → ℝ) (k : Fin 6) :
    MvPolynomial.eval y (cayleyFactorDen k) ≠ 0 := by
  rw [cayleyFactorDen_eval]
  exact Matrix.det_one_add_ne_zero_of_mem_skewAdjoint (cayleySkewOfCoords y k).2

private noncomputable def cayleyClearedPoly {n r : ℕ} (hr : r ≤ n)
    (p : MvPolynomial (FactorVar n r) ℝ) : MvPolynomial (CayleyParamVar n r) ℝ :=
  let den : MvPolynomial (CayleyParamVar n r) ℝ := cayleyTripleDenA * cayleyTripleDenB
  let x : FactorVar n r → MvPolynomial (CayleyParamVar n r) ℝ := fun v ↦
    match v.1 with
    | 0 => cayleyTripleDenB * cayleyTripleNumA v.2.1 ⟨v.2.2.1, v.2.2.2.trans_le hr⟩
    | 1 => cayleyTripleDenA * cayleyTripleNumB v.2.1 ⟨v.2.2.1, v.2.2.2.trans_le hr⟩
    | 2 => den * MvPolynomial.X (Sum.inr v.2)
  clearedScalePoly p den x

private lemma cayleyTripleNumA_eval {n r : ℕ} (y : CayleyParamVar n r → ℝ) :
    (cayleyTripleNumA : Matrix (Fin n) (Fin n) _).map (MvPolynomial.eval y) =
      ((1 - (cayleySkewOfCoords y 0 : Matrix (Fin n) (Fin n) ℝ)) *
          (1 + (cayleySkewOfCoords y 0 : Matrix (Fin n) (Fin n) ℝ)).adjugate) *
        ((1 - (cayleySkewOfCoords y 1 : Matrix (Fin n) (Fin n) ℝ)) *
          (1 + (cayleySkewOfCoords y 1 : Matrix (Fin n) (Fin n) ℝ)).adjugate) *
        ((1 - (cayleySkewOfCoords y 2 : Matrix (Fin n) (Fin n) ℝ)) *
          (1 + (cayleySkewOfCoords y 2 : Matrix (Fin n) (Fin n) ℝ)).adjugate) := by
  simp only [cayleyTripleNumA]
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul]
  simp only [RingHom.mapMatrix_apply, cayleyFactorNum_eval]

private lemma cayleyTripleNumB_eval {n r : ℕ} (y : CayleyParamVar n r → ℝ) :
    (cayleyTripleNumB : Matrix (Fin n) (Fin n) _).map (MvPolynomial.eval y) =
      ((1 - (cayleySkewOfCoords y 3 : Matrix (Fin n) (Fin n) ℝ)) *
          (1 + (cayleySkewOfCoords y 3 : Matrix (Fin n) (Fin n) ℝ)).adjugate) *
        ((1 - (cayleySkewOfCoords y 4 : Matrix (Fin n) (Fin n) ℝ)) *
          (1 + (cayleySkewOfCoords y 4 : Matrix (Fin n) (Fin n) ℝ)).adjugate) *
        ((1 - (cayleySkewOfCoords y 5 : Matrix (Fin n) (Fin n) ℝ)) *
          (1 + (cayleySkewOfCoords y 5 : Matrix (Fin n) (Fin n) ℝ)).adjugate) := by
  simp only [cayleyTripleNumB]
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul]
  simp only [RingHom.mapMatrix_apply, cayleyFactorNum_eval]

private lemma eval_cayleyClearedPoly {n r : ℕ} (hr : r ≤ n)
    (p : MvPolynomial (FactorVar n r) ℝ) (y : CayleyParamVar n r → ℝ) :
    let QA := cayley3 (cayleySkewOfCoords y 0) (cayleySkewOfCoords y 1) (cayleySkewOfCoords y 2)
    let QB := cayley3 (cayleySkewOfCoords y 3) (cayleySkewOfCoords y 4) (cayleySkewOfCoords y 5)
    let C : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ y (Sum.inr (i, j))
    let d := MvPolynomial.eval y (cayleyTripleDenA * cayleyTripleDenB)
    d ≠ 0 ∧ MvPolynomial.eval y (cayleyClearedPoly hr p) =
      d ^ p.totalDegree * evalFactorPoly p (truncCols hr QA, truncCols hr QB, C) := by
  intro QA QB C d
  have hdA : MvPolynomial.eval y (cayleyTripleDenA (n := n) (r := r)) ≠ 0 := by
    simp only [cayleyTripleDenA, map_mul]
    exact mul_ne_zero (mul_ne_zero (cayleyFactorDen_eval_ne_zero y 0)
      (cayleyFactorDen_eval_ne_zero y 1)) (cayleyFactorDen_eval_ne_zero y 2)
  have hdB : MvPolynomial.eval y (cayleyTripleDenB (n := n) (r := r)) ≠ 0 := by
    simp only [cayleyTripleDenB, map_mul]
    exact mul_ne_zero (mul_ne_zero (cayleyFactorDen_eval_ne_zero y 3)
      (cayleyFactorDen_eval_ne_zero y 4)) (cayleyFactorDen_eval_ne_zero y 5)
  have hd : d ≠ 0 := by
    simp only [d, map_mul]
    exact mul_ne_zero hdA hdB
  refine ⟨hd, ?_⟩
  rw [cayleyClearedPoly, eval_clearedScalePoly p _ _ y hd]
  congr 1
  refine congrArg (fun coords ↦ MvPolynomial.eval coords p) (funext fun v ↦ ?_)
  rcases v with ⟨k, i, j⟩
  fin_cases k
  · have hnum : MvPolynomial.eval y (cayleyTripleNumA (n := n) (r := r) i
        ⟨j.1, j.2.trans_le hr⟩) =
        (((1 - (cayleySkewOfCoords y 0 : Matrix (Fin n) (Fin n) ℝ)) *
            (1 + (cayleySkewOfCoords y 0 : Matrix (Fin n) (Fin n) ℝ)).adjugate) *
          ((1 - (cayleySkewOfCoords y 1 : Matrix (Fin n) (Fin n) ℝ)) *
            (1 + (cayleySkewOfCoords y 1 : Matrix (Fin n) (Fin n) ℝ)).adjugate) *
          ((1 - (cayleySkewOfCoords y 2 : Matrix (Fin n) (Fin n) ℝ)) *
            (1 + (cayleySkewOfCoords y 2 : Matrix (Fin n) (Fin n) ℝ)).adjugate))
          i ⟨j.1, j.2.trans_le hr⟩ :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i ⟨j.1, j.2.trans_le hr⟩)
        (cayleyTripleNumA_eval y)
    have hdenA_eq : MvPolynomial.eval y (cayleyTripleDenA (n := n) (r := r)) =
        (1 + (cayleySkewOfCoords y 0 : Matrix (Fin n) (Fin n) ℝ)).det *
        (1 + (cayleySkewOfCoords y 1 : Matrix (Fin n) (Fin n) ℝ)).det *
        (1 + (cayleySkewOfCoords y 2 : Matrix (Fin n) (Fin n) ℝ)).det := by
      simp [cayleyTripleDenA, cayleyFactorDen_eval]
    dsimp only [factorToCoords, truncCols, Matrix.of_apply, QA]
    rw [cayley3_eq_inv_det_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hnum, ← hdenA_eq]
    field_simp [hdA, hdB]
  · have hnum : MvPolynomial.eval y (cayleyTripleNumB (n := n) (r := r) i
        ⟨j.1, j.2.trans_le hr⟩) =
        (((1 - (cayleySkewOfCoords y 3 : Matrix (Fin n) (Fin n) ℝ)) *
            (1 + (cayleySkewOfCoords y 3 : Matrix (Fin n) (Fin n) ℝ)).adjugate) *
          ((1 - (cayleySkewOfCoords y 4 : Matrix (Fin n) (Fin n) ℝ)) *
            (1 + (cayleySkewOfCoords y 4 : Matrix (Fin n) (Fin n) ℝ)).adjugate) *
          ((1 - (cayleySkewOfCoords y 5 : Matrix (Fin n) (Fin n) ℝ)) *
            (1 + (cayleySkewOfCoords y 5 : Matrix (Fin n) (Fin n) ℝ)).adjugate))
          i ⟨j.1, j.2.trans_le hr⟩ :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i ⟨j.1, j.2.trans_le hr⟩)
        (cayleyTripleNumB_eval y)
    have hdenB_eq : MvPolynomial.eval y (cayleyTripleDenB (n := n) (r := r)) =
        (1 + (cayleySkewOfCoords y 3 : Matrix (Fin n) (Fin n) ℝ)).det *
        (1 + (cayleySkewOfCoords y 4 : Matrix (Fin n) (Fin n) ℝ)).det *
        (1 + (cayleySkewOfCoords y 5 : Matrix (Fin n) (Fin n) ℝ)).det := by
      simp [cayleyTripleDenB, cayleyFactorDen_eval]
    dsimp only [factorToCoords, truncCols, Matrix.of_apply, QB]
    rw [cayley3_eq_inv_det_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hnum, ← hdenB_eq]
    field_simp [hdA, hdB]
  · dsimp only [factorToCoords, Matrix.of_apply, C]
    simp only [map_mul, MvPolynomial.eval_X]
    field_simp [hdA, hdB]

private noncomputable def coordsOfSkewAndC {n r : ℕ}
    (S : Fin 6 → skewAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (C : Matrix (Fin n) (Fin r) ℝ) : CayleyParamVar n r → ℝ
  | Sum.inl (k, q) => Matrix.skewStrictUpperLinearEquiv (Fin n) (S k) q
  | Sum.inr (i, j) => C i j

private lemma cayleySkewOfCoords_coordsOfSkewAndC {n r : ℕ}
    (S : Fin 6 → skewAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (C : Matrix (Fin n) (Fin r) ℝ) (k : Fin 6) :
    cayleySkewOfCoords (coordsOfSkewAndC S C) k = S k := by
  apply Subtype.ext
  change (((Matrix.skewStrictUpperLinearEquiv (Fin n)).symm
    (Matrix.skewStrictUpperLinearEquiv (Fin n) (S k)) :
      skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) = S k
  rw [LinearEquiv.symm_apply_apply]

/-- On `SO(n) × SO(n) × Matrix (Fin n) (Fin r) ℝ`, if `evalFactorPoly p (truncCols hr Q₁,
truncCols hr Q₂, C)` is nonzero at one point, its nonvanishing locus is open and dense. -/
theorem isOpen_dense_evalFactorPoly_specialOrthogonal {n r : ℕ} (hr : r ≤ n)
    {p : MvPolynomial (FactorVar n r) ℝ}
    (hne : ∃ (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (C : Matrix (Fin n) (Fin r) ℝ),
      evalFactorPoly p (truncCols hr Q₁.1, truncCols hr Q₂.1, C) ≠ 0) :
    IsOpen {z : Matrix.specialOrthogonalGroup (Fin n) ℝ ×
        Matrix.specialOrthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin r) ℝ |
      evalFactorPoly p (truncCols hr z.1.1, truncCols hr z.2.1.1, z.2.2) ≠ 0} ∧
    Dense {z : Matrix.specialOrthogonalGroup (Fin n) ℝ ×
        Matrix.specialOrthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin r) ℝ |
      evalFactorPoly p (truncCols hr z.1.1, truncCols hr z.2.1.1, z.2.2) ≠ 0} := by
  let ψ : Matrix.specialOrthogonalGroup (Fin n) ℝ ×
      Matrix.specialOrthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin r) ℝ →
      FactorTriple n r :=
    fun z ↦ (truncCols hr z.1.1, truncCols hr z.2.1.1, z.2.2)
  have hψ : Continuous ψ :=
    ((continuous_truncCols hr).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (((continuous_truncCols hr).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  have ho : IsOpen {z | evalFactorPoly p (ψ z) ≠ 0} :=
    (isOpen_compl_singleton (x := (0 : ℝ))).preimage ((continuous_evalFactorPoly p).comp hψ)
  refine ⟨ho, ?_⟩
  let Φ : (CayleyParamVar n r → ℝ) → Matrix.specialOrthogonalGroup (Fin n) ℝ ×
      Matrix.specialOrthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin r) ℝ :=
    fun y ↦
      (⟨cayley3 (cayleySkewOfCoords y 0) (cayleySkewOfCoords y 1) (cayleySkewOfCoords y 2),
          cayley3_mem_specialOrthogonalGroup _ _ _⟩,
        ⟨cayley3 (cayleySkewOfCoords y 3) (cayleySkewOfCoords y 4) (cayleySkewOfCoords y 5),
          cayley3_mem_specialOrthogonalGroup _ _ _⟩,
        Matrix.of fun i j ↦ y (Sum.inr (i, j)))
  have hΦ : Continuous Φ := by
    have hA : Continuous fun y : CayleyParamVar n r → ℝ ↦
        cayley3 (cayleySkewOfCoords y 0) (cayleySkewOfCoords y 1) (cayleySkewOfCoords y 2) :=
      continuous_cayley3.comp ((continuous_cayleySkewOfCoords 0).prodMk
        ((continuous_cayleySkewOfCoords 1).prodMk (continuous_cayleySkewOfCoords 2)))
    have hB : Continuous fun y : CayleyParamVar n r → ℝ ↦
        cayley3 (cayleySkewOfCoords y 3) (cayleySkewOfCoords y 4) (cayleySkewOfCoords y 5) :=
      continuous_cayley3.comp ((continuous_cayleySkewOfCoords 3).prodMk
        ((continuous_cayleySkewOfCoords 4).prodMk (continuous_cayleySkewOfCoords 5)))
    have hC : Continuous fun y : CayleyParamVar n r → ℝ ↦
        (Matrix.of fun i j ↦ y (Sum.inr (i, j)) : Matrix (Fin n) (Fin r) ℝ) :=
      continuous_matrix fun i j ↦ continuous_apply _
    exact (hA.subtype_mk _).prodMk ((hB.subtype_mk _).prodMk hC)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩, C⟩
    obtain ⟨S₀, S₁, S₂, hS123⟩ := cayley3_surjective n Q₁ hQ₁
    obtain ⟨S₃, S₄, S₅, hS456⟩ := cayley3_surjective n Q₂ hQ₂
    let S : Fin 6 → skewAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
      ![S₀, S₁, S₂, S₃, S₄, S₅]
    refine ⟨coordsOfSkewAndC S C, ?_⟩
    ext <;> simp [Φ, cayleySkewOfCoords_coordsOfSkewAndC, S, hS123, hS456, coordsOfSkewAndC]
  obtain ⟨Q₀₁, Q₀₂, C₀, hne0⟩ := hne
  obtain ⟨y₀, hy₀⟩ := hsurj (Q₀₁, Q₀₂, C₀)
  have hq0 : MvPolynomial.eval y₀ (cayleyClearedPoly hr p) ≠ 0 := by
    obtain ⟨hd0, heq0⟩ := eval_cayleyClearedPoly hr p y₀
    rw [heq0]
    have hmatch : evalFactorPoly p (ψ (Φ y₀)) ≠ 0 := by
      rw [hy₀]; exact hne0
    exact mul_ne_zero (pow_ne_zero _ hd0) hmatch
  have hden_q := (isOpen_dense_mvPolynomial_eval_ne_zero ⟨y₀, hq0⟩).2
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨z₁, hz₁⟩ := hUne
  obtain ⟨y₁, hy₁⟩ := hsurj z₁
  have hpre_ne : (Φ ⁻¹' U).Nonempty := ⟨y₁, by simpa [hy₁] using hz₁⟩
  obtain ⟨y', hy'U, hy'q⟩ := hden_q.inter_open_nonempty (Φ ⁻¹' U) (hUo.preimage hΦ) hpre_ne
  obtain ⟨hd', heq'⟩ := eval_cayleyClearedPoly hr p y'
  have hnz' : evalFactorPoly p (ψ (Φ y')) ≠ 0 := by
    intro hzero
    apply hy'q
    rw [heq']
    change (MvPolynomial.eval y' (cayleyTripleDenA * cayleyTripleDenB)) ^ p.totalDegree *
      evalFactorPoly p (ψ (Φ y')) = 0
    rw [hzero, mul_zero]
  exact ⟨Φ y', hy'U, hnz'⟩

private lemma exists_specialOrthogonal_truncCols_eq {n r : ℕ} (hr : r < n)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : A.IsOrthonormalCols) :
    ∃ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ, truncCols hr.le Q.1 = A := by
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.1 < r then WithLp.toLp 2 (fun i ↦ A i ⟨k.1, hk⟩) else 0
  let s : Set (Fin n) := {k : Fin n | k.1 < r}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have hk₁s : k₁ ∈ s := hk₁
    have hk₂s : k₂ ∈ s := hk₂
    have hk₁' : k₁.1 < r := hk₁
    have hk₂' : k₂.1 < r := hk₂
    simp only [Set.domRestrict_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    dsimp only [v]
    rw [dite_eq_left hk₁', dite_eq_left hk₂']
    have hAA := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦
      M ⟨k₂.1, hk₂s⟩ ⟨k₁.1, hk₁s⟩) (Matrix.isOrthonormalCols_iff.mp hA)
    rw [Matrix.mul_apply, Matrix.one_apply] at hAA
    simp only [Matrix.transpose_apply] at hAA
    have heq : (⟨k₂.1, hk₂s⟩ : Fin r) = ⟨k₁.1, hk₁s⟩ ↔
        (⟨k₁, hk₁⟩ : s) = ⟨k₂, hk₂⟩ := by
      simp [Subtype.ext_iff, Fin.ext_iff, eq_comm]
    simpa [heq] using hAA
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ b j i
  have hQ₀_orth : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner := orthonormal_iff_ite.mp b.orthonormal k j
    simpa [Q₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, eq_comm] using hinner
  have hQ₀_trunc : truncCols hr.le Q₀ = A := by
    ext i j
    have hj : (⟨j.1, j.2.trans hr⟩ : Fin n) ∈ s := j.2
    have hbv := congrFun (congrArg WithLp.ofLp (hb ⟨j.1, j.2.trans hr⟩ hj)) i
    simpa [truncCols_apply, Q₀, v, j.2] using hbv
  have hdet_sq : Q₀.det * Q₀.det = 1 := by
    have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ₀_orth)
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h1
  rcases mul_self_eq_one_iff.mp hdet_sq with hpos | hneg
  · exact ⟨⟨Q₀, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hQ₀_orth, hpos⟩⟩, hQ₀_trunc⟩
  · let last : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le r) hr) zero_lt_one⟩
    let D := diagSign ({last} : Finset (Fin n))
    let Q := Q₀ * D
    have hD_tr : Dᵀ = D := by
      ext a b
      simp only [Matrix.transpose_apply, D, diagSign_apply]
      by_cases hab : a = b <;> simp [hab, eq_comm]
    have hD_orth : D ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff', hD_tr, diagSign_mul_self]
    have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := mul_mem hQ₀_orth hD_orth
    have hD_det : D.det = -1 := by
      dsimp only [D]
      rw [det_diagSign, Finset.card_singleton]; simp
    have hQ_det : Q.det = 1 := by
      rw [Matrix.det_mul, hneg, hD_det]; norm_num
    refine ⟨⟨Q, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hQ_orth, hQ_det⟩⟩, ?_⟩
    ext i j
    simp only [truncCols_apply]
    dsimp only [Q]
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, j.2.trans hr⟩]
    · have hne : (⟨j.1, j.2.trans hr⟩ : Fin n) ≠ last := by
        intro h
        have hjv : j.1 = n - 1 := congrArg Fin.val h
        omega
      have hDj : D ⟨j.1, j.2.trans hr⟩ ⟨j.1, j.2.trans hr⟩ = 1 := by
        simp [D, diagSign_apply, hne]
      rw [hDj, mul_one]
      exact congrFun (congrArg (fun M : Matrix (Fin n) (Fin r) ℝ ↦ M i) hQ₀_trunc) j
    · intro k _ hk
      simp [D, diagSign_apply, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- When `r < n`, a single nonvanishing witness on `StiefelFactorSet n r` guarantees that
`evalFactorPoly p ≠ 0` is open and dense on `StiefelFactorSet n r`. -/
theorem isGenericOnStiefel_evalFactorPoly_ne_zero_of_lt {n r : ℕ} (hr : r < n)
    {p : MvPolynomial (FactorVar n r) ℝ}
    (hne : ∃ x₀ : FactorTriple n r, AssumpON x₀.1 x₀.2.1 ∧ evalFactorPoly p x₀ ≠ 0) :
    IsGenericOnStiefel n r (fun x ↦ evalFactorPoly p x ≠ 0) := by
  have hcont : Continuous fun x : StiefelFactorSet n r ↦ evalFactorPoly p x.1 :=
    (continuous_evalFactorPoly p).comp continuous_subtype_val
  refine ⟨_, (isOpen_compl_singleton (x := (0 : ℝ))).preimage hcont, ?_, fun _ hx ↦ hx⟩
  obtain ⟨⟨A₀, B₀, C₀⟩, hON₀, hne₀⟩ := hne
  obtain ⟨hA₀, hB₀⟩ := assumpON_iff.mp hON₀
  obtain ⟨Q₀₁, hQ₀₁⟩ := exists_specialOrthogonal_truncCols_eq hr hA₀
  obtain ⟨Q₀₂, hQ₀₂⟩ := exists_specialOrthogonal_truncCols_eq hr hB₀
  have hSO_hne : ∃ (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (C : Matrix (Fin n) (Fin r) ℝ),
      evalFactorPoly p (truncCols hr.le Q₁.1, truncCols hr.le Q₂.1, C) ≠ 0 :=
    ⟨Q₀₁, Q₀₂, C₀, by simpa [hQ₀₁, hQ₀₂] using hne₀⟩
  have hSO_dense := (isOpen_dense_evalFactorPoly_specialOrthogonal hr.le hSO_hne).2
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨⟨⟨A, B, C⟩, hON⟩, hxU⟩ := hUne
  obtain ⟨hA, hB⟩ := assumpON_iff.mp hON
  obtain ⟨Q₁, hQ₁⟩ := exists_specialOrthogonal_truncCols_eq hr hA
  obtain ⟨Q₂, hQ₂⟩ := exists_specialOrthogonal_truncCols_eq hr hB
  let ψ : Matrix.specialOrthogonalGroup (Fin n) ℝ ×
      Matrix.specialOrthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin r) ℝ →
      StiefelFactorSet n r :=
    fun z ↦ ⟨(truncCols hr.le z.1.1, truncCols hr.le z.2.1.1, z.2.2),
      assumpON_iff.mpr
        ⟨isOrthonormalCols_truncCols hr.le (Matrix.mem_specialOrthogonalGroup_iff.mp z.1.2).1,
          isOrthonormalCols_truncCols hr.le (Matrix.mem_specialOrthogonalGroup_iff.mp z.2.1.2).1⟩⟩
  have hψ : Continuous ψ := Continuous.subtype_mk
    (((continuous_truncCols hr.le).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (((continuous_truncCols hr.le).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))) _
  have hpre_ne : (ψ ⁻¹' U).Nonempty := ⟨(Q₁, Q₂, C), by
    change ψ (Q₁, Q₂, C) ∈ U
    simpa [ψ, hQ₁, hQ₂] using hxU⟩
  obtain ⟨z', hz'U, hz'nz⟩ := hSO_dense.inter_open_nonempty (ψ ⁻¹' U) (hUo.preimage hψ) hpre_ne
  exact ⟨ψ z', hz'U, hz'nz⟩

/-- General `StiefelFactorSet n r` (`r ≤ n`) polynomial genericity: handles `r < n` from a single
witness and `r = n` from nonvanishing witnesses on all reachable `(det A, det B) ∈ {±1}²`
components. -/
theorem isGenericOnStiefel_evalFactorPoly_ne_zero {n r : ℕ} (hr : r ≤ n)
    {p : MvPolynomial (FactorVar n r) ℝ}
    (h_lt : r < n → ∃ x : FactorTriple n r, AssumpON x.1 x.2.1 ∧ evalFactorPoly p x ≠ 0)
    (h_eq : r = n → ∀ dA dB : ℝ,
      (dA = 1 ∨ (0 < n ∧ dA = -1)) → (dB = 1 ∨ (0 < n ∧ dB = -1)) →
      ∃ x : FactorTriple n r, AssumpON x.1 x.2.1 ∧ evalFactorPoly p x ≠ 0 ∧
        ∀ hn : r = n, (hn ▸ x.1).det = dA ∧ (hn ▸ x.2.1).det = dB) :
    IsGenericOnStiefel n r (fun x ↦ evalFactorPoly p x ≠ 0) := by
  rcases hr.lt_or_eq with hrlt | rfl
  · exact isGenericOnStiefel_evalFactorPoly_ne_zero_of_lt hrlt (h_lt hrlt)
  · rcases Nat.eq_zero_or_pos r with rfl | hpos
    · obtain ⟨x₀, _, hne₀, -⟩ := h_eq rfl 1 1 (Or.inl rfl) (Or.inl rfl)
      refine ⟨Set.univ, isOpen_univ, dense_univ, fun x _ ↦ ?_⟩
      have hxeq : x.1 = x₀ := by
        ext k l
        · exact Fin.elim0 k
        · exact Fin.elim0 k
        · exact Fin.elim0 k
      simpa [hxeq] using hne₀
    · have hcont : Continuous fun x : StiefelFactorSet r r ↦ evalFactorPoly p x.1 :=
        (continuous_evalFactorPoly p).comp continuous_subtype_val
      refine ⟨_, (isOpen_compl_singleton (x := (0 : ℝ))).preimage hcont, ?_, fun _ hx ↦ hx⟩
      rw [dense_iff_inter_open]
      intro U hUo hUne
      obtain ⟨⟨⟨A, B, C⟩, hON⟩, hxU⟩ := hUne
      obtain ⟨hA, hB⟩ := assumpON_iff.mp hON
      have hAdet : A.det = 1 ∨ A.det = -1 := by
        have h1 := congrArg Matrix.det (Matrix.isOrthonormalCols_iff.mp hA)
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
        exact mul_self_eq_one_iff.mp h1
      have hBdet : B.det = 1 ∨ B.det = -1 := by
        have h1 := congrArg Matrix.det (Matrix.isOrthonormalCols_iff.mp hB)
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
        exact mul_self_eq_one_iff.mp h1
      let fA : Bool := decide (A.det ≠ 1)
      let fB : Bool := decide (B.det ≠ 1)
      let dA : ℝ := A.det
      let dB : ℝ := B.det
      let flipA : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ :=
        fun Q ↦ if fA then colFlip0 Q else Q
      let flipB : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ :=
        fun Q ↦ if fB then colFlip0 Q else Q
      have hA_flip_det : (flipA A).det = 1 := by
        rcases hAdet with h1 | h1
        · have hf : fA = false := by simp [fA, h1]
          simp [flipA, hf, h1]
        · have hf : fA = true := by simp [fA, h1]; norm_num
          simp [flipA, hf, det_colFlip0 hpos, h1]
      have hB_flip_det : (flipB B).det = 1 := by
        rcases hBdet with h1 | h1
        · have hf : fB = false := by simp [fB, h1]
          simp [flipB, hf, h1]
        · have hf : fB = true := by simp [fB, h1]; norm_num
          simp [flipB, hf, det_colFlip0 hpos, h1]
      have hA_flip_orth : flipA A ∈ Matrix.specialOrthogonalGroup (Fin r) ℝ :=
        Matrix.mem_specialOrthogonalGroup_iff.mpr
          ⟨(Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr
            (Matrix.isOrthonormalCols_iff.mp (by
              by_cases hf : fA
              · simpa [flipA, hf] using isOrthonormalCols_colFlip0 hA
              · simpa [flipA, hf] using hA)), hA_flip_det⟩
      have hB_flip_orth : flipB B ∈ Matrix.specialOrthogonalGroup (Fin r) ℝ :=
        Matrix.mem_specialOrthogonalGroup_iff.mpr
          ⟨(Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr
            (Matrix.isOrthonormalCols_iff.mp (by
              by_cases hf : fB
              · simpa [flipB, hf] using isOrthonormalCols_colFlip0 hB
              · simpa [flipB, hf] using hB)), hB_flip_det⟩
      obtain ⟨x₀, hON₀, hne₀, hx₀⟩ :=
        h_eq rfl dA dB (hAdet.imp id fun h ↦ ⟨hpos, h⟩) (hBdet.imp id fun h ↦ ⟨hpos, h⟩)
      obtain ⟨hx₀A, hx₀B⟩ := hx₀ rfl
      have hQ₀A_det : (flipA x₀.1).det = 1 := by
        rcases hAdet with h1 | h1
        · have hf : fA = false := by simp [fA, h1]
          simp [flipA, hf, hx₀A, dA, h1]
        · have hf : fA = true := by simp [fA, h1]; norm_num
          simp [flipA, hf, det_colFlip0 hpos, hx₀A, dA, h1]
      have hQ₀B_det : (flipB x₀.2.1).det = 1 := by
        rcases hBdet with h1 | h1
        · have hf : fB = false := by simp [fB, h1]
          simp [flipB, hf, hx₀B, dB, h1]
        · have hf : fB = true := by simp [fB, h1]; norm_num
          simp [flipB, hf, det_colFlip0 hpos, hx₀B, dB, h1]
      let Q₀₁ : Matrix.specialOrthogonalGroup (Fin r) ℝ :=
        ⟨flipA x₀.1, Matrix.mem_specialOrthogonalGroup_iff.mpr
          ⟨(Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr
            (Matrix.isOrthonormalCols_iff.mp (by
              by_cases hf : fA
              · simpa [flipA, hf] using isOrthonormalCols_colFlip0 hON₀.left
              · simpa [flipA, hf] using hON₀.left)), hQ₀A_det⟩⟩
      let Q₀₂ : Matrix.specialOrthogonalGroup (Fin r) ℝ :=
        ⟨flipB x₀.2.1, Matrix.mem_specialOrthogonalGroup_iff.mpr
          ⟨(Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr
            (Matrix.isOrthonormalCols_iff.mp (by
              by_cases hf : fB
              · simpa [flipB, hf] using isOrthonormalCols_colFlip0 hON₀.right
              · simpa [flipB, hf] using hON₀.right)), hQ₀B_det⟩⟩
      let p' := flipFactorPoly fA fB p
      have hSO_hne : ∃ (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin r) ℝ)
          (C' : Matrix (Fin r) (Fin r) ℝ),
          evalFactorPoly p' (truncCols le_rfl Q₁.1, truncCols le_rfl Q₂.1, C') ≠ 0 := by
        refine ⟨Q₀₁, Q₀₂, x₀.2.2, ?_⟩
        rw [truncCols_self, truncCols_self, evalFactorPoly_flipFactorPoly]
        dsimp only [Q₀₁, Q₀₂]
        have h1 : (if fA then colFlip0 (flipA x₀.1) else flipA x₀.1) = x₀.1 := by
          by_cases hf : fA <;> simp [flipA, hf, colFlip0_colFlip0]
        have h2 : (if fB then colFlip0 (flipB x₀.2.1) else flipB x₀.2.1) = x₀.2.1 := by
          by_cases hf : fB <;> simp [flipB, hf, colFlip0_colFlip0]
        simpa [h1, h2] using hne₀
      have hSO_dense := (isOpen_dense_evalFactorPoly_specialOrthogonal le_rfl hSO_hne).2
      let ψ : Matrix.specialOrthogonalGroup (Fin r) ℝ ×
          Matrix.specialOrthogonalGroup (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ →
          StiefelFactorSet r r :=
        fun z ↦ ⟨(flipA z.1.1, flipB z.2.1.1, z.2.2),
          assumpON_iff.mpr ⟨by
              have hz := isOrthonormalCols_truncCols le_rfl
                (Matrix.mem_specialOrthogonalGroup_iff.mp z.1.2).1
              rw [truncCols_self] at hz
              by_cases hf : fA
              · simpa [flipA, hf] using isOrthonormalCols_colFlip0 hz
              · simpa [flipA, hf] using hz,
            by
              have hz := isOrthonormalCols_truncCols le_rfl
                (Matrix.mem_specialOrthogonalGroup_iff.mp z.2.1.2).1
              rw [truncCols_self] at hz
              by_cases hf : fB
              · simpa [flipB, hf] using isOrthonormalCols_colFlip0 hz
              · simpa [flipB, hf] using hz⟩⟩
      have hψ : Continuous ψ := by
        have hcA : Continuous flipA := by
          by_cases hf : fA
          · simp only [flipA, hf, ↓reduceIte]; exact continuous_colFlip0
          · simp only [flipA, hf]; exact continuous_id
        have hcB : Continuous flipB := by
          by_cases hf : fB
          · simp only [flipB, hf, ↓reduceIte]; exact continuous_colFlip0
          · simp only [flipB, hf]; exact continuous_id
        exact Continuous.subtype_mk
          ((hcA.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            ((hcB.comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_snd))).prodMk
              (continuous_snd.comp continuous_snd))) _
      have hpre_ne : (ψ ⁻¹' U).Nonempty := by
        refine ⟨(⟨flipA A, hA_flip_orth⟩, ⟨flipB B, hB_flip_orth⟩, C), ?_⟩
        change ψ _ ∈ U
        have hA' : flipA (flipA A) = A := by
          by_cases hf : fA <;> simp [flipA, hf, colFlip0_colFlip0]
        have hB' : flipB (flipB B) = B := by
          by_cases hf : fB <;> simp [flipB, hf, colFlip0_colFlip0]
        simpa [ψ, hA', hB'] using hxU
      obtain ⟨z', hz'U, hz'nz⟩ := hSO_dense.inter_open_nonempty (ψ ⁻¹' U) (hUo.preimage hψ) hpre_ne
      refine ⟨ψ z', hz'U, ?_⟩
      change evalFactorPoly p' (truncCols le_rfl z'.1.1, truncCols le_rfl z'.2.1.1, z'.2.2) ≠ 0
        at hz'nz
      rw [truncCols_self, truncCols_self, evalFactorPoly_flipFactorPoly] at hz'nz
      simpa [ψ, flipA, flipB] using hz'nz

/-- Convenient sign-flip Stiefel genericity lemma: if `(A₀, B₀)` satisfies `AssumpON` and for each
sign-flip pair `(fA, fB) ∈ Bool × Bool` there exists `C'` making `evalFactorPoly p ≠ 0`, then
`evalFactorPoly p ≠ 0` is generic on `StiefelFactorSet n r` for every `r ≤ n`. -/
theorem isGenericOnStiefel_evalFactorPoly_ne_zero_of_flip {n r : ℕ} (hr : r ≤ n)
    {p : MvPolynomial (FactorVar n r) ℝ} {A₀ B₀ : Matrix (Fin n) (Fin r) ℝ}
    (hON₀ : AssumpON A₀ B₀)
    (hflip : ∀ fA fB : Bool, ∃ C₀ : Matrix (Fin n) (Fin r) ℝ,
      evalFactorPoly p
        (if fA then colFlip0 A₀ else A₀, if fB then colFlip0 B₀ else B₀, C₀) ≠ 0) :
    IsGenericOnStiefel n r (fun x ↦ evalFactorPoly p x ≠ 0) := by
  refine isGenericOnStiefel_evalFactorPoly_ne_zero hr ?_ ?_
  · intro _
    obtain ⟨C₀, hC₀⟩ := hflip false false
    exact ⟨(A₀, B₀, C₀), hON₀, by simpa using hC₀⟩
  · intro hn dA dB hdA hdB
    subst hn
    have hAdet : A₀.det = 1 ∨ A₀.det = -1 := by
      have h1 := congrArg Matrix.det (Matrix.isOrthonormalCols_iff.mp hON₀.left)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      exact mul_self_eq_one_iff.mp h1
    have hBdet : B₀.det = 1 ∨ B₀.det = -1 := by
      have h1 := congrArg Matrix.det (Matrix.isOrthonormalCols_iff.mp hON₀.right)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      exact mul_self_eq_one_iff.mp h1
    let fA : Bool := decide (A₀.det ≠ dA)
    let fB : Bool := decide (B₀.det ≠ dB)
    obtain ⟨C₀, hC₀⟩ := hflip fA fB
    let A₁ := if fA then colFlip0 A₀ else A₀
    let B₁ := if fB then colFlip0 B₀ else B₀
    have hA₁_orth : A₁.IsOrthonormalCols := by
      by_cases hf : fA
      · simp only [A₁, hf, ↓reduceIte]; exact isOrthonormalCols_colFlip0 hON₀.left
      · simp only [A₁, hf]; exact hON₀.left
    have hB₁_orth : B₁.IsOrthonormalCols := by
      by_cases hf : fB
      · simp only [B₁, hf, ↓reduceIte]; exact isOrthonormalCols_colFlip0 hON₀.right
      · simp only [B₁, hf]; exact hON₀.right
    have hA₁_det : A₁.det = dA := by
      by_cases hf : fA
      · have hne : A₀.det ≠ dA := of_decide_eq_true (by simpa [fA] using hf)
        rcases hAdet with h1 | h1 <;> rcases hdA with h2 | ⟨hpos, h2⟩
        · exact absurd (h1.trans h2.symm) hne
        · simp [A₁, hf, det_colFlip0 hpos, h1, h2]
        · have hpos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
            subst hr0; simp at h1; norm_num at h1
          simp [A₁, hf, det_colFlip0 hpos, h1, h2]
        · exact absurd (h1.trans h2.symm) hne
      · have heq : A₀.det = dA := not_not.mp (of_decide_eq_false (by simpa [fA] using hf))
        simp [A₁, hf, heq]
    have hB₁_det : B₁.det = dB := by
      by_cases hf : fB
      · have hne : B₀.det ≠ dB := of_decide_eq_true (by simpa [fB] using hf)
        rcases hBdet with h1 | h1 <;> rcases hdB with h2 | ⟨hpos, h2⟩
        · exact absurd (h1.trans h2.symm) hne
        · simp [B₁, hf, det_colFlip0 hpos, h1, h2]
        · have hpos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
            subst hr0; simp at h1; norm_num at h1
          simp [B₁, hf, det_colFlip0 hpos, h1, h2]
        · exact absurd (h1.trans h2.symm) hne
      · have heq : B₀.det = dB := not_not.mp (of_decide_eq_false (by simpa [fB] using hf))
        simp [B₁, hf, heq]
    exact ⟨(A₁, B₁, C₀), assumpON_iff.mpr ⟨hA₁_orth, hB₁_orth⟩, hC₀,
      fun _ ↦ ⟨hA₁_det, hB₁_det⟩⟩

end CayleyLifting

/-! ### 5. Full-column-rank minor witness characterization -/

section SubmatrixMinor

/-- A rectangular matrix `M : Matrix m n ℝ` has injective `mulVec` map if and only if there is
an injective row selection `e : n → m` whose square submatrix `M.submatrix e id` has nonzero
determinant. -/
theorem mulVec_injective_iff_exists_submatrix_det_ne_zero
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    Function.Injective M.mulVec ↔
      ∃ e : n → m, Function.Injective e ∧ (M.submatrix e id).det ≠ 0 := by
  classical
  have : Fintype m := Fintype.ofFinite m
  constructor
  · intro hM
    have hrank : M.rank = Fintype.card n := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hM, Module.finrank_fintype_fun_eq_card ℝ]
    have htrank : Mᵀ.rank = Fintype.card n := by
      rw [Matrix.rank_transpose, hrank]
    have hrange_top : LinearMap.range Mᵀ.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.rank, htrank, Module.finrank_fintype_fun_eq_card ℝ]
    have hspan : Submodule.span ℝ (Set.range (fun i : m ↦ M i)) = ⊤ := by
      rw [eq_top_iff, ← hrange_top]
      rintro y ⟨w, rfl⟩
      have hsum : Mᵀ.mulVecLin w = ∑ i : m, w i • M i := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range (fun i : m ↦ M i))
    have hb_top : Submodule.span ℝ b = ⊤ := hb_span.trans hspan
    let B : Module.Basis b ℝ (n → ℝ) :=
      Module.Basis.mk hb_li (by simpa [Subtype.range_coe_subtype] using hb_top.ge)
    have : Fintype b := Set.Finite.fintype ((Set.finite_range (fun i : m ↦ M i)).subset hb_sub)
    have hcard : Fintype.card b = Fintype.card n := by
      have hfb := Module.finrank_eq_card_basis B
      rw [Module.finrank_fintype_fun_eq_card ℝ] at hfb
      exact hfb.symm
    let eqv : n ≃ b := (Fintype.equivOfCardEq hcard).symm
    let e : n → m := fun k ↦ Classical.choose (hb_sub (eqv k).2)
    have he_eq : ∀ k : n, M (e k) = (eqv k).1 :=
      fun k ↦ Classical.choose_spec (hb_sub (eqv k).2)
    have he_inj : Function.Injective e := by
      intro k₁ k₂ hk
      apply eqv.injective
      apply Subtype.ext
      rw [← he_eq k₁, ← he_eq k₂, hk]
    refine ⟨e, he_inj, ?_⟩
    let M₀ : Matrix n n ℝ := M.submatrix e id
    have hrows_li : LinearIndependent ℝ (fun k : n ↦ M₀ k) := by
      have hB_li : LinearIndependent ℝ (fun k : n ↦ B (eqv k)) :=
        B.linearIndependent.comp eqv eqv.injective
      convert hB_li using 1
      ext k j
      simp [M₀, Matrix.submatrix_apply, he_eq, B, Module.Basis.mk_apply]
    have hcols_li : LinearIndependent ℝ M₀ᵀ.col := hrows_li
    have hinj_tr : Function.Injective M₀ᵀ.mulVec := Matrix.mulVec_injective_iff.mpr hcols_li
    have hunit_tr : IsUnit M₀ᵀ := Matrix.mulVec_injective_iff_isUnit.mp hinj_tr
    have hdet_tr : M₀ᵀ.det ≠ 0 := (M₀ᵀ.isUnit_iff_isUnit_det.mp hunit_tr).ne_zero
    rw [Matrix.det_transpose] at hdet_tr
    exact hdet_tr
  · rintro ⟨e, _, hdet⟩ x y hxy
    have hunit : IsUnit (M.submatrix e id) :=
      (M.submatrix e id).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj : Function.Injective (M.submatrix e id).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr hunit
    apply hinj
    ext k
    have hk := congrFun hxy (e k)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hk

end SubmatrixMinor

end Papers.arxiv_2102_09661
