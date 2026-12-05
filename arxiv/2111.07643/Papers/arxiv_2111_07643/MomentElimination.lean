module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_2111_07643.NetworkCTMC

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Truncated Block Hierarchy, Conservation Elimination, and Closed Substitution

Formalization of Section `\ref{sec:QE}` (`\eqref{eq:xdotblock}`–`\eqref{eq:xdotsubcons2}`) and
Section `\ref{sec:Closure-scheme}` (`\eqref{eq:xdotsubconscl}`) from Bert Wuyts and Jan Sieber,
*"Mean-field models of dynamics on networks via moment closure: an automated procedure"*
(`arXiv:2111.07643`).

## Main declarations

* `Papers.arxiv_2111_07643.BlockHierarchy`, `BlockHierarchy.diagMatrix`,
  `BlockHierarchy.upperMatrix`, `BlockHierarchy.fullMatrix`, `hasDerivAt_blockHierarchy`
* `Papers.arxiv_2111_07643.EliminationMap`, `EliminationMap.id`, `EliminationMap.apply`,
  `hasDerivAt_eliminated_sub`, `hasDerivAt_eliminated`, `hasDerivAt_eliminated_closed`
* `Papers.arxiv_2111_07643.sisOrderOneDim`, `sisOrderOneHierarchy`, `sisOrderOneElimination`,
  `sisOrderOneBlockVec`, `sisOrderOne_elimination_witness`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:QE}` (`\eqref{eq:xdotblock}`, `\eqref{eq:subcons}`,
    `\eqref{eq:xdotsubcons1}`, `\eqref{eq:xdotsubcons2}`): `BlockHierarchy`,
    `hasDerivAt_blockHierarchy`, `EliminationMap`, `hasDerivAt_eliminated_sub`,
    `hasDerivAt_eliminated`, `sisOrderOne_elimination_witness`.
  - Section `\ref{sec:Closure-scheme}` (`\eqref{eq:xdotsubconscl}`):
    `hasDerivAt_eliminated_closed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open Matrix

section TruncationAndElimination

/-- Block-upper-bidiagonal coefficient matrices for a moment hierarchy truncated at order `k`
(`\eqref{eq:xdotblock}`). -/
structure BlockHierarchy (k : ℕ) where
  /-- Number of motif variables at each order `0, ..., k` (orders `1, ..., k + 1`). -/
  dim : Fin (k + 1) → ℕ
  /-- Same-order coefficient matrix `Q_m` at order `m`. -/
  Qdiag : ∀ m : Fin k, Matrix (Fin (dim m.castSucc)) (Fin (dim m.castSucc)) ℝ
  /-- Next-order coupling matrix `Q_{m, m+1}` from order `m + 1` to order `m`. -/
  Qupper : ∀ m : Fin k, Matrix (Fin (dim m.castSucc)) (Fin (dim m.succ)) ℝ

/-- Combined block-bidiagonal square matrix `Q_{1..k, 1..k}` (`\eqref{eq:xdotblock}`). -/
def BlockHierarchy.diagMatrix {k : ℕ} (h : BlockHierarchy k) :
    Matrix (Σ m : Fin k, Fin (h.dim m.castSucc)) (Σ m : Fin k, Fin (h.dim m.castSucc)) ℝ :=
  Matrix.of fun p q ↦
    if hpq : q.1 = p.1 then
      h.Qdiag p.1 p.2 (Fin.cast (congrArg (fun m ↦ h.dim m.castSucc) hpq) q.2)
    else if hsucc : q.1.1 = p.1.1 + 1 then
      h.Qupper p.1 p.2 (Fin.cast (congrArg h.dim (Fin.ext hsucc)) q.2)
    else 0

/-- Coupling matrix `Q_{1..k, k+1}` from the `(k + 1)`-th block (`\eqref{eq:xdotblock}`). -/
def BlockHierarchy.upperMatrix {k : ℕ} (h : BlockHierarchy k) :
    Matrix (Σ m : Fin k, Fin (h.dim m.castSucc)) (Fin (h.dim (Fin.last k))) ℝ :=
  Matrix.of fun p q ↦
    if hlast : p.1.1 + 1 = k then
      h.Qupper p.1 p.2 (Fin.cast (congrArg h.dim (Fin.ext hlast.symm)) q)
    else 0

/-- Full truncated block matrix `[Q_{1..k, 1..k} | Q_{1..k, k+1}]` (`\eqref{eq:xdotblock}`). -/
def BlockHierarchy.fullMatrix {k : ℕ} (h : BlockHierarchy k) :
    Matrix (Σ m : Fin k, Fin (h.dim m.castSucc))
      ((Σ m : Fin k, Fin (h.dim m.castSucc)) ⊕ Fin (h.dim (Fin.last k))) ℝ :=
  Matrix.fromCols h.diagMatrix h.upperMatrix

private lemma sum_fin_cast_mul {k : ℕ} (dim : Fin (k + 1) → ℕ)
    (v : ∀ m : Fin (k + 1), Fin (dim m) → ℝ) {r s : Fin (k + 1)} (hrs : r = s)
    (g : Fin (dim s) → ℝ) :
    (∑ j : Fin (dim r), g (Fin.cast (congrArg dim hrs) j) * v r j) =
      ∑ j : Fin (dim s), g j * v s j := by subst hrs; simp

/-- Blockwise evaluation of `h.diagMatrix *ᵥ v_{1..k} + h.upperMatrix *ᵥ v_{k+1}`. -/
theorem BlockHierarchy.diagMatrix_mulVec_add_upperMatrix_mulVec {k : ℕ} (h : BlockHierarchy k)
    (v : ∀ m : Fin (k + 1), Fin (h.dim m) → ℝ) (m : Fin k) (i : Fin (h.dim m.castSucc)) :
    (h.diagMatrix *ᵥ (fun p ↦ v p.1.castSucc p.2) +
        h.upperMatrix *ᵥ v (Fin.last k)) ⟨m, i⟩ =
      (h.Qdiag m *ᵥ v m.castSucc + h.Qupper m *ᵥ v m.succ) i := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, BlockHierarchy.diagMatrix,
    BlockHierarchy.upperMatrix, Matrix.of_apply, Fintype.sum_sigma]
  have hdiag :
      (∑ m' : Fin k, ∑ j : Fin (h.dim m'.castSucc),
        (if hpq : m' = m then
          h.Qdiag m i (Fin.cast (congrArg (fun r ↦ h.dim r.castSucc) hpq) j)
        else if hsucc : m'.1 = m.1 + 1 then
          h.Qupper m i (Fin.cast (congrArg h.dim (Fin.ext hsucc)) j)
        else 0) * v m'.castSucc j) =
      (∑ j : Fin (h.dim m.castSucc), h.Qdiag m i j * v m.castSucc j) +
        (if hlt : m.1 + 1 < k then
          ∑ j : Fin (h.dim m.succ), h.Qupper m i j * v m.succ j
        else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by simp only [↓reduceDIte, Fin.cast_refl, id_eq]
    · by_cases hlt : m.1 + 1 < k
      · simp only [hlt, ↓reduceDIte]
        let m₁ : Fin k := ⟨m.1 + 1, hlt⟩
        have hm₁_mem : m₁ ∈ Finset.univ.erase m :=
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [m₁]), Finset.mem_univ _⟩
        rw [Finset.sum_eq_single m₁]
        · have hne : ¬ m₁ = m := Fin.ne_of_val_ne (by simp [m₁])
          simp only [hne, ↓reduceDIte, show m₁.1 = m.1 + 1 from rfl]
          exact sum_fin_cast_mul h.dim v (Fin.ext rfl) (fun j ↦ h.Qupper m i j)
        · intro m' _ hne1
          have hs' : ¬ m'.1 = m.1 + 1 := fun h1 ↦ hne1 (Fin.ext h1)
          split_ifs <;> simp_all
        · exact fun habs ↦ absurd hm₁_mem habs
      · simp only [hlt, ↓reduceDIte]
        refine Finset.sum_eq_zero fun m' hm' ↦ ?_
        have hm'_ne : m' ≠ m := (Finset.mem_erase.mp hm').1
        have hs' : ¬ m'.1 = m.1 + 1 := fun h1 ↦ hlt (h1 ▸ m'.isLt)
        simp [hm'_ne, hs']
  have hup :
      (∑ j : Fin (h.dim (Fin.last k)),
        (if hlast : m.1 + 1 = k then
          h.Qupper m i (Fin.cast (congrArg h.dim (Fin.ext hlast.symm)) j)
        else 0) * v (Fin.last k) j) =
      if m.1 + 1 = k then ∑ j : Fin (h.dim m.succ), h.Qupper m i j * v m.succ j else 0 := by
    by_cases hlast : m.1 + 1 = k
    · simp only [hlast, ↓reduceDIte, ↓reduceIte]
      exact sum_fin_cast_mul h.dim v (Fin.ext hlast.symm) (fun j ↦ h.Qupper m i j)
    · simp [hlast]
  rw [hdiag, hup]
  by_cases hlast : m.1 + 1 = k
  · simp [hlast]
  · simp [hlast, Nat.lt_of_le_of_ne m.isLt hlast]

/-- **Truncated block-bidiagonal hierarchy ODE (`\eqref{eq:xdotblock}`)**: stacking block-level
equations yields `ẋ_{1..k} = [Q_{1..k, 1..k} | Q_{1..k, k+1}] *ᵥ [x_{1..k}; x_{k+1}]`. -/
theorem hasDerivAt_blockHierarchy {k : ℕ} (h : BlockHierarchy k)
    (x : ℝ → ∀ m : Fin (k + 1), Fin (h.dim m) → ℝ) (t₀ : ℝ)
    (hx : ∀ (m : Fin k) (i : Fin (h.dim m.castSucc)),
      HasDerivAt (fun t ↦ x t m.castSucc i)
        ((h.Qdiag m *ᵥ x t₀ m.castSucc + h.Qupper m *ᵥ x t₀ m.succ) i) t₀) :
    ∀ p : Σ m : Fin k, Fin (h.dim m.castSucc),
      HasDerivAt (fun t ↦ x t p.1.castSucc p.2)
        ((h.fullMatrix *ᵥ Sum.elim (fun q ↦ x t₀ q.1.castSucc q.2) (x t₀ (Fin.last k))) p) t₀ := by
  rintro ⟨m, i⟩
  rw [BlockHierarchy.fullMatrix, Matrix.fromCols_mulVec_sumElim,
    h.diagMatrix_mulVec_add_upperMatrix_mulVec]
  exact hx m i

/-- Affine substitution map `x = E *ᵥ x̃ + c` (`\eqref{eq:subcons}`) eliminating redundant
coordinates outside `keep : I' ↪ I`. -/
@[ext]
structure EliminationMap (I I' : Type*) [Fintype I'] where
  /-- Embedding of retained coordinates `I'` into full coordinates `I`. -/
  keep : I' ↪ I
  /-- Linear dependence matrix `E : Matrix I I' ℝ`. -/
  E : Matrix I I' ℝ
  /-- Constant vector `c : I → ℝ` from conservation relations. -/
  c : I → ℝ
  /-- Retained rows of `E` have `1` on the retained diagonal coordinate. -/
  E_keep_self : ∀ j : I', E (keep j) j = 1
  /-- Retained rows of `E` vanish off the retained diagonal coordinate. -/
  E_keep_ne : ∀ ⦃j j' : I'⦄, j ≠ j' → E (keep j) j' = 0
  /-- Retained entries of `c` vanish. -/
  c_keep : ∀ j : I', c (keep j) = 0

/-- Identity elimination map when no coordinates are substituted. -/
def EliminationMap.id (I : Type*) [Fintype I] [DecidableEq I] : EliminationMap I I where
  keep := Function.Embedding.refl I
  E := 1
  c := 0
  E_keep_self j := by change (1 : Matrix I I ℝ) j j = 1; exact Matrix.one_apply_eq j
  E_keep_ne _ _ h := Matrix.one_apply_ne h
  c_keep _ := rfl

@[simp]
theorem EliminationMap.id_E (I : Type*) [Fintype I] [DecidableEq I] :
    (EliminationMap.id I).E = 1 := rfl

@[simp]
theorem EliminationMap.id_c (I : Type*) [Fintype I] [DecidableEq I] :
    (EliminationMap.id I).c = 0 := rfl

/-- Evaluate the affine reconstruction `E *ᵥ x̃ + c` (`\eqref{eq:subcons}`). -/
def EliminationMap.apply {I I' : Type*} [Fintype I'] (elim : EliminationMap I I')
    (xTilde : I' → ℝ) : I → ℝ := elim.E *ᵥ xTilde + elim.c

/-- Definitional expansion of `EliminationMap.apply`. -/
theorem EliminationMap.apply_def {I I' : Type*} [Fintype I'] (elim : EliminationMap I I')
    (xTilde : I' → ℝ) : elim.apply xTilde = elim.E *ᵥ xTilde + elim.c := rfl

@[simp]
theorem EliminationMap.id_apply {I : Type*} [Fintype I] [DecidableEq I] (xTilde : I → ℝ) :
    (EliminationMap.id I).apply xTilde = xTilde := by
  rw [EliminationMap.apply_def, EliminationMap.id_E, EliminationMap.id_c, Matrix.one_mulVec,
    add_zero]

@[simp]
theorem EliminationMap.apply_keep {I I' : Type*} [Fintype I'] (elim : EliminationMap I I')
    (xTilde : I' → ℝ) (j : I') : elim.apply xTilde (elim.keep j) = xTilde j := by
  classical
  rw [EliminationMap.apply_def, Pi.add_apply, elim.c_keep j, add_zero, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single j (fun j' _ hj' ↦ by rw [elim.E_keep_ne hj'.symm, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ j) h),
    elim.E_keep_self, one_mul]

/-- **Substituted reduced moment ODE (`\eqref{eq:xdotsubcons1}`)**: restricting rows to
`elim.keep` and substituting `x = E *ᵥ x̃ + c`. -/
theorem hasDerivAt_eliminated_sub {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J]
    [Fintype J'] (elim : EliminationMap I I') (elimNext : EliminationMap J J')
    (Q : Matrix I I ℝ) (Qnext : Matrix I J ℝ)
    (x : ℝ → I → ℝ) (xTilde : ℝ → I' → ℝ) (xNext : J → ℝ) (xNextTilde : J' → ℝ) (t₀ : ℝ)
    (hsub : ∀ t, x t = elim.apply (xTilde t))
    (hsubNext : xNext = elimNext.apply xNextTilde)
    (hderiv : ∀ i : I, HasDerivAt (fun t ↦ x t i) ((Q *ᵥ x t₀ + Qnext *ᵥ xNext) i) t₀) :
    ∀ j : I',
      HasDerivAt (fun t ↦ xTilde t j)
        ((Q.submatrix elim.keep _root_.id *ᵥ (elim.E *ᵥ xTilde t₀ + elim.c) +
            Qnext.submatrix elim.keep _root_.id *ᵥ
              (elimNext.E *ᵥ xNextTilde + elimNext.c)) j) t₀ := by
  intro j
  have hfun : (fun t ↦ x t (elim.keep j)) = (fun t ↦ xTilde t j) := by
    ext t; rw [hsub t, elim.apply_keep]
  have hd := hderiv (elim.keep j)
  rw [hfun, hsub t₀, hsubNext, elim.apply_def, elimNext.apply_def] at hd
  simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hd

/-- **Affinely reduced moment ODE (`\eqref{eq:xdotsubcons2}`)**: block-matrix plus constant form
`Q' *ᵥ [x̃; x̃_{k+1}] + c̃`. -/
theorem hasDerivAt_eliminated {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J]
    [Fintype J'] (elim : EliminationMap I I') (elimNext : EliminationMap J J')
    (Q : Matrix I I ℝ) (Qnext : Matrix I J ℝ)
    (x : ℝ → I → ℝ) (xTilde : ℝ → I' → ℝ) (xNext : J → ℝ) (xNextTilde : J' → ℝ) (t₀ : ℝ)
    (hsub : ∀ t, x t = elim.apply (xTilde t))
    (hsubNext : xNext = elimNext.apply xNextTilde)
    (hderiv : ∀ i : I, HasDerivAt (fun t ↦ x t i) ((Q *ᵥ x t₀ + Qnext *ᵥ xNext) i) t₀) :
    let Qtilde := Q.submatrix elim.keep _root_.id
    let QnextTilde := Qnext.submatrix elim.keep _root_.id
    let Q' : Matrix I' (I' ⊕ J') ℝ :=
      Matrix.fromCols (Qtilde * elim.E) (QnextTilde * elimNext.E)
    let cTilde : I' → ℝ := Qtilde *ᵥ elim.c + QnextTilde *ᵥ elimNext.c
    ∀ j : I',
      HasDerivAt (fun t ↦ xTilde t j)
        ((Q' *ᵥ Sum.elim (xTilde t₀) xNextTilde + cTilde) j) t₀ := by
  intro Qtilde QnextTilde Q' cTilde j
  have hd := hasDerivAt_eliminated_sub elim elimNext Q Qnext x xTilde xNext xNextTilde t₀
    hsub hsubNext hderiv j
  have hrhs :
      (Qtilde *ᵥ (elim.E *ᵥ xTilde t₀ + elim.c) +
          QnextTilde *ᵥ (elimNext.E *ᵥ xNextTilde + elimNext.c)) j =
        (Q' *ᵥ Sum.elim (xTilde t₀) xNextTilde + cTilde) j := by
    rw [Matrix.fromCols_mulVec_sumElim]
    simp only [Pi.add_apply, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, cTilde]; ring
  rwa [hrhs] at hd

/-- **Closed eliminated moment ODE (`\eqref{eq:xdotsubconscl}`)**: substituting a closure map
`xNextTilde = f̃(x̃ t₀)` into `\eqref{eq:xdotsubcons2}` yields the autonomous closed system
`ẋ̃ = Q' *ᵥ [x̃; f̃(x̃)] + c̃`. -/
theorem hasDerivAt_eliminated_closed {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J]
    [Fintype J'] (elim : EliminationMap I I') (elimNext : EliminationMap J J')
    (Q : Matrix I I ℝ) (Qnext : Matrix I J ℝ)
    (x : ℝ → I → ℝ) (xTilde : ℝ → I' → ℝ) (xNext : J → ℝ) (fTilde : (I' → ℝ) → J' → ℝ) (t₀ : ℝ)
    (hsub : ∀ t, x t = elim.apply (xTilde t))
    (hclose : xNext = elimNext.apply (fTilde (xTilde t₀)))
    (hderiv : ∀ i : I, HasDerivAt (fun t ↦ x t i) ((Q *ᵥ x t₀ + Qnext *ᵥ xNext) i) t₀) :
    let Qtilde := Q.submatrix elim.keep _root_.id
    let QnextTilde := Qnext.submatrix elim.keep _root_.id
    let Q' : Matrix I' (I' ⊕ J') ℝ :=
      Matrix.fromCols (Qtilde * elim.E) (QnextTilde * elimNext.E)
    let cTilde : I' → ℝ := Qtilde *ᵥ elim.c + QnextTilde *ᵥ elimNext.c
    ∀ j : I',
      HasDerivAt (fun t ↦ xTilde t j)
        ((Q' *ᵥ Sum.elim (xTilde t₀) (fTilde (xTilde t₀)) + cTilde) j) t₀ :=
  hasDerivAt_eliminated elim elimNext Q Qnext x xTilde xNext (fTilde (xTilde t₀)) t₀
    hsub hclose hderiv

/-- Dimension profile `(2, 4)` for order-1 SIS variables `([S], [I])` and order-2 pairs
`([SS], [IS], [SI], [II])`. -/
def sisOrderOneDim : Fin 2 → ℕ
  | 0 => 2
  | 1 => 4

/-- Concrete non-degenerate SIS order-1 hierarchy (`k = 1`, `dim = sisOrderOneDim`). -/
def sisOrderOneHierarchy (β γ : ℝ) : BlockHierarchy 1 where
  dim := sisOrderOneDim
  Qdiag _ := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then γ else if i.1 = 1 ∧ j.1 = 1 then -γ else 0
  Qupper _ := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then -β else if i.1 = 1 ∧ j.1 = 1 then β else 0

/-- Concrete SIS order-1 conservation elimination (`[S] = N - [I]`), retaining index `1` (`[I]`).
-/
def sisOrderOneElimination (N : ℝ) : EliminationMap (Fin 2) (Fin 1) where
  keep := ⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩
  E := Matrix.of fun i _ ↦ if i.1 = 0 then -1 else 1
  c := ![N, 0]
  E_keep_self j := by fin_cases j; change (if (1 : Fin 2).1 = 0 then (-1 : ℝ) else 1) = 1; simp
  E_keep_ne j j' h := absurd (Subsingleton.elim j j') h
  c_keep j := by fin_cases j; rfl

/-- Dependent block-vector pairing order-1 counts `x : Fin 2 → ℝ` and order-2 counts
`xNext : Fin 4 → ℝ` for any `dim : Fin 2 → ℕ` with `dim 0 = 2` and `dim 1 = 4`. -/
def sisOrderOneBlockVec (dim : Fin 2 → ℕ) (h0 : dim 0 = 2) (h1 : dim 1 = 4)
    (x : Fin 2 → ℝ) (xNext : Fin 4 → ℝ) : ∀ m : Fin 2, Fin (dim m) → ℝ
  | ⟨0, _⟩ => fun i ↦ x (Fin.cast h0 i)
  | ⟨1, _⟩ => fun i ↦ xNext (Fin.cast h1 i)

/-- Non-vacuity witness instantiating `BlockHierarchy` and `EliminationMap` on SIS order-1
dynamics (`\eqref{eq:xdotblock}` and `\eqref{eq:xdotsubcons2}`): eliminating `[S] = N - [I]`
recovers `d/dt [I] = -γ [I] + β [IS]`. -/
theorem sisOrderOne_elimination_witness (β γ N : ℝ) (xI xSS xIS xSI xII : ℝ → ℝ) (t₀ : ℝ)
    (hI : HasDerivAt xI (-γ * xI t₀ + β * xIS t₀) t₀) :
    let h := sisOrderOneHierarchy β γ
    let Q1 : Matrix (Fin 2) (Fin 2) ℝ := h.Qdiag 0
    let Q12 : Matrix (Fin 2) (Fin 4) ℝ := h.Qupper 0
    let elim := sisOrderOneElimination N
    let elimNext := EliminationMap.id (Fin 4)
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![N - xI t, xI t]
    let xNext : Fin 4 → ℝ := ![xSS t₀, xIS t₀, xSI t₀, xII t₀]
    let v : ℝ → ∀ m : Fin 2, Fin (h.dim m) → ℝ :=
      fun t ↦ sisOrderOneBlockVec h.dim rfl rfl (x t) xNext
    (∀ t, x t = elim.apply (fun _ ↦ xI t)) ∧
      (∀ i : Fin 2, HasDerivAt (fun t ↦ x t i) ((Q1 *ᵥ x t₀ + Q12 *ᵥ xNext) i) t₀) ∧
      HasDerivAt (fun t ↦ xI t)
        ((Matrix.fromCols (Q1.submatrix elim.keep _root_.id * elim.E)
            (Q12.submatrix elim.keep _root_.id * elimNext.E) *ᵥ
            Sum.elim (fun _ ↦ xI t₀) xNext +
          (Q1.submatrix elim.keep _root_.id *ᵥ elim.c +
            Q12.submatrix elim.keep _root_.id *ᵥ elimNext.c)) 0) t₀ ∧
      (∀ p : Σ m : Fin 1, Fin (h.dim m.castSucc),
        HasDerivAt (fun t ↦ v t p.1.castSucc p.2)
          ((h.fullMatrix *ᵥ Sum.elim (fun q ↦ v t₀ q.1.castSucc q.2)
            (v t₀ (Fin.last 1))) p) t₀) ∧
      (h.fullMatrix *ᵥ Sum.elim (fun q ↦ v t₀ q.1.castSucc q.2) (v t₀ (Fin.last 1)))
        ⟨0, ⟨1, Nat.lt_succ_self 1⟩⟩ = -γ * xI t₀ + β * xIS t₀ := by
  let h := sisOrderOneHierarchy β γ
  let Q1 : Matrix (Fin 2) (Fin 2) ℝ := h.Qdiag 0
  let Q12 : Matrix (Fin 2) (Fin 4) ℝ := h.Qupper 0
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![N - xI t, xI t]
  let xNext : Fin 4 → ℝ := ![xSS t₀, xIS t₀, xSI t₀, xII t₀]
  let v : ℝ → ∀ m : Fin 2, Fin (h.dim m) → ℝ :=
    fun t ↦ sisOrderOneBlockVec h.dim rfl rfl (x t) xNext
  have hQ1 : ∀ i j : Fin 2, Q1 i j =
      if i.1 = 0 ∧ j.1 = 1 then γ else if i.1 = 1 ∧ j.1 = 1 then -γ else 0 := fun _ _ ↦ rfl
  have hQ12 : ∀ i : Fin 2, ∀ j : Fin 4, Q12 i j =
      if i.1 = 0 ∧ j.1 = 1 then -β else if i.1 = 1 ∧ j.1 = 1 then β else 0 := fun _ _ ↦ rfl
  have hx : ∀ i : Fin 2, HasDerivAt (fun t ↦ x t i) ((Q1 *ᵥ x t₀ + Q12 *ᵥ xNext) i) t₀ := by
    intro i; fin_cases i
    · refine (HasDerivAt.sub (hasDerivAt_const t₀ N) hI).congr_deriv ?_
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, hQ1, hQ12, x, xNext]
      ring
    · refine hI.congr_deriv ?_
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, hQ1, hQ12, x, xNext]
  have hsub : ∀ t, x t = (sisOrderOneElimination N).apply (fun _ ↦ xI t) := fun t ↦ by
    ext i; fin_cases i
    · simp [x, sisOrderOneElimination, EliminationMap.apply_def, Matrix.mulVec, dotProduct]; ring
    · simp [x, sisOrderOneElimination, EliminationMap.apply_def, Matrix.mulVec, dotProduct]
  have hsubNext : xNext = (EliminationMap.id (Fin 4)).apply xNext := by
    simp [EliminationMap.apply_def, EliminationMap.id]
  have helim := hasDerivAt_eliminated (sisOrderOneElimination N) (EliminationMap.id (Fin 4))
    Q1 Q12 x (fun t _ ↦ xI t) xNext xNext t₀ hsub hsubNext hx 0
  have hv : ∀ p : Σ m : Fin 1, Fin (h.dim m.castSucc),
      HasDerivAt (fun t ↦ v t p.1.castSucc p.2)
        ((h.fullMatrix *ᵥ Sum.elim (fun q ↦ v t₀ q.1.castSucc q.2)
          (v t₀ (Fin.last 1))) p) t₀ :=
    hasDerivAt_blockHierarchy h v t₀ fun m i ↦ by
      have hm : m = 0 := Fin.eq_zero m; subst hm; exact hx i
  refine ⟨hsub, hx, helim, hv, ?_⟩
  rw [BlockHierarchy.fullMatrix, Matrix.fromCols_mulVec_sumElim,
    h.diagMatrix_mulVec_add_upperMatrix_mulVec]
  change (Q1 *ᵥ x t₀ + Q12 *ᵥ xNext) ⟨1, Nat.lt_succ_self 1⟩ = -γ * xI t₀ + β * xIS t₀
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, hQ1, hQ12, x, xNext]

end TruncationAndElimination

end Papers.arxiv_2111_07643
