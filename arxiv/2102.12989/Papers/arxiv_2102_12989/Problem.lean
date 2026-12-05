module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2102_12989.Spaces

/-!
# Original Problem, Separated Problem, Underlying Graph, and Dimension Analysis

Formalizes Sections 1, 2.1, 2.2, and Remark 2 of Wu, Wang, and Lu (`arXiv:2102.12989`):

1. **Original problem `(1)` (`eq:proboriginal`)**: `OriginalProblem`, `OriginalProblem.InDom`,
   `OriginalProblem.objReal`, `OriginalProblem.IsFeasible`.
2. **Separated problem `(2)` (`eq:prob`)**: `SeparatedProblem`, `SeparatedProblem.InDom`,
   `SeparatedProblem.objReal`, `SeparatedProblem.IsFeasible`, and `toTrivialSeparated`.
3. **Underlying interaction graph (`ssec:graph`)**: `sparseNeighbors`, `sparseGraph`, Cases 1–3
   (`IsValidInteractionGraph`), and `exists_validInteractionGraph`.
4. **Variable dimension analysis (`rem:dimension`)**: `ipluxTotalDim`,
   `ipluxUnseparatedTotalDim`, and `ipluxTotalDim_lt_unseparated_iff`.

## Main declarations

- `Papers.«arxiv-2102.12989».OriginalProblem`,
  `Papers.«arxiv-2102.12989».SeparatedProblem`,
  `Papers.«arxiv-2102.12989».OriginalProblem.toTrivialSeparated`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.sparseNeighbors`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.sparseGraph`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.IsValidInteractionGraph`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.exists_validInteractionGraph`.
- `Papers.«arxiv-2102.12989».ipluxTotalDim`,
  `Papers.«arxiv-2102.12989».ipluxUnseparatedTotalDim`,
  `Papers.«arxiv-2102.12989».ipluxTotalDim_lt_unseparated_iff`.

## Source correspondence

- `eq:proboriginal` (`nonseparable_JL08_arxiv.tex:67-73`): `OriginalProblem`,
  `OriginalProblem.InDom`, `OriginalProblem.objReal`, `OriginalProblem.IsFeasible`.
- `eq:prob` (`nonseparable_JL08_arxiv.tex:147-156`): `SeparatedProblem`,
  `SeparatedProblem.InDom`, `SeparatedProblem.objReal`, `SeparatedProblem.IsFeasible`,
  `OriginalProblem.toTrivialSeparated`.
- `ssec:graph` (`nonseparable_JL08_arxiv.tex:179-216`): `sparseNeighbors`, `sparseGraph`,
  `IsValidInteractionGraph`, `exists_validInteractionGraph`.
- `rem:dimension` (`nonseparable_JL08_arxiv.tex:482-484`): `ipluxTotalDim`,
  `ipluxUnseparatedTotalDim`, `ipluxTotalDim_lt_unseparated_iff`.

## Formalization notes

None. Minor source typos silently resolved: line 156 writes `b` instead of `b_i`;
line 483's unseparated formula omits `v(k)` per Remark 1 (`V_eq = ∅`).
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2102_12989

/-! ### 1. Original Problem `(1)` and Separated Problem `(2)` -/

section Problems

/-- Original composite convex optimization problem `(1)` (`eq:proboriginal`). -/
structure OriginalProblem (V : Type*) (d : V → ℕ) (pBar mBar : ℕ) where
  /-- Smooth local objective component `f_i` at agent `i`. -/
  f : ∀ i : V, EuclideanSpace ℝ (Fin (d i)) → ℝ
  /-- Extended-real nonsmooth local objective component `h_i` at agent `i`. -/
  h : ∀ i : V, EuclideanSpace ℝ (Fin (d i)) → EReal
  /-- Local contribution `\bar{g}_i` to the coupled inequality constraint `(1)`. -/
  gBar : ∀ i : V, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin pBar)
  /-- Local matrix block `\bar{A}_i` in the coupled equality constraint `(1)`. -/
  ABar : ∀ i : V, Matrix (Fin mBar) (Fin (d i)) ℝ
  /-- Global right-hand side vector `\bar{b}` in the coupled equality constraint `(1)`. -/
  bBar : EuclideanSpace ℝ (Fin mBar)

/-- Effective domain predicate `∀ i, x_i ∈ dom(h_i)` for `(1)`. -/
def OriginalProblem.InDom {V : Type*} {d : V → ℕ} {pBar mBar : ℕ}
    (P : OriginalProblem V d pBar mBar) (x : XSpace V d) : Prop :=
  ∀ i : V, P.h i (x i) ≠ ⊤

theorem OriginalProblem.inDom_def {V : Type*} {d : V → ℕ} {pBar mBar : ℕ}
    (P : OriginalProblem V d pBar mBar) (x : XSpace V d) :
    P.InDom x = ∀ i : V, P.h i (x i) ≠ ⊤ := by
  rw [OriginalProblem.InDom]

@[simp, grind =]
theorem OriginalProblem.inDom_iff {V : Type*} {d : V → ℕ} {pBar mBar : ℕ}
    {P : OriginalProblem V d pBar mBar} {x : XSpace V d} :
    P.InDom x ↔ ∀ i : V, P.h i (x i) ≠ ⊤ := by
  rw [OriginalProblem.InDom]

/-- Real objective value on `dom(h)` for `(1)`. -/
noncomputable def OriginalProblem.objReal {V : Type*} [Fintype V] {d : V → ℕ} {pBar mBar : ℕ}
    (P : OriginalProblem V d pBar mBar) (x : XSpace V d) : ℝ :=
  ∑ i : V, (P.f i (x i) + (P.h i (x i)).toReal)

theorem OriginalProblem.objReal_def {V : Type*} [Fintype V] {d : V → ℕ} {pBar mBar : ℕ}
    (P : OriginalProblem V d pBar mBar) (x : XSpace V d) :
    P.objReal x = ∑ i : V, (P.f i (x i) + (P.h i (x i)).toReal) := by
  rw [OriginalProblem.objReal]

/-- Extended-real objective value `∑_{i ∈ V} (f_i(x_i) + h_i(x_i))` for `(1)`. -/
noncomputable def OriginalProblem.obj {V : Type*} [Fintype V] {d : V → ℕ} {pBar mBar : ℕ}
    (P : OriginalProblem V d pBar mBar) (x : XSpace V d) : EReal :=
  ∑ i : V, ((P.f i (x i) : EReal) + P.h i (x i))

/-- Feasibility predicate for problem `(1)`. -/
def OriginalProblem.IsFeasible {V : Type*} [Fintype V] {d : V → ℕ} {pBar mBar : ℕ}
    (P : OriginalProblem V d pBar mBar) (x : XSpace V d) : Prop :=
  P.InDom x ∧
    coordLE (∑ i : V, P.gBar i (x i)) 0 ∧
    (∑ i : V, Matrix.toEuclideanLin (P.ABar i) (x i)) = P.bBar

theorem OriginalProblem.isFeasible_def {V : Type*} [Fintype V] {d : V → ℕ} {pBar mBar : ℕ}
    (P : OriginalProblem V d pBar mBar) (x : XSpace V d) :
    P.IsFeasible x =
      (P.InDom x ∧ coordLE (∑ i : V, P.gBar i (x i)) 0 ∧
        (∑ i : V, Matrix.toEuclideanLin (P.ABar i) (x i)) = P.bBar) := by
  rw [OriginalProblem.IsFeasible]

@[simp, grind =]
theorem OriginalProblem.isFeasible_iff {V : Type*} [Fintype V] {d : V → ℕ} {pBar mBar : ℕ}
    {P : OriginalProblem V d pBar mBar} {x : XSpace V d} :
    P.IsFeasible x ↔ P.InDom x ∧ coordLE (∑ i : V, P.gBar i (x i)) 0 ∧
      (∑ i : V, Matrix.toEuclideanLin (P.ABar i) (x i)) = P.bBar := by
  rw [OriginalProblem.IsFeasible]

/-- Constraint-separated convex optimization problem `(2)` (`eq:prob`, constraints `(2a)`–`(2d)`).
-/
structure SeparatedProblem (V : Type*) [DecidableEq V] (d : V → ℕ)
    (pTilde mTilde : ℕ) (pS mS : V → ℕ) where
  /-- Smooth local objective component `f_i`. -/
  f : ∀ i : V, EuclideanSpace ℝ (Fin (d i)) → ℝ
  /-- Extended-real nonsmooth local objective component `h_i`. -/
  h : ∀ i : V, EuclideanSpace ℝ (Fin (d i)) → EReal
  /-- Local dense-inequality term `g_i` in `(2a)`. -/
  g : ∀ i : V, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin pTilde)
  /-- Local dense-equality matrix block `A_i` in `(2b)`. -/
  A : ∀ i : V, Matrix (Fin mTilde) (Fin (d i)) ℝ
  /-- Local dense-equality target summand `b_i` in `(2b)`. -/
  b : V → EuclideanSpace ℝ (Fin mTilde)
  /-- Index subset `V_{\mathrm{in}}` of sparse inequality constraints `(2c)`. -/
  V_in : Finset V
  /-- Support set `S_{\mathrm{in}}^i` for sparse inequality constraint `i ∈ V_{\mathrm{in}}`. -/
  S_in : V → Finset V
  sIn_clear : ∀ i ∉ V_in, S_in i = ∅
  /-- Local sparse-inequality term `g_{ij}^s` in `(2c)`. -/
  gS : ∀ i j : V, EuclideanSpace ℝ (Fin (d j)) → EuclideanSpace ℝ (Fin (pS i))
  /-- Index subset `V_{\mathrm{eq}}` of sparse equality constraints `(2d)`. -/
  V_eq : Finset V
  /-- Support set `S_{\mathrm{eq}}^i` for sparse equality constraint `i ∈ V_{\mathrm{eq}}`. -/
  S_eq : V → Finset V
  sEq_clear : ∀ i ∉ V_eq, S_eq i = ∅
  /-- Local sparse-equality matrix block `A_{ij}^s` in `(2d)`. -/
  AS : ∀ i j : V, Matrix (Fin (mS i)) (Fin (d j)) ℝ
  /-- Right-hand side vector `b_i^s` of sparse equality constraint `(2d)`. -/
  bS : ∀ i : V, EuclideanSpace ℝ (Fin (mS i))

/-- Effective domain predicate `∀ i, h_i(x_i) ≠ ⊤` (`x_i ∈ dom(h_i)`). -/
def SeparatedProblem.InDom {V : Type*} [DecidableEq V] {d : V → ℕ}
    {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    (P : SeparatedProblem V d pTilde mTilde pS mS) (x : XSpace V d) : Prop :=
  ∀ i : V, P.h i (x i) ≠ ⊤

theorem SeparatedProblem.inDom_def {V : Type*} [DecidableEq V] {d : V → ℕ}
    {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    (P : SeparatedProblem V d pTilde mTilde pS mS) (x : XSpace V d) :
    P.InDom x = ∀ i : V, P.h i (x i) ≠ ⊤ := by
  rw [SeparatedProblem.InDom]

@[simp, grind =]
theorem SeparatedProblem.inDom_iff {V : Type*} [DecidableEq V] {d : V → ℕ}
    {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    {P : SeparatedProblem V d pTilde mTilde pS mS} {x : XSpace V d} :
    P.InDom x ↔ ∀ i : V, P.h i (x i) ≠ ⊤ := by
  rw [SeparatedProblem.InDom]

/-- Real objective function `∑_{i ∈ V} (f_i(x_i) + (h_i(x_i)).toReal)` on `dom(h)` for `(2)`. -/
noncomputable def SeparatedProblem.objReal {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {pTilde mTilde : ℕ} {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)
    (x : XSpace V d) : ℝ :=
  ∑ i : V, (P.f i (x i) + (P.h i (x i)).toReal)

theorem SeparatedProblem.objReal_def {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {pTilde mTilde : ℕ} {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)
    (x : XSpace V d) :
    P.objReal x = ∑ i : V, (P.f i (x i) + (P.h i (x i)).toReal) := by
  rw [SeparatedProblem.objReal]

/-- Feasibility predicate for separated problem `(2)` combining `(2a)`–`(2d)` and `InDom`. -/
def SeparatedProblem.IsFeasible {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {pTilde mTilde : ℕ} {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)
    (x : XSpace V d) : Prop :=
  P.InDom x ∧
    coordLE (∑ i : V, P.g i (x i)) 0 ∧
    (∑ i : V, Matrix.toEuclideanLin (P.A i) (x i)) = ∑ i : V, P.b i ∧
    (∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (x j)) 0) ∧
    (∀ i ∈ P.V_eq, (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (x j)) = P.bS i)

theorem SeparatedProblem.isFeasible_def {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {pTilde mTilde : ℕ} {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)
    (x : XSpace V d) :
    P.IsFeasible x = (P.InDom x ∧
      coordLE (∑ i : V, P.g i (x i)) 0 ∧
      (∑ i : V, Matrix.toEuclideanLin (P.A i) (x i)) = ∑ i : V, P.b i ∧
      (∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (x j)) 0) ∧
      (∀ i ∈ P.V_eq, (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (x j)) = P.bS i)) := by
  rw [SeparatedProblem.IsFeasible]

@[simp, grind =]
theorem SeparatedProblem.isFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {pTilde mTilde : ℕ} {pS mS : V → ℕ} {P : SeparatedProblem V d pTilde mTilde pS mS}
    {x : XSpace V d} :
    P.IsFeasible x ↔ P.InDom x ∧
      coordLE (∑ i : V, P.g i (x i)) 0 ∧
      (∑ i : V, Matrix.toEuclideanLin (P.A i) (x i)) = ∑ i : V, P.b i ∧
      (∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (x j)) 0) ∧
      (∀ i ∈ P.V_eq, (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (x j)) = P.bS i) := by
  rw [SeparatedProblem.IsFeasible]

/-- Trivial (no-separation) embedding of `(1)` into `(2)` with `V_in = ∅` and `V_eq = ∅`. -/
noncomputable def OriginalProblem.toTrivialSeparated {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {pBar mBar : ℕ} (P : OriginalProblem V d pBar mBar) :
    SeparatedProblem V d pBar mBar (fun _ ↦ 0) (fun _ ↦ 0) where
  f := P.f
  h := P.h
  g := P.gBar
  A := P.ABar
  b _ := ((Fintype.card V : ℝ)⁻¹) • P.bBar
  V_in := ∅
  S_in _ := ∅
  sIn_clear _ _ := rfl
  gS _ _ _ := 0
  V_eq := ∅
  S_eq _ := ∅
  sEq_clear _ _ := rfl
  AS _ _ := 0
  bS _ := 0

theorem OriginalProblem.toTrivialSeparated_isFeasible_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {d : V → ℕ} {pBar mBar : ℕ} (P : OriginalProblem V d pBar mBar)
    (x : XSpace V d) :
    P.toTrivialSeparated.IsFeasible x ↔ P.IsFeasible x := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : (∑ _ : V, ((Fintype.card V : ℝ)⁻¹) • P.bBar) = P.bBar := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hcard, one_smul]
  simp [OriginalProblem.toTrivialSeparated, hsum]

theorem OriginalProblem.toTrivialSeparated_objReal {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {pBar mBar : ℕ} (P : OriginalProblem V d pBar mBar)
    (x : XSpace V d) :
    P.toTrivialSeparated.objReal x = P.objReal x := by
  rw [SeparatedProblem.objReal, OriginalProblem.objReal, OriginalProblem.toTrivialSeparated]

end Problems

/-! ### 2. Underlying Interaction Graph (`ssec:graph`) -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sparse neighbor set `N_i^s` (Section 2.2): distinct nodes sharing a sparse inequality or
equality block with `i`. -/
def SeparatedProblem.sparseNeighbors {d : V → ℕ} {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    (P : SeparatedProblem V d pTilde mTilde pS mS) (i : V) : Finset V :=
  Finset.univ.filter fun j ↦ j ≠ i ∧
    (j ∈ P.S_in i ∪ P.S_eq i ∨ i ∈ P.S_in j ∪ P.S_eq j)

@[simp, grind =]
theorem SeparatedProblem.mem_sparseNeighbors_iff {d : V → ℕ} {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    {P : SeparatedProblem V d pTilde mTilde pS mS} {i j : V} :
    j ∈ P.sparseNeighbors i ↔ j ≠ i ∧
      (j ∈ P.S_in i ∪ P.S_eq i ∨ i ∈ P.S_in j ∪ P.S_eq j) := by
  simp [SeparatedProblem.sparseNeighbors]

theorem SeparatedProblem.mem_sparseNeighbors_comm {d : V → ℕ} {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    (P : SeparatedProblem V d pTilde mTilde pS mS) (i j : V) :
    j ∈ P.sparseNeighbors i ↔ i ∈ P.sparseNeighbors j := by
  simp only [mem_sparseNeighbors_iff]
  tauto

/-- Sparse interaction graph `G^s = (V, E^s)` induced by `P.sparseNeighbors`. -/
def SeparatedProblem.sparseGraph {d : V → ℕ} {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    (P : SeparatedProblem V d pTilde mTilde pS mS) : SimpleGraph V where
  Adj i j := j ∈ P.sparseNeighbors i
  symm := ⟨fun i j h ↦ (P.mem_sparseNeighbors_comm i j).1 h⟩
  loopless := ⟨fun _ h ↦ (P.mem_sparseNeighbors_iff.1 h).1 rfl⟩

@[simp, grind =]
theorem SeparatedProblem.sparseGraph_adj {d : V → ℕ} {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    (P : SeparatedProblem V d pTilde mTilde pS mS) (i j : V) :
    P.sparseGraph.Adj i j ↔ j ∈ P.sparseNeighbors i := by
  rw [SeparatedProblem.sparseGraph]

/-- Validity of the underlying interaction graph `G = (V, E)` according to Cases 1–3 of
Section 2.2. -/
def SeparatedProblem.IsValidInteractionGraph {d : V → ℕ} {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    (P : SeparatedProblem V d pTilde mTilde pS mS) (G : SimpleGraph V) : Prop :=
  if P.V_in = ∅ ∧ P.V_eq = ∅ then G.Connected
  else if pTilde = 0 ∧ mTilde = 0 then G = P.sparseGraph
  else P.sparseGraph ≤ G ∧ G.Connected

theorem SeparatedProblem.isValidInteractionGraph_def {d : V → ℕ} {pTilde mTilde : ℕ} {pS mS : V → ℕ}
    (P : SeparatedProblem V d pTilde mTilde pS mS) (G : SimpleGraph V) :
    P.IsValidInteractionGraph G =
      (if P.V_in = ∅ ∧ P.V_eq = ∅ then G.Connected
       else if pTilde = 0 ∧ mTilde = 0 then G = P.sparseGraph
       else P.sparseGraph ≤ G ∧ G.Connected) := by
  rw [SeparatedProblem.IsValidInteractionGraph]

theorem SeparatedProblem.isValidInteractionGraph_sparseGraph_subset {d : V → ℕ} {pTilde mTilde : ℕ}
    {pS mS : V → ℕ} {P : SeparatedProblem V d pTilde mTilde pS mS} {G : SimpleGraph V}
    (hG : P.IsValidInteractionGraph G) : P.sparseGraph ≤ G := by
  rw [isValidInteractionGraph_def] at hG
  split_ifs at hG with h1
  · intro i j hij
    rcases h1 with ⟨h1a, h1b⟩
    rw [sparseGraph_adj, mem_sparseNeighbors_iff] at hij
    have hsi : P.S_in i = ∅ := P.sIn_clear i (by simp [h1a])
    have hse : P.S_eq i = ∅ := P.sEq_clear i (by simp [h1b])
    have hsj : P.S_in j = ∅ := P.sIn_clear j (by simp [h1a])
    have hsje : P.S_eq j = ∅ := P.sEq_clear j (by simp [h1b])
    simp [hsi, hse, hsj, hsje] at hij
  · subst hG; exact le_rfl
  · exact hG.1

theorem SeparatedProblem.isValidInteractionGraph_connected_of_dense {d : V → ℕ} {pTilde mTilde : ℕ}
    {pS mS : V → ℕ} {P : SeparatedProblem V d pTilde mTilde pS mS} {G : SimpleGraph V}
    (hG : P.IsValidInteractionGraph G) (hdense : ¬ (pTilde = 0 ∧ mTilde = 0)) : G.Connected := by
  rw [isValidInteractionGraph_def] at hG
  split_ifs at hG with h1
  · exact hG
  · exact hG.2

/-- Existence of a valid interaction graph for any problem `(2)`. -/
theorem SeparatedProblem.exists_validInteractionGraph [Nonempty V] {d : V → ℕ} {pTilde mTilde : ℕ}
    {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS) :
    ∃ G : SimpleGraph V, P.IsValidInteractionGraph G := by
  by_cases h1 : P.V_in = ∅ ∧ P.V_eq = ∅
  · refine ⟨⊤, ?_⟩
    rw [isValidInteractionGraph_def]
    split_ifs
    exact SimpleGraph.connected_top
  · by_cases h2 : pTilde = 0 ∧ mTilde = 0
    · refine ⟨P.sparseGraph, ?_⟩
      rw [isValidInteractionGraph_def]
      split_ifs
      rfl
    · by_cases hconn : P.sparseGraph.Connected
      · refine ⟨P.sparseGraph, ?_⟩
        rw [isValidInteractionGraph_def]
        split_ifs
        exact ⟨le_rfl, hconn⟩
      · refine ⟨⊤, ?_⟩
        rw [isValidInteractionGraph_def]
        split_ifs
        exact ⟨le_top, SimpleGraph.connected_top⟩

end Graph

/-! ### 3. Remark 2 (`rem:dimension`): IPLUX Variable Dimension Reduction -/

section DimensionAnalysis

/-- Total scalar variable dimension `2 n \tilde{m} + 5 n \tilde{p} + 2 ∑ d_i + ∑_{V_in} p_i`
of IPLUX (`y, v, u, z, q`) in `rem:dimension` (`nonseparable_JL08_arxiv.tex:482-484`). -/
def ipluxTotalDim {V : Type*} [Fintype V] (d : V → ℕ) (pTilde mTilde : ℕ)
    (V_in : Finset V) (pS : V → ℕ) : ℕ :=
  let n := Fintype.card V
  let dimY := n * pTilde + ∑ i : V, d i
  let dimV := n * pTilde + ∑ i : V, d i
  let dimU := n * (mTilde + pTilde)
  let dimZ := n * (mTilde + pTilde)
  let dimQ := n * pTilde + ∑ i ∈ V_in, pS i
  dimY + dimV + dimU + dimZ + dimQ

theorem ipluxTotalDim_eq {V : Type*} [Fintype V] (d : V → ℕ) (pTilde mTilde : ℕ)
    (V_in : Finset V) (pS : V → ℕ) :
    ipluxTotalDim d pTilde mTilde V_in pS =
      2 * Fintype.card V * mTilde + 5 * Fintype.card V * pTilde +
        2 * (∑ i : V, d i) + ∑ i ∈ V_in, pS i := by
  simp only [ipluxTotalDim]
  ring

/-- Total scalar variable dimension when sparse constraints `(2c)` and `(2d)` are merged into
`(2a)` and `(2b)` (omitting `v(k)` per Remark 1 since `V_eq = ∅`). -/
def ipluxUnseparatedTotalDim {V : Type*} [Fintype V] (d : V → ℕ) (pTilde mTilde : ℕ)
    (V_in : Finset V) (pS : V → ℕ) (V_eq : Finset V) (mS : V → ℕ) : ℕ :=
  let n := Fintype.card V
  let mTot := mTilde + ∑ i ∈ V_eq, mS i
  let pTot := pTilde + ∑ i ∈ V_in, pS i
  let dimY := n * pTot + ∑ i : V, d i
  let dimU := n * (mTot + pTot)
  let dimZ := n * (mTot + pTot)
  let dimQ := n * pTot
  dimY + dimU + dimZ + dimQ

theorem ipluxUnseparatedTotalDim_eq {V : Type*} [Fintype V] (d : V → ℕ) (pTilde mTilde : ℕ)
    (V_in : Finset V) (pS : V → ℕ) (V_eq : Finset V) (mS : V → ℕ) :
    ipluxUnseparatedTotalDim d pTilde mTilde V_in pS V_eq mS =
      2 * Fintype.card V * mTilde + 4 * Fintype.card V * pTilde + (∑ i : V, d i) +
        2 * Fintype.card V * (∑ i ∈ V_eq, mS i) + 4 * Fintype.card V * (∑ i ∈ V_in, pS i) := by
  simp only [ipluxUnseparatedTotalDim]
  ring

/-- Exact dimension saving formula of `rem:dimension`: constraint separation strictly reduces total
IPLUX dimension iff `2 n ∑_{i ∈ V_eq} m_i + (4 n - 1) ∑_{i ∈ V_in} p_i > n \tilde{p} + ∑ d_i`. -/
theorem ipluxTotalDim_lt_unseparated_iff {V : Type*} [Fintype V] (d : V → ℕ)
    (pTilde mTilde : ℕ) (V_in : Finset V) (pS : V → ℕ) (V_eq : Finset V) (mS : V → ℕ) :
    ipluxTotalDim d pTilde mTilde V_in pS <
      ipluxUnseparatedTotalDim d pTilde mTilde V_in pS V_eq mS ↔
      (Fintype.card V : ℤ) * pTilde + ∑ i : V, (d i : ℤ) <
        2 * (Fintype.card V : ℤ) * ∑ i ∈ V_eq, (mS i : ℤ) +
          (4 * (Fintype.card V : ℤ) - 1) * ∑ i ∈ V_in, (pS i : ℤ) := by
  rw [ipluxTotalDim_eq, ipluxUnseparatedTotalDim_eq, ← Int.ofNat_lt]
  push_cast
  constructor <;> intro h <;> linarith

end DimensionAnalysis

end Papers.arxiv_2102_12989
