module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.SemiCausal
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import Mathlib.Analysis.Convex.Birkhoff
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Classical Reduction and Conditional Gambling Games

Sections V–VI (`main2.tex` lines 587–1011) of Sarah Brandsen,
Isabelle J. Geng, Mark M. Wilde, and Gilad Gour, *"Quantum conditional entropy from
information-theoretic principles"*, `arXiv:2110.15330v1`, formalized under standard Lean axioms.

- Section V: `classicalMap`, `IsCDS`, Lemma 6 (`IsCDS.isCUSC`), `ClassicalConditionallyMajorizedBy`,
  and Theorem 3 (`conditionallyMajorizedBy_classicalBipartiteState_iff`).
- Section VI: `IsGameMatrix`, `IsSubGameMatrix`, `classicalCondGameProb`, `condGameRewardZero`,
  `pinchLeft`, `condGameRewardOne`, `condGameReward`, `GameConditionallyMajorizedBy`,
  `StrictGameConditionallyMajorizedBy`, MUB adversarial reward, and Lemmas 7 and 8. -/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
universe u

namespace Papers.arxiv_2110_15330
local notation "EndMat " A:max => Matrix A A ℂ
local infixr:26 " ⟶ₘ " => fun A B => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ

private lemma posSemidef_diag_re_nonneg {n : Type*} {M : EndMat n} (hM : M.PosSemidef) (i : n) :
    0 ≤ (M i i).re := (Complex.le_def.mp (hM.diag_nonneg (i := i))).1
private lemma posSemidef_diag_ofReal_re {n : Type*} {M : EndMat n} (hM : M.PosSemidef) (i : n) :
    ((M i i).re : ℂ) = M i i :=
  Complex.ext (by simp) (by simpa using (Complex.le_def.mp (hM.diag_nonneg (i := i))).2)
private lemma isCPMap_sum_fintype {ι A B : Type*} [Fintype ι] [DecidableEq A] {Φ : ι → (A ⟶ₘ B)}
    (hΦ : ∀ j, IsCPMap (Φ j)) : IsCPMap (∑ j, Φ j) :=
  isCPMap_iff.mpr ((show choiMatrix (∑ j, Φ j) = ∑ j, choiMatrix (Φ j) by
    ext; simp [LinearMap.sum_apply, Matrix.sum_apply]) ▸
      Matrix.posSemidef_sum _ fun j _ ↦ isCPMap_iff.mp (hΦ j))

/-! ### Section V: Classical Channels, CDS Channels, Lemma 6, and Theorem 3 -/
section SectionV
/-- Classical linear map associated to a real matrix `E : Matrix X' X ℝ`. -/
def classicalMap {X X' : Type*} [Fintype X] [DecidableEq X'] (E : Matrix X' X ℝ) : X ⟶ₘ X' where
  toFun M := Matrix.diagonal fun x' ↦ ∑ x : X, (E x' x : ℂ) * M x x
  map_add' _ _ := by ext i j; by_cases h : i = j <;> simp [h, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i j; by_cases h : i = j <;> simp [h, mul_left_comm, Finset.mul_sum]
theorem classicalMap_def {X X' : Type*} [Fintype X] [DecidableEq X'] (E : Matrix X' X ℝ)
    (M : EndMat X) :
    classicalMap E M = Matrix.diagonal fun x' ↦ ∑ x : X, (E x' x : ℂ) * M x x := by rfl
@[simp, grind =] theorem classicalMap_apply {X X' : Type*} [Fintype X] [DecidableEq X']
    (E : Matrix X' X ℝ) (M : EndMat X) (i j : X') :
    classicalMap E M i j = if i = j then ∑ x : X, (E i x : ℂ) * M x x else 0 := by
  simp [classicalMap_def, Matrix.diagonal_apply]
theorem isCPMap_classicalMap {X X' : Type*} [Fintype X] [DecidableEq X] [DecidableEq X']
    {E : Matrix X' X ℝ} (hE : ∀ x' x, 0 ≤ E x' x) : IsCPMap (classicalMap E) := by
  have hchoi : choiMatrix (classicalMap E) = Matrix.diagonal fun p : X × X' ↦ (E p.2 p.1 : ℂ) := by
    ext ⟨x₁, x'₁⟩ ⟨x₂, x'₂⟩; simp only [choiMatrix_apply, classicalMap_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Prod.ext_iff, mul_ite, mul_one, mul_zero]
    by_cases hx' : x'₁ = x'₂
    · subst hx'; by_cases hx : x₁ = x₂
      · subst hx; simp
      · simp only [hx, false_and, ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind
    · simp [hx']
  rw [isCPMap_iff, hchoi, Matrix.posSemidef_diagonal_iff]; exact fun p ↦ by simpa using hE p.2 p.1
theorem isTracePreserving_classicalMap {X X' : Type*} [Fintype X] [Fintype X'] [DecidableEq X']
    {E : Matrix X' X ℝ} (hE : ∀ x, ∑ x', E x' x = 1) : IsTracePreserving (classicalMap E) :=
  isTracePreserving_iff.mpr fun M ↦ by
    simp only [classicalMap_def, Matrix.trace_diagonal]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, hE, Complex.ofReal_one, one_mul]; rfl
theorem isQuantumChannel_classicalMap {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] {E : Matrix X' X ℝ} (hE : E ∈ Matrix.colStochasticSet X' X) :
    IsQuantumChannel (classicalMap E) := by
  rw [Matrix.mem_colStochasticSet_iff] at hE
  exact isQuantumChannel_iff.mpr ⟨isCPMap_classicalMap hE.1, isTracePreserving_classicalMap hE.2⟩
theorem isQuantumChannel_classicalMap_of_doublyStochastic {X : Type*} [Fintype X] [DecidableEq X]
    {D : Matrix X X ℝ} (hD : D ∈ doublyStochastic ℝ X) : IsQuantumChannel (classicalMap D) :=
  isQuantumChannel_classicalMap (Matrix.mem_colStochasticSet_same_iff.mpr
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hD).2)
theorem classicalMap_maxMixedState_of_doublyStochastic {X : Type*} [Fintype X] [DecidableEq X]
    {D : Matrix X X ℝ} (hD : D ∈ doublyStochastic ℝ X) :
    classicalMap D (maxMixedState X) = maxMixedState X := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [← Finset.sum_mul, ← Complex.ofReal_sum, sum_row_of_mem_doublyStochastic hD i]
  · simp [hij]

/-- Conditionally doubly stochastic (`IsCDS`) bipartite map $\sum_j \mathcal{D}^{(j)} \otimes
\mathcal{F}^{(j)}$. -/
def IsCDS {X B B' : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype B']
    (ℳ : (X × B) ⟶ₘ (X × B')) : Prop :=
  ∃ (k : ℕ) (D : Fin k → Matrix X X ℝ) (ℱ : Fin k → (B ⟶ₘ B')),
    (∀ j, D j ∈ doublyStochastic ℝ X) ∧ (∀ j, IsCPMap (ℱ j)) ∧
      IsQuantumChannel (∑ j, ℱ j) ∧ ℳ = ∑ j, tensorChannel (classicalMap (D j)) (ℱ j)
theorem isCDS_def {X B B' : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    [Fintype B'] (ℳ : (X × B) ⟶ₘ (X × B')) : IsCDS ℳ =
      (∃ (k : ℕ) (D : Fin k → Matrix X X ℝ) (ℱ : Fin k → (B ⟶ₘ B')),
        (∀ j, D j ∈ doublyStochastic ℝ X) ∧ (∀ j, IsCPMap (ℱ j)) ∧
          IsQuantumChannel (∑ j, ℱ j) ∧
          ℳ = ∑ j, tensorChannel (classicalMap (D j)) (ℱ j)) := by rfl
@[simp, grind =] theorem isCDS_iff {X B B' : Type*} [Fintype X] [DecidableEq X] [Fintype B]
    [DecidableEq B] [Fintype B'] {ℳ : (X × B) ⟶ₘ (X × B')} : IsCDS ℳ ↔
      ∃ (k : ℕ) (D : Fin k → Matrix X X ℝ) (ℱ : Fin k → (B ⟶ₘ B')),
        (∀ j, D j ∈ doublyStochastic ℝ X) ∧ (∀ j, IsCPMap (ℱ j)) ∧
          IsQuantumChannel (∑ j, ℱ j) ∧
          ℳ = ∑ j, tensorChannel (classicalMap (D j)) (ℱ j) := by rfl

/-- Lemma 6: every conditionally doubly stochastic channel is CUSC (`CDS ⊆ CUSC`). -/
theorem IsCDS.isCUSC {X B B' : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    [Fintype B'] {ℳ : (X × B) ⟶ₘ (X × B')} (hℳ : IsCDS ℳ) : IsCUSC ℳ := by
  rcases hℳ with ⟨k, D, ℱ, hD, hℱ_cp, hℱ_sum, rfl⟩
  have hDc (j) := isQuantumChannel_classicalMap_of_doublyStochastic (hD j)
  have hcp := isCPMap_sum_fintype fun j ↦ (hDc j).isCPMap.tensorChannel (hℱ_cp j)
  have hpt (Z : EndMat (X × B)) : (∑ j, tensorChannel (classicalMap (D j)) (ℱ j) Z).partialTraceLeft
      = (∑ j, ℱ j) Z.partialTraceLeft := by
    have hs : (∑ j, tensorChannel (classicalMap (D j)) (ℱ j) Z).partialTraceLeft =
        ∑ j, (tensorChannel (classicalMap (D j)) (ℱ j) Z).partialTraceLeft := by
      ext; simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply]; exact Finset.sum_comm
    rw [hs, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦
      partialTraceLeft_tensorChannel_of_isTracePreserving (hDc j).isTracePreserving (ℱ j) Z
  refine isCUSC_iff.mpr ⟨isQuantumChannel_iff.mpr ⟨hcp, isTracePreserving_iff.mpr fun Z ↦ ?_⟩,
    isSemiCausal_iff.mpr fun 𝒯 h𝒯 Z ↦ ?_, isConditionallyUnital_iff.mpr fun σ hσ ↦ ?_⟩
  · rw [LinearMap.sum_apply, ← Matrix.trace_partialTraceLeft, hpt Z,
      isTracePreserving_iff.mp hℱ_sum.isTracePreserving, Matrix.trace_partialTraceLeft]
  · simp [LinearMap.sum_apply, hpt,
      partialTraceLeft_tensorChannel_of_isTracePreserving h𝒯.isTracePreserving]
  · refine ⟨(∑ j, ℱ j) σ, hℱ_sum.isDensityMatrix hσ, ?_⟩
    simp only [LinearMap.sum_apply, tensorChannel_kronecker,
      fun j ↦ classicalMap_maxMixedState_of_doublyStochastic (hD j)]
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- Joint probability distribution predicate on `X × Y`. -/
def IsJointDist {X Y : Type*} [Fintype X] [Fintype Y] (P : X × Y → ℝ) : Prop :=
  (∀ xy, 0 ≤ P xy) ∧ ∑ xy, P xy = 1
theorem isJointDist_def {X Y : Type*} [Fintype X] [Fintype Y] (P : X × Y → ℝ) :
    IsJointDist P = ((∀ xy, 0 ≤ P xy) ∧ ∑ xy, P xy = 1) := by rfl
@[simp, grind =] theorem isJointDist_iff {X Y : Type*} [Fintype X] [Fintype Y] {P : X × Y → ℝ} :
    IsJointDist P ↔ (∀ xy, 0 ≤ P xy) ∧ ∑ xy, P xy = 1 := by rfl
theorem IsJointDist.isDensityMatrix_classicalBipartiteState {X Y : Type*} [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] {P : X × Y → ℝ} (hP : IsJointDist P) :
    (classicalBipartiteState P).IsDensityMatrix :=
  Papers.arxiv_2110_15330.isDensityMatrix_classicalBipartiteState hP.1 hP.2
theorem IsJointDist.nonempty_left {X Y : Type*} [Fintype X] [Fintype Y] {P : X × Y → ℝ}
    (hP : IsJointDist P) : Nonempty X := by
  by_contra hX; rw [not_nonempty_iff] at hX; exact zero_ne_one ((by simp : ∑ xy, P xy = 0) ▸ hP.2)
theorem IsJointDist.nonempty_right {X Y : Type*} [Fintype X] [Fintype Y] {P : X × Y → ℝ}
    (hP : IsJointDist P) : Nonempty Y := by
  by_contra hY; rw [not_nonempty_iff] at hY; exact zero_ne_one ((by simp : ∑ xy, P xy = 0) ▸ hP.2)

/-- Rectangular row-stochastic matrix predicate: nonnegative entries with row sums `1`. -/
def IsRowStochasticMatrix {Y Y' : Type*} [Fintype Y'] (T : Matrix Y Y' ℝ) : Prop :=
  (∀ y w, 0 ≤ T y w) ∧ ∀ y, ∑ w, T y w = 1
theorem isRowStochasticMatrix_def {Y Y' : Type*} [Fintype Y'] (T : Matrix Y Y' ℝ) :
    IsRowStochasticMatrix T = ((∀ y w, 0 ≤ T y w) ∧ ∀ y, ∑ w, T y w = 1) := by rfl
@[simp, grind =] theorem isRowStochasticMatrix_iff {Y Y' : Type*} [Fintype Y']
    {T : Matrix Y Y' ℝ} :
    IsRowStochasticMatrix T ↔ (∀ y w, 0 ≤ T y w) ∧ ∀ y, ∑ w, T y w = 1 := by rfl
theorem isRowStochasticMatrix_iff_transpose_mem_colStochasticSet {Y Y' : Type*} [Fintype Y']
    {T : Matrix Y Y' ℝ} : IsRowStochasticMatrix T ↔ Tᵀ ∈ Matrix.colStochasticSet Y' Y := by
  simp only [isRowStochasticMatrix_iff, Matrix.mem_colStochasticSet_iff, Matrix.transpose_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun w y ↦ h1 y w, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun y w ↦ h1 w y, h2⟩⟩

/-- Classical conditional majorization $Q \precsim_C P$. -/
def ClassicalConditionallyMajorizedBy {X Y Y' : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype Y'] (Q : X × Y' → ℝ) (P : X × Y → ℝ) : Prop :=
  ∃ (T : Matrix Y Y' ℝ) (D : Y × Y' → Matrix X X ℝ),
    IsRowStochasticMatrix T ∧ (∀ yw, D yw ∈ doublyStochastic ℝ X) ∧
      ∀ (x : X) (w : Y'), Q (x, w) = ∑ y : Y, T y w * ∑ x' : X, D (y, w) x x' * P (x', y)
theorem classicalConditionallyMajorizedBy_def {X Y Y' : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype Y'] (Q : X × Y' → ℝ) (P : X × Y → ℝ) :
    ClassicalConditionallyMajorizedBy Q P = (∃ (T : Matrix Y Y' ℝ) (D : Y × Y' → Matrix X X ℝ),
      IsRowStochasticMatrix T ∧ (∀ yw, D yw ∈ doublyStochastic ℝ X) ∧
        ∀ (x : X) (w : Y'),
          Q (x, w) = ∑ y : Y, T y w * ∑ x' : X, D (y, w) x x' * P (x', y)) := by rfl
theorem classicalConditionallyMajorizedBy_iff {X Y Y' : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype Y'] {Q : X × Y' → ℝ} {P : X × Y → ℝ} :
    ClassicalConditionallyMajorizedBy Q P ↔ ∃ (T : Matrix Y Y' ℝ) (D : Y × Y' → Matrix X X ℝ),
      IsRowStochasticMatrix T ∧ (∀ yw, D yw ∈ doublyStochastic ℝ X) ∧
        ∀ (x : X) (w : Y'),
          Q (x, w) = ∑ y : Y, T y w * ∑ x' : X, D (y, w) x x' * P (x', y) := by rfl
theorem ClassicalConditionallyMajorizedBy.refl {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] (P : X × Y → ℝ) : ClassicalConditionallyMajorizedBy P P := by
  classical
  exact classicalConditionallyMajorizedBy_iff.mpr ⟨(1 : Matrix Y Y ℝ), fun _ ↦ 1,
    isRowStochasticMatrix_iff.mpr
      ⟨fun _ _ ↦ by simp only [Matrix.one_apply]; split_ifs <;> norm_num,
       fun _ ↦ by simp [Matrix.one_apply]⟩,
    fun _ ↦ Submonoid.one_mem _, fun _ _ ↦ by simp [Matrix.one_apply]⟩

private lemma exists_convex_permMatrix_of_doublyStochastic {X : Type*} [Fintype X] [DecidableEq X]
    {D : Matrix X X ℝ} (hD : D ∈ doublyStochastic ℝ X) :
    ∃ α : Equiv.Perm X → ℝ, (∀ π, 0 ≤ α π) ∧ ∑ π, α π = 1 ∧
      D = ∑ π : Equiv.Perm X, α π • π.permMatrix ℝ := by
  classical
  have hmem : D ∈ convexHull ℝ {M : Matrix X X ℝ | ∃ π : Equiv.Perm X, π.permMatrix ℝ = M} := by
    rwa [← doublyStochastic_eq_convexHull_permMatrix]
  let S : Set (Matrix X X ℝ) := {M | ∃ α : Equiv.Perm X → ℝ, (∀ π, 0 ≤ α π) ∧ ∑ π, α π = 1 ∧
    M = ∑ π : Equiv.Perm X, α π • π.permMatrix ℝ}
  refine convexHull_min (t := S) ?_ ?_ hmem
  · rintro _ ⟨π₀, rfl⟩
    exact ⟨Pi.single π₀ 1, fun π ↦ by by_cases h : π = π₀ <;> simp [h], by simp,
      by rw [Finset.sum_eq_single π₀ (fun _ _ hπ ↦ by simp [hπ]) (by simp)]; simp⟩
  · rintro _ ⟨α₁, hα₁0, hα₁1, rfl⟩ _ ⟨α₂, hα₂0, hα₂1, rfl⟩ a b ha hb hab
    refine ⟨a • α₁ + b • α₂, fun π ↦ add_nonneg (mul_nonneg ha (hα₁0 π)) (mul_nonneg hb (hα₂0 π)),
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hα₁1, hα₂1, hab], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
    simp_rw [← smul_smul, ← Finset.smul_sum]

private lemma classicalBipartiteState_eq_sum_basisState {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : X × Y → ℝ) :
    classicalBipartiteState P = ∑ x : X, ∑ y : Y, (P (x, y) : ℂ) • (basisState x ⊗ₖ basisState y) :=
  Matrix.ext fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
    simp only [classicalBipartiteState_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, basisState_apply, smul_eq_mul, Prod.ext_iff]
    by_cases hxy : x₁ = x₂ ∧ y₁ = y₂
    · rcases hxy with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single x₁ (fun _ _ h ↦ by simp [h]) (by simp),
        Finset.sum_eq_single y₁ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
    · simp only [hxy, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind

@[simp] private lemma classicalMap_basisState {X X' : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq X'] (E : Matrix X' X ℝ) (x : X) :
    classicalMap E (basisState x) = Matrix.diagonal fun x' ↦ (E x' x : ℂ) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [classicalMap_apply, ↓reduceIte, Matrix.diagonal_apply, basisState_apply,
      and_self]; rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
  · simp [hij]

/-- Theorem 3: quantum conditional majorization on classical bipartite states is equivalent to
classical conditional majorization. -/
theorem conditionallyMajorizedBy_classicalBipartiteState_iff {X Y Y' : Type*} [Fintype X]
    [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (Q : X × Y' → ℝ) (P : X × Y → ℝ) :
    ConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) ↔
      ClassicalConditionallyMajorizedBy Q P := by
  rw [conditionallyMajorizedBy_same_iff, classicalConditionallyMajorizedBy_iff]
  refine ⟨fun ⟨𝒩, h𝒩, hEq⟩ ↦ ?_, fun ⟨T, D, hT, hD, hQ⟩ ↦ ?_⟩
  · have hmarg := isQuantumChannel_marginalChannelB h𝒩.isQuantumChannel
    let T : Matrix Y Y' ℝ := Matrix.of fun y w ↦ (marginalChannelB 𝒩 (basisState y) w w).re
    let M : Y × Y' → Matrix X X ℝ := fun yw ↦
      Matrix.of fun x x' ↦ (𝒩 (basisState x' ⊗ₖ basisState yw.1) (x, yw.2) (x, yw.2)).re
    have hTd (y) := hmarg.isDensityMatrix (isDensityMatrix_basisState y)
    have hTs : IsRowStochasticMatrix T := isRowStochasticMatrix_iff.mpr
      ⟨fun y w ↦ posSemidef_diag_re_nonneg (hTd y).posSemidef w,
       fun y ↦ by simpa [T, Matrix.trace, Complex.re_sum] using congrArg Complex.re (hTd y).trace⟩
    have hM_nn (yw) (x x') : 0 ≤ M yw x x' := posSemidef_diag_re_nonneg
      (h𝒩.isQuantumChannel.posSemidef ((isDensityMatrix_basisState x').posSemidef.kronecker
        (isDensityMatrix_basisState yw.1).posSemidef)) (x, yw.2)
    have hM_col (y w x') : ∑ x, M (y, w) x x' = T y w := by
      have hsc := isSemiCausal_iff_partialTraceLeft_eq_marginalChannelB.mp h𝒩.isSemiCausal
        (basisState x' ⊗ₖ basisState y)
      rw [Matrix.partialTraceLeft_kronecker, (isDensityMatrix_basisState x').trace, one_smul] at hsc
      simpa [M, T, Matrix.partialTraceLeft_apply, Complex.re_sum] using
        congrArg (fun Z ↦ (Z w w).re) hsc
    have hM_row (y w x) : ∑ x', M (y, w) x x' = T y w := by
      have hsb : ∑ x' : X, (basisState x' ⊗ₖ basisState y) =
          (Fintype.card X : ℂ) • (maxMixedState X ⊗ₖ basisState y) := by
        ext ⟨x₁, _⟩ ⟨x₂, _⟩; simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply,
          basisState_apply, Matrix.smul_apply, maxMixedState_apply, smul_eq_mul]
        by_cases hx : x₁ = x₂
        · subst hx; rw [Finset.sum_eq_single x₁ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
        · simp [hx]
      have hcu := congrArg (fun Z : EndMat (X × Y') ↦ (Z (x, w) (x, w)).re)
        ((map_sum 𝒩 _ _).symm.trans (by
          rw [hsb, LinearMap.map_smul, h𝒩.isConditionallyUnital.apply_maxMixedState_kronecker]))
      simp only [M, T, Matrix.of_apply, Matrix.sum_apply, Complex.re_sum] at hcu ⊢
      rw [hcu]; simp [Matrix.smul_apply, Matrix.kroneckerMap_apply, maxMixedState_apply]
    let D : Y × Y' → Matrix X X ℝ := fun yw ↦
      if T yw.1 yw.2 = 0 then 1 else (T yw.1 yw.2)⁻¹ • M yw
    have hD_ds (yw) : D yw ∈ doublyStochastic ℝ X := by
      rcases yw with ⟨y, w⟩; dsimp only [D]; split_ifs with h0
      · exact Submonoid.one_mem _
      · have hpos := lt_of_le_of_ne ((isRowStochasticMatrix_iff.mp hTs).1 y w) (Ne.symm h0)
        exact mem_doublyStochastic_iff_sum.mpr
          ⟨fun x x' ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hM_nn (y, w) x x'),
           fun x ↦ by simp [← Finset.mul_sum, hM_row y w x, inv_mul_cancel₀ h0],
           fun x' ↦ by simp [← Finset.mul_sum, hM_col y w x', inv_mul_cancel₀ h0]⟩
    have hTD (y w x x') : T y w * D (y, w) x x' = M (y, w) x x' := by
      dsimp only [D]; split_ifs with h0
      · rw [h0, zero_mul]; exact ((Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
          hM_nn (y, w) z x').mp (h0 ▸ hM_col y w x') x (Finset.mem_univ x)).symm
      · simp [Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h0]
    refine ⟨T, D, hTs, hD_ds, fun x w ↦ ?_⟩
    have he := congrArg (fun Z : EndMat (X × Y') ↦ (Z (x, w) (x, w)).re) hEq
    rw [classicalBipartiteState_eq_sum_basisState P, map_sum] at he
    simp only [classicalBipartiteState_apply, ↓reduceIte, Complex.ofReal_re, map_sum,
      LinearMap.map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at he
    rw [he, Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by
      change P (x', y) * M (y, w) x x' = T y w * (D (y, w) x x' * P (x', y))
      rw [← mul_assoc, hTD, mul_comm]
  · choose α hα_nn hα_sum hD_eq using fun yw ↦ exists_convex_permMatrix_of_doublyStochastic (hD yw)
    let e := Fintype.equivFin (Equiv.Perm X)
    let D' : Fin (Fintype.card (Equiv.Perm X)) → Matrix X X ℝ := fun j ↦ (e.symm j).permMatrix ℝ
    let ℱ : Fin (Fintype.card (Equiv.Perm X)) → (Y ⟶ₘ Y') :=
      fun j ↦ classicalMap (Matrix.of fun w y ↦ T y w * α (y, w) (e.symm j))
    have hℱ_cp (j) : IsCPMap (ℱ j) := isCPMap_classicalMap fun w y ↦
      mul_nonneg ((isRowStochasticMatrix_iff.mp hT).1 y w) (hα_nn (y, w) (e.symm j))
    have hℱ_sum_eq : ∑ j, ℱ j = classicalMap Tᵀ := by
      ext M w₁ w₂; simp only [LinearMap.sum_apply, Matrix.sum_apply, ℱ, classicalMap_apply,
        Matrix.of_apply, Matrix.transpose_apply]
      by_cases hw : w₁ = w₂
      · subst hw; simp only [↓reduceIte]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [← Finset.sum_mul]
        have hs : ∑ j, ((T y w₁ * α (y, w₁) (e.symm j) : ℝ) : ℂ) = (T y w₁ : ℂ) := by
          rw [← Complex.ofReal_sum, Equiv.sum_comp e.symm (fun π ↦ T y w₁ * α (y, w₁) π),
            ← Finset.mul_sum, hα_sum (y, w₁), mul_one]
        rw [hs]
      · simp [hw]
    let ℳ : (X × Y) ⟶ₘ (X × Y') := ∑ j, tensorChannel (classicalMap (D' j)) (ℱ j)
    have hℳ_cds : IsCDS ℳ := isCDS_iff.mpr ⟨_, D', ℱ, fun _ ↦ permMatrix_mem_doublyStochastic,
      hℱ_cp, hℱ_sum_eq ▸ isQuantumChannel_classicalMap
        (isRowStochasticMatrix_iff_transpose_mem_colStochasticSet.mp hT), rfl⟩
    refine ⟨ℳ, hℳ_cds.isCUSC, ?_⟩
    rw [classicalBipartiteState_eq_sum_basisState P]; ext ⟨x₁, w₁⟩ ⟨x₂, w₂⟩
    simp only [ℳ, LinearMap.sum_apply, map_sum, LinearMap.map_smul, tensorChannel_kronecker,
      ℱ, classicalMap_basisState, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, D', Matrix.of_apply, smul_eq_mul, classicalBipartiteState_apply,
      Prod.ext_iff]
    by_cases hxw : x₁ = x₂ ∧ w₁ = w₂
    · rcases hxw with ⟨rfl, rfl⟩; simp only [↓reduceIte, and_self]
      rw [hQ x₁ w₁, Complex.ofReal_sum]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      have hcomp := Equiv.sum_comp e.symm fun π ↦
        (P (x', y) : ℂ) * ((π.permMatrix ℝ x₁ x' : ℂ) * ((T y w₁ * α (y, w₁) π : ℝ) : ℂ))
      have hDe : D (y, w₁) x₁ x' = ∑ π, α (y, w₁) π * π.permMatrix ℝ x₁ x' := by
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          congrArg (fun Z : Matrix X X ℝ ↦ Z x₁ x') (hD_eq (y, w₁))
      change ∑ j, (P (x', y) : ℂ) * (((e.symm j).permMatrix ℝ x₁ x' : ℂ) *
        ((T y w₁ * α (y, w₁) (e.symm j) : ℝ) : ℂ)) = _
      rw [hcomp, hDe, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    · simp only [hxw, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind
end SectionV

/-! ### Section VI: Conditional Gambling Games, MUB Adversarial Value, Lemmas 7 & 8 -/
section GameDefs
/-- Complete game transition matrix predicate: nonnegative entries with column sums `1`. -/
def IsGameMatrix {W Z' : Type*} [Fintype W] (T : Matrix W Z' ℝ) : Prop :=
  (∀ w z', 0 ≤ T w z') ∧ ∀ z', ∑ w, T w z' = 1
theorem isGameMatrix_def {W Z' : Type*} [Fintype W] (T : Matrix W Z' ℝ) :
    IsGameMatrix T = ((∀ w z', 0 ≤ T w z') ∧ ∀ z', ∑ w, T w z' = 1) := by rfl
@[simp, grind =] theorem isGameMatrix_iff {W Z' : Type*} [Fintype W] {T : Matrix W Z' ℝ} :
    IsGameMatrix T ↔ (∀ w z', 0 ≤ T w z') ∧ ∀ z', ∑ w, T w z' = 1 := by rfl
theorem isGameMatrix_iff_mem_colStochasticSet {W Z' : Type*} [Fintype W] {T : Matrix W Z' ℝ} :
    IsGameMatrix T ↔ T ∈ Matrix.colStochasticSet W Z' := by
  rw [isGameMatrix_iff, Matrix.mem_colStochasticSet_iff]

/-- Possibly incomplete (column-substochastic) game transition matrix predicate. -/
def IsSubGameMatrix {W Z' : Type*} [Fintype W] (T : Matrix W Z' ℝ) : Prop :=
  (∀ w z', 0 ≤ T w z') ∧ ∀ z', ∑ w, T w z' ≤ 1
theorem isSubGameMatrix_def {W Z' : Type*} [Fintype W] (T : Matrix W Z' ℝ) :
    IsSubGameMatrix T = ((∀ w z', 0 ≤ T w z') ∧ ∀ z', ∑ w, T w z' ≤ 1) := by rfl
@[simp, grind =] theorem isSubGameMatrix_iff {W Z' : Type*} [Fintype W] {T : Matrix W Z' ℝ} :
    IsSubGameMatrix T ↔ (∀ w z', 0 ≤ T w z') ∧ ∀ z', ∑ w, T w z' ≤ 1 := by rfl
theorem IsGameMatrix.isSubGameMatrix {W Z' : Type*} [Fintype W] {T : Matrix W Z' ℝ}
    (hT : IsGameMatrix T) : IsSubGameMatrix T := by
  rw [isGameMatrix_iff] at hT; exact isSubGameMatrix_iff.mpr ⟨hT.1, fun z' ↦ (hT.2 z').le⟩
private lemma isGameMatrix_submatrix {W₁ W₂ Z₁ Z₂ : Type*} [Fintype W₁] [Fintype W₂]
    {T : Matrix W₁ Z₁ ℝ} (hT : IsGameMatrix T) (eW : W₂ ≃ W₁) (fZ : Z₂ → Z₁) :
    IsGameMatrix (T.submatrix eW fZ) := isGameMatrix_iff.mpr
  ⟨fun w z' ↦ (isGameMatrix_iff.mp hT).1 (eW w) (fZ z'),
   fun z' ↦ (Equiv.sum_comp eW fun w ↦ T w (fZ z')).trans ((isGameMatrix_iff.mp hT).2 (fZ z'))⟩

/-- Fixed-$w$ deterministic game matrix putting unit weight on guess count `w₀`. -/
def fixedWGameMatrix (Z' : Type*) {n : ℕ} (w₀ : Fin n) : Matrix (Fin n) Z' ℝ :=
  fun w _ ↦ if w = w₀ then 1 else 0
theorem fixedWGameMatrix_def (Z' : Type*) {n : ℕ} (w₀ : Fin n) :
    fixedWGameMatrix Z' w₀ = fun w _ ↦ if w = w₀ then 1 else 0 := by rfl
@[simp, grind =] theorem fixedWGameMatrix_apply (Z' : Type*) {n : ℕ} (w₀ w : Fin n) (z' : Z') :
    fixedWGameMatrix Z' w₀ w z' = if w = w₀ then 1 else 0 := by rfl
theorem isGameMatrix_fixedWGameMatrix (Z' : Type*) {n : ℕ} (w₀ : Fin n) :
    IsGameMatrix (fixedWGameMatrix Z' w₀) := isGameMatrix_iff.mpr
  ⟨fun _ _ ↦ by simp only [fixedWGameMatrix_apply]; split_ifs <;> norm_num,
   fun _ ↦ by rw [Finset.sum_eq_single w₀ (fun _ _ hw ↦ by simp [hw]) (by simp)]; simp⟩

/-- Expected winning probability $\mathrm{Prob}_{\mathcal{T}}(P)$ in the classical conditional
gambling game. -/
def classicalCondGameProb {A B Z' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype Z']
    [Nonempty Z'] (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (P : A × B → ℝ) : ℝ :=
  ∑ b : B, Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
    ∑ w : Fin (Fintype.card A),
      T w z' * kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ))
theorem classicalCondGameProb_def {A B Z' : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [Fintype Z'] [Nonempty Z'] (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (P : A × B → ℝ) :
    classicalCondGameProb T P = ∑ b : B, Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
      ∑ w : Fin (Fintype.card A),
        T w z' * kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)) := by rfl

theorem IsProjectiveMeasurement.mul_eq_zero_of_ne {ι A : Type*} [Fintype ι] [Fintype A]
    [DecidableEq A] {P : ι → EndMat A} (hP : IsProjectiveMeasurement P) {j k : ι} (hjk : j ≠ k) :
    P j * P k = 0 := by
  classical
  obtain ⟨hPi, hPsum⟩ := isProjectiveMeasurement_iff.mp hP
  have hsum_k : ∑ m : ι, P k * P m * P k = P k := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hPsum, Matrix.mul_one, (hPi k).2]
  have hsp := Finset.add_sum_erase Finset.univ (fun m ↦ P k * P m * P k) (Finset.mem_univ k)
  rw [(hPi k).2, (hPi k).2, hsum_k] at hsp
  have her : ∑ m ∈ Finset.univ.erase k, (P m * P k)ᴴ * (P m * P k) = 0 :=
    (Finset.sum_congr rfl fun m _ ↦ by
      rw [Matrix.conjTranspose_mul, (hPi k).1.eq, (hPi m).1.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (P m) (P m) (P k), (hPi m).2, Matrix.mul_assoc]).trans
      (add_left_cancel (hsp.trans (add_zero (P k)).symm))
  have htr0 : ∑ m ∈ Finset.univ.erase k, ∑ a : A, ∑ b : A, ‖(P m * P k) b a‖ ^ 2 = 0 := by
    have h := congrArg (fun Z : EndMat A ↦ Z.trace.re) her
    simp only [Matrix.trace_zero, Complex.zero_re, Matrix.trace_sum, Complex.re_sum] at h
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp htr0 j
      (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
  ext b a
  have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hm0 a (Finset.mem_univ a)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha0 b (Finset.mem_univ b)))

private def pinchChannel {ι A : Type*} [Fintype ι] [Fintype A] (PA : ι → EndMat A) : A ⟶ₘ A :=
  ∑ i : ι, isometricChannel (PA i)
private lemma isQuantumChannel_pinchChannel {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]
    {PA : ι → EndMat A} (hP : IsProjectiveMeasurement PA) :
    IsQuantumChannel (pinchChannel PA) := by
  obtain ⟨hPi, hPsum⟩ := isProjectiveMeasurement_iff.mp hP
  refine isQuantumChannel_iff.mpr ⟨isCPMap_sum_fintype fun i ↦ isCPMap_isometricChannel (PA i),
    isTracePreserving_iff.mpr fun X ↦ ?_⟩
  simp only [pinchChannel, LinearMap.sum_apply, isometricChannel_apply, Matrix.trace_sum]
  have htr (i : ι) : (PA i * X * (PA i)ᴴ).trace = (PA i * X).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hPi i).1.eq, (hPi i).2]
  simp_rw [htr, ← Matrix.trace_sum, ← Matrix.sum_mul, hPsum, Matrix.one_mul]

section PinchAndRewards
variable {A B Z' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Pinching map on subsystem `A` along a measurement family `PA : A → EndMat A`. -/
def pinchLeft (PA : A → EndMat A) (ρ : EndMat (A × B)) : EndMat (A × B) :=
  ∑ a : A, tensorChannel (isometricChannel (PA a)) LinearMap.id ρ
theorem pinchLeft_def (PA : A → EndMat A) (ρ : EndMat (A × B)) :
    pinchLeft PA ρ = ∑ a : A, tensorChannel (isometricChannel (PA a)) LinearMap.id ρ := by rfl
private lemma pinchLeft_eq_tensorChannel (PA : A → EndMat A) (ρ : EndMat (A × B)) :
    pinchLeft PA ρ = tensorChannel (pinchChannel PA) LinearMap.id ρ := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp only [pinchLeft_def, tensorChannel_def, pinchChannel,
    LinearMap.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    LinearMap.id_coe, id_eq, Finset.sum_mul, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
@[simp] theorem pinchLeft_kronecker (PA : A → EndMat A) (X : EndMat A) (Y : EndMat B) :
    pinchLeft PA (X ⊗ₖ Y) = (∑ a : A, PA a * X * (PA a)ᴴ) ⊗ₖ Y := by
  rw [pinchLeft_eq_tensorChannel, tensorChannel_kronecker]; simp [pinchChannel]
theorem isDensityMatrix_pinchLeft {PA : A → EndMat A} (hP : IsProjectiveMeasurement PA)
    {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) : (pinchLeft PA ρ).IsDensityMatrix :=
  pinchLeft_eq_tensorChannel PA ρ ▸
    ((isQuantumChannel_pinchChannel hP).tensorChannel IsQuantumChannel.id).isDensityMatrix hρ
theorem partialTraceLeft_pinchLeft {PA : A → EndMat A} (hP : IsProjectiveMeasurement PA)
    (ρ : EndMat (A × B)) : (pinchLeft PA ρ).partialTraceLeft = ρ.partialTraceLeft := by
  rw [pinchLeft_eq_tensorChannel, partialTraceLeft_tensorChannel_of_isTracePreserving
    (isQuantumChannel_pinchChannel hP).isTracePreserving, LinearMap.id_apply]

private def compBasisPVM (S : Type*) [Fintype S] [DecidableEq S] :
    Fin (Fintype.card S) → EndMat S := fun z ↦ basisState ((Fintype.equivFin S).symm z)
private lemma isRankOnePVM_compBasisPVM (S : Type*) [Fintype S] [DecidableEq S] :
    IsRankOnePVM (compBasisPVM S) := by
  have hp (z) : IsPureState (compBasisPVM S z) := isPureState_basisState _
  refine isRankOnePVM_iff.mpr ⟨isProjectiveMeasurement_iff.mpr
    ⟨fun z ↦ ⟨(hp z).isHermitian, (hp z).mul_self⟩, ?_⟩, hp⟩
  ext b₁ b₂; simp only [Matrix.sum_apply, compBasisPVM, basisState_apply, Matrix.one_apply]
  rw [Equiv.sum_comp (Fintype.equivFin S).symm (fun b ↦ if b = b₁ ∧ b = b₂ then (1 : ℂ) else 0)]
  by_cases hb : b₁ = b₂
  · subst hb; rw [Finset.sum_eq_single b₁ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  · simp [hb]
private lemma isProjectiveMeasurement_basisState (S : Type*) [Fintype S] [DecidableEq S] :
    IsProjectiveMeasurement (fun a : S ↦ basisState a) := by
  have hp (a : S) : IsPureState (basisState a) := isPureState_basisState a
  refine isProjectiveMeasurement_iff.mpr ⟨fun a ↦ ⟨(hp a).isHermitian, (hp a).mul_self⟩, ?_⟩
  ext a₁ a₂; simp only [Matrix.sum_apply, basisState_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha; rw [Finset.sum_eq_single a₁ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  · simp [ha]

/-- Strategy payoff in the direct ($p = 0$) quantum conditional gambling game. -/
def condGameStrategyVal (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (ρ : EndMat (A × B))
    (PB : Fin (Fintype.card B) → EndMat B) (f : Fin (Fintype.card B) → Z') : ℝ :=
  ∑ z : Fin (Fintype.card B), ∑ w : Fin (Fintype.card A),
    T w (f z) * kyFanNorm ((w : ℕ) + 1)
      ((tensorChannel LinearMap.id (isometricChannel (PB z)) ρ).partialTraceRight)
theorem condGameStrategyVal_def (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (ρ : EndMat (A × B))
    (PB : Fin (Fintype.card B) → EndMat B) (f : Fin (Fintype.card B) → Z') :
    condGameStrategyVal T ρ PB f = ∑ z : Fin (Fintype.card B), ∑ w : Fin (Fintype.card A),
      T w (f z) * kyFanNorm ((w : ℕ) + 1)
        ((tensorChannel LinearMap.id (isometricChannel (PB z)) ρ).partialTraceRight) := by rfl

/-- Optimal reward $R_{\mathcal{T}, 0}(\rho_{AB})$ in the $p = 0$ quantum conditional gambling
game. -/
def condGameRewardZero (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (ρ : EndMat (A × B)) : ℝ :=
  sSup { r : ℝ | ∃ (PB : Fin (Fintype.card B) → EndMat B) (f : Fin (Fintype.card B) → Z'),
    IsRankOnePVM PB ∧ r = condGameStrategyVal T ρ PB f }
theorem condGameRewardZero_def (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (ρ : EndMat (A × B)) :
    condGameRewardZero T ρ =
      sSup { r : ℝ | ∃ (PB : Fin (Fintype.card B) → EndMat B) (f : Fin (Fintype.card B) → Z'),
        IsRankOnePVM PB ∧ r = condGameStrategyVal T ρ PB f } := by rfl
private lemma condGameRewardZero_set_nonempty [Nonempty Z']
    (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (ρ : EndMat (A × B)) :
    { r : ℝ | ∃ (PB : Fin (Fintype.card B) → EndMat B) (f : Fin (Fintype.card B) → Z'),
      IsRankOnePVM PB ∧ r = condGameStrategyVal T ρ PB f }.Nonempty :=
  let ⟨z'₀⟩ := ‹Nonempty Z'›; ⟨_, compBasisPVM B, fun _ ↦ z'₀, isRankOnePVM_compBasisPVM B, rfl⟩
private lemma posSemidef_condBranch {ρ : EndMat (A × B)} (hρ : ρ.PosSemidef) (M : EndMat B) :
    ((tensorChannel LinearMap.id (isometricChannel M) ρ).partialTraceRight).PosSemidef := by
  simpa only [partialTraceRightMap_apply] using
    (isQuantumChannel_partialTraceRightMap A B).posSemidef
      ((IsCPMap.id.tensorChannel (isCPMap_isometricChannel M)).posSemidef hρ)
private lemma sum_condBranch_eq_partialTraceRight {PB : Fin (Fintype.card B) → EndMat B}
    (hPB : IsProjectiveMeasurement PB) (ρ : EndMat (A × B)) :
    ∑ z, (tensorChannel LinearMap.id (isometricChannel (PB z)) ρ).partialTraceRight =
      ρ.partialTraceRight := by
  have hs : ∑ z, (tensorChannel LinearMap.id (isometricChannel (PB z)) ρ).partialTraceRight =
      (tensorChannel LinearMap.id (pinchChannel PB) ρ).partialTraceRight := by
    ext; simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply, tensorChannel_def,
      pinchChannel, LinearMap.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hs, partialTraceRight_tensorChannel_of_isTracePreserving _
    (isQuantumChannel_pinchChannel hPB).isTracePreserving, LinearMap.id_apply]

private lemma condGameRewardZero_bddAbove_of_posSemidef [Finite Z']
    (T : Matrix (Fin (Fintype.card A)) Z' ℝ) {ρ : EndMat (A × B)} (hρ : ρ.PosSemidef) :
    BddAbove { r : ℝ | ∃ (PB : Fin (Fintype.card B) → EndMat B) (f : Fin (Fintype.card B) → Z'),
      IsRankOnePVM PB ∧ r = condGameStrategyVal T ρ PB f } := by
  have := Fintype.ofFinite Z'
  refine ⟨(∑ w, ∑ z', |T w z'|) * ρ.trace.re, ?_⟩; rintro _ ⟨PB, f, hPB, rfl⟩
  let M_T : ℝ := ∑ w, ∑ z', |T w z'|
  let X : Fin (Fintype.card B) → EndMat A := fun z ↦
    (tensorChannel LinearMap.id (isometricChannel (PB z)) ρ).partialTraceRight
  have hX_psd (z) := posSemidef_condBranch hρ (PB z)
  have hX_nn (z) : 0 ≤ (X z).trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun a _ ↦ posSemidef_diag_re_nonneg (hX_psd z) a
  have hstep (z) : ∑ w, T w (f z) * kyFanNorm ((w : ℕ) + 1) (X z) ≤ M_T * (X z).trace.re := by
    calc ∑ w, T w (f z) * kyFanNorm ((w : ℕ) + 1) (X z)
        ≤ (∑ w, |T w (f z)|) * (X z).trace.re := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun w _ ↦ mul_le_mul (le_abs_self _)
            ((kyFanNorm_mono (X z) (Nat.succ_le_of_lt w.isLt)).trans
              (PosSemidef.kyFanNorm_of_card_le (hX_psd z) le_rfl).le)
            (kyFanNorm_nonneg _ _) (abs_nonneg _)
      _ ≤ M_T * (X z).trace.re := mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun w _ ↦
          Finset.single_le_sum (fun z' _ ↦ abs_nonneg (T w z')) (Finset.mem_univ (f z))) (hX_nn z)
  calc condGameStrategyVal T ρ PB f
      ≤ ∑ z, M_T * (X z).trace.re := Finset.sum_le_sum fun z _ ↦ hstep z
    _ = M_T * (∑ z, X z).trace.re := by simp [← Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    _ = M_T * ρ.trace.re := by
        dsimp only [X]
        rw [sum_condBranch_eq_partialTraceRight (isRankOnePVM_iff.mp hPB).1 ρ,
          Matrix.trace_partialTraceRight]

private lemma le_condGameRewardZero_of_posSemidef [Finite Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} {ρ : EndMat (A × B)} (hρ : ρ.PosSemidef)
    {PB : Fin (Fintype.card B) → EndMat B} (hPB : IsRankOnePVM PB)
    (f : Fin (Fintype.card B) → Z') :
    condGameStrategyVal T ρ PB f ≤ condGameRewardZero T ρ :=
  le_csSup (condGameRewardZero_bddAbove_of_posSemidef T hρ) ⟨PB, f, hPB, rfl⟩

theorem condGameRewardZero_nonneg [Finite Z'] [Nonempty Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z') {ρ : EndMat (A × B)}
    (hρ : ρ.PosSemidef) : 0 ≤ condGameRewardZero T ρ := by
  obtain ⟨z'₀⟩ := ‹Nonempty Z'›
  exact (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (hT w z'₀) (kyFanNorm_nonneg _ _)).trans
    (le_condGameRewardZero_of_posSemidef hρ (isRankOnePVM_compBasisPVM B) fun _ ↦ z'₀)

theorem condGameRewardZero_le_one [Nonempty Z'] {T : Matrix (Fin (Fintype.card A)) Z' ℝ}
    (hT : IsSubGameMatrix T) {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) :
    condGameRewardZero T ρ ≤ 1 := by
  obtain ⟨hT0, hT1⟩ := isSubGameMatrix_iff.mp hT
  refine csSup_le (condGameRewardZero_set_nonempty T ρ) ?_; rintro _ ⟨PB, f, hPB, rfl⟩
  let X : Fin (Fintype.card B) → EndMat A := fun z ↦
    (tensorChannel LinearMap.id (isometricChannel (PB z)) ρ).partialTraceRight
  have hX_psd (z) := posSemidef_condBranch hρ.posSemidef (PB z)
  have hX_nn (z) : 0 ≤ (X z).trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun a _ ↦ posSemidef_diag_re_nonneg (hX_psd z) a
  calc condGameStrategyVal T ρ PB f
      ≤ ∑ z, (∑ w, T w (f z)) * (X z).trace.re := Finset.sum_le_sum fun z _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          ((kyFanNorm_mono (X z) (Nat.succ_le_of_lt w.isLt)).trans
            (PosSemidef.kyFanNorm_of_card_le (hX_psd z) le_rfl).le) (hT0 w (f z))
    _ ≤ ∑ z, 1 * (X z).trace.re :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hT1 (f z)) (hX_nn z)
    _ = 1 := by
        simp only [one_mul, ← Complex.re_sum, ← Matrix.trace_sum]; dsimp only [X]
        rw [sum_condBranch_eq_partialTraceRight (isRankOnePVM_iff.mp hPB).1 ρ,
          Matrix.trace_partialTraceRight]; simpa using congrArg Complex.re hρ.trace

/-- Adversarial ($p = 1$) optimal reward $R_{\mathcal{T}, 1}(\rho_{AB})$. -/
def condGameRewardOne (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (ρ : EndMat (A × B)) : ℝ :=
  sInf { r : ℝ | ∃ PA : A → EndMat A,
    IsProjectiveMeasurement PA ∧ r = condGameRewardZero T (pinchLeft PA ρ) }
theorem condGameRewardOne_def (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (ρ : EndMat (A × B)) :
    condGameRewardOne T ρ = sInf { r : ℝ | ∃ PA : A → EndMat A,
      IsProjectiveMeasurement PA ∧ r = condGameRewardZero T (pinchLeft PA ρ) } := by rfl
private lemma condGameRewardOne_set_nonempty (T : Matrix (Fin (Fintype.card A)) Z' ℝ)
    (ρ : EndMat (A × B)) : { r : ℝ | ∃ PA : A → EndMat A,
      IsProjectiveMeasurement PA ∧ r = condGameRewardZero T (pinchLeft PA ρ) }.Nonempty :=
  ⟨_, fun a ↦ basisState a, isProjectiveMeasurement_basisState A, rfl⟩
private lemma condGameRewardOne_bddBelow_of_posSemidef [Finite Z'] [Nonempty Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z') {ρ : EndMat (A × B)}
    (hρ : ρ.PosSemidef) : BddBelow { r : ℝ | ∃ PA : A → EndMat A,
      IsProjectiveMeasurement PA ∧ r = condGameRewardZero T (pinchLeft PA ρ) } := by
  refine ⟨0, ?_⟩; rintro _ ⟨PA, hPA, rfl⟩
  exact condGameRewardZero_nonneg hT (pinchLeft_eq_tensorChannel PA ρ ▸
    ((isQuantumChannel_pinchChannel hPA).tensorChannel IsQuantumChannel.id).posSemidef hρ)

/-- Total expected reward $R_{\mathcal{T}, p}(\rho_{AB}) = p R_{\mathcal{T}, 1} +
(1 - p) R_{\mathcal{T}, 0}$. -/
def condGameReward (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (p : ℝ) (ρ : EndMat (A × B)) : ℝ :=
  p * condGameRewardOne T ρ + (1 - p) * condGameRewardZero T ρ
theorem condGameReward_def (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (p : ℝ)
    (ρ : EndMat (A × B)) :
    condGameReward T p ρ = p * condGameRewardOne T ρ + (1 - p) * condGameRewardZero T ρ := by rfl
@[simp] theorem condGameReward_zero (T : Matrix (Fin (Fintype.card A)) Z' ℝ)
    (ρ : EndMat (A × B)) : condGameReward T 0 ρ = condGameRewardZero T ρ := by
  simp [condGameReward_def]
@[simp] theorem condGameReward_one (T : Matrix (Fin (Fintype.card A)) Z' ℝ)
    (ρ : EndMat (A × B)) : condGameReward T 1 ρ = condGameRewardOne T ρ := by
  simp [condGameReward_def]

private lemma condGameRewardZero_submatrix_equiv {Z₁ Z₂ : Type*}
    (T : Matrix (Fin (Fintype.card A)) Z₁ ℝ) (e : Z₂ ≃ Z₁) (ρ : EndMat (A × B)) :
    condGameRewardZero (T.submatrix id e) ρ = condGameRewardZero T ρ := by
  rw [condGameRewardZero_def, condGameRewardZero_def]; congr 1; ext r
  exact ⟨fun ⟨PB, f, hPB, hr⟩ ↦ ⟨PB, e ∘ f, hPB, hr⟩,
    fun ⟨PB, f, hPB, hr⟩ ↦ ⟨PB, e.symm ∘ f, hPB, hr.trans (by simp [condGameStrategyVal_def])⟩⟩
private lemma condGameReward_submatrix_equiv {Z₁ Z₂ : Type*}
    (T : Matrix (Fin (Fintype.card A)) Z₁ ℝ) (e : Z₂ ≃ Z₁) (p : ℝ) (ρ : EndMat (A × B)) :
    condGameReward (T.submatrix id e) p ρ = condGameReward T p ρ := by
  simp only [condGameReward_def, condGameRewardOne_def, condGameRewardZero_submatrix_equiv]
end PinchAndRewards

/-- Conditional majorization $\sigma_{A'B'} \precsim_{(A)} \rho_{AB}$ based on quantum conditional
gambling games (Definition 6). -/
def GameConditionallyMajorizedBy {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (σ : EndMat (A' × B')) (ρ : EndMat (A × B)) : Prop :=
  ∃ hcard : Fintype.card A = Fintype.card A', ∀ p ∈ Set.Icc (0 : ℝ) 1,
    ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
      IsGameMatrix T →
        condGameReward (T.submatrix (Fin.cast hcard.symm) id) p σ ≤ condGameReward T p ρ
theorem gameConditionallyMajorizedBy_def {A B A' B' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (σ : EndMat (A' × B')) (ρ : EndMat (A × B)) : GameConditionallyMajorizedBy σ ρ =
      (∃ hcard : Fintype.card A = Fintype.card A', ∀ p ∈ Set.Icc (0 : ℝ) 1,
        ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
          IsGameMatrix T → condGameReward (T.submatrix (Fin.cast hcard.symm) id) p σ ≤
            condGameReward T p ρ) := by rfl

/-- Reduction of Definition 6 to $p \in \{0, 1\}$. -/
theorem gameConditionallyMajorizedBy_iff_zero_and_one {A B A' B' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] {σ : EndMat (A' × B')} {ρ : EndMat (A × B)} :
    GameConditionallyMajorizedBy σ ρ ↔
      ∃ hcard : Fintype.card A = Fintype.card A',
        ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
          IsGameMatrix T →
            condGameRewardZero (T.submatrix (Fin.cast hcard.symm) id) σ ≤ condGameRewardZero T ρ ∧
            condGameRewardOne (T.submatrix (Fin.cast hcard.symm) id) σ ≤ condGameRewardOne T ρ := by
  rw [gameConditionallyMajorizedBy_def]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun T hT ↦ ⟨by simpa using h 0 ⟨le_rfl, zero_le_one⟩ T hT,
      by simpa using h 1 ⟨zero_le_one, le_rfl⟩ T hT⟩⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun p hp T hT ↦ by
      obtain ⟨h0, h1⟩ := h T hT; rw [condGameReward_def, condGameReward_def]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hp.1)
        (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp.2))⟩⟩

/-- Strict conditional majorization $\sigma_{A'B'} \prec_{(A)} \rho_{AB}$ based on quantum
conditional gambling games. -/
def StrictGameConditionallyMajorizedBy {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (σ : EndMat (A' × B')) (ρ : EndMat (A × B)) : Prop :=
  GameConditionallyMajorizedBy σ ρ ∧ ¬ GameConditionallyMajorizedBy ρ σ
theorem strictGameConditionallyMajorizedBy_def {A B A' B' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (σ : EndMat (A' × B')) (ρ : EndMat (A × B)) : StrictGameConditionallyMajorizedBy σ ρ =
      (GameConditionallyMajorizedBy σ ρ ∧ ¬ GameConditionallyMajorizedBy ρ σ) := by rfl

theorem strictGameConditionallyMajorizedBy_iff_exists_lt {A B A' B' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] {σ : EndMat (A' × B')} {ρ : EndMat (A × B)} :
    StrictGameConditionallyMajorizedBy σ ρ ↔
      ∃ hcard : Fintype.card A = Fintype.card A',
        (∀ p ∈ Set.Icc (0 : ℝ) 1,
          ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
            IsGameMatrix T →
              condGameReward (T.submatrix (Fin.cast hcard.symm) id) p σ ≤ condGameReward T p ρ) ∧
        ∃ p ∈ Set.Icc (0 : ℝ) 1,
          ∃ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
            IsGameMatrix T ∧
              condGameReward (T.submatrix (Fin.cast hcard.symm) id) p σ < condGameReward T p ρ := by
  let eZ : Fin (max (Fintype.card B) (Fintype.card B')) ≃
      Fin (max (Fintype.card B') (Fintype.card B)) :=
    (Fin.castOrderIso (Nat.max_comm _ _)).toEquiv
  rw [strictGameConditionallyMajorizedBy_def, gameConditionallyMajorizedBy_def,
    gameConditionallyMajorizedBy_def]
  constructor
  · rintro ⟨⟨hc, hle⟩, hnot⟩
    have hex : ∃ p ∈ Set.Icc (0 : ℝ) 1,
        ∃ T' : Matrix (Fin (Fintype.card A')) (Fin (max (Fintype.card B') (Fintype.card B))) ℝ,
          IsGameMatrix T' ∧
            condGameReward T' p σ < condGameReward (T'.submatrix (Fin.cast hc) id) p ρ := by
      by_contra hall; push Not at hall; exact hnot ⟨hc.symm, hall⟩
    obtain ⟨p, hp, T', hT', hlt⟩ := hex
    refine ⟨hc, hle, p, hp, T'.submatrix (Fin.cast hc) eZ,
      isGameMatrix_submatrix hT' (Fin.castOrderIso hc).toEquiv eZ, ?_⟩
    have hL : (T'.submatrix (Fin.cast hc) eZ).submatrix (Fin.cast hc.symm) id =
        T'.submatrix id eZ := by ext; simp
    have hR : T'.submatrix (Fin.cast hc) eZ = (T'.submatrix (Fin.cast hc) id).submatrix id eZ := by
      ext; simp
    rwa [hL, condGameReward_submatrix_equiv, hR, condGameReward_submatrix_equiv]
  · rintro ⟨hc, hle, p, hp, T, hT, hlt⟩
    refine ⟨⟨hc, hle⟩, fun ⟨hc', hrev⟩ ↦ ?_⟩
    have hcc : hc' = hc.symm := Subsingleton.elim _ _
    subst hcc
    let T' := T.submatrix (Fin.cast hc.symm) eZ.symm
    have h1 := hrev p hp T' (isGameMatrix_submatrix hT (Fin.castOrderIso hc.symm).toEquiv eZ.symm)
    have hL : T'.submatrix (Fin.cast hc) id = T.submatrix id eZ.symm := by ext; simp [T']
    have hR : T' = (T.submatrix (Fin.cast hc.symm) id).submatrix id eZ.symm := by ext; simp [T']
    rw [hL, condGameReward_submatrix_equiv, hR, condGameReward_submatrix_equiv] at h1
    exact not_lt_of_ge h1 hlt
end GameDefs

section MaxEntangledAndMUB
private lemma isDensityMatrix_nonempty {S : Type*} [Fintype S] {ω : EndMat S}
    (hω : ω.IsDensityMatrix) : Nonempty S := by
  by_contra hS; rw [not_nonempty_iff] at hS
  exact zero_ne_one ((by simp [Matrix.trace] : ω.trace = 0) ▸ hω.trace)
private lemma sum_eigenvalues₀_eq_one {A : Type*} [Fintype A] [DecidableEq A] {ω : EndMat A}
    (hω : ω.IsDensityMatrix) : ∑ k : Fin (Fintype.card A), hω.isHermitian.eigenvalues₀ k = 1 := by
  have htr := congrArg RCLike.re hω.isHermitian.trace_eq_sum_eigenvalues
  have heq : (∑ i : A, hω.isHermitian.eigenvalues i) =
      ∑ k : Fin (Fintype.card A), hω.isHermitian.eigenvalues₀ k :=
    Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A))).symm
      hω.isHermitian.eigenvalues₀
  exact heq.symm.trans (by simpa [hω.trace] using htr.symm)
private lemma mul_vecMulVec_mul_conjTranspose {A : Type*} [Fintype A] (M : EndMat A) (v : A → ℂ) :
    M * Matrix.vecMulVec v (star v) * Mᴴ = Matrix.vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  ext a b; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_vecMulVec_orthonormalBasis {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ A)) :
    ∑ i : ι, Matrix.vecMulVec (b i).ofLp (star (b i).ofLp) = 1 := by
  ext x y; simpa [Matrix.sum_apply, Matrix.vecMulVec_apply, EuclideanSpace.inner_single_right,
    Matrix.one_apply, mul_comm, eq_comm] using
      congrArg (fun v : EuclideanSpace ℂ A ↦ v.ofLp x) (b.sum_repr' (EuclideanSpace.single y 1))
private lemma sum_norm_sq_orthonormalBasis {ι A : Type*} [Fintype ι] [Fintype A]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ A)) (i : ι) :
    ∑ a : A, ‖(b i).ofLp a‖ ^ 2 = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq (b i); rwa [b.orthonormal.1 i, one_pow, eq_comm] at hsq

/-- Section VI.B remark (part 1): any pure product basis state $\ket{a_0}\!\bra{a_0} \otimes
\ket{b_0}\!\bra{b_0}$ achieves reward `1` in every $p = 0$ complete conditional gambling game. -/
theorem condGameRewardZero_basisState_kronecker_eq_one {A B Z' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Finite Z'] [Nonempty Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : IsGameMatrix T) (a₀ : A) (b₀ : B) :
    condGameRewardZero T (basisState a₀ ⊗ₖ basisState b₀) = 1 := by
  have hd := isDensityMatrix_kronecker (isDensityMatrix_basisState a₀)
    (isDensityMatrix_basisState b₀)
  refine le_antisymm (condGameRewardZero_le_one hT.isSubGameMatrix hd) ?_
  obtain ⟨z'₀⟩ := ‹Nonempty Z'›
  refine (le_condGameRewardZero_of_posSemidef hd.posSemidef (isRankOnePVM_compBasisPVM B)
    (fun _ ↦ z'₀)).trans_eq' ?_
  let z₀ := Fintype.equivFin B b₀
  rw [condGameStrategyVal_def, Finset.sum_eq_single z₀]
  · have hz₀ : compBasisPVM B z₀ = basisState b₀ := by simp [compBasisPVM, z₀]
    have hmul : isometricChannel (basisState b₀) (basisState b₀) = basisState b₀ := by
      rw [isometricChannel_apply, (isPureState_basisState b₀).isHermitian.eq,
        (isPureState_basisState b₀).mul_self, (isPureState_basisState b₀).mul_self]
    rw [hz₀, tensorChannel_kronecker, LinearMap.id_apply, hmul, Matrix.partialTraceRight_kronecker,
      (isDensityMatrix_basisState b₀).trace, one_smul]
    simp_rw [kyFanNorm_of_isPureState (isPureState_basisState a₀)
      (Nat.succ_le_succ (Nat.zero_le _)), mul_one, (isGameMatrix_iff.mp hT).2 z'₀]
  · intro z _ hz
    have hne : (Fintype.equivFin B).symm z ≠ b₀ := fun h ↦
      hz (by simpa [z₀] using congrArg (Fintype.equivFin B) h)
    have h0 : isometricChannel (compBasisPVM B z) (basisState b₀) = 0 := by
      ext; simp only [isometricChannel_apply, compBasisPVM, Matrix.mul_apply,
        Matrix.conjTranspose_apply, basisState_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind
    have hkr0 : basisState a₀ ⊗ₖ (0 : EndMat B) = 0 := by ext; simp
    rw [tensorChannel_kronecker, h0, LinearMap.id_apply, hkr0, Matrix.partialTraceRight_zero]; simp
  · simp

/-- Every adversarial pinching of $\phi^+_{AA}$ achieves optimal reward `1` in the $p = 0$ game. -/
theorem condGameRewardZero_pinchLeft_maxEntangledState {A Z' : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [Finite Z'] [Nonempty Z'] {T : Matrix (Fin (Fintype.card A)) Z' ℝ}
    (hT : IsGameMatrix T) {PA : A → EndMat A} (hPA : IsProjectiveMeasurement PA) :
    condGameRewardZero T (pinchLeft PA (maxEntangledState A)) = 1 := by
  obtain ⟨hPAi, hPAsum⟩ := isProjectiveMeasurement_iff.mp hPA
  have hd_st := isDensityMatrix_pinchLeft hPA (isDensityMatrix_maxEntangledState A)
  refine le_antisymm (condGameRewardZero_le_one hT.isSubGameMatrix hd_st) ?_
  let d := Fintype.card A; let eA := Fintype.equivFin A
  let H : EndMat A := ∑ k : A, (((eA k : ℕ) + 1 : ℝ) : ℂ) • PA k
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.conjTranspose_smul, (hPAi k).1.eq]; simp
  let T_H := Matrix.toEuclideanLin H
  have hT_H : T_H.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℂ (EuclideanSpace ℂ A) = d := finrank_euclideanSpace
  let ψ := hT_H.eigenvectorBasis hn
  have hH_eig (z : Fin d) : H *ᵥ (ψ z).ofLp = (hH.eigenvalues₀ z : ℂ) • (ψ z).ofLp := by
    have h := congrArg WithLp.ofLp (hT_H.apply_eigenvectorBasis hn z)
    change (Matrix.toEuclideanLin H (ψ z)).ofLp = ((hH.eigenvalues₀ z : ℝ) : ℂ) • (ψ z).ofLp at h
    rwa [Matrix.toLpLin_apply] at h
  have hPH (k : A) : PA k * H = (((eA k : ℕ) + 1 : ℝ) : ℂ) • PA k := by
    simp only [H, Matrix.mul_sum, Matrix.mul_smul]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hPA.mul_eq_zero_of_ne hjk.symm, smul_zero])
      (by simp), (hPAi k).2]
  have hψ_norm (z : Fin d) := sum_norm_sq_orthonormalBasis ψ z
  have hex_owner (z : Fin d) :
      ∃ k₀ : A, ∀ k : A, PA k *ᵥ (ψ z).ofLp = if k = k₀ then (ψ z).ofLp else 0 := by
    have hsv : ∑ k : A, PA k *ᵥ (ψ z).ofLp = (ψ z).ofLp := by
      rw [← Matrix.sum_mulVec, hPAsum, Matrix.one_mulVec]
    have hne : (ψ z).ofLp ≠ 0 := fun h0 ↦ by simpa [h0] using hψ_norm z
    obtain ⟨k₀, _, hk₀⟩ : ∃ k₀ ∈ Finset.univ, PA k₀ *ᵥ (ψ z).ofLp ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (hsv.symm.trans (Finset.sum_eq_zero hall))
    have heq (k : A) :
        ((((eA k : ℕ) + 1 : ℝ) - hH.eigenvalues₀ z : ℝ) : ℂ) • (PA k *ᵥ (ψ z).ofLp) = 0 := by
      rw [Complex.ofReal_sub, sub_smul, ← Matrix.smul_mulVec, ← hPH, ← Matrix.mulVec_mulVec,
        hH_eig, Matrix.mulVec_smul, sub_self]
    have h_lam : ((eA k₀ : ℕ) + 1 : ℝ) = hH.eigenvalues₀ z :=
      sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp (heq k₀)).resolve_right hk₀))
    have hoth (k : A) (hk : k ≠ k₀) : PA k *ᵥ (ψ z).ofLp = 0 :=
      (smul_eq_zero.mp (heq k)).resolve_left <| Complex.ofReal_ne_zero.mpr <| sub_ne_zero.mpr <| by
        rw [← h_lam]
        exact fun hc ↦ hk (eA.injective (Fin.ext (by exact_mod_cast add_right_cancel hc)))
    refine ⟨k₀, fun k ↦ ?_⟩; by_cases hk : k = k₀
    · subst hk; simp only [↓reduceIte]
      exact (Finset.sum_eq_single k (fun j _ hj ↦ hoth j hj) (by simp)).symm.trans hsv
    · simp [hk, hoth k hk]
  choose owner howner using hex_owner
  let u : Fin d → A → ℂ := fun z ↦ star (ψ z).ofLp
  let Q : Fin d → EndMat A := fun z ↦ Matrix.vecMulVec (u z) (star (u z))
  have hQ_pure (z) : IsPureState (Q z) :=
    isPureState_iff.mpr ⟨u z, by simpa [u] using hψ_norm z, rfl⟩
  have hQ_pvm : IsRankOnePVM Q := isRankOnePVM_iff.mpr ⟨isProjectiveMeasurement_iff.mpr
    ⟨fun z ↦ ⟨(hQ_pure z).isHermitian, (hQ_pure z).mul_self⟩, by
      ext a b; simpa [Q, u, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, star_sum,
        apply_ite star] using
          congrArg (fun Z : EndMat A ↦ star (Z a b)) (sum_vecMulVec_orthonormalBasis ψ)⟩, hQ_pure⟩
  obtain ⟨z'₀⟩ := ‹Nonempty Z'›
  refine (le_condGameRewardZero_of_posSemidef hd_st.posSemidef hQ_pvm (fun _ ↦ z'₀)).trans_eq' ?_
  have hbranch (z : Fin (Fintype.card A)) :
      (tensorChannel LinearMap.id (isometricChannel (Q z))
        (pinchLeft PA (maxEntangledState A))).partialTraceRight =
      (Fintype.card A : ℝ)⁻¹ • Matrix.vecMulVec (ψ z).ofLp (star (ψ z).ofLp) := by
    have hun : unnormMaxEntangled A =
        ∑ i : A, ∑ j : A, Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single i j (1 : ℂ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [unnormMaxEntangled_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
      by_cases h : a₁ = b₁ ∧ a₂ = b₂
      · rcases h with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single a₁ (fun _ _ hi ↦ by simp [hi]) (by simp),
          Finset.sum_eq_single a₂ (fun _ _ hj ↦ by simp [hj]) (by simp)]; simp
      · simp only [h, ↓reduceIte]; symm
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind
    have hQ_tr (i j : A) : (isometricChannel (Q z) (Matrix.single i j 1)).trace =
        Matrix.vecMulVec (ψ z).ofLp (star (ψ z).ofLp) i j := by
      rw [isometricChannel_apply, (hQ_pure z).isHermitian.eq, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, (hQ_pure z).mul_self]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single j (fun _ _ hb ↦ by simp [hb.symm]) (by simp)]
      simp [Q, u, Matrix.vecMulVec_apply, mul_comm]
    rw [pinchLeft_eq_tensorChannel, tensorChannel_comp, LinearMap.id_comp, LinearMap.comp_id,
      maxEntangledState_def, hun, LinearMap.map_smul, Matrix.partialTraceRight_smul]
    simp only [map_sum, tensorChannel_kronecker]
    have hpt : (∑ i : A, ∑ j : A, pinchChannel PA (Matrix.single i j 1) ⊗ₖ
          isometricChannel (Q z) (Matrix.single i j 1)).partialTraceRight =
        pinchChannel PA (Matrix.vecMulVec (ψ z).ofLp (star (ψ z).ofLp)) := by
      have h1 : (∑ i : A, ∑ j : A, pinchChannel PA (Matrix.single i j 1) ⊗ₖ
            isometricChannel (Q z) (Matrix.single i j 1)).partialTraceRight =
          ∑ i : A, ∑ j : A, (isometricChannel (Q z) (Matrix.single i j 1)).trace •
            pinchChannel PA (Matrix.single i j 1) := by
        ext; simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Matrix.smul_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [h1]; simp_rw [hQ_tr, ← LinearMap.map_smul, ← map_sum, ← matrix_eq_sum_single]
    have hpinch : pinchChannel PA (Matrix.vecMulVec (ψ z).ofLp (star (ψ z).ofLp)) =
        Matrix.vecMulVec (ψ z).ofLp (star (ψ z).ofLp) := by
      simp only [pinchChannel, LinearMap.sum_apply, isometricChannel_apply,
        mul_vecMulVec_mul_conjTranspose, howner z]
      rw [Finset.sum_eq_single (owner z) (fun _ _ hk ↦ by simp [hk]) (by simp)]; simp
    rw [hpt, hpinch]; ext; simp [Complex.real_smul]
  rw [condGameStrategyVal_def]
  have hd_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hterm (z : Fin (Fintype.card A)) : ∑ w : Fin (Fintype.card A), T w z'₀ *
      kyFanNorm ((w : ℕ) + 1) ((tensorChannel LinearMap.id (isometricChannel (Q z))
        (pinchLeft PA (maxEntangledState A))).partialTraceRight) = (Fintype.card A : ℝ)⁻¹ := by
    rw [hbranch z]
    have hp_ψ := isPureState_iff.mpr ⟨(ψ z).ofLp, hψ_norm z, rfl⟩
    simp_rw [kyFanNorm_smul_of_nonneg _ (inv_nonneg.mpr hd_pos.le),
      kyFanNorm_of_isPureState hp_ψ (Nat.succ_le_succ (Nat.zero_le _)),
      mul_one, ← Finset.sum_mul, (isGameMatrix_iff.mp hT).2 z'₀, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hd_pos.ne'

/-- Section VI.B remark (part 2): $\phi^+_{AA}$ achieves reward `1` in every $p = 0$ complete game.
-/
theorem condGameRewardZero_maxEntangledState_eq_one {A Z' : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [Finite Z'] [Nonempty Z'] {T : Matrix (Fin (Fintype.card A)) Z' ℝ}
    (hT : IsGameMatrix T) : condGameRewardZero T (maxEntangledState A) = 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let Ptriv : A → EndMat A := fun a ↦ if a = a₀ then 1 else 0
  have hP : IsProjectiveMeasurement Ptriv := isProjectiveMeasurement_iff.mpr ⟨fun a ↦ by
    by_cases h : a = a₀ <;> simp [Ptriv, h, Matrix.isHermitian_one, Matrix.isHermitian_zero],
    by rw [Finset.sum_eq_single a₀ (fun _ _ ha ↦ by simp [Ptriv, ha]) (by simp)]; simp [Ptriv]⟩
  have hpinch : pinchLeft Ptriv (maxEntangledState A) = maxEntangledState A := by
    rw [pinchLeft_def, Finset.sum_eq_single a₀]
    · have hid : isometricChannel (1 : EndMat A) = LinearMap.id := by ext; simp
      simp [Ptriv, hid, tensorChannel_id_id]
    · intro a _ ha; have h0 : isometricChannel (0 : EndMat A) = 0 := by ext; simp
      simp [Ptriv, ha, h0, tensorChannel_def]
    · simp
  simpa [hpinch] using condGameRewardZero_pinchLeft_maxEntangledState hT hP

theorem condGameRewardZero_basisState_eq_maxEntangledState {A B Z' : Type*} [Fintype A]
    [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Finite Z'] [Nonempty Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : IsGameMatrix T) (a₀ : A) (b₀ : B) :
    condGameRewardZero T (basisState a₀ ⊗ₖ basisState b₀) = 1 ∧
      condGameRewardZero T (maxEntangledState A) = 1 :=
  ⟨condGameRewardZero_basisState_kronecker_eq_one hT a₀ b₀,
    condGameRewardZero_maxEntangledState_eq_one hT⟩

/-- Every complete conditional gambling game on $\phi^+_{AA}$ has optimal reward `1` for all
$p \in [0, 1]$. -/
theorem condGameReward_maxEntangledState {A Z' : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Finite Z'] [Nonempty Z'] {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : IsGameMatrix T)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    condGameReward T p (maxEntangledState A) = 1 := by
  have h1 : condGameRewardOne T (maxEntangledState A) = 1 := by
    have hset : { r : ℝ | ∃ PA : A → EndMat A,
        IsProjectiveMeasurement PA ∧ r = condGameRewardZero T (pinchLeft PA (maxEntangledState A)) }
        = {1} := Set.ext fun r ↦ ⟨fun ⟨PA, hPA, hr⟩ ↦
          hr.trans (condGameRewardZero_pinchLeft_maxEntangledState hT hPA),
          fun hr ↦ ⟨fun a ↦ basisState a, isProjectiveMeasurement_basisState A,
            hr.trans (condGameRewardZero_pinchLeft_maxEntangledState hT
              (isProjectiveMeasurement_basisState A)).symm⟩⟩
    rw [condGameRewardOne_def, hset, csInf_singleton]
  have _ := hp; rw [condGameReward_def, h1, condGameRewardZero_maxEntangledState_eq_one hT]; ring

private lemma kyFanNorm_sum_le {ι A B : Type*} [Fintype A] [Fintype B] (w : ℕ) (s : Finset ι)
    (F : ι → Matrix A B ℂ) : kyFanNorm w (∑ i ∈ s, F i) ≤ ∑ i ∈ s, kyFanNorm w (F i) := by
  classical
  refine Finset.induction_on s (by simp) fun i t hit ih ↦ ?_
  rw [Finset.sum_insert hit, Finset.sum_insert hit]
  exact (kyFanNorm_add_le w _ _).trans (add_le_add le_rfl ih)

/-- Every density matrix $\omega_A$ has Ky Fan $k$-norm at least $\|\mathbf{u}_A\|_{(k)}$. -/
theorem kyFanNorm_maxMixedState_le_of_isDensityMatrix {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] {ω : EndMat A} (hω : ω.IsDensityMatrix) (k : ℕ) :
    kyFanNorm k (maxMixedState A) ≤ kyFanNorm k ω := by
  let d := Fintype.card A; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  rw [kyFanNorm_maxMixedState A k]
  rcases le_or_gt d k with hdk | hkd
  · rw [min_eq_right (Nat.cast_le.mpr hdk), div_self hd_pos.ne',
      IsDensityMatrix.kyFanNorm_of_card_le hω hdk]
  · rw [min_eq_left (Nat.cast_le.mpr hkd.le), div_le_iff₀ hd_pos]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hω.posSemidef]
      let lam := hω.isHermitian.eigenvalues₀
      have hanti : Antitone lam := hω.isHermitian.eigenvalues₀_antitone
      let k₀ : Fin d := ⟨k, hkd⟩; let m : Fin d := ⟨k - 1, by omega⟩
      have hfilt : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k) = Finset.Iio k₀ := by
        ext i; simp [k₀, Fin.lt_def]
      rw [hfilt]
      have htot : ∑ i ∈ Finset.Iio k₀, lam i + ∑ j ∈ Finset.Ici k₀, lam j = 1 := by
        have hp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
          (fun i : Fin d ↦ i < k₀) lam
        have h1 : (Finset.univ.filter fun i : Fin d ↦ i < k₀) = Finset.Iio k₀ := by ext; simp
        have h2 : (Finset.univ.filter fun i : Fin d ↦ ¬ i < k₀) = Finset.Ici k₀ := by ext; simp
        rw [h1, h2] at hp; exact hp.trans (sum_eigenvalues₀_eq_one hω)
      have hS_lb : (k : ℝ) * lam m ≤ ∑ i ∈ Finset.Iio k₀, lam i := by
        simpa [Fin.card_Iio, k₀, nsmul_eq_mul] using Finset.card_nsmul_le_sum (Finset.Iio k₀)
          lam (lam m) fun i hi ↦ hanti (Fin.le_def.mpr (by
            have hlt : i < k₀ := Finset.mem_Iio.mp hi
            have hlt' : i.1 < k := hlt; change i.1 ≤ k - 1; omega))
      have hSc_ub : ∑ j ∈ Finset.Ici k₀, lam j ≤ ((d - k : ℕ) : ℝ) * lam m := by
        simpa [Fin.card_Ici, k₀, nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.Ici k₀)
          lam (lam m) fun j hj ↦ hanti (Fin.le_def.mpr (by
            have hge : k₀ ≤ j := Finset.mem_Ici.mp hj
            have hge' : k ≤ j.1 := hge; change k - 1 ≤ j.1; omega))
      have h1 : (k : ℝ) * ∑ j ∈ Finset.Ici k₀, lam j ≤
          ((d - k : ℕ) : ℝ) * ∑ i ∈ Finset.Iio k₀, lam i :=
        (mul_le_mul_of_nonneg_left hSc_ub (Nat.cast_nonneg k)).trans <| by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hS_lb (Nat.cast_nonneg _)
      have hd_cast : (k : ℝ) + ((d - k : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hkd.le
      calc (k : ℝ) = (k : ℝ) * (∑ i ∈ Finset.Iio k₀, lam i + ∑ j ∈ Finset.Ici k₀, lam j) := by
            rw [htot, mul_one]
        _ = (k : ℝ) * ∑ i ∈ Finset.Iio k₀, lam i + (k : ℝ) * ∑ j ∈ Finset.Ici k₀, lam j :=
            mul_add _ _ _
        _ ≤ (k : ℝ) * ∑ i ∈ Finset.Iio k₀, lam i +
              ((d - k : ℕ) : ℝ) * ∑ i ∈ Finset.Iio k₀, lam i := add_le_add le_rfl h1
        _ = (∑ i ∈ Finset.Iio k₀, lam i) * (d : ℝ) := by rw [← add_mul, hd_cast, mul_comm]

/-- On $\mathbf{u}_A \otimes \sigma_B$, $R_{\mathcal{T}, 0} = \max_{z'} \sum_w t_{w|z'}
\|\mathbf{u}_A\|_{(w+1)}$, independent of $\sigma_B$. -/
theorem condGameRewardZero_maxMixedState_kronecker {A B Z' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype Z'] [Nonempty Z']
    (T : Matrix (Fin (Fintype.card A)) Z' ℝ) {σB : EndMat B} (hσB : σB.IsDensityMatrix) :
    condGameRewardZero T (maxMixedState A ⊗ₖ σB) =
      Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
        ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A) := by
  let U := Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
    ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A)
  have hpsd := (posSemidef_maxMixedState A).kronecker hσB.posSemidef
  have hval (PB : Fin (Fintype.card B) → EndMat B) (f : Fin (Fintype.card B) → Z') :
      condGameStrategyVal T (maxMixedState A ⊗ₖ σB) PB f =
        ∑ z, (isometricChannel (PB z) σB).trace.re *
          ∑ w, T w (f z) * kyFanNorm ((w : ℕ) + 1) (maxMixedState A) := by
    rw [condGameStrategyVal_def]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hpz := (isCPMap_isometricChannel (PB z)).posSemidef hσB.posSemidef
    have hpz_nn : 0 ≤ (isometricChannel (PB z) σB).trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun b _ ↦ posSemidef_diag_re_nonneg hpz b
    have hpz_eq : (isometricChannel (PB z) σB).trace =
        (((isometricChannel (PB z) σB).trace.re : ℝ) : ℂ) := by
      rw [Matrix.trace, Complex.re_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun b _ ↦ (posSemidef_diag_ofReal_re hpz b).symm
    have hpt : (tensorChannel LinearMap.id (isometricChannel (PB z))
        (maxMixedState A ⊗ₖ σB)).partialTraceRight =
        (isometricChannel (PB z) σB).trace.re • maxMixedState A := by
      rw [tensorChannel_kronecker, LinearMap.id_apply, Matrix.partialTraceRight_kronecker, hpz_eq]
      ext; simp [Complex.real_smul]
    rw [hpt, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [kyFanNorm_smul_of_nonneg _ hpz_nn]; ring
  have hsp (PB : Fin (Fintype.card B) → EndMat B) (hPB : IsRankOnePVM PB) :
      ∑ z, (isometricChannel (PB z) σB).trace.re = 1 := by
    simpa [pinchChannel, LinearMap.sum_apply, Matrix.trace_sum, Complex.re_sum, hσB.trace] using
      congrArg Complex.re (isTracePreserving_iff.mp
        (isQuantumChannel_pinchChannel (isRankOnePVM_iff.mp hPB).1).isTracePreserving σB)
  change condGameRewardZero T (maxMixedState A ⊗ₖ σB) = U
  refine le_antisymm (csSup_le (condGameRewardZero_set_nonempty T _) ?_) ?_
  · rintro _ ⟨PB, f, hPB, rfl⟩; rw [hval PB f]
    have hle_U (z) : ∑ w, T w (f z) * kyFanNorm ((w : ℕ) + 1) (maxMixedState A) ≤ U :=
      Finset.le_sup' (f := fun z' ↦ ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A))
        (Finset.mem_univ (f z))
    refine (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hle_U z)
      (by rw [Matrix.trace, Complex.re_sum]; exact Finset.sum_nonneg fun b _ ↦
        posSemidef_diag_re_nonneg ((isCPMap_isometricChannel (PB z)).posSemidef
          hσB.posSemidef) b)).trans_eq ?_
    rw [← Finset.sum_mul, hsp PB hPB, one_mul]
  · obtain ⟨z'₀, _, hz'₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun z' : Z' ↦ ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A))
    exact (le_condGameRewardZero_of_posSemidef hpsd (isRankOnePVM_compBasisPVM B)
      (fun _ ↦ z'₀)).trans_eq' (by
        rw [hval _ (fun _ ↦ z'₀), ← Finset.sum_mul, hsp _ (isRankOnePVM_compBasisPVM B),
          one_mul, ← hz'₀])

/-- Universal lower bound on $R_{\mathcal{T}, 1}(\rho_{AB})$ over all bipartite density matrices. -/
theorem le_condGameRewardOne_of_isDensityMatrix {A B Z' : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype B] [DecidableEq B] [Fintype Z'] [Nonempty Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z') {ρ : EndMat (A × B)}
    (hρ : ρ.IsDensityMatrix) :
    (Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
      ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A)) ≤
      condGameRewardOne T ρ := by
  refine le_csInf (condGameRewardOne_set_nonempty T ρ) ?_; rintro _ ⟨PA, hPA, rfl⟩
  let σ := pinchLeft PA ρ; have hσ := isDensityMatrix_pinchLeft hPA hρ
  have hσA : σ.partialTraceRight.IsDensityMatrix := by
    simpa only [partialTraceRightMap_apply] using
      (isQuantumChannel_partialTraceRightMap A B).isDensityMatrix hσ
  obtain ⟨z'₀, _, hz'₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun z' : Z' ↦ ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A))
  rw [hz'₀]
  refine (le_condGameRewardZero_of_posSemidef hσ.posSemidef (isRankOnePVM_compBasisPVM B)
    (fun _ ↦ z'₀)).trans' ?_
  rw [condGameStrategyVal_def, Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ ↦ ?_; rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left
    ((kyFanNorm_maxMixedState_le_of_isDensityMatrix hσA _).trans ?_) (hT w z'₀)
  rw [← sum_condBranch_eq_partialTraceRight (isRankOnePVM_iff.mp (isRankOnePVM_compBasisPVM B)).1 σ]
  exact kyFanNorm_sum_le _ _ _

private def dftPhase (d : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) / ↑d)
private lemma dftPhase_zero (d : ℕ) : dftPhase d 0 = 1 := by simp [dftPhase]
private lemma dftPhase_add (d : ℕ) (m n : ℤ) :
    dftPhase d (m + n) = dftPhase d m * dftPhase d n := by
  rw [dftPhase, dftPhase, dftPhase, ← Complex.exp_add]; congr 1; push_cast; ring
private lemma dftPhase_conj (d : ℕ) (n : ℤ) : star (dftPhase d n) = dftPhase d (-n) := by
  rw [dftPhase, dftPhase, RCLike.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast, map_intCast, Int.cast_neg]; ring
private lemma dftPhase_norm (d : ℕ) (n : ℤ) : ‖dftPhase d n‖ = 1 := by
  have h : 2 * ↑Real.pi * Complex.I * (n : ℂ) / ↑d =
      ((2 * Real.pi * (n : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [dftPhase, h, Complex.norm_exp_ofReal_mul_I]
private lemma dftPhase_sum_fin {d : ℕ} (hd : 0 < d) (j₁ j₂ : Fin d) :
    ∑ m : Fin d, dftPhase d (((j₁ : ℤ) - (j₂ : ℤ)) * (m : ℤ)) =
      if j₁ = j₂ then (d : ℂ) else 0 := by
  let r : ℤ := (j₁ : ℤ) - (j₂ : ℤ)
  have hpow (m : ℕ) : dftPhase d (r * (m : ℤ)) = dftPhase d r ^ m := by
    induction m with
    | zero => simp [dftPhase_zero]
    | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, dftPhase_add, ih, pow_succ]
  by_cases hj : j₁ = j₂
  · subst hj; simp [dftPhase_zero]
  · simp only [hj, ↓reduceIte]
    have hsum : ∑ m : Fin d, dftPhase d (r * (m : ℤ)) = ∑ m ∈ Finset.range d, dftPhase d r ^ m :=
      (Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ dftPhase d (r * (m : ℤ))) d).trans
        (Finset.sum_congr rfl fun m _ ↦ hpow m)
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hzd : dftPhase d r ^ d = 1 := by
      rw [← hpow d, dftPhase, show 2 * ↑Real.pi * Complex.I * ↑(r * ↑d) / ↑d =
        (r : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hd_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne : dftPhase d r ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (2 * ↑Real.pi * Complex.I) * (r : ℂ) =
          (2 * ↑Real.pi * Complex.I) * ((q * d : ℤ) : ℂ) := by
        have := (div_eq_iff hd_ne).mp hq; push_cast at this ⊢; linear_combination this
      have hrq : r = q * (d : ℤ) := by exact_mod_cast mul_left_cancel₀ hpi hmul
      have hr_ne : r ≠ 0 := sub_ne_zero.mpr fun h ↦ hj (Fin.ext (Int.ofNat.inj h))
      have hq_ne : q ≠ 0 := fun hq0 ↦ hr_ne (by simp [hrq, hq0])
      have habs : (d : ℤ) ≤ |r| := by
        rw [hrq, mul_comm, abs_mul, abs_of_pos (Nat.cast_pos.mpr hd : (0 : ℤ) < d)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg d) (Int.one_le_abs hq_ne)
      have hlt : |r| < (d : ℤ) := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      omega
    have hgeom := geom_sum_mul (dftPhase d r) d; rw [hzd, sub_self] at hgeom
    exact hsum.trans ((mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne))

private def dftVec {A : Type*} [Fintype A] (v : OrthonormalBasis A ℂ (EuclideanSpace ℂ A))
    (m : A) : EuclideanSpace ℂ A :=
  let d := Fintype.card A; let e := Fintype.equivFin A
  ∑ k : A, (((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftPhase d ((e m : ℤ) * (e k : ℤ))) • v k
private def dftMUB {A : Type*} [Fintype A] (v : OrthonormalBasis A ℂ (EuclideanSpace ℂ A))
    (m : A) : EndMat A :=
  Matrix.vecMulVec (dftVec v m).ofLp (star (dftVec v m).ofLp)

private lemma dftMUB_properties {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (v : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) :
    IsProjectiveMeasurement (dftMUB v) ∧
      ∀ k : A, pinchChannel (dftMUB v) (Matrix.vecMulVec (v k).ofLp (star (v k).ofLp)) =
        maxMixedState A := by
  let d := Fintype.card A; have hd : 0 < d := Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; let e : A ≃ Fin d := Fintype.equivFin A
  have hsq_i : ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
  have h_inner_v (m k : A) : ⟪dftVec v m, v k⟫_ℂ =
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftPhase d (- ((e m : ℤ) * (e k : ℤ))) := by
    rw [dftVec, sum_inner]
    simp only [inner_smul_left, orthonormal_iff_ite.mp v.orthonormal, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k (fun _ _ hk ↦ by simp [hk]) (by simp)]
    simp only [↓reduceIte, map_mul, map_inv₀, Complex.conj_ofReal]
    rw [← RCLike.star_def, dftPhase_conj]
  have hφ_on : Orthonormal ℂ (dftVec v) := orthonormal_iff_ite.mpr fun m₁ m₂ ↦ by
    change ⟪dftVec v m₁,
      ∑ k : A, (((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftPhase d ((e m₂ : ℤ) * (e k : ℤ))) • v k⟫_ℂ = _
    rw [inner_sum]; simp only [inner_smul_right, h_inner_v]
    have ht (k : A) : (((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftPhase d ((e m₂ : ℤ) * (e k : ℤ))) *
        (((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftPhase d (- ((e m₁ : ℤ) * (e k : ℤ)))) =
        (d : ℂ)⁻¹ * dftPhase d (((e m₂ : ℤ) - (e m₁ : ℤ)) * (e k : ℤ)) := by
      trans (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
          (dftPhase d ((e m₂ : ℤ) * (e k : ℤ)) * dftPhase d (- ((e m₁ : ℤ) * (e k : ℤ))))
      · ring
      · rw [hsq_i, ← dftPhase_add]; congr 2; ring
    simp_rw [ht, ← Finset.mul_sum,
      Equiv.sum_comp e (fun j : Fin d ↦ dftPhase d (((e m₂ : ℤ) - (e m₁ : ℤ)) * (j : ℤ))),
      dftPhase_sum_fin hd (e m₂) (e m₁)]
    by_cases hm : m₁ = m₂
    · subst hm; simp [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℂ) ≠ 0)]
    · have hne : e m₂ ≠ e m₁ := fun h ↦ hm (e.injective h.symm)
      simp [hm, hne]
  let bas := basisOfOrthonormalOfCardEqFinrank hφ_on finrank_euclideanSpace.symm
  have hφ_on' : Orthonormal ℂ ⇑bas := by rwa [coe_basisOfOrthonormalOfCardEqFinrank]
  let bF := bas.toOrthonormalBasis hφ_on'
  have hbF (m : A) : bF m = dftVec v m := by
    simp [bF, bas, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have h_sum_proj : ∑ m : A, dftMUB v m = 1 := by
    simpa [dftMUB, hbF] using sum_vecMulVec_orthonormalBasis bF
  have hφ_pure (m : A) : IsPureState (dftMUB v m) :=
    isPureState_iff.mpr ⟨(dftVec v m).ofLp, by simpa [hbF] using sum_norm_sq_orthonormalBasis bF m,
      rfl⟩
  refine ⟨isProjectiveMeasurement_iff.mpr
    ⟨fun m ↦ ⟨(hφ_pure m).isHermitian, (hφ_pure m).mul_self⟩, h_sum_proj⟩, fun k ↦ ?_⟩
  simp only [pinchChannel, LinearMap.sum_apply]
  have hterm (m : A) : isometricChannel (dftMUB v m)
      (Matrix.vecMulVec (v k).ofLp (star (v k).ofLp)) = (d : ℂ)⁻¹ • dftMUB v m := by
    rw [isometricChannel_apply, (hφ_pure m).isHermitian.eq]
    have hin : ∑ a : A, star ((dftVec v m).ofLp a) * (v k).ofLp a = ⟪dftVec v m, v k⟫_ℂ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    have hp : dftMUB v m * Matrix.vecMulVec (v k).ofLp (star (v k).ofLp) * dftMUB v m =
        (⟪dftVec v m, v k⟫_ℂ * star ⟪dftVec v m, v k⟫_ℂ) • dftMUB v m := by
      rw [← hin]; dsimp only [dftMUB]
      ext; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
        smul_eq_mul, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hns : ⟪dftVec v m, v k⟫_ℂ * star ⟪dftVec v m, v k⟫_ℂ = (d : ℂ)⁻¹ := by
      rw [h_inner_v m k, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), dftPhase_norm,
        mul_one]
      push_cast; rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le]; simp
    rw [hp, hns]
  simp_rw [hterm, ← Finset.smul_sum, h_sum_proj, maxMixedState_def]; rfl

/-- Unified MUB adversarial formula: whenever $\rho_{AB}$ is block-diagonal in a fixed orthonormal
basis of `A`, $R_{\mathcal{T}, 1}(\rho_{AB}) = \max_{z'} \sum_w t_{w|z'} \|\mathbf{u}_A\|_{(w+1)}$.
-/
theorem condGameRewardOne_eq_of_diag_orthonormalBasis {A B Z' : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype B] [DecidableEq B] [Fintype Z'] [Nonempty Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z') {ρ : EndMat (A × B)}
    (hρ : ρ.IsDensityMatrix) (v : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) (M : A → EndMat B)
    (hρ_eq : ρ = ∑ k : A, Matrix.vecMulVec (v k).ofLp (star (v k).ofLp) ⊗ₖ M k) :
    condGameRewardOne T ρ = Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
      ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A) := by
  refine le_antisymm ?_ (le_condGameRewardOne_of_isDensityMatrix hT hρ)
  obtain ⟨hP_mub, hpinch_v⟩ := dftMUB_properties v
  have hpinch_ρ : pinchLeft (dftMUB v) ρ = maxMixedState A ⊗ₖ ρ.partialTraceLeft := by
    have hptL : ρ.partialTraceLeft = ∑ k : A, M k := by
      rw [hρ_eq]
      have hs : (∑ k : A, Matrix.vecMulVec (v k).ofLp (star (v k).ofLp) ⊗ₖ M k).partialTraceLeft =
          ∑ k : A, (Matrix.vecMulVec (v k).ofLp (star (v k).ofLp) ⊗ₖ M k).partialTraceLeft := by
        ext; simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply]; exact Finset.sum_comm
      rw [hs]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.partialTraceLeft_kronecker, trace_vecMulVec_star,
        sum_norm_sq_orthonormalBasis v k, Complex.ofReal_one, one_smul]
    rw [pinchLeft_eq_tensorChannel, hρ_eq, map_sum]
    simp only [tensorChannel_kronecker, hpinch_v]; rw [← hρ_eq, hptL]
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  have hρB : ρ.partialTraceLeft.IsDensityMatrix := by
    simpa only [partialTraceLeftMap_apply] using
      (isQuantumChannel_partialTraceLeftMap A B).isDensityMatrix hρ
  exact (csInf_le (condGameRewardOne_bddBelow_of_posSemidef hT hρ.posSemidef)
    ⟨dftMUB v, hP_mub, rfl⟩).trans_eq
      (by rw [hpinch_ρ, condGameRewardZero_maxMixedState_kronecker T hρB])

theorem condGameRewardOne_kronecker {A B Z' : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype Z'] [Nonempty Z'] {T : Matrix (Fin (Fintype.card A)) Z' ℝ}
    (hT : ∀ w z', 0 ≤ T w z') {σA : EndMat A} (hσA : σA.IsDensityMatrix) {σB : EndMat B}
    (hσB : σB.IsDensityMatrix) :
    condGameRewardOne T (σA ⊗ₖ σB) = Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
      ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A) := by
  have _ := isDensityMatrix_nonempty hσA; let hH := hσA.isHermitian; let v := hH.eigenvectorBasis
  have hσA_eq : σA =
      ∑ k : A, (hH.eigenvalues k : ℂ) • Matrix.vecMulVec (v k).ofLp (star (v k).ofLp) := by
    ext i j; rw [hH.apply_eq_sum_eigenvalues i j, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.vecMulVec_apply, v, mul_assoc]
  exact condGameRewardOne_eq_of_diag_orthonormalBasis hT (isDensityMatrix_kronecker hσA hσB) v
    (fun k ↦ (hH.eigenvalues k : ℂ) • σB) (by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; conv_lhs => rw [hσA_eq]
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, mul_assoc, mul_left_comm])

/-- Lemma 7: when $d = |A| = |A'| \geq 2$, every product state $\sigma_{A'} \otimes \sigma_{B'}$ is
strictly majorized by $\phi^+_{AA}$ under conditional gambling games. -/
theorem strictGameConditionallyMajorizedBy_kronecker_maxEntangledState {A A' B' : Type*}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (hd : 2 ≤ Fintype.card A) (hcard : Fintype.card A = Fintype.card A') {σA : EndMat A'}
    (hσA : σA.IsDensityMatrix) {σB' : EndMat B'} (hσB' : σB'.IsDensityMatrix) :
    StrictGameConditionallyMajorizedBy (σA ⊗ₖ σB') (maxEntangledState A) := by
  have _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have _ : Nonempty A' := Fintype.card_pos_iff.mp (by omega)
  have _ := isDensityMatrix_nonempty hσB'
  have _ : Nonempty (Fin (max (Fintype.card A) (Fintype.card B'))) :=
    ⟨⟨0, lt_of_lt_of_le Fintype.card_pos (Nat.le_max_left _ _)⟩⟩
  have _ : Nonempty (Fin (max (Fintype.card B') (Fintype.card A))) :=
    ⟨⟨0, lt_of_lt_of_le Fintype.card_pos (Nat.le_max_right _ _)⟩⟩
  have hprod := isDensityMatrix_kronecker hσA hσB'
  rw [strictGameConditionallyMajorizedBy_def, gameConditionallyMajorizedBy_def,
    gameConditionallyMajorizedBy_def]
  refine ⟨⟨hcard, fun p hp T hT ↦ ?_⟩, fun ⟨_, hrev⟩ ↦ ?_⟩
  · rw [condGameReward_maxEntangledState hT hp]
    have hT' : IsGameMatrix (T.submatrix (Fin.cast hcard.symm) id) :=
      isGameMatrix_submatrix hT (Fin.castOrderIso hcard.symm).toEquiv id
    have h0 := condGameRewardZero_le_one hT'.isSubGameMatrix hprod
    have h1 : condGameRewardOne (T.submatrix (Fin.cast hcard.symm) id) (σA ⊗ₖ σB') ≤ 1 :=
      (csInf_le (condGameRewardOne_bddBelow_of_posSemidef (isGameMatrix_iff.mp hT').1
        hprod.posSemidef) ⟨fun a' ↦ basisState a', isProjectiveMeasurement_basisState A',
          rfl⟩).trans (condGameRewardZero_le_one hT'.isSubGameMatrix
            (isDensityMatrix_pinchLeft (isProjectiveMeasurement_basisState A') hprod))
    rw [condGameReward_def]
    linarith [mul_le_mul_of_nonneg_left h1 hp.1,
      mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp.2)]
  · let w₀ : Fin (Fintype.card A') := ⟨0, by omega⟩
    let Z₀ := Fin (max (Fintype.card B') (Fintype.card A))
    have hT₀ := isGameMatrix_fixedWGameMatrix Z₀ w₀
    have hineq := hrev 1 ⟨zero_le_one, le_rfl⟩ (fixedWGameMatrix Z₀ w₀) hT₀
    have hT₀' : IsGameMatrix ((fixedWGameMatrix Z₀ w₀).submatrix (Fin.cast ‹_›) id) :=
      isGameMatrix_submatrix hT₀ (Fin.castOrderIso ‹_›).toEquiv id
    rw [condGameReward_maxEntangledState hT₀' ⟨zero_le_one, le_rfl⟩,
      condGameReward_one, condGameRewardOne_kronecker (isGameMatrix_iff.mp hT₀).1 hσA hσB']
        at hineq
    have hconst (z' : Z₀) : ∑ w : Fin (Fintype.card A'),
        fixedWGameMatrix Z₀ w₀ w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A') =
          1 / (Fintype.card A' : ℝ) := by
      rw [Finset.sum_eq_single w₀ (fun _ _ hw ↦ by simp [hw]) (by simp)]
      simp only [fixedWGameMatrix_apply, ↓reduceIte, one_mul, w₀, zero_add,
        kyFanNorm_maxMixedState A' 1]
      rw [min_eq_left (by exact_mod_cast (by omega : 1 ≤ Fintype.card A')), Nat.cast_one]
    simp_rw [hconst, Finset.sup'_const, ← hcard] at hineq
    have hd_gt : (1 : ℝ) < Fintype.card A := by exact_mod_cast hd
    have : (Fintype.card A : ℝ) ≤ 1 := by
      rwa [le_div_iff₀ (by linarith : (0 : ℝ) < Fintype.card A), one_mul] at hineq
    linarith

private lemma condGameRewardZero_kronecker_punit {A : Type u} {Z' : Type*} [Fintype A]
    [DecidableEq A] [Fintype Z'] [Nonempty Z'] (T : Matrix (Fin (Fintype.card A)) Z' ℝ)
    {X : EndMat A} (hX : X.PosSemidef) :
    condGameRewardZero T (X ⊗ₖ (1 : EndMat PUnit.{u + 1})) =
      Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
        ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) X := by
  have hpsd := hX.kronecker (Matrix.PosSemidef.one : (1 : EndMat PUnit.{u + 1}).PosSemidef)
  have hf : Fintype.card PUnit.{u + 1} = 1 := Fintype.card_punit
  let z₀ : Fin (Fintype.card PUnit.{u + 1}) := ⟨0, by omega⟩
  have hval (PB : Fin (Fintype.card PUnit.{u + 1}) → EndMat PUnit.{u + 1})
      (hPB : IsRankOnePVM PB) (g : Fin (Fintype.card PUnit.{u + 1}) → Z') :
      condGameStrategyVal T (X ⊗ₖ (1 : EndMat PUnit.{u + 1})) PB g =
        ∑ w : Fin (Fintype.card A), T w (g z₀) * kyFanNorm ((w : ℕ) + 1) X := by
    have hzu (z : Fin (Fintype.card PUnit.{u + 1})) : z = z₀ := Fin.ext (by omega)
    have hPB0 : PB z₀ = 1 := by
      have hs := (isProjectiveMeasurement_iff.mp (isRankOnePVM_iff.mp hPB).1).2
      rwa [Finset.sum_eq_single z₀ (fun z _ hz ↦ (hz (hzu z)).elim)
        (fun hz ↦ (hz (Finset.mem_univ z₀)).elim)] at hs
    rw [condGameStrategyVal_def,
      Finset.sum_eq_single z₀ (fun z _ hz ↦ (hz (hzu z)).elim)
        (fun hz ↦ (hz (Finset.mem_univ z₀)).elim),
      hPB0, tensorChannel_kronecker, LinearMap.id_apply, isometricChannel_apply,
      Matrix.partialTraceRight_kronecker]
    have htr1 : ((1 : EndMat PUnit.{u + 1}) * 1 * (1 : EndMat PUnit.{u + 1})ᴴ).trace = 1 := by simp
    rw [htr1, one_smul]
  refine le_antisymm (csSup_le (condGameRewardZero_set_nonempty T _) ?_) ?_
  · rintro _ ⟨PB, g, hPB, rfl⟩; rw [hval PB hPB g]
    exact Finset.le_sup' (fun z' : Z' ↦ ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1) X)
      (Finset.mem_univ _)
  · obtain ⟨z'₀, _, hz'₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun z' : Z' ↦ ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) X)
    rw [hz'₀]
    exact (le_condGameRewardZero_of_posSemidef hpsd (isRankOnePVM_compBasisPVM PUnit.{u + 1})
      (fun _ ↦ z'₀)).trans_eq' (hval _ (isRankOnePVM_compBasisPVM PUnit.{u + 1}) (fun _ ↦ z'₀))

/-- Lemma 8: when system `B` is trivial (`PUnit`), game conditional majorization is equivalent to
standard vector majorization of the eigenvalue spectra. -/
theorem gameConditionallyMajorizedBy_kronecker_one_iff_majorizedBy {A : Type u} [Fintype A]
    [DecidableEq A] {σA ρA : EndMat A} (hσ : σA.IsDensityMatrix) (hρ : ρA.IsDensityMatrix) :
    GameConditionallyMajorizedBy (σA ⊗ₖ (1 : EndMat PUnit.{u + 1}))
        (ρA ⊗ₖ (1 : EndMat PUnit.{u + 1})) ↔
      TauCeti.MajorizedBy (fun k ↦ hσ.isHermitian.eigenvalues₀ k)
        (fun k ↦ hρ.isHermitian.eigenvalues₀ k) := by
  have _ := isDensityMatrix_nonempty hσ
  have h1_dens : (1 : EndMat PUnit.{u + 1}).IsDensityMatrix :=
    (show (1 : EndMat PUnit.{u + 1}) = maxMixedState PUnit.{u + 1} by
      ext ⟨⟩ ⟨⟩; simp [maxMixedState_apply]) ▸ isDensityMatrix_maxMixedState PUnit.{u + 1}
  let Z₀ := Fin (max (Fintype.card PUnit.{u + 1}) (Fintype.card PUnit.{u + 1}))
  have _ : Nonempty Z₀ := ⟨⟨0, by simp⟩⟩
  have hkf_eq (ω : EndMat A) (hω : ω.IsDensityMatrix) (w : Fin (Fintype.card A)) :
      kyFanNorm ((w : ℕ) + 1) ω = ∑ i ∈ Finset.Iic w, hω.isHermitian.eigenvalues₀ i := by
    rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hω.posSemidef]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    omega
  rw [gameConditionallyMajorizedBy_iff_zero_and_one,
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    TauCeti.decSort_eq_self_of_antitone hσ.isHermitian.eigenvalues₀_antitone,
    TauCeti.decSort_eq_self_of_antitone hρ.isHermitian.eigenvalues₀_antitone]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨fun w ↦ ?_,
      (sum_eigenvalues₀_eq_one hσ).trans (sum_eigenvalues₀_eq_one hρ).symm⟩,
    fun ⟨hle, _⟩ ↦ ⟨rfl, fun T hT ↦ ?_⟩⟩
  · have h0 := (h (fixedWGameMatrix Z₀ w) (isGameMatrix_fixedWGameMatrix Z₀ w)).1
    have hsub_id : (fixedWGameMatrix Z₀ w).submatrix (Fin.cast rfl) id = fixedWGameMatrix Z₀ w := by
      ext; rfl
    rw [hsub_id, condGameRewardZero_kronecker_punit _ hσ.posSemidef,
      condGameRewardZero_kronecker_punit _ hρ.posSemidef] at h0
    have hconst (ω : EndMat A) :
        (Finset.univ.sup' Finset.univ_nonempty fun z' : Z₀ ↦
          ∑ w', fixedWGameMatrix Z₀ w w' z' * kyFanNorm ((w' : ℕ) + 1) ω) =
        kyFanNorm ((w : ℕ) + 1) ω := by
      have hz (z' : Z₀) : ∑ w', fixedWGameMatrix Z₀ w w' z' * kyFanNorm ((w' : ℕ) + 1) ω =
          kyFanNorm ((w : ℕ) + 1) ω := by
        rw [Finset.sum_eq_single w (fun _ _ hw' ↦ by simp [hw']) (by simp)]; simp
      simp_rw [hz, Finset.sup'_const]
    rwa [hconst σA, hconst ρA, hkf_eq σA hσ w, hkf_eq ρA hρ w] at h0
  · obtain ⟨hT0, _⟩ := isGameMatrix_iff.mp hT
    have hsub_id : T.submatrix (Fin.cast rfl) id = T := by ext; rfl
    rw [hsub_id, condGameRewardZero_kronecker_punit T hσ.posSemidef,
      condGameRewardZero_kronecker_punit T hρ.posSemidef,
      condGameRewardOne_kronecker hT0 hσ h1_dens, condGameRewardOne_kronecker hT0 hρ h1_dens]
    refine ⟨Finset.sup'_le Finset.univ_nonempty _ fun z' _ ↦ ?_, le_rfl⟩
    refine (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (hT0 w z')).trans
      (Finset.le_sup' (fun z'' ↦ ∑ w, T w z'' * kyFanNorm ((w : ℕ) + 1) ρA) (Finset.mem_univ z'))
    rw [hkf_eq σA hσ w, hkf_eq ρA hρ w]; exact hle w
end MaxEntangledAndMUB

end Papers.arxiv_2110_15330
