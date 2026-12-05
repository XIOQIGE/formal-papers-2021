module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Dai, "Minimum leader selection for
   Structural Controllability of Undirected Graphs with Leader-follower Framework",
   arXiv:2112.01169, https://arxiv.org/abs/2112.01169. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Definitions and Spectral Preliminaries for Minimal Perfect Critical Sets

This module establishes the core definitions and spectral preliminaries for structural
controllability of undirected graphs via minimal perfect critical sets (MPCS), corresponding to
Sections 1.2, 2, and 3.1 of Li Dai's *Minimum leader selection for Structural Controllability of
Undirected Graphs with Leader-follower Framework* (`arXiv:2112.01169`).

## Main declarations

- `Papers.arxiv_2112_01169.followerStateMatrix`, `followerInputMatrix`, `IsLeaderControllable`,
  and `isLeaderControllable_iff_controllabilityRank`.
- `Papers.arxiv_2112_01169.IsLaplacianEigenvector`, `IsCriticalSet`, `IsCriticalKSet`,
  `IsPerfectCriticalSet`, `IsPerfectCriticalKSet`, `IsMinimalPerfectCriticalSet`,
  `IsMinimalPerfectCriticalKSet`, `IsMinimumLeaderSet`.
- `Papers.arxiv_2112_01169.neighborsIn`, `simplifiedVerts`, `simplifiedGraph`,
  `simplifiedS`, `simplifiedCompl`.
- Spectral helpers `exists_real_eigenvector_of_complex_symm`,
  `IsLaplacianEigenvector.sum_eq_zero_of_exists_zero`, and `exists_eigenvector_induce_sum_zero`.

## Source correspondence

- `main.tex` §1.2 (L76-98): Laplacian matrix, follower dynamics,
  and Kalman controllability rank condition.
- `main.tex` §2: critical set, perfect critical set, and minimal perfect critical set.
- `main.tex` §3.1 (L305-314): simplification graph `\tilde{G}`.

## Formalization Notes

- In `\label{definition2}`, the second sentence asks for an eigenvector satisfying
  `y_v ≠ 0` for all `v ∈ S` without repeating `y_{\overline{S}} = 0`; the preceding sentence
  ("Let `S` be a critical set") and the Section 2 example (`\{v_1,v_2,v_3,v_4\}` is a CS but
  not a PCS) confirm that the inducing eigenvector must vanish outside `S`.
-/

public section

namespace Papers.arxiv_2112_01169

open scoped Matrix

section CoreDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The follower-to-follower Laplacian submatrix `L_{F → F}` governing the unforced follower
dynamics in the leader-follower consensus system. -/
def followerStateMatrix (F : Finset V) : Matrix {v : V // v ∈ F} {v : V // v ∈ F} ℝ :=
  (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val

/-- Definitional formula for `followerStateMatrix`. -/
theorem followerStateMatrix_def (F : Finset V) :
    followerStateMatrix G F = (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val := by
  rw [followerStateMatrix]

/-- Entrywise evaluation of `followerStateMatrix`. -/
@[simp]
lemma followerStateMatrix_apply (F : Finset V) (i j : {v : V // v ∈ F}) :
    followerStateMatrix G F i j = G.lapMatrix ℝ i.1 j.1 := by
  rw [followerStateMatrix_def, Matrix.submatrix_apply]

/-- The follower-to-leader Laplacian submatrix `L_{F → \overline{F}}` acting as the control input
matrix in the leader-follower consensus system. -/
def followerInputMatrix (F : Finset V) : Matrix {v : V // v ∈ F} {v : V // v ∈ Fᶜ} ℝ :=
  (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val

/-- Definitional formula for `followerInputMatrix`. -/
theorem followerInputMatrix_def (F : Finset V) :
    followerInputMatrix G F = (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val := by
  rw [followerInputMatrix]

/-- Entrywise evaluation of `followerInputMatrix`. -/
@[simp]
lemma followerInputMatrix_apply (F : Finset V) (i : {v : V // v ∈ F})
    (j : {v : V // v ∈ Fᶜ}) :
    followerInputMatrix G F i j = G.lapMatrix ℝ i.1 j.1 := by
  rw [followerInputMatrix_def, Matrix.submatrix_apply]

/-- Controllability of `G` with follower set `F` (and leader set `Fᶜ`), defined as linear system
controllability of the pair `(L_{F → F}, L_{F → Fᶜ})`. -/
def IsLeaderControllable (F : Finset V) : Prop :=
  Matrix.IsControllable (followerStateMatrix G F) (followerInputMatrix G F)

/-- Definitional characterization of `IsLeaderControllable`. -/
theorem isLeaderControllable_def (F : Finset V) :
    IsLeaderControllable G F =
      Matrix.IsControllable (followerStateMatrix G F) (followerInputMatrix G F) := by
  rw [IsLeaderControllable]

/-- Unfolding equivalence for `IsLeaderControllable`. -/
@[simp]
lemma isLeaderControllable_iff (F : Finset V) :
    IsLeaderControllable G F ↔
      Matrix.IsControllable (followerStateMatrix G F) (followerInputMatrix G F) := by
  rw [isLeaderControllable_def]

/-- Kalman's controllability rank condition: `G` is controllable under leader set `Fᶜ` if and
only if the controllability matrix `[B, AB, ..., A^{N-1}B]` has full row rank `F.card`. -/
theorem isLeaderControllable_iff_controllabilityRank (F : Finset V) :
    IsLeaderControllable G F ↔
      Matrix.controllabilityRank (followerStateMatrix G F) (followerInputMatrix G F) =
        F.card := by
  rw [isLeaderControllable_iff, ← Matrix.controllabilityRank_eq_card_iff_isControllable,
    Fintype.card_coe]

/-- Predicate expressing that `y : V → ℝ` is a nonzero real eigenvector of `G.lapMatrix ℝ` with
eigenvalue `μ`. -/
def IsLaplacianEigenvector (μ : ℝ) (y : V → ℝ) : Prop :=
  y ≠ 0 ∧ G.lapMatrix ℝ *ᵥ y = μ • y

/-- Definitional formula for `IsLaplacianEigenvector`. -/
theorem isLaplacianEigenvector_def (μ : ℝ) (y : V → ℝ) :
    IsLaplacianEigenvector G μ y = (y ≠ 0 ∧ G.lapMatrix ℝ *ᵥ y = μ • y) := by
  rw [IsLaplacianEigenvector]

/-- Unfolding equivalence for `IsLaplacianEigenvector`. -/
@[simp]
lemma isLaplacianEigenvector_iff (μ : ℝ) (y : V → ℝ) :
    IsLaplacianEigenvector G μ y ↔ y ≠ 0 ∧ G.lapMatrix ℝ *ᵥ y = μ • y := by
  rw [isLaplacianEigenvector_def]

variable {G} in
/-- Nonzero property of a Laplacian eigenvector. -/
lemma IsLaplacianEigenvector.ne_zero {μ : ℝ} {y : V → ℝ}
    (hy : IsLaplacianEigenvector G μ y) : y ≠ 0 :=
  (isLaplacianEigenvector_iff G μ y).mp hy |>.1

variable {G} in
/-- Eigenvalue equation of a Laplacian eigenvector. -/
lemma IsLaplacianEigenvector.mulVec_eq {μ : ℝ} {y : V → ℝ}
    (hy : IsLaplacianEigenvector G μ y) : G.lapMatrix ℝ *ᵥ y = μ • y :=
  (isLaplacianEigenvector_iff G μ y).mp hy |>.2

variable {G} in
/-- Coordinatewise eigenvalue equation for a Laplacian eigenvector. -/
theorem IsLaplacianEigenvector.apply_eq {μ : ℝ} {y : V → ℝ}
    (hy : IsLaplacianEigenvector G μ y) (v : V) :
    (G.degree v : ℝ) * y v - ∑ u ∈ G.neighborFinset v, y u = μ * y v := by
  have h := congrFun hy.mulVec_eq v
  rw [SimpleGraph.lapMatrix_mulVec_apply] at h
  simpa [Pi.smul_apply, smul_eq_mul] using h

variable {G} in
/-- At any vertex where an inducing eigenvector vanishes, the sum of its values over neighbors
is zero. -/
theorem IsLaplacianEigenvector.sum_neighbors_eq_zero {μ : ℝ} {y : V → ℝ}
    (hy : IsLaplacianEigenvector G μ y) {v : V} (hv : y v = 0) :
    ∑ u ∈ G.neighborFinset v, y u = 0 := by
  have h := hy.apply_eq v
  rw [hv, mul_zero, mul_zero, zero_sub, neg_eq_zero] at h
  exact h

/-- A nonempty subset `S : Finset V` is a *critical set* (CS) if there exists a Laplacian
eigenvector `y` vanishing outside `S`. -/
def IsCriticalSet (S : Finset V) : Prop :=
  S.Nonempty ∧ ∃ (μ : ℝ) (y : V → ℝ), IsLaplacianEigenvector G μ y ∧ ∀ v ∉ S, y v = 0

/-- Definitional characterization of `IsCriticalSet`. -/
theorem isCriticalSet_def (S : Finset V) :
    IsCriticalSet G S =
      (S.Nonempty ∧ ∃ (μ : ℝ) (y : V → ℝ), IsLaplacianEigenvector G μ y ∧ ∀ v ∉ S, y v = 0) := by
  rw [IsCriticalSet]

/-- Unfolding equivalence for `IsCriticalSet`. -/
@[simp]
lemma isCriticalSet_iff (S : Finset V) :
    IsCriticalSet G S ↔
      S.Nonempty ∧ ∃ (μ : ℝ) (y : V → ℝ), IsLaplacianEigenvector G μ y ∧ ∀ v ∉ S, y v = 0 := by
  rw [isCriticalSet_def]

/-- A *critical `k`-set* is a critical set of cardinality `k`. -/
def IsCriticalKSet (S : Finset V) (k : ℕ) : Prop :=
  IsCriticalSet G S ∧ S.card = k

/-- Unfolding equivalence for `IsCriticalKSet`. -/
@[simp]
lemma isCriticalKSet_iff (S : Finset V) (k : ℕ) :
    IsCriticalKSet G S k ↔ IsCriticalSet G S ∧ S.card = k := by
  rw [IsCriticalKSet]

/-- A subset `S : Finset V` is a *perfect critical set* (PCS) if it is nonempty and there exists a
Laplacian eigenvector `y` that vanishes outside `S` and is nonzero on every vertex of `S`. -/
def IsPerfectCriticalSet (S : Finset V) : Prop :=
  S.Nonempty ∧
    ∃ (μ : ℝ) (y : V → ℝ), IsLaplacianEigenvector G μ y ∧ (∀ v ∉ S, y v = 0) ∧ ∀ v ∈ S, y v ≠ 0

/-- Definitional characterization of `IsPerfectCriticalSet`. -/
theorem isPerfectCriticalSet_def (S : Finset V) :
    IsPerfectCriticalSet G S =
      (S.Nonempty ∧ ∃ (μ : ℝ) (y : V → ℝ),
        IsLaplacianEigenvector G μ y ∧ (∀ v ∉ S, y v = 0) ∧ ∀ v ∈ S, y v ≠ 0) := by
  rw [IsPerfectCriticalSet]

/-- Unfolding equivalence for `IsPerfectCriticalSet`. -/
@[simp]
lemma isPerfectCriticalSet_iff (S : Finset V) :
    IsPerfectCriticalSet G S ↔
      S.Nonempty ∧ ∃ (μ : ℝ) (y : V → ℝ),
        IsLaplacianEigenvector G μ y ∧ (∀ v ∉ S, y v = 0) ∧ ∀ v ∈ S, y v ≠ 0 := by
  rw [isPerfectCriticalSet_def]

variable {G} in
/-- Every perfect critical set is a critical set. -/
theorem IsPerfectCriticalSet.isCriticalSet {S : Finset V} (hS : IsPerfectCriticalSet G S) :
    IsCriticalSet G S := by
  rw [isPerfectCriticalSet_iff] at hS
  rw [isCriticalSet_iff]
  obtain ⟨hne, μ, y, hy, hzero, _⟩ := hS
  exact ⟨hne, μ, y, hy, hzero⟩

/-- A *perfect critical `k`-set* is a perfect critical set of cardinality `k`. -/
def IsPerfectCriticalKSet (S : Finset V) (k : ℕ) : Prop :=
  IsPerfectCriticalSet G S ∧ S.card = k

/-- Unfolding equivalence for `IsPerfectCriticalKSet`. -/
@[simp]
lemma isPerfectCriticalKSet_iff (S : Finset V) (k : ℕ) :
    IsPerfectCriticalKSet G S k ↔ IsPerfectCriticalSet G S ∧ S.card = k := by
  rw [IsPerfectCriticalKSet]

/-- A *minimal perfect critical set* (MPCS) is a perfect critical set with no proper subset that
is also a perfect critical set. -/
def IsMinimalPerfectCriticalSet (S : Finset V) : Prop :=
  IsPerfectCriticalSet G S ∧ ∀ T : Finset V, T ⊂ S → ¬ IsPerfectCriticalSet G T

/-- Definitional characterization of `IsMinimalPerfectCriticalSet`. -/
theorem isMinimalPerfectCriticalSet_def (S : Finset V) :
    IsMinimalPerfectCriticalSet G S =
      (IsPerfectCriticalSet G S ∧ ∀ T : Finset V, T ⊂ S → ¬ IsPerfectCriticalSet G T) := by
  rw [IsMinimalPerfectCriticalSet]

/-- Unfolding equivalence for `IsMinimalPerfectCriticalSet`. -/
@[simp]
lemma isMinimalPerfectCriticalSet_iff (S : Finset V) :
    IsMinimalPerfectCriticalSet G S ↔
      IsPerfectCriticalSet G S ∧ ∀ T : Finset V, T ⊂ S → ¬ IsPerfectCriticalSet G T := by
  rw [isMinimalPerfectCriticalSet_def]

/-- A *minimal perfect critical `k`-set* is a minimal perfect critical set of cardinality `k`. -/
def IsMinimalPerfectCriticalKSet (S : Finset V) (k : ℕ) : Prop :=
  IsMinimalPerfectCriticalSet G S ∧ S.card = k

/-- Unfolding equivalence for `IsMinimalPerfectCriticalKSet`. -/
@[simp]
lemma isMinimalPerfectCriticalKSet_iff (S : Finset V) (k : ℕ) :
    IsMinimalPerfectCriticalKSet G S k ↔ IsMinimalPerfectCriticalSet G S ∧ S.card = k := by
  rw [IsMinimalPerfectCriticalKSet]

/-- A leader set `L : Finset V` is a *minimum leader set* if `G` is controllable under `L`
(i.e. with follower set `Lᶜ`) and every leader set rendering `G` controllable has cardinality at
least `L.card`. -/
def IsMinimumLeaderSet (L : Finset V) : Prop :=
  IsLeaderControllable G Lᶜ ∧ ∀ L' : Finset V, IsLeaderControllable G L'ᶜ → L.card ≤ L'.card

/-- Unfolding equivalence for `IsMinimumLeaderSet`. -/
@[simp]
lemma isMinimumLeaderSet_iff (L : Finset V) :
    IsMinimumLeaderSet G L ↔
      IsLeaderControllable G Lᶜ ∧
        ∀ L' : Finset V, IsLeaderControllable G L'ᶜ → L.card ≤ L'.card := by
  rw [IsMinimumLeaderSet]

/-- The neighbor subset `N_S(v) = {u ∈ S | G.Adj v u}` of `v` inside `S`. -/
def neighborsIn (S : Finset V) (v : V) : Finset V :=
  G.neighborFinset v ∩ S

/-- Definitional formula for `neighborsIn`. -/
theorem neighborsIn_def (S : Finset V) (v : V) :
    neighborsIn G S v = G.neighborFinset v ∩ S := by
  rw [neighborsIn]

/-- Membership characterization for `neighborsIn`. -/
@[simp]
lemma mem_neighborsIn_iff (S : Finset V) (v u : V) :
    u ∈ neighborsIn G S v ↔ G.Adj v u ∧ u ∈ S := by
  simp [neighborsIn_def, SimpleGraph.mem_neighborFinset]

/-- The vertex subset of the simplification graph `\tilde{G}` associated with `S`, obtained by
deleting vertices `v ∉ S` whose `S`-neighborhood is either `S` or empty. -/
def simplifiedVerts (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∈ S ∨ ((neighborsIn G S v).Nonempty ∧ neighborsIn G S v ≠ S)

/-- Definitional formula for `simplifiedVerts`. -/
theorem simplifiedVerts_def (S : Finset V) :
    simplifiedVerts G S =
      Finset.univ.filter fun v ↦
        v ∈ S ∨ ((neighborsIn G S v).Nonempty ∧ neighborsIn G S v ≠ S) := by
  rw [simplifiedVerts]

/-- Membership characterization for `simplifiedVerts`. -/
@[simp]
lemma mem_simplifiedVerts_iff (S : Finset V) (v : V) :
    v ∈ simplifiedVerts G S ↔
      v ∈ S ∨ ((neighborsIn G S v).Nonempty ∧ neighborsIn G S v ≠ S) := by
  simp [simplifiedVerts_def]

/-- Every vertex of `S` belongs to `simplifiedVerts G S`. -/
lemma subset_simplifiedVerts (S : Finset V) : S ⊆ simplifiedVerts G S := by
  intro v hv
  simp [hv]

/-- The simplification graph `\tilde{G}` induced on `simplifiedVerts G S`. -/
def simplifiedGraph (S : Finset V) : SimpleGraph ↥(simplifiedVerts G S) :=
  G.induce ↑(simplifiedVerts G S)

/-- Definitional formula for `simplifiedGraph`. -/
theorem simplifiedGraph_def (S : Finset V) :
    simplifiedGraph G S = G.induce ↑(simplifiedVerts G S) := by
  rw [simplifiedGraph]

/-- Adjacency in `simplifiedGraph G S`. -/
@[simp]
lemma simplifiedGraph_adj (S : Finset V) (u v : ↥(simplifiedVerts G S)) :
    (simplifiedGraph G S).Adj u v ↔ G.Adj u.1 v.1 := by
  rw [simplifiedGraph_def]
  rfl

/-- `S` viewed as a vertex subset of `simplifiedGraph G S`. -/
def simplifiedS (S : Finset V) : Finset ↥(simplifiedVerts G S) :=
  Finset.univ.filter fun v ↦ v.1 ∈ S

/-- Membership characterization for `simplifiedS`. -/
@[simp]
lemma mem_simplifiedS_iff (S : Finset V) (v : ↥(simplifiedVerts G S)) :
    v ∈ simplifiedS G S ↔ v.1 ∈ S := by
  simp [simplifiedS]

/-- The surviving complement vertices `V(\tilde{G}) \ S` inside `simplifiedGraph G S`. -/
def simplifiedCompl (S : Finset V) : Finset ↥(simplifiedVerts G S) :=
  Finset.univ.filter fun v ↦ v.1 ∉ S

/-- Membership characterization for `simplifiedCompl`. -/
@[simp]
lemma mem_simplifiedCompl_iff (S : Finset V) (v : ↥(simplifiedVerts G S)) :
    v ∈ simplifiedCompl G S ↔ v.1 ∉ S := by
  simp [simplifiedCompl]

/-- Every vertex of `simplifiedCompl G S` is adjacent to at least one vertex of `S` and not to
all of `S`. -/
theorem neighborsIn_of_mem_simplifiedCompl {S : Finset V} {v : ↥(simplifiedVerts G S)}
    (hv : v ∈ simplifiedCompl G S) :
    (neighborsIn G S v.1).Nonempty ∧ neighborsIn G S v.1 ≠ S := by
  have hv1 : v.1 ∈ simplifiedVerts G S := v.2
  rw [mem_simplifiedVerts_iff] at hv1
  exact hv1.resolve_left ((mem_simplifiedCompl_iff G S v).mp hv)

end CoreDefs

section SpectralHelpers

section ComplexToReal
variable {V : Type*} [Fintype V]

/-- If `z : V → ℂ` is a nonzero eigenvector of the complexified real symmetric matrix
`A.map (algebraMap ℝ ℂ)` with eigenvalue `lam : ℂ`, then `lam` is real and there exists a
nonzero real eigenvector `y : V → ℝ` of `A` with eigenvalue `lam.re` that vanishes wherever `z`
vanishes. -/
theorem exists_real_eigenvector_of_complex_symm {A : Matrix V V ℝ} (hA : A.IsSymm)
    {lam : ℂ} {z : V → ℂ} (hz : z ≠ 0)
    (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = lam • z) :
    lam.im = 0 ∧
      ∃ y : V → ℝ, y ≠ 0 ∧ A *ᵥ y = lam.re • y ∧ ∀ v : V, z v = 0 → y v = 0 := by
  classical
  have hherm : (A.map (algebraMap ℝ ℂ)).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.IsSymm.apply hA]
  have hnorm : (star z ⬝ᵥ z) ≠ 0 := by
    intro h0
    apply hz
    funext v
    have hsum : ∑ i : V, ‖z i‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re h0
      simpa [dotProduct, Pi.star_apply, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re] using hre
    have hv : ‖z v‖ ^ 2 = 0 := by
      have hle : ∀ i ∈ Finset.univ, 0 ≤ ‖z i‖ ^ 2 := fun i _ ↦ sq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum v (Finset.mem_univ v)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  have hstar_eq : star z ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ z) =
      star (A.map (algebraMap ℝ ℂ) *ᵥ z) ⬝ᵥ z := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply,
      Complex.coe_algebraMap]
    trans ∑ i : V, ∑ j : V, star (z i) * ((A i j : ℂ) * z j)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : A j i = A i j := (Matrix.IsSymm.apply hA j i).symm
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, hij]
      ring
  have him : lam.im = 0 := by
    have hl : star z ⬝ᵥ (lam • z) = lam * (star z ⬝ᵥ z) := by
      simp [dotProduct, Finset.mul_sum, mul_left_comm]
    have hr : star (lam • z) ⬝ᵥ z = star lam * (star z ⬝ᵥ z) := by
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    have heq : lam * (star z ⬝ᵥ z) = star lam * (star z ⬝ᵥ z) := by
      rw [← hl, ← heig, hstar_eq, heig, hr]
    have hlam : lam = star lam := mul_right_cancel₀ hnorm heq
    have him' := congrArg Complex.im hlam
    simp only [Complex.star_def, Complex.conj_im] at him'
    linarith
  have hlam_real : lam = (lam.re : ℂ) := Complex.ext rfl him
  let yr : V → ℝ := fun v ↦ (z v).re
  let yi : V → ℝ := fun v ↦ (z v).im
  have hyr : A *ᵥ yr = lam.re • yr := by
    funext i
    have hci := congrFun heig i
    rw [hlam_real] at hci
    have hre := congrArg Complex.re hci
    simpa [Matrix.mulVec, dotProduct, yr] using hre
  have hyi : A *ᵥ yi = lam.re • yi := by
    funext i
    have hci := congrFun heig i
    rw [hlam_real] at hci
    have him' := congrArg Complex.im hci
    simpa [Matrix.mulVec, dotProduct, yi] using him'
  by_cases hyr0 : yr = 0
  · refine ⟨him, yi, ?_, hyi, ?_⟩
    · intro hyi0
      apply hz
      funext v
      exact Complex.ext (congrFun hyr0 v) (congrFun hyi0 v)
    · intro v hv
      simp [yi, hv]
  · refine ⟨him, yr, hyr0, hyr, ?_⟩
    intro v hv
    simp [yr, hv]

end ComplexToReal

section GraphSpectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a connected graph `G`, any real Laplacian eigenvector `y` that vanishes at some vertex
has nonzero eigenvalue `μ ≠ 0` and satisfies `∑ v, y v = 0` (paper Eq. `(1)`). -/
theorem IsLaplacianEigenvector.sum_eq_zero_of_exists_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {μ : ℝ} {y : V → ℝ} (hy : IsLaplacianEigenvector G μ y)
    (hv0 : ∃ v : V, y v = 0) :
    μ ≠ 0 ∧ ∑ v : V, y v = 0 := by
  have hμ : μ ≠ 0 := by
    intro h0
    have hy2 := hy.mulVec_eq
    rw [h0, zero_smul] at hy2
    rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable] at hy2
    obtain ⟨v₀, hv₀⟩ := hv0
    apply hy.ne_zero
    funext u
    rw [hy2 u v₀ (hconn u v₀), hv₀, Pi.zero_apply]
  have hsum : μ * ∑ v : V, y v = 0 := by
    have h1 : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = 0 := by
      have hsymm : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) =
          (G.lapMatrix ℝ *ᵥ (1 : V → ℝ)) ⬝ᵥ y := by
        simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.IsSymm.apply (G.isSymm_lapMatrix ℝ) i j]
      rw [hsymm, SimpleGraph.lapMatrix_mulVec_one_eq_zero, zero_dotProduct]
    rw [hy.mulVec_eq] at h1
    simpa [dotProduct, Finset.mul_sum] using h1
  exact ⟨hμ, (mul_eq_zero.mp hsum).resolve_left hμ⟩

omit [Fintype V] in
/-- On any finite subset `S` of cardinality at least `2`, the Laplacian of `G.induce S` admits a
nonzero real eigenvector `y₀ : S → ℝ` orthogonal to the all-ones vector (`∑ u, y₀ u = 0`). -/
theorem exists_eigenvector_induce_sum_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : 2 ≤ S.card) :
    ∃ (μ : ℝ) (y₀ : S → ℝ),
      y₀ ≠ 0 ∧ (G.induce (S : Set V)).lapMatrix ℝ *ᵥ y₀ = μ • y₀ ∧ ∑ u : S, y₀ u = 0 := by
  classical
  let H : SimpleGraph S := G.induce (S : Set V)
  let L : Matrix S S ℝ := H.lapMatrix ℝ
  by_cases hL0 : L = 0
  · have h2 : 1 < Fintype.card S := by
      rw [Fintype.card_coe]
      exact hS
    have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp h2
    obtain ⟨a, b, hab⟩ := exists_pair_ne S
    let y₀ : S → ℝ := fun u ↦ if u = a then 1 else if u = b then -1 else 0
    refine ⟨0, y₀, ?_, ?_, ?_⟩
    · intro hy0
      have ha := congrFun hy0 a
      simp [y₀] at ha
    · change L *ᵥ y₀ = (0 : ℝ) • y₀
      rw [hL0, Matrix.zero_mulVec, zero_smul]
    · have ha : a ∈ (Finset.univ : Finset S) := Finset.mem_univ a
      rw [← Finset.add_sum_erase Finset.univ y₀ ha]
      have hb : b ∈ (Finset.univ : Finset S).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ y₀ hb]
      have hrest : ∑ x ∈ ((Finset.univ : Finset S).erase a).erase b, y₀ x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [y₀, hxa, hxb]
      rw [hrest]
      simp [y₀, hab.symm]
  · have hHerm : L.IsHermitian := H.isHermitian_lapMatrix ℝ
    let b := hHerm.eigenvectorBasis
    have hnonzero_eig : ∃ i : S, hHerm.eigenvalues i ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hL0
      rw [hHerm.spectral_theorem]
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) = (0 : Matrix S S ℝ) := by
        ext i j
        by_cases hij : i = j <;> simp [hij, hzero]
      rw [hdiag]
      simp
    obtain ⟨i, hi⟩ := hnonzero_eig
    let y₀ : S → ℝ := fun u ↦ b i u
    have hy₀_ne : y₀ ≠ 0 := by
      intro hy0
      have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
      have hbi0 : b i = 0 := by
        ext u
        exact congrFun hy0 u
      rw [hbi0, norm_zero] at hnorm
      norm_num at hnorm
    have hmul : L *ᵥ y₀ = hHerm.eigenvalues i • y₀ :=
      hHerm.mulVec_eigenvectorBasis i
    have hsum : ∑ u : S, y₀ u = 0 := by
      have h1 : (1 : S → ℝ) ⬝ᵥ (L *ᵥ y₀) = 0 := by
        have hsymm : (1 : S → ℝ) ⬝ᵥ (L *ᵥ y₀) = (L *ᵥ (1 : S → ℝ)) ⬝ᵥ y₀ := by
          simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change H.lapMatrix ℝ i j * y₀ j = H.lapMatrix ℝ j i * y₀ j
          rw [Matrix.IsSymm.apply (H.isSymm_lapMatrix ℝ) i j]
        rw [hsymm]
        change (H.lapMatrix ℝ *ᵥ (1 : S → ℝ)) ⬝ᵥ y₀ = 0
        rw [SimpleGraph.lapMatrix_mulVec_one_eq_zero, zero_dotProduct]
      rw [hmul] at h1
      have hmul_sum : hHerm.eigenvalues i * ∑ u : S, y₀ u = 0 := by
        simpa [dotProduct, Finset.mul_sum] using h1
      exact (mul_eq_zero.mp hmul_sum).resolve_left hi
    exact ⟨hHerm.eigenvalues i, y₀, hy₀_ne, hmul, hsum⟩

/-- The full vertex set of a nonempty graph is always a perfect critical set (and hence a
critical set), induced by the all-ones eigenvector `1` with eigenvalue `0`. -/
theorem isPerfectCriticalSet_univ (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    IsPerfectCriticalSet G Finset.univ := by
  rw [isPerfectCriticalSet_iff]
  refine ⟨Finset.univ_nonempty, 0, 1, ?_, fun v hv ↦ absurd (Finset.mem_univ v) hv, ?_⟩
  · rw [isLaplacianEigenvector_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      obtain ⟨v⟩ := ‹Nonempty V›
      have hv := congrFun h0 v
      simp at hv
    · simp [SimpleGraph.lapMatrix_mulVec_one_eq_zero]
  · intro v _
    simp

/-- The full vertex set of a nonempty graph is always a critical set. -/
theorem isCriticalSet_univ (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    IsCriticalSet G Finset.univ :=
  (isPerfectCriticalSet_univ G).isCriticalSet

end GraphSpectral

end SpectralHelpers

end Papers.arxiv_2112_01169
