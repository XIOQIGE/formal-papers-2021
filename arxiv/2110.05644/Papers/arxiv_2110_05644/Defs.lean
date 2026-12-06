module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Gordon, Kevin Shu, "On the
   computational equivalence of co-NP refutations of a matrix being a P-matrix",
   arXiv:2110.05644, https://arxiv.org/abs/2110.05644. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# Core definitions for P-matrix refutation witnesses (`arXiv:2110.05644`)

Formalizes the definitions and notation from Section 1 (`Preliminaries`, `main.tex` lines 627–767)
of Spencer Gordon and Kevin Shu, *"On the computational equivalence of co-NP refutations of a
matrix being a P-matrix"* (`arXiv:2110.05644`), reusing canonical upstream `Matrix.principalMinor`
(`TauCeti.LinearAlgebra.Matrix.Minor`).

## Main definitions

* `Papers.arxiv_2110_05644.complementaryMatrix`: the complementary cone matrix `𝒞(α, M)`
  whose `j`-th column is `-M_{• j}` for `j ∈ α` and `e_j` for `j ∉ α` (`main.tex` L633–635).
* `Papers.arxiv_2110_05644.charVec`, `signFun`, `posSupp`: subset characteristic vector in
  `ZMod 2`, sign function, and positive support (`main.tex` L640–646).
* `Papers.arxiv_2110_05644.IsNondegenerateMatrix`, `outmap`, `outdir`, `IsNondegenerateVector`:
  non-degenerate matrices, outmap, out directions, and non-degenerate vectors (`main.tex`
  L648–683, L763).
* `Papers.arxiv_2110_05644.IsPV1`, `IsPV2`, `IsPV2Star`, `IsPV3`, `IsPV3Literal`: the three
  `co-NP` refutation witnesses `(PV1)`, `(PV2)` / `(PV2*)`, and `(PV3)` (`main.tex` L691–697,
  L808–810).
* `Papers.arxiv_2110_05644.hypercubeGraph`, `HypercubeOrientation`, `IsUSO`, `IsLCPSolution`,
  `IsSink`: hypercube faces, unique sink orientations, and linear complementarity problems
  (`main.tex` L699–767).
* `Papers.arxiv_2110_05644.IsSignatureMatrix`, `CanReduceAt`, `IsReducibleMatrix`: signature
  matrices and sign-reversing vector reducibility (`main.tex` L794, L822–825).
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix

section MatrixNotation

variable {n : ℕ}

/-- Principal submatrix `M|_α = M_{α,α}` indexed by a `Finset` (`main.tex` L630–631). -/
@[expose] def principalSubmatrix {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (α : Finset (Fin n)) : Matrix α α R :=
  M.submatrix Subtype.val Subtype.val

/-- The complementary cone matrix `𝒞(α, M)` induced by `M` and `α ⊆ [n]` (`main.tex` L633–635):
column `j` is `-M_{• j}` if `j ∈ α` and the standard basis vector `e_j` if `j ∉ α`. -/
@[expose] def complementaryMatrix {R : Type*} [Ring R] (α : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j ∈ α then -M i j else if i = j then 1 else 0

/-- Characteristic vector `char(α) ∈ (ZMod 2)^n` of a subset `α ⊆ [n]` (`main.tex` L640). -/
@[expose] def charVec (α : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i ↦ if i ∈ α then 1 else 0

/-- Sign function `sgn : K → {-1, 1}` with `sgn x = 1` for `x > 0` and `-1` for `x ≤ 0`
(`main.tex` L642–643). -/
@[expose] def signFun {K : Type*} [Zero K] [LT K] [DecidableRel ((· < ·) : K → K → Prop)]
    (x : K) : ℤ :=
  if 0 < x then 1 else -1

/-- Positive support `supp_+(x) = {i | x_i > 0}` of a vector `x` (`main.tex` L645–646). -/
@[expose] def posSupp {K : Type*} [Zero K] [LT K] [DecidableRel ((· < ·) : K → K → Prop)]
    (x : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < x i

/-- A matrix `M` is non-degenerate if all of its principal minors are nonzero
(`main.tex` L648–649). -/
@[expose] def IsNondegenerateMatrix {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ α : Finset (Fin n), M.principalMinor α ≠ 0

/-- A square matrix `M` is a P-matrix if every principal minor is strictly positive
(`main.tex` L580, L587, L609). -/
@[expose] def IsPMatrix {R : Type*} [CommRing R] [PartialOrder R]
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ α : Finset (Fin n), 0 < M.principalMinor α

/-- Signature matrix `diag(s)` with diagonal entries in `{-1, 1}` (`main.tex` L794). -/
@[expose] def signatureMatrix {R : Type*} [Ring R] (s : Fin n → Bool) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i ↦ if s i then (-1 : R) else 1

/-- Predicate characterizing signature matrices: diagonal matrices with diagonal entries in
`{1, -1}` (`main.tex` L794). -/
@[expose] def IsSignatureMatrix {R : Type*} [Ring R] (D : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ d : Fin n → R, (∀ i, d i = 1 ∨ d i = -1) ∧ D = Matrix.diagonal d

theorem principalSubmatrix_apply {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (α : Finset (Fin n)) (i j : ↥α) :
    principalSubmatrix M α i j = M i.1 j.1 := rfl

theorem complementaryMatrix_apply {R : Type*} [Ring R] (α : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    complementaryMatrix α M i j = if j ∈ α then -M i j else if i = j then 1 else 0 := rfl

theorem charVec_apply (α : Finset (Fin n)) (i : Fin n) :
    charVec α i = if i ∈ α then 1 else 0 := rfl

theorem mem_posSupp {K : Type*} [Zero K] [LT K] [DecidableRel ((· < ·) : K → K → Prop)]
    {x : Fin n → K} {i : Fin n} :
    i ∈ posSupp x ↔ 0 < x i := by
  simp [posSupp]

theorem isPMatrix_iff {R : Type*} [CommRing R] [PartialOrder R]
    {M : Matrix (Fin n) (Fin n) R} :
    IsPMatrix M ↔ ∀ α : Finset (Fin n), 0 < M.principalMinor α := Iff.rfl

theorem signatureMatrix_mulVec {R : Type*} [Ring R] (s : Fin n → Bool) (v : Fin n → R)
    (i : Fin n) :
    (signatureMatrix s *ᵥ v) i = (if s i then (-1 : R) else 1) * v i :=
  Matrix.mulVec_diagonal _ v i

theorem signatureMatrix_conj_apply {R : Type*} [Ring R] (s : Fin n → Bool)
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((signatureMatrix (R := R) s * M * signatureMatrix (R := R) s) i j) =
      (if s i then (-1 : R) else 1) * M i j * (if s j then (-1 : R) else 1) := by
  simp [signatureMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]

end MatrixNotation

section OutmapAndWitnesses

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- Outmap `out_q(α, M) ∈ (ZMod 2)^n` (`main.tex` L675–680): coordinate `i` is `1` iff
`(𝒞(α, M)⁻¹ *ᵥ q)_i > 0` and `0` otherwise. -/
@[expose] noncomputable def outmap (q : Fin n → K) (α : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) K) : Fin n → ZMod 2 :=
  fun i ↦ if 0 < ((complementaryMatrix α M)⁻¹ *ᵥ q) i then 1 else 0

/-- Out directions `outdir_q(α, M) = {i | (𝒞(α, M)⁻¹ *ᵥ q)_i > 0}` (`main.tex` L682). -/
@[expose] noncomputable def outdir (q : Fin n → K) (α : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) K) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < ((complementaryMatrix α M)⁻¹ *ᵥ q) i

/-- A vector `q` is non-degenerate for `M` if `(𝒞(α, M)⁻¹ *ᵥ q)_i ≠ 0` for every `α ⊆ [n]`
and every `i ∈ [n]` (`main.tex` L763). -/
@[expose] def IsNondegenerateVector (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K) : Prop :=
  ∀ (α : Finset (Fin n)) (i : Fin n), ((complementaryMatrix α M)⁻¹ *ᵥ q) i ≠ 0

/-- A subset `α` is a sink with respect to `(M, q)` if `𝒞(α, M)` is invertible and
`𝒞(α, M)⁻¹ *ᵥ q` is strictly positive in every coordinate (`main.tex` L1057, L1084, L1093). -/
@[expose] def IsSink (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K)
    (α : Finset (Fin n)) : Prop :=
  (complementaryMatrix α M).det ≠ 0 ∧ ∀ i : Fin n, 0 < ((complementaryMatrix α M)⁻¹ *ᵥ q) i

/-- Witness of type `(PV1)`: a subset `α ⊆ [n]` with non-positive principal minor
`det(M|_α) ≤ 0` (`main.tex` L694). -/
@[expose] def IsPV1 (M : Matrix (Fin n) (Fin n) K) (α : Finset (Fin n)) : Prop :=
  M.principalMinor α ≤ 0

/-- Witness of type `(PV2)`: a nonzero sign-reversing vector `x` such that `x_i (M x)_i ≤ 0`
for all `i ∈ [n]` (`main.tex` L695). -/
@[expose] def IsPV2 (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n, x i * (M *ᵥ x) i ≤ 0

/-- Witness of type `(PV2*)`: a nonzero strictly-positive vector `x > 0` with `M x ≤ 0`
(`main.tex` L808–810). Note that `x ≠ 0` excludes the vacuous `n = 0` case. -/
@[expose] def IsPV2Star (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Prop :=
  x ≠ 0 ∧ (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, (M *ᵥ x) i ≤ 0

/-- Literal unguarded `(PV3)` condition from `main.tex` L696 (omitting non-degeneracy of `q`,
recorded here to state the formalization-note counterexample on `M = I, q = 0`). -/
@[expose] def IsPV3Literal (M : Matrix (Fin n) (Fin n) K)
    (w : Finset (Fin n) ⊕ ((Fin n → K) × Finset (Fin n) × Finset (Fin n))) : Prop :=
  match w with
  | Sum.inl α => (complementaryMatrix α M).det = 0
  | Sum.inr (q, α, β) =>
    α ≠ β ∧ (complementaryMatrix α M).det ≠ 0 ∧ (complementaryMatrix β M).det ≠ 0 ∧
      ∀ i : Fin n, i ∈ symmDiff α β → outmap q α M i = outmap q β M i

/-- Witness of type `(PV3)` (`main.tex` L696, with the standing non-degeneracy condition of
L763 on the differing coordinates `i ∈ α ∆ β`): either `α` with `det(𝒞(α, M)) = 0`, or
`(q, α, β)` with `α ≠ β`, invertible `𝒞(α, M)` and `𝒞(β, M)`, nonzero coordinates on
`α ∆ β`, and matching outmap bits on `α ∆ β` (equivalently
`(char(α) ⊕ char(β)) ∩ (out_q(α, M) ⊕ out_q(β, M)) = 0`). -/
@[expose] def IsPV3 (M : Matrix (Fin n) (Fin n) K)
    (w : Finset (Fin n) ⊕ ((Fin n → K) × Finset (Fin n) × Finset (Fin n))) : Prop :=
  match w with
  | Sum.inl α => (complementaryMatrix α M).det = 0
  | Sum.inr (q, α, β) =>
    α ≠ β ∧ (complementaryMatrix α M).det ≠ 0 ∧ (complementaryMatrix β M).det ≠ 0 ∧
      (∀ i ∈ symmDiff α β,
        ((complementaryMatrix α M)⁻¹ *ᵥ q) i ≠ 0 ∧
        ((complementaryMatrix β M)⁻¹ *ᵥ q) i ≠ 0) ∧
      ∀ i ∈ symmDiff α β, outmap q α M i = outmap q β M i

/-- Linear complementarity problem `LCP(M, q)` (`main.tex` L594–601, L745–750):
`w - M z = q`, `w ≥ 0`, `z ≥ 0`, and `w ⬝ᵥ z = 0`. -/
@[expose] def IsLCPSolution (M : Matrix (Fin n) (Fin n) K) (q w z : Fin n → K) : Prop :=
  w - M *ᵥ z = q ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ z i) ∧ dotProduct w z = 0

/-- Condition for a sign-reversing vector to be reducible at index `i` with respect to `M`
(`main.tex` L822–825, with `det(M) > 0` as required so `(M⁻¹)_{ii} > 0`). -/
@[expose] def CanReduceAt (M : Matrix (Fin n) (Fin n) K) (i : Fin n) : Prop :=
  0 < M.det ∧ 0 < M.principalMinor (Finset.univ.erase i)

/-- A matrix `M` is reducible if `det(M) > 0` and every `(n - 1) × (n - 1)` principal minor is
strictly positive (`main.tex` L822–825, L839, L862–865). -/
@[expose] def IsReducibleMatrix (M : Matrix (Fin n) (Fin n) K) : Prop :=
  0 < M.det ∧ ∀ i : Fin n, 0 < M.principalMinor (Finset.univ.erase i)

/-- Schur complement `M / M|_S = M_{Sᶜ, Sᶜ} - M_{Sᶜ, S} (M|_S)⁻¹ M_{S, Sᶜ}` of the principal
submatrix `M|_S` (`main.tex` Section 4.2, L1022–1044). -/
@[expose] noncomputable def principalSchurComplement (M : Matrix (Fin n) (Fin n) K)
    (S : Finset (Fin n)) : Matrix (↥Sᶜ) (↥Sᶜ) K :=
  principalSubmatrix M Sᶜ -
    M.submatrix (Subtype.val : ↥Sᶜ → Fin n) (Subtype.val : ↥S → Fin n) *
      (principalSubmatrix M S)⁻¹ *
      M.submatrix (Subtype.val : ↥S → Fin n) (Subtype.val : ↥Sᶜ → Fin n)

/-- Schur-complemented right-hand-side vector `(L q)|_{Sᶜ} = q|_{Sᶜ} - M_{Sᶜ, S} (M|_S)⁻¹ q|_S`
(`main.tex` Section 4.2, L1043). -/
@[expose] noncomputable def schurVec (M : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n))
    (q : Fin n → K) : ↥Sᶜ → K :=
  (fun i : ↥Sᶜ ↦ q i.1) -
    M.submatrix (Subtype.val : ↥Sᶜ → Fin n) (Subtype.val : ↥S → Fin n) *ᵥ
      ((principalSubmatrix M S)⁻¹ *ᵥ fun j : ↥S ↦ q j.1)

theorem outmap_apply (q : Fin n → K) (α : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (i : Fin n) :
    outmap q α M i = if 0 < ((complementaryMatrix α M)⁻¹ *ᵥ q) i then 1 else 0 := rfl

theorem isPV1_iff {M : Matrix (Fin n) (Fin n) K} {α : Finset (Fin n)} :
    IsPV1 M α ↔ M.principalMinor α ≤ 0 := Iff.rfl

theorem isPV2_iff {M : Matrix (Fin n) (Fin n) K} {x : Fin n → K} :
    IsPV2 M x ↔ x ≠ 0 ∧ ∀ i : Fin n, x i * (M *ᵥ x) i ≤ 0 := Iff.rfl

theorem isPV3_inl_iff {M : Matrix (Fin n) (Fin n) K} {α : Finset (Fin n)} :
    IsPV3 M (Sum.inl α) ↔ (complementaryMatrix α M).det = 0 := Iff.rfl

theorem isPV3_inr_iff {M : Matrix (Fin n) (Fin n) K} {q : Fin n → K} {α β : Finset (Fin n)} :
    IsPV3 M (Sum.inr (q, α, β)) ↔
      α ≠ β ∧ (complementaryMatrix α M).det ≠ 0 ∧ (complementaryMatrix β M).det ≠ 0 ∧
        (∀ i ∈ symmDiff α β,
          ((complementaryMatrix α M)⁻¹ *ᵥ q) i ≠ 0 ∧
          ((complementaryMatrix β M)⁻¹ *ᵥ q) i ≠ 0) ∧
        ∀ i ∈ symmDiff α β, outmap q α M i = outmap q β M i := Iff.rfl

omit [LinearOrder K] in
theorem principalSchurComplement_apply (M : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n))
    (i j : ↥Sᶜ) :
    principalSchurComplement M S i j =
      M i.1 j.1 -
        (M.submatrix (Subtype.val : ↥Sᶜ → Fin n) (Subtype.val : ↥S → Fin n) *
          (principalSubmatrix M S)⁻¹ *
          M.submatrix (Subtype.val : ↥S → Fin n) (Subtype.val : ↥Sᶜ → Fin n)) i j := rfl

omit [LinearOrder K] in
theorem schurVec_apply (M : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) (q : Fin n → K)
    (i : ↥Sᶜ) :
    schurVec M S q i =
      q i.1 -
        (M.submatrix (Subtype.val : ↥Sᶜ → Fin n) (Subtype.val : ↥S → Fin n) *ᵥ
          ((principalSubmatrix M S)⁻¹ *ᵥ fun j : ↥S ↦ q j.1)) i := rfl

end OutmapAndWitnesses

section HypercubeAndUSO

/-- The `n`-dimensional hypercube graph `H^n` on vertex set `Finset (Fin n)` with edges between
subsets of symmetric difference cardinality `1` (`main.tex` L701). -/
@[expose] def hypercubeGraph (n : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj α β := (symmDiff α β).card = 1
  symm := ⟨fun _ _ h ↦ by rwa [symmDiff_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Vertex set of a face `H^n[S, T] = {α | S ⊆ α ⊆ T}` (`main.tex` L705–709). -/
@[expose] def hypercubeFace {n : ℕ} (S T : Finset (Fin n)) : Set (Finset (Fin n)) :=
  {α | S ⊆ α ∧ α ⊆ T}

/-- An orientation of the `n`-dimensional hypercube `H^n` (`main.tex` L711): for each vertex `α`
and incident edge direction `i`, `pointsOut α i = true` iff the edge `{α, α ∆ {i}}` is directed
away from `α` toward `α ∆ {i}`. -/
@[ext] structure HypercubeOrientation (n : ℕ) where
  /-- `pointsOut α i` is `true` iff the edge `{α, α ∆ {i}}` is directed from `α` to `α ∆ {i}`. -/
  pointsOut : Finset (Fin n) → Fin n → Bool
  /-- Each undirected edge `{α, α ∆ {i}}` has a single consistent direction. -/
  antisymm : ∀ (α : Finset (Fin n)) (i : Fin n),
    pointsOut (symmDiff α {i}) i = !(pointsOut α i)

/-- Outmap of a hypercube orientation `O : 2^[n] → 2^[n]` (`main.tex` L728). -/
@[expose] def orientationOutmap {n : ℕ} (O : HypercubeOrientation n) (α : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ O.pointsOut α i = true

/-- A vertex `v` is a sink of the face `H^n[S, T]` in orientation `O` if `v ∈ [S, T]` and every
edge in `H^n[S, T]` incident to `v` is directed toward `v` (`main.tex` L713–714). -/
@[expose] def IsOrientationSinkOnFace {n : ℕ} (O : HypercubeOrientation n)
    (S T v : Finset (Fin n)) : Prop :=
  v ∈ hypercubeFace S T ∧
    ∀ i : Fin n, symmDiff v {i} ∈ hypercubeFace S T → O.pointsOut v i = false

/-- An orientation of `H^n` is a Unique Sink Orientation (USO) if every nonempty face `H^n[S, T]`
(with `S ⊆ T`) has a unique sink (`main.tex` L713–714). -/
@[expose] def IsUSO {n : ℕ} (O : HypercubeOrientation n) : Prop :=
  ∀ S T : Finset (Fin n), S ⊆ T → ∃! v : Finset (Fin n), IsOrientationSinkOnFace O S T v

/-- Szabó–Welzl USO condition on an outmap `out : 2^[n] → 2^[n]` (`main.tex` L730–734): for
every pair of distinct vertices `α ≠ β`, `(α ∆ β) ∩ (out α ∆ out β)` is nonempty. -/
@[expose] def SatisfiesSzaboWelzl {n : ℕ} (out : Finset (Fin n) → Finset (Fin n)) : Prop :=
  ∀ α β : Finset (Fin n), α ≠ β → (symmDiff α β ∩ symmDiff (out α) (out β)).Nonempty

end HypercubeAndUSO

end Papers.arxiv_2110_05644
