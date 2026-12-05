module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Kaicher, "Low-rank decomposition
   for quantum simulations with complex basis functions", arXiv:2109.09404 (v1),
   https://arxiv.org/abs/2109.09404. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates

/-!
# Core Definitions for Fermionic Low-Rank Hamiltonian Decomposition

This module provides the foundational definitions for formalizing Michael P. Kaicher's
*Low-rank decomposition for quantum simulations with complex basis functions* (`arXiv:2109.09404v1`)
on canonical `Mathlib` and `TauCeti` carriers:

1. Canonical anticommutation relations (`IsFermionicCAR`) and number operators (`numberOp`) in an
   arbitrary unital `*`-ring or `ℂ`-`*`-algebra `A`.
2. Second-quantized one-body, two-body, normal-ordered, and total fermionic Hamiltonians
   (`oneBodyOp`, `twoBodyOp`, `normalOrderedTwoBodyOp`, `oneBodyCorrection`, `hamiltonian`).
3. Two-electron overlap integrals (`twoElectronIntegral`), antisymmetrized two-body tensors
   (`antisymmetrizedTwoBody`), and eight-fold symmetry (`IsEightfoldSymmetric`).
4. Tensor reshaping/flattening (`flattenTensor`, `unflattenSlice`) and symmetric/antisymmetric
   matrix parts (`symPart`, `skewPart`).
5. Rotated creation, annihilation, and number operators (`rotatedCreate`, `rotatedAnnihilate`,
   `rotatedNumberOp`, `lowRankTerm`, `lowRankInteractionSum`), together with the literal
   un-repaired source formulas (`literalRotatedAnnihilateSym`, `literalRotatedAnnihilateSkew`)
   used to exhibit counterexamples in `ErrataCounterexamples.lean`.
6. The canonical finite-dimensional fermionic Fock space operator algebra `FockOp N` realized via
   `TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates` (`Module.Basis.exteriorCreation` and
   `Module.Basis.exteriorContraction`), proving `IsFermionicCAR (fockAnnihilate N)` and the
   single-particle action of quadratic operators on Fock space.

## Main declarations

- `Papers.arxiv_2109_09404.IsFermionicCAR`, `Papers.arxiv_2109_09404.numberOp`
- `Papers.arxiv_2109_09404.oneBodyOp`, `Papers.arxiv_2109_09404.twoBodyOp`,
  `Papers.arxiv_2109_09404.normalOrderedTwoBodyOp`,
  `Papers.arxiv_2109_09404.oneBodyCorrection`, `Papers.arxiv_2109_09404.hamiltonian`
- `Papers.arxiv_2109_09404.twoElectronIntegral`,
  `Papers.arxiv_2109_09404.antisymmetrizedTwoBody`,
  `Papers.arxiv_2109_09404.IsEightfoldSymmetric`
- `Papers.arxiv_2109_09404.flattenTensor`, `Papers.arxiv_2109_09404.unflattenSlice`,
  `Papers.arxiv_2109_09404.symPart`, `Papers.arxiv_2109_09404.skewPart`
- `Papers.arxiv_2109_09404.rotatedCreate`, `Papers.arxiv_2109_09404.rotatedAnnihilate`,
  `Papers.arxiv_2109_09404.rotatedNumberOp`, `Papers.arxiv_2109_09404.lowRankTerm`,
  `Papers.arxiv_2109_09404.lowRankInteractionSum`
- `Papers.arxiv_2109_09404.FockOp`, `Papers.arxiv_2109_09404.fockAnnihilate`,
  `Papers.arxiv_2109_09404.fockCreate`, `Papers.arxiv_2109_09404.isFermionicCAR_fockAnnihilate`

## Source correspondence

- `kaicher_JMP_submission_1.tex` (`arXiv:2109.09404v1`):
  - Eqs. `\eqref{mn1}`–`\eqref{mn3}` (``): `oneBodyOp`, `twoBodyOp`, `hamiltonian`.
  - Eqs. `\eqref{int0}`–`\eqref{int2}` (``): `antisymmetrizedTwoBody`,
    `twoElectronIntegral`.
  - Eq. `\eqref{p1078}`: `IsEightfoldSymmetric`.
  - Eqs. `\eqref{p1060}`–`\eqref{p1061}`: `normalOrderedTwoBodyOp`, `oneBodyCorrection`.
  - Eqs. `\eqref{p1079}`, `\eqref{p1081}`, `\eqref{p1084}`, `\eqref{p1085}`: `flattenTensor`,
    `unflattenSlice`, `symPart`, `skewPart`.
  - Eqs. `\eqref{p1066}`–`\eqref{p1067}`, `\eqref{nm10}`: `rotatedCreate`, `rotatedAnnihilate`,
    `literalRotatedAnnihilateSym`, `literalRotatedAnnihilateSkew`, `rotatedNumberOp`,
    `lowRankTerm`, `lowRankInteractionSum`.

## Formalization Notes

- Defines `rotatedAnnihilate` using the repaired adjoint `(Uᴴ) a p = star (U p a)` in both the
  symmetric and antisymmetric branches; `literalRotatedAnnihilateSym` and
  `literalRotatedAnnihilateSkew` record the literal un-repaired source formulas from `\eqref{p1067}`
  for formal refutation in `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2109_09404

open scoped BigOperators Matrix

section CAR

variable {N : ℕ} {A : Type*} [Ring A] [StarRing A]

/-- Canonical anticommutation relations (CAR) for a family `c : Fin N → A` of fermionic
annihilation operators in a unital `*`-ring `A`, where `star (c p)` represents the creation
operator $\hat c_p^\dagger$. -/
def IsFermionicCAR (c : Fin N → A) : Prop :=
  (∀ p q : Fin N, c p * c q + c q * c p = 0) ∧
    (∀ p q : Fin N, star (c p) * star (c q) + star (c q) * star (c p) = 0) ∧
    (∀ p q : Fin N, star (c p) * c q + c q * star (c p) = if p = q then 1 else 0)

/-- Characterization of `IsFermionicCAR`. -/
@[simp, grind =]
theorem isFermionicCAR_iff (c : Fin N → A) :
    IsFermionicCAR c ↔
      (∀ p q : Fin N, c p * c q + c q * c p = 0) ∧
        (∀ p q : Fin N, star (c p) * star (c q) + star (c q) * star (c p) = 0) ∧
        (∀ p q : Fin N, star (c p) * c q + c q * star (c p) = if p = q then 1 else 0) := by
  rfl

/-- Anticommutation of annihilation operators in a CAR family. -/
theorem IsFermionicCAR.anticomm_ann {c : Fin N → A} (hc : IsFermionicCAR c) (p q : Fin N) :
    c p * c q + c q * c p = 0 :=
  hc.1 p q

/-- Anticommutation of creation operators in a CAR family. -/
theorem IsFermionicCAR.anticomm_cre {c : Fin N → A} (hc : IsFermionicCAR c) (p q : Fin N) :
    star (c p) * star (c q) + star (c q) * star (c p) = 0 :=
  hc.2.1 p q

/-- Mixed creation–annihilation anticommutation relation in a CAR family. -/
theorem IsFermionicCAR.anticomm_cre_ann {c : Fin N → A} (hc : IsFermionicCAR c) (p q : Fin N) :
    star (c p) * c q + c q * star (c p) = if p = q then 1 else 0 :=
  hc.2.2 p q

/-- Anticommutation of creation operators follows automatically from annihilation
anticommutation under `*`. -/
theorem isFermionicCAR_of_ann_cre_ann {c : Fin N → A}
    (hann : ∀ p q : Fin N, c p * c q + c q * c p = 0)
    (hcre_ann : ∀ p q : Fin N, star (c p) * c q + c q * star (c p) = if p = q then 1 else 0) :
    IsFermionicCAR c := by
  refine ⟨hann, fun p q ↦ ?_, hcre_ann⟩
  have h := congrArg star (hann q p)
  simpa only [star_add, star_mul, star_zero] using h

/-- Swapping two annihilation operators negates their product: `c p * c q = -(c q * c p)`. -/
theorem IsFermionicCAR.ann_mul_swap {c : Fin N → A} (hc : IsFermionicCAR c) (p q : Fin N) :
    c p * c q = -(c q * c p) :=
  eq_neg_of_add_eq_zero_left (hc.anticomm_ann p q)

/-- Swapping two creation operators negates their product. -/
theorem IsFermionicCAR.cre_mul_swap {c : Fin N → A} (hc : IsFermionicCAR c) (p q : Fin N) :
    star (c p) * star (c q) = -(star (c q) * star (c p)) :=
  eq_neg_of_add_eq_zero_left (hc.anticomm_cre p q)

/-- Swapping creation and annihilation operators:
`c q * star (c p) = (if p = q then 1 else 0) - star (c p) * c q`. -/
theorem IsFermionicCAR.ann_mul_cre {c : Fin N → A} (hc : IsFermionicCAR c) (p q : Fin N) :
    c q * star (c p) = (if p = q then 1 else 0) - star (c p) * c q :=
  eq_sub_of_add_eq' (hc.anticomm_cre_ann p q)

/-- Nilpotence of annihilation operators over a `ℂ`-algebra. -/
theorem IsFermionicCAR.ann_sq_eq_zero [Algebra ℂ A] {c : Fin N → A}
    (hc : IsFermionicCAR c) (p : Fin N) :
    c p * c p = 0 := by
  have h := hc.anticomm_ann p p
  rw [← two_smul ℂ (c p * c p)] at h
  have h2 : ((2⁻¹ : ℂ) • ((2 : ℂ) • (c p * c p))) = (2⁻¹ : ℂ) • (0 : A) :=
    congrArg ((2⁻¹ : ℂ) • ·) h
  simpa [smul_smul] using h2

/-- Nilpotence of creation operators over a `ℂ`-algebra. -/
theorem IsFermionicCAR.cre_sq_eq_zero [Algebra ℂ A] {c : Fin N → A}
    (hc : IsFermionicCAR c) (p : Fin N) :
    star (c p) * star (c p) = 0 := by
  have h := congrArg star (hc.ann_sq_eq_zero p)
  simpa only [star_mul, star_zero] using h

/-- Fermionic number operator $\hat n(a) = a^\dagger a$ for an operator `a`. -/
def numberOp {B : Type*} [Mul B] [Star B] (a : B) : B :=
  star a * a

/-- Definitional expansion of `numberOp`. -/
theorem numberOp_def {B : Type*} [Mul B] [Star B] (a : B) :
    numberOp a = star a * a := by
  rfl

/-- A number operator `numberOp a` is self-adjoint (`star (numberOp a) = numberOp a`). -/
theorem isSelfAdjoint_numberOp {B : Type*} [Semigroup B] [StarMul B] (a : B) :
    IsSelfAdjoint (numberOp a) := by
  simp only [IsSelfAdjoint, numberOp_def, star_mul, star_star]

/-- Number operators are idempotent projections in a CAR family over `ℂ`. -/
theorem IsFermionicCAR.numberOp_mul_self [Algebra ℂ A] {c : Fin N → A}
    (hc : IsFermionicCAR c) (p : Fin N) :
    numberOp (c p) * numberOp (c p) = numberOp (c p) := by
  rw [numberOp_def]
  have hcar : c p * star (c p) = 1 - star (c p) * c p := by
    simpa using hc.ann_mul_cre p p
  calc
    star (c p) * c p * (star (c p) * c p)
        = star (c p) * (c p * star (c p)) * c p := by simp only [mul_assoc]
    _ = star (c p) * (1 - star (c p) * c p) * c p := by rw [hcar]
    _ = star (c p) * c p - star (c p) * (star (c p) * c p) * c p := by
          rw [mul_sub, mul_one, sub_mul]
    _ = star (c p) * c p - (star (c p) * star (c p)) * (c p * c p) := by
          simp only [mul_assoc]
    _ = star (c p) * c p := by rw [hc.cre_sq_eq_zero p, zero_mul, sub_zero]

/-- Number operators of any two modes `p, q` in the same CAR family commute. -/
theorem IsFermionicCAR.commute_numberOp {c : Fin N → A}
    (hc : IsFermionicCAR c) (p q : Fin N) :
    Commute (numberOp (c p)) (numberOp (c q)) := by
  by_cases hpq : p = q
  · subst hpq; exact Commute.refl _
  · have hcqp : c p * star (c q) = -(star (c q) * c p) := by
      simpa [Ne.symm hpq] using hc.ann_mul_cre q p
    have hcpq : c q * star (c p) = -(star (c p) * c q) := by
      simpa [hpq] using hc.ann_mul_cre p q
    rw [Commute, SemiconjBy, numberOp_def, numberOp_def]
    calc
      (star (c p) * c p) * (star (c q) * c q)
          = star (c p) * (c p * star (c q)) * c q := by simp only [mul_assoc]
      _ = star (c p) * (-(star (c q) * c p)) * c q := by rw [hcqp]
      _ = -(star (c p) * star (c q)) * (c p * c q) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(-(star (c q) * star (c p))) * (-(c q * c p)) := by
            rw [hc.cre_mul_swap p q, hc.ann_mul_swap p q]
      _ = star (c q) * (-(star (c p) * c q)) * c p := by
            simp only [neg_neg, mul_neg, neg_mul, mul_assoc]
      _ = star (c q) * (c q * star (c p)) * c p := by rw [← hcpq]
      _ = (star (c q) * c q) * (star (c p) * c p) := by simp only [mul_assoc]

end CAR

section Hamiltonians

variable {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Second-quantized one-body Hamiltonian $\hat H_1 = \sum_{p,q} f_{p,q} \hat c_p^\dagger \hat c_q$.
-/
def oneBodyOp (c : Fin N → A) (f : Fin N → Fin N → ℂ) : A :=
  ∑ p : Fin N, ∑ q : Fin N, f p q • (star (c p) * c q)

/-- Definitional expansion of `oneBodyOp`. -/
theorem oneBodyOp_def (c : Fin N → A) (f : Fin N → Fin N → ℂ) :
    oneBodyOp c f = ∑ p : Fin N, ∑ q : Fin N, f p q • (star (c p) * c q) := by
  rfl

/-- Second-quantized two-body interaction Hamiltonian
$\hat H_2 = \frac{1}{2}\sum_{p,q,r,s} h_{p,q,r,s} \hat c_p^\dagger \hat c_q^\dagger \hat c_r
\hat c_s$. -/
noncomputable def twoBodyOp (c : Fin N → A) (h : Fin N → Fin N → Fin N → Fin N → ℂ) : A :=
  (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
    h p q r s • (star (c p) * star (c q) * c r * c s)

/-- Definitional expansion of `twoBodyOp`. -/
theorem twoBodyOp_def (c : Fin N → A) (h : Fin N → Fin N → Fin N → Fin N → ℂ) :
    twoBodyOp c h = (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
      h p q r s • (star (c p) * star (c q) * c r * c s) := by
  rfl

/-- Reordered two-body quadratic-pair sum
$\frac{1}{2}\sum_{p,q,r,s} h_{p,q,r,s} \hat c_p^\dagger \hat c_s \hat c_q^\dagger \hat c_r$. -/
noncomputable def normalOrderedTwoBodyOp (c : Fin N → A)
    (h : Fin N → Fin N → Fin N → Fin N → ℂ) : A :=
  (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
    h p q r s • (star (c p) * c s * star (c q) * c r)

/-- Definitional expansion of `normalOrderedTwoBodyOp`. -/
theorem normalOrderedTwoBodyOp_def (c : Fin N → A) (h : Fin N → Fin N → Fin N → Fin N → ℂ) :
    normalOrderedTwoBodyOp c h = (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
      h p q r s • (star (c p) * c s * star (c q) * c r) := by
  rfl

/-- One-body normal-ordering correction tensor $h_{p,r} = -\frac{1}{2}\sum_q h_{p,q,r,q}$. -/
noncomputable def oneBodyCorrection (h : Fin N → Fin N → Fin N → Fin N → ℂ) (p r : Fin N) : ℂ :=
  -(1 / 2 : ℂ) * ∑ q : Fin N, h p q r q

/-- Definitional expansion of `oneBodyCorrection`. -/
theorem oneBodyCorrection_def (h : Fin N → Fin N → Fin N → Fin N → ℂ) (p r : Fin N) :
    oneBodyCorrection h p r = -(1 / 2 : ℂ) * ∑ q : Fin N, h p q r q := by
  rfl

/-- Total second-quantized fermionic Hamiltonian $\hat H = \hat H_1 + \hat H_2$. -/
noncomputable def hamiltonian (c : Fin N → A) (f : Fin N → Fin N → ℂ)
    (h : Fin N → Fin N → Fin N → Fin N → ℂ) : A :=
  oneBodyOp c f + twoBodyOp c h

/-- Definitional expansion of `hamiltonian`. -/
theorem hamiltonian_def (c : Fin N → A) (f : Fin N → Fin N → ℂ)
    (h : Fin N → Fin N → Fin N → Fin N → ℂ) :
    hamiltonian c f h = oneBodyOp c f + twoBodyOp c h := by
  rfl

end Hamiltonians

section IntegralsAndTensors

/-- Two-electron Coulomb/interaction overlap integral
$v_{p,q,r,s} = \iint d\mathbf r_1 d\mathbf r_2\,
\psi_p^*(\mathbf r_1)\psi_q^*(\mathbf r_2) V(\mathbf r_1,\mathbf r_2)
\psi_s(\mathbf r_1)\psi_r(\mathbf r_2)$ on a measure space `(X, μ)`. -/
noncomputable def twoElectronIntegral {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (ψ : Fin N → X → ℂ) (V : X → X → ℝ)
    (p q r s : Fin N) : ℂ :=
  ∫ r₁, (∫ r₂, star (ψ p r₁) * star (ψ q r₂) * (V r₁ r₂ : ℂ) * ψ s r₁ * ψ r r₂ ∂μ) ∂μ

/-- Definitional expansion of `twoElectronIntegral`. -/
theorem twoElectronIntegral_def {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (ψ : Fin N → X → ℂ) (V : X → X → ℝ)
    (p q r s : Fin N) :
    twoElectronIntegral μ ψ V p q r s =
      ∫ r₁, (∫ r₂, star (ψ p r₁) * star (ψ q r₂) * (V r₁ r₂ : ℂ) * ψ s r₁ * ψ r r₂ ∂μ) ∂μ := by
  rfl

/-- Antisymmetrized two-body tensor
$h_{p,q,r,s} = \frac{1}{4}(v_{p,q,r,s} - v_{q,p,r,s} + v_{q,p,s,r} - v_{p,q,s,r})$. -/
noncomputable def antisymmetrizedTwoBody {N : ℕ} (v : Fin N → Fin N → Fin N → Fin N → ℂ)
    (p q r s : Fin N) : ℂ :=
  (1 / 4 : ℂ) * (v p q r s - v q p r s + v q p s r - v p q s r)

/-- Definitional expansion of `antisymmetrizedTwoBody`. -/
theorem antisymmetrizedTwoBody_def {N : ℕ} (v : Fin N → Fin N → Fin N → Fin N → ℂ)
    (p q r s : Fin N) :
    antisymmetrizedTwoBody v p q r s =
      (1 / 4 : ℂ) * (v p q r s - v q p r s + v q p s r - v p q s r) := by
  rfl

/-- Eight-fold symmetry of a real four-index fermionic interaction tensor:
antisymmetry in `(p, q)` and `(r, s)`, and particle-conjugation invariance
$h_{p,q,r,s} = h_{s,r,q,p}$. -/
def IsEightfoldSymmetric {N : ℕ} (h : Fin N → Fin N → Fin N → Fin N → ℝ) : Prop :=
  (∀ p q r s : Fin N, h p q r s = -h q p r s) ∧
    (∀ p q r s : Fin N, h p q r s = -h p q s r) ∧
    (∀ p q r s : Fin N, h p q r s = h s r q p)

/-- Characterization of `IsEightfoldSymmetric`. -/
@[simp, grind =]
theorem isEightfoldSymmetric_iff {N : ℕ} (h : Fin N → Fin N → Fin N → Fin N → ℝ) :
    IsEightfoldSymmetric h ↔
      (∀ p q r s : Fin N, h p q r s = -h q p r s) ∧
        (∀ p q r s : Fin N, h p q r s = -h p q s r) ∧
        (∀ p q r s : Fin N, h p q r s = h s r q p) := by
  rfl

/-- Flattening of a four-index real tensor `h_{p,q,r,s}` into the `(N² × N²)` matrix
`h_{ps,qr}` grouping `(p, s)` and `(q, r)`. -/
def flattenTensor {N : ℕ} (h : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.of fun ps qr ↦ h ps.1 qr.1 qr.2 ps.2

/-- Definitional expansion of `flattenTensor`. -/
theorem flattenTensor_def {N : ℕ} (h : Fin N → Fin N → Fin N → Fin N → ℝ) :
    flattenTensor h = Matrix.of fun ps qr ↦ h ps.1 qr.1 qr.2 ps.2 := by
  rfl

/-- Entrywise evaluation of `flattenTensor`. -/
@[simp, grind =]
theorem flattenTensor_apply {N : ℕ} (h : Fin N → Fin N → Fin N → Fin N → ℝ)
    (ps qr : Fin N × Fin N) :
    flattenTensor h ps qr = h ps.1 qr.1 qr.2 ps.2 := by
  rfl

/-- Reshaping column `L` of an `(N² × N²)` matrix `O` into an `(N × N)` matrix
`(O_L)_{p,s} = O_{(p,s),L}`. -/
def unflattenSlice {N : ℕ} (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) (L : Fin N × Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p s ↦ O (p, s) L

/-- Definitional expansion of `unflattenSlice`. -/
theorem unflattenSlice_def {N : ℕ} (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)
    (L : Fin N × Fin N) :
    unflattenSlice O L = Matrix.of fun p s ↦ O (p, s) L := by
  rfl

/-- Entrywise evaluation of `unflattenSlice`. -/
@[simp, grind =]
theorem unflattenSlice_apply {N : ℕ} (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)
    (L : Fin N × Fin N) (p s : Fin N) :
    unflattenSlice O L p s = O (p, s) L := by
  rfl

/-- Symmetric part $\mathcal S^{[M]} = \frac{1}{2}(M + M^T)$ of a real square matrix. -/
noncomputable def symPart {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Definitional expansion of `symPart`. -/
theorem symPart_def {n : Type*} (M : Matrix n n ℝ) :
    symPart M = (1 / 2 : ℝ) • (M + Mᵀ) := by
  rfl

/-- Entrywise evaluation of `symPart`. -/
@[simp, grind =]
theorem symPart_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    symPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by
  rfl

/-- `symPart M` is symmetric. -/
theorem symPart_isSymm {n : Type*} (M : Matrix n n ℝ) : (symPart M).IsSymm := by
  ext i j
  simp [add_comm]

/-- Antisymmetric part $\mathcal A^{[M]} = \frac{1}{2}(M - M^T)$ of a real square matrix. -/
noncomputable def skewPart {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

/-- Definitional expansion of `skewPart`. -/
theorem skewPart_def {n : Type*} (M : Matrix n n ℝ) :
    skewPart M = (1 / 2 : ℝ) • (M - Mᵀ) := by
  rfl

/-- Entrywise evaluation of `skewPart`. -/
@[simp, grind =]
theorem skewPart_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    skewPart M i j = (1 / 2 : ℝ) * (M i j - M j i) := by
  rfl

/-- `skewPart M` is skew-symmetric: `(skewPart M)ᵀ = -skewPart M`. -/
theorem skewPart_transpose {n : Type*} (M : Matrix n n ℝ) : (skewPart M)ᵀ = -skewPart M := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPart_apply]
  ring

/-- Every square matrix splits into its symmetric and antisymmetric parts. -/
theorem symPart_add_skewPart {n : Type*} (M : Matrix n n ℝ) :
    symPart M + skewPart M = M := by
  ext i j
  simp only [Matrix.add_apply, symPart_apply, skewPart_apply]
  ring

end IntegralsAndTensors

section RotatedOperators

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- Rotated creation operator $\hat b_a^{(L)\dagger} = \sum_p U_{p,a} \hat c_p^\dagger$. -/
def rotatedCreate [StarRing A] (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) : A :=
  ∑ p : Fin N, U p a • star (c p)

/-- Definitional expansion of `rotatedCreate`. -/
theorem rotatedCreate_def [StarRing A] (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin N) :
    rotatedCreate c U a = ∑ p : Fin N, U p a • star (c p) := by
  rfl

/-- Repaired rotated annihilation operator
$\hat b_a^{(L)} = \sum_p (U^\dagger)_{a,p} \hat c_p = \sum_p U_{p,a}^* \hat c_p$,
which is the true adjoint of `rotatedCreate c U a`. -/
def rotatedAnnihilate (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) : A :=
  ∑ p : Fin N, star (U p a) • c p

/-- Definitional expansion of `rotatedAnnihilate`. -/
theorem rotatedAnnihilate_def (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) :
    rotatedAnnihilate c U a = ∑ p : Fin N, star (U p a) • c p := by
  rfl

/-- `rotatedCreate c U a` equals `star (rotatedAnnihilate c U a)`. -/
theorem star_rotatedAnnihilate [StarRing A] [StarModule ℂ A]
    (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) :
    star (rotatedAnnihilate c U a) = rotatedCreate c U a := by
  simp only [rotatedAnnihilate_def, rotatedCreate_def, star_sum, star_smul, star_star]

/-- Literal symmetric-branch annihilation expression from source Eq. `\eqref{p1067}`:
$\sum_p (U^\dagger)_{p,a} \hat c_p$ (erroneously transposed indices). -/
def literalRotatedAnnihilateSym (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) : A :=
  ∑ p : Fin N, Uᴴ p a • c p

/-- Definitional expansion of `literalRotatedAnnihilateSym`. -/
theorem literalRotatedAnnihilateSym_def (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin N) :
    literalRotatedAnnihilateSym c U a = ∑ p : Fin N, Uᴴ p a • c p := by
  rfl

/-- Literal antisymmetric-branch annihilation expression from source Eq. `\eqref{p1067}`:
$\sum_p U_{p,a} \hat c_p$ (omitting both transpose and complex conjugation). -/
def literalRotatedAnnihilateSkew (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) : A :=
  ∑ p : Fin N, U p a • c p

/-- Definitional expansion of `literalRotatedAnnihilateSkew`. -/
theorem literalRotatedAnnihilateSkew_def (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin N) :
    literalRotatedAnnihilateSkew c U a = ∑ p : Fin N, U p a • c p := by
  rfl

/-- Rotated number operator $\hat n_a^{(L)} = \hat b_a^{(L)\dagger} \hat b_a^{(L)}$. -/
def rotatedNumberOp [StarRing A]
    (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) : A :=
  numberOp (rotatedAnnihilate c U a)

/-- Definitional expansion of `rotatedNumberOp`. -/
theorem rotatedNumberOp_def [StarRing A]
    (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) :
    rotatedNumberOp c U a = numberOp (rotatedAnnihilate c U a) := by
  rfl

/-- `rotatedNumberOp c U a` equals `rotatedCreate c U a * rotatedAnnihilate c U a`. -/
theorem rotatedNumberOp_eq_mul [StarRing A] [StarModule ℂ A]
    (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) :
    rotatedNumberOp c U a = rotatedCreate c U a * rotatedAnnihilate c U a := by
  rw [rotatedNumberOp_def, numberOp_def, star_rotatedAnnihilate]

/-- Single low-rank term $\hat V^{(L)} = \frac{1}{2} \Sigma_{L,L}^{[h]} \sum_{a,b}
\lambda_a^{(L)} \lambda_b^{(L)} \hat n_a^{(L)} \hat n_b^{(L)}$. -/
noncomputable def lowRankTerm [StarRing A] (c : Fin N → A) (σL : ℝ)
    (U : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ) : A :=
  (1 / 2 : ℂ) • ((σL : ℂ) • ∑ a : Fin N, ∑ b : Fin N,
    (lam a * lam b) • (rotatedNumberOp c U a * rotatedNumberOp c U b))

/-- Definitional expansion of `lowRankTerm`. -/
theorem lowRankTerm_def [StarRing A] (c : Fin N → A) (σL : ℝ)
    (U : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ) :
    lowRankTerm c σL U lam =
      (1 / 2 : ℂ) • ((σL : ℂ) • ∑ a : Fin N, ∑ b : Fin N,
        (lam a * lam b) • (rotatedNumberOp c U a * rotatedNumberOp c U b)) := by
  rfl

/-- Sum of low-rank terms over an index set `LSet ⊆ Fin N × Fin N`. -/
noncomputable def lowRankInteractionSum [StarRing A] (c : Fin N → A) (σ : Fin N × Fin N → ℝ)
    (LSet : Finset (Fin N × Fin N)) (U : Fin N × Fin N → Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N × Fin N → Fin N → ℂ) : A :=
  ∑ L ∈ LSet, lowRankTerm c (σ L) (U L) (lam L)

/-- Definitional expansion of `lowRankInteractionSum`. -/
theorem lowRankInteractionSum_def [StarRing A] (c : Fin N → A) (σ : Fin N × Fin N → ℝ)
    (LSet : Finset (Fin N × Fin N)) (U : Fin N × Fin N → Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N × Fin N → Fin N → ℂ) :
    lowRankInteractionSum c σ LSet U lam =
      ∑ L ∈ LSet, lowRankTerm c (σ L) (U L) (lam L) := by
  rfl

end RotatedOperators

section CanonicalFockSpace

/-- Canonical operator algebra on the $2^N$-dimensional fermionic Fock space
$\bigwedge \mathbb C^N$, represented as complex matrices indexed by orbital occupation
subsets `Finset (Fin N)`. -/
abbrev FockOp (N : ℕ) : Type :=
  Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ

/-- Canonical fermionic creation operator $\hat c_p^\dagger$ on `FockOp N`, obtained from
`TauCeti`'s `Module.Basis.exteriorCreation` on the exterior algebra of `Fin N → ℂ`. -/
noncomputable def fockCreate (N : ℕ) (p : Fin N) : FockOp N :=
  LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N)))
    ((Pi.basisFun ℂ (Fin N)).exteriorCreation p)

/-- Canonical fermionic annihilation operator $\hat c_p$ on `FockOp N`, obtained from
`TauCeti`'s `Module.Basis.exteriorContraction` on the exterior algebra of `Fin N → ℂ`. -/
noncomputable def fockAnnihilate (N : ℕ) (p : Fin N) : FockOp N :=
  LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N)))
    ((Pi.basisFun ℂ (Fin N)).exteriorContraction p)

/-- Definitional expansion of `fockCreate`. -/
theorem fockCreate_def (N : ℕ) (p : Fin N) :
    fockCreate N p = LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N)))
      ((Pi.basisFun ℂ (Fin N)).exteriorCreation p) := by
  rfl

/-- Definitional expansion of `fockAnnihilate`. -/
theorem fockAnnihilate_def (N : ℕ) (p : Fin N) :
    fockAnnihilate N p = LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N)))
      ((Pi.basisFun ℂ (Fin N)).exteriorContraction p) := by
  rfl

/-- Entrywise formula for `fockCreate N p`. -/
theorem fockCreate_apply (N : ℕ) (p : Fin N) (t s : Finset (Fin N)) :
    fockCreate N p t s =
      ((Pi.basisFun ℂ (Fin N)).exteriorCreation p (Pi.single s (1 : ℂ))) t := by
  rw [fockCreate_def, LinearMap.toMatrixAlgEquiv_apply]
  simp [Pi.basisFun_repr, Pi.basisFun_apply]

/-- Entrywise formula for `fockAnnihilate N p`. -/
theorem fockAnnihilate_apply (N : ℕ) (p : Fin N) (t s : Finset (Fin N)) :
    fockAnnihilate N p t s =
      ((Pi.basisFun ℂ (Fin N)).exteriorContraction p (Pi.single s (1 : ℂ))) t := by
  rw [fockAnnihilate_def, LinearMap.toMatrixAlgEquiv_apply]
  simp [Pi.basisFun_repr, Pi.basisFun_apply]

/-- `fockCreate N p` has real entries, hence is invariant under entrywise `star`. -/
private lemma fockCreate_real_entries (N : ℕ) (p : Fin N) (t s : Finset (Fin N)) :
    star (fockCreate N p t s) = fockCreate N p t s := by
  rw [fockCreate_apply, Module.Basis.exteriorCreation_apply]
  split_ifs with hp
  · rw [Units.smul_def, zsmul_eq_mul, Pi.single_apply]
    split_ifs <;> simp
  · simp

/-- In `FockOp N`, `star (fockAnnihilate N p) = fockCreate N p`. -/
theorem star_fockAnnihilate (N : ℕ) (p : Fin N) :
    star (fockAnnihilate N p) = fockCreate N p := by
  ext s t
  change star (fockAnnihilate N p t s) = fockCreate N p s t
  have hsum := (Pi.basisFun ℂ (Fin N)).sum_exteriorCreation_apply_mul p
    (Pi.single t (1 : ℂ)) (Pi.single s (1 : ℂ))
  have hL : (∑ x : Finset (Fin N),
      (Pi.basisFun ℂ (Fin N)).exteriorCreation p (Pi.single t (1 : ℂ)) x *
        (Pi.single s (1 : ℂ) : Finset (Fin N) → ℂ) x) = fockCreate N p s t := by
    rw [Finset.sum_eq_single s]
    · simp [fockCreate_apply]
    · intro x _ hxs; simp [Pi.single_apply, hxs]
    · simp
  have hR : (∑ x : Finset (Fin N),
      (Pi.single t (1 : ℂ) : Finset (Fin N) → ℂ) x *
        (Pi.basisFun ℂ (Fin N)).exteriorContraction p (Pi.single s (1 : ℂ)) x) =
      fockAnnihilate N p t s := by
    rw [Finset.sum_eq_single t]
    · simp [fockAnnihilate_apply]
    · intro x _ hxt; simp [Pi.single_apply, hxt]
    · simp
  rw [hL, hR] at hsum
  have hreal : star (fockCreate N p s t) = fockCreate N p s t := fockCreate_real_entries N p s t
  rw [← hsum, hreal]

/-- In `FockOp N`, `star (fockCreate N p) = fockAnnihilate N p`. -/
theorem star_fockCreate (N : ℕ) (p : Fin N) :
    star (fockCreate N p) = fockAnnihilate N p := by
  rw [← star_fockAnnihilate N p, star_star]

/-- The canonical Fock-space operators `fockAnnihilate N` satisfy `IsFermionicCAR`. -/
theorem isFermionicCAR_fockAnnihilate (N : ℕ) : IsFermionicCAR (fockAnnihilate N) := by
  refine isFermionicCAR_of_ann_cre_ann ?_ ?_
  · intro p q
    have h := (Pi.basisFun ℂ (Fin N)).exteriorContraction_mul_exteriorContraction_add_swap p q
    have h' := congrArg (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N)))) h
    simpa only [map_add, map_mul, map_zero, fockAnnihilate_def] using h'
  · intro p q
    have h := (Pi.basisFun ℂ (Fin N)).exteriorCreation_mul_exteriorContraction_add_swap p q
    have h' := congrArg (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N)))) h
    rw [star_fockAnnihilate, fockCreate_def, fockAnnihilate_def, ← map_mul, ← map_mul,
      ← map_add, h']
    split_ifs <;> simp

/-- Single-particle basis ket `|s⟩ = \hat c_s^\dagger |0⟩` in `Finset (Fin N) → ℂ`,
represented as the coordinate vector `Pi.single {s} 1`. -/
def singleParticleKet (N : ℕ) (s : Fin N) : Finset (Fin N) → ℂ :=
  Pi.single ({s} : Finset (Fin N)) 1

/-- Definitional expansion of `singleParticleKet`. -/
theorem singleParticleKet_def (N : ℕ) (s : Fin N) :
    singleParticleKet N s = Pi.single ({s} : Finset (Fin N)) 1 := by
  rfl

private lemma exteriorContraction_single_singleton (N : ℕ) (q s : Fin N) :
    (Pi.basisFun ℂ (Fin N)).exteriorContraction q (Pi.single ({s} : Finset (Fin N)) (1 : ℂ)) =
      if q = s then Pi.single (∅ : Finset (Fin N)) 1 else 0 := by
  ext u
  rw [Module.Basis.exteriorContraction_apply]
  by_cases hqu : q ∈ u
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hqu))]
    split_ifs with hqs
    · rw [Pi.single_apply, ite_eq_right_iff.mpr (by rintro rfl; simp at hqu)]
    · rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hqu h))]
    split_ifs with hqs
    · subst hqs
      rw [Pi.single_apply, Pi.single_apply]
      by_cases hu : u = ∅
      · subst hu
        simp [Finset.filter_singleton]
      · have hins : insert q u ≠ ({q} : Finset (Fin N)) := by
          intro h
          apply hu
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hxu
          have hx : x ∈ ({q} : Finset (Fin N)) := h ▸ Finset.mem_insert_of_mem hxu
          rw [Finset.mem_singleton] at hx
          subst hx
          exact hqu hxu
        simp [hins, hu]
    · simp only [Pi.zero_apply, Pi.single_apply]
      have hins : insert q u ≠ ({s} : Finset (Fin N)) := by
        intro h
        have hmem : q ∈ ({s} : Finset (Fin N)) := h ▸ Finset.mem_insert_self q u
        rw [Finset.mem_singleton] at hmem
        exact hqs hmem
      simp [hins]

private lemma exteriorCreation_single_empty (N : ℕ) (p : Fin N) :
    (Pi.basisFun ℂ (Fin N)).exteriorCreation p (Pi.single (∅ : Finset (Fin N)) (1 : ℂ)) =
      Pi.single ({p} : Finset (Fin N)) 1 := by
  ext t
  rw [Module.Basis.exteriorCreation_apply]
  split_ifs with hpt
  · rw [Pi.single_apply, Pi.single_apply]
    by_cases ht : t = {p}
    · subst ht; simp [Finset.filter_singleton]
    · have her : t.erase p ≠ ∅ := by
        intro h
        apply ht
        have : insert p (t.erase p) = ({p} : Finset (Fin N)) := by rw [h]; simp
        rwa [Finset.insert_erase hpt] at this
      simp [her, ht]
  · by_cases ht : t = {p}
    · subst ht; exact False.elim (hpt (Finset.mem_singleton_self p))
    · simp [ht]

/-- Applying the quadratic operator $\hat c_p^\dagger \hat c_q$ to the single-particle ket
`|s⟩` gives `δ_{q,s} |p⟩`. -/
theorem fockCreate_mul_fockAnnihilate_mulVec_singleParticleKet
    (N : ℕ) (p q s : Fin N) :
    (fockCreate N p * fockAnnihilate N q) *ᵥ singleParticleKet N s =
      if q = s then singleParticleKet N p else 0 := by
  have hmulVec (f : Module.End ℂ (Finset (Fin N) → ℂ)) (v : Finset (Fin N) → ℂ) :
      LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N))) f *ᵥ v = f v := by
    change LinearMap.toMatrix
      (Pi.basisFun ℂ (Finset (Fin N))) (Pi.basisFun ℂ (Finset (Fin N))) f *ᵥ v = f v
    simp
  rw [← Matrix.mulVec_mulVec, fockAnnihilate_def, fockCreate_def, hmulVec, hmulVec,
    singleParticleKet_def, exteriorContraction_single_singleton]
  split_ifs with hqs
  · rw [exteriorCreation_single_empty, singleParticleKet_def]
  · simp

/-- Action of a quadratic operator $\sum_{p,s} M_{p,s} \hat c_p^\dagger \hat c_s$ on the
single-particle ket `|q⟩` evaluated at `{p}`. -/
theorem sum_smul_fockCreate_mul_fockAnnihilate_mulVec_apply (N : ℕ)
    (M : Matrix (Fin N) (Fin N) ℂ) (p q : Fin N) :
    ((∑ p' : Fin N, ∑ s' : Fin N, M p' s' • (fockCreate N p' * fockAnnihilate N s')) *ᵥ
      singleParticleKet N q) {p} = M p q := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
    fockCreate_mul_fockAnnihilate_mulVec_singleParticleKet, smul_eq_mul]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp [singleParticleKet_def]
    · intro s _ hsq; simp [hsq]
    · simp
  · intro p' _ hp'p
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hsq
    · simp [singleParticleKet_def, hp'p.symm]
    · simp
  · simp

/-- On canonical Fock space `FockOp N`, the quadratic monomials $\hat c_p^\dagger \hat c_s$
are linearly independent: equality of $\sum_{p,s} M_{p,s} \hat c_p^\dagger \hat c_s$ and
$\sum_{p,s} K_{p,s} \hat c_p^\dagger \hat c_s$ forces `M = K`. -/
theorem sum_smul_fockCreate_mul_fockAnnihilate_inj (N : ℕ)
    {M K : Matrix (Fin N) (Fin N) ℂ}
    (h : (∑ p : Fin N, ∑ s : Fin N, M p s • (fockCreate N p * fockAnnihilate N s)) =
      ∑ p : Fin N, ∑ s : Fin N, K p s • (fockCreate N p * fockAnnihilate N s)) :
    M = K := by
  ext p q
  have hmv := congrArg (fun A : FockOp N ↦ (A *ᵥ singleParticleKet N q) {p}) h
  simpa only [sum_smul_fockCreate_mul_fockAnnihilate_mulVec_apply] using hmv

end CanonicalFockSpace

end Papers.arxiv_2109_09404
