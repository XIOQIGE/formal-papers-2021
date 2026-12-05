module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrokh Labib, "Stabilizer rank and
   higher-order Fourier analysis", arXiv:2107.10551, https://arxiv.org/abs/2107.10551, DOI:
   https://doi.org/10.22331/q-2022-02-09-645. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Stabilizer Rank and Higher-Order Fourier Analysis

This module defines the mathematical objects of Farrokh Labib,
*Stabilizer rank and higher-order Fourier analysis* (`arXiv:2107.10551`, Sections 2–6):

## Main definitions

* `vecWeight`, `phase`, `omega`: lift `|·| : 𝔽_p^n → ℕ`, exponential character `e : 𝕋 → ℂ`,
  and primitive `p`-th root of unity `ω_p = e^{2πi/p}`.
* `addDeriv`, `iterDeriv`, `affineAddDeriv`: additive discrete derivatives `Δ_h` on `𝔽_p^n` and
  on affine subspaces `H ⊆ 𝔽_p^n`.
* `IsNonclassicalPoly`, `IsClassicalPoly`, `nonclassicalDegree`: nonclassical and classical
  polynomials `𝔽_p^n → 𝕋` (Definition 3.5, `def:non-classical_polynomial`).
* `polyRank`, `rank`, `fourierRank`, `classicalPolyRank`, `classicalFourierRank`: polynomial
  rank `rank_d(P)`, `rank(P)` and Fourier rank `frank_d(f)` (Definitions 3.9 and 3.12,
  `def:rank_poly`, `def:frank`, plus classical variants from Section 6).
* `avgInner`, `fourierTransform`, `fourierInner`: normalized expectation inner product and
  discrete Fourier transform on `𝔽_p^n`.
* `IsQuadraticFormOn`, `WeylHeisenbergGroup`, `IsStabilizerSubgroup`, `IsStabilizerState`,
  `stabilizerRank`: quadratic forms on affine subspaces (Definition 3.1, `def:quadratic-form`),
  the `n`-qudit Pauli / Weyl–Heisenberg group, stabilizer states, and stabilizer rank
  `χ(|ψ⟩)` (Definition 3.4, `def:stab`), plus qubit Clifford gates (`qubitHadamard`,
  `qubitPhaseS`, `qubitCNOT`) and `IsQubitCliffordStabilizerState`.
* `magicPoly2`, `magicPoly3`, `magicPolyOdd`, `magicState2`, `magicState3`, `magicStateOdd`,
  `norPoly`, `andPoly`: the `n`-qudit magic states (Section 4.1) and Boolean NOR/AND phase
  polynomials (Section 6).
-/

public section

namespace Papers.arxiv_2107_10551

open scoped ComplexConjugate

/-! ### Preliminaries: Weight, Phase Character, and Derivatives -/

/-- The integer weight `|x| = |x₁| + ⋯ + |xₙ|` of a vector `x ∈ 𝔽_p^n`, where each coordinate is
lifted to `{0, …, p - 1}` via `ZMod.val`. -/
def vecWeight {p n : ℕ} (x : Fin n → ZMod p) : ℕ :=
  ∑ i : Fin n, (x i).val

@[simp]
theorem vecWeight_zero (p n : ℕ) : vecWeight (0 : Fin n → ZMod p) = 0 := by
  simp [vecWeight]

theorem vecWeight_eq_sum {p n : ℕ} (x : Fin n → ZMod p) :
    vecWeight x = ∑ i : Fin n, (x i).val := by rfl

/-- Equation `(eq:property_||)` in Section 2: for `a, b ∈ 𝔽_2`,
`|a + b| = |a| + |b| - 2 |a b|` in `ℤ`. -/
theorem val_add_zmod2 (a b : ZMod 2) :
    ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - 2 * ((a * b).val : ℤ) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Equation `(eq:property_||_3)` in Section 2: for `a, b ∈ 𝔽_3`,
`|a + b| ≡ |a| + |b| + 3 (|a^2 b| + |a b^2|) - 6 |a b| (mod 9)`. -/
theorem val_add_zmod3 (a b : ZMod 3) :
    ((a + b).val : ℤ) ≡
      (a.val : ℤ) + (b.val : ℤ) + 3 * (((a ^ 2 * b).val : ℤ) + ((a * b ^ 2).val : ℤ)) -
        6 * ((a * b).val : ℤ) [ZMOD 9] := by
  fin_cases a <;> fin_cases b <;> decide

/-- The exponential phase map `e : 𝕋 → ℂ`, `e(t) = e^{2π i t}`, realized on `UnitAddCircle`. -/
noncomputable def phase (t : UnitAddCircle) : ℂ :=
  (AddCircle.toCircle t : ℂ)

@[simp]
theorem phase_zero : phase 0 = 1 := by
  simp [phase]

theorem phase_add (s t : UnitAddCircle) : phase (s + t) = phase s * phase t := by
  simp [phase, AddCircle.toCircle_add]

theorem phase_neg (t : UnitAddCircle) : phase (-t) = star (phase t) := by
  simp only [phase, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, RCLike.star_def]

theorem phase_sub (s t : UnitAddCircle) : phase (s - t) = phase s * star (phase t) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem phase_nsmul (k : ℕ) (t : UnitAddCircle) : phase (k • t) = phase t ^ k := by
  simp [phase, AddCircle.toCircle_nsmul]

theorem phase_zsmul (k : ℤ) (t : UnitAddCircle) : phase (k • t) = phase t ^ k := by
  simp [phase, AddCircle.toCircle_zsmul]

@[simp]
theorem norm_phase (t : UnitAddCircle) : ‖phase t‖ = 1 := by
  simp [phase]

theorem phase_ne_zero (t : UnitAddCircle) : phase t ≠ 0 := by
  intro h
  have h1 := norm_phase t
  rw [h, norm_zero] at h1
  norm_num at h1

theorem phase_mul_star_self (t : UnitAddCircle) : phase t * star (phase t) = 1 := by
  rw [← phase_neg, ← phase_add, add_neg_cancel, phase_zero]

theorem star_phase_mul_self (t : UnitAddCircle) : star (phase t) * phase t = 1 := by
  rw [mul_comm, phase_mul_star_self]

theorem phase_injective : Function.Injective phase :=
  Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)

theorem phase_coe_real (r : ℝ) :
    phase (r : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * r) := by
  simp only [phase, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem phase_toAddCircle_eq_exp {N : ℕ} [NeZero N] (a : ZMod N) :
    phase (ZMod.toAddCircle a) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (N : ℝ))) := by
  rw [ZMod.toAddCircle_apply, phase_coe_real]
  push_cast
  rfl

/-- The primitive `p`-th root of unity `ω_p = e^{2π i / p}`. -/
noncomputable def omega (p : ℕ) [NeZero p] : ℂ :=
  phase (ZMod.toAddCircle (1 : ZMod p))

theorem omega_pow_val {p : ℕ} [NeZero p] (a : ZMod p) :
    omega p ^ a.val = phase (ZMod.toAddCircle a) := by
  rw [omega, ← phase_nsmul, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- The additive discrete derivative `(Δ_h P)(x) = P(x + h) - P(x)` on `𝔽_p^n`. -/
def addDeriv {p n : ℕ} {G : Type*} [AddCommGroup G]
    (h : Fin n → ZMod p) (P : (Fin n → ZMod p) → G) (x : Fin n → ZMod p) : G :=
  P (x + h) - P x

theorem addDeriv_apply {p n : ℕ} {G : Type*} [AddCommGroup G]
    (h : Fin n → ZMod p) (P : (Fin n → ZMod p) → G) (x : Fin n → ZMod p) :
    addDeriv h P x = P (x + h) - P x := by rfl

/-- The iterated additive discrete derivative `Δ_{h_0} ⋯ Δ_{h_{k-1}} P` for `k` directions. -/
def iterDeriv {p n : ℕ} {G : Type*} [AddCommGroup G] :
    ∀ {k : ℕ}, (Fin k → Fin n → ZMod p) → ((Fin n → ZMod p) → G) → (Fin n → ZMod p) → G
  | 0, _, P => P
  | _ + 1, h, P => addDeriv (h 0) (iterDeriv (fun i ↦ h i.succ) P)

@[simp]
theorem iterDeriv_zero {p n : ℕ} {G : Type*} [AddCommGroup G]
    (h : Fin 0 → Fin n → ZMod p) (P : (Fin n → ZMod p) → G) :
    iterDeriv h P = P := by rfl

@[simp]
theorem iterDeriv_succ {p n : ℕ} {G : Type*} [AddCommGroup G] {k : ℕ}
    (h : Fin (k + 1) → Fin n → ZMod p) (P : (Fin n → ZMod p) → G) :
    iterDeriv h P = addDeriv (h 0) (iterDeriv (fun i ↦ h i.succ) P) := by rfl

/-- The additive discrete derivative `(Δ_h Q)(x) = Q(x + h) - Q(x)` for a map `Q` defined on an
affine subspace `H ⊆ 𝔽_p^n` and direction `h ∈ L(H)`. -/
def affineAddDeriv {p n : ℕ} {G : Type*} [AddCommGroup G]
    {H : AffineSubspace (ZMod p) (Fin n → ZMod p)}
    (h : H.direction) (Q : H → G) (x : H) : G :=
  Q ⟨(x : Fin n → ZMod p) + (h : Fin n → ZMod p), by
    have hmem : (h : Fin n → ZMod p) +ᵥ (x : Fin n → ZMod p) ∈ H :=
      AffineSubspace.vadd_mem_of_mem_direction h.2 x.2
    simpa [vadd_eq_add, add_comm] using hmem⟩ - Q x

theorem affineAddDeriv_apply {p n : ℕ} {G : Type*} [AddCommGroup G]
    {H : AffineSubspace (ZMod p) (Fin n → ZMod p)}
    (h : H.direction) (Q : H → G) (x : H)
    (hx : (x : Fin n → ZMod p) + (h : Fin n → ZMod p) ∈ H) :
    affineAddDeriv h Q x = Q ⟨(x : Fin n → ZMod p) + (h : Fin n → ZMod p), hx⟩ - Q x := by rfl

/-! ### Nonclassical and Classical Polynomials (Section 3.2) -/

/-- Definition 3.5 (`def:non-classical_polynomial`): a map `P : 𝔽_p^n → 𝕋` is a nonclassical
polynomial of degree at most `d` if all `(d + 1)`-fold additive derivatives vanish identically. -/
def IsNonclassicalPoly {p n : ℕ} (d : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle) : Prop :=
  ∀ (h : Fin (d + 1) → Fin n → ZMod p) (x : Fin n → ZMod p), iterDeriv h P x = 0

theorem isNonclassicalPoly_iff {p n : ℕ} (d : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle) :
    IsNonclassicalPoly d P ↔
      ∀ (h : Fin (d + 1) → Fin n → ZMod p) (x : Fin n → ZMod p), iterDeriv h P x = 0 := by rfl

/-- A map `P : 𝔽_p^n → 𝕋` is a classical polynomial of degree at most `d` if it arises as `ι ∘ f`
from a multivariate polynomial `f ∈ 𝔽_p[x₁, …, xₙ]` of total degree at most `d`. -/
def IsClassicalPoly {p n : ℕ} [NeZero p] (d : ℕ)
    (P : (Fin n → ZMod p) → UnitAddCircle) : Prop :=
  ∃ f : MvPolynomial (Fin n) (ZMod p),
    f.totalDegree ≤ d ∧ ∀ x : Fin n → ZMod p, P x = ZMod.toAddCircle (MvPolynomial.eval x f)

theorem isClassicalPoly_iff {p n : ℕ} [NeZero p] (d : ℕ)
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    IsClassicalPoly d P ↔
      ∃ f : MvPolynomial (Fin n) (ZMod p),
        f.totalDegree ≤ d ∧
          ∀ x : Fin n → ZMod p, P x = ZMod.toAddCircle (MvPolynomial.eval x f) := by rfl

/-- The degree of a nonclassical polynomial `P : 𝔽_p^n → 𝕋` (Definition 3.5): the least `d ∈ ℕ`
such that `IsNonclassicalPoly d P`, or `⊤` if `P` is not a nonclassical polynomial of any finite
degree. -/
noncomputable def nonclassicalDegree {p n : ℕ}
    (P : (Fin n → ZMod p) → UnitAddCircle) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ k : ℕ, d = k ∧ IsNonclassicalPoly k P }

theorem nonclassicalDegree_eq_sInf {p n : ℕ}
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    nonclassicalDegree P = sInf { d : ℕ∞ | ∃ k : ℕ, d = k ∧ IsNonclassicalPoly k P } := by rfl

/-! ### Polynomial Rank and Fourier Rank (Section 3.3 & Section 6) -/

/-- Definition 3.9 (`def:rank_poly`): the `d`-rank `rank_d(P)` of a map `P : 𝔽_p^n → 𝕋` is the
minimal `r ∈ ℕ` (or `⊤` if none exists, e.g. `d = 1` for non-constant `P`) such that `P` can be
written as `Γ(Q₁, …, Qᵣ)` for nonclassical polynomials `Q₁, …, Qᵣ` of degree at most `d - 1`. -/
noncomputable def polyRank {p n : ℕ} (d : ℕ)
    (P : (Fin n → ZMod p) → UnitAddCircle) : ℕ∞ :=
  sInf { r : ℕ∞ | ∃ k : ℕ, r = k ∧
    ∃ (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
      (Γ : (Fin k → UnitAddCircle) → UnitAddCircle),
      (∀ i, IsNonclassicalPoly (d - 1) (Q i)) ∧
      ∀ x, Γ (fun i ↦ Q i x) = P x }

theorem polyRank_eq_sInf {p n : ℕ} (d : ℕ)
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    polyRank d P = sInf { r : ℕ∞ | ∃ k : ℕ, r = k ∧
      ∃ (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
        (Γ : (Fin k → UnitAddCircle) → UnitAddCircle),
        (∀ i, IsNonclassicalPoly (d - 1) (Q i)) ∧
        ∀ x, Γ (fun i ↦ Q i x) = P x } := by rfl

/-- The rank `rank(P) := rank_{deg(P)}(P)` of a nonclassical polynomial `P` (Definition 3.9). -/
noncomputable def rank {p n : ℕ} (P : (Fin n → ZMod p) → UnitAddCircle) : ℕ∞ :=
  match nonclassicalDegree P with
  | ⊤ => ⊤
  | (d : ℕ) => polyRank d P

theorem rank_eq_polyRank {p n : ℕ} {P : (Fin n → ZMod p) → UnitAddCircle} {d : ℕ}
    (hd : nonclassicalDegree P = d) : rank P = polyRank d P := by
  unfold rank
  rw [hd]

/-- Definition 3.12 (`def:frank`): the degree-`d` Fourier rank `frank_d(f)` of `f : 𝔽_p^n → ℂ`
is the minimal `r ∈ ℕ` (in `ℕ∞`) such that `f(x) = ∑ᵢ cᵢ e(Qᵢ(x))` for nonclassical polynomials
`Q₁, …, Qᵣ` of degree at most `d - 1` and constants `cᵢ ∈ ℂ`. -/
noncomputable def fourierRank {p n : ℕ} (d : ℕ)
    (f : (Fin n → ZMod p) → ℂ) : ℕ∞ :=
  sInf { r : ℕ∞ | ∃ k : ℕ, r = k ∧
    ∃ (c : Fin k → ℂ) (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle),
      (∀ i, IsNonclassicalPoly (d - 1) (Q i)) ∧
      ∀ x, f x = ∑ i, c i * phase (Q i x) }

theorem fourierRank_eq_sInf {p n : ℕ} (d : ℕ)
    (f : (Fin n → ZMod p) → ℂ) :
    fourierRank d f = sInf { r : ℕ∞ | ∃ k : ℕ, r = k ∧
      ∃ (c : Fin k → ℂ) (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle),
        (∀ i, IsNonclassicalPoly (d - 1) (Q i)) ∧
        ∀ x, f x = ∑ i, c i * phase (Q i x) } := by rfl

/-- The classical `d`-rank `rank'_d(P)` (Section 6), allowing only classical polynomials of degree
at most `d - 1`. -/
noncomputable def classicalPolyRank {p n : ℕ} [NeZero p] (d : ℕ)
    (P : (Fin n → ZMod p) → UnitAddCircle) : ℕ∞ :=
  sInf { r : ℕ∞ | ∃ k : ℕ, r = k ∧
    ∃ (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
      (Γ : (Fin k → UnitAddCircle) → UnitAddCircle),
      (∀ i, IsClassicalPoly (d - 1) (Q i)) ∧
      ∀ x, Γ (fun i ↦ Q i x) = P x }

theorem classicalPolyRank_eq_sInf {p n : ℕ} [NeZero p] (d : ℕ)
    (P : (Fin n → ZMod p) → UnitAddCircle) :
    classicalPolyRank d P = sInf { r : ℕ∞ | ∃ k : ℕ, r = k ∧
      ∃ (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle)
        (Γ : (Fin k → UnitAddCircle) → UnitAddCircle),
        (∀ i, IsClassicalPoly (d - 1) (Q i)) ∧
        ∀ x, Γ (fun i ↦ Q i x) = P x } := by rfl

/-- The classical degree-`d` Fourier rank `frank'_d(f)` (Section 6), allowing only classical
polynomials of degree at most `d - 1`. -/
noncomputable def classicalFourierRank {p n : ℕ} [NeZero p] (d : ℕ)
    (f : (Fin n → ZMod p) → ℂ) : ℕ∞ :=
  sInf { r : ℕ∞ | ∃ k : ℕ, r = k ∧
    ∃ (c : Fin k → ℂ) (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle),
      (∀ i, IsClassicalPoly (d - 1) (Q i)) ∧
      ∀ x, f x = ∑ i, c i * phase (Q i x) }

theorem classicalFourierRank_eq_sInf {p n : ℕ} [NeZero p] (d : ℕ)
    (f : (Fin n → ZMod p) → ℂ) :
    classicalFourierRank d f = sInf { r : ℕ∞ | ∃ k : ℕ, r = k ∧
      ∃ (c : Fin k → ℂ) (Q : Fin k → (Fin n → ZMod p) → UnitAddCircle),
        (∀ i, IsClassicalPoly (d - 1) (Q i)) ∧
        ∀ x, f x = ∑ i, c i * phase (Q i x) } := by rfl

/-! ### Normalized Inner Product and Fourier Transform (Section 2) -/

/-- The normalized inner product `⟨f, g⟩ = 𝔼_{x ∈ 𝔽_p^n} f(x) conj(g(x))` on `𝔽_p^n → ℂ`. -/
noncomputable def avgInner {p n : ℕ} [NeZero p]
    (f g : (Fin n → ZMod p) → ℂ) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, f x * star (g x)

theorem avgInner_eq {p n : ℕ} [NeZero p] (f g : (Fin n → ZMod p) → ℂ) :
    avgInner f g = ((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, f x * star (g x) := by rfl

/-- The discrete Fourier transform `f̂(α) = 𝔼_{x ∈ 𝔽_p^n} f(x) ω_p^{⟨α, x⟩}` on `𝔽_p^n`. -/
noncomputable def fourierTransform {p n : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℂ) (α : Fin n → ZMod p) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, f x * phase (ZMod.toAddCircle (α ⬝ᵥ x))

theorem fourierTransform_eq {p n : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℂ) (α : Fin n → ZMod p) :
    fourierTransform f α =
      ((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, f x * phase (ZMod.toAddCircle (α ⬝ᵥ x)) := by rfl

/-- The unnormalized Fourier-side inner product `⟨f̂, ĝ⟩ = ∑_{α ∈ 𝔽_p^n} f̂(α) conj(ĝ(α))`. -/
noncomputable def fourierInner {p n : ℕ} [NeZero p]
    (F G : (Fin n → ZMod p) → ℂ) : ℂ :=
  ∑ α : Fin n → ZMod p, F α * star (G α)

theorem fourierInner_eq {p n : ℕ} [NeZero p] (F G : (Fin n → ZMod p) → ℂ) :
    fourierInner F G = ∑ α : Fin n → ZMod p, F α * star (G α) := by rfl

/-! ### Quadratic Forms, Weyl–Heisenberg Group, and Stabilizer States (Section 3.1) -/

/-- Definition 3.1 (`def:quadratic-form`) and the odd-prime analogue (Section 3.1): a map
`Q : H → G` on an affine subspace `H ⊆ 𝔽_p^n` is a quadratic form (or quadratic polynomial when
`G = 𝔽_p`) if `Δ_{h₁} Δ_{h₂} Q(x)` is independent of `x ∈ H` for all `h₁, h₂ ∈ L(H)`. -/
def IsQuadraticFormOn {p n : ℕ} {G : Type*} [AddCommGroup G]
    (H : AffineSubspace (ZMod p) (Fin n → ZMod p)) (Q : H → G) : Prop :=
  ∀ (h₁ h₂ : H.direction) (x y : H),
    affineAddDeriv h₁ (affineAddDeriv h₂ Q) x = affineAddDeriv h₁ (affineAddDeriv h₂ Q) y

theorem isQuadraticFormOn_iff {p n : ℕ} {G : Type*} [AddCommGroup G]
    (H : AffineSubspace (ZMod p) (Fin n → ZMod p)) (Q : H → G) :
    IsQuadraticFormOn H Q ↔
      ∀ (h₁ h₂ : H.direction) (x y : H),
        affineAddDeriv h₁ (affineAddDeriv h₂ Q) x =
          affineAddDeriv h₁ (affineAddDeriv h₂ Q) y := by rfl

/-- The phase modulus for the `n`-qudit Pauli / Weyl–Heisenberg group: `4` for qubits (`p = 2`,
including phases `{1, i, -1, -i}`) and `p` for odd primes `p`. -/
@[expose] def phaseMod (p : ℕ) : ℕ :=
  if p = 2 then 4 else p

theorem phaseMod_of_ne_two {p : ℕ} (hp2 : p ≠ 2) : phaseMod p = p := by
  unfold phaseMod
  simp [hp2]

instance instNeZeroPhaseMod (p : ℕ) [hp : Fact p.Prime] : NeZero (phaseMod p) := by
  refine ⟨?_⟩
  unfold phaseMod
  split_ifs
  · decide
  · exact hp.out.ne_zero

private theorem toAddCircle_phaseEmbedAux {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ZMod.toAddCircle (((if p = 2 then 2 else 1) * a.val : ℕ) : ZMod (phaseMod p)) =
      ZMod.toAddCircle a := by
  rw [ZMod.toAddCircle_natCast, ZMod.toAddCircle_apply]
  congr 1
  unfold phaseMod
  split_ifs with h2
  · subst h2; push_cast; ring
  · push_cast; ring

/-- The canonical additive embedding `ZMod p →+ ZMod (phaseMod p)` matching `ZMod.toAddCircle`. -/
def phaseEmbed (p : ℕ) [Fact p.Prime] : ZMod p →+ ZMod (phaseMod p) where
  toFun a := ((if p = 2 then 2 else 1) * a.val : ℕ)
  map_zero' := by simp
  map_add' a b := by
    apply ZMod.toAddCircle_injective
    rw [map_add, toAddCircle_phaseEmbedAux, toAddCircle_phaseEmbedAux,
      toAddCircle_phaseEmbedAux, map_add]

theorem toAddCircle_phaseEmbed {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ZMod.toAddCircle (phaseEmbed p a) = ZMod.toAddCircle a :=
  toAddCircle_phaseEmbedAux a

theorem phaseEmbed_injective (p : ℕ) [Fact p.Prime] : Function.Injective (phaseEmbed p) := by
  intro a b hab
  apply ZMod.toAddCircle_injective
  rw [← toAddCircle_phaseEmbed a, ← toAddCircle_phaseEmbed b, hab]

/-- The `n`-qudit Pauli / Weyl–Heisenberg group over `𝔽_p`: an element `(phase, x, z)` represents
the unitary operator `e(phase / phaseMod p) X^x Z^z` acting on `EuclideanSpace ℂ (Fin n → ZMod p)`.
-/
@[ext]
structure WeylHeisenbergGroup (p n : ℕ) where
  /-- Scalar phase index in `ZMod (phaseMod p)`. -/
  phase : ZMod (phaseMod p)
  /-- Shift exponent `x ∈ 𝔽_p^n`. -/
  x : Fin n → ZMod p
  /-- Clock (phase-flip) exponent `z ∈ 𝔽_p^n`. -/
  z : Fin n → ZMod p

namespace WeylHeisenbergGroup

variable {p n : ℕ} [Fact p.Prime]

instance instGroup : Group (WeylHeisenbergGroup p n) where
  mul g h := ⟨g.phase + h.phase + phaseEmbed p (g.z ⬝ᵥ h.x), g.x + h.x, g.z + h.z⟩
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.phase + phaseEmbed p (g.z ⬝ᵥ g.x), -g.x, -g.z⟩
  mul_assoc a b c := by
    apply WeylHeisenbergGroup.ext
    · change a.phase + b.phase + phaseEmbed p (a.z ⬝ᵥ b.x) + c.phase +
          phaseEmbed p ((a.z + b.z) ⬝ᵥ c.x) =
        a.phase + (b.phase + c.phase + phaseEmbed p (b.z ⬝ᵥ c.x)) +
          phaseEmbed p (a.z ⬝ᵥ (b.x + c.x))
      simp only [add_dotProduct, dotProduct_add, map_add]
      abel
    · exact add_assoc a.x b.x c.x
    · exact add_assoc a.z b.z c.z
  one_mul a := by
    apply WeylHeisenbergGroup.ext
    · change 0 + a.phase + phaseEmbed p ((0 : Fin n → ZMod p) ⬝ᵥ a.x) = a.phase
      simp
    · exact zero_add a.x
    · exact zero_add a.z
  mul_one a := by
    apply WeylHeisenbergGroup.ext
    · change a.phase + 0 + phaseEmbed p (a.z ⬝ᵥ (0 : Fin n → ZMod p)) = a.phase
      simp
    · exact add_zero a.x
    · exact add_zero a.z
  inv_mul_cancel a := by
    apply WeylHeisenbergGroup.ext
    · change -a.phase + phaseEmbed p (a.z ⬝ᵥ a.x) + a.phase +
          phaseEmbed p ((-a.z) ⬝ᵥ a.x) = 0
      simp only [neg_dotProduct, map_neg]
      abel
    · exact neg_add_cancel a.x
    · exact neg_add_cancel a.z

@[simp]
theorem mul_phase (g h : WeylHeisenbergGroup p n) :
    (g * h).phase = g.phase + h.phase + phaseEmbed p (g.z ⬝ᵥ h.x) := by rfl

@[simp]
theorem mul_x (g h : WeylHeisenbergGroup p n) : (g * h).x = g.x + h.x := by rfl

@[simp]
theorem mul_z (g h : WeylHeisenbergGroup p n) : (g * h).z = g.z + h.z := by rfl

@[simp]
theorem one_phase : (1 : WeylHeisenbergGroup p n).phase = 0 := by rfl

@[simp]
theorem one_x : (1 : WeylHeisenbergGroup p n).x = 0 := by rfl

@[simp]
theorem one_z : (1 : WeylHeisenbergGroup p n).z = 0 := by rfl

@[simp]
theorem inv_phase (g : WeylHeisenbergGroup p n) :
    g⁻¹.phase = -g.phase + phaseEmbed p (g.z ⬝ᵥ g.x) := by rfl

@[simp]
theorem inv_x (g : WeylHeisenbergGroup p n) : g⁻¹.x = -g.x := by rfl

@[simp]
theorem inv_z (g : WeylHeisenbergGroup p n) : g⁻¹.z = -g.z := by rfl

instance instFintype : Fintype (WeylHeisenbergGroup p n) :=
  Fintype.ofEquiv (ZMod (phaseMod p) × (Fin n → ZMod p) × (Fin n → ZMod p))
    { toFun := fun t ↦ ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun g ↦ (g.phase, g.x, g.z)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Unitary action of `g = e(phase / phaseMod p) X^x Z^z` on `n`-qudit states
`EuclideanSpace ℂ (Fin n → ZMod p)`. -/
noncomputable def applyVec (g : WeylHeisenbergGroup p n)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod p)) : EuclideanSpace ℂ (Fin n → ZMod p) :=
  WithLp.toLp 2 fun y ↦
    Papers.arxiv_2107_10551.phase (ZMod.toAddCircle g.phase) *
      Papers.arxiv_2107_10551.phase (ZMod.toAddCircle (g.z ⬝ᵥ (y - g.x))) *
      ψ.ofLp (y - g.x)

theorem applyVec_ofLp (g : WeylHeisenbergGroup p n)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod p)) (y : Fin n → ZMod p) :
    (g.applyVec ψ).ofLp y =
      Papers.arxiv_2107_10551.phase (ZMod.toAddCircle g.phase) *
        Papers.arxiv_2107_10551.phase (ZMod.toAddCircle (g.z ⬝ᵥ (y - g.x))) *
        ψ.ofLp (y - g.x) := by rfl

theorem applyVec_one (ψ : EuclideanSpace ℂ (Fin n → ZMod p)) :
    (1 : WeylHeisenbergGroup p n).applyVec ψ = ψ := by
  ext y
  simp [applyVec_ofLp]

theorem applyVec_mul (g h : WeylHeisenbergGroup p n)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod p)) :
    (g * h).applyVec ψ = g.applyVec (h.applyVec ψ) := by
  ext y
  simp only [applyVec_ofLp, mul_phase, mul_x, mul_z, map_add, phase_add, toAddCircle_phaseEmbed]
  have hsub : y - (g.x + h.x) = y - g.x - h.x := by abel
  rw [hsub]
  have hdot : (g.z + h.z) ⬝ᵥ (y - g.x - h.x) + g.z ⬝ᵥ h.x =
      g.z ⬝ᵥ (y - g.x) + h.z ⬝ᵥ (y - g.x - h.x) := by
    simp only [add_dotProduct, dotProduct_sub]
    abel
  calc
    Papers.arxiv_2107_10551.phase (ZMod.toAddCircle g.phase) *
        Papers.arxiv_2107_10551.phase (ZMod.toAddCircle h.phase) *
        Papers.arxiv_2107_10551.phase (ZMod.toAddCircle (g.z ⬝ᵥ h.x)) *
        Papers.arxiv_2107_10551.phase (ZMod.toAddCircle ((g.z + h.z) ⬝ᵥ (y - g.x - h.x))) *
        ψ.ofLp (y - g.x - h.x)
      = Papers.arxiv_2107_10551.phase (ZMod.toAddCircle g.phase) *
          Papers.arxiv_2107_10551.phase (ZMod.toAddCircle h.phase) *
          Papers.arxiv_2107_10551.phase
            (ZMod.toAddCircle ((g.z + h.z) ⬝ᵥ (y - g.x - h.x) + g.z ⬝ᵥ h.x)) *
          ψ.ofLp (y - g.x - h.x) := by
            rw [map_add, phase_add]; ring
    _ = Papers.arxiv_2107_10551.phase (ZMod.toAddCircle g.phase) *
          Papers.arxiv_2107_10551.phase (ZMod.toAddCircle h.phase) *
          Papers.arxiv_2107_10551.phase
            (ZMod.toAddCircle (g.z ⬝ᵥ (y - g.x) + h.z ⬝ᵥ (y - g.x - h.x))) *
          ψ.ofLp (y - g.x - h.x) := by rw [hdot]
    _ = _ := by rw [map_add, phase_add]; ring

end WeylHeisenbergGroup

/-- A maximal abelian stabilizer subgroup of `WeylHeisenbergGroup p n` containing no nontrivial
scalar operator. -/
def IsStabilizerSubgroup {p n : ℕ} [Fact p.Prime]
    (S : Subgroup (WeylHeisenbergGroup p n)) : Prop :=
  (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) ∧
  (∀ g ∈ S, g.x = 0 → g.z = 0 → g.phase = 0) ∧
  Nat.card S = p ^ n

theorem isStabilizerSubgroup_iff {p n : ℕ} [Fact p.Prime]
    (S : Subgroup (WeylHeisenbergGroup p n)) :
    IsStabilizerSubgroup S ↔
      (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) ∧
      (∀ g ∈ S, g.x = 0 → g.z = 0 → g.phase = 0) ∧
      Nat.card S = p ^ n := by rfl

/-- An `n`-qudit stabilizer state over `𝔽_p`: a unit vector `φ ∈ ℂ^{p^n}` fixed by a stabilizer
subgroup of the `n`-qudit Pauli / Weyl–Heisenberg group. -/
def IsStabilizerState (p n : ℕ) [Fact p.Prime]
    (φ : EuclideanSpace ℂ (Fin n → ZMod p)) : Prop :=
  ‖φ‖ = 1 ∧ ∃ S : Subgroup (WeylHeisenbergGroup p n),
    IsStabilizerSubgroup S ∧ ∀ g ∈ S, g.applyVec φ = φ

theorem isStabilizerState_iff (p n : ℕ) [Fact p.Prime]
    (φ : EuclideanSpace ℂ (Fin n → ZMod p)) :
    IsStabilizerState p n φ ↔
      ‖φ‖ = 1 ∧ ∃ S : Subgroup (WeylHeisenbergGroup p n),
        IsStabilizerSubgroup S ∧ ∀ g ∈ S, g.applyVec φ = φ := by rfl

/-- Definition 3.4 (`def:stab`): the stabilizer rank `χ(|ψ⟩)` of an `n`-qudit quantum state `ψ`
is the minimal `r ∈ ℕ` such that `ψ` is a `ℂ`-linear combination of `r` stabilizer states. -/
noncomputable def stabilizerRank (p n : ℕ) [Fact p.Prime]
    (ψ : EuclideanSpace ℂ (Fin n → ZMod p)) : ℕ :=
  sInf { r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → EuclideanSpace ℂ (Fin n → ZMod p)),
    (∀ i, IsStabilizerState p n (φ i)) ∧ ψ = ∑ i, c i • φ i }

theorem stabilizerRank_eq_sInf (p n : ℕ) [Fact p.Prime]
    (ψ : EuclideanSpace ℂ (Fin n → ZMod p)) :
    stabilizerRank p n ψ =
      sInf { r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → EuclideanSpace ℂ (Fin n → ZMod p)),
        (∀ i, IsStabilizerState p n (φ i)) ∧ ψ = ∑ i, c i • φ i } := by rfl

/-! ### Qubit Clifford Generators (`p = 2`, Section 1 & Theorem 3.2) -/

/-- Single-qubit Hadamard gate `H_j` acting on `n`-qubit states. -/
noncomputable def qubitHadamard (n : ℕ) (j : Fin n)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) : EuclideanSpace ℂ (Fin n → ZMod 2) :=
  WithLp.toLp 2 fun y ↦
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (ψ.ofLp (Function.update y j 0) +
        phase (ZMod.toAddCircle (y j)) * ψ.ofLp (Function.update y j 1))

theorem qubitHadamard_ofLp (n : ℕ) (j : Fin n)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    (qubitHadamard n j ψ).ofLp y =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (ψ.ofLp (Function.update y j 0) +
          phase (ZMod.toAddCircle (y j)) * ψ.ofLp (Function.update y j 1)) := by rfl

/-- Single-qubit phase gate `S_j = diag(1, i)` acting on `n`-qubit states. -/
noncomputable def qubitPhaseS (n : ℕ) (j : Fin n)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) : EuclideanSpace ℂ (Fin n → ZMod 2) :=
  WithLp.toLp 2 fun y ↦
    phase (ZMod.toAddCircle ((y j).val : ZMod 4)) * ψ.ofLp y

theorem qubitPhaseS_ofLp (n : ℕ) (j : Fin n)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    (qubitPhaseS n j ψ).ofLp y =
      phase (ZMod.toAddCircle ((y j).val : ZMod 4)) * ψ.ofLp y := by rfl

/-- Two-qubit controlled-NOT gate `CNOT_{j, k}` (`x_k ↦ x_k + x_j`) acting on `n`-qubit states. -/
noncomputable def qubitCNOT (n : ℕ) (j k : Fin n)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) : EuclideanSpace ℂ (Fin n → ZMod 2) :=
  WithLp.toLp 2 fun y ↦ ψ.ofLp (Function.update y k (y k + y j))

theorem qubitCNOT_ofLp (n : ℕ) (j k : Fin n)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    (qubitCNOT n j k ψ).ofLp y = ψ.ofLp (Function.update y k (y k + y j)) := by rfl

/-- States obtained from the computational all-zero state `|0⟩^{⊗ n}` by applying circuits
generated by the qubit Clifford gates `H_j`, `S_j`, and `CNOT_{j, k}` (`j ≠ k`) (Section 1). -/
inductive IsQubitCliffordStabilizerState (n : ℕ) :
    EuclideanSpace ℂ (Fin n → ZMod 2) → Prop
  | zero : IsQubitCliffordStabilizerState n (Cslib.Quantum.ket 0)
  | hadamard (j : Fin n) {ψ} :
      IsQubitCliffordStabilizerState n ψ →
      IsQubitCliffordStabilizerState n (qubitHadamard n j ψ)
  | phaseS (j : Fin n) {ψ} :
      IsQubitCliffordStabilizerState n ψ →
      IsQubitCliffordStabilizerState n (qubitPhaseS n j ψ)
  | cnot (j k : Fin n) (hjk : j ≠ k) {ψ} :
      IsQubitCliffordStabilizerState n ψ →
      IsQubitCliffordStabilizerState n (qubitCNOT n j k ψ)

/-- Stabilizer rank with respect to `n`-qubit Clifford-circuit stabilizer states. -/
noncomputable def qubitCliffordStabilizerRank (n : ℕ)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) : ℕ :=
  sInf { r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → EuclideanSpace ℂ (Fin n → ZMod 2)),
    (∀ i, IsQubitCliffordStabilizerState n (φ i)) ∧ ψ = ∑ i, c i • φ i }

theorem qubitCliffordStabilizerRank_eq_sInf (n : ℕ)
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    qubitCliffordStabilizerRank n ψ =
      sInf { r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → EuclideanSpace ℂ (Fin n → ZMod 2)),
        (∀ i, IsQubitCliffordStabilizerState n (φ i)) ∧ ψ = ∑ i, c i • φ i } := by rfl

/-! ### Magic States and Boolean Phase Polynomials (Sections 4.1 & 6) -/

/-- The `n`-qubit magic-state phase polynomial `P(x) = |x| / 8 ∈ 𝕋` (`eq:magicstate_p_2`). -/
noncomputable def magicPoly2 (n : ℕ) (x : Fin n → ZMod 2) : UnitAddCircle :=
  (((vecWeight x : ℝ) / 8 : ℝ) : UnitAddCircle)

theorem magicPoly2_apply (n : ℕ) (x : Fin n → ZMod 2) :
    magicPoly2 n x = (((vecWeight x : ℝ) / 8 : ℝ) : UnitAddCircle) := by rfl

theorem magicPoly2_eq_toAddCircle (n : ℕ) (x : Fin n → ZMod 2) :
    magicPoly2 n x = ZMod.toAddCircle (vecWeight x : ZMod 8) := by
  unfold magicPoly2
  rw [ZMod.toAddCircle_natCast]
  norm_num

/-- The `n`-qutrit magic-state phase polynomial `P(x) = |x| / 9 ∈ 𝕋` (`eq:magicstate_p3`). -/
noncomputable def magicPoly3 (n : ℕ) (x : Fin n → ZMod 3) : UnitAddCircle :=
  (((vecWeight x : ℝ) / 9 : ℝ) : UnitAddCircle)

theorem magicPoly3_apply (n : ℕ) (x : Fin n → ZMod 3) :
    magicPoly3 n x = (((vecWeight x : ℝ) / 9 : ℝ) : UnitAddCircle) := by rfl

theorem magicPoly3_eq_toAddCircle (n : ℕ) (x : Fin n → ZMod 3) :
    magicPoly3 n x = ZMod.toAddCircle (vecWeight x : ZMod 9) := by
  unfold magicPoly3
  rw [ZMod.toAddCircle_natCast]
  norm_num

/-- The `n`-qudit (`p > 3`) magic-state phase polynomial `P_n(x) = ι(∑ᵢ P₁(xᵢ))`
(`eq:magicstate_p5`) associated with a univariate cubic polynomial `P₁ ∈ 𝔽_p[X]`. -/
noncomputable def magicPolyOdd (p n : ℕ) [NeZero p] (P₁ : Polynomial (ZMod p))
    (x : Fin n → ZMod p) : UnitAddCircle :=
  ZMod.toAddCircle (∑ i : Fin n, P₁.eval (x i))

theorem magicPolyOdd_apply (p n : ℕ) [NeZero p] (P₁ : Polynomial (ZMod p))
    (x : Fin n → ZMod p) :
    magicPolyOdd p n P₁ x = ZMod.toAddCircle (∑ i : Fin n, P₁.eval (x i)) := by rfl

/-- The normalized `n`-qudit quantum state `p^{-n/2} ∑_{x ∈ 𝔽_p^n} e(P(x)) |x⟩` associated with
a phase function `P : 𝔽_p^n → 𝕋`. -/
noncomputable def phaseState (p n : ℕ) [NeZero p]
    (P : (Fin n → ZMod p) → UnitAddCircle) : EuclideanSpace ℂ (Fin n → ZMod p) :=
  (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ)⁻¹ •
    ∑ x : Fin n → ZMod p, phase (P x) • Cslib.Quantum.ket x

theorem phaseState_ofLp (p n : ℕ) [NeZero p]
    (P : (Fin n → ZMod p) → UnitAddCircle) (x : Fin n → ZMod p) :
    (phaseState p n P).ofLp x = (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ)⁻¹ * phase (P x) := by
  classical
  simp [phaseState, Cslib.Quantum.ket_apply]

/-- The `n`-qubit magic state `|T⟩^{⊗ n} = 2^{-n/2} ∑_{x ∈ 𝔽_2^n} e(|x|/8) |x⟩`
(`eq:magicstate_p_2`). -/
noncomputable def magicState2 (n : ℕ) : EuclideanSpace ℂ (Fin n → ZMod 2) :=
  phaseState 2 n (magicPoly2 n)

theorem magicState2_eq (n : ℕ) : magicState2 n = phaseState 2 n (magicPoly2 n) := by rfl

/-- The `n`-qutrit magic state `|ψ_U⟩^{⊗ n} = 3^{-n/2} ∑_{x ∈ 𝔽_3^n} e(|x|/9) |x⟩`
(`eq:magicstate_p3`). -/
noncomputable def magicState3 (n : ℕ) : EuclideanSpace ℂ (Fin n → ZMod 3) :=
  phaseState 3 n (magicPoly3 n)

theorem magicState3_eq (n : ℕ) : magicState3 n = phaseState 3 n (magicPoly3 n) := by rfl

/-- The `n`-qudit magic state `|ψ_U⟩^{⊗ n} = p^{-n/2} ∑_{x ∈ 𝔽_p^n} ω_p^{∑ᵢ P₁(xᵢ)} |x⟩`
for a prime `p > 3` and univariate cubic polynomial `P₁ ∈ 𝔽_p[X]` (`eq:magicstate_p5`). -/
noncomputable def magicStateOdd (p n : ℕ) [NeZero p] (P₁ : Polynomial (ZMod p)) :
    EuclideanSpace ℂ (Fin n → ZMod p) :=
  phaseState p n (magicPolyOdd p n P₁)

theorem magicStateOdd_eq (p n : ℕ) [NeZero p] (P₁ : Polynomial (ZMod p)) :
    magicStateOdd p n P₁ = phaseState p n (magicPolyOdd p n P₁) := by rfl

/-- The Boolean NOR phase polynomial `NOR(x) = |1 + x₁| ⋯ |1 + xₙ| / 2 ∈ 𝕋` on `𝔽_2^n`
(Section 6). -/
noncomputable def norPoly (n : ℕ) (x : Fin n → ZMod 2) : UnitAddCircle :=
  ((((∏ i : Fin n, (1 + x i).val : ℕ) : ℝ) / 2 : ℝ) : UnitAddCircle)

/-- The Boolean AND phase polynomial `AND(x) = |x₁| ⋯ |xₙ| / 2 ∈ 𝕋` on `𝔽_2^n` (Section 6). -/
noncomputable def andPoly (n : ℕ) (x : Fin n → ZMod 2) : UnitAddCircle :=
  ((((∏ i : Fin n, (x i).val : ℕ) : ℝ) / 2 : ℝ) : UnitAddCircle)

theorem norPoly_eq_toAddCircle (n : ℕ) (x : Fin n → ZMod 2) :
    norPoly n x = ZMod.toAddCircle (∏ i : Fin n, (1 + x i)) := by
  unfold norPoly
  rw [ZMod.toAddCircle_apply]
  have hprod : (∏ i : Fin n, (1 + x i)).val = ∏ i : Fin n, (1 + x i).val := by
    by_cases hx : ∀ i : Fin n, x i = 0
    · simp only [hx, add_zero, Finset.prod_const_one]
      have h1 : (1 : ZMod 2).val = 1 := rfl
      simp [h1]
    · push Not at hx
      rcases hx with ⟨i, hi⟩
      have h1 : 1 + x i = 0 := by
        generalize hv : x i = v at hi
        fin_cases v
        · exact absurd rfl hi
        · decide
      have hL : (∏ j : Fin n, (1 + x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h1
      have hR : (∏ j : Fin n, (1 + x j).val) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1]; rfl)
      rw [hL, hR, ZMod.val_zero]
  rw [hprod]
  norm_num

theorem andPoly_eq_toAddCircle (n : ℕ) (x : Fin n → ZMod 2) :
    andPoly n x = ZMod.toAddCircle (∏ i : Fin n, x i) := by
  unfold andPoly
  rw [ZMod.toAddCircle_apply]
  have hprod : (∏ i : Fin n, x i).val = ∏ i : Fin n, (x i).val := by
    by_cases hx : ∀ i : Fin n, x i = 1
    · simp only [hx, Finset.prod_const_one]
      have h1 : (1 : ZMod 2).val = 1 := rfl
      simp [h1]
    · push Not at hx
      rcases hx with ⟨i, hi⟩
      have h0 : x i = 0 := by
        generalize hv : x i = v at hi
        fin_cases v
        · rfl
        · exact absurd rfl hi
      have hL : (∏ j : Fin n, x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      have hR : (∏ j : Fin n, (x j).val) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; rfl)
      rw [hL, hR, ZMod.val_zero]
  rw [hprod]
  norm_num

end Papers.arxiv_2107_10551

end
