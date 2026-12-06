module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xenia Fisenko, Sotiris Konstantinou-Rizos,
   Pavlos Xenitidis, "A discrete Darboux-Lax scheme for integrable difference equations",
   arXiv:2109.10372 (v1), https://arxiv.org/abs/2109.10372, DOI:
   https://doi.org/10.1016/j.chaos.2022.112059. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Discrete Darboux-Lax Scheme for Integrable Difference Equations

Formalization of Sections 1-3 of Fisenko, Konstantinou-Rizos, and Xenitidis (`arXiv:2109.10372v1`),
establishing lattice shift operators on `ℤ × ℤ`, quad-graph partial difference systems, discrete
Lax pairs and zero-curvature compatibility, Bäcklund transformations, discrete Darboux
transformations leaving a Lax pair covariant, fundamental-solution transport, linear-in-spectral
parameter Darboux matrices, and Bianchi four-matrix permutability diagrams.

## Main declarations

- `Papers.arxiv_2109_10372.shiftN`, `Papers.arxiv_2109_10372.shiftM`: unit lattice shifts
  `𝒮` and `𝒯` in the `n` and `m` directions on `ℤ × ℤ`.
- `Papers.arxiv_2109_10372.IsQuadGraphSolution`: satisfaction of a quad-graph system
  `Q(f_{00}, f_{10}, f_{01}, f_{11}) = 0` on every elementary lattice quadrilateral.
- `Papers.arxiv_2109_10372.DiscreteLaxPair`: matrix Lax pair `(L, M)` over a commutative ring.
- `Papers.arxiv_2109_10372.DiscreteLaxPair.SatisfiesCompatibilityAt`,
  `Papers.arxiv_2109_10372.DiscreteLaxPair.SatisfiesCompatibility`: discrete zero-curvature
  compatibility
  `L(f_{01}, f_{11}; λ) M(f_{00}, f_{01}; λ) = M(f_{10}, f_{11}; λ) L(f_{00}, f_{10}; λ)`.
- `Papers.arxiv_2109_10372.IsBacklundTransformation`: hetero- and auto-Bäcklund transformations
  connecting two quad-graph systems (including both integrability/existence and solution
  preservation).
- `Papers.arxiv_2109_10372.DiscreteLaxPair.IsDarbouxCovariance`,
  `Papers.arxiv_2109_10372.DiscreteLaxPair.IsDarbouxTransformAt`,
  `Papers.arxiv_2109_10372.DiscreteLaxPair.IsDarbouxTransform`: gauge-like Darboux covariance
  equations Eq. (7) and Eq. (11) with generic (cofinite) spectral invertibility.
- `Papers.arxiv_2109_10372.DiscreteLaxPair.IsDarbouxTransform.maps_fundamental_solutions`:
  transport of fundamental matrix solutions `Ψ ↦ B Ψ` under a discrete Darboux transformation.
- `Papers.arxiv_2109_10372.SatisfiesBianchiPermutability`: commutativity of four Darboux
  matrices around a Bianchi diamond diagram.

## Source correspondence

- `FKX_2021.tex` (`arXiv:2109.10372v1`), Sections 1-3:
  Eq. (1), Eq. (2), Eq. (3), Eq. (4), Definition 2.1 (Eq. (5)), Eq. (6),
  Definition 3.1 (Eq. (7)), Proposition 3.2 (lines 171-188), Eq. (10), Eq. (11),
  Eq. (12), Figure 2, and Eq. (13).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10372

section LatticeShifts

universe u

variable {α : Type u}

/-- Unit shift operator `𝒮` in the first lattice variable `n`, mapping `f(n, m)` to
`f(n + 1, m)`. -/
@[expose, nolint defsWithUnderscore]
def shiftN (f : ℤ × ℤ → α) (p : ℤ × ℤ) : α :=
  f (p.1 + 1, p.2)

/-- Unit shift operator `𝒯` in the second lattice variable `m`, mapping `f(n, m)` to
`f(n, m + 1)`. -/
@[expose, nolint defsWithUnderscore]
def shiftM (f : ℤ × ℤ → α) (p : ℤ × ℤ) : α :=
  f (p.1, p.2 + 1)

/-- Iterated shift operator `𝒮^k` in the first lattice variable `n` for any `k : ℤ`, mapping
`f(n, m)` to `f(n + k, m)`. -/
@[expose, nolint defsWithUnderscore]
def iterShiftN (k : ℤ) (f : ℤ × ℤ → α) (p : ℤ × ℤ) : α :=
  f (p.1 + k, p.2)

/-- Iterated shift operator `𝒯^ℓ` in the second lattice variable `m` for any `ℓ : ℤ`, mapping
`f(n, m)` to `f(n, m + ℓ)`. -/
@[expose, nolint defsWithUnderscore]
def iterShiftM (l : ℤ) (f : ℤ × ℤ → α) (p : ℤ × ℤ) : α :=
  f (p.1, p.2 + l)

@[simp]
theorem shiftN_apply (f : ℤ × ℤ → α) (n m : ℤ) : shiftN f (n, m) = f (n + 1, m) :=
  rfl

@[simp]
theorem shiftM_apply (f : ℤ × ℤ → α) (n m : ℤ) : shiftM f (n, m) = f (n, m + 1) :=
  rfl

@[simp]
theorem iterShiftN_apply (k : ℤ) (f : ℤ × ℤ → α) (n m : ℤ) :
    iterShiftN k f (n, m) = f (n + k, m) :=
  rfl

@[simp]
theorem iterShiftM_apply (l : ℤ) (f : ℤ × ℤ → α) (n m : ℤ) :
    iterShiftM l f (n, m) = f (n, m + l) :=
  rfl

/-- Commutativity of the unit lattice shifts `𝒯(𝒮(f)) = 𝒮(𝒯(f)) = f_{11}`. -/
theorem shiftM_shiftN (f : ℤ × ℤ → α) (n m : ℤ) :
    shiftM (shiftN f) (n, m) = shiftN (shiftM f) (n, m) := by
  simp [shiftM, shiftN]

/-- Forward difference operator `𝒮 - 1` in the `n` direction on additive groups. -/
@[expose, nolint defsWithUnderscore]
def diffN {M : Type u} [AddGroup M] (f : ℤ × ℤ → M) (p : ℤ × ℤ) : M :=
  shiftN f p - f p

/-- Forward difference operator `𝒯 - 1` in the `m` direction on additive groups. -/
@[expose, nolint defsWithUnderscore]
def diffM {M : Type u} [AddGroup M] (f : ℤ × ℤ → M) (p : ℤ × ℤ) : M :=
  shiftM f p - f p

@[simp]
theorem diffN_apply {M : Type u} [AddGroup M] (f : ℤ × ℤ → M) (n m : ℤ) :
    diffN f (n, m) = f (n + 1, m) - f (n, m) :=
  rfl

@[simp]
theorem diffM_apply {M : Type u} [AddGroup M] (f : ℤ × ℤ → M) (n m : ℤ) :
    diffM f (n, m) = f (n, m + 1) - f (n, m) :=
  rfl

/-- A lattice field `f : ℤ × ℤ → α` is a solution of the quad-graph system `Q = 0` when
`Q(f_{00}, f_{10}, f_{01}, f_{11}) = 0` holds at every lattice vertex `(n, m) ∈ ℤ × ℤ`. -/
@[expose, nolint defsWithUnderscore]
def IsQuadGraphSolution {β : Type*} [Zero β] (Q : α → α → α → α → β)
    (f : ℤ × ℤ → α) : Prop :=
  ∀ n m : ℤ, Q (f (n, m)) (f (n + 1, m)) (f (n, m + 1)) (f (n + 1, m + 1)) = 0

theorem isQuadGraphSolution_iff {β : Type*} [Zero β] (Q : α → α → α → α → β)
    (f : ℤ × ℤ → α) :
    IsQuadGraphSolution Q f ↔
      ∀ n m : ℤ, Q (f (n, m)) (shiftN f (n, m)) (shiftM f (n, m))
        (shiftN (shiftM f) (n, m)) = 0 :=
  Iff.rfl

/-- Definition 2.1 (Eq. (5)): a system of partial difference relations
`ℬ(f_{00}, f_{10}, f_{01}, g_{00}, g_{10}, g_{01}) = 0` is a (hetero-)Bäcklund transformation
between quad-graph systems `Q[f] = 0` and `P[g] = 0` if:
1. whenever `f` solves `Q[f] = 0`, `ℬ = 0` can be integrated for `g` and any resulting `g`
   solves `P[g] = 0`; and
2. conversely, whenever `g` solves `P[g] = 0`, `ℬ = 0` can be integrated for `f` and any
   resulting `f` solves `Q[f] = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsBacklundTransformation {γ δ η : Type*} [Zero δ] [Zero η]
    (Q : α → α → α → α → δ) (P : γ → γ → γ → γ → η)
    (BRel : α → α → α → γ → γ → γ → Prop) : Prop :=
  (∀ f : ℤ × ℤ → α, IsQuadGraphSolution Q f →
    ∃ g : ℤ × ℤ → γ, ∀ n m : ℤ,
      BRel (f (n, m)) (f (n + 1, m)) (f (n, m + 1))
        (g (n, m)) (g (n + 1, m)) (g (n, m + 1))) ∧
  (∀ f : ℤ × ℤ → α, ∀ g : ℤ × ℤ → γ,
    IsQuadGraphSolution Q f →
    (∀ n m : ℤ, BRel (f (n, m)) (f (n + 1, m)) (f (n, m + 1))
      (g (n, m)) (g (n + 1, m)) (g (n, m + 1))) →
    IsQuadGraphSolution P g) ∧
  (∀ g : ℤ × ℤ → γ, IsQuadGraphSolution P g →
    ∃ f : ℤ × ℤ → α, ∀ n m : ℤ,
      BRel (f (n, m)) (f (n + 1, m)) (f (n, m + 1))
        (g (n, m)) (g (n + 1, m)) (g (n, m + 1))) ∧
  (∀ f : ℤ × ℤ → α, ∀ g : ℤ × ℤ → γ,
    IsQuadGraphSolution P g →
    (∀ n m : ℤ, BRel (f (n, m)) (f (n + 1, m)) (f (n, m + 1))
      (g (n, m)) (g (n + 1, m)) (g (n, m + 1))) →
    IsQuadGraphSolution Q f)

/-- An auto-Bäcklund transformation for `Q[f] = 0` is a Bäcklund transformation from `Q` to
itself. -/
@[nolint defsWithUnderscore]
abbrev IsAutoBacklundTransformation {δ : Type*} [Zero δ]
    (Q : α → α → α → α → δ) (BRel : α → α → α → α → α → α → Prop) : Prop :=
  IsBacklundTransformation Q Q BRel

private example :
    IsAutoBacklundTransformation (fun (_a b c _d : ℤ) ↦ b - c)
      (fun f₀₀ f₁₀ f₀₁ g₀₀ g₁₀ g₀₁ ↦
        g₀₀ = f₀₀ + 1 ∧ g₁₀ = f₁₀ + 1 ∧ g₀₁ = f₀₁ + 1) ∧
    ¬ IsAutoBacklundTransformation (fun (_a b c _d : ℤ) ↦ b - c)
      (fun _ _ _ _ _ _ ↦ False) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f _
    exact ⟨fun p ↦ f p + 1, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  · intro f g hf hB n m
    have h0 : f (n + 1, m) - f (n, m + 1) = 0 := hf n m
    have h1 := (hB n m).2.1
    have h2 := (hB n m).2.2
    dsimp only
    omega
  · intro g _
    exact ⟨fun p ↦ g p - 1, fun _ _ ↦ by constructor <;> [ring; constructor <;> ring]⟩
  · intro f g hg hB n m
    have h0 : g (n + 1, m) - g (n, m + 1) = 0 := hg n m
    have h1 := (hB n m).2.1
    have h2 := (hB n m).2.2
    dsimp only
    omega
  · rintro ⟨hEx, _⟩
    obtain ⟨g, hg⟩ := hEx (fun _ ↦ 0) (fun _ _ ↦ rfl)
    exact hg 0 0

end LatticeShifts

section DiscreteLaxDarboux

universe u v w

/-- A discrete matrix Lax pair `(L, M)` for fields valued in `α` with spectral parameter in `𝕜`:
`L(f_{00}, f_{10}; λ)` governs shifts in the `n` direction and `M(f_{00}, f_{01}; λ)` governs
shifts in the `m` direction. -/
structure DiscreteLaxPair (𝕜 : Type u) [CommRing 𝕜] (α : Type v) (k : ℕ) where
  /-- Spatial (`n`-direction) Lax matrix `L(f_{00}, f_{10}; λ)`. -/
  L : α → α → 𝕜 → Matrix (Fin k) (Fin k) 𝕜
  /-- Temporal/second (`m`-direction) Lax matrix `M(f_{00}, f_{01}; λ)`. -/
  M : α → α → 𝕜 → Matrix (Fin k) (Fin k) 𝕜

attribute [nolint defsWithUnderscore] DiscreteLaxPair.L DiscreteLaxPair.M

variable {𝕜 : Type u} [CommRing 𝕜] {α : Type v} {k : ℕ}

namespace DiscreteLaxPair

/-- Overdetermined discrete linear system Eq. (3):
`𝒮(Ψ) = L(f_{00}, f_{10}; λ) Ψ` and `𝒯(Ψ) = M(f_{00}, f_{01}; λ) Ψ`. -/
@[expose, nolint defsWithUnderscore]
def IsLinearSystemSolution (pair : DiscreteLaxPair 𝕜 α k) (f : ℤ × ℤ → α) (lam : 𝕜)
    (Ψ : ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜) : Prop :=
  ∀ n m : ℤ,
    shiftN Ψ (n, m) = pair.L (f (n, m)) (f (n + 1, m)) lam * Ψ (n, m) ∧
    shiftM Ψ (n, m) = pair.M (f (n, m)) (f (n, m + 1)) lam * Ψ (n, m)

/-- A matrix solution `Ψ` of Eq. (3) is a fundamental solution when `Ψ(n, m)` is
invertible (`IsUnit (Ψ (n, m)).det`) at every lattice site `(n, m)`. -/
@[expose, nolint defsWithUnderscore]
def IsFundamentalSolution (pair : DiscreteLaxPair 𝕜 α k) (f : ℤ × ℤ → α) (lam : 𝕜)
    (Ψ : ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜) : Prop :=
  pair.IsLinearSystemSolution f lam Ψ ∧ ∀ n m : ℤ, IsUnit (Ψ (n, m)).det

/-- Discrete zero-curvature compatibility condition Eq. (4) at a fixed spectral parameter `lam`:
`L(f_{01}, f_{11}; λ) M(f_{00}, f_{01}; λ) = M(f_{10}, f_{11}; λ) L(f_{00}, f_{10}; λ)`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesCompatibilityAt (pair : DiscreteLaxPair 𝕜 α k) (f : ℤ × ℤ → α)
    (lam : 𝕜) : Prop :=
  ∀ n m : ℤ,
    pair.L (f (n, m + 1)) (f (n + 1, m + 1)) lam * pair.M (f (n, m)) (f (n, m + 1)) lam =
      pair.M (f (n + 1, m)) (f (n + 1, m + 1)) lam * pair.L (f (n, m)) (f (n + 1, m)) lam

/-- Discrete zero-curvature compatibility condition Eq. (4) for all spectral
parameters `λ ∈ 𝕜`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesCompatibility (pair : DiscreteLaxPair 𝕜 α k) (f : ℤ × ℤ → α) : Prop :=
  ∀ lam : 𝕜, pair.SatisfiesCompatibilityAt f lam

/-- Eq. (6): `(pair.L, pair.M)` is a Lax representation for `Q = 0` when
zero-curvature compatibility holds for `f` if and only if `f` solves `Q[f] = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsLaxRepresentation {β : Type w} [Zero β] (pair : DiscreteLaxPair 𝕜 α k)
    (Q : α → α → α → α → β) : Prop :=
  ∀ f : ℤ × ℤ → α, IsQuadGraphSolution Q f ↔ pair.SatisfiesCompatibility f

/-- Cross-differencing any solution of the linear system Eq. (3) yields the
zero-curvature operator acting on `Ψ(n, m)`. -/
theorem linear_system_cross_shift {pair : DiscreteLaxPair 𝕜 α k} {f : ℤ × ℤ → α} {lam : 𝕜}
    {Ψ : ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜} (hΨ : pair.IsLinearSystemSolution f lam Ψ)
    (n m : ℤ) :
    pair.L (f (n, m + 1)) (f (n + 1, m + 1)) lam * pair.M (f (n, m)) (f (n, m + 1)) lam *
        Ψ (n, m) =
      pair.M (f (n + 1, m)) (f (n + 1, m + 1)) lam * pair.L (f (n, m)) (f (n + 1, m)) lam *
        Ψ (n, m) := by
  have h1 := (hΨ n (m + 1)).1
  have h2 := (hΨ n m).2
  have h3 := (hΨ (n + 1) m).2
  have h4 := (hΨ n m).1
  simp only [shiftN_apply, shiftM_apply] at h1 h2 h3 h4
  calc
    pair.L (f (n, m + 1)) (f (n + 1, m + 1)) lam * pair.M (f (n, m)) (f (n, m + 1)) lam *
        Ψ (n, m)
      = pair.L (f (n, m + 1)) (f (n + 1, m + 1)) lam *
          (pair.M (f (n, m)) (f (n, m + 1)) lam * Ψ (n, m)) := by rw [Matrix.mul_assoc]
    _ = pair.L (f (n, m + 1)) (f (n + 1, m + 1)) lam * Ψ (n, m + 1) := by rw [← h2]
    _ = Ψ (n + 1, m + 1) := h1.symm
    _ = pair.M (f (n + 1, m)) (f (n + 1, m + 1)) lam * Ψ (n + 1, m) := h3
    _ = pair.M (f (n + 1, m)) (f (n + 1, m + 1)) lam *
          (pair.L (f (n, m)) (f (n + 1, m)) lam * Ψ (n, m)) := by rw [h4]
    _ = pair.M (f (n + 1, m)) (f (n + 1, m + 1)) lam * pair.L (f (n, m)) (f (n + 1, m)) lam *
          Ψ (n, m) := by rw [← Matrix.mul_assoc]

/-- Cleared-denominator discrete Darboux covariance equations Eq. (11):
`L(f̃_{00}, f̃_{10}; λ) B = 𝒮(B) L(f_{00}, f_{10}; λ)` and
`M(f̃_{00}, f̃_{01}; λ) B = 𝒯(B) M(f_{00}, f_{01}; λ)` for all `λ ∈ 𝕜` and `(n, m) ∈ ℤ × ℤ`. -/
@[expose, nolint defsWithUnderscore]
def IsDarbouxCovariance (pair : DiscreteLaxPair 𝕜 α k) (f ftilde : ℤ × ℤ → α)
    (B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜) : Prop :=
  (∀ (lam : 𝕜) (n m : ℤ),
    pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m) =
      shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam) ∧
  (∀ (lam : 𝕜) (n m : ℤ),
    pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m) =
      shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam)

/-- Pointwise discrete Darboux transformation at a fixed spectral parameter `lam`: `B(lam)` is
lattice-wide invertible (`IsUnit (B lam (n, m)).det`) and satisfies the covariance equations
Eq. (11) at `lam`. -/
@[expose, nolint defsWithUnderscore]
def IsDarbouxTransformAt (pair : DiscreteLaxPair 𝕜 α k) (f ftilde : ℤ × ℤ → α)
    (B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜) (lam : 𝕜) : Prop :=
  (∀ n m : ℤ, IsUnit (B lam (n, m)).det) ∧
  (∀ n m : ℤ,
    pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m) =
      shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam) ∧
  (∀ n m : ℤ,
    pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m) =
      shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam)

/-- Definition 3.1 (Eq. (7), Eq. (11)):
a spectral-parameter-dependent matrix `B(λ; n, m)` is a discrete Darboux transformation from `f`
to `f̃` for `pair` if it satisfies the cleared-denominator Darboux covariance equations Eq. (11)
for all `λ ∈ 𝕜`, is lattice-wide invertible at some spectral parameter `λ`, and fails to be
lattice-wide invertible at only finitely many spectral parameters `λ`. -/
@[expose, nolint defsWithUnderscore]
def IsDarbouxTransform (pair : DiscreteLaxPair 𝕜 α k) (f ftilde : ℤ × ℤ → α)
    (B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜) : Prop :=
  pair.IsDarbouxCovariance f ftilde B ∧
  (∃ lam : 𝕜, ∀ n m : ℤ, IsUnit (B lam (n, m)).det) ∧
  {lam : 𝕜 | ¬ ∀ n m : ℤ, IsUnit (B lam (n, m)).det}.Finite

/-- Extracting pointwise Darboux transformation data at any spectral parameter `lam` where
`B(lam)` is lattice-wide invertible. -/
theorem IsDarbouxTransform.at {pair : DiscreteLaxPair 𝕜 α k} {f ftilde : ℤ × ℤ → α}
    {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜} (hB : pair.IsDarbouxTransform f ftilde B)
    {lam : 𝕜} (hBu : ∀ n m : ℤ, IsUnit (B lam (n, m)).det) :
    pair.IsDarbouxTransformAt f ftilde B lam :=
  ⟨hBu, fun n m ↦ hB.1.1 lam n m, fun n m ↦ hB.1.2 lam n m⟩

/-- Equivalent inverse-right-multiplication form Eq. (7) of discrete Darboux
covariance at any spectral parameter `lam` where `B(lam)` is invertible:
`L(f̃_{00}, f̃_{10}; λ) = 𝒮(B) L(f_{00}, f_{10}; λ) B⁻¹` and
`M(f̃_{00}, f̃_{01}; λ) = 𝒯(B) M(f_{00}, f_{01}; λ) B⁻¹`. -/
theorem isDarbouxTransformAt_iff_conj (pair : DiscreteLaxPair 𝕜 α k) (f ftilde : ℤ × ℤ → α)
    (B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜) (lam : 𝕜) :
    pair.IsDarbouxTransformAt f ftilde B lam ↔
      (∀ n m : ℤ, IsUnit (B lam (n, m)).det) ∧
      (∀ n m : ℤ,
        pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam =
          shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam * (B lam (n, m))⁻¹) ∧
      (∀ n m : ℤ,
        pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam =
          shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam * (B lam (n, m))⁻¹) := by
  refine ⟨fun ⟨hu, hL, hM⟩ ↦ ⟨hu, fun n m ↦ ?_, fun n m ↦ ?_⟩,
    fun ⟨hu, hL, hM⟩ ↦ ⟨hu, fun n m ↦ ?_, fun n m ↦ ?_⟩⟩
  · have hinv : B lam (n, m) * (B lam (n, m))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (hu n m)
    calc
      pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam
        = pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam *
            (B lam (n, m) * (B lam (n, m))⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m)) *
            (B lam (n, m))⁻¹ := by rw [Matrix.mul_assoc]
      _ = shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam *
            (B lam (n, m))⁻¹ := by rw [hL]
  · have hinv : B lam (n, m) * (B lam (n, m))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (hu n m)
    calc
      pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam
        = pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam *
            (B lam (n, m) * (B lam (n, m))⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m)) *
            (B lam (n, m))⁻¹ := by rw [Matrix.mul_assoc]
      _ = shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam *
            (B lam (n, m))⁻¹ := by rw [hM]
  · have hinv : (B lam (n, m))⁻¹ * B lam (n, m) = 1 :=
      Matrix.nonsing_inv_mul _ (hu n m)
    calc
      pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m)
        = (shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam *
            (B lam (n, m))⁻¹) * B lam (n, m) := by rw [hL]
      _ = shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam *
            ((B lam (n, m))⁻¹ * B lam (n, m)) := by rw [Matrix.mul_assoc]
      _ = shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam := by
          rw [hinv, Matrix.mul_one]
  · have hinv : (B lam (n, m))⁻¹ * B lam (n, m) = 1 :=
      Matrix.nonsing_inv_mul _ (hu n m)
    calc
      pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m)
        = (shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam *
            (B lam (n, m))⁻¹) * B lam (n, m) := by rw [hM]
      _ = shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam *
            ((B lam (n, m))⁻¹ * B lam (n, m)) := by rw [Matrix.mul_assoc]
      _ = shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam := by
          rw [hinv, Matrix.mul_one]

/-- Conjugation form Eq. (7) of a discrete Darboux transformation at every spectral
parameter `lam` where `B(lam)` is lattice-wide invertible. -/
theorem IsDarbouxTransform.conj {pair : DiscreteLaxPair 𝕜 α k} {f ftilde : ℤ × ℤ → α}
    {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜} (hB : pair.IsDarbouxTransform f ftilde B)
    {lam : 𝕜} (hBu : ∀ n m : ℤ, IsUnit (B lam (n, m)).det) :
    (∀ n m : ℤ,
      pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam =
        shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam * (B lam (n, m))⁻¹) ∧
    (∀ n m : ℤ,
      pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam =
        shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam * (B lam (n, m))⁻¹) :=
  ((isDarbouxTransformAt_iff_conj pair f ftilde B lam).mp (hB.at hBu)).2

/-- Equivalent inverse-right-multiplication form Eq. (7) of a discrete Darboux transformation
at every lattice-wide invertible spectral parameter `λ`, together with cleared-denominator
covariance Eq. (11) at the finitely many singular spectral parameters `λ`. -/
theorem isDarbouxTransform_iff_conj (pair : DiscreteLaxPair 𝕜 α k) (f ftilde : ℤ × ℤ → α)
    (B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜) :
    pair.IsDarbouxTransform f ftilde B ↔
      (∃ lam : 𝕜, ∀ n m : ℤ, IsUnit (B lam (n, m)).det) ∧
      {lam : 𝕜 | ¬ ∀ n m : ℤ, IsUnit (B lam (n, m)).det}.Finite ∧
      (∀ lam : 𝕜, (∀ n m : ℤ, IsUnit (B lam (n, m)).det) →
        (∀ n m : ℤ,
          pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam =
            shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam * (B lam (n, m))⁻¹) ∧
        (∀ n m : ℤ,
          pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam =
            shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam * (B lam (n, m))⁻¹)) ∧
      (∀ lam : 𝕜, ¬ (∀ n m : ℤ, IsUnit (B lam (n, m)).det) →
        (∀ n m : ℤ,
          pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m) =
            shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam) ∧
        (∀ n m : ℤ,
          pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m) =
            shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam)) := by
  constructor
  · rintro ⟨hcov, hex, hfin⟩
    refine ⟨hex, hfin, fun lam hBu ↦ ?_,
      fun lam _ ↦ ⟨fun n m ↦ hcov.1 lam n m, fun n m ↦ hcov.2 lam n m⟩⟩
    exact ((isDarbouxTransformAt_iff_conj pair f ftilde B lam).mp
      ⟨hBu, fun n m ↦ hcov.1 lam n m, fun n m ↦ hcov.2 lam n m⟩).2
  · rintro ⟨hex, hfin, hreg, hsing⟩
    refine ⟨⟨fun lam n m ↦ ?_, fun lam n m ↦ ?_⟩, hex, hfin⟩
    · by_cases hBu : ∀ i j : ℤ, IsUnit (B lam (i, j)).det
      · exact ((isDarbouxTransformAt_iff_conj pair f ftilde B lam).mpr
          ⟨hBu, hreg lam hBu⟩).2.1 n m
      · exact (hsing lam hBu).1 n m
    · by_cases hBu : ∀ i j : ℤ, IsUnit (B lam (i, j)).det
      · exact ((isDarbouxTransformAt_iff_conj pair f ftilde B lam).mpr
          ⟨hBu, hreg lam hBu⟩).2.2 n m
      · exact (hsing lam hBu).2 n m

/-- Proposition 3.2 (Section 3, lines 171-188): at any spectral parameter `lam` where `B(lam)` is
invertible, a pointwise Darboux transformation `B` maps any fundamental solution `Ψ` of Eq. (8)
for `f` to a fundamental solution `Ψ̃(n, m) = B(λ; n, m) Ψ(n, m)` for `f̃`. -/
theorem IsDarbouxTransformAt.maps_fundamental_solutions {pair : DiscreteLaxPair 𝕜 α k}
    {f ftilde : ℤ × ℤ → α} {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜} {lam : 𝕜}
    (hB : pair.IsDarbouxTransformAt f ftilde B lam)
    {Ψ : ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜} (hΨ : pair.IsFundamentalSolution f lam Ψ) :
    pair.IsFundamentalSolution ftilde lam (fun p ↦ B lam p * Ψ p) := by
  rcases hB with ⟨huB, hBL, hBM⟩
  rcases hΨ with ⟨hlin, huΨ⟩
  refine ⟨fun n m ↦ ⟨?_, ?_⟩, fun n m ↦ ?_⟩
  · have h1 := (hlin n m).1
    simp only [shiftN_apply] at h1 ⊢
    calc
      B lam (n + 1, m) * Ψ (n + 1, m)
        = shiftN (B lam) (n, m) * (pair.L (f (n, m)) (f (n + 1, m)) lam * Ψ (n, m)) := by
          rw [h1]; rfl
      _ = (shiftN (B lam) (n, m) * pair.L (f (n, m)) (f (n + 1, m)) lam) * Ψ (n, m) := by
          rw [Matrix.mul_assoc]
      _ = (pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m)) * Ψ (n, m) := by
          rw [hBL]
      _ = pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * (B lam (n, m) * Ψ (n, m)) := by
          rw [Matrix.mul_assoc]
  · have h2 := (hlin n m).2
    simp only [shiftM_apply] at h2 ⊢
    calc
      B lam (n, m + 1) * Ψ (n, m + 1)
        = shiftM (B lam) (n, m) * (pair.M (f (n, m)) (f (n, m + 1)) lam * Ψ (n, m)) := by
          rw [h2]; rfl
      _ = (shiftM (B lam) (n, m) * pair.M (f (n, m)) (f (n, m + 1)) lam) * Ψ (n, m) := by
          rw [Matrix.mul_assoc]
      _ = (pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m)) * Ψ (n, m) := by
          rw [hBM]
      _ = pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * (B lam (n, m) * Ψ (n, m)) := by
          rw [Matrix.mul_assoc]
  · rw [Matrix.det_mul]
    exact (huB n m).mul (huΨ n m)

/-- Proposition 3.2 (Section 3, lines 171-188): a discrete Darboux transformation `B` maps any
fundamental solution `Ψ` of Eq. (8) at any spectral parameter `lam` where `B(lam)` is invertible
to a fundamental solution `B(λ) Ψ` for `f̃`. -/
theorem IsDarbouxTransform.maps_fundamental_solutions {pair : DiscreteLaxPair 𝕜 α k}
    {f ftilde : ℤ × ℤ → α} {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜}
    (hB : pair.IsDarbouxTransform f ftilde B) {lam : 𝕜}
    (hBu : ∀ n m : ℤ, IsUnit (B lam (n, m)).det)
    {Ψ : ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜} (hΨ : pair.IsFundamentalSolution f lam Ψ) :
    pair.IsFundamentalSolution ftilde lam (fun p ↦ B lam p * Ψ p) :=
  (hB.at hBu).maps_fundamental_solutions hΨ

/-- Pointwise Darboux covariance preserves zero-curvature compatibility at any spectral
parameter `lam` where `B(lam)` is invertible. -/
theorem IsDarbouxTransformAt.preserves_compatibilityAt {pair : DiscreteLaxPair 𝕜 α k}
    {f ftilde : ℤ × ℤ → α} {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜} {lam : 𝕜}
    (hB : pair.IsDarbouxTransformAt f ftilde B lam)
    (hf : pair.SatisfiesCompatibilityAt f lam) :
    pair.SatisfiesCompatibilityAt ftilde lam := by
  rcases hB with ⟨huB, hBL, hBM⟩
  intro n m
  have h1 :
      pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam *
        pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m) =
      B lam (n + 1, m + 1) *
        (pair.L (f (n, m + 1)) (f (n + 1, m + 1)) lam *
          pair.M (f (n, m)) (f (n, m + 1)) lam) := by
    calc
      pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam *
          pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m)
        = pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam *
            (pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m)) := by
          rw [Matrix.mul_assoc]
      _ = pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam *
            (B lam (n, m + 1) * pair.M (f (n, m)) (f (n, m + 1)) lam) := by
          rw [hBM n m]; rfl
      _ = (pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam * B lam (n, m + 1)) *
            pair.M (f (n, m)) (f (n, m + 1)) lam := by
          rw [← Matrix.mul_assoc]
      _ = (B lam (n + 1, m + 1) * pair.L (f (n, m + 1)) (f (n + 1, m + 1)) lam) *
            pair.M (f (n, m)) (f (n, m + 1)) lam := by
          rw [hBL n (m + 1)]; rfl
      _ = B lam (n + 1, m + 1) *
            (pair.L (f (n, m + 1)) (f (n + 1, m + 1)) lam *
              pair.M (f (n, m)) (f (n, m + 1)) lam) := by
          rw [Matrix.mul_assoc]
  have h2 :
      pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam *
        pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m) =
      B lam (n + 1, m + 1) *
        (pair.M (f (n + 1, m)) (f (n + 1, m + 1)) lam *
          pair.L (f (n, m)) (f (n + 1, m)) lam) := by
    calc
      pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam *
          pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m)
        = pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam *
            (pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m)) := by
          rw [Matrix.mul_assoc]
      _ = pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam *
            (B lam (n + 1, m) * pair.L (f (n, m)) (f (n + 1, m)) lam) := by
          rw [hBL n m]; rfl
      _ = (pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam * B lam (n + 1, m)) *
            pair.L (f (n, m)) (f (n + 1, m)) lam := by
          rw [← Matrix.mul_assoc]
      _ = (B lam (n + 1, m + 1) * pair.M (f (n + 1, m)) (f (n + 1, m + 1)) lam) *
            pair.L (f (n, m)) (f (n + 1, m)) lam := by
          rw [hBM (n + 1) m]; rfl
      _ = B lam (n + 1, m + 1) *
            (pair.M (f (n + 1, m)) (f (n + 1, m + 1)) lam *
              pair.L (f (n, m)) (f (n + 1, m)) lam) := by
          rw [Matrix.mul_assoc]
  have h3 :
      pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam *
        pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m) =
      pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam *
        pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m) := by
    rw [h1, hf n m, ← h2]
  have hinv := Matrix.mul_nonsing_inv (B lam (n, m)) (huB n m)
  calc
    pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam *
        pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam
      = (pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam *
          pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam * B lam (n, m)) *
          (B lam (n, m))⁻¹ := by
        rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    _ = (pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam *
          pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam * B lam (n, m)) *
          (B lam (n, m))⁻¹ := by rw [h3]
    _ = pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam *
          pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam := by
        rw [Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Discrete Darboux covariance preserves zero-curvature compatibility at every spectral
parameter `lam` where `B(lam)` is lattice-wide invertible. -/
theorem IsDarbouxTransform.preserves_compatibility_at {pair : DiscreteLaxPair 𝕜 α k}
    {f ftilde : ℤ × ℤ → α} {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜}
    (hB : pair.IsDarbouxTransform f ftilde B) {lam : 𝕜}
    (hBu : ∀ n m : ℤ, IsUnit (B lam (n, m)).det)
    (hf : pair.SatisfiesCompatibilityAt f lam) :
    pair.SatisfiesCompatibilityAt ftilde lam :=
  (hB.at hBu).preserves_compatibilityAt hf

/-- Over an infinite integral domain, if the compatibility commutator of `f̃` has polynomial
entries in the spectral parameter `λ`, then any discrete Darboux transformation `B` (being
invertible at all but finitely many `λ`) preserves zero-curvature compatibility for all `λ ∈ 𝕜`. -/
theorem IsDarbouxTransform.preserves_compatibility [IsDomain 𝕜] [Infinite 𝕜]
    {pair : DiscreteLaxPair 𝕜 α k} {f ftilde : ℤ × ℤ → α}
    {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜}
    (hB : pair.IsDarbouxTransform f ftilde B) (hf : pair.SatisfiesCompatibility f)
    (hpoly : ∀ (n m : ℤ) (i j : Fin k), ∃ P : Polynomial 𝕜, ∀ lam : 𝕜,
      (pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam *
          pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam -
        pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam *
          pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam) i j = P.eval lam) :
    pair.SatisfiesCompatibility ftilde := by
  intro lam n m
  ext i j
  rw [← sub_eq_zero]
  change (pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) lam *
      pair.M (ftilde (n, m)) (ftilde (n, m + 1)) lam -
    pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) lam *
      pair.L (ftilde (n, m)) (ftilde (n + 1, m)) lam) i j = 0
  rcases hpoly n m i j with ⟨P, hP⟩
  have hroots : {x : 𝕜 | P.IsRoot x}.Infinite := by
    have hinf : ({x : 𝕜 | ∀ n m : ℤ, IsUnit (B x (n, m)).det}).Infinite := by
      have huniv : (Set.univ : Set 𝕜).Infinite := Set.infinite_univ
      have hdiff := huniv.sdiff hB.2.2
      convert hdiff using 1
      ext x
      simp
    refine hinf.mono fun x hx ↦ ?_
    change P.eval x = 0
    rw [← hP x]
    have hc := hB.preserves_compatibility_at hx (hf x) n m
    change (pair.L (ftilde (n, m + 1)) (ftilde (n + 1, m + 1)) x *
        pair.M (ftilde (n, m)) (ftilde (n, m + 1)) x -
      pair.M (ftilde (n + 1, m)) (ftilde (n + 1, m + 1)) x *
        pair.L (ftilde (n, m)) (ftilde (n + 1, m)) x) i j = 0
    rw [hc, sub_self]
    rfl
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hroots
  rw [hP lam, hP0, Polynomial.eval_zero]

/-- When the Lax matrices `L` and `M` have constant determinants independent of the field that are
invertible at `lam`, any matrix satisfying the Darboux covariance equations Eq. (11)
has lattice-constant determinant `det B(λ; n, m) = det B(λ; 0, 0)` (Section 3, line 203). -/
theorem IsDarbouxCovariance.det_const {pair : DiscreteLaxPair 𝕜 α k}
    {f ftilde : ℤ × ℤ → α} {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜}
    (hB : pair.IsDarbouxCovariance f ftilde B)
    {dL dM : 𝕜 → 𝕜} {lam : 𝕜} (huL : IsUnit (dL lam)) (huM : IsUnit (dM lam))
    (hdetL : ∀ (g : ℤ × ℤ → α) (n m : ℤ),
      (pair.L (g (n, m)) (g (n + 1, m)) lam).det = dL lam)
    (hdetM : ∀ (g : ℤ × ℤ → α) (n m : ℤ),
      (pair.M (g (n, m)) (g (n, m + 1)) lam).det = dM lam)
    (n m : ℤ) :
    (B lam (n, m)).det = (B lam (0, 0)).det := by
  rcases hB with ⟨hBL, hBM⟩
  have stepN : ∀ i j : ℤ, (B lam (i + 1, j)).det = (B lam (i, j)).det := by
    intro i j
    have hd := congrArg Matrix.det (hBL lam i j)
    simp only [Matrix.det_mul, shiftN_apply, hdetL] at hd
    rw [mul_comm _ (dL lam)] at hd
    exact huL.mul_left_cancel hd.symm
  have stepM : ∀ i j : ℤ, (B lam (i, j + 1)).det = (B lam (i, j)).det := by
    intro i j
    have hd := congrArg Matrix.det (hBM lam i j)
    simp only [Matrix.det_mul, shiftM_apply, hdetM] at hd
    rw [mul_comm _ (dM lam)] at hd
    exact huM.mul_left_cancel hd.symm
  have hN : ∀ i : ℤ, (B lam (i, m)).det = (B lam (0, m)).det := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ a ih => rw [stepN, ih]
    | pred a ih =>
      have ha : (-a : ℤ) = (-a - 1) + 1 := by ring
      have hstep := stepN (-a - 1) m
      rw [← ha] at hstep
      exact hstep.symm.trans ih
  have hM : ∀ j : ℤ, (B lam (0, j)).det = (B lam (0, 0)).det := by
    intro j
    induction j using Int.induction_on with
    | zero => rfl
    | succ a ih => rw [stepM, ih]
    | pred a ih =>
      have ha : (-a : ℤ) = (-a - 1) + 1 := by ring
      have hstep := stepM 0 (-a - 1)
      rw [← ha] at hstep
      exact hstep.symm.trans ih
  exact (hN n).trans (hM m)

/-- When the Lax matrices `L` and `M` have constant determinants independent of the field that are
invertible at `lam`, any discrete Darboux matrix `B` has lattice-constant determinant
`det B(λ; n, m) = det B(λ; 0, 0)` (Section 3, line 203). -/
theorem IsDarbouxTransform.det_const {pair : DiscreteLaxPair 𝕜 α k}
    {f ftilde : ℤ × ℤ → α} {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜}
    (hB : pair.IsDarbouxTransform f ftilde B)
    {dL dM : 𝕜 → 𝕜} {lam : 𝕜} (huL : IsUnit (dL lam)) (huM : IsUnit (dM lam))
    (hdetL : ∀ (g : ℤ × ℤ → α) (n m : ℤ),
      (pair.L (g (n, m)) (g (n + 1, m)) lam).det = dL lam)
    (hdetM : ∀ (g : ℤ × ℤ → α) (n m : ℤ),
      (pair.M (g (n, m)) (g (n, m + 1)) lam).det = dM lam)
    (n m : ℤ) :
    (B lam (n, m)).det = (B lam (0, 0)).det :=
  hB.1.det_const huL huM hdetL hdetM n m

/-- Over an infinite integral domain, if `det B(λ; n, m)` is polynomial in `λ` and the constant
Lax-matrix determinants `dL(λ), dM(λ)` fail to be units at only finitely many `λ`, then
`det B(λ; n, m) = det B(λ; 0, 0)` holds for all `λ ∈ 𝕜`. -/
theorem IsDarbouxTransform.det_const_of_polynomial [IsDomain 𝕜] [Infinite 𝕜]
    {pair : DiscreteLaxPair 𝕜 α k} {f ftilde : ℤ × ℤ → α}
    {B : 𝕜 → ℤ × ℤ → Matrix (Fin k) (Fin k) 𝕜}
    (hB : pair.IsDarbouxTransform f ftilde B)
    {dL dM : 𝕜 → 𝕜}
    (hfinL : {lam : 𝕜 | ¬ IsUnit (dL lam)}.Finite)
    (hfinM : {lam : 𝕜 | ¬ IsUnit (dM lam)}.Finite)
    (hdetL : ∀ (g : ℤ × ℤ → α) (lam : 𝕜) (n m : ℤ),
      (pair.L (g (n, m)) (g (n + 1, m)) lam).det = dL lam)
    (hdetM : ∀ (g : ℤ × ℤ → α) (lam : 𝕜) (n m : ℤ),
      (pair.M (g (n, m)) (g (n, m + 1)) lam).det = dM lam)
    (n m : ℤ)
    (hpoly : ∃ P : Polynomial 𝕜, ∀ lam : 𝕜,
      (B lam (n, m)).det - (B lam (0, 0)).det = P.eval lam)
    (lam : 𝕜) :
    (B lam (n, m)).det = (B lam (0, 0)).det := by
  rcases hpoly with ⟨P, hP⟩
  rw [← sub_eq_zero, hP lam]
  have hbad : ({x : 𝕜 | ¬ IsUnit (dL x)} ∪ {x : 𝕜 | ¬ IsUnit (dM x)}).Finite :=
    hfinL.union hfinM
  have hroots : {x : 𝕜 | P.IsRoot x}.Infinite := by
    have hinf : ({x : 𝕜 | IsUnit (dL x) ∧ IsUnit (dM x)}).Infinite := by
      have hdiff := (Set.infinite_univ : (Set.univ : Set 𝕜).Infinite).sdiff hbad
      convert hdiff using 1
      ext x
      simp [not_or]
    refine hinf.mono fun x hx ↦ ?_
    change P.eval x = 0
    rw [← hP x, hB.det_const hx.1 hx.2 (fun g i j ↦ hdetL g x i j)
      (fun g i j ↦ hdetM g x i j) n m, sub_self]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hroots
  rw [hP0, Polynomial.eval_zero]

end DiscreteLaxPair

/-- Linear-in-spectral-parameter Darboux matrix ansatz Eq. (10):
`B(λ) = λ B⁽¹⁾ + B⁽⁰⁾`. -/
@[expose, nolint defsWithUnderscore]
def linearDarbouxMatrix (B₁ B₀ : Matrix (Fin k) (Fin k) 𝕜) (lam : 𝕜) :
    Matrix (Fin k) (Fin k) 𝕜 :=
  lam • B₁ + B₀

@[simp]
theorem linearDarbouxMatrix_apply (B₁ B₀ : Matrix (Fin k) (Fin k) 𝕜) (lam : 𝕜) :
    linearDarbouxMatrix B₁ B₀ lam = lam • B₁ + B₀ :=
  rfl

/-- Bianchi four-matrix permutability condition Eq. (13) (Figure 2): the composition of Darboux
matrices along the upper-right path equals that along the lower-left path,
`B₁₂(λ) B₁(λ) = B₂₁(λ) B₂(λ)`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesBianchiPermutability (B₁ B₂ B₁₂ B₂₁ : 𝕜 → Matrix (Fin k) (Fin k) 𝕜) : Prop :=
  ∀ lam : 𝕜, B₁₂ lam * B₁ lam = B₂₁ lam * B₂ lam

end DiscreteLaxDarboux

end Papers.arxiv_2109_10372
