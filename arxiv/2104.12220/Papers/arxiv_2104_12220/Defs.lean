module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mas, Dragan Vukotić, "Invertible
   and isometric weighted composition operators", arXiv:2104.12220,
   https://arxiv.org/abs/2104.12220, DOI: https://doi.org/10.1007/s00009-022-02071-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Functional Banach Spaces of Analytic Functions, Axioms (A1)--(A6), and WCOs

This module formalizes the foundational definitions and axioms for functional Banach spaces of
analytic functions on a bounded planar domain $\Omega \subset \mathbb{C}$, pointwise multipliers,
biholomorphic domain automorphisms, and bounded weighted composition operators $W_{F,\varphi}$.

## Main declarations

- `Papers.arxiv_2104_12220.IsPlanarDomain`, `Papers.arxiv_2104_12220.IsBoundedPlanarDomain`:
  open connected (and bounded) planar subsets $\Omega \subset \mathbb{C}$.
- `Papers.arxiv_2104_12220.IsAnalyticFunctionSpace`: typeclass characterizing complex Banach
  spaces $X \subset \mathcal{H}(\Omega)$ of analytic functions on $\Omega$ with pointwise linear
  operations and extensionality on $\Omega$.
- `Papers.arxiv_2104_12220.SatisfiesAxiomA1`, `Papers.arxiv_2104_12220.SatisfiesAxiomA2`,
  `Papers.arxiv_2104_12220.SatisfiesAxiomA3`, `Papers.arxiv_2104_12220.SatisfiesAxiomA4`,
  `Papers.arxiv_2104_12220.SatisfiesAxiomA5`: the five axioms **(A1)**--**(A5)** governing
  point evaluations, constants, coordinate multiplication, non-integer fractional powers of
  non-vanishing $H^\infty(\Omega)$ functions, and composition operators induced by automorphisms.
- `Papers.arxiv_2104_12220.IsDomainAutomorphism`,
  `Papers.arxiv_2104_12220.IsPointwiseMultiplier`,
  `Papers.arxiv_2104_12220.IsWeightedCompositionOp`: biholomorphic automorphisms of $\Omega$,
  the pointwise multiplier algebra $\mathcal{M}(X)$, and bounded weighted composition operators
  $W_{F,\varphi} f = F (f \circ \varphi)$ on $X$.
- `Papers.arxiv_2104_12220.HasTranslationInvariantSeminorm`: Axiom **(A6)** on a functional Banach
  space of the open unit disk $\mathbb{D}$, expressing $\|f\| = |f(0)| + p(f)$ for a
  translation-invariant seminorm $p$.

## Source correspondence

In `main.tex`:
- Section 1.1: `IsWeightedCompositionOp`.
- Section 2.1: `IsPlanarDomain`, `IsBoundedPlanarDomain`,
  `IsAnalyticFunctionSpace`, `SatisfiesAxiomA1` through `SatisfiesAxiomA5`,
  `IsDomainAutomorphism`, `IsPointwiseMultiplier`, `unitElement`, `shiftElement`,
  `monomialElement`.
- Section 3: `HasTranslationInvariantSeminorm`.
-/

public section

namespace Papers.arxiv_2104_12220

open Complex Metric Set Topology

/-! ### Planar domains and functional Banach spaces -/

/-- A subset $\Omega \subset \mathbb{C}$ is a planar domain if it is open and connected. -/
def IsPlanarDomain (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω

/-- Equivalence characterization of `IsPlanarDomain`. -/
@[simp, grind =]
lemma isPlanarDomain_iff {Ω : Set ℂ} :
    IsPlanarDomain Ω ↔ IsOpen Ω ∧ IsConnected Ω := Iff.rfl

/-- A subset $\Omega \subset \mathbb{C}$ is a bounded planar domain if it is open, connected,
and bounded. -/
def IsBoundedPlanarDomain (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω

/-- Equivalence characterization of `IsBoundedPlanarDomain`. -/
@[simp, grind =]
lemma isBoundedPlanarDomain_iff {Ω : Set ℂ} :
    IsBoundedPlanarDomain Ω ↔ IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω := Iff.rfl

/-- Every bounded planar domain is a planar domain. -/
lemma IsBoundedPlanarDomain.isPlanarDomain {Ω : Set ℂ} (hΩ : IsBoundedPlanarDomain Ω) :
    IsPlanarDomain Ω :=
  ⟨hΩ.1, hΩ.2.1⟩

/-- The open unit disk `Metric.ball (0 : ℂ) 1` is a bounded planar domain. -/
theorem isBoundedPlanarDomain_ball : IsBoundedPlanarDomain (ball (0 : ℂ) 1) :=
  ⟨isOpen_ball, ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩,
    isBounded_ball⟩

/-- A complex Banach space $X \subset \mathcal{H}(\Omega)$ of functions analytic on $\Omega$ whose
vector space operations act pointwise on $\Omega$ and whose elements are determined by their
values on $\Omega$. -/
class IsAnalyticFunctionSpace (Ω : Set ℂ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FunLike X ℂ ℂ] : Prop where
  /-- Every element of $X$ is complex-differentiable on $\Omega$. -/
  holomorphic : ∀ f : X, DifferentiableOn ℂ f Ω
  /-- Functions in $X$ agreeing pointwise on $\Omega$ are equal. -/
  ext_on : ∀ f g : X, (∀ z ∈ Ω, f z = g z) → f = g
  /-- Addition in $X$ acts pointwise on $\Omega$. -/
  add_apply_of_mem : ∀ (f g : X) {z : ℂ}, z ∈ Ω → (f + g) z = f z + g z
  /-- Scalar multiplication in $X$ acts pointwise on $\Omega$. -/
  smul_apply_of_mem : ∀ (c : ℂ) (f : X) {z : ℂ}, z ∈ Ω → (c • f) z = c * f z

section BasicSpaceAPI

variable {Ω : Set ℂ} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FunLike X ℂ ℂ]
  [IsAnalyticFunctionSpace Ω X]

/-- Pointwise evaluation of `(f + g)` on $\Omega$. -/
lemma add_apply_of_mem (f g : X) {z : ℂ} (hz : z ∈ Ω) : (f + g) z = f z + g z :=
  IsAnalyticFunctionSpace.add_apply_of_mem f g hz

/-- Pointwise evaluation of `(c • f)` on $\Omega$. -/
lemma smul_apply_of_mem (c : ℂ) (f : X) {z : ℂ} (hz : z ∈ Ω) : (c • f) z = c * f z :=
  IsAnalyticFunctionSpace.smul_apply_of_mem c f hz

/-- The zero element of $X$ vanishes pointwise on $\Omega$. -/
lemma zero_apply_of_mem {z : ℂ} (hz : z ∈ Ω) : (0 : X) z = 0 := by
  have h := smul_apply_of_mem (0 : ℂ) (0 : X) hz
  simpa using h

/-- Pointwise evaluation of `(-f)` on $\Omega$. -/
lemma neg_apply_of_mem (f : X) {z : ℂ} (hz : z ∈ Ω) : (-f) z = -f z := by
  have h := smul_apply_of_mem (-1 : ℂ) f hz
  simpa using h

/-- Pointwise evaluation of `(f - g)` on $\Omega$. -/
lemma sub_apply_of_mem (f g : X) {z : ℂ} (hz : z ∈ Ω) : (f - g) z = f z - g z := by
  rw [sub_eq_add_neg, add_apply_of_mem f (-g) hz, neg_apply_of_mem g hz, ← sub_eq_add_neg]

end BasicSpaceAPI

/-! ### Biholomorphic automorphisms, multipliers, and weighted composition operators -/

/-- A function $\varphi : \mathbb{C} \to \mathbb{C}$ is an automorphism of $\Omega$ if it is
holomorphic on $\Omega$, maps $\Omega$ bijectively onto $\Omega$, and admits a holomorphic inverse
$\psi$ on $\Omega$. -/
def IsDomainAutomorphism (Ω : Set ℂ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ Ω ∧ BijOn φ Ω Ω ∧
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω ∧ BijOn ψ Ω Ω ∧ InvOn ψ φ Ω Ω

/-- Equivalence characterization of `IsDomainAutomorphism`. -/
@[simp, grind =]
lemma isDomainAutomorphism_iff {Ω : Set ℂ} {φ : ℂ → ℂ} :
    IsDomainAutomorphism Ω φ ↔
      DifferentiableOn ℂ φ Ω ∧ BijOn φ Ω Ω ∧
        ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω ∧ BijOn ψ Ω Ω ∧ InvOn ψ φ Ω Ω := Iff.rfl

/-- Every holomorphic bijection of an open set $\Omega \subset \mathbb{C}$ onto itself has a
holomorphic inverse on $\Omega$ (`Function.invFunOn φ Ω`), hence is a domain automorphism. -/
theorem isDomainAutomorphism_of_differentiableOn_bijOn {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Ω) (hbij : BijOn φ Ω Ω) :
    IsDomainAutomorphism Ω φ := by
  refine ⟨hφ, hbij, Function.invFunOn φ Ω, ?_, ?_, hbij.invOn_invFunOn⟩
  · have hinv := hφ.invFunOn hΩ hbij.injOn
    rwa [hbij.image_eq] at hinv
  · exact hbij.symm ⟨hbij.invOn_invFunOn.2, hbij.invOn_invFunOn.1⟩

/-- The inverse of a domain automorphism of $\Omega$ is itself a domain automorphism of $\Omega$. -/
theorem IsDomainAutomorphism.symm {Ω : Set ℂ} {φ ψ : ℂ → ℂ}
    (hφ : IsDomainAutomorphism Ω φ) (hψ : DifferentiableOn ℂ ψ Ω) (hinv : InvOn ψ φ Ω Ω) :
    IsDomainAutomorphism Ω ψ := by
  refine ⟨hψ, hφ.2.1.symm ⟨hinv.2, hinv.1⟩, φ, hφ.1, hφ.2.1, ⟨hinv.2, hinv.1⟩⟩

/-- A function $u : \mathbb{C} \to \mathbb{C}$ is a pointwise multiplier of $X$
($u \in \mathcal{M}(X)$) if $u f \in X$ for every $f \in X$. -/
def IsPointwiseMultiplier (Ω : Set ℂ) (X : Type*) [FunLike X ℂ ℂ]
    (u : ℂ → ℂ) : Prop :=
  ∀ f : X, ∃ g : X, ∀ z ∈ Ω, g z = u z * f z

/-- Equivalence characterization of `IsPointwiseMultiplier`. -/
@[simp, grind =]
lemma isPointwiseMultiplier_iff {Ω : Set ℂ} {X : Type*} [FunLike X ℂ ℂ]
    {u : ℂ → ℂ} :
    IsPointwiseMultiplier Ω X u ↔ ∀ f : X, ∃ g : X, ∀ z ∈ Ω, g z = u z * f z := Iff.rfl

/-- A bounded linear operator $T : X \toL[\mathbb{C}] X$ is the weighted composition operator
$W_{F,\varphi}$ with holomorphic symbols $F$ and $\varphi : \Omega \to \Omega$ if
$(Tf)(z) = F(z) f(\varphi(z))$ for all $f \in X$ and $z \in \Omega$. -/
def IsWeightedCompositionOp (Ω : Set ℂ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
    (F φ : ℂ → ℂ) (T : X →L[ℂ] X) : Prop :=
  DifferentiableOn ℂ F Ω ∧ DifferentiableOn ℂ φ Ω ∧ MapsTo φ Ω Ω ∧
    ∀ (f : X) {z : ℂ}, z ∈ Ω → T f z = F z * f (φ z)

/-- Equivalence characterization of `IsWeightedCompositionOp`. -/
@[simp, grind =]
lemma isWeightedCompositionOp_iff {Ω : Set ℂ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X} :
    IsWeightedCompositionOp Ω X F φ T ↔
      DifferentiableOn ℂ F Ω ∧ DifferentiableOn ℂ φ Ω ∧ MapsTo φ Ω Ω ∧
        ∀ (f : X) {z : ℂ}, z ∈ Ω → T f z = F z * f (φ z) := Iff.rfl

/-! ### Axioms (A1)--(A5) and elementary consequences -/

/-- **Axiom (A1)**: Every point evaluation functional $\Lambda_z(f) = f(z)$ ($z \in \Omega$) is
continuous (bounded) on $X$. -/
def SatisfiesAxiomA1 (Ω : Set ℂ) (X : Type*)
    [NormedAddCommGroup X] [FunLike X ℂ ℂ] : Prop :=
  ∀ z ∈ Ω, Continuous fun f : X ↦ f z

/-- Equivalence characterization of `SatisfiesAxiomA1`. -/
@[simp, grind =]
lemma satisfiesAxiomA1_iff {Ω : Set ℂ} {X : Type*}
    [NormedAddCommGroup X] [FunLike X ℂ ℂ] :
    SatisfiesAxiomA1 Ω X ↔ ∀ z ∈ Ω, Continuous fun f : X ↦ f z := Iff.rfl

/-- **Axiom (A2)**: The constant function $\mathbf{1}(z) \equiv 1$ belongs to $X$. -/
def SatisfiesAxiomA2 (Ω : Set ℂ) (X : Type*) [FunLike X ℂ ℂ] : Prop :=
  ∃ one : X, ∀ z ∈ Ω, one z = 1

/-- Equivalence characterization of `SatisfiesAxiomA2`. -/
@[simp, grind =]
lemma satisfiesAxiomA2_iff {Ω : Set ℂ} {X : Type*} [FunLike X ℂ ℂ] :
    SatisfiesAxiomA2 Ω X ↔ ∃ one : X, ∀ z ∈ Ω, one z = 1 := Iff.rfl

/-- **Axiom (A3)**: Whenever $f \in X$, the shifted function $\chi f$ belongs to $X$, where
$\chi(z) \equiv z$. -/
def SatisfiesAxiomA3 (Ω : Set ℂ) (X : Type*) [FunLike X ℂ ℂ] : Prop :=
  ∀ f : X, ∃ g : X, ∀ z ∈ Ω, g z = z * f z

/-- Equivalence characterization of `SatisfiesAxiomA3`. -/
@[simp, grind =]
lemma satisfiesAxiomA3_iff {Ω : Set ℂ} {X : Type*} [FunLike X ℂ ℂ] :
    SatisfiesAxiomA3 Ω X ↔ ∀ f : X, ∃ g : X, ∀ z ∈ Ω, g z = z * f z := Iff.rfl

/-- **Axiom (A4)**: For every bounded analytic function $u \in H^\infty(\Omega)$ that does not
vanish in $\Omega$ and every $f \in X$, if $f u^n \in X$ for all $n \in \mathbb{N}$ ($1 \le n$),
then there exist a non-integer $\alpha > 0$ and a holomorphic branch $h$ of $\log u$ on $\Omega$
such that $f u^\alpha = f \exp(\alpha h) \in X$. -/
def SatisfiesAxiomA4 (Ω : Set ℂ) (X : Type*) [FunLike X ℂ ℂ] : Prop :=
  ∀ (u : ℂ → ℂ), Complex.IsBoundedHolomorphicOn Ω u → (∀ z ∈ Ω, u z ≠ 0) →
    ∀ (f : X), (∀ n : ℕ, 1 ≤ n → ∃ fn : X, ∀ z ∈ Ω, fn z = f z * u z ^ n) →
      ∃ (α : ℝ) (h : ℂ → ℂ) (g : X), 0 < α ∧ (∀ n : ℕ, α ≠ n) ∧
        DifferentiableOn ℂ h Ω ∧ (∀ z ∈ Ω, Complex.exp (h z) = u z) ∧
        (∀ z ∈ Ω, g z = f z * Complex.exp ((α : ℂ) * h z))

/-- Equivalence characterization of `SatisfiesAxiomA4`. -/
@[simp]
lemma satisfiesAxiomA4_iff {Ω : Set ℂ} {X : Type*} [FunLike X ℂ ℂ] :
    SatisfiesAxiomA4 Ω X ↔
      ∀ (u : ℂ → ℂ), Complex.IsBoundedHolomorphicOn Ω u → (∀ z ∈ Ω, u z ≠ 0) →
        ∀ (f : X), (∀ n : ℕ, 1 ≤ n → ∃ fn : X, ∀ z ∈ Ω, fn z = f z * u z ^ n) →
          ∃ (α : ℝ) (h : ℂ → ℂ) (g : X), 0 < α ∧ (∀ n : ℕ, α ≠ n) ∧
            DifferentiableOn ℂ h Ω ∧ (∀ z ∈ Ω, Complex.exp (h z) = u z) ∧
            (∀ z ∈ Ω, g z = f z * Complex.exp ((α : ℂ) * h z)) := Iff.rfl

/-- **Axiom (A5)**: Each automorphism $\varphi$ of $\Omega$ induces a bounded composition operator
$C_\varphi : X \toL[\mathbb{C}] X$. -/
def SatisfiesAxiomA5 (Ω : Set ℂ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ] : Prop :=
  ∀ φ : ℂ → ℂ, IsDomainAutomorphism Ω φ →
    ∃ Cφ : X →L[ℂ] X, ∀ (f : X) {z : ℂ}, z ∈ Ω → Cφ f z = f (φ z)

/-- Equivalence characterization of `SatisfiesAxiomA5`. -/
@[simp]
lemma satisfiesAxiomA5_iff {Ω : Set ℂ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ] :
    SatisfiesAxiomA5 Ω X ↔
      ∀ φ : ℂ → ℂ, IsDomainAutomorphism Ω φ →
        ∃ Cφ : X →L[ℂ] X, ∀ (f : X) {z : ℂ}, z ∈ Ω → Cφ f z = f (φ z) := Iff.rfl

section Monomials

variable {Ω : Set ℂ} {X : Type*} [FunLike X ℂ ℂ]

/-- Chosen constant unit element $\mathbf{1} \in X$ guaranteed by Axiom **(A2)**. -/
noncomputable def unitElement (hA2 : SatisfiesAxiomA2 Ω X) : X :=
  hA2.choose

/-- Pointwise evaluation of `unitElement` on $\Omega$. -/
@[simp, grind =]
lemma unitElement_apply_of_mem (hA2 : SatisfiesAxiomA2 Ω X) {z : ℂ} (hz : z ∈ Ω) :
    unitElement hA2 z = 1 :=
  hA2.choose_spec z hz

/-- Pointwise multiplication by the coordinate function $\chi(z) = z$ on $X$, guaranteed by
Axiom **(A3)**. -/
noncomputable def shiftElement (hA3 : SatisfiesAxiomA3 Ω X) (f : X) : X :=
  (hA3 f).choose

/-- Pointwise evaluation of `shiftElement` on $\Omega$. -/
@[simp, grind =]
lemma shiftElement_apply_of_mem (hA3 : SatisfiesAxiomA3 Ω X) (f : X) {z : ℂ} (hz : z ∈ Ω) :
    shiftElement hA3 f z = z * f z :=
  (hA3 f).choose_spec z hz

/-- The monomial $\chi^k \in X$ ($z \mapsto z^k$) constructed inductively from Axioms **(A2)**
and **(A3)**. -/
noncomputable def monomialElement (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X) :
    ℕ → X
  | 0 => unitElement hA2
  | k + 1 => shiftElement hA3 (monomialElement hA2 hA3 k)

/-- Pointwise evaluation of `monomialElement` on $\Omega$: $\chi^k(z) = z^k$. -/
@[simp, grind =]
lemma monomialElement_apply_of_mem (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X)
    (k : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    monomialElement hA2 hA3 k z = z ^ k := by
  induction k with
  | zero => simp [monomialElement, hz]
  | succ k ih =>
      simp only [monomialElement, shiftElement_apply_of_mem hA3 _ hz, ih, pow_succ, mul_comm]

end Monomials

/-! ### Axiom (A6): translation-invariant seminorm on disk spaces -/

/-- **Axiom (A6)**: On a functional Banach space $X \subset \mathcal{H}(\mathbb{D})$ containing
$\mathbf{1}$, the norm satisfies $\|f\| = |f(0)| + p(f)$ for a translation-invariant seminorm
$p : \mathrm{Seminorm}\ \mathbb{C}\ X$ ($p(f + c\mathbf{1}) = p(f)$). -/
def HasTranslationInvariantSeminorm (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
    (hA2 : SatisfiesAxiomA2 (ball (0 : ℂ) 1) X) (p : Seminorm ℂ X) : Prop :=
  (∀ f : X, ‖f‖ = ‖f 0‖ + p f) ∧
    (∀ (f : X) (c : ℂ), p (f + c • unitElement hA2) = p f)

/-- Equivalence characterization of `HasTranslationInvariantSeminorm`. -/
@[simp, grind =]
lemma hasTranslationInvariantSeminorm_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
    {hA2 : SatisfiesAxiomA2 (ball (0 : ℂ) 1) X} {p : Seminorm ℂ X} :
    HasTranslationInvariantSeminorm X hA2 p ↔
      (∀ f : X, ‖f‖ = ‖f 0‖ + p f) ∧
        (∀ (f : X) (c : ℂ), p (f + c • unitElement hA2) = p f) := Iff.rfl

end Papers.arxiv_2104_12220
