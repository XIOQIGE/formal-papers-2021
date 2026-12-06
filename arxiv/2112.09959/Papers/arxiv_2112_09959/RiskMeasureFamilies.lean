module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.MomentBallGeometry
public import Papers.arxiv_2112_09959.WassersteinEquivalence

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Law-Invariant Risk Measure Families and Stable Structural Ambiguity Sets

Formalization of Definitions 11–14 (`def:law-invariant`, `def:risk:measure`, `def:alpha`,
`def:stable`) and concrete stability instances from Section 4.1 of Nguyen, Shafiee, Filipović, and
Kuhn, *"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved under standard
Lean axioms.

## Main declarations

- `IsLawInvariantFamily`, `lawInvariantFamilyOfRealRisk`, `isLawInvariantFamily_ofRealRisk`:
  law-invariant risk measure families (`def:law-invariant`).
- `IsTranslationInvariantRisk`, `IsPosHomogeneousRisk`, `IsMonotoneRisk`, `IsConvexRisk`,
  `IsCoherentRisk`: standard properties of risk measures on `L²(Q)` (`def:risk:measure`,
  quantified over `MemLp ℓ 2 Q`).
- `expectationRiskFamily`, `isLawInvariantFamily_expectationRiskFamily`,
  `isCoherentRisk_expectationRiskFamily`, `isCoherentRisk_expectation_gaussian`: expected loss
  family `E_Q[ℓ]` as a canonical non-vacuous coherent risk measure family on `L²(Q)`.
- `standardRiskCoeff`, `intrinsicStandardRiskSet`, `intrinsicStandardRiskCoeff`:
  standard risk coefficient `α` (`def:alpha`).
- `IsStableAmbiguitySet`, `IsStableAmbiguitySet.inter`, `gaussianAmbiguitySet`,
  `isStableAmbiguitySet_M2`, `isStableAmbiguitySet_symmetricDist`,
  `isStableAmbiguitySet_gaussianAmbiguitySet`: stable structural ambiguity sets (`def:stable`;
  symmetric linear unimodal stability is proved in `UnimodalSymmStability.lean`).
- `generatedPreStructuralSet_eq_gaussianAmbiguitySet`,
  `generatedStructuralSet_eq_gaussianAmbiguitySet`,
  `wassersteinAmbiguitySet_eq_gelbrichAmbiguitySet_generatedStructural_of_gaussian`:
  structural generation and Wasserstein–Gelbrich coincidence for non-degenerate Gaussian nominal
  laws.

## Source correspondence

- Expected loss and problem statement (`arxiv.tex:271, 569, 738`): `expectationRiskFamily`,
  `isCoherentRisk_expectationRiskFamily`.
- `def:law-invariant` (`arxiv.tex:585–587`, cf. `arxiv.tex:271`): `IsLawInvariantFamily`,
  `lawInvariantFamilyOfRealRisk`, `isLawInvariantFamily_ofRealRisk`.
- `def:risk:measure` (`arxiv.tex:598–607`): `IsTranslationInvariantRisk`,
  `IsPosHomogeneousRisk`, `IsMonotoneRisk`, `IsConvexRisk`, `IsCoherentRisk`.
- `def:alpha` (`arxiv.tex:614–620`): `standardRiskCoeff`, `intrinsicStandardRiskCoeff`.
- `def:stable` (`arxiv.tex:624–630`): `IsStableAmbiguitySet`, `IsStableAmbiguitySet.inter`,
  `isStableAmbiguitySet_M2`, `isStableAmbiguitySet_symmetricDist`,
  `isStableAmbiguitySet_gaussianAmbiguitySet`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Law-Invariant Families, Risk Measure Properties, and Standard Risk Coefficient -/

section RiskMeasureFamilies

variable {n : ℕ}

/-- **Definition 11 (`def:law-invariant`)**: A family of risk measures `R` indexed by measures in
`M_set` is law-invariant if `R Q₁ ℓ₁ = R Q₂ ℓ₂` for all `Q₁, Q₂ ∈ M_set` and all Borel measurable
loss functions `ℓ₁, ℓ₂ : ℝ^n → ℝ` having identical pushforward distribution (`Q₁.map ℓ₁ =
Q₂.map ℓ₂`). -/
@[expose]
def IsLawInvariantFamily (M_set : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  ∀ Q₁ ∈ M_set, ∀ Q₂ ∈ M_set, ∀ (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ),
    Measurable ℓ₁ → Measurable ℓ₂ → Q₁.map ℓ₁ = Q₂.map ℓ₂ → R Q₁ ℓ₁ = R Q₂ ℓ₂

/-- Definitional expansion of `IsLawInvariantFamily`. -/
lemma isLawInvariantFamily_def (M_set : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    IsLawInvariantFamily M_set R =
      (∀ Q₁ ∈ M_set, ∀ Q₂ ∈ M_set, ∀ (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ),
        Measurable ℓ₁ → Measurable ℓ₂ → Q₁.map ℓ₁ = Q₂.map ℓ₂ → R Q₁ ℓ₁ = R Q₂ ℓ₂) :=
  rfl

/-- Characterization of `IsLawInvariantFamily`. -/
@[grind =]
lemma isLawInvariantFamily_iff {M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} :
    IsLawInvariantFamily M_set R ↔
      ∀ Q₁ ∈ M_set, ∀ Q₂ ∈ M_set, ∀ (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ),
        Measurable ℓ₁ → Measurable ℓ₂ → Q₁.map ℓ₁ = Q₂.map ℓ₂ → R Q₁ ℓ₁ = R Q₂ ℓ₂ :=
  Iff.rfl

/-- Law-invariance is monotone under shrinking the index set of distributions. -/
theorem IsLawInvariantFamily.mono {M₁ M₂ : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hsub : M₁ ⊆ M₂) (hR : IsLawInvariantFamily M₂ R) :
    IsLawInvariantFamily M₁ R :=
  fun Q₁ h₁ Q₂ h₂ ℓ₁ ℓ₂ hm₁ hm₂ hmap ↦ hR Q₁ (hsub h₁) Q₂ (hsub h₂) ℓ₁ ℓ₂ hm₁ hm₂ hmap

/-- Canonical risk measure family induced on `ℝ^n` by a one-dimensional distribution functional
`r : Measure ℝ → ℝ` applied to the pushforward law `Q.map ℓ`. -/
@[expose]
def lawInvariantFamilyOfRealRisk (r : Measure ℝ → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  fun Q ℓ ↦ r (Q.map ℓ)

/-- Definitional expansion of `lawInvariantFamilyOfRealRisk`. -/
lemma lawInvariantFamilyOfRealRisk_def (r : Measure ℝ → ℝ) :
    (lawInvariantFamilyOfRealRisk r :
      Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) =
      fun Q ℓ ↦ r (Q.map ℓ) :=
  rfl

/-- Pointwise evaluation of `lawInvariantFamilyOfRealRisk`. -/
@[grind =]
lemma lawInvariantFamilyOfRealRisk_apply (r : Measure ℝ → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    lawInvariantFamilyOfRealRisk r Q ℓ = r (Q.map ℓ) :=
  rfl

/-- Every functional `r : Measure ℝ → ℝ` on one-dimensional pushforward laws induces a
law-invariant family of risk measures on any set of distributions `M_set`. -/
theorem isLawInvariantFamily_ofRealRisk (M_set : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (r : Measure ℝ → ℝ) :
    IsLawInvariantFamily M_set (lawInvariantFamilyOfRealRisk r) := by
  intro _ _ _ _ _ _ _ _ hmap
  simp only [lawInvariantFamilyOfRealRisk_apply, hmap]

/-- **Definition 12 (`def:risk:measure`), translation invariance**: `Rq (ℓ + c) = Rq ℓ + c` for
every square-integrable loss function `ℓ ∈ L²(Q)` (`MemLp ℓ 2 Q`) and scalar `c ∈ ℝ`. -/
@[expose]
def IsTranslationInvariantRisk (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  ∀ (ℓ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ 2 Q → ∀ c : ℝ,
    Rq (fun x ↦ ℓ x + c) = Rq ℓ + c

/-- Definitional expansion of `IsTranslationInvariantRisk`. -/
lemma isTranslationInvariantRisk_def (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    IsTranslationInvariantRisk Q Rq =
      (∀ (ℓ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ 2 Q → ∀ c : ℝ,
        Rq (fun x ↦ ℓ x + c) = Rq ℓ + c) :=
  rfl

/-- Characterization of `IsTranslationInvariantRisk`. -/
@[grind =]
lemma isTranslationInvariantRisk_iff {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} :
    IsTranslationInvariantRisk Q Rq ↔
      ∀ (ℓ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ 2 Q → ∀ c : ℝ,
        Rq (fun x ↦ ℓ x + c) = Rq ℓ + c :=
  Iff.rfl

/-- Translation invariance applied to an `L²(Q)` loss function and constant shift `c`. -/
lemma IsTranslationInvariantRisk.add_const {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (h : IsTranslationInvariantRisk Q Rq)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : MemLp ℓ 2 Q) (c : ℝ) :
    Rq (fun x ↦ ℓ x + c) = Rq ℓ + c :=
  h ℓ hℓ c

/-- **Definition 12 (`def:risk:measure`), positive homogeneity**: `Rq (c * ℓ) = c * Rq ℓ` for
every square-integrable loss function `ℓ ∈ L²(Q)` (`MemLp ℓ 2 Q`) and non-negative scalar
`c ≥ 0`. -/
@[expose]
def IsPosHomogeneousRisk (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  ∀ (ℓ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ 2 Q → ∀ c : ℝ, 0 ≤ c →
    Rq (fun x ↦ c * ℓ x) = c * Rq ℓ

/-- Definitional expansion of `IsPosHomogeneousRisk`. -/
lemma isPosHomogeneousRisk_def (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    IsPosHomogeneousRisk Q Rq =
      (∀ (ℓ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ 2 Q → ∀ c : ℝ, 0 ≤ c →
        Rq (fun x ↦ c * ℓ x) = c * Rq ℓ) :=
  rfl

/-- Characterization of `IsPosHomogeneousRisk`. -/
@[grind =]
lemma isPosHomogeneousRisk_iff {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} :
    IsPosHomogeneousRisk Q Rq ↔
      ∀ (ℓ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ 2 Q → ∀ c : ℝ, 0 ≤ c →
        Rq (fun x ↦ c * ℓ x) = c * Rq ℓ :=
  Iff.rfl

/-- Positive homogeneity applied to an `L²(Q)` loss function and scalar `c ≥ 0`. -/
lemma IsPosHomogeneousRisk.const_mul {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (h : IsPosHomogeneousRisk Q Rq)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : MemLp ℓ 2 Q) {c : ℝ} (hc : 0 ≤ c) :
    Rq (fun x ↦ c * ℓ x) = c * Rq ℓ :=
  h ℓ hℓ c hc

/-- Every positively homogeneous risk functional on a finite measure maps the zero loss function
to `0`. -/
theorem IsPosHomogeneousRisk.map_zero {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure Q]
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (h : IsPosHomogeneousRisk Q Rq) :
    Rq (fun _ ↦ 0) = 0 := by
  have h0 := h (fun _ ↦ 0) (memLp_const (0 : ℝ)) 0 le_rfl
  have hfn : (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ) * 0) = fun _ ↦ 0 :=
    funext fun _ ↦ zero_mul 0
  rwa [hfn, zero_mul] at h0

/-- **Definition 12 (`def:risk:measure`), monotonicity**: `Rq ℓ₁ ≤ Rq ℓ₂` whenever `ℓ₁ ≤ ℓ₂`
`Q`-almost everywhere for square-integrable `ℓ₁, ℓ₂ ∈ L²(Q)` (`MemLp ℓᵢ 2 Q`). -/
@[expose]
def IsMonotoneRisk (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  ∀ (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ₁ 2 Q → MemLp ℓ₂ 2 Q →
    (ℓ₁ ≤ᵐ[Q] ℓ₂) → Rq ℓ₁ ≤ Rq ℓ₂

/-- Definitional expansion of `IsMonotoneRisk`. -/
lemma isMonotoneRisk_def (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    IsMonotoneRisk Q Rq =
      (∀ (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ₁ 2 Q → MemLp ℓ₂ 2 Q →
        (ℓ₁ ≤ᵐ[Q] ℓ₂) → Rq ℓ₁ ≤ Rq ℓ₂) :=
  rfl

/-- Characterization of `IsMonotoneRisk`. -/
@[grind =]
lemma isMonotoneRisk_iff {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} :
    IsMonotoneRisk Q Rq ↔
      ∀ (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ₁ 2 Q → MemLp ℓ₂ 2 Q →
        (ℓ₁ ≤ᵐ[Q] ℓ₂) → Rq ℓ₁ ≤ Rq ℓ₂ :=
  Iff.rfl

/-- Monotonicity applied to two `L²(Q)` loss functions with `ℓ₁ ≤ᵐ[Q] ℓ₂`. -/
lemma IsMonotoneRisk.mono {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (h : IsMonotoneRisk Q Rq)
    {ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : MemLp ℓ₁ 2 Q) (h₂ : MemLp ℓ₂ 2 Q)
    (hle : ℓ₁ ≤ᵐ[Q] ℓ₂) :
    Rq ℓ₁ ≤ Rq ℓ₂ :=
  h ℓ₁ ℓ₂ h₁ h₂ hle

/-- **Definition 12 (`def:risk:measure`), convexity**: `Rq (t ℓ₁ + (1 - t) ℓ₂) ≤
t Rq ℓ₁ + (1 - t) Rq ℓ₂` for square-integrable `ℓ₁, ℓ₂ ∈ L²(Q)` (`MemLp ℓᵢ 2 Q`) and
`t ∈ [0, 1]`. -/
@[expose]
def IsConvexRisk (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  ∀ (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ₁ 2 Q → MemLp ℓ₂ 2 Q →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Rq (fun x ↦ t * ℓ₁ x + (1 - t) * ℓ₂ x) ≤ t * Rq ℓ₁ + (1 - t) * Rq ℓ₂

/-- Definitional expansion of `IsConvexRisk`. -/
lemma isConvexRisk_def (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    IsConvexRisk Q Rq =
      (∀ (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ₁ 2 Q → MemLp ℓ₂ 2 Q →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Rq (fun x ↦ t * ℓ₁ x + (1 - t) * ℓ₂ x) ≤ t * Rq ℓ₁ + (1 - t) * Rq ℓ₂) :=
  rfl

/-- Characterization of `IsConvexRisk`. -/
@[grind =]
lemma isConvexRisk_iff {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} :
    IsConvexRisk Q Rq ↔
      ∀ (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ), MemLp ℓ₁ 2 Q → MemLp ℓ₂ 2 Q →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Rq (fun x ↦ t * ℓ₁ x + (1 - t) * ℓ₂ x) ≤ t * Rq ℓ₁ + (1 - t) * Rq ℓ₂ :=
  Iff.rfl

/-- Convexity applied to two `L²(Q)` loss functions and weight `t ∈ [0, 1]`. -/
lemma IsConvexRisk.convex_comb {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (h : IsConvexRisk Q Rq)
    {ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : MemLp ℓ₁ 2 Q) (h₂ : MemLp ℓ₂ 2 Q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Rq (fun x ↦ t * ℓ₁ x + (1 - t) * ℓ₂ x) ≤ t * Rq ℓ₁ + (1 - t) * Rq ℓ₂ :=
  h ℓ₁ ℓ₂ h₁ h₂ t ht

/-- **Definition 12 (`def:risk:measure`), coherence**: a risk measure on `L²(Q)` is coherent if it
is translation-invariant, positively homogeneous, `Q`-monotone, and convex. -/
@[expose]
def IsCoherentRisk (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  IsTranslationInvariantRisk Q Rq ∧ IsPosHomogeneousRisk Q Rq ∧
    IsMonotoneRisk Q Rq ∧ IsConvexRisk Q Rq

/-- Definitional expansion of `IsCoherentRisk`. -/
lemma isCoherentRisk_def (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    IsCoherentRisk Q Rq =
      (IsTranslationInvariantRisk Q Rq ∧ IsPosHomogeneousRisk Q Rq ∧
        IsMonotoneRisk Q Rq ∧ IsConvexRisk Q Rq) :=
  rfl

/-- Characterization of `IsCoherentRisk`. -/
@[grind =]
lemma isCoherentRisk_iff {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} :
    IsCoherentRisk Q Rq ↔
      IsTranslationInvariantRisk Q Rq ∧ IsPosHomogeneousRisk Q Rq ∧
        IsMonotoneRisk Q Rq ∧ IsConvexRisk Q Rq :=
  Iff.rfl

/-- A coherent risk measure is translation-invariant on `L²(Q)`. -/
lemma IsCoherentRisk.isTranslationInvariantRisk {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (h : IsCoherentRisk Q Rq) :
    IsTranslationInvariantRisk Q Rq :=
  h.1

/-- A coherent risk measure is positively homogeneous on `L²(Q)`. -/
lemma IsCoherentRisk.isPosHomogeneousRisk {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (h : IsCoherentRisk Q Rq) :
    IsPosHomogeneousRisk Q Rq :=
  h.2.1

/-- A coherent risk measure is `Q`-monotone on `L²(Q)`. -/
lemma IsCoherentRisk.isMonotoneRisk {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (h : IsCoherentRisk Q Rq) :
    IsMonotoneRisk Q Rq :=
  h.2.2.1

/-- A coherent risk measure is convex on `L²(Q)`. -/
lemma IsCoherentRisk.isConvexRisk {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Rq : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (h : IsCoherentRisk Q Rq) :
    IsConvexRisk Q Rq :=
  h.2.2.2

/-- Expected-loss risk measure family `R_Q(ℓ) = E_Q[ℓ] = ∫ x, ℓ x ∂Q`. -/
@[expose]
def expectationRiskFamily :
    Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  fun Q ℓ ↦ ∫ x, ℓ x ∂Q

/-- Pointwise evaluation of `expectationRiskFamily`. -/
@[grind =]
lemma expectationRiskFamily_apply (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    expectationRiskFamily Q ℓ = ∫ x, ℓ x ∂Q :=
  rfl

/-- Expected loss `expectationRiskFamily` forms a law-invariant family of risk measures on any
set of distributions `M_set`. -/
theorem isLawInvariantFamily_expectationRiskFamily
    (M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLawInvariantFamily M_set expectationRiskFamily := by
  intro Q₁ _ Q₂ _ ℓ₁ ℓ₂ hm₁ hm₂ hmap
  simp only [expectationRiskFamily_apply]
  have h₁ : ∫ x, ℓ₁ x ∂Q₁ = ∫ y, y ∂(Q₁.map ℓ₁) :=
    (integral_map hm₁.aemeasurable continuous_id.aestronglyMeasurable).symm
  have h₂ : ∫ x, ℓ₂ x ∂Q₂ = ∫ y, y ∂(Q₂.map ℓ₂) :=
    (integral_map hm₂.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [h₁, h₂, hmap]

/-- Expected loss is translation-invariant on `L²(Q)` for every probability measure `Q`. -/
theorem isTranslationInvariantRisk_expectationRiskFamily
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsTranslationInvariantRisk Q (expectationRiskFamily Q) := by
  intro ℓ hℓ c
  simp only [expectationRiskFamily_apply]
  rw [integral_add (hℓ.integrable one_le_two) (integrable_const c), integral_const,
    smul_eq_mul, probReal_univ, one_mul]

/-- Expected loss is positively homogeneous on `L²(Q)` for every measure `Q` (in particular every
probability measure). -/
theorem isPosHomogeneousRisk_expectationRiskFamily
    (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    IsPosHomogeneousRisk Q (expectationRiskFamily Q) := by
  intro ℓ _ c _
  simp only [expectationRiskFamily_apply]
  exact integral_const_mul c ℓ

/-- Expected loss is `Q`-monotone on `L²(Q)` for every probability measure `Q`. -/
theorem isMonotoneRisk_expectationRiskFamily
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsMonotoneRisk Q (expectationRiskFamily Q) := by
  intro ℓ₁ ℓ₂ h₁ h₂ hle
  simp only [expectationRiskFamily_apply]
  exact integral_mono_ae (h₁.integrable one_le_two) (h₂.integrable one_le_two) hle

/-- Expected loss is convex on `L²(Q)` for every probability measure `Q`. -/
theorem isConvexRisk_expectationRiskFamily
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsConvexRisk Q (expectationRiskFamily Q) := by
  intro ℓ₁ ℓ₂ h₁ h₂ t _
  simp only [expectationRiskFamily_apply]
  have h₁' : Integrable (fun x ↦ t * ℓ₁ x) Q := (h₁.integrable one_le_two).const_mul t
  have h₂' : Integrable (fun x ↦ (1 - t) * ℓ₂ x) Q := (h₂.integrable one_le_two).const_mul (1 - t)
  exact le_of_eq (by rw [integral_add h₁' h₂', integral_const_mul, integral_const_mul])

/-- Expected loss is a coherent risk measure on `L²(Q)` for every probability measure `Q`. -/
theorem isCoherentRisk_expectationRiskFamily
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsCoherentRisk Q (expectationRiskFamily Q) :=
  ⟨isTranslationInvariantRisk_expectationRiskFamily Q,
    isPosHomogeneousRisk_expectationRiskFamily Q,
    isMonotoneRisk_expectationRiskFamily Q,
    isConvexRisk_expectationRiskFamily Q⟩

/-- **Definition 13 (`def:alpha`) — Standard risk coefficient** `α(μ, S₀, w)` of a family `R`
over the structured Chebyshev ambiguity set `structuredChebyshevSet S μ S₀`. -/
@[expose]
def standardRiskCoeff (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ - μ⟫ / Real.sqrt ⟪w, S₀.toEuclideanLin w⟫)) ''
    structuredChebyshevSet S μ S₀)

/-- Definitional expansion of `standardRiskCoeff`. -/
lemma standardRiskCoeff_def (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    standardRiskCoeff S R μ S₀ w =
      sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ - μ⟫ / Real.sqrt ⟪w, S₀.toEuclideanLin w⟫)) ''
        structuredChebyshevSet S μ S₀) :=
  rfl

/-- The intrinsic standardized projection risk set
`{ R Q (x ↦ ⟪v, x⟫) | Q ∈ S, E_Q[⟪v, x⟫] = 0, E_Q[⟪v, x⟫²] = 1 }` corresponding to `F(0, 1)` in
the proof of Proposition 4. -/
@[expose]
def intrinsicStandardRiskSet (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Set ℝ :=
  {val : ℝ | ∃ (Q : Measure (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
    Q ∈ S ∧ ∫ x, ⟪v, x⟫ ∂Q = 0 ∧ ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1 ∧ val = R Q (fun x ↦ ⟪v, x⟫)}

/-- Definitional expansion of `intrinsicStandardRiskSet`. -/
lemma intrinsicStandardRiskSet_def (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    intrinsicStandardRiskSet S R =
      {val : ℝ | ∃ (Q : Measure (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
        Q ∈ S ∧ ∫ x, ⟪v, x⟫ ∂Q = 0 ∧ ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1 ∧
          val = R Q (fun x ↦ ⟪v, x⟫)} :=
  rfl

/-- Membership characterization for `intrinsicStandardRiskSet`. -/
@[grind =]
lemma mem_intrinsicStandardRiskSet_iff {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} {val : ℝ} :
    val ∈ intrinsicStandardRiskSet S R ↔
      ∃ (Q : Measure (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
        Q ∈ S ∧ ∫ x, ⟪v, x⟫ ∂Q = 0 ∧ ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1 ∧
          val = R Q (fun x ↦ ⟪v, x⟫) :=
  Iff.rfl

/-- Characterization of `intrinsicStandardRiskSet` for risk families induced by a 1D law
functional `r : Measure ℝ → ℝ`. -/
theorem intrinsicStandardRiskSet_ofRealRisk
    (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) (r : Measure ℝ → ℝ) :
    intrinsicStandardRiskSet S (lawInvariantFamilyOfRealRisk r) =
      {val : ℝ | ∃ (Q : Measure (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
        Q ∈ S ∧ ∫ x, ⟪v, x⟫ ∂Q = 0 ∧ ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1 ∧
          val = r (Q.map (fun x ↦ ⟪v, x⟫))} :=
  rfl

/-- Intrinsic `(μ, S₀, w)`-independent standard risk coefficient `sup_{F ∈ F(0, 1)} ρ(F)`. -/
@[expose]
def intrinsicStandardRiskCoeff (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : ℝ :=
  sSup (intrinsicStandardRiskSet S R)

/-- Definitional expansion of `intrinsicStandardRiskCoeff`. -/
lemma intrinsicStandardRiskCoeff_def (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    intrinsicStandardRiskCoeff S R = sSup (intrinsicStandardRiskSet S R) :=
  rfl

end RiskMeasureFamilies

/-! ### 2. Stable Structural Ambiguity Sets and Concrete Instances (`def:stable`) -/

section StableAmbiguitySets

variable {n : ℕ}

/-- **Definition 14 (`def:stable`)**: A structural ambiguity set `S ⊆ M2 n` is stable if it is
closed under arbitrary (not necessarily positive semidefinite) affine pushforwards
`x ↦ A x + b` (`A ∈ ℝ^{n × n}`, `b ∈ ℝ^n`) and under Borel convolution of independent random
vectors `(Q₁.prod Q₂).map (fun p ↦ p.1 + p.2)`. -/
@[expose]
def IsStableAmbiguitySet (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  IsStructuralAmbiguitySet S ∧
    (∀ Q ∈ S, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
      Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S) ∧
    (∀ Q₁ ∈ S, ∀ Q₂ ∈ S, (Q₁.prod Q₂).map (fun p ↦ p.1 + p.2) ∈ S)

/-- Definitional expansion of `IsStableAmbiguitySet`. -/
lemma isStableAmbiguitySet_def (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsStableAmbiguitySet S =
      (IsStructuralAmbiguitySet S ∧
        (∀ Q ∈ S, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
          Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S) ∧
        (∀ Q₁ ∈ S, ∀ Q₂ ∈ S, (Q₁.prod Q₂).map (fun p ↦ p.1 + p.2) ∈ S)) :=
  rfl

/-- Characterization of `IsStableAmbiguitySet`. -/
@[grind =]
lemma isStableAmbiguitySet_iff {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} :
    IsStableAmbiguitySet S ↔
      IsStructuralAmbiguitySet S ∧
        (∀ Q ∈ S, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
          Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S) ∧
        (∀ Q₁ ∈ S, ∀ Q₂ ∈ S, (Q₁.prod Q₂).map (fun p ↦ p.1 + p.2) ∈ S) :=
  Iff.rfl

/-- Every stable ambiguity set is a structural ambiguity set. -/
lemma IsStableAmbiguitySet.isStructuralAmbiguitySet
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S) :
    IsStructuralAmbiguitySet S :=
  hS.1

/-- Every stable ambiguity set is contained in `M2 n`. -/
lemma IsStableAmbiguitySet.subset_M2 {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hS : IsStableAmbiguitySet S) : S ⊆ M2 n :=
  hS.1.subset_M2

/-- Closure of a stable ambiguity set under arbitrary affine pushforwards. -/
lemma IsStableAmbiguitySet.map_affine {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hS : IsStableAmbiguitySet S) {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ S)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S :=
  hS.2.1 Q hQ A b

/-- Closure of a stable ambiguity set under convolution. -/
lemma IsStableAmbiguitySet.conv_mem {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hS : IsStableAmbiguitySet S) {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ₁ : Q₁ ∈ S) (hQ₂ : Q₂ ∈ S) :
    (Q₁.prod Q₂).map (fun p ↦ p.1 + p.2) ∈ S :=
  hS.2.2 Q₁ hQ₁ Q₂ hQ₂

/-- Builder for `IsStableAmbiguitySet` from `S ⊆ M2 n`, arbitrary affine closure, and convolution
closure. -/
theorem IsStableAmbiguitySet.of_subset_M2 {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hsub : S ⊆ M2 n)
    (haff : ∀ Q ∈ S, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
      Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S)
    (hconv : ∀ Q₁ ∈ S, ∀ Q₂ ∈ S, (Q₁.prod Q₂).map (fun p ↦ p.1 + p.2) ∈ S) :
    IsStableAmbiguitySet S :=
  ⟨⟨hsub, fun Q hQ A b _ ↦ haff Q hQ A b⟩, haff, hconv⟩

/-- The intersection of two stable structural ambiguity sets is stable. -/
theorem IsStableAmbiguitySet.inter
    {S₁ S₂ : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (h₁ : IsStableAmbiguitySet S₁) (h₂ : IsStableAmbiguitySet S₂) :
    IsStableAmbiguitySet (S₁ ∩ S₂) :=
  IsStableAmbiguitySet.of_subset_M2
    (Set.inter_subset_left.trans h₁.subset_M2)
    (fun _ ⟨hQ₁, hQ₂⟩ A b ↦ ⟨h₁.map_affine hQ₁ A b, h₂.map_affine hQ₂ A b⟩)
    (fun _ ⟨hQ₁₁, hQ₁₂⟩ _ ⟨hQ₂₁, hQ₂₂⟩ ↦ ⟨h₁.conv_mem hQ₁₁ hQ₂₁, h₂.conv_mem hQ₁₂ hQ₂₂⟩)

/-- Closure of a stable ambiguity set under affine combinations `A₁ ξ₁ + A₂ ξ₂ + b` of
independent random vectors. -/
theorem IsStableAmbiguitySet.map_linear_comb {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hS : IsStableAmbiguitySet S) {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ₁ : Q₁ ∈ S) (hQ₂ : Q₂ ∈ S) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    (Q₁.prod Q₂).map (fun p ↦ A₁.toEuclideanLin p.1 + A₂.toEuclideanLin p.2 + b) ∈ S := by
  have _ : IsProbabilityMeasure Q₂ := (hS.subset_M2 hQ₂).1
  let f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ A₁.toEuclideanLin x + b
  let f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ A₂.toEuclideanLin y + 0
  have hf₁ : Measurable f₁ := (by fun_prop : Continuous f₁).measurable
  have hf₂ : Measurable f₂ := (by fun_prop : Continuous f₂).measurable
  have hmem := hS.conv_mem (hS.map_affine hQ₁ A₁ b) (hS.map_affine hQ₂ A₂ 0)
  rw [Measure.map_prod_map Q₁ Q₂ hf₁ hf₂,
    Measure.map_map (by fun_prop) (hf₁.prodMap hf₂)] at hmem
  have hfn : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) ∘
      Prod.map f₁ f₂) = fun p ↦ A₁.toEuclideanLin p.1 + A₂.toEuclideanLin p.2 + b := by
    ext p i
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, f₁, f₂, add_zero, PiLp.add_apply]
    ring
  rwa [hfn] at hmem

lemma isProb_map_meas_of_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩

lemma conv_mem_M2_of_mem_M2 {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : Q₁ ∈ M2 n) (h₂ : Q₂ ∈ M2 n) :
    (Q₁.prod Q₂).map (fun p ↦ p.1 + p.2) ∈ M2 n := by
  have _ : IsProbabilityMeasure Q₁ := h₁.1
  have _ : IsProbabilityMeasure Q₂ := h₂.1
  have hadd : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.1 + p.2) := (by fun_prop : Continuous _).measurable
  refine ⟨isProb_map_meas_of_prob hadd, ?_⟩
  rw [memLp_map_measure_iff aestronglyMeasurable_id hadd.aemeasurable]
  exact (h₁.2.comp_measurePreserving (MeasureTheory.measurePreserving_fst (μ := Q₁) (ν := Q₂))).add
    (h₂.2.comp_measurePreserving (MeasureTheory.measurePreserving_snd (μ := Q₁) (ν := Q₂)))

/-- The full second-moment space `M2 n` is a stable structural ambiguity set. -/
theorem isStableAmbiguitySet_M2 (n : ℕ) : IsStableAmbiguitySet (M2 n) :=
  IsStableAmbiguitySet.of_subset_M2 Subset.rfl
    (fun _ hQ A b ↦ affine_map_mem_M2 hQ A b)
    (fun _ h₁ _ h₂ ↦ conv_mem_M2_of_mem_M2 h₁ h₂)

/-- The set of symmetric distributions in `M2 n` is a stable structural ambiguity set. -/
theorem isStableAmbiguitySet_symmetricDist (n : ℕ) :
    IsStableAmbiguitySet {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q} := by
  refine ⟨isStructuralAmbiguitySet_symmetricDist n, fun Q ⟨hQ, μ, hsym⟩ A b ↦ ?_,
    fun Q₁ ⟨hQ₁, μ₁, hsym₁⟩ Q₂ ⟨hQ₂, μ₂, hsym₂⟩ ↦ ?_⟩
  · refine ⟨affine_map_mem_M2 hQ A b, A.toEuclideanLin μ + b, ?_⟩
    have h1 : (fun y : EuclideanSpace ℝ (Fin n) ↦ y - (A.toEuclideanLin μ + b)) ∘
        (fun x ↦ A.toEuclideanLin x + b) = A.toEuclideanLin ∘ (fun x ↦ x - μ) := by
      ext x i; simp only [Function.comp_apply, PiLp.sub_apply, PiLp.add_apply, map_sub]; ring
    have h2 : (fun y : EuclideanSpace ℝ (Fin n) ↦ (A.toEuclideanLin μ + b) - y) ∘
        (fun x ↦ A.toEuclideanLin x + b) = A.toEuclideanLin ∘ (fun x ↦ μ - x) := by
      ext x i; simp only [Function.comp_apply, PiLp.sub_apply, PiLp.add_apply, map_sub]; ring
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      h1, h2, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hsym]
  · have _ : IsProbabilityMeasure Q₁ := hQ₁.1
    have _ : IsProbabilityMeasure Q₂ := hQ₂.1
    have _ : IsProbabilityMeasure (Q₂.map (fun y ↦ y - μ₂)) :=
      isProb_map_meas_of_prob (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
        y - μ₂).measurable
    have _ : IsProbabilityMeasure (Q₂.map (fun y ↦ μ₂ - y)) :=
      isProb_map_meas_of_prob (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
        μ₂ - y).measurable
    refine ⟨conv_mem_M2_of_mem_M2 hQ₁ hQ₂, μ₁ + μ₂, ?_⟩
    have hadd : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        p.1 + p.2) := (by fun_prop : Continuous _).measurable
    have hL : (((Q₁.prod Q₂).map (fun p ↦ p.1 + p.2)).map (fun z ↦ z - (μ₁ + μ₂))) =
        ((Q₁.map (fun x ↦ x - μ₁)).prod (Q₂.map (fun y ↦ y - μ₂))).map (fun p ↦ p.1 + p.2) := by
      rw [Measure.map_prod_map Q₁ Q₂ (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) hadd,
        Measure.map_map hadd ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
          x - μ₁).prodMap (by fun_prop))]
      congr 1; ext p i
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, PiLp.add_apply, PiLp.sub_apply]
      ring
    have hR : (((Q₁.prod Q₂).map (fun p ↦ p.1 + p.2)).map (fun z ↦ (μ₁ + μ₂) - z)) =
        ((Q₁.map (fun x ↦ μ₁ - x)).prod (Q₂.map (fun y ↦ μ₂ - y))).map (fun p ↦ p.1 + p.2) := by
      rw [Measure.map_prod_map Q₁ Q₂ (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) hadd,
        Measure.map_map hadd ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
          μ₁ - x).prodMap (by fun_prop))]
      congr 1; ext p i
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, PiLp.add_apply, PiLp.sub_apply]
      ring
    rw [hL, hsym₁, hsym₂, ← hR]

/-- The ambiguity set of all multivariate Gaussian distributions `N(μ, S₀)` (`S₀ ∈ S_+^n`) on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def gaussianAmbiguitySet (n : ℕ) : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {Q | ∃ (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ),
    S₀.PosSemidef ∧ Q = multivariateGaussian μ S₀}

/-- Definitional expansion of `gaussianAmbiguitySet`. -/
lemma gaussianAmbiguitySet_def (n : ℕ) :
    gaussianAmbiguitySet n =
      {Q | ∃ (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ),
        S₀.PosSemidef ∧ Q = multivariateGaussian μ S₀} :=
  rfl

/-- Membership characterization for `gaussianAmbiguitySet`. -/
@[grind =]
lemma mem_gaussianAmbiguitySet_iff {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    Q ∈ gaussianAmbiguitySet n ↔
      ∃ (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ),
        S₀.PosSemidef ∧ Q = multivariateGaussian μ S₀ :=
  Iff.rfl

lemma memLp_coord_of_mem_M2 {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : MemLp id 2 Q)
    (i : Fin n) : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) 2 Q := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    hQ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

lemma integral_inner_eq_of_mem_M2 {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪v, x⟫ ∂Q = ⟪v, ∫ x, x ∂Q⟫ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ v
  simpa only [L, innerSL_apply_apply, id_eq] using
    L.integral_comp_comm (integrable_id_of_mem_M2 hQ)

lemma integral_inner_sub_sq_eq_of_mem_M2 {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪v, x - ∫ y, y ∂Q⟫ ^ 2 ∂Q = ⟪v, (TauCeti.covMatrix Q).toEuclideanLin v⟫ := by
  have _ : IsProbabilityMeasure Q := hQ.1
  set m : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂Q
  have hmean : ∀ i : Fin n, ∫ x, x i ∂Q = m i := fun i ↦
    (eval_integral_piLp (q := 2) (fun j ↦ (memLp_coord_of_mem_M2 hQ.2 j).integrable one_le_two)
      i).symm
  have hexp : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪v, x - m⟫ ^ 2 = ∑ i, ∑ j, (v i * v j) * ((x i - m i) * (x j - m j)) := fun x ↦ by
    have h1 : ⟪v, x - m⟫ = ∑ i, v i * (x i - m i) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, mul_comm]
    rw [h1, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  have hint : ∀ i j : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (v i * v j) * ((x i - m i) * (x j - m j))) Q := fun i j ↦
    (((memLp_coord_of_mem_M2 hQ.2 i).sub (memLp_const _)).integrable_mul
      ((memLp_coord_of_mem_M2 hQ.2 j).sub (memLp_const _))).const_mul (v i * v j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← hmean i, ← hmean j, ← covariance, ← TauCeti.covMatrix_apply]; ring

private lemma variance_inner_eq {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (v : EuclideanSpace ℝ (Fin n)) :
    Var[fun x ↦ ⟪v, x⟫; Q] = v.ofLp ⬝ᵥ ((TauCeti.covMatrix Q) *ᵥ v.ofLp) := by
  have _ : IsProbabilityMeasure Q := hQ.1
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫) 2 Q :=
    (innerSL ℝ v).comp_memLp' hQ.2
  rw [variance_eq_integral hmem.aemeasurable, integral_inner_eq_of_mem_M2 hQ v]
  have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ (⟪v, x⟫ - ⟪v, ∫ y, y ∂Q⟫) ^ 2) =
      fun x ↦ ⟪v, x - ∫ y, y ∂Q⟫ ^ 2 := by ext x; rw [inner_sub_right]
  rw [hfn, integral_inner_sub_sq_eq_of_mem_M2 hQ v]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, mul_comm]

/-- A Borel measure `Q` on `EuclideanSpace ℝ (Fin n)` belongs to `gaussianAmbiguitySet n` if and
only if it satisfies `ProbabilityTheory.IsGaussian Q`. -/
theorem mem_gaussianAmbiguitySet_iff_isGaussian {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    Q ∈ gaussianAmbiguitySet n ↔ IsGaussian Q := by
  constructor
  · rintro ⟨μ, S₀, _, rfl⟩; infer_instance
  · intro hG
    have hQM2 : Q ∈ M2 n := ⟨IsGaussian.toIsProbabilityMeasure Q, IsGaussian.memLp_two_id⟩
    have _ : IsProbabilityMeasure Q := hQM2.1
    let μ := ∫ x, x ∂Q
    let S₀ := TauCeti.covMatrix Q
    have hS₀ : S₀.PosSemidef := posSemidef_covMatrix_of_mem_M2 hQM2
    refine ⟨μ, S₀, hS₀, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    rw [IsGaussian.charFun_eq t, charFun_multivariateGaussian hS₀ t, variance_inner_eq hQM2 t]
    have hmean : ∫ x, ((⟪t, x⟫ : ℝ) : ℂ) ∂Q = ((⟪t, μ⟫ : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, integral_inner_eq_of_mem_M2 hQM2 t]
    dsimp only; rw [hmean]

/-- The ambiguity set `gaussianAmbiguitySet n` of all Gaussian distributions is a stable
structural ambiguity set. -/
theorem isStableAmbiguitySet_gaussianAmbiguitySet (n : ℕ) :
    IsStableAmbiguitySet (gaussianAmbiguitySet n) := by
  refine IsStableAmbiguitySet.of_subset_M2
    (fun Q hQ ↦ by
      have _ : IsGaussian Q := mem_gaussianAmbiguitySet_iff_isGaussian.mp hQ
      exact ⟨IsGaussian.toIsProbabilityMeasure Q, IsGaussian.memLp_two_id⟩)
    (fun Q hQ A b ↦ ?_) (fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_)
  · rcases hQ with ⟨μ, S₀, hS₀, rfl⟩
    refine ⟨A.toEuclideanLin μ + b, A * S₀ * Aᵀ, ?_,
      TauCeti.Probability.map_affine_multivariateGaussian μ hS₀ A b⟩
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₀.mul_mul_conjTranspose_same A
  · rw [mem_gaussianAmbiguitySet_iff_isGaussian] at hQ₁ hQ₂ ⊢
    let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
    change IsGaussian ((Q₁.prod Q₂).map L)
    infer_instance

/-- When `P_hat` is Gaussian with strictly positive definite covariance matrix `SHat ≻ 0`, the
single-step PSD affine pushforward set `generatedPreStructuralSet P_hat` coincides with
`gaussianAmbiguitySet n`. -/
theorem generatedPreStructuralSet_eq_gaussianAmbiguitySet
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ gaussianAmbiguitySet n)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef) :
    generatedPreStructuralSet P_hat = gaussianAmbiguitySet n := by
  refine Subset.antisymm (fun Q hQ ↦ by
    rcases (mem_generatedPreStructuralSet_iff.mp hQ) with ⟨A, b, _, rfl⟩
    exact (isStableAmbiguitySet_gaussianAmbiguitySet n).map_affine hP A b) ?_
  rintro Q ⟨μQ, SQ, hSQ, rfl⟩
  rcases hP with ⟨μP, SP, hSP, hPeq⟩
  have hSP_pd : SP.PosDef := by
    rwa [hPeq, TauCeti.Probability.covMatrix_multivariateGaussian μP hSP] at hSHat
  let A := optimalTransportMatrix SP SQ
  let b := μQ - A.toEuclideanLin μP
  rw [mem_generatedPreStructuralSet_iff]
  refine ⟨A, b, posSemidef_optimalTransportMatrix hSP_pd SQ, ?_⟩
  rw [hPeq, TauCeti.Probability.map_affine_multivariateGaussian μP hSP A b,
    optimalTransportMatrix_mul_eq hSP_pd hSQ]
  congr 1; dsimp only [b]; abel

/-- When `P_hat` is Gaussian with `SHat ≻ 0`, the iterated structural closure
`generatedStructuralSet P_hat` also coincides with `gaussianAmbiguitySet n`. -/
theorem generatedStructuralSet_eq_gaussianAmbiguitySet
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ gaussianAmbiguitySet n)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef) :
    generatedStructuralSet P_hat = gaussianAmbiguitySet n :=
  Subset.antisymm
    (generatedStructuralSet_subset_of_isStructural
      (isStableAmbiguitySet_gaussianAmbiguitySet n).isStructuralAmbiguitySet hP)
    ((generatedPreStructuralSet_eq_gaussianAmbiguitySet hP hSHat).symm.trans_subset
      (generatedPreStructuralSet_subset_generatedStructuralSet P_hat))

/-- **Theorem 3 (`theorem:gelbrich:amb`) for Gaussian nominal laws on `generatedStructuralSet`**:
when `P_hat` is Gaussian with `SHat ≻ 0`, single-step and iterated structural generation both
coincide with `gaussianAmbiguitySet n`, so `W_ρ(P_hat) = G_ρ(μHat, SHat)` holds on the smallest
structural ambiguity set `generatedStructuralSet P_hat` as well. -/
theorem wassersteinAmbiguitySet_eq_gelbrichAmbiguitySet_generatedStructural_of_gaussian
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ gaussianAmbiguitySet n)
    (ρ : ℝ) (hSHat : (TauCeti.covMatrix P_hat).PosDef) :
    wassersteinAmbiguitySet (generatedStructuralSet P_hat) ρ P_hat =
      gelbrichAmbiguitySet (generatedStructuralSet P_hat) ρ
        (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat) := by
  rw [generatedStructuralSet_eq_gaussianAmbiguitySet hP hSHat,
    ← generatedPreStructuralSet_eq_gaussianAmbiguitySet hP hSHat]
  exact wassersteinAmbiguitySet_eq_gelbrichAmbiguitySet_of_posDef
    ((isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 hP) ρ hSHat

end StableAmbiguitySets

/-- Non-vacuity witness: the standard multivariate Gaussian `N(0, I_n)` lies in `M2 n` and
satisfies `IsCoherentRisk Q (expectationRiskFamily Q)`. -/
theorem isCoherentRisk_expectation_gaussian (n : ℕ) :
    let Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
    Q ∈ M2 n ∧ IsCoherentRisk Q (expectationRiskFamily Q) := by
  intro Q
  have hQM2 : Q ∈ M2 n :=
    (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 ⟨0, 1, Matrix.PosSemidef.one, rfl⟩
  have _ : IsProbabilityMeasure Q := hQM2.1
  exact ⟨hQM2, isCoherentRisk_expectationRiskFamily Q⟩

end Papers.arxiv_2112_09959

end
