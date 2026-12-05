module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
   Sultana Ben Aadi, Mourad El Ouali, "Generalized Nonlocal Robin Laplacian on Arbitrary
   Domains", arXiv:2105.05169 (v1), https://arxiv.org/abs/2105.05169, DOI:
   https://doi.org/10.1007/s00013-021-01663-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DirichletForm.BeurlingDenyOuhabaz
public import PaperLib.Analysis.DirichletForm.SubMarkovianLp
public import PaperLib.Analysis.Sobolev.QuasiContinuousRep
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Measure.Vague
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Preliminaries, Boundary Measures, and Sobolev Traces (`arXiv:2105.05169`, §§2–3)

Section 2 preliminary definitions and theorems (relative capacity, polarity, r.q.c.
representatives, First and Second Beurling–Deny criteria, Ouhabaz domination), Section 3
boundary and off-diagonal jump measure carriers and admissibility predicates, and Sobolev
subspaces of $L^2(\Omega)$ with continuous and r.q.c. boundary/jump traces from Ait Oussaid,
Akhlil, Ben Aadi, and El Ouali, *Generalized Nonlocal Robin Laplacian on Arbitrary Domains*
(`arXiv:2105.05169v1`).

## Main declarations

* **Section 2 (`main.tex:122–237`)**:
  * `IsPolarSet`, `IsRelativelyPolarSet`, `HoldsRelQuasiEverywhere`, `IsQuasiContinuousFun`,
    `IsRelQuasiContinuousFun` (Definition 2.1).
  * `isPolar_iff_isRelPolar_on_domain`, `relCap_le_absCap_on_closure`,
    `isRelQuasiContinuous_of_quasiContinuous`, `exists_borel_rqc_representative`,
    `mem_h10_iff_rqc_zero_on_boundary` (Remark 2.2 and $H^1_0(\Omega)$ capacity characterization).
  * `first_beurling_deny_criterion` (Theorem 2.3), `second_beurling_deny_criterion` (Theorem 2.4),
    `subMarkovian_iff_dirichletForm` (Remark 2.5), `ouhabaz_domination_criterion`.
* **Section 3 carriers (`main.tex:238–313`)**:
  * `Boundary`, `OffDiagBoundary`, `offDiagSwap`, `IsSymmetricJumpMeasure`, `liftJumpMeasure`,
    `hatTheta`, `IsLocallyInfiniteEverywhere`, `gammaLocus`, `IsAdmissibleMeasure`,
    `IsAdmissibleOnGamma`, `IsAdmissiblePair`, `ae_boundary_of_relQuasiEverywhere`.
  * `L2Omega`, `h1Submodule`, `h1Equiv`, `h10Submodule`, `h1TildeSubmodule`,
    `h1ContCompactSubmodule`, `contBoundaryTrace`, `contJump`, `rqcBoundaryTrace`, `rqcJump`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05169

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  Topology

/-! ### Section 2.1: Relative capacity, polarity, and r.q.c. representatives (`main.tex:123–184`) -/

section RelativeCapacityPrelims

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Ambient Hilbert space $L^2(\Omega)$ with respect to restricted Lebesgue measure. -/
abbrev L2Omega (Ω : Opens E) : Type _ := Lp ℝ 2 (volume.restrict (Ω : Set E))

/-- Topological boundary $\partial\Omega = \overline{\Omega} \setminus \Omega$ as a subtype. -/
abbrev Boundary (Ω : Opens E) : Type _ := ↥(frontier (Ω : Set E))

/-- Off-diagonal boundary product $(\partial\Omega \times \partial\Omega) \setminus d$. -/
abbrev OffDiagBoundary (Ω : Opens E) : Type _ := {p : Boundary Ω × Boundary Ω // p.1 ≠ p.2}

/-- Definition 2.1(1a) (`main.tex:153`): a subset $A \subseteq E$ is **polar** if
$\mathrm{Cap}(A) = 0$. -/
def IsPolarSet (A : Set E) : Prop := Analysis.IsPolar A

@[simp] theorem isPolarSet_iff {A : Set E} : IsPolarSet A ↔ Analysis.absCap A = 0 :=
  Analysis.isPolar_iff

/-- Definition 2.1(1b) (`main.tex:153`): $A \subseteq E$ is **relatively polar** w.r.t. $\Omega$
if $\mathrm{Cap}_{\overline{\Omega}}(A) = 0$. -/
def IsRelativelyPolarSet (Ω : Opens E) (A : Set E) : Prop := Analysis.IsRelPolar Ω A

@[simp] theorem isRelativelyPolarSet_iff {Ω : Opens E} {A : Set E} :
    IsRelativelyPolarSet Ω A ↔ Analysis.relCap Ω A = 0 :=
  Analysis.isRelPolar_iff

/-- Definition 2.1(2) (`main.tex:155`): a property holds **relatively quasi-everywhere** (r.q.e.)
on $\overline{\Omega}$ if its failure set in $\overline{\Omega}$ is relatively polar. -/
def HoldsRelQuasiEverywhere (Ω : Opens E) (P : E → Prop) : Prop :=
  Analysis.RelQuasiEverywhere Ω P

@[simp] theorem holdsRelQuasiEverywhere_iff {Ω : Opens E} {P : E → Prop} :
    HoldsRelQuasiEverywhere Ω P ↔ Analysis.IsRelPolar Ω {x ∈ closure (Ω : Set E) | ¬ P x} := by
  change Analysis.RelQuasiEverywhere Ω P ↔ _
  rw [Analysis.relQuasiEverywhere_def]

/-- Definition 2.1(3) (`main.tex:157`): $u : E \to \mathbb{R}$ is **quasi-continuous** if for
every $\varepsilon > 0$ there is an open $G \subseteq E$ with $\mathrm{Cap}(G) < \varepsilon$
such that $u$ is continuous on $E \setminus G$. -/
def IsQuasiContinuousFun (u : E → ℝ) : Prop := Analysis.IsQuasiContinuous u

@[simp] theorem isQuasiContinuousFun_iff {u : E → ℝ} :
    IsQuasiContinuousFun u ↔ Analysis.IsQuasiContinuous u := by rfl

/-- Definition 2.1(4) (`main.tex:159`): $u : E \to \mathbb{R}$ is **relatively quasi-continuous**
on $\overline{\Omega}$ if for every $\varepsilon > 0$ there is an open $G \subseteq E$ with
$\mathrm{Cap}_{\overline{\Omega}}(G \cap \overline{\Omega}) < \varepsilon$ and $u$ continuous on
$\overline{\Omega} \setminus G$. -/
def IsRelQuasiContinuousFun (Ω : Opens E) (u : E → ℝ) : Prop :=
  Analysis.IsRelQuasiContinuous Ω u

@[simp] theorem isRelQuasiContinuousFun_iff {Ω : Opens E} {u : E → ℝ} :
    IsRelQuasiContinuousFun Ω u ↔ Analysis.IsRelQuasiContinuous Ω u := by rfl

/-- Remark 2.2(1) (`main.tex:168`): for subsets $A \subseteq \Omega$, polarity and relative
polarity coincide. -/
theorem isPolar_iff_isRelPolar_on_domain {Ω : Opens E} {A : Set E} (hA : A ⊆ (Ω : Set E)) :
    IsPolarSet A ↔ IsRelativelyPolarSet Ω A :=
  Analysis.isPolar_iff_isRelPolar_of_subset hA

/-- Remark 2.2(2a) (`main.tex:170`): $\mathrm{Cap}_{\overline{\Omega}}(A) \le \mathrm{Cap}(A)$
for every $A \subseteq E$, so every quasi-continuous function is relatively quasi-continuous. -/
theorem relCap_le_absCap_on_closure (Ω : Opens E) (A : Set E) :
    Analysis.relCap Ω A ≤ Analysis.absCap A :=
  Analysis.relCap_le_absCap Ω A

/-- Remark 2.2(2b) (`main.tex:170`): quasi-continuity implies relative quasi-continuity on
$\overline{\Omega}$. -/
theorem isRelQuasiContinuous_of_quasiContinuous (Ω : Opens E) {u : E → ℝ}
    (hu : IsQuasiContinuousFun u) : IsRelQuasiContinuousFun Ω u :=
  Analysis.isRelQuasiContinuous_of_isQuasiContinuous Ω hu

/-- Remark 2.2(2c) (`main.tex:170–172`): every $u \in \widetilde{H}^1(\Omega)$ admits a Borel
measurable relatively quasi-continuous representative agreeing a.e. on $\Omega$ with $u$. -/
theorem exists_borel_rqc_representative (Ω : Opens E) (u : Analysis.h1Tilde Ω) :
    ∃ u_tilde : E → ℝ, Measurable u_tilde ∧ IsRelQuasiContinuousFun Ω u_tilde ∧
      u_tilde =ᵐ[volume.restrict (Ω : Set E)] ⇑(W1p.value (u : W1p volume Ω 2)) :=
  ⟨Analysis.rqcRep Ω u, Analysis.measurable_rqcRep Ω u,
    Analysis.isRelQuasiContinuous_rqcRep Ω u, Analysis.rqcRep_ae_eq Ω u⟩

/-- Capacity characterization of $H^1_0(\Omega)$ (`main.tex:182`): on a bounded open set
$\Omega \subseteq E$, $u \in H^1_0(\Omega)$ iff $u \in \widetilde{H}^1(\Omega)$ and its r.q.c.
representative vanishes r.q.e. on $\partial\Omega$. -/
theorem mem_h10_iff_rqc_zero_on_boundary {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (u : W1p volume Ω 2) :
    u ∈ TauCeti.w1p0Submodule volume Ω 2 ↔
      ∃ hu : u ∈ Analysis.h1Tilde Ω,
        HoldsRelQuasiEverywhere Ω
          (fun x ↦ x ∈ frontier (Ω : Set E) → Analysis.rqcRep Ω ⟨u, hu⟩ x = 0) :=
  Analysis.mem_w1p0Submodule_iff_relQuasiEverywhere_zero hΩ u

end RelativeCapacityPrelims

/-! ### Section 2.2: Beurling–Deny criteria and Ouhabaz domination (`main.tex:185–237`) -/

section DirichletFormPrelims

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Theorem 2.3 (First Beurling–Deny criterion, `main.tex:208–210`): the semigroup of a closed
positive symmetric form $\mathcal{E}$ on $L^2(\mu)$ is positive iff $u \in D(\mathcal{E})$ implies
$|u| \in D(\mathcal{E})$ and $\mathcal{E}(|u|, |u|) \le \mathcal{E}(u, u)$. -/
theorem first_beurling_deny_criterion (a : Analysis.ClosedSymmetricForm (Lp ℝ 2 μ)) :
    a.IsPositiveSemigroup ↔
      ∀ u : a.domain, ∃ habs : |(u : Lp ℝ 2 μ)| ∈ a.domain,
        a.form ⟨|(u : Lp ℝ 2 μ)|, habs⟩ ⟨|(u : Lp ℝ 2 μ)|, habs⟩ ≤ a.form u u :=
  a.isPositiveSemigroup_iff_abs

/-- Theorem 2.4 (Second Beurling–Deny criterion, `main.tex:213–216`): assuming positivity of the
semigroup $S$, unit-interval contractivity ($0 \le f \le 1 \implies 0 \le S(t)f \le 1$) holds iff
$0 \le u \in D(\mathcal{E})$ implies $u \wedge 1 \in D(\mathcal{E})$ and
$\mathcal{E}(u \wedge 1, u \wedge 1) \le \mathcal{E}(u, u)$. -/
theorem second_beurling_deny_criterion {a : Analysis.ClosedSymmetricForm (Lp ℝ 2 μ)}
    (hpos : a.IsPositiveSemigroup) :
    (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → (∀ᵐ x ∂μ, f x ≤ 1) →
      0 ≤ a.semigroup t f ∧ ∀ᵐ x ∂μ, a.semigroup t f x ≤ 1) ↔
    ∀ u : a.domain, 0 ≤ (u : Lp ℝ 2 μ) → ∃ h1 : Analysis.lpUnitCap (u : Lp ℝ 2 μ) ∈ a.domain,
      a.form ⟨Analysis.lpUnitCap (u : Lp ℝ 2 μ), h1⟩
        ⟨Analysis.lpUnitCap (u : Lp ℝ 2 μ), h1⟩ ≤ a.form u u :=
  a.isSubMarkovian_iff_unitCap hpos

/-- Remark 2.5 (`main.tex:218–222`): a closed symmetric form on $L^2(\mu)$ generates a symmetric
sub-Markovian semigroup iff it is a Dirichlet form (satisfying both Beurling–Deny criteria). -/
theorem subMarkovian_iff_dirichletForm (a : Analysis.ClosedSymmetricForm (Lp ℝ 2 μ)) :
    a.IsSubMarkovian ↔ a.IsDirichletForm :=
  a.isSubMarkovian_iff_isDirichletForm

/-- Ouhabaz's domination criterion (`main.tex:223–236`): for two closed positive symmetric forms
$a, b$ on $L^2(\mu)$ with positive semigroups $S, T$, $0 \le S(t) \le T(t)$ ($\forall t \ge 0$)
holds iff $D(a)$ is an order ideal of $D(b)$ and $b(u, v) \le a(u, v)$ for all
$0 \le u, v \in D(a)$. -/
theorem ouhabaz_domination_criterion {a b : Analysis.ClosedSymmetricForm (Lp ℝ 2 μ)}
    (ha : a.IsPositiveSemigroup) (hb : b.IsPositiveSemigroup) :
    (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → a.semigroup t f ≤ b.semigroup t f) ↔
      Analysis.IsFormIdeal a b ∧
        ∀ (u v : a.domain), 0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) →
          ∀ (hu : (u : Lp ℝ 2 μ) ∈ b.domain) (hv : (v : Lp ℝ 2 μ) ∈ b.domain),
            b.form ⟨u, hu⟩ ⟨v, hv⟩ ≤ a.form u v :=
  a.semigroup_le_semigroup_iff ha hb

end DirichletFormPrelims

/-! ### Section 3: Boundary measures, jump marginals, and admissibility (`main.tex:238–313`) -/

section BoundaryMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Coordinate swap involution $(x, y) \mapsto (y, x)$ on
$(\partial\Omega \times \partial\Omega) \setminus d$. -/
def offDiagSwap {Ω : Opens E} (q : OffDiagBoundary Ω) : OffDiagBoundary Ω :=
  ⟨q.1.swap, q.2.symm⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem offDiagSwap_fst {Ω : Opens E} (q : OffDiagBoundary Ω) :
    (offDiagSwap q).1.1 = q.1.2 := by rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem offDiagSwap_snd {Ω : Opens E} (q : OffDiagBoundary Ω) :
    (offDiagSwap q).1.2 = q.1.1 := by rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem offDiagSwap_involutive {Ω : Opens E} (q : OffDiagBoundary Ω) :
    offDiagSwap (offDiagSwap q) = q := Subtype.ext (Prod.swap_swap q.1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_offDiagSwap {Ω : Opens E} : Continuous (offDiagSwap (Ω := Ω)) :=
  Continuous.subtype_mk (continuous_swap.comp continuous_subtype_val) _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_offDiagSwap {Ω : Opens E} : Measurable (offDiagSwap (Ω := Ω)) :=
  (measurable_swap.comp measurable_subtype_coe).subtype_mk

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- $(\partial\Omega \times \partial\Omega) \setminus d$ is an open subset of
$\partial\Omega \times \partial\Omega$. -/
theorem isOpen_offDiagSet (Ω : Opens E) :
    IsOpen {p : Boundary Ω × Boundary Ω | p.1 ≠ p.2} :=
  isOpen_ne_fun continuous_fst continuous_snd

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Boundary Ω` is locally compact and Polish. -/
instance locallyCompactSpace_boundary (Ω : Opens E) : LocallyCompactSpace (Boundary Ω) :=
  isClosed_frontier.locallyCompactSpace

omit [MeasurableSpace E] [BorelSpace E] in
/-- `OffDiagBoundary Ω` is locally compact as an open subset of `Boundary Ω × Boundary Ω`. -/
instance locallyCompactSpace_offDiagBoundary (Ω : Opens E) :
    LocallyCompactSpace (OffDiagBoundary Ω) :=
  (isOpen_offDiagSet Ω).locallyCompactSpace

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a bounded open set $\Omega$, $\partial\Omega$ is a compact space. -/
theorem compactSpace_boundary {Ω : Opens E} (hΩ : IsBounded (Ω : Set E)) :
    CompactSpace (Boundary Ω) :=
  isCompact_iff_compactSpace.mp
    (hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)

/-- Symmetry of a jump measure $\theta$ on $(\partial\Omega \times \partial\Omega) \setminus d$:
pushforward under $(x, y) \mapsto (y, x)$ equals $\theta$. -/
def IsSymmetricJumpMeasure {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω)) : Prop :=
  Measure.map offDiagSwap θ = θ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
@[simp] theorem isSymmetricJumpMeasure_iff {Ω : Opens E} {θ : Measure (OffDiagBoundary Ω)} :
    IsSymmetricJumpMeasure θ ↔ Measure.map offDiagSwap θ = θ := by rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem isSymmetricJumpMeasure_zero (Ω : Opens E) :
    IsSymmetricJumpMeasure (0 : Measure (OffDiagBoundary Ω)) :=
  Measure.map_zero _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem IsSymmetricJumpMeasure.smul {Ω : Opens E} {θ : Measure (OffDiagBoundary Ω)}
    (hθ : IsSymmetricJumpMeasure θ) (c : ℝ≥0∞) : IsSymmetricJumpMeasure (c • θ) := by
  rw [IsSymmetricJumpMeasure, Measure.map_smul c measurable_offDiagSwap.aemeasurable, hθ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem IsSymmetricJumpMeasure.add {Ω : Opens E} {θ₁ θ₂ : Measure (OffDiagBoundary Ω)}
    (h₁ : IsSymmetricJumpMeasure θ₁) (h₂ : IsSymmetricJumpMeasure θ₂) :
    IsSymmetricJumpMeasure (θ₁ + θ₂) := by
  rw [IsSymmetricJumpMeasure, Measure.map_add _ _ measurable_offDiagSwap, h₁, h₂]

/-- Pushforward of $\theta$ to $\partial\Omega \times \partial\Omega$ (vanishing on the
diagonal). -/
def liftJumpMeasure {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω)) :
    Measure (Boundary Ω × Boundary Ω) :=
  Measure.map Subtype.val θ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem liftJumpMeasure_apply {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω))
    {S : Set (Boundary Ω × Boundary Ω)} (hS : MeasurableSet S) :
    liftJumpMeasure θ S = θ (Subtype.val ⁻¹' S) :=
  Measure.map_apply measurable_subtype_coe hS

/-- Marginal measure $\hat{\theta}(dx) := \theta((dx \times \partial\Omega) \setminus d)$ on
$\partial\Omega$ (`main.tex:110, 277`). -/
def hatTheta {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω)) : Measure (Boundary Ω) :=
  Measure.map (fun q : OffDiagBoundary Ω ↦ q.1.1) θ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem hatTheta_def {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω)) :
    hatTheta θ = Measure.map (fun q : OffDiagBoundary Ω ↦ q.1.1) θ := by rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
@[simp] theorem hatTheta_zero (Ω : Opens E) :
    hatTheta (0 : Measure (OffDiagBoundary Ω)) = 0 :=
  Measure.map_zero _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
@[simp] theorem hatTheta_smul {Ω : Opens E} (c : ℝ≥0∞) (θ : Measure (OffDiagBoundary Ω)) :
    hatTheta (c • θ) = c • hatTheta θ := by
  rw [hatTheta_def, hatTheta_def]
  exact Measure.map_smul (f := fun q : OffDiagBoundary Ω ↦ q.1.1) c
    (measurable_fst.comp measurable_subtype_coe).aemeasurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
@[simp] theorem hatTheta_add {Ω : Opens E} (θ₁ θ₂ : Measure (OffDiagBoundary Ω)) :
    hatTheta (θ₁ + θ₂) = hatTheta θ₁ + hatTheta θ₂ :=
  Measure.map_add _ _ (measurable_fst.comp measurable_subtype_coe)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem hatTheta_mono {Ω : Opens E} {θ₁ θ₂ : Measure (OffDiagBoundary Ω)} (h : θ₁ ≤ θ₂) :
    hatTheta θ₁ ≤ hatTheta θ₂ :=
  Measure.map_mono h (measurable_fst.comp measurable_subtype_coe)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem hatTheta_apply {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω))
    {B : Set (Boundary Ω)} (hB : MeasurableSet B) :
    hatTheta θ B = θ {q : OffDiagBoundary Ω | q.1.1 ∈ B} :=
  Measure.map_apply (f := fun q : OffDiagBoundary Ω ↦ q.1.1)
    (measurable_fst.comp measurable_subtype_coe) hB

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem hatTheta_apply_snd {Ω : Opens E} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) {B : Set (Boundary Ω)} (hB : MeasurableSet B) :
    hatTheta θ B = θ {q : OffDiagBoundary Ω | q.1.2 ∈ B} := by
  have h1 : hatTheta θ = Measure.map (fun q : OffDiagBoundary Ω ↦ q.1.2) θ := by
    calc hatTheta θ
        = Measure.map (fun q : OffDiagBoundary Ω ↦ q.1.1) (Measure.map offDiagSwap θ) := by
            conv_lhs => rw [← hsym]
            exact hatTheta_def _
      _ = Measure.map (fun q : OffDiagBoundary Ω ↦ q.1.2) θ :=
            Measure.map_map (measurable_fst.comp measurable_subtype_coe) measurable_offDiagSwap
  rw [h1]
  exact Measure.map_apply (f := fun q : OffDiagBoundary Ω ↦ q.1.2)
    (measurable_snd.comp measurable_subtype_coe) hB

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
@[simp] theorem hatTheta_univ {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω)) :
    hatTheta θ Set.univ = θ Set.univ := by
  rw [hatTheta_apply θ MeasurableSet.univ]; rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- $\hat{\theta}$ is a finite measure iff $\theta$ is a finite measure. -/
theorem isFiniteMeasure_hatTheta_iff {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω)) :
    IsFiniteMeasure (hatTheta θ) ↔ IsFiniteMeasure θ := by
  simp only [isFiniteMeasure_iff, hatTheta_univ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lintegral_hatTheta {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω))
    {f : Boundary Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂hatTheta θ = ∫⁻ q, f q.1.1 ∂θ :=
  lintegral_map hf (measurable_fst.comp measurable_subtype_coe)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lintegral_snd_eq_hatTheta {Ω : Opens E} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) {f : Boundary Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q.1.2 ∂θ = ∫⁻ x, f x ∂hatTheta θ := by
  have h1 : ∫⁻ q, f q.1.2 ∂θ = ∫⁻ q, f (offDiagSwap q).1.1 ∂θ := rfl
  have hmap : ∫⁻ q, f (offDiagSwap q).1.1 ∂θ = ∫⁻ q, f q.1.1 ∂Measure.map offDiagSwap θ :=
    (lintegral_map (hf.comp (measurable_fst.comp measurable_subtype_coe))
      measurable_offDiagSwap).symm
  rw [h1, hmap, hsym, lintegral_hatTheta θ hf]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_hatTheta {Ω : Opens E} (θ : Measure (OffDiagBoundary Ω))
    {f : Boundary Ω → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂hatTheta θ = ∫ q, f q.1.1 ∂θ :=
  integral_map (measurable_fst.comp measurable_subtype_coe).aemeasurable hf.aestronglyMeasurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_snd_eq_hatTheta {Ω : Opens E} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) {f : Boundary Ω → ℝ} (hf : Measurable f) :
    ∫ q, f q.1.2 ∂θ = ∫ x, f x ∂hatTheta θ := by
  have h1 : ∫ q, f q.1.2 ∂θ = ∫ q, f (offDiagSwap q).1.1 ∂θ := rfl
  have hmap : ∫ q, f (offDiagSwap q).1.1 ∂θ = ∫ q, f q.1.1 ∂Measure.map offDiagSwap θ :=
    (integral_map measurable_offDiagSwap.aemeasurable
      (hf.comp (measurable_fst.comp measurable_subtype_coe)).aestronglyMeasurable).symm
  rw [h1, hmap, hsym, integral_hatTheta θ hf]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem ae_offDiag_of_hatTheta_eq_zero {Ω : Opens E} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) {N : Set (Boundary Ω)} (hN : MeasurableSet N)
    (h0 : hatTheta θ N = 0) :
    ∀ᵐ q ∂θ, q.1.1 ∉ N ∧ q.1.2 ∉ N := by
  rw [eventually_iff, MeasureTheory.mem_ae_iff]
  have hsub : {q : OffDiagBoundary Ω | ¬ (q.1.1 ∉ N ∧ q.1.2 ∉ N)} ⊆
      {q : OffDiagBoundary Ω | q.1.1 ∈ N} ∪ {q : OffDiagBoundary Ω | q.1.2 ∈ N} := by
    intro q hq; push Not at hq
    by_cases h1 : q.1.1 ∈ N
    · exact Or.inl h1
    · exact Or.inr (hq h1)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [← hatTheta_apply θ hN]; exact h0
  · rw [← hatTheta_apply_snd hsym hN]; exact h0

/-- A Borel measure $\nu$ on $\partial\Omega$ is **locally infinite everywhere**
(`main.tex:278–280`) if $\nu(\partial\Omega \cap B(z, r)) = \infty$ for every
$z \in \partial\Omega$ and $r > 0$. -/
def IsLocallyInfiniteEverywhere {Ω : Opens E} (ν : Measure (Boundary Ω)) : Prop :=
  ∀ (z : Boundary Ω) {r : ℝ}, 0 < r → ν (Metric.ball z r) = ⊤

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
@[simp] theorem isLocallyInfiniteEverywhere_iff {Ω : Opens E} {ν : Measure (Boundary Ω)} :
    IsLocallyInfiniteEverywhere ν ↔ ∀ (z : Boundary Ω) {r : ℝ}, 0 < r → ν (Metric.ball z r) = ⊤ :=
  by rfl

/-- The locally finite locus $\Gamma_{\kappa,\theta} \subseteq \partial\Omega$ (`main.tex:307`). -/
def gammaLocus {Ω : Opens E} (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω)) :
    Set (Boundary Ω) :=
  {z : Boundary Ω | ∃ r : ℝ, 0 < r ∧ κ (Metric.ball z r) + hatTheta θ (Metric.ball z r) < ⊤}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
@[simp] theorem mem_gammaLocus_iff {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {z : Boundary Ω} :
    z ∈ gammaLocus κ θ ↔
      ∃ r : ℝ, 0 < r ∧ κ (Metric.ball z r) + hatTheta θ (Metric.ball z r) < ⊤ := by rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- $\Gamma_{\kappa,\theta}$ is an open subset of $\partial\Omega$. -/
theorem isOpen_gammaLocus {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) : IsOpen (gammaLocus κ θ) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨r, hr, hfin⟩
  refine ⟨r / 2, half_pos hr, fun w hw ↦ ⟨r / 2, half_pos hr, ?_⟩⟩
  have hsub : Metric.ball w (r / 2) ⊆ Metric.ball z r := fun y hy ↦ by
    calc dist y z ≤ dist y w + dist w z := dist_triangle y w z
      _ < r / 2 + r / 2 := add_lt_add hy hw
      _ = r := add_halves r
  exact (add_le_add (measure_mono hsub) (measure_mono hsub)).trans_lt hfin

/-- A Borel measure $\nu$ on $\partial\Omega$ is **admissible** (`main.tex:103, 264`) if it
charges no relatively polar Borel subset of $\partial\Omega$. -/
def IsAdmissibleMeasure {Ω : Opens E} (ν : Measure (Boundary Ω)) : Prop :=
  ∀ A : Set (Boundary Ω), MeasurableSet A →
    Analysis.IsRelPolar Ω (Subtype.val '' A) → ν A = 0

@[simp] theorem isAdmissibleMeasure_iff {Ω : Opens E} {ν : Measure (Boundary Ω)} :
    IsAdmissibleMeasure ν ↔ ∀ A : Set (Boundary Ω), MeasurableSet A →
      Analysis.IsRelPolar Ω (Subtype.val '' A) → ν A = 0 := by rfl

/-- Admissibility on $\Gamma_{\kappa,\theta}$ (`main.tex:310–312`). -/
def IsAdmissibleOnGamma {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) : Prop :=
  ∀ A : Set (Boundary Ω), MeasurableSet A → A ⊆ gammaLocus κ θ →
    Analysis.IsRelPolar Ω (Subtype.val '' A) → (κ + hatTheta θ) A = 0

@[simp] theorem isAdmissibleOnGamma_iff {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} :
    IsAdmissibleOnGamma κ θ ↔ ∀ A : Set (Boundary Ω), MeasurableSet A → A ⊆ gammaLocus κ θ →
      Analysis.IsRelPolar Ω (Subtype.val '' A) → (κ + hatTheta θ) A = 0 := by rfl

/-- Global admissibility of a pair $(\kappa, \theta)$ on $\partial\Omega$ (`main.tex:110`):
$\kappa + \hat{\theta}$ charges no relatively polar Borel subset of $\partial\Omega$. -/
def IsAdmissiblePair {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) : Prop :=
  IsAdmissibleMeasure (κ + hatTheta θ)

@[simp] theorem isAdmissiblePair_iff {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} :
    IsAdmissiblePair κ θ ↔ IsAdmissibleMeasure (κ + hatTheta θ) := by rfl

theorem IsAdmissiblePair.isAdmissibleOnGamma {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (h : IsAdmissiblePair κ θ) :
    IsAdmissibleOnGamma κ θ :=
  fun A hA _ hpol ↦ h A hA hpol

theorem IsAdmissiblePair.kappa {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (h : IsAdmissiblePair κ θ) : IsAdmissibleMeasure κ :=
  fun A hA hpol ↦ nonpos_iff_eq_zero.mp ((Measure.le_add_right le_rfl A).trans_eq (h A hA hpol))

theorem IsAdmissiblePair.hatTheta {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (h : IsAdmissiblePair κ θ) :
    IsAdmissibleMeasure (hatTheta θ) :=
  fun A hA hpol ↦ nonpos_iff_eq_zero.mp ((Measure.le_add_left le_rfl A).trans_eq (h A hA hpol))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- When $\kappa$ and $\hat{\theta}$ are locally finite on $\partial\Omega$,
$\Gamma_{\kappa,\theta} = \partial\Omega$, so `IsAdmissibleOnGamma` and `IsAdmissiblePair`
coincide. -/
theorem gammaLocus_eq_univ {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) [IsLocallyFiniteMeasure κ]
    [IsLocallyFiniteMeasure (hatTheta θ)] :
    gammaLocus κ θ = Set.univ := by
  ext z; simp only [mem_univ, iff_true]
  rcases κ.exists_isOpen_measure_lt_top z with ⟨U₁, hz₁, hU₁, hfin₁⟩
  rcases (hatTheta θ).exists_isOpen_measure_lt_top z with ⟨U₂, hz₂, hU₂, hfin₂⟩
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.mp (hU₁.mem_nhds hz₁)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.mp (hU₂.mem_nhds hz₂)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  have h1 : κ (Metric.ball z (min r₁ r₂)) < ⊤ :=
    (measure_mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hb₁)).trans_lt hfin₁
  have h2 : hatTheta θ (Metric.ball z (min r₁ r₂)) < ⊤ :=
    (measure_mono ((Metric.ball_subset_ball (min_le_right _ _)).trans hb₂)).trans_lt hfin₂
  exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩

theorem isAdmissibleOnGamma_iff_isAdmissiblePair {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) [IsLocallyFiniteMeasure κ]
    [IsLocallyFiniteMeasure (hatTheta θ)] :
    IsAdmissibleOnGamma κ θ ↔ IsAdmissiblePair κ θ := by
  refine ⟨fun h A hA hpol ↦ h A hA ?_ hpol, IsAdmissiblePair.isAdmissibleOnGamma⟩
  rw [gammaLocus_eq_univ]; exact subset_univ A

/-- Under `IsAdmissiblePair κ θ`, any measurable property holding r.q.e. on $\overline{\Omega}$
holds $\kappa$-a.e., $\hat{\theta}$-a.e., and symmetrically $\theta$-a.e. on $\partial\Omega$. -/
theorem ae_boundary_of_relQuasiEverywhere {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {P : E → Prop}
    (hmeas : MeasurableSet {z : Boundary Ω | ¬ P z.1})
    (hrqe : Analysis.RelQuasiEverywhere Ω P) :
    (∀ᵐ z ∂κ, P z.1) ∧ (∀ᵐ z ∂hatTheta θ, P z.1) ∧
      (∀ᵐ q ∂θ, P q.1.1 ∧ P q.1.2) := by
  rw [Analysis.relQuasiEverywhere_def] at hrqe
  let N : Set (Boundary Ω) := {z : Boundary Ω | ¬ P z.1}
  have hpol : Analysis.IsRelPolar Ω (Subtype.val '' N) := by
    refine Analysis.isRelPolar_mono (B := {x ∈ closure (Ω : Set E) | ¬ P x}) ?_ hrqe
    rintro x ⟨z, hz, rfl⟩
    exact ⟨frontier_subset_closure z.2, hz⟩
  have hk0 : κ N = 0 := hadm.kappa N hmeas hpol
  have hth0 : hatTheta θ N = 0 := hadm.hatTheta N hmeas hpol
  refine ⟨?_, ?_, ?_⟩
  · rw [eventually_iff, MeasureTheory.mem_ae_iff]
    exact measure_mono_null (fun z hz ↦ hz) hk0
  · rw [eventually_iff, MeasureTheory.mem_ae_iff]
    exact measure_mono_null (fun z hz ↦ hz) hth0
  · filter_upwards [ae_offDiag_of_hatTheta_eq_zero hsym hmeas hth0] with q ⟨h1, h2⟩
    exact ⟨not_not.mp h1, not_not.mp h2⟩

end BoundaryMeasures

/-! ### Sobolev subspaces in $L^2(\Omega)$ and boundary/jump traces -/

section SobolevSubspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Norm-squared integral identity on $L^2(\mu)$: $\|f\|^2 = \int (f x)^2\,d\mu$. -/
theorem l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, ← sq])

/-- Norm-squared integral identity on vector-valued $L^2(\mu; F)$. -/
theorem l2_vec_norm_sq_eq_integral {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

/-- Scalar multiplication on weak gradients `W1p.gradient`. -/
@[simp] theorem w1p_gradient_smul {Ω : Opens E} (c : ℝ) (u : W1p volume Ω 2) :
    W1p.gradient (c • u) = c • W1p.gradient u := by
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]

/-- Injectivity of `TauCeti.W1p.valueL` on $W^{1,2}(\Omega)$. -/
theorem valueL_injective (Ω : Opens E) :
    Function.Injective (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  intro u v h
  rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply] at h
  exact TauCeti.W1p.ext_value h

/-- Image of $W^{1,2}(\Omega)$ inside $L^2(\Omega)$ via `W1p.valueL`. -/
def h1Submodule (Ω : Opens E) : Submodule ℝ (L2Omega Ω) :=
  LinearMap.range (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap

@[simp] theorem mem_h1Submodule_iff {Ω : Opens E} {f : L2Omega Ω} :
    f ∈ h1Submodule Ω ↔ ∃ u : W1p volume Ω 2, W1p.value u = f := by
  change (∃ u : W1p volume Ω 2, TauCeti.W1p.valueL u = f) ↔ _
  simp_rw [TauCeti.W1p.valueL_apply]

theorem value_mem_h1Submodule (Ω : Opens E) (u : W1p volume Ω 2) :
    W1p.value u ∈ h1Submodule Ω :=
  mem_h1Submodule_iff.mpr ⟨u, rfl⟩

/-- Linear equivalence between $W^{1,2}(\Omega)$ and `h1Submodule Ω` (injectivity from
uniqueness of weak gradients `TauCeti.W1p.ext_value`). -/
def h1Equiv (Ω : Opens E) : W1p volume Ω 2 ≃ₗ[ℝ] h1Submodule Ω :=
  LinearEquiv.ofInjective (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
    (valueL_injective Ω)

@[simp] theorem h1Equiv_apply_coe (Ω : Opens E) (u : W1p volume Ω 2) :
    ((h1Equiv Ω u : h1Submodule Ω) : L2Omega Ω) = W1p.value u := by
  change TauCeti.W1p.valueL u = W1p.value u
  exact TauCeti.W1p.valueL_apply u

@[simp] theorem value_h1Equiv_symm (Ω : Opens E) (f : h1Submodule Ω) :
    W1p.value ((h1Equiv Ω).symm f) = (f : L2Omega Ω) := by
  rw [← h1Equiv_apply_coe Ω ((h1Equiv Ω).symm f), (h1Equiv Ω).apply_symm_apply]

@[simp] theorem h1Equiv_symm_value (Ω : Opens E) (u : W1p volume Ω 2) :
    (h1Equiv Ω).symm ⟨W1p.value u, value_mem_h1Submodule Ω u⟩ = u := by
  apply (h1Equiv Ω).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (h1Equiv_apply_coe Ω u).symm

/-- Image of $H^1_0(\Omega) = W^{1,2}_0(\Omega)$ inside $L^2(\Omega)$. -/
def h10Submodule (Ω : Opens E) : Submodule ℝ (L2Omega Ω) :=
  Submodule.map (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule

@[simp] theorem mem_h10Submodule_iff {Ω : Opens E} {f : L2Omega Ω} :
    f ∈ h10Submodule Ω ↔
      ∃ u : W1p volume Ω 2, u ∈ TauCeti.w1p0Submodule volume Ω 2 ∧ W1p.value u = f := by
  change (∃ u : W1p volume Ω 2,
    u ∈ TauCeti.w1p0Submodule volume Ω 2 ∧ TauCeti.W1p.valueL u = f) ↔ _
  simp_rw [TauCeti.W1p.valueL_apply]

/-- Image of $\widetilde{H}^1(\Omega)$ inside $L^2(\Omega)$. -/
def h1TildeSubmodule (Ω : Opens E) : Submodule ℝ (L2Omega Ω) :=
  Submodule.map (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
    (Analysis.h1Tilde Ω).toSubmodule

@[simp] theorem mem_h1TildeSubmodule_iff {Ω : Opens E} {f : L2Omega Ω} :
    f ∈ h1TildeSubmodule Ω ↔
      ∃ u : W1p volume Ω 2, u ∈ Analysis.h1Tilde Ω ∧ W1p.value u = f := by
  change (∃ u : W1p volume Ω 2, u ∈ Analysis.h1Tilde Ω ∧ TauCeti.W1p.valueL u = f) ↔ _
  simp_rw [TauCeti.W1p.valueL_apply]

/-- Image of $H^1(\Omega) \cap C_c(\overline{\Omega})$ inside $L^2(\Omega)$. -/
def h1ContCompactSubmodule (Ω : Opens E) : Submodule ℝ (L2Omega Ω) :=
  Submodule.map (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
    (Analysis.h1ContCompact Ω)

@[simp] theorem mem_h1ContCompactSubmodule_iff {Ω : Opens E} {f : L2Omega Ω} :
    f ∈ h1ContCompactSubmodule Ω ↔
      ∃ u : W1p volume Ω 2, u ∈ Analysis.h1ContCompact Ω ∧ W1p.value u = f := by
  change (∃ u : W1p volume Ω 2, u ∈ Analysis.h1ContCompact Ω ∧ TauCeti.W1p.valueL u = f) ↔ _
  simp_rw [TauCeti.W1p.valueL_apply]

/-- Every test function $\varphi \in \mathcal{D}(\Omega)$ defines an element of
`h1ContCompact Ω` whose representative on $\overline{\Omega}$ vanishes on $\partial\Omega$. -/
theorem testFunction_mem_h1ContCompact_and_zero_on_boundary {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ∃ hmem : W1p.ofTestFunctionₗ volume Ω 2 φ ∈ Analysis.h1ContCompact Ω,
      ∀ z : Boundary Ω,
        Analysis.contCompactRep Ω ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, hmem⟩
          ⟨z.1, frontier_subset_closure z.2⟩ = 0 := by
  have hcpt : HasCompactSupport (fun y : closure (Ω : Set E) ↦ (φ : E → ℝ) y) :=
    φ.hasCompactSupport.comp_isClosedEmbedding isClosed_closure.isClosedEmbedding_subtypeVal
  let g : C_c(closure (Ω : Set E), ℝ) :=
    ⟨⟨fun y ↦ (φ : E → ℝ) y, φ.contDiff.continuous.comp continuous_subtype_val⟩, hcpt⟩
  have hae : ⇑(W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) =ᵐ[volume.restrict (Ω : Set E)]
      Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0 := by
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) φ,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, Subtype.val_injective.extend_apply _ _ ⟨x, subset_closure hxΩ⟩]; rfl
  have hmem : W1p.ofTestFunctionₗ volume Ω 2 φ ∈ Analysis.h1ContCompact Ω :=
    Analysis.mem_h1ContCompact_iff.mpr ⟨g, hae⟩
  refine ⟨hmem, fun z ↦ ?_⟩
  rw [Analysis.contCompactRep_eq_of_ae ⟨_, hmem⟩ hae]
  change (φ : E → ℝ) z.1 = 0
  refine image_eq_zero_of_notMem_tsupport fun hts ↦ ?_
  let x : E := z.1
  have hfr : x ∈ frontier (Ω : Set E) := z.2
  rw [Ω.isOpen.frontier_eq] at hfr
  exact hfr.2 (φ.tsupport_subset hts)

/-- The image of $\mathcal{D}(\Omega)$ in $L^2(\Omega)$ is dense. -/
theorem dense_range_testFunction_l2 (Ω : Opens E) :
    Dense (Set.range fun φ : 𝓓(Ω, ℝ) ↦ W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) := by
  intro f; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp
    (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω) f) (ε / 2) (half_pos hε)
  have hu_cl : (u : W1p volume Ω 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact u.2
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp hu_cl (ε / 2) (half_pos hε)
  refine ⟨W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ), ⟨φ, rfl⟩, ?_⟩
  calc dist f (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ))
      ≤ dist f (W1p0.valueL u) +
          dist (W1p0.valueL u) (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add hu ?_
        rw [dist_eq_norm, TauCeti.W1p0.valueL_apply, ← TauCeti.W1p.valueL_apply,
          ← TauCeti.W1p.valueL_apply, ← map_sub, TauCeti.W1p.valueL_apply]
        rw [dist_eq_norm] at hφ
        exact (TauCeti.W1p.norm_value_le _).trans_lt hφ
    _ = ε := add_halves ε

/-- Continuous boundary trace of $u \in H^1(\Omega) \cap C_c(\overline{\Omega})$ on
$\partial\Omega$. -/
def contBoundaryTrace (Ω : Opens E) (u : Analysis.h1ContCompact Ω) (z : Boundary Ω) : ℝ :=
  Analysis.contCompactRep Ω u ⟨z.1, frontier_subset_closure z.2⟩

@[simp] theorem contBoundaryTrace_apply (Ω : Opens E) (u : Analysis.h1ContCompact Ω)
    (z : Boundary Ω) :
    contBoundaryTrace Ω u z = Analysis.contCompactRep Ω u ⟨z.1, frontier_subset_closure z.2⟩ :=
  by rfl

theorem continuous_contBoundaryTrace (Ω : Opens E) (u : Analysis.h1ContCompact Ω) :
    Continuous (contBoundaryTrace Ω u) :=
  (Analysis.contCompactRep Ω u).continuous.comp
    (Continuous.subtype_mk continuous_subtype_val _)

theorem measurable_contBoundaryTrace (Ω : Opens E) (u : Analysis.h1ContCompact Ω) :
    Measurable (contBoundaryTrace Ω u) :=
  (continuous_contBoundaryTrace Ω u).measurable

@[simp] theorem contBoundaryTrace_zero (Ω : Opens E) :
    contBoundaryTrace Ω 0 = 0 := by
  ext z; simp [contBoundaryTrace]

@[simp] theorem contBoundaryTrace_add (Ω : Opens E) (u v : Analysis.h1ContCompact Ω) :
    contBoundaryTrace Ω (u + v) = contBoundaryTrace Ω u + contBoundaryTrace Ω v := by
  ext z; simp [contBoundaryTrace]

@[simp] theorem contBoundaryTrace_smul (Ω : Opens E) (c : ℝ) (u : Analysis.h1ContCompact Ω) :
    contBoundaryTrace Ω (c • u) = c • contBoundaryTrace Ω u := by
  ext z; simp [contBoundaryTrace]

@[simp] theorem contBoundaryTrace_sub (Ω : Opens E) (u v : Analysis.h1ContCompact Ω) :
    contBoundaryTrace Ω (u - v) = contBoundaryTrace Ω u - contBoundaryTrace Ω v := by
  ext z; simp [contBoundaryTrace]

/-- Continuous off-diagonal jump $[u](x, y) = u(x) - u(y)$ for
$u \in H^1(\Omega) \cap C_c(\overline{\Omega})$. -/
def contJump (Ω : Opens E) (u : Analysis.h1ContCompact Ω) (q : OffDiagBoundary Ω) : ℝ :=
  contBoundaryTrace Ω u q.1.1 - contBoundaryTrace Ω u q.1.2

@[simp] theorem contJump_apply (Ω : Opens E) (u : Analysis.h1ContCompact Ω)
    (q : OffDiagBoundary Ω) :
    contJump Ω u q = contBoundaryTrace Ω u q.1.1 - contBoundaryTrace Ω u q.1.2 := by rfl

theorem continuous_contJump (Ω : Opens E) (u : Analysis.h1ContCompact Ω) :
    Continuous (contJump Ω u) :=
  ((continuous_contBoundaryTrace Ω u).comp (continuous_fst.comp continuous_subtype_val)).sub
    ((continuous_contBoundaryTrace Ω u).comp (continuous_snd.comp continuous_subtype_val))

theorem measurable_contJump (Ω : Opens E) (u : Analysis.h1ContCompact Ω) :
    Measurable (contJump Ω u) :=
  (continuous_contJump Ω u).measurable

@[simp] theorem contJump_zero (Ω : Opens E) : contJump Ω 0 = 0 := by
  ext q; simp [contJump]

@[simp] theorem contJump_add (Ω : Opens E) (u v : Analysis.h1ContCompact Ω) :
    contJump Ω (u + v) = contJump Ω u + contJump Ω v := by
  ext q; simp [contJump]; ring

@[simp] theorem contJump_smul (Ω : Opens E) (c : ℝ) (u : Analysis.h1ContCompact Ω) :
    contJump Ω (c • u) = c • contJump Ω u := by
  ext q; simp [contJump]; ring

@[simp] theorem contJump_sub (Ω : Opens E) (u v : Analysis.h1ContCompact Ω) :
    contJump Ω (u - v) = contJump Ω u - contJump Ω v := by
  ext q; simp [contJump]; ring

/-- Borel measurable r.q.c. boundary trace $\tilde{u}|_{\partial\Omega}$ for
$u \in \widetilde{H}^1(\Omega)$. -/
def rqcBoundaryTrace (Ω : Opens E) (u : Analysis.h1Tilde Ω) (z : Boundary Ω) : ℝ :=
  Analysis.rqcRep Ω u z.1

@[simp] theorem rqcBoundaryTrace_apply (Ω : Opens E) (u : Analysis.h1Tilde Ω) (z : Boundary Ω) :
    rqcBoundaryTrace Ω u z = Analysis.rqcRep Ω u z.1 := by rfl

theorem measurable_rqcBoundaryTrace (Ω : Opens E) (u : Analysis.h1Tilde Ω) :
    Measurable (rqcBoundaryTrace Ω u) :=
  (Analysis.measurable_rqcRep Ω u).comp measurable_subtype_coe

/-- Borel measurable off-diagonal jump $[\tilde{u}](x, y) = \tilde{u}(x) - \tilde{u}(y)$ for
$u \in \widetilde{H}^1(\Omega)$. -/
def rqcJump (Ω : Opens E) (u : Analysis.h1Tilde Ω) (q : OffDiagBoundary Ω) : ℝ :=
  rqcBoundaryTrace Ω u q.1.1 - rqcBoundaryTrace Ω u q.1.2

@[simp] theorem rqcJump_apply (Ω : Opens E) (u : Analysis.h1Tilde Ω) (q : OffDiagBoundary Ω) :
    rqcJump Ω u q = rqcBoundaryTrace Ω u q.1.1 - rqcBoundaryTrace Ω u q.1.2 := by rfl

theorem measurable_rqcJump (Ω : Opens E) (u : Analysis.h1Tilde Ω) :
    Measurable (rqcJump Ω u) :=
  ((measurable_rqcBoundaryTrace Ω u).comp (measurable_fst.comp measurable_subtype_coe)).sub
    ((measurable_rqcBoundaryTrace Ω u).comp (measurable_snd.comp measurable_subtype_coe))

theorem rqcBoundaryTrace_eq_cont_rqe {Ω : Opens E} (u : Analysis.h1ContCompact Ω) :
    Analysis.RelQuasiEverywhere Ω (fun x ↦ ∀ hx : x ∈ frontier (Ω : Set E),
      Analysis.rqcRep Ω ⟨(u : W1p volume Ω 2), Analysis.h1ContCompact_le_h1Tilde Ω u.2⟩ x =
        contBoundaryTrace Ω u ⟨x, hx⟩) := by
  refine Analysis.relQuasiEverywhere_mono (fun x _ ⟨_, heq⟩ hxfr ↦ heq)
    (Analysis.rqcRep_eq_contCompactRep u)

end SobolevSubspaces

end Papers.arxiv_2105_05169

end
