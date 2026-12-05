module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MatsubaraSum
public import Papers.arxiv_2111_00908.Defs

/-!
# Shared Many-Body Propagators, Vertices, and Magnon-Phonon Self-Energy Kernels

Cross-section definitions and evaluation APIs connecting the formal Schwinger-Hedin equations
(Sec. II), the iterative low-energy spin-flip expansion and two-point contraction (Sec. III.A-C),
the phonon-mediated magnon self-energy (Sec. III.D), and the three-dimensional isotropic model
(Sec. IV) of Sjöstrand and Aryasetiawan (`arXiv:2111.00908v1`). All results in this module are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».IsSpinDiagonal`, `inducedFieldFromScreening`,
  `correlatedInducedField`: spin-diagonality predicate on two-point Green's functions and induced
  spin-dependent two-point potentials in terms of the inverse screening tensor $\mathcal{S}^{-1}$
  and the screened collective four-point interaction $\mathcal{W}$.
* `Papers.«arxiv-2111.00908».hubbardSpinVertex`, `hubbardLocalKernel`: instantaneous orbital-local
  crossing-symmetric interaction vertex $\mathcal{U}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(1)$
  and four-point spacetime kernel.
* `Papers.«arxiv-2111.00908».avgLocalGreen`, `renormSusceptRatio`,
  `spinFlipSelfEnergyMatsubara`: Brillouin-zone local Green's function average
  $\overline{\mathcal{G}}_\sigma$, Dyson susceptibility ratio $r / (1 - r \Delta)$, and momentum-
  Matsubara two-point spin-flip vertex $\Delta^{\downarrow \uparrow}_{\downarrow \uparrow}$.
* `Papers.«arxiv-2111.00908».adiabaticPhononPropagator`, `fockMagnonPropagator`,
  `retardedMagnonPhononKernel`, `retardedMagnonPhononCoupling`: bare phonon and Fock magnon
  propagators and the retarded magnon-phonon coupling integral.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. II.C, II.E & II.F: induced field `\label{inducedfield}`, Hartree-Fock
  plus $\mathcal{W}$-correlation decomposition `\label{ind}`, and spin-diagonal absence of
  spin-orbit coupling.
* `arXiv:2111.00908v1`, Sec. III.A & III.C: low-energy Hubbard replacement `\label{eqv199}` and
  `\label{eqU20}`, local Green's function `\label{finalG}`, renormalized magnon susceptibility
  `\label{eqgreatnew2}`, and Matsubara spin-flip correction `\label{najsestnew3}`.
* `arXiv:2111.00908v1`, Sec. III.D: adiabatic phonon propagator `\label{phonon}`, Fock magnon
  propagator `\label{magnon}`, and retarded magnon-phonon coupling `\label{najsestnew5}`.
-/

public section

namespace Papers.arxiv_2111_00908

open Matrix Complex MeasureTheory

/-! ### 1. Induced Fields in the Screening and Collective-W Representations -/

/-- Predicate stating that a two-point Green's function $\mathcal{G}$ vanishes for all
spin-offdiagonal pairs $\sigma_1 \neq \sigma_2$ (absence of spin-orbit coupling). -/
def IsSpinDiagonal {X : Type*} (G : TwoPointField X) : Prop :=
  ∀ x₁ x₂ : X, ∀ σ₁ σ₂ : Spin, σ₁ ≠ σ₂ → G (x₁, σ₁) (x₂, σ₂) = 0

theorem isSpinDiagonal_def {X : Type*} (G : TwoPointField X) :
    IsSpinDiagonal G ↔ ∀ x₁ x₂ : X, ∀ σ₁ σ₂ : Spin, σ₁ ≠ σ₂ → G (x₁, σ₁) (x₂, σ₂) = 0 :=
  Iff.rfl

@[simp]
theorem isSpinDiagonal_zero {X : Type*} : IsSpinDiagonal (0 : TwoPointField X) :=
  fun _ _ _ _ _ ↦ rfl

/-- Induced two-point spin potential expressed in terms of the inverse screening tensor
$\mathcal{S}^{-1} = \delta \varphi^{\mathrm{tot}} / \delta \varphi^{\mathrm{ext}}$
(`\label{inducedfield}`). -/
def inducedFieldFromScreening {X : Type*} [Fintype X]
    (v Sinv : FourPointKernel X) (G : TwoPointField X) : TwoPointField X :=
  Matrix.of fun ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ ↦
    (∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
      v ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) * G (x₃, σ₃) (x₄, σ₄)) -
    (∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
      ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
        v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
          G (x₃, σ₃) (x₆, σ₆) *
          Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄)))

theorem inducedFieldFromScreening_def {X : Type*} [Fintype X]
    (v Sinv : FourPointKernel X) (G : TwoPointField X) :
    inducedFieldFromScreening v Sinv G =
      Matrix.of fun ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ ↦
        (∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
          v ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) * G (x₃, σ₃) (x₄, σ₄)) -
        (∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
          ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
            v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
              G (x₃, σ₃) (x₆, σ₆) *
              Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄))) :=
  (rfl)

@[simp]
theorem inducedFieldFromScreening_apply {X : Type*} [Fintype X]
    (v Sinv : FourPointKernel X) (G : TwoPointField X) (x₁ x₂ : X) (σ₁ σ₂ : Spin) :
    inducedFieldFromScreening v Sinv G (x₁, σ₁) (x₂, σ₂) =
      (∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
        v ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) * G (x₃, σ₃) (x₄, σ₄)) -
      (∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
        ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
          v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
            G (x₃, σ₃) (x₆, σ₆) *
            Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄))) :=
  (rfl)

/-- Induced two-point spin potential decomposed into the factor-of-$2$ Hartree-Fock term and the
screened collective four-point correlation term in $\mathcal{W}$ (`\label{ind}`). -/
def correlatedInducedField {X : Type*} [Fintype X]
    (v W : FourPointKernel X) (G : TwoPointField X) : TwoPointField X :=
  Matrix.of fun ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ ↦
    (2 : ℂ) * (∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
      v ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) * G (x₃, σ₃) (x₄, σ₄)) -
    (∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
      ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
        v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
          G (x₃, σ₃) (x₆, σ₆) * G (x₇, σ₇) (x₅, σ₅) * G (x₄, σ₄) (x₈, σ₈) *
          W ((x₆, σ₆), (x₂, σ₂)) ((x₇, σ₇), (x₈, σ₈)))

theorem correlatedInducedField_def {X : Type*} [Fintype X]
    (v W : FourPointKernel X) (G : TwoPointField X) :
    correlatedInducedField v W G =
      Matrix.of fun ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ ↦
        (2 : ℂ) * (∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
          v ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) * G (x₃, σ₃) (x₄, σ₄)) -
        (∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
          ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
            v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
              G (x₃, σ₃) (x₆, σ₆) * G (x₇, σ₇) (x₅, σ₅) * G (x₄, σ₄) (x₈, σ₈) *
              W ((x₆, σ₆), (x₂, σ₂)) ((x₇, σ₇), (x₈, σ₈))) :=
  (rfl)

@[simp]
theorem correlatedInducedField_apply {X : Type*} [Fintype X]
    (v W : FourPointKernel X) (G : TwoPointField X) (x₁ x₂ : X) (σ₁ σ₂ : Spin) :
    correlatedInducedField v W G (x₁, σ₁) (x₂, σ₂) =
      (2 : ℂ) * (∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
        v ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) * G (x₃, σ₃) (x₄, σ₄)) -
      (∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
        ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
          v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
            G (x₃, σ₃) (x₆, σ₆) * G (x₇, σ₇) (x₅, σ₅) * G (x₄, σ₄) (x₈, σ₈) *
            W ((x₆, σ₆), (x₂, σ₂)) ((x₇, σ₇), (x₈, σ₈))) :=
  (rfl)

/-! ### 2. Low-Energy Hubbard Spin Vertex and Local Spacetime Kernel -/

/-- Local crossing-symmetric Hubbard spin vertex
$\mathcal{U}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(x)
= \frac{1}{2} \mathcal{U}(x) (\delta_{\sigma_1 \sigma_2}\delta_{\sigma_3 \sigma_4}
- \delta_{\sigma_1 \sigma_3}\delta_{\sigma_2 \sigma_4})$ (`\label{eqU20}`). -/
noncomputable def hubbardSpinVertex {X : Type*} (U : X → ℂ) (x : X)
    (σ₁ σ₂ σ₃ σ₄ : Spin) : ℂ :=
  (U x / 2) * ((if σ₁ = σ₂ ∧ σ₃ = σ₄ then 1 else 0) -
    (if σ₁ = σ₃ ∧ σ₂ = σ₄ then 1 else 0))

theorem hubbardSpinVertex_def {X : Type*} (U : X → ℂ) (x : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    hubbardSpinVertex U x σ₁ σ₂ σ₃ σ₄ =
      (U x / 2) * ((if σ₁ = σ₂ ∧ σ₃ = σ₄ then 1 else 0) -
        (if σ₁ = σ₃ ∧ σ₂ = σ₄ then 1 else 0)) :=
  (rfl)

@[simp]
theorem hubbardSpinVertex_down_up_down_up {X : Type*} (U : X → ℂ) (x : X) :
    hubbardSpinVertex U x spinDown spinUp spinDown spinUp = -(U x / 2) := by
  simp [hubbardSpinVertex, spinDown_ne_spinUp]

@[simp]
theorem hubbardSpinVertex_up_down_up_down {X : Type*} (U : X → ℂ) (x : X) :
    hubbardSpinVertex U x spinUp spinDown spinUp spinDown = -(U x / 2) := by
  simp [hubbardSpinVertex, spinUp_ne_spinDown]

@[simp]
theorem hubbardSpinVertex_down_down_up_up {X : Type*} (U : X → ℂ) (x : X) :
    hubbardSpinVertex U x spinDown spinDown spinUp spinUp = U x / 2 := by
  simp [hubbardSpinVertex, spinDown_ne_spinUp]

@[simp]
theorem hubbardSpinVertex_up_up_down_down {X : Type*} (U : X → ℂ) (x : X) :
    hubbardSpinVertex U x spinUp spinUp spinDown spinDown = U x / 2 := by
  simp [hubbardSpinVertex, spinUp_ne_spinDown]

@[simp]
theorem hubbardSpinVertex_self {X : Type*} (U : X → ℂ) (x : X) (σ : Spin) :
    hubbardSpinVertex U x σ σ σ σ = 0 := by
  simp [hubbardSpinVertex]

/-- Instantaneous local four-point Hubbard kernel
$v^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(12, 34)
= \mathcal{U}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(1) \delta_{12} \delta_{23} \delta_{34}$
(`\label{eqv199}`). -/
noncomputable def hubbardLocalKernel {X : Type*} [DecidableEq X] (U : X → ℂ) : FourPointKernel X :=
  Matrix.of fun ⟨⟨x₁, σ₁⟩, ⟨x₂, σ₂⟩⟩ ⟨⟨x₃, σ₃⟩, ⟨x₄, σ₄⟩⟩ ↦
    if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then hubbardSpinVertex U x₁ σ₁ σ₂ σ₃ σ₄ else 0

theorem hubbardLocalKernel_def {X : Type*} [DecidableEq X] (U : X → ℂ) :
    hubbardLocalKernel U =
      Matrix.of fun ⟨⟨x₁, σ₁⟩, ⟨x₂, σ₂⟩⟩ ⟨⟨x₃, σ₃⟩, ⟨x₄, σ₄⟩⟩ ↦
        if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then hubbardSpinVertex U x₁ σ₁ σ₂ σ₃ σ₄ else 0 :=
  (rfl)

@[simp]
theorem hubbardLocalKernel_apply {X : Type*} [DecidableEq X] (U : X → ℂ)
    (x₁ x₂ x₃ x₄ : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    hubbardLocalKernel U ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) =
      if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then hubbardSpinVertex U x₁ σ₁ σ₂ σ₃ σ₄ else 0 :=
  (rfl)

/-! ### 3. Two-Point Contraction, Matsubara Dyson Ratio, and Magnon-Phonon Kernel -/

/-- Brillouin-zone average of the integrated single-particle Green's function
$\overline{\mathcal{G}}_\sigma = \langle (n_F^\beta(\xi_\sigma) - 1/2) / |\xi_\sigma| \rangle$
with respect to a Brillouin-zone measure `μBZ` (`\label{finalG}`). -/
noncomputable def avgLocalGreen {K : Type*} [MeasurableSpace K]
    (μBZ : Measure K) (β : ℝ) (ξ : Spin → K → ℝ) (σ : Spin) : ℝ :=
  ∫ k, (Real.fermiDistribution β (ξ σ k) - 1 / 2) / |ξ σ k| ∂μBZ

theorem avgLocalGreen_def {K : Type*} [MeasurableSpace K]
    (μBZ : Measure K) (β : ℝ) (ξ : Spin → K → ℝ) (σ : Spin) :
    avgLocalGreen μBZ β ξ σ =
      ∫ k, (Real.fermiDistribution β (ξ σ k) - 1 / 2) / |ξ σ k| ∂μBZ :=
  (rfl)

/-- Scalar Dyson ratio $r / (1 - r \Delta)$ expressing the renormalized magnon susceptibility in
momentum and Matsubara frequency space in terms of the Fock magnon susceptibility $r$ and two-point
spin-flip correction $\Delta$ (`\label{eqgreatnew2}`). -/
noncomputable def renormSusceptRatio (r Δ : ℂ) : ℂ :=
  r / (1 - r * Δ)

theorem renormSusceptRatio_def (r Δ : ℂ) :
    renormSusceptRatio r Δ = r / (1 - r * Δ) :=
  (rfl)

@[simp]
theorem renormSusceptRatio_apply (r Δ : ℂ) :
    renormSusceptRatio r Δ = r / (1 - r * Δ) :=
  (rfl)

/-- Momentum- and Matsubara-space two-point spin-flip correction
$\Delta^{\downarrow \uparrow}_{\downarrow \uparrow}(\mathbf{k}, i\omega_m)$ (`\label{najsestnew3}`)
over a finite momentum grid `Q`. -/
noncomputable def spinFlipSelfEnergyMatsubara {Q : Type*} [AddGroup Q] [Fintype Q]
    (β : ℝ) (U' : ℂ) (Gbar : Spin → ℝ)
    (WcTrans : Q → ℤ → ℂ) (WcLong : Spin → Spin → Q → ℤ → ℂ)
    (k : Q) (m : ℤ) : ℂ :=
  -U' - ((Fintype.card Q : ℂ) * (β : ℂ))⁻¹ *
    ∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin,
      (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
        ∑' n : ℤ, WcTrans (k - q) (m - n) * WcLong σ₁ σ₂ q n

theorem spinFlipSelfEnergyMatsubara_def {Q : Type*} [AddGroup Q] [Fintype Q]
    (β : ℝ) (U' : ℂ) (Gbar : Spin → ℝ)
    (WcTrans : Q → ℤ → ℂ) (WcLong : Spin → Spin → Q → ℤ → ℂ)
    (k : Q) (m : ℤ) :
    spinFlipSelfEnergyMatsubara β U' Gbar WcTrans WcLong k m =
      -U' - ((Fintype.card Q : ℂ) * (β : ℂ))⁻¹ *
        ∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin,
          (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
            ∑' n : ℤ, WcTrans (k - q) (m - n) * WcLong σ₁ σ₂ q n :=
  (rfl)

/-- Adiabatic bare phonon propagator $\mathcal{D}(\mathbf{q}, z) = 2\omega^{\mathrm{P}}_{\mathbf{q}}
/ (z^2 - (\omega^{\mathrm{P}}_{\mathbf{q}})^2)$ (`\label{phonon}`). -/
noncomputable def adiabaticPhononPropagator (ωP : ℝ) (z : ℂ) : ℂ :=
  (2 * (ωP : ℂ)) / (z ^ 2 - (ωP : ℂ) ^ 2)

theorem adiabaticPhononPropagator_def (ωP : ℝ) (z : ℂ) :
    adiabaticPhononPropagator ωP z = (2 * (ωP : ℂ)) / (z ^ 2 - (ωP : ℂ) ^ 2) :=
  (rfl)

@[simp]
theorem adiabaticPhononPropagator_apply (ωP : ℝ) (z : ℂ) :
    adiabaticPhononPropagator ωP z = (2 * (ωP : ℂ)) / (z ^ 2 - (ωP : ℂ) ^ 2) :=
  (rfl)

/-- Bare Fock magnon propagator $r^{\downarrow \uparrow}_{\downarrow \uparrow}(\mathbf{k}, z)
= (z - \omega^{\mathrm{M}}_{\mathbf{k}})^{-1}$ (`\label{magnon}`). -/
noncomputable def fockMagnonPropagator (ωM : ℝ) (z : ℂ) : ℂ :=
  (z - (ωM : ℂ))⁻¹

theorem fockMagnonPropagator_def (ωM : ℝ) (z : ℂ) :
    fockMagnonPropagator ωM z = (z - (ωM : ℂ))⁻¹ :=
  (rfl)

@[simp]
theorem fockMagnonPropagator_apply (ωM : ℝ) (z : ℂ) :
    fockMagnonPropagator ωM z = (z - (ωM : ℂ))⁻¹ :=
  (rfl)

/-- Retarded phonon-absorption plus phonon-emission two-pole kernel appearing inside the
magnon-phonon self-energy (`\label{najsestnew5}` and `\label{najsestnew6}`). -/
noncomputable def retardedMagnonPhononKernel (β ωP ωM ω η : ℝ) : ℂ :=
  ((Real.boseDistribution β ωP - Real.boseDistribution β ωM : ℝ) : ℂ) /
      ((ω : ℂ) + (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ)) +
    ((1 + Real.boseDistribution β ωP + Real.boseDistribution β ωM : ℝ) : ℂ) /
      ((ω : ℂ) - (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ))

theorem retardedMagnonPhononKernel_def (β ωP ωM ω η : ℝ) :
    retardedMagnonPhononKernel β ωP ωM ω η =
      ((Real.boseDistribution β ωP - Real.boseDistribution β ωM : ℝ) : ℂ) /
          ((ω : ℂ) + (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ)) +
        ((1 + Real.boseDistribution β ωP + Real.boseDistribution β ωM : ℝ) : ℂ) /
          ((ω : ℂ) - (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ)) :=
  (rfl)

/-- Retarded magnon-phonon coupling
${\Delta_{\mathrm{MP}}^r}^{\downarrow \uparrow}_{\downarrow \uparrow}(\mathbf{k}, \omega)$
integrated over a Brillouin-zone measure `μBZ` of volume `ΩBZ` (`\label{najsestnew5}`). -/
noncomputable def retardedMagnonPhononCoupling {Q : Type*} [AddGroup Q] [MeasurableSpace Q]
    (μBZ : Measure Q) (ΩBZ U β : ℝ) (Gbar : Spin → ℝ) (g : Spin → Q → ℂ)
    (ωP ωM : Q → ℝ) (k : Q) (ω η : ℝ) : ℂ :=
  ((U : ℂ) ^ 2 / (ΩBZ : ℂ)) *
    ∫ q : Q,
      ((‖(Gbar spinUp : ℂ) * g spinUp q + (Gbar spinDown : ℂ) * g spinDown q‖ ^ 2 : ℝ) : ℂ) *
        retardedMagnonPhononKernel β (ωP q) (ωM (k - q)) ω η ∂μBZ

theorem retardedMagnonPhononCoupling_def {Q : Type*} [AddGroup Q] [MeasurableSpace Q]
    (μBZ : Measure Q) (ΩBZ U β : ℝ) (Gbar : Spin → ℝ) (g : Spin → Q → ℂ)
    (ωP ωM : Q → ℝ) (k : Q) (ω η : ℝ) :
    retardedMagnonPhononCoupling μBZ ΩBZ U β Gbar g ωP ωM k ω η =
      ((U : ℂ) ^ 2 / (ΩBZ : ℂ)) *
        ∫ q : Q,
          ((‖(Gbar spinUp : ℂ) * g spinUp q +
              (Gbar spinDown : ℂ) * g spinDown q‖ ^ 2 : ℝ) : ℂ) *
            retardedMagnonPhononKernel β (ωP q) (ωM (k - q)) ω η ∂μBZ :=
  (rfl)

end Papers.arxiv_2111_00908
