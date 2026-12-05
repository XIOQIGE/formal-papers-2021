module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Morris, Lukas J. Fiderer, Ben
   Lang, Daniel Goldwater, "Witnessing Bell violations through probabilistic negativity",
   arXiv:2105.01685 (v1), https://arxiv.org/abs/2105.01685, DOI:
   https://doi.org/10.1103/PhysRevA.105.032202. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01685.QuasiprobabilityBell
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Classical, Quantum, and No-Signalling Theories

Formalization of the three physical theories of bipartite Bell experiments—classical local
hidden-variable models, quantum Born-rule models on tensor-product Hilbert spaces, and
no-signalling conditional probability tables—together with their inclusion hierarchy
$\mathrm{Classical} \subseteq \mathrm{Quantum} \subseteq \mathrm{NoSignalling}$ and the sharp
classical CHSH bound $2$. Sharp quantum ($2\sqrt{2}$) and no-signalling ($4$) bounds and strict
separation witnesses live in `Papers.arxiv_2105_01685.QuantumAndPRBounds`.

## Main declarations

* `Papers.arxiv_2105_01685.IsClassicalCondProb`,
  `Papers.arxiv_2105_01685.IsClassicalCondProb.isCondProbDist`.
* `Papers.arxiv_2105_01685.IsHilbertPOVM`, `Papers.arxiv_2105_01685.quantumBornProb`,
  `Papers.arxiv_2105_01685.isPositive_tensorProduct_map`,
  `Papers.arxiv_2105_01685.IsQuantumCondProb`,
  `Papers.arxiv_2105_01685.IsQuantumCondProb.isCondProbDist`.
* `Papers.arxiv_2105_01685.IsNoSignalling`,
  `Papers.arxiv_2105_01685.isNoSignalling_quasiHVProb`.
* `Papers.arxiv_2105_01685.isQuantumCondProb_of_isClassicalCondProb`,
  `Papers.arxiv_2105_01685.isNoSignalling_of_isQuantumCondProb`,
  `Papers.arxiv_2105_01685.isNoSignalling_of_isClassicalCondProb`.
* `Papers.arxiv_2105_01685.abs_chshScore_le_two_of_isClassicalCondProb`,
  `Papers.arxiv_2105_01685.obeysBellInequality_two_of_isClassicalCondProb`,
  `Papers.arxiv_2105_01685.exists_isClassicalCondProb_chshScore_eq_two`.

## Source correspondence

Corresponds to Section 2 of Benjamin Morris, Lukas J. Fiderer, Ben Lang, and Daniel Goldwater,
*Witnessing Bell violations through probabilistic negativity* (`arXiv:2105.01685v1`), verified
under standard Lean axioms:
* Classical theory: Equation `\eqref{eq:classical}` and CHSH bound $X = 2$.
* Quantum theory: Equation `\eqref{eq:prob_quantum}` (POVMs and Born rule).
* No-signalling principle: Equation `\eqref{eq:cond_prob}` and hierarchy inclusions
  $\mathrm{Classical} \subseteq \mathrm{Quantum} \subseteq \mathrm{NoSignalling}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01685

open QuantumInformation ProbabilityTheory
open scoped BigOperators InnerProductSpace ComplexOrder TensorProduct

/-! ### Classical Local Hidden-Variable Models -/

/-- A bipartite conditional probability table is classical if it arises as a mixture of
$\lambda$-local conditional probability distributions against a joint nonnegative hidden-variable
probability distribution over finite hidden-variable spaces. -/
def IsClassicalCondProb {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) : Prop :=
  ∃ (ΛA ΛB : Type) (_ : Fintype ΛA) (_ : Fintype ΛB)
    (PA : XA → ΛA → YA → ℝ) (PB : XB → ΛB → YB → ℝ) (pΛ : ΛA × ΛB → ℝ),
    (∀ xA lA, IsProbDist (PA xA lA)) ∧ (∀ xB lB, IsProbDist (PB xB lB)) ∧
    IsProbDist pΛ ∧ P = quasiHVProb PA PB pΛ

/-- Definitional unfolding of `IsClassicalCondProb`. -/
lemma isClassicalCondProb_def {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) :
    IsClassicalCondProb P =
      (∃ (ΛA ΛB : Type) (_ : Fintype ΛA) (_ : Fintype ΛB)
        (PA : XA → ΛA → YA → ℝ) (PB : XB → ΛB → YB → ℝ) (pΛ : ΛA × ΛB → ℝ),
        (∀ xA lA, IsProbDist (PA xA lA)) ∧ (∀ xB lB, IsProbDist (PB xB lB)) ∧
        IsProbDist pΛ ∧ P = quasiHVProb PA PB pΛ) := by rfl

/-- Characterization of `IsClassicalCondProb`. -/
@[grind =]
lemma isClassicalCondProb_iff {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) :
    IsClassicalCondProb P ↔
      ∃ (ΛA ΛB : Type) (_ : Fintype ΛA) (_ : Fintype ΛB)
        (PA : XA → ΛA → YA → ℝ) (PB : XB → ΛB → YB → ℝ) (pΛ : ΛA × ΛB → ℝ),
        (∀ xA lA, IsProbDist (PA xA lA)) ∧ (∀ xB lB, IsProbDist (PB xB lB)) ∧
        IsProbDist pΛ ∧ P = quasiHVProb PA PB pΛ := by rfl

/-- Every classical conditional probability table is a valid conditional probability distribution.
-/
theorem IsClassicalCondProb.isCondProbDist {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsClassicalCondProb P) :
    IsCondProbDist P := by
  obtain ⟨ΛA, ΛB, _, _, PA, PB, pΛ, hPA, hPB, hpΛ, rfl⟩ := hP
  rw [quasiHVProb_isCondProbDist_iff hPA hPB (isQuasiprobability_of_isProbDist hpΛ)]
  refine fun xA xB yA yB ↦ ?_
  rw [quasiHVProb_apply]
  exact Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg ((hPA xA l.1).nonneg yA) ((hPB xB l.2).nonneg yB)) (hpΛ.nonneg l)

/-! ### Quantum POVMs, Tensor-Product Positivity, and Born Probabilities -/

/-- A finite family of linear operators on a complex inner product space is a positive
operator-valued measure (POVM) if every element is positive and their sum is the identity. -/
def IsHilbertPOVM {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Y] (M : Y → (H →ₗ[ℂ] H)) : Prop :=
  (∀ y, (M y).IsPositive) ∧ ∑ y : Y, M y = 1

/-- Definitional unfolding of `IsHilbertPOVM`. -/
lemma isHilbertPOVM_def {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Y] (M : Y → (H →ₗ[ℂ] H)) :
    IsHilbertPOVM M = ((∀ y, (M y).IsPositive) ∧ ∑ y : Y, M y = 1) := by rfl

/-- Characterization of `IsHilbertPOVM`. -/
@[grind =]
lemma isHilbertPOVM_iff {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Y] (M : Y → (H →ₗ[ℂ] H)) :
    IsHilbertPOVM M ↔ (∀ y, (M y).IsPositive) ∧ ∑ y : Y, M y = 1 := by rfl

/-- Every operator in a Hilbert-space POVM is positive. -/
lemma IsHilbertPOVM.isPositive {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Y] {M : Y → (H →ₗ[ℂ] H)} (hM : IsHilbertPOVM M) (y : Y) :
    (M y).IsPositive :=
  hM.1 y

/-- The operators in a Hilbert-space POVM sum to the identity operator. -/
lemma IsHilbertPOVM.sum_eq_one {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Y] {M : Y → (H →ₗ[ℂ] H)} (hM : IsHilbertPOVM M) :
    ∑ y : Y, M y = 1 :=
  hM.2

/-- Every operator in a Hilbert-space POVM is symmetric. -/
lemma IsHilbertPOVM.isSymmetric {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Y] {M : Y → (H →ₗ[ℂ] H)} (hM : IsHilbertPOVM M) (y : Y) :
    (M y).IsSymmetric :=
  (hM.isPositive y).isSymmetric

/-- Every finite-outcome projective measurement induces a Hilbert-space POVM. -/
theorem isHilbertPOVM_of_isProjectiveMeasurement {H Y : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype Y]
    {P : Y →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) :
    IsHilbertPOVM (fun y ↦ P y) :=
  ⟨hP.isPositive, hP.sum_univ_eq_one⟩

/-- Born-rule conditional probability table
$\mathrm{Re}\,\mathrm{Tr}\bigl[(M^{(A)}_{y_A \mid x_A} \otimes M^{(B)}_{y_B \mid x_B})\rho\bigr]$
induced by local operator families and a bipartite operator $\rho$. -/
noncomputable def quantumBornProb {XA XB YA YB HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (MA : XA → YA → (HA →ₗ[ℂ] HA)) (MB : XB → YB → (HB →ₗ[ℂ] HB))
    (ρ : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) : XA → XB → YA → YB → ℝ :=
  fun xA xB yA yB ↦
    (LinearMap.trace ℂ (HA ⊗[ℂ] HB) (TensorProduct.map (MA xA yA) (MB xB yB) * ρ)).re

/-- Definitional unfolding of `quantumBornProb`. -/
lemma quantumBornProb_def {XA XB YA YB HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (MA : XA → YA → (HA →ₗ[ℂ] HA)) (MB : XB → YB → (HB →ₗ[ℂ] HB))
    (ρ : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) :
    quantumBornProb MA MB ρ = fun xA xB yA yB ↦
      (LinearMap.trace ℂ (HA ⊗[ℂ] HB) (TensorProduct.map (MA xA yA) (MB xB yB) * ρ)).re := by
  rfl

/-- Pointwise evaluation of `quantumBornProb`. -/
@[simp]
lemma quantumBornProb_apply {XA XB YA YB HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (MA : XA → YA → (HA →ₗ[ℂ] HA)) (MB : XB → YB → (HB →ₗ[ℂ] HB))
    (ρ : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) (xA : XA) (xB : XB) (yA : YA) (yB : YB) :
    quantumBornProb MA MB ρ xA xB yA yB =
      (LinearMap.trace ℂ (HA ⊗[ℂ] HB) (TensorProduct.map (MA xA yA) (MB xB yB) * ρ)).re := by
  rfl

private lemma rankOne_tmul_rankOne {HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (u : HA) (v : HB) :
    TensorProduct.map (InnerProductSpace.rankOne ℂ u u : HA →ₗ[ℂ] HA)
        (InnerProductSpace.rankOne ℂ v v : HB →ₗ[ℂ] HB) =
      (InnerProductSpace.rankOne ℂ (u ⊗ₜ[ℂ] v) (u ⊗ₜ[ℂ] v) :
        (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) := by
  apply TensorProduct.ext'; intro x y
  change (InnerProductSpace.rankOne ℂ u u x) ⊗ₜ[ℂ] (InnerProductSpace.rankOne ℂ v v y) =
    InnerProductSpace.rankOne ℂ (u ⊗ₜ[ℂ] v) (u ⊗ₜ[ℂ] v) (x ⊗ₜ[ℂ] y)
  simp only [InnerProductSpace.rankOne_apply, TensorProduct.inner_tmul,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
  ring_nf

private lemma tensorProduct_map_sum_left {HA HB ι : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (s : Finset ι) (f : ι → HA →ₗ[ℂ] HA) (g : HB →ₗ[ℂ] HB) :
    TensorProduct.map (∑ i ∈ s, f i) g = ∑ i ∈ s, TensorProduct.map (f i) g :=
  TensorProduct.ext' fun x y ↦ by simp [LinearMap.sum_apply, TensorProduct.sum_tmul]

private lemma tensorProduct_map_sum_right {HA HB ι : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (f : HA →ₗ[ℂ] HA) (s : Finset ι) (g : ι → HB →ₗ[ℂ] HB) :
    TensorProduct.map f (∑ i ∈ s, g i) = ∑ i ∈ s, TensorProduct.map f (g i) :=
  TensorProduct.ext' fun x y ↦ by simp [LinearMap.sum_apply, TensorProduct.tmul_sum]

/-- The tensor product of two positive linear operators on finite-dimensional complex inner
product spaces is positive. -/
theorem isPositive_tensorProduct_map {HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [FiniteDimensional ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [FiniteDimensional ℂ HB]
    {A : HA →ₗ[ℂ] HA} {B : HB →ₗ[ℂ] HB} (hA : A.IsPositive) (hB : B.IsPositive) :
    (TensorProduct.map A B).IsPositive := by
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (A.isPositive_toContinuousLinearMap_iff.mpr hA)
  obtain ⟨n, v, hv⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (B.isPositive_toContinuousLinearMap_iff.mpr hB)
  have hA' : A = ∑ i : Fin m, (InnerProductSpace.rankOne ℂ (u i) (u i) : HA →ₗ[ℂ] HA) := by
    simpa using congr_arg ContinuousLinearMap.toLinearMap hu
  have hB' : B = ∑ j : Fin n, (InnerProductSpace.rankOne ℂ (v j) (v j) : HB →ₗ[ℂ] HB) := by
    simpa using congr_arg ContinuousLinearMap.toLinearMap hv
  rw [hA', hB', tensorProduct_map_sum_left]
  refine LinearMap.isPositive_sum Finset.univ fun i _ ↦ ?_
  rw [tensorProduct_map_sum_right]
  refine LinearMap.isPositive_sum Finset.univ fun j _ ↦ ?_
  rw [rankOne_tmul_rankOne]
  exact (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (InnerProductSpace.isPositive_rankOne_self (u i ⊗ₜ[ℂ] v j))

/-- For positive local operators and a positive state on finite-dimensional complex inner product
spaces, the Born trace $\mathrm{Tr}[(M_A \otimes M_B)\rho]$ has zero imaginary part. -/
theorem im_trace_tensorProduct_map_mul_eq_zero {HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [FiniteDimensional ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [FiniteDimensional ℂ HB]
    {MA : HA →ₗ[ℂ] HA} {MB : HB →ₗ[ℂ] HB} {ρ : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)}
    (hA : MA.IsPositive) (hB : MB.IsPositive) (hρ : ρ.IsPositive) :
    (LinearMap.trace ℂ (HA ⊗[ℂ] HB) (TensorProduct.map MA MB * ρ)).im = 0 :=
  im_trace_mul_eq_zero_of_isPositive (isPositive_tensorProduct_map hA hB) hρ

/-- Real-to-complex Born trace equality when the measurement operators and state are positive. -/
theorem coe_quantumBornProb_apply_of_isPositive {XA XB YA YB HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [FiniteDimensional ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [FiniteDimensional ℂ HB]
    {MA : XA → YA → (HA →ₗ[ℂ] HA)} {MB : XB → YB → (HB →ₗ[ℂ] HB)}
    {ρ : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)}
    (hA : ∀ xA yA, (MA xA yA).IsPositive) (hB : ∀ xB yB, (MB xB yB).IsPositive)
    (hρ : ρ.IsPositive) (xA : XA) (xB : XB) (yA : YA) (yB : YB) :
    (quantumBornProb MA MB ρ xA xB yA yB : ℂ) =
      LinearMap.trace ℂ (HA ⊗[ℂ] HB) (TensorProduct.map (MA xA yA) (MB xB yB) * ρ) := by
  rw [quantumBornProb_apply,
    ← Complex.re_add_im
      (LinearMap.trace ℂ (HA ⊗[ℂ] HB) (TensorProduct.map (MA xA yA) (MB xB yB) * ρ)),
    im_trace_tensorProduct_map_mul_eq_zero (hA xA yA) (hB xB yB) hρ]
  simp

/-- A bipartite conditional probability table is quantum if it is realized by the Born rule for
local Hilbert-space POVM families and a joint density operator on finite-dimensional complex inner
product spaces. -/
def IsQuantumCondProb {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) : Prop :=
  ∃ (HA HB : Type)
    (_ : NormedAddCommGroup HA) (_ : InnerProductSpace ℂ HA) (_ : FiniteDimensional ℂ HA)
    (_ : NormedAddCommGroup HB) (_ : InnerProductSpace ℂ HB) (_ : FiniteDimensional ℂ HB)
    (MA : XA → YA → (HA →ₗ[ℂ] HA)) (MB : XB → YB → (HB →ₗ[ℂ] HB))
    (ρ : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)),
    (∀ xA, IsHilbertPOVM (MA xA)) ∧ (∀ xB, IsHilbertPOVM (MB xB)) ∧
    IsDensityOperator ρ ∧ P = quantumBornProb MA MB ρ

/-- Definitional unfolding of `IsQuantumCondProb`. -/
lemma isQuantumCondProb_def {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) :
    IsQuantumCondProb P =
      (∃ (HA HB : Type)
        (_ : NormedAddCommGroup HA) (_ : InnerProductSpace ℂ HA) (_ : FiniteDimensional ℂ HA)
        (_ : NormedAddCommGroup HB) (_ : InnerProductSpace ℂ HB) (_ : FiniteDimensional ℂ HB)
        (MA : XA → YA → (HA →ₗ[ℂ] HA)) (MB : XB → YB → (HB →ₗ[ℂ] HB))
        (ρ : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)),
        (∀ xA, IsHilbertPOVM (MA xA)) ∧ (∀ xB, IsHilbertPOVM (MB xB)) ∧
        IsDensityOperator ρ ∧ P = quantumBornProb MA MB ρ) := by rfl

/-- Characterization of `IsQuantumCondProb`. -/
@[grind =]
lemma isQuantumCondProb_iff {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) :
    IsQuantumCondProb P ↔
      ∃ (HA HB : Type)
        (_ : NormedAddCommGroup HA) (_ : InnerProductSpace ℂ HA) (_ : FiniteDimensional ℂ HA)
        (_ : NormedAddCommGroup HB) (_ : InnerProductSpace ℂ HB) (_ : FiniteDimensional ℂ HB)
        (MA : XA → YA → (HA →ₗ[ℂ] HA)) (MB : XB → YB → (HB →ₗ[ℂ] HB))
        (ρ : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)),
        (∀ xA, IsHilbertPOVM (MA xA)) ∧ (∀ xB, IsHilbertPOVM (MB xB)) ∧
        IsDensityOperator ρ ∧ P = quantumBornProb MA MB ρ := by rfl

/-- Every quantum conditional probability table is a valid conditional probability distribution. -/
theorem IsQuantumCondProb.isCondProbDist {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsQuantumCondProb P) :
    IsCondProbDist P := by
  obtain ⟨HA, HB, _, _, _, _, _, _, MA, MB, ρ, hMA, hMB, hρ, rfl⟩ := hP
  rw [isCondProbDist_iff]
  refine ⟨fun xA xB yA yB ↦ ?_, fun xA xB ↦ ?_⟩
  · rw [quantumBornProb_apply]
    exact re_trace_mul_nonneg_of_isPositive
      (isPositive_tensorProduct_map ((hMA xA).isPositive yA) ((hMB xB).isPositive yB))
      hρ.isPositive
  · simp_rw [quantumBornProb_apply, ← Complex.re_sum]
    have hsum :
        (∑ yA : YA, ∑ yB : YB,
          LinearMap.trace ℂ (HA ⊗[ℂ] HB) (TensorProduct.map (MA xA yA) (MB xB yB) * ρ)) = 1 := by
      simp_rw [← map_sum, ← Finset.sum_mul, ← tensorProduct_map_sum_right, (hMB xB).sum_eq_one,
        ← tensorProduct_map_sum_left, (hMA xA).sum_eq_one]
      have hid : TensorProduct.map (1 : HA →ₗ[ℂ] HA) (1 : HB →ₗ[ℂ] HB) = 1 :=
        TensorProduct.ext' fun _ _ ↦ rfl
      rw [hid, one_mul, hρ.trace_eq_one]
    rw [hsum, Complex.one_re]

/-! ### No-Signalling Principle -/

/-- A bipartite conditional probability table is no-signalling if it is a valid conditional
probability distribution whose marginal outcome distributions for each party are independent of the
other party's measurement setting. -/
def IsNoSignalling {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) : Prop :=
  IsCondProbDist P ∧
    (∀ xA xB₁ xB₂ yA, ∑ yB : YB, P xA xB₁ yA yB = ∑ yB : YB, P xA xB₂ yA yB) ∧
    (∀ xA₁ xA₂ xB yB, ∑ yA : YA, P xA₁ xB yA yB = ∑ yA : YA, P xA₂ xB yA yB)

/-- Definitional unfolding of `IsNoSignalling`. -/
lemma isNoSignalling_def {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) :
    IsNoSignalling P =
      (IsCondProbDist P ∧
        (∀ xA xB₁ xB₂ yA, ∑ yB : YB, P xA xB₁ yA yB = ∑ yB : YB, P xA xB₂ yA yB) ∧
        (∀ xA₁ xA₂ xB yB, ∑ yA : YA, P xA₁ xB yA yB = ∑ yA : YA, P xA₂ xB yA yB)) := by rfl

/-- Characterization of `IsNoSignalling`. -/
@[grind =]
lemma isNoSignalling_iff {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) :
    IsNoSignalling P ↔
      IsCondProbDist P ∧
        (∀ xA xB₁ xB₂ yA, ∑ yB : YB, P xA xB₁ yA yB = ∑ yB : YB, P xA xB₂ yA yB) ∧
        (∀ xA₁ xA₂ xB yB, ∑ yA : YA, P xA₁ xB yA yB = ∑ yA : YA, P xA₂ xB yA yB) := by rfl

/-- Every no-signalling table is a valid conditional probability distribution. -/
lemma IsNoSignalling.isCondProbDist {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsNoSignalling P) : IsCondProbDist P := hP.1

/-- Marginalizing a no-signalling table over Bob's outcomes is independent of Bob's setting. -/
lemma IsNoSignalling.sum_yb_eq {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsNoSignalling P)
    (xA : XA) (xB₁ xB₂ : XB) (yA : YA) :
    ∑ yB : YB, P xA xB₁ yA yB = ∑ yB : YB, P xA xB₂ yA yB := hP.2.1 xA xB₁ xB₂ yA

/-- Marginalizing a no-signalling table over Alice's outcomes is independent of Alice's setting. -/
lemma IsNoSignalling.sum_ya_eq {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsNoSignalling P)
    (xA₁ xA₂ : XA) (xB : XB) (yB : YB) :
    ∑ yA : YA, P xA₁ xB yA yB = ∑ yA : YA, P xA₂ xB yA yB := hP.2.2 xA₁ xA₂ xB yB

/-- Any quasiprobabilistic hidden-variable model whose observable table is a valid conditional
probability distribution satisfies the no-signalling principle. -/
theorem isNoSignalling_quasiHVProb {XA XB YA YB ΛA ΛB : Type*}
    [Fintype YA] [Fintype YB] [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → YA → ℝ} {PB : XB → ΛB → YB → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hvalid : IsCondProbDist (quasiHVProb PA PB pΛ)) :
    IsNoSignalling (quasiHVProb PA PB pΛ) := by
  have hmA (xA : XA) (xB : XB) (yA : YA) :
      ∑ yB : YB, quasiHVProb PA PB pΛ xA xB yA yB = ∑ l : ΛA × ΛB, PA xA l.1 yA * pΛ l := by
    simp_rw [quasiHVProb_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc ∑ yB : YB, PA xA l.1 yA * PB xB l.2 yB * pΛ l
        = PA xA l.1 yA * (∑ yB : YB, PB xB l.2 yB) * pΛ l := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = PA xA l.1 yA * pΛ l := by rw [(hPB xB l.2).sum_eq_one, mul_one]
  have hmB (xA : XA) (xB : XB) (yB : YB) :
      ∑ yA : YA, quasiHVProb PA PB pΛ xA xB yA yB = ∑ l : ΛA × ΛB, PB xB l.2 yB * pΛ l := by
    simp_rw [quasiHVProb_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc ∑ yA : YA, PA xA l.1 yA * PB xB l.2 yB * pΛ l
        = (∑ yA : YA, PA xA l.1 yA) * PB xB l.2 yB * pΛ l := by simp_rw [← Finset.sum_mul]
      _ = PB xB l.2 yB * pΛ l := by rw [(hPA xA l.1).sum_eq_one, one_mul]
  exact ⟨hvalid, fun xA xB₁ xB₂ yA ↦ by rw [hmA, hmA], fun xA₁ xA₂ xB yB ↦ by rw [hmB, hmB]⟩

/-- Variant of `isNoSignalling_quasiHVProb` assuming quasiprobability normalization and entrywise
nonnegativity. -/
theorem isNoSignalling_quasiHVProb_of_nonneg {XA XB YA YB ΛA ΛB : Type*}
    [Fintype YA] [Fintype YB] [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → YA → ℝ} {PB : XB → ΛB → YB → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ)
    (hnonneg : ∀ xA xB yA yB, 0 ≤ quasiHVProb PA PB pΛ xA xB yA yB) :
    IsNoSignalling (quasiHVProb PA PB pΛ) :=
  isNoSignalling_quasiHVProb hPA hPB ((quasiHVProb_isCondProbDist_iff hPA hPB hpΛ).mpr hnonneg)

/-! ### Inclusion Hierarchy: Classical ⊆ Quantum ⊆ No-Signalling -/

private noncomputable def diagPOVM {Λ Y : Type*} [Fintype Λ]
    (P : Λ → Y → ℝ) (y : Y) : EuclideanSpace ℂ Λ →ₗ[ℂ] EuclideanSpace ℂ Λ :=
  let e := EuclideanSpace.basisFun Λ ℂ
  ∑ l : Λ, (P l y : ℂ) •
    (InnerProductSpace.rankOne ℂ (e l) (e l) : EuclideanSpace ℂ Λ →ₗ[ℂ] EuclideanSpace ℂ Λ)

private lemma isHilbertPOVM_diagPOVM {Λ Y : Type*} [Fintype Λ] [Fintype Y]
    {P : Λ → Y → ℝ} (hP : ∀ l, IsProbDist (P l)) :
    IsHilbertPOVM (diagPOVM P) := by
  classical
  let e := EuclideanSpace.basisFun Λ ℂ
  refine ⟨fun y ↦ LinearMap.isPositive_sum Finset.univ fun l _ ↦ ?_, ?_⟩
  · exact (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self (e l)) |>.smul_of_nonneg
      (Complex.zero_le_real.mpr ((hP l).nonneg y))
  · apply LinearMap.ext; intro v
    simp only [diagPOVM, LinearMap.sum_apply, LinearMap.smul_apply, one_apply_eq_self]
    rw [Finset.sum_comm]
    calc ∑ l : Λ, ∑ y : Y, (P l y : ℂ) •
          ((InnerProductSpace.rankOne ℂ (e l) (e l) : _ →ₗ[ℂ] _) v)
        = ∑ l : Λ, (∑ y : Y, (P l y : ℂ)) •
            ((InnerProductSpace.rankOne ℂ (e l) (e l) : _ →ₗ[ℂ] _) v) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_smul]
      _ = ∑ l : Λ, ⟪e l, v⟫_ℂ • e l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have h1 : (∑ y : Y, (P l y : ℂ)) = 1 := by exact_mod_cast (hP l).sum_eq_one
          rw [h1, one_smul]; rfl
      _ = v := e.sum_repr' v

private lemma diagPOVM_apply_basis {Λ Y : Type*} [Fintype Λ]
    (P : Λ → Y → ℝ) (y : Y) (l : Λ) :
    diagPOVM P y (EuclideanSpace.basisFun Λ ℂ l) =
      (P l y : ℂ) • EuclideanSpace.basisFun Λ ℂ l := by
  classical
  let e := EuclideanSpace.basisFun Λ ℂ
  simp only [diagPOVM, LinearMap.sum_apply, LinearMap.smul_apply]
  change ∑ i : Λ, (P i y : ℂ) • (⟪e i, e l⟫_ℂ • e i) = (P l y : ℂ) • e l
  rw [Finset.sum_eq_single l
    (fun i _ hi ↦ by simp [orthonormal_iff_ite.mp e.orthonormal i l, hi])
    (fun h ↦ False.elim (h (Finset.mem_univ l)))]
  simp

/-- Every classical conditional probability table can be realized by a quantum model via diagonal
POVMs and a diagonal density operator on `EuclideanSpace ℂ ΛA ⊗[ℂ] EuclideanSpace ℂ ΛB`. -/
theorem isQuantumCondProb_of_isClassicalCondProb {XA XB YA YB : Type*}
    [Fintype YA] [Fintype YB] {P : XA → XB → YA → YB → ℝ} (hP : IsClassicalCondProb P) :
    IsQuantumCondProb P := by
  classical
  obtain ⟨ΛA, ΛB, _, _, PA, PB, pΛ, hPA, hPB, hpΛ, rfl⟩ := hP
  let HA := EuclideanSpace ℂ ΛA
  let HB := EuclideanSpace ℂ ΛB
  let eA := EuclideanSpace.basisFun ΛA ℂ
  let eB := EuclideanSpace.basisFun ΛB ℂ
  let MA : XA → YA → (HA →ₗ[ℂ] HA) := fun xA ↦ diagPOVM (PA xA)
  let MB : XB → YB → (HB →ₗ[ℂ] HB) := fun xB ↦ diagPOVM (PB xB)
  let ρ : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB) :=
    ∑ l : ΛA × ΛB, (pΛ l : ℂ) •
      (InnerProductSpace.rankOne ℂ (eA l.1 ⊗ₜ[ℂ] eB l.2) (eA l.1 ⊗ₜ[ℂ] eB l.2) :
        (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB))
  have hρ : IsDensityOperator ρ := by
    rw [isDensityOperator_iff]
    refine ⟨LinearMap.isPositive_sum Finset.univ fun l _ ↦ ?_, ?_⟩
    · exact (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
        (InnerProductSpace.isPositive_rankOne_self (eA l.1 ⊗ₜ[ℂ] eB l.2)) |>.smul_of_nonneg
        (Complex.zero_le_real.mpr (hpΛ.nonneg l))
    · simp only [ρ, map_sum, map_smul, smul_eq_mul, trace_rankOne_self_eq_norm_sq,
        TensorProduct.norm_tmul, eA.orthonormal.norm_eq_one, eB.orthonormal.norm_eq_one,
        mul_one, Complex.ofReal_one, one_pow]
      exact_mod_cast hpΛ.sum_eq_one
  refine ⟨HA, HB, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, MA, MB, ρ, fun xA ↦ isHilbertPOVM_diagPOVM (hPA xA),
    fun xB ↦ isHilbertPOVM_diagPOVM (hPB xB), hρ, ?_⟩
  funext xA xB yA yB
  rw [quasiHVProb_apply, quantumBornProb_apply]
  have htr :
      LinearMap.trace ℂ (HA ⊗[ℂ] HB) (TensorProduct.map (MA xA yA) (MB xB yB) * ρ) =
        ∑ l : ΛA × ΛB, ((PA xA l.1 yA * PB xB l.2 yB * pΛ l : ℝ) : ℂ) := by
    simp only [ρ, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      trace_mul_rankOne_self]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change (pΛ l : ℂ) *
      ⟪eA l.1 ⊗ₜ[ℂ] eB l.2,
        (diagPOVM (PA xA) yA (EuclideanSpace.basisFun ΛA ℂ l.1)) ⊗ₜ[ℂ]
          (diagPOVM (PB xB) yB (EuclideanSpace.basisFun ΛB ℂ l.2))⟫_ℂ = _
    rw [diagPOVM_apply_basis, diagPOVM_apply_basis]
    simp only [eA, eB, TensorProduct.inner_tmul, inner_smul_right,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun ΛA ℂ).orthonormal l.1 l.1,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun ΛB ℂ).orthonormal l.2 l.2,
      ↓reduceIte, mul_one]
    push_cast; ring
  rw [htr, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (Complex.ofReal_re _).symm

/-- Every quantum conditional probability table satisfies the no-signalling principle. -/
theorem isNoSignalling_of_isQuantumCondProb {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsQuantumCondProb P) :
    IsNoSignalling P := by
  have hvalid : IsCondProbDist P := hP.isCondProbDist
  obtain ⟨HA, HB, _, _, _, _, _, _, MA, MB, ρ, hMA, hMB, _, rfl⟩ := hP
  refine ⟨hvalid, fun xA xB₁ xB₂ yA ↦ ?_, fun xA₁ xA₂ xB yB ↦ ?_⟩
  · have hm (xB : XB) :
        ∑ yB : YB, quantumBornProb MA MB ρ xA xB yA yB =
          (LinearMap.trace ℂ (HA ⊗[ℂ] HB)
            (TensorProduct.map (MA xA yA) (1 : HB →ₗ[ℂ] HB) * ρ)).re := by
      simp_rw [quantumBornProb_apply, ← Complex.re_sum, ← map_sum, ← Finset.sum_mul,
        ← tensorProduct_map_sum_right, (hMB xB).sum_eq_one]
    rw [hm xB₁, hm xB₂]
  · have hm (xA : XA) :
        ∑ yA : YA, quantumBornProb MA MB ρ xA xB yA yB =
          (LinearMap.trace ℂ (HA ⊗[ℂ] HB)
            (TensorProduct.map (1 : HA →ₗ[ℂ] HA) (MB xB yB) * ρ)).re := by
      simp_rw [quantumBornProb_apply, ← Complex.re_sum, ← map_sum, ← Finset.sum_mul,
        ← tensorProduct_map_sum_left, (hMA xA).sum_eq_one]
    rw [hm xA₁, hm xA₂]

/-- Every classical conditional probability table satisfies the no-signalling principle. -/
theorem isNoSignalling_of_isClassicalCondProb {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsClassicalCondProb P) :
    IsNoSignalling P :=
  isNoSignalling_of_isQuantumCondProb (isQuantumCondProb_of_isClassicalCondProb hP)

/-! ### Classical CHSH Bound $2$ -/

/-- Every classical conditional probability table obeys the CHSH bound
$\lvert E(0,0) - E(0,1) + E(1,0) + E(1,1) \rvert \le 2$. -/
theorem abs_chshScore_le_two_of_isClassicalCondProb {P : Fin 2 → Fin 2 → Bool → Bool → ℝ}
    (hP : IsClassicalCondProb P) : |chshScore (bellCorrelation P)| ≤ 2 := by
  obtain ⟨ΛA, ΛB, _, _, PA, PB, pΛ, hPA, hPB, hpΛ, rfl⟩ := hP
  have hle := abs_chshScore_le_two_add_chshWitnessStd hPA hPB (isQuasiprobability_of_isProbDist hpΛ)
  have h0 : chshWitnessStd PA PB pΛ = 0 :=
    (isNegativityWitness_iff _).mp (isNegativityWitness_chshWitnessStd PA PB) pΛ hpΛ
  linarith

/-- Every classical conditional probability table obeys the Bell inequality with bound $2$. -/
theorem obeysBellInequality_two_of_isClassicalCondProb {P : Fin 2 → Fin 2 → Bool → Bool → ℝ}
    (hP : IsClassicalCondProb P) : ObeysBellInequality P 2 :=
  (obeysBellInequality_iff P 2).mpr ⟨by norm_num, abs_chshScore_le_two_of_isClassicalCondProb hP⟩

/-- There exists a classical conditional probability table achieving CHSH score $2$. -/
theorem exists_isClassicalCondProb_chshScore_eq_two :
    ∃ P : Fin 2 → Fin 2 → Bool → Bool → ℝ,
      IsClassicalCondProb P ∧ chshScore (bellCorrelation P) = 2 := by
  let detTrue : Bool → ℝ := fun y ↦ if y then 1 else 0
  let PA : Fin 2 → Unit → Bool → ℝ := fun _ _ ↦ detTrue
  let PB : Fin 2 → Unit → Bool → ℝ := fun _ _ ↦ detTrue
  let pΛ : Unit × Unit → ℝ := fun _ ↦ 1
  have hdet : IsProbDist detTrue :=
    isProbDist_iff.mpr ⟨fun y ↦ by cases y <;> simp [detTrue], by simp [detTrue]⟩
  have hpΛ : IsProbDist pΛ :=
    isProbDist_iff.mpr ⟨fun _ ↦ by simp [pΛ], by simp [pΛ]⟩
  refine ⟨quasiHVProb PA PB pΛ,
    ⟨Unit, Unit, inferInstance, inferInstance, PA, PB, pΛ, fun _ _ ↦ hdet, fun _ _ ↦ hdet,
      hpΛ, rfl⟩, ?_⟩
  rw [chshScore_def]
  have hE (xA xB : Fin 2) : bellCorrelation (quasiHVProb PA PB pΛ) xA xB = 1 := by
    rw [bellCorrelation_quasiHVProb]
    simp [localExpectation_apply, PA, PB, detTrue, pΛ]
  rw [hE 0 0, hE 0 1, hE 1 0, hE 1 1]; norm_num

end Papers.arxiv_2105_01685
