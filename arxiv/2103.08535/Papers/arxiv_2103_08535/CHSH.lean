module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mnacho Echenim, Mehdi Mhalla, "Quantum
   projective measurements and the CHSH inequality in Isabelle/HOL", arXiv:2103.08535,
   https://arxiv.org/abs/2103.08535. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2103_08535.ProjectiveMeasurements

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The CHSH inequality and impossibility of local hidden variables (`arXiv:2103.08535`, Section 4)

This module formalizes Section 4 of Mnacho Echenim and Mehdi Mhalla, "Quantum projective
measurements and the CHSH inequality in Isabelle/HOL" (`arXiv:2103.08535`): the measure-theoretic
CHSH inequality on arbitrary probability spaces under almost-everywhere bounds, the local
hidden-variable (LHV) framework, the quantum expectation bridge (`sum-qt-expect`), the Bell-state
observable expectations, and the contradiction `no-lhv` refuting local hidden-variable models for
quantum mechanics, together with non-vacuity and sharpness witnesses.

## Main definitions

* `Papers.arxiv_2103_08535.IsPosRV`, `IsPrvSum`, `IsLHV`: positive random variables,
  almost-sure spectral probability partitions, and local hidden-variable models
  (`pos-rv`, `prv-sum`, `lhv` in `main.tex:537-551`).
* `Papers.arxiv_2103_08535.quantumExpect`, `qtExpect`: quantum expectation value `Tr(A * ρ)`
  and the LHV expectation random variable (`qt-expect` in `main.tex:556-562`).
* `Papers.arxiv_2103_08535.rhoCHSH`, `obsZ`, `obsX`, `obsXpZ`, `obsZmX`, `obsZI`, `obsXI`,
  `obsIXpZ`, `obsIZmX`: the Bell singlet state `|Ψ⁻⟩⟨Ψ⁻|` and CHSH bipartite observables
  (`main.tex:583-598`).

## Main results

* `chsh_expect`: the measure-theoretic CHSH inequality (`main.tex:517-531`), plus sharpness
  witness `chsh_expect_sharp`.
* `sum_qtExpect`: `E[(qtExpect A X) * (qtExpect B Y)] = Tr(A * B * ρ)` under `IsLHV`
  (`sum-qt-expect` in `main.tex:566-571`).
* `zI_iXpZ_chsh`, `xI_iXpZ_chsh`, `xI_iZmX_chsh`, `zI_iZmX_chsh`: exact CHSH correlations
  `± 1 / √2` (`main.tex:601-613`).
* `no_lhv`: contradiction from the four simultaneous `IsLHV` hypotheses on `rhoCHSH`
  (`main.tex:617-623`).
* `isLHV_separable_joint_witness`, `isLHV_rhoCHSH_single_pair_witness`: non-vacuity witnesses
  showing all four `IsLHV` hypotheses hold simultaneously for a separable state and each single
  pair holds for `rhoCHSH`.
-/

public section

namespace Papers.arxiv_2103_08535

open Matrix Finset MeasureTheory Cslib.Quantum
open scoped Kronecker ComplexOrder ENNReal

/-! ### Measure-theoretic CHSH inequality (`main.tex:517-531`) -/

/-- Pointwise algebraic CHSH bound: if `|a₀|, |a₁|, |b₀|, |b₁| ≤ 1`, then
`|a₁ * b₀ + a₀ * b₁ + a₁ * b₁ - a₀ * b₀| ≤ 2`. -/
theorem abs_chsh_combo_le_two {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |a₁ * b₀ + a₀ * b₁ + a₁ * b₁ - a₀ * b₀| ≤ 2 := by
  have hfact :
      a₁ * b₀ + a₀ * b₁ + a₁ * b₁ - a₀ * b₀ = a₁ * (b₀ + b₁) + a₀ * (b₁ - b₀) := by ring
  rw [hfact]
  have htri : |a₁ * (b₀ + b₁) + a₀ * (b₁ - b₀)| ≤ |b₀ + b₁| + |b₁ - b₀| := by
    calc
      |a₁ * (b₀ + b₁) + a₀ * (b₁ - b₀)|
        ≤ |a₁ * (b₀ + b₁)| + |a₀ * (b₁ - b₀)| := abs_add_le _ _
      _ = |a₁| * |b₀ + b₁| + |a₀| * |b₁ - b₀| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |b₀ + b₁| + 1 * |b₁ - b₀| := by gcongr
      _ = |b₀ + b₁| + |b₁ - b₀| := by ring
  have hb : |b₀ + b₁| + |b₁ - b₀| ≤ 2 := by
    rw [abs_le] at hb₀ hb₁
    rcases le_or_gt 0 (b₀ + b₁) with h1 | h1 <;> rcases le_or_gt 0 (b₁ - b₀) with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonneg h1, abs_of_neg h2]; linarith
    · rw [abs_of_neg h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_neg h1, abs_of_neg h2]; linarith
  exact htri.trans hb

/-- Lemma `chsh-expect` (`main.tex:517-531`): on any probability space, four random variables
bounded in `[-1, 1]` almost everywhere with integrable pairwise products satisfy
`|E[A₁·B₀] + E[A₀·B₁] + E[A₁·B₁] - E[A₀·B₀]| ≤ 2`. -/
theorem chsh_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ B₀ B₁ : Ω → ℝ}
    (hA₀ : ∀ᵐ x ∂μ, |A₀ x| ≤ 1) (hA₁ : ∀ᵐ x ∂μ, |A₁ x| ≤ 1)
    (hB₀ : ∀ᵐ x ∂μ, |B₀ x| ≤ 1) (hB₁ : ∀ᵐ x ∂μ, |B₁ x| ≤ 1)
    (hi₀₀ : Integrable (fun x => A₀ x * B₀ x) μ)
    (hi₀₁ : Integrable (fun x => A₀ x * B₁ x) μ)
    (hi₁₀ : Integrable (fun x => A₁ x * B₀ x) μ)
    (hi₁₁ : Integrable (fun x => A₁ x * B₁ x) μ) :
    |(∫ x, A₁ x * B₀ x ∂μ) + (∫ x, A₀ x * B₁ x ∂μ) + (∫ x, A₁ x * B₁ x ∂μ) -
      (∫ x, A₀ x * B₀ x ∂μ)| ≤ 2 := by
  have hi1 : Integrable (fun x => A₁ x * B₀ x + A₀ x * B₁ x) μ := hi₁₀.add hi₀₁
  have hi2 : Integrable (fun x => A₁ x * B₀ x + A₀ x * B₁ x + A₁ x * B₁ x) μ := hi1.add hi₁₁
  have hi3 : Integrable
      (fun x => A₁ x * B₀ x + A₀ x * B₁ x + A₁ x * B₁ x - A₀ x * B₀ x) μ := hi2.sub hi₀₀
  have hcomb :
      (∫ x, A₁ x * B₀ x ∂μ) + (∫ x, A₀ x * B₁ x ∂μ) + (∫ x, A₁ x * B₁ x ∂μ) -
        (∫ x, A₀ x * B₀ x ∂μ) =
      ∫ x, (A₁ x * B₀ x + A₀ x * B₁ x + A₁ x * B₁ x - A₀ x * B₀ x) ∂μ := by
    rw [← integral_add hi₁₀ hi₀₁, ← integral_add hi1 hi₁₁, ← integral_sub hi2 hi₀₀]
  have hae :
      ∀ᵐ x ∂μ, |A₁ x * B₀ x + A₀ x * B₁ x + A₁ x * B₁ x - A₀ x * B₀ x| ≤ (2 : ℝ) := by
    filter_upwards [hA₀, hA₁, hB₀, hB₁] with x hxA₀ hxA₁ hxB₀ hxB₁
    exact abs_chsh_combo_le_two hxA₀ hxA₁ hxB₀ hxB₁
  have hconst : ∫ _ : Ω, (2 : ℝ) ∂μ = 2 := by
    simp [integral_const]
  calc
    |(∫ x, A₁ x * B₀ x ∂μ) + (∫ x, A₀ x * B₁ x ∂μ) + (∫ x, A₁ x * B₁ x ∂μ) -
        (∫ x, A₀ x * B₀ x ∂μ)|
      = |∫ x, (A₁ x * B₀ x + A₀ x * B₁ x + A₁ x * B₁ x - A₀ x * B₀ x) ∂μ| := by rw [hcomb]
    _ ≤ ∫ x, |A₁ x * B₀ x + A₀ x * B₁ x + A₁ x * B₁ x - A₀ x * B₀ x| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, (2 : ℝ) ∂μ := integral_mono_ae hi3.abs (integrable_const (2 : ℝ)) hae
    _ = 2 := hconst

/-- Non-vacuity and sharpness witness for `chsh_expect`: non-constant random variables on `Bool`
with the uniform probability measure satisfy all hypotheses and attain equality `2`. -/
theorem chsh_expect_sharp :
    ∃ (_ : MeasurableSpace Bool) (μ : Measure Bool) (A₀ A₁ B₀ B₁ : Bool → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ b, |A₀ b| ≤ 1) ∧ (∀ b, |A₁ b| ≤ 1) ∧ (∀ b, |B₀ b| ≤ 1) ∧ (∀ b, |B₁ b| ≤ 1) ∧
      A₀ false ≠ A₀ true ∧
      Integrable (fun x => A₀ x * B₀ x) μ ∧
      Integrable (fun x => A₀ x * B₁ x) μ ∧
      Integrable (fun x => A₁ x * B₀ x) μ ∧
      Integrable (fun x => A₁ x * B₁ x) μ ∧
      |(∫ x, A₁ x * B₀ x ∂μ) + (∫ x, A₀ x * B₁ x ∂μ) + (∫ x, A₁ x * B₁ x ∂μ) -
        (∫ x, A₀ x * B₀ x ∂μ)| = 2 := by
  let _ : MeasurableSpace Bool := ⊤
  have _ : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem, Set.mem_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two
  let f : Bool → ℝ := fun b => if b then 1 else -1
  have hmul : (fun x : Bool => f x * f x) = fun _ => (1 : ℝ) := by
    funext b
    cases b <;> norm_num [f]
  have hint : Integrable (fun x => f x * f x) μ := by
    rw [hmul]
    exact integrable_const (1 : ℝ)
  refine ⟨⊤, μ, f, f, f, f, hprob, ?_, ?_, ?_, ?_, ?_, hint, hint, hint, hint, ?_⟩
  · intro b; cases b <;> norm_num [f]
  · intro b; cases b <;> norm_num [f]
  · intro b; cases b <;> norm_num [f]
  · intro b; cases b <;> norm_num [f]
  · norm_num [f]
  · have h1 : ∫ x, f x * f x ∂μ = 1 := by
      rw [hmul, integral_const, probReal_univ, one_smul]
    rw [h1]
    norm_num

/-! ### Local hidden-variable hypotheses and quantum expectation (`main.tex:536-571`) -/

/-- Definition `pos-rv` (`main.tex:537-538`): a real random variable is Borel measurable and
nonnegative almost everywhere. -/
def IsPosRV {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∀ᵐ x ∂μ, 0 ≤ X x

/-- Definition `prv-sum` (`main.tex:539-540`): almost everywhere, the family `{X_a}_{a ∈ spct(A)}`
sums to `1`. -/
def IsPrvSum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (A : Matrix ι ι ℂ) (X : ℝ → Ω → ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∑ a ∈ realSpectrum A, X a x = 1

/-- Definition `lhv` (`main.tex:541-551`): local hidden-variable model on a measure space `(Ω, μ)`
reproducing the joint measurement probabilities `Tr(P_a * P_b * ρ)` for observables `A` and `B`
on state `ρ`. -/
def IsLHV {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (A B ρ : Matrix ι ι ℂ) (X Y : ℝ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  IsPrvSum μ A X ∧
  IsPrvSum μ B Y ∧
  (∀ a ∈ realSpectrum A, IsPosRV μ (X a)) ∧
  (∀ b ∈ realSpectrum B, IsPosRV μ (Y b)) ∧
  (∀ a ∈ realSpectrum A, ∀ b ∈ realSpectrum B,
    Integrable (fun x => X a x * Y b x) μ ∧
    ((∫ x, X a x * Y b x ∂μ : ℝ) : ℂ) = (spectralProj A a * spectralProj B b * ρ).trace)

/-- Quantum expectation value `⟨A⟩_ρ = Tr(A * ρ)` (`main.tex:556`). -/
def quantumExpect {ι : Type*} [Fintype ι] (A ρ : Matrix ι ι ℂ) : ℂ :=
  (A * ρ).trace

/-- The LHV expectation random variable `qt-expect A X x = ∑_{a ∈ spct(A)} a * X_a(x)`
(`main.tex:560-562`). -/
noncomputable def qtExpect {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (X : ℝ → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ a ∈ realSpectrum A, a * X a x

/-- Under `IsLHV μ A B ρ X Y`, the product `(qtExpect A X) * (qtExpect B Y)` is integrable. -/
theorem integrable_qtExpect_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {A B ρ : Matrix ι ι ℂ} {X Y : ℝ → Ω → ℝ}
    (hlhv : IsLHV μ A B ρ X Y) :
    Integrable (fun x => qtExpect A X x * qtExpect B Y x) μ := by
  have hexp :
      (fun x => qtExpect A X x * qtExpect B Y x) =
        fun x => ∑ a ∈ realSpectrum A, ∑ b ∈ realSpectrum B, (a * b) * (X a x * Y b x) := by
    funext x
    rw [qtExpect, qtExpect, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hexp]
  refine integrable_finsetSum (realSpectrum A) fun a ha => ?_
  refine integrable_finsetSum (realSpectrum B) fun b hb => ?_
  exact (hlhv.2.2.2.2.2 a ha b hb).1.const_mul (a * b)

/-- Lemma `sum-qt-expect` (`main.tex:566-571`): under `IsLHV μ A B ρ X Y` with Hermitian `A` and
`B`, the expectation `E[(qtExpect A X) * (qtExpect B Y)]` equals the quantum expectation
`Tr(A * B * ρ)`. -/
theorem sum_qtExpect {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {A B ρ : Matrix ι ι ℂ} {X Y : ℝ → Ω → ℝ}
    (hlhv : IsLHV μ A B ρ X Y) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((∫ x, qtExpect A X x * qtExpect B Y x ∂μ : ℝ) : ℂ) = (A * B * ρ).trace := by
  have hexp :
      (fun x => qtExpect A X x * qtExpect B Y x) =
        fun x => ∑ a ∈ realSpectrum A, ∑ b ∈ realSpectrum B, (a * b) * (X a x * Y b x) := by
    funext x
    rw [qtExpect, qtExpect, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hint_inner : ∀ a ∈ realSpectrum A,
      Integrable (fun x => ∑ b ∈ realSpectrum B, (a * b) * (X a x * Y b x)) μ := fun a ha =>
    integrable_finsetSum (realSpectrum B) fun b hb =>
      (hlhv.2.2.2.2.2 a ha b hb).1.const_mul (a * b)
  have hint_eq :
      ∫ x, qtExpect A X x * qtExpect B Y x ∂μ =
        ∑ a ∈ realSpectrum A, ∑ b ∈ realSpectrum B, (a * b) * ∫ x, X a x * Y b x ∂μ := by
    rw [hexp, integral_finsetSum (realSpectrum A) hint_inner]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_finsetSum (realSpectrum B) fun b hb =>
      (hlhv.2.2.2.2.2 a ha b hb).1.const_mul (a * b)]
    refine Finset.sum_congr rfl fun b _ => integral_const_mul (a * b) _
  rw [hint_eq]
  push_cast
  have htr_sum :
      ∑ a ∈ realSpectrum A, ∑ b ∈ realSpectrum B,
          (a : ℂ) * (b : ℂ) * ((∫ x, X a x * Y b x ∂μ : ℝ) : ℂ) =
        ∑ a ∈ realSpectrum A, ∑ b ∈ realSpectrum B,
          (((a : ℂ) • spectralProj A a) * ((b : ℂ) • spectralProj B b) * ρ).trace := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [(hlhv.2.2.2.2.2 a ha b hb).2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [htr_sum]
  simp only [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    spectralProj_sum_smul_eq_self hA, spectralProj_sum_smul_eq_self hB]

private theorem ae_forall_mem_finset {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {P : α → Ω → Prop} (h : ∀ a ∈ s, ∀ᵐ x ∂μ, P a x) :
    ∀ᵐ x ∂μ, ∀ a ∈ s, P a x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ ha => (Finset.notMem_empty _ ha).elim
  | @insert a s has ih =>
    have ha : ∀ᵐ x ∂μ, P a x := h a (Finset.mem_insert_self a s)
    have hs : ∀ᵐ x ∂μ, ∀ b ∈ s, P b x := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    filter_upwards [ha, hs] with x hxa hxs b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hxa
    · exact hxs b hbs

/-- If `A` has real eigenvalues in `[-1, 1]`, and `X` satisfies `IsPrvSum μ A X` and `IsPosRV` on
`realSpectrum A`, then `|qtExpect A X x| ≤ 1` almost everywhere. -/
theorem ae_abs_qtExpect_le_one {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {A : Matrix ι ι ℂ} {X : ℝ → Ω → ℝ}
    (hsum : IsPrvSum μ A X) (hpos : ∀ a ∈ realSpectrum A, IsPosRV μ (X a))
    (heig : ∀ a ∈ realSpectrum A, |a| ≤ 1) :
    ∀ᵐ x ∂μ, |qtExpect A X x| ≤ 1 := by
  have hall : ∀ᵐ x ∂μ, ∀ a ∈ realSpectrum A, 0 ≤ X a x :=
    ae_forall_mem_finset (realSpectrum A) fun a ha => (hpos a ha).2
  filter_upwards [hsum, hall] with x hxsum hxpos
  rw [qtExpect]
  calc
    |∑ a ∈ realSpectrum A, a * X a x|
      ≤ ∑ a ∈ realSpectrum A, |a * X a x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ realSpectrum A, |a| * X a x := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [abs_mul, abs_of_nonneg (hxpos a ha)]
    _ ≤ ∑ a ∈ realSpectrum A, 1 * X a x := by
        refine Finset.sum_le_sum fun a ha => ?_
        exact mul_le_mul_of_nonneg_right (heig a ha) (hxpos a ha)
    _ = ∑ a ∈ realSpectrum A, X a x := by simp
    _ = 1 := hxsum

/-! ### CHSH Bell state, observables, and violation (`main.tex:582-623`) -/

/-- The CHSH density operator `ρ_C = |Ψ⁻⟩⟨Ψ⁻|` (`main.tex:583`). -/
noncomputable def rhoCHSH : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  pureState bellPsiMinus

/-- `rhoCHSH` is a density operator. -/
theorem isDensityOperator_rhoCHSH : IsDensityOperator rhoCHSH :=
  isDensityMatrix_pureState norm_bellPsiMinus

/-- Pauli `Z` observable (`Z` in `main.tex:586`), reusing `Cslib.Quantum.pauliZ`. -/
noncomputable abbrev obsZ : Matrix Bool Bool ℂ :=
  Cslib.Quantum.pauliZ

/-- Pauli `X` observable (`X` in `main.tex:588`), reusing `Cslib.Quantum.pauliX`. -/
noncomputable abbrev obsX : Matrix Bool Bool ℂ :=
  Cslib.Quantum.pauliX

/-- Rotated Bob observable `XpZ = -(1 / √2) (X + Z)` (`main.tex:592`). -/
noncomputable def obsXpZ : Matrix Bool Bool ℂ :=
  (-((Real.sqrt 2 : ℂ)⁻¹)) • (obsX + obsZ)

/-- Rotated Bob observable `ZmX = (1 / √2) (Z - X)` (`main.tex:592`). -/
noncomputable def obsZmX : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (obsZ - obsX)

/-- Bipartite Alice observable `Z ⊗ I` (`Z-I` in `main.tex:596`). -/
noncomputable def obsZI : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  obsZ ⊗ₖ (1 : Matrix Bool Bool ℂ)

/-- Bipartite Alice observable `X ⊗ I` (`X-I` in `main.tex:596`). -/
noncomputable def obsXI : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  obsX ⊗ₖ (1 : Matrix Bool Bool ℂ)

/-- Bipartite Bob observable `I ⊗ XpZ` (`I-XpZ` in `main.tex:597`). -/
noncomputable def obsIXpZ : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ obsXpZ

/-- Bipartite Bob observable `I ⊗ ZmX` (`I-ZmX` in `main.tex:597`). -/
noncomputable def obsIZmX : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ obsZmX

private theorem inv_sqrt_two_sq_C :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rfl

private theorem star_inv_sqrt_two_C : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- `obsXpZ` is Hermitian. -/
theorem obsXpZ_isHermitian : obsXpZ.IsHermitian := by
  rw [obsXpZ, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_neg, star_inv_sqrt_two_C,
    Matrix.conjTranspose_add, pauliX_isHermitian.eq, pauliZ_isHermitian.eq]

/-- `obsZmX` is Hermitian. -/
theorem obsZmX_isHermitian : obsZmX.IsHermitian := by
  rw [obsZmX, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv_sqrt_two_C,
    Matrix.conjTranspose_sub, pauliZ_isHermitian.eq, pauliX_isHermitian.eq]

/-- `obsXpZ` squares to `1`. -/
theorem obsXpZ_mul_self : obsXpZ * obsXpZ = 1 := by
  rw [obsXpZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, inv_sqrt_two_sq_C]
  have hsq : (obsX + obsZ) * (obsX + obsZ) = (2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, pauliX_mul_self, pauliZ_mul_self,
      pauliZ_mul_pauliX]
    ext b c
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsq, smul_smul]
  norm_num

/-- `obsZmX` squares to `1`. -/
theorem obsZmX_mul_self : obsZmX * obsZmX = 1 := by
  rw [obsZmX, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_sq_C]
  have hsq : (obsZ - obsX) * (obsZ - obsX) = (2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, pauliZ_mul_self, pauliX_mul_self,
      pauliZ_mul_pauliX]
    ext b c
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsq, smul_smul]
  norm_num

/-- `obsXpZ` is unitary (`main.tex:594`). -/
theorem obsXpZ_mem_unitaryGroup : obsXpZ ∈ Matrix.unitaryGroup Bool ℂ :=
  obsXpZ_isHermitian.mem_unitaryGroup_of_mul_self obsXpZ_mul_self

/-- `obsZmX` is unitary (`main.tex:594`). -/
theorem obsZmX_mem_unitaryGroup : obsZmX ∈ Matrix.unitaryGroup Bool ℂ :=
  obsZmX_isHermitian.mem_unitaryGroup_of_mul_self obsZmX_mul_self

/-- `obsZI` is Hermitian. -/
theorem obsZI_isHermitian : obsZI.IsHermitian :=
  tensor_mat_hermitian pauliZ_isHermitian isHermitian_one

/-- `obsXI` is Hermitian. -/
theorem obsXI_isHermitian : obsXI.IsHermitian :=
  tensor_mat_hermitian pauliX_isHermitian isHermitian_one

/-- `obsIXpZ` is Hermitian. -/
theorem obsIXpZ_isHermitian : obsIXpZ.IsHermitian :=
  tensor_mat_hermitian isHermitian_one obsXpZ_isHermitian

/-- `obsIZmX` is Hermitian. -/
theorem obsIZmX_isHermitian : obsIZmX.IsHermitian :=
  tensor_mat_hermitian isHermitian_one obsZmX_isHermitian

/-- `obsZI` squares to `1`. -/
theorem obsZI_mul_self : obsZI * obsZI = 1 := by
  rw [obsZI, ← Matrix.mul_kronecker_mul, pauliZ_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]

/-- `obsXI` squares to `1`. -/
theorem obsXI_mul_self : obsXI * obsXI = 1 := by
  rw [obsXI, ← Matrix.mul_kronecker_mul, pauliX_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]

/-- `obsIXpZ` squares to `1`. -/
theorem obsIXpZ_mul_self : obsIXpZ * obsIXpZ = 1 := by
  rw [obsIXpZ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, obsXpZ_mul_self,
    Matrix.one_kronecker_one]

/-- `obsIZmX` squares to `1`. -/
theorem obsIZmX_mul_self : obsIZmX * obsIZmX = 1 := by
  rw [obsIZmX, ← Matrix.mul_kronecker_mul, Matrix.one_mul, obsZmX_mul_self,
    Matrix.one_kronecker_one]

/-- `obsZI` is unitary. -/
theorem obsZI_mem_unitaryGroup : obsZI ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  tensor_mat_unitary pauliZ_mem_unitaryGroup (one_mem _)

/-- `obsXI` is unitary. -/
theorem obsXI_mem_unitaryGroup : obsXI ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  tensor_mat_unitary pauliX_mem_unitaryGroup (one_mem _)

/-- `obsIXpZ` is unitary. -/
theorem obsIXpZ_mem_unitaryGroup : obsIXpZ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  tensor_mat_unitary (one_mem _) obsXpZ_mem_unitaryGroup

/-- `obsIZmX` is unitary. -/
theorem obsIZmX_mem_unitaryGroup : obsIZmX ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  tensor_mat_unitary (one_mem _) obsZmX_mem_unitaryGroup

private theorem trace_mul_pureState {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    (M * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem trace_kronecker_rhoCHSH (A B : Matrix Bool Bool ℂ) :
    ((A ⊗ₖ B) * rhoCHSH).trace =
      (2 : ℂ)⁻¹ * (A false false * B true true - A false true * B true false -
        A true false * B false true + A true true * B false false) := by
  rw [rhoCHSH, trace_mul_pureState]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply,
    kroneckerMap_apply, bellPsiMinus_apply, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, not_true_eq_false, ↓reduceIte, star_zero, star_neg, star_inv_sqrt_two_C,
    zero_mul, mul_zero, add_zero, zero_add]
  have h := inv_sqrt_two_sq_C
  linear_combination
    (A false false * B true true - A false true * B true false -
      A true false * B false true + A true true * B false false) * h

/-- Exact quantum correlation `Tr((Z ⊗ I) * (I ⊗ XpZ) * ρ_C) = 1 / √2`. -/
theorem trace_obsZI_obsIXpZ_rhoCHSH :
    (obsZI * obsIXpZ * rhoCHSH).trace = ((Real.sqrt 2 : ℂ)⁻¹) := by
  have hmul : obsZI * obsIXpZ = obsZ ⊗ₖ obsXpZ := by
    rw [obsZI, obsIXpZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hmul, trace_kronecker_rhoCHSH]
  simp only [obsZ, obsX, obsXpZ, Matrix.smul_apply, Matrix.add_apply, pauliZ_apply, pauliX_apply,
    smul_eq_mul]
  norm_num
  ring

/-- Exact quantum correlation `Tr((X ⊗ I) * (I ⊗ XpZ) * ρ_C) = 1 / √2`. -/
theorem trace_obsXI_obsIXpZ_rhoCHSH :
    (obsXI * obsIXpZ * rhoCHSH).trace = ((Real.sqrt 2 : ℂ)⁻¹) := by
  have hmul : obsXI * obsIXpZ = obsX ⊗ₖ obsXpZ := by
    rw [obsXI, obsIXpZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hmul, trace_kronecker_rhoCHSH]
  simp only [obsZ, obsX, obsXpZ, Matrix.smul_apply, Matrix.add_apply, pauliZ_apply, pauliX_apply,
    smul_eq_mul]
  norm_num
  ring

/-- Exact quantum correlation `Tr((X ⊗ I) * (I ⊗ ZmX) * ρ_C) = 1 / √2`. -/
theorem trace_obsXI_obsIZmX_rhoCHSH :
    (obsXI * obsIZmX * rhoCHSH).trace = ((Real.sqrt 2 : ℂ)⁻¹) := by
  have hmul : obsXI * obsIZmX = obsX ⊗ₖ obsZmX := by
    rw [obsXI, obsIZmX, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hmul, trace_kronecker_rhoCHSH]
  simp only [obsZ, obsX, obsZmX, Matrix.smul_apply, Matrix.sub_apply, pauliZ_apply, pauliX_apply,
    smul_eq_mul]
  norm_num
  ring

/-- Exact quantum correlation `Tr((Z ⊗ I) * (I ⊗ ZmX) * ρ_C) = -1 / √2`. -/
theorem trace_obsZI_obsIZmX_rhoCHSH :
    (obsZI * obsIZmX * rhoCHSH).trace = -((Real.sqrt 2 : ℂ)⁻¹) := by
  have hmul : obsZI * obsIZmX = obsZ ⊗ₖ obsZmX := by
    rw [obsZI, obsIZmX, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hmul, trace_kronecker_rhoCHSH]
  simp only [obsZ, obsX, obsZmX, Matrix.smul_apply, Matrix.sub_apply, pauliZ_apply, pauliX_apply,
    smul_eq_mul]
  norm_num
  ring

/-- Lemma `Z-I-XpZ-chsh` (`main.tex:601-603`): under `IsLHV μ obsZI obsIXpZ rhoCHSH Vz Vp`,
`E[(qtExpect obsZI Vz) * (qtExpect obsIXpZ Vp)] = 1 / √2`. -/
theorem zI_iXpZ_chsh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Vz Vp : ℝ → Ω → ℝ}
    (hlhv : IsLHV μ obsZI obsIXpZ rhoCHSH Vz Vp) :
    ∫ x, qtExpect obsZI Vz x * qtExpect obsIXpZ Vp x ∂μ = (Real.sqrt 2)⁻¹ := by
  have h := sum_qtExpect hlhv obsZI_isHermitian obsIXpZ_isHermitian
  rw [trace_obsZI_obsIXpZ_rhoCHSH] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_inv] using h)

/-- Lemma `X-I-XpZ-chsh` (`main.tex:604-606`): under `IsLHV μ obsXI obsIXpZ rhoCHSH Vx Vp`,
`E[(qtExpect obsXI Vx) * (qtExpect obsIXpZ Vp)] = 1 / √2`. -/
theorem xI_iXpZ_chsh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Vx Vp : ℝ → Ω → ℝ}
    (hlhv : IsLHV μ obsXI obsIXpZ rhoCHSH Vx Vp) :
    ∫ x, qtExpect obsXI Vx x * qtExpect obsIXpZ Vp x ∂μ = (Real.sqrt 2)⁻¹ := by
  have h := sum_qtExpect hlhv obsXI_isHermitian obsIXpZ_isHermitian
  rw [trace_obsXI_obsIXpZ_rhoCHSH] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_inv] using h)

/-- Lemma `X-I-ZmX-chsh` (`main.tex:607-609`): under `IsLHV μ obsXI obsIZmX rhoCHSH Vx Vm`,
`E[(qtExpect obsXI Vx) * (qtExpect obsIZmX Vm)] = 1 / √2`. -/
theorem xI_iZmX_chsh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Vx Vm : ℝ → Ω → ℝ}
    (hlhv : IsLHV μ obsXI obsIZmX rhoCHSH Vx Vm) :
    ∫ x, qtExpect obsXI Vx x * qtExpect obsIZmX Vm x ∂μ = (Real.sqrt 2)⁻¹ := by
  have h := sum_qtExpect hlhv obsXI_isHermitian obsIZmX_isHermitian
  rw [trace_obsXI_obsIZmX_rhoCHSH] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_inv] using h)

/-- Lemma `Z-I-ZmX-chsh` (`main.tex:610-612`): under `IsLHV μ obsZI obsIZmX rhoCHSH Vz Vm`,
`E[(qtExpect obsZI Vz) * (qtExpect obsIZmX Vm)] = -1 / √2`. -/
theorem zI_iZmX_chsh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Vz Vm : ℝ → Ω → ℝ}
    (hlhv : IsLHV μ obsZI obsIZmX rhoCHSH Vz Vm) :
    ∫ x, qtExpect obsZI Vz x * qtExpect obsIZmX Vm x ∂μ = -(Real.sqrt 2)⁻¹ := by
  have h := sum_qtExpect hlhv obsZI_isHermitian obsIZmX_isHermitian
  rw [trace_obsZI_obsIZmX_rhoCHSH] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_neg, Complex.ofReal_inv] using h)

private theorem abs_le_one_of_mem_realSpectrum_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA2 : A * A = 1) {a : ℝ} (ha : a ∈ realSpectrum A) :
    |a| ≤ 1 := by
  rcases realSpectrum_subset_neg_one_one_of_mul_self_eq_one hA hA2 ha with rfl | rfl <;> norm_num

/-- Lemma `no-lhv` (`main.tex:617-623`): the four simultaneous local hidden-variable assumptions
for the CHSH observables on the Bell state `ρ_C = |Ψ⁻⟩⟨Ψ⁻|` lead to a contradiction (`False`). -/
theorem no_lhv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Vz Vx Vp Vm : ℝ → Ω → ℝ}
    (h1 : IsLHV μ obsZI obsIXpZ rhoCHSH Vz Vp)
    (h2 : IsLHV μ obsXI obsIXpZ rhoCHSH Vx Vp)
    (h3 : IsLHV μ obsXI obsIZmX rhoCHSH Vx Vm)
    (h4 : IsLHV μ obsZI obsIZmX rhoCHSH Vz Vm) :
    False := by
  have _ : IsProbabilityMeasure μ := h1.1
  have hA₀ : ∀ᵐ x ∂μ, |qtExpect obsZI Vz x| ≤ 1 :=
    ae_abs_qtExpect_le_one h1.2.1 h1.2.2.2.1 fun _ ha =>
      abs_le_one_of_mem_realSpectrum_involution obsZI_isHermitian obsZI_mul_self ha
  have hA₁ : ∀ᵐ x ∂μ, |qtExpect obsXI Vx x| ≤ 1 :=
    ae_abs_qtExpect_le_one h2.2.1 h2.2.2.2.1 fun _ ha =>
      abs_le_one_of_mem_realSpectrum_involution obsXI_isHermitian obsXI_mul_self ha
  have hB₀ : ∀ᵐ x ∂μ, |qtExpect obsIZmX Vm x| ≤ 1 :=
    ae_abs_qtExpect_le_one h4.2.2.1 h4.2.2.2.2.1 fun _ hb =>
      abs_le_one_of_mem_realSpectrum_involution obsIZmX_isHermitian obsIZmX_mul_self hb
  have hB₁ : ∀ᵐ x ∂μ, |qtExpect obsIXpZ Vp x| ≤ 1 :=
    ae_abs_qtExpect_le_one h1.2.2.1 h1.2.2.2.2.1 fun _ hb =>
      abs_le_one_of_mem_realSpectrum_involution obsIXpZ_isHermitian obsIXpZ_mul_self hb
  have hbound := chsh_expect μ hA₀ hA₁ hB₀ hB₁
    (integrable_qtExpect_mul h4)
    (integrable_qtExpect_mul h1)
    (integrable_qtExpect_mul h3)
    (integrable_qtExpect_mul h2)
  rw [xI_iZmX_chsh h3, zI_iXpZ_chsh h1, xI_iXpZ_chsh h2, zI_iZmX_chsh h4] at hbound
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 < 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hval :
      (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ - -(Real.sqrt 2)⁻¹ =
        4 * (Real.sqrt 2)⁻¹ := by ring
  rw [hval, abs_of_pos (mul_pos (by norm_num) (inv_pos.mpr hpos))] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
  linarith

/-! ### Non-vacuity witnesses for `IsLHV` -/

/-- Any product density operator `ρA ⊗ ρB` admits a local hidden-variable model for any pair of
local Hermitian observables `A ⊗ 1` and `1 ⊗ B` on any probability space. -/
theorem isLHV_kronecker_productState {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {ρA : Matrix ι ι ℂ} {ρB : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hρA : IsDensityOperator ρA) (hρB : IsDensityOperator ρB) :
    IsLHV μ (A ⊗ₖ (1 : Matrix κ κ ℂ)) ((1 : Matrix ι ι ℂ) ⊗ₖ B) (ρA ⊗ₖ ρB)
      (fun a _ => (spectralProj A a * ρA).trace.re)
      (fun b _ => (spectralProj B b * ρB).trace.re) := by
  have hXA_nn : ∀ a : ℝ, (0 : ℂ) ≤ (spectralProj A a * ρA).trace := fun a =>
    (spectralProj_isOrthogonalProjector hA a).posSemidef.trace_mul_nonneg hρA.posSemidef
  have hYB_nn : ∀ b : ℝ, (0 : ℂ) ≤ (spectralProj B b * ρB).trace := fun b =>
    (spectralProj_isOrthogonalProjector hB b).posSemidef.trace_mul_nonneg hρB.posSemidef
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun _ => ?_
    rw [realSpectrum_kronecker_one hA, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      spectralProj_sum_eq_one hA, Matrix.one_mul, hρA.trace_eq_one, Complex.one_re]
  · refine Filter.Eventually.of_forall fun _ => ?_
    rw [realSpectrum_one_kronecker hB, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      spectralProj_sum_eq_one hB, Matrix.one_mul, hρB.trace_eq_one, Complex.one_re]
  · intro a _
    exact ⟨measurable_const, Filter.Eventually.of_forall fun _ =>
      (Complex.nonneg_iff.mp (hXA_nn a)).1⟩
  · intro b _
    exact ⟨measurable_const, Filter.Eventually.of_forall fun _ =>
      (Complex.nonneg_iff.mp (hYB_nn b)).1⟩
  · intro a _ b _
    refine ⟨integrable_const _, ?_⟩
    simp only [integral_const, probReal_univ, one_smul]
    rw [Complex.ofReal_mul]
    have hA_eq : (((spectralProj A a * ρA).trace.re : ℝ) : ℂ) = (spectralProj A a * ρA).trace :=
      Complex.ext rfl (Complex.nonneg_iff.mp (hXA_nn a)).2
    have hB_eq : (((spectralProj B b * ρB).trace.re : ℝ) : ℂ) = (spectralProj B b * ρB).trace :=
      Complex.ext rfl (Complex.nonneg_iff.mp (hYB_nn b)).2
    rw [hA_eq, hB_eq, spectralProj_kronecker_one hA, spectralProj_one_kronecker hB,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker]

/-- Joint non-vacuity witness for the four CHSH observable pairs: for the separable state
`|00⟩⟨00|` on a nontrivial probability space (`Bool` with the uniform coin measure), all four
`IsLHV` hypotheses hold simultaneously. -/
theorem isLHV_separable_joint_witness :
    ∃ (_ : MeasurableSpace Bool) (μ : Measure Bool) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
      (Vz Vx Vp Vm : ℝ → Bool → ℝ),
      IsSeparable ρ ∧
      IsLHV μ obsZI obsIXpZ ρ Vz Vp ∧
      IsLHV μ obsXI obsIXpZ ρ Vx Vp ∧
      IsLHV μ obsXI obsIZmX ρ Vx Vm ∧
      IsLHV μ obsZI obsIZmX ρ Vz Vm := by
  let _ : MeasurableSpace Bool := ⊤
  have _ : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have _ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem, Set.mem_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two
  let ρ₀ : Matrix Bool Bool ℂ := pureState (ket false)
  have hρ₀ : IsDensityOperator ρ₀ := isDensityMatrix_pureState (norm_ket false)
  refine ⟨⊤, μ, ρ₀ ⊗ₖ ρ₀,
    fun a _ => (spectralProj obsZ a * ρ₀).trace.re,
    fun a _ => (spectralProj obsX a * ρ₀).trace.re,
    fun b _ => (spectralProj obsXpZ b * ρ₀).trace.re,
    fun b _ => (spectralProj obsZmX b * ρ₀).trace.re,
    isSeparable_kronecker hρ₀ hρ₀,
    isLHV_kronecker_productState μ pauliZ_isHermitian obsXpZ_isHermitian hρ₀ hρ₀,
    isLHV_kronecker_productState μ pauliX_isHermitian obsXpZ_isHermitian hρ₀ hρ₀,
    isLHV_kronecker_productState μ pauliX_isHermitian obsZmX_isHermitian hρ₀ hρ₀,
    isLHV_kronecker_productState μ pauliZ_isHermitian obsZmX_isHermitian hρ₀ hρ₀⟩

/-- Non-vacuity witness for `zI_iXpZ_chsh`: for the entangled Bell state `rhoCHSH`, any single
pair of commuting observables `(obsZI, obsIXpZ)` admits a concrete local hidden-variable model
with non-constant indicator random variables on `Bool × Bool`. -/
theorem isLHV_rhoCHSH_single_pair_witness :
    ∃ (_ : MeasurableSpace (Bool × Bool)) (μ : Measure (Bool × Bool))
      (Vz Vp : ℝ → Bool × Bool → ℝ),
      IsLHV μ obsZI obsIXpZ rhoCHSH Vz Vp := by
  let _ : MeasurableSpace (Bool × Bool) := ⊤
  have _ : MeasurableSingletonClass (Bool × Bool) := ⟨fun _ => trivial⟩
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn_inj : Function.Injective sgn := by
    intro a b hab
    cases a <;> cases b <;> first | rfl | norm_num [sgn] at hab
  let w : Bool × Bool → ℝ := fun p =>
    (spectralProj obsZI (sgn p.1) * spectralProj obsIXpZ (sgn p.2) * rhoCHSH).trace.re
  have hw_nnC : ∀ a b : ℝ,
      (0 : ℂ) ≤ (spectralProj obsZI a * spectralProj obsIXpZ b * rhoCHSH).trace := fun a b => by
    have hprod :
        spectralProj obsZI a * spectralProj obsIXpZ b =
          spectralProj obsZ a ⊗ₖ spectralProj obsXpZ b := by
      rw [obsZI, obsIXpZ, spectralProj_kronecker_one pauliZ_isHermitian,
        spectralProj_one_kronecker obsXpZ_isHermitian, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul]
    rw [hprod]
    exact ((spectralProj_isOrthogonalProjector pauliZ_isHermitian a).kronecker
      (spectralProj_isOrthogonalProjector obsXpZ_isHermitian b)).posSemidef.trace_mul_nonneg
      isDensityOperator_rhoCHSH.posSemidef
  have hw_nn : ∀ p : Bool × Bool, 0 ≤ w p := fun p =>
    (Complex.nonneg_iff.mp (hw_nnC (sgn p.1) (sgn p.2))).1
  have hspecZ : realSpectrum obsZI ⊆ Finset.univ.image sgn := by
    intro a ha
    rw [Finset.mem_image]
    rcases realSpectrum_subset_neg_one_one_of_mul_self_eq_one obsZI_isHermitian obsZI_mul_self ha
      with rfl | rfl
    · exact ⟨false, Finset.mem_univ _, rfl⟩
    · exact ⟨true, Finset.mem_univ _, rfl⟩
  have hspecP : realSpectrum obsIXpZ ⊆ Finset.univ.image sgn := by
    intro b hb
    rw [Finset.mem_image]
    rcases realSpectrum_subset_neg_one_one_of_mul_self_eq_one obsIXpZ_isHermitian obsIXpZ_mul_self
        hb with rfl | rfl
    · exact ⟨false, Finset.mem_univ _, rfl⟩
    · exact ⟨true, Finset.mem_univ _, rfl⟩
  have hsum_projZ : ∑ b : Bool, spectralProj obsZI (sgn b) = 1 := by
    have hsub : ∑ a ∈ Finset.univ.image sgn, spectralProj obsZI a =
        ∑ a ∈ realSpectrum obsZI, spectralProj obsZI a := by
      refine (Finset.sum_subset hspecZ fun a _ ha => ?_).symm
      exact spectralProj_eq_zero_of_notMem_realSpectrum ha
    rw [Finset.sum_image (fun x _ y _ h => hsgn_inj h)] at hsub
    exact hsub.trans (spectralProj_sum_eq_one obsZI_isHermitian)
  have hsum_projP : ∑ b : Bool, spectralProj obsIXpZ (sgn b) = 1 := by
    have hsub : ∑ a ∈ Finset.univ.image sgn, spectralProj obsIXpZ a =
        ∑ a ∈ realSpectrum obsIXpZ, spectralProj obsIXpZ a := by
      refine (Finset.sum_subset hspecP fun a _ ha => ?_).symm
      exact spectralProj_eq_zero_of_notMem_realSpectrum ha
    rw [Finset.sum_image (fun x _ y _ h => hsgn_inj h)] at hsub
    exact hsub.trans (spectralProj_sum_eq_one obsIXpZ_isHermitian)
  have hw_sum : ∑ p : Bool × Bool, w p = 1 := by
    simp only [w, ← Complex.re_sum, Fintype.sum_prod_type, ← Matrix.trace_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_projZ, hsum_projP, Matrix.one_mul,
      isDensityOperator_rhoCHSH.trace_eq_one, Complex.one_re]
  let μ : Measure (Bool × Bool) :=
    ∑ p : Bool × Bool, ENNReal.ofReal (w p) • Measure.dirac p
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have hμ_univ : μ Set.univ = ∑ p : Bool × Bool, ENNReal.ofReal (w p) := by
      simp [μ]
    rw [hμ_univ, ← ENNReal.ofReal_sum_of_nonneg fun p _ => hw_nn p, hw_sum, ENNReal.ofReal_one]
  let Vz : ℝ → Bool × Bool → ℝ := fun a p => if a = sgn p.1 then 1 else 0
  let Vp : ℝ → Bool × Bool → ℝ := fun b p => if b = sgn p.2 then 1 else 0
  have hspecZ_eq : realSpectrum obsZI = Finset.univ.image sgn := by
    refine Finset.Subset.antisymm hspecZ ?_
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨b, _, rfl⟩ := ha
    rw [obsZI, realSpectrum_kronecker_one pauliZ_isHermitian, mem_realSpectrum_iff,
      pauliZ_isHermitian.spectrum_real_eq_range_eigenvalues]
    have hmemC : (sgn b : ℂ) ∈ spectrum ℂ obsZ := by
      rw [spectrum.mem_iff]
      intro hu
      obtain ⟨u, hu'⟩ := hu
      have hker :
          (algebraMap ℂ (Matrix Bool Bool ℂ) (sgn b : ℂ) - obsZ) *ᵥ (ket (!b)).ofLp = 0 := by
        ext c
        cases b <;> cases c <;> simp [sgn, obsZ, pauliZ_apply, ket_apply,
          Algebra.algebraMap_eq_smul_one, Matrix.mulVec, dotProduct]
      have hk0 : (ket (!b)).ofLp = 0 := by
        calc
          (ket (!b)).ofLp = (1 : Matrix Bool Bool ℂ) *ᵥ (ket (!b)).ofLp :=
            (Matrix.one_mulVec _).symm
          _ = ((u⁻¹ : (Matrix Bool Bool ℂ)ˣ) : Matrix Bool Bool ℂ) *ᵥ
              (((u : Matrix Bool Bool ℂ)) *ᵥ (ket (!b)).ofLp) := by
                rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
          _ = 0 := by rw [hu', hker, Matrix.mulVec_zero]
      have h1 : (ket (!b)).ofLp (!b) = 0 := congrFun hk0 (!b)
      simp [ket_apply] at h1
    rw [pauliZ_isHermitian.spectrum_eq_image_range] at hmemC
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hmemC
    exact ⟨j, Complex.ofReal_injective hj⟩
  have hspecP_eq : realSpectrum obsIXpZ = Finset.univ.image sgn := by
    refine Finset.Subset.antisymm hspecP ?_
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨c, _, rfl⟩ := hb
    rw [obsIXpZ, realSpectrum_one_kronecker obsXpZ_isHermitian, mem_realSpectrum_iff,
      obsXpZ_isHermitian.spectrum_real_eq_range_eigenvalues]
    have htr : obsXpZ.trace = 0 := by
      simp [obsXpZ, obsX, obsZ, Matrix.trace, Matrix.diag_apply, pauliX_apply, pauliZ_apply]
    have hsum_eig : ∑ i : Bool, obsXpZ_isHermitian.eigenvalues i = 0 := by
      have h := obsXpZ_isHermitian.trace_eq_sum_eigenvalues
      rw [htr] at h
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
    have hmem : ∀ i : Bool, obsXpZ_isHermitian.eigenvalues i = -1 ∨
        obsXpZ_isHermitian.eigenvalues i = 1 := fun i =>
      realSpectrum_subset_neg_one_one_of_mul_self_eq_one obsXpZ_isHermitian obsXpZ_mul_self (by
        rw [realSpectrum_eq_image_eigenvalues obsXpZ_isHermitian]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rcases hmem false with hf | hf <;> rcases hmem true with ht | ht
    · simp only [Fintype.sum_bool, hf, ht] at hsum_eig; norm_num at hsum_eig
    · cases c
      · exact ⟨false, hf⟩
      · exact ⟨true, ht⟩
    · cases c
      · exact ⟨true, ht⟩
      · exact ⟨false, hf⟩
    · simp only [Fintype.sum_bool, hf, ht] at hsum_eig; norm_num at hsum_eig
  have hfin : ∀ p : Bool × Bool, IsFiniteMeasure (ENNReal.ofReal (w p) • Measure.dirac p) :=
    fun p => ⟨by simp⟩
  refine ⟨⊤, μ, Vz, Vp, hprob, ?_, ?_, ?_, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun p => ?_
    rw [hspecZ_eq, Finset.sum_image (fun x _ y _ h => hsgn_inj h)]
    simp only [Vz]
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun h => hb (hsgn_inj h))
    · intro hp; exact absurd (Finset.mem_univ _) hp
  · refine Filter.Eventually.of_forall fun p => ?_
    rw [hspecP_eq, Finset.sum_image (fun x _ y _ h => hsgn_inj h)]
    simp only [Vp]
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun h => hb (hsgn_inj h))
    · intro hp; exact absurd (Finset.mem_univ _) hp
  · intro a _
    exact ⟨fun _ _ => trivial, Filter.Eventually.of_forall fun p => by
      dsimp only [Vz]; split_ifs <;> norm_num⟩
  · intro b _
    exact ⟨fun _ _ => trivial, Filter.Eventually.of_forall fun p => by
      dsimp only [Vp]; split_ifs <;> norm_num⟩
  · intro a ha b hb
    have hint : Integrable (fun p => Vz a p * Vp b p) μ := Integrable.of_finite
    refine ⟨hint, ?_⟩
    have hint_val :
        ∫ p, Vz a p * Vp b p ∂μ = ∑ p : Bool × Bool, w p * (Vz a p * Vp b p) := by
      simp only [μ]
      rw [integral_finsetSum_measure (fun p _ => by
        have _ := hfin p
        exact Integrable.of_finite)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nn p), smul_eq_mul]
    rw [hint_val]
    rw [hspecZ_eq, Finset.mem_image] at ha
    rw [hspecP_eq, Finset.mem_image] at hb
    obtain ⟨b₁, _, rfl⟩ := ha
    obtain ⟨b₂, _, rfl⟩ := hb
    have hsingle :
        ∑ p : Bool × Bool, w p * (Vz (sgn b₁) p * Vp (sgn b₂) p) = w (b₁, b₂) := by
      rw [Finset.sum_eq_single (b₁, b₂)]
      · simp [Vz, Vp]
      · intro p _ hp
        have hzero : Vz (sgn b₁) p * Vp (sgn b₂) p = 0 := by
          rcases p with ⟨c₁, c₂⟩
          by_cases h1 : b₁ = c₁
          · have h2 : b₂ ≠ c₂ := fun h2 => hp (Prod.ext h1.symm h2.symm)
            simp [Vz, Vp, hsgn_inj.eq_iff, h2]
          · simp [Vz, Vp, hsgn_inj.eq_iff, h1]
        rw [hzero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsingle]
    exact Complex.ext rfl (Complex.nonneg_iff.mp (hw_nnC (sgn b₁) (sgn b₂))).2

end Papers.arxiv_2103_08535
