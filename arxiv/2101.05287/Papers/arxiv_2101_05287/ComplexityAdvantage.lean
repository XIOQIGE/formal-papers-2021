module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Hu, Kade Head-Marsden, David A.
   Mazziotti, Prineha Narang, Sabre Kais, "A general quantum algorithm for open quantum dynamics
   demonstrated with the Fenna-Matthews-Olson complex", arXiv:2101.05287,
   https://arxiv.org/abs/2101.05287, DOI: https://doi.org/10.22331/q-2022-05-30-726. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.Product
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2101_05287.SzNagyDilation
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Projection-Measurement Sampling Error and Query/Total Complexity Advantage

Formalizes Supplementary Information Sections S4 and S5 (Main Text `main.tex:208, 213`;
SI Eqs. S15–S19, `main.tex:402-437`) of `arXiv:2101.05287`:

* **Section S4 (Sampling error & dimension independence, `main.tex:402-415`)**:
  Exact mean, variance (`Var[sampleMean] = Var / P`), and standard error (`σ_mean = σ / √P`,
  `P = (σ / σ_mean)²`, Eq. S15) of `P` independent projective measurements drawn from
  `Cslib.Quantum.measure ψ hψ`; exact Bernoulli variance `p(1 - p) ≤ 1/4` for subspace projection;
  and a dimension-independent Hoeffding tail bound proving that for any accuracy `ε > 0` and
  failure probability `δ > 0`, a single dimension-independent shot budget `P` suffices uniformly
  across all finite Hilbert spaces `ι`, unit states `ψ`, and subspaces `S`.
* **Section S5 (Observable `A = σ_z ⊗ I^{⊗(q-1)}`, `main.tex:416-437`)**:
  Exact operator norm `‖A‖ = 1`, explicit diagonal normalized observable `Ã` (Eq. S17), disproof
  `pauliZTensor_ne_normalized` of the printed equality `A = diag(1,…,1,0,…,0)` in Eq. (S17)
  (`main.tex:425`) paired with the sharp Cholesky/square-root factor `L = Ã`, and exact expectation
  identities `⟨Ã⟩ = Tr(Lᴴ |ψ⟩⟨ψ| L) = measureProb ψ (firstHalf q)` and `⟨A⟩ = 2 ⟨Ã⟩ - 1`
  (Eqs. S18–S19, `main.tex:432-433`).
* **Section S5 (Adaptive classical coordinate-query lower bounds & total complexity comparison)**:
  Both deterministic (`≥ 2^{q-1}` queries) and randomized Yao-minimax (`≥ (1 - 2δ) 2^{q-1}`
  queries) adaptive lower bounds for estimating `⟨Ã⟩` or `⟨A⟩` from coordinate queries to an
  unknown `q`-qubit unit state, paired with exact total-complexity separation theorems comparing
  quantum cost `P * Q` against classical cost `Q + c * n` for sublinear (`O(log n)`) versus linear
  (`Ω(n)`) execution complexity `Q`.
-/

public section

namespace Papers.arxiv_2101_05287

open Matrix Finset Filter Topology Cslib.Quantum
open scoped Matrix.Norms.L2Operator Kronecker

section SamplingError

variable {ι : Type*} [Fintype ι]

/-- Helper: total probability mass of a finite `PMF` sums to `1` in `ℝ`. -/
private lemma pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), h, ENNReal.toReal_one]

/-- Expectation `E_p[f] = ∑_i p(i) f(i)` of a real observable on a finite `PMF`. -/
@[expose] noncomputable def pmfMean (p : PMF ι) (f : ι → ℝ) : ℝ :=
  ∑ i : ι, (p i).toReal * f i

/-- Variance `Var_p[f] = ∑_i p(i) (f(i) - E_p[f])²` of a real observable on a finite `PMF`. -/
@[expose] noncomputable def pmfVar (p : PMF ι) (f : ι → ℝ) : ℝ :=
  ∑ i : ι, (p i).toReal * (f i - pmfMean p f) ^ 2

/-- Standard deviation `σ = √Var_p[f]` of a real observable on a finite `PMF`. -/
@[expose] noncomputable def pmfStd (p : PMF ι) (f : ι → ℝ) : ℝ :=
  Real.sqrt (pmfVar p f)

/-- Empirical sample mean `(1 / P) ∑_{r=1}^P f(ω_r)` of `P` measurement outcomes. -/
@[expose] noncomputable def sampleMean (P : ℕ) (f : ι → ℝ) (ω : Fin P → ι) : ℝ :=
  (∑ r : Fin P, f (ω r)) / (P : ℝ)

/-- Variance is always nonnegative. -/
theorem pmfVar_nonneg (p : PMF ι) (f : ι → ℝ) : 0 ≤ pmfVar p f := by
  rw [pmfVar]
  exact Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Standard deviation is always nonnegative. -/
theorem pmfStd_nonneg (p : PMF ι) (f : ι → ℝ) : 0 ≤ pmfStd p f :=
  Real.sqrt_nonneg _

/-- Helper: expectation of a centered function vanishes. -/
private lemma pmfMean_sub_const (p : PMF ι) (f : ι → ℝ) (c : ℝ) :
    pmfMean p (fun i => f i - c) = pmfMean p f - c := by
  rw [pmfMean, pmfMean]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pmf_sum_toReal, one_mul]

/-- The empirical sample mean of `P > 0` i.i.d. draws is unbiased. -/
theorem pmfMean_sampleMean (p : PMF ι) (f : ι → ℝ) {P : ℕ} (hP : 0 < P) :
    pmfMean (Cslib.Probability.PMF.pi fun _ : Fin P => p) (sampleMean P f) = pmfMean p f := by
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  rw [pmfMean]
  calc
    ∑ ω : Fin P → ι, (Cslib.Probability.PMF.pi (fun _ : Fin P => p) ω).toReal * sampleMean P f ω
        = (∑ ω : Fin P → ι, (Cslib.Probability.PMF.pi (fun _ : Fin P => p) ω).toReal *
            ∑ r : Fin P, f (ω r)) / (P : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [sampleMean, mul_div_assoc]
    _ = (∑ _r : Fin P, ∑ a : ι, (p a).toReal * f a) / (P : ℝ) := by
          rw [Cslib.Probability.PMF.sum_pi_mul_sum]
    _ = ((P : ℝ) * pmfMean p f) / (P : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pmfMean]
    _ = pmfMean p f := mul_div_cancel_left₀ _ hP0

/-- Helper: under an i.i.d. product `PMF`, the expectation of `g (ω r) * g (ω s)` for distinct
indices `r ≠ s` factorizes as `(pmfMean p g) * (pmfMean p g)`. -/
private lemma sum_pi_mul_pair_ne (p : PMF ι) (g : ι → ℝ) {P : ℕ} {r s : Fin P} (hrs : r ≠ s) :
    ∑ ω : Fin P → ι,
      (Cslib.Probability.PMF.pi (fun _ : Fin P => p) ω).toReal * (g (ω r) * g (ω s)) =
      pmfMean p g * pmfMean p g := by
  rw [← Cslib.Probability.PMF.pi_bind_update (fun _ : Fin P => p) r,
    Cslib.Probability.PMF.sum_bind_mul]
  have hinner : ∀ a : ι,
      ∑ ω : Fin P → ι,
        (Cslib.Probability.PMF.pi (Function.update (fun _ : Fin P => p) r (PMF.pure a)) ω).toReal *
          (g (ω r) * g (ω s)) =
        g a * pmfMean p g := by
    intro a
    set q : Fin P → PMF ι := Function.update (fun _ : Fin P => p) r (PMF.pure a)
    have hfix : ∀ ω : Fin P → ι,
        (Cslib.Probability.PMF.pi q ω).toReal * (g (ω r) * g (ω s)) =
          g a * ((Cslib.Probability.PMF.pi q ω).toReal * g (ω s)) := by
      intro ω
      by_cases hwr : ω r = a
      · rw [hwr]; ring
      · have hzero : Cslib.Probability.PMF.pi q ω = 0 := by
          rw [Cslib.Probability.PMF.pi_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          simp [q, PMF.pure_apply, hwr]
        simp [hzero]
    simp_rw [hfix]
    rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_pi_mul_eval q s g]
    have hqs : q s = p := Function.update_of_ne (Ne.symm hrs) (PMF.pure a) (fun _ : Fin P => p)
    rw [hqs, pmfMean]
  simp_rw [hinner]
  calc
    ∑ a : ι, (p a).toReal * (g a * pmfMean p g)
        = (∑ a : ι, (p a).toReal * g a) * pmfMean p g := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = pmfMean p g * pmfMean p g := rfl

/-- Exact variance scaling of the sample mean of `P > 0` i.i.d. quantum projection measurements:
`Var[sampleMean] = Var / P`. -/
theorem pmfVar_sampleMean (p : PMF ι) (f : ι → ℝ) {P : ℕ} (hP : 0 < P) :
    pmfVar (Cslib.Probability.PMF.pi fun _ : Fin P => p) (sampleMean P f) =
      pmfVar p f / (P : ℝ) := by
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  set μ : ℝ := pmfMean p f
  set g : ι → ℝ := fun a => f a - μ
  have hg_mean : pmfMean p g = 0 := by
    have := pmfMean_sub_const p f μ
    simpa [g, μ] using this
  have hdiff : ∀ ω : Fin P → ι,
      (sampleMean P f ω - μ) ^ 2 =
        (∑ r : Fin P, ∑ s : Fin P, g (ω r) * g (ω s)) / (P : ℝ) ^ 2 := by
    intro ω
    have hnum : sampleMean P f ω - μ = (∑ r : Fin P, g (ω r)) / (P : ℝ) := by
      simp only [sampleMean, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hP0]
    rw [hnum, div_pow, sq, Finset.sum_mul_sum]
  rw [pmfVar, pmfMean_sampleMean p f hP]
  calc
    ∑ ω : Fin P → ι,
        (Cslib.Probability.PMF.pi (fun _ : Fin P => p) ω).toReal * (sampleMean P f ω - μ) ^ 2
        = (∑ ω : Fin P → ι, (Cslib.Probability.PMF.pi (fun _ : Fin P => p) ω).toReal *
            ∑ r : Fin P, ∑ s : Fin P, g (ω r) * g (ω s)) / (P : ℝ) ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hdiff ω, mul_div_assoc]
    _ = (∑ r : Fin P, ∑ s : Fin P, ∑ ω : Fin P → ι,
            (Cslib.Probability.PMF.pi (fun _ : Fin P => p) ω).toReal *
              (g (ω r) * g (ω s))) / (P : ℝ) ^ 2 := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
    _ = (∑ r : Fin P, pmfVar p f) / (P : ℝ) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · have hsq : (fun a => g a * g a) = fun a => (f a - μ) ^ 2 := by
              funext a; simp [g, sq]
            simpa only [← sq, g, pmfVar, μ] using
              Cslib.Probability.PMF.sum_pi_mul_eval (fun _ : Fin P => p) r (fun a => (f a - μ) ^ 2)
          · intro s _ hsr
            rw [sum_pi_mul_pair_ne p g (Ne.symm hsr), hg_mean, mul_zero]
          · intro hr
            exact absurd (Finset.mem_univ r) hr
    _ = ((P : ℝ) * pmfVar p f) / (P : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = pmfVar p f / (P : ℝ) := by
          field_simp [hP0]

/-- Standard error of the mean (SI Section S4, Eq. S15, `main.tex:408`):
`σ_mean = σ / √P` for `P > 0` independent measurements. -/
theorem pmfStd_sampleMean (p : PMF ι) (f : ι → ℝ) {P : ℕ} (hP : 0 < P) :
    pmfStd (Cslib.Probability.PMF.pi fun _ : Fin P => p) (sampleMean P f) =
      pmfStd p f / Real.sqrt (P : ℝ) := by
  rw [pmfStd, pmfStd, pmfVar_sampleMean p f hP, Real.sqrt_div (pmfVar_nonneg p f)]

/-- Sample-count inversion formula (SI Section S4, Eq. S15, unnumbered second line, `main.tex:410`):
if `σ_mean = σ / √P > 0`, then `P = (σ / σ_mean)²`. -/
theorem sampleCount_eq_sq_ratio {σ σ_mean : ℝ} {P : ℕ} (hP : 0 < P) (hσm : 0 < σ_mean)
    (hrel : σ_mean = σ / Real.sqrt (P : ℝ)) :
    (P : ℝ) = (σ / σ_mean) ^ 2 := by
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have hsqrt_pos : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.2 hPpos
  have hsqrt_eq : Real.sqrt (P : ℝ) = σ / σ_mean := by
    rw [hrel, div_div_cancel₀]
    · exact ne_of_gt (by
        have hσ : 0 < σ := by
          have : 0 < σ / Real.sqrt (P : ℝ) := hrel ▸ hσm
          exact (div_pos_iff_of_pos_right hsqrt_pos).1 this
        exact hσ)
  rw [← hsqrt_eq, Real.sq_sqrt hPpos.le]

/-- Indicator random variable `1_S(i)` for projective measurement onto a computational subspace
`S : Finset ι`. -/
@[expose] def subspaceIndicator [DecidableEq ι] (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then 1 else 0

/-- The expected value of `subspaceIndicator S` under `Cslib.Quantum.measure ψ hψ` is the Born
projection probability `Cslib.Quantum.measureProb ψ S`. -/
theorem pmfMean_measure_subspaceIndicator [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (S : Finset ι) :
    pmfMean (measure ψ hψ) (subspaceIndicator S) = measureProb ψ S := by
  rw [pmfMean, measureProb]
  simp only [measure_apply, subspaceIndicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ENNReal.toReal_ofReal (sq_nonneg _)

/-- Exact Bernoulli variance of a subspace projection measurement:
`Var[1_S] = p * (1 - p)` where `p = measureProb ψ S`. -/
theorem pmfVar_measure_subspaceIndicator [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (S : Finset ι) :
    pmfVar (measure ψ hψ) (subspaceIndicator S) =
      measureProb ψ S * (1 - measureProb ψ S) := by
  set p := measureProb ψ S
  rw [pmfVar, pmfMean_measure_subspaceIndicator]
  have hsq : ∀ i : ι, (subspaceIndicator S i - p) ^ 2 =
      (1 - 2 * p) * subspaceIndicator S i + p ^ 2 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [subspaceIndicator, hi, ↓reduceIte]; ring
    · simp only [subspaceIndicator, hi, ↓reduceIte]; ring
  change ∑ i : ι, (measure ψ hψ i).toReal * (subspaceIndicator S i - p) ^ 2 = p * (1 - p)
  simp_rw [hsq, mul_add]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i : ι, (measure ψ hψ i).toReal * ((1 - 2 * p) * subspaceIndicator S i) =
      (1 - 2 * p) * p := by
    have hmul : ∀ i : ι, (measure ψ hψ i).toReal * ((1 - 2 * p) * subspaceIndicator S i) =
        (1 - 2 * p) * ((measure ψ hψ i).toReal * subspaceIndicator S i) := fun i => by ring
    simp_rw [hmul, ← Finset.mul_sum]
    rw [show (∑ i : ι, (measure ψ hψ i).toReal * subspaceIndicator S i) = p from
      pmfMean_measure_subspaceIndicator ψ hψ S]
  have h2 : ∑ i : ι, (measure ψ hψ i).toReal * p ^ 2 = p ^ 2 := by
    rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
  rw [h1, h2]
  ring

/-- Universal dimension-independent standard-error bound for subspace projection measurements
(SI Section S4, `main.tex:414`): `σ_mean ≤ 1 / (2 √P)` independent of `Fintype.card ι`. -/
theorem pmfStd_sampleMean_subspaceIndicator_le [DecidableEq ι] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (S : Finset ι) {P : ℕ} (hP : 0 < P) :
    pmfStd (Cslib.Probability.PMF.pi fun _ : Fin P => measure ψ hψ)
      (sampleMean P (subspaceIndicator S)) ≤ 1 / (2 * Real.sqrt (P : ℝ)) := by
  rw [pmfStd_sampleMean _ _ hP, pmfStd, pmfVar_measure_subspaceIndicator]
  have hvar_le : measureProb ψ S * (1 - measureProb ψ S) ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (measureProb ψ S - 1 / 2)]
  have hsqrt_le : Real.sqrt (measureProb ψ S * (1 - measureProb ψ S)) ≤ 1 / 2 := by
    calc
      Real.sqrt (measureProb ψ S * (1 - measureProb ψ S)) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt hvar_le
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hPpos : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hP)
  calc
    Real.sqrt (measureProb ψ S * (1 - measureProb ψ S)) / Real.sqrt (P : ℝ)
        ≤ (1 / 2) / Real.sqrt (P : ℝ) := div_le_div_of_nonneg_right hsqrt_le hPpos.le
    _ = 1 / (2 * Real.sqrt (P : ℝ)) := by ring

/-- Dimension-independent Hoeffding tail bound for estimating `measureProb ψ S` from `P > 0`
independent projective measurements (using `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`).
-/
theorem hoeffding_subspace_measureProb [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (S : Finset ι) {P : ℕ} (hP : 0 < P) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.pi fun _ : Fin P => measure ψ hψ).toOuterMeasure
      {ω | ε ≤ |sampleMean P (subspaceIndicator S) ω - measureProb ψ S|}).toReal ≤
        2 * Real.exp (-2 * (P : ℝ) * ε ^ 2) := by
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have hscore : ∀ (_ : Fin P) (a : ι), a ∈ (measure ψ hψ).support →
      subspaceIndicator S a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _
    by_cases ha : a ∈ S <;> simp [subspaceIndicator, ha]
  have hhoef := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (fun _ : Fin P => measure ψ hψ) (fun _ => subspaceIndicator S) hscore hε
  have hmean : ∑ _r : Fin P, ∑ a : ι, (measure ψ hψ a).toReal * subspaceIndicator S a =
      (P : ℝ) * measureProb ψ S := by
    have h1 : ∑ a : ι, (measure ψ hψ a).toReal * subspaceIndicator S a = measureProb ψ S :=
      pmfMean_measure_subspaceIndicator ψ hψ S
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hevent : {ω : Fin P → ι | ε ≤ |sampleMean P (subspaceIndicator S) ω - measureProb ψ S|} =
      {ω : Fin P → ι | (Fintype.card (Fin P) : ℝ) * ε ≤
        |(∑ r : Fin P, subspaceIndicator S (ω r)) -
          ∑ _r : Fin P, ∑ a : ι, (measure ψ hψ a).toReal * subspaceIndicator S a|} := by
    ext ω
    rw [hmean, Fintype.card_fin]
    have hdiff : (∑ r : Fin P, subspaceIndicator S (ω r)) - (P : ℝ) * measureProb ψ S =
        (P : ℝ) * (sampleMean P (subspaceIndicator S) ω - measureProb ψ S) := by
      rw [sampleMean]
      field_simp [hPpos.ne']
    simp only [Set.mem_ofPred_eq, hdiff, abs_mul, abs_of_pos hPpos]
    exact (mul_le_mul_iff_right₀ hPpos).symm
  rw [hevent]
  simpa only [Fintype.card_fin] using hhoef

/-- **Dimension-independent quantum query complexity upper bound** (SI Sections S4–S5,
`main.tex:414, 418`): for every accuracy `ε > 0` and confidence `δ > 0`, there exists a single
shot count `P > 0` depending only on `(ε, δ)` — completely independent of the Hilbert space
dimension `Fintype.card ι` — such that `P` projective measurements estimate `measureProb ψ S`
within `ε` with failure probability at most `δ`. -/
theorem exists_dimension_independent_shot_count {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ P : ℕ, 0 < P ∧ ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) (S : Finset α),
      ((Cslib.Probability.PMF.pi fun _ : Fin P => measure ψ hψ).toOuterMeasure
        {ω | ε ≤ |sampleMean P (subspaceIndicator S) ω - measureProb ψ S|}).toReal ≤ δ := by
  let P : ℕ := Nat.ceil (Real.log (2 / δ) / (2 * ε ^ 2)) + 1
  have hP : 0 < P := Nat.succ_pos _
  refine ⟨P, hP, fun α _ _ ψ hψ S => ?_⟩
  refine (hoeffding_subspace_measureProb ψ hψ S hP hε.le).trans ?_
  have h2eps : 0 < 2 * ε ^ 2 := by positivity
  have hPge : Real.log (2 / δ) / (2 * ε ^ 2) ≤ (P : ℝ) := by
    have h1 : Real.log (2 / δ) / (2 * ε ^ 2) ≤ (Nat.ceil (Real.log (2 / δ) / (2 * ε ^ 2)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (Real.log (2 / δ) / (2 * ε ^ 2)) : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast Nat.le_succ _
    linarith
  have hmul : Real.log (2 / δ) ≤ 2 * (P : ℝ) * ε ^ 2 := by
    have h := (div_le_iff₀ h2eps).1 hPge
    linarith
  have hexp_le : Real.exp (-2 * (P : ℝ) * ε ^ 2) ≤ δ / 2 := by
    have hneg : -2 * (P : ℝ) * ε ^ 2 ≤ -Real.log (2 / δ) := by linarith
    calc
      Real.exp (-2 * (P : ℝ) * ε ^ 2) ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.2 hneg
      _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp [hδ.ne']
  linarith

end SamplingError

section PauliZObservable

/-- Single-qubit Pauli-`Z` matrix `σ_z = diag(1, -1)` indexed by `Bool` (`false = |0⟩`,
`true = |1⟩`). -/
@[expose] def pauliZ : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b : Bool => if b then (-1 : ℂ) else 1

/-- Multi-qubit observable `A = σ_z ⊗ I^{⊗(q-1)}` on `q` qubits indexed by
`Bool × Fin (2 ^ (q - 1))` (SI Section S5, Eq. S16, `main.tex:420`). -/
@[expose] def pauliZTensor (q : ℕ) :
    Matrix (Bool × Fin (2 ^ (q - 1))) (Bool × Fin (2 ^ (q - 1))) ℂ :=
  pauliZ ⊗ₖ (1 : Matrix (Fin (2 ^ (q - 1))) (Fin (2 ^ (q - 1))) ℂ)

/-- First half of the `q`-qubit computational basis (states with first qubit `|0⟩`,
i.e. `false`). -/
@[expose] def firstHalf (q : ℕ) : Finset (Bool × Fin (2 ^ (q - 1))) :=
  Finset.univ.filter fun p => p.1 = false

/-- Dimension of the `q`-qubit index space is `2^q` for every `q ≥ 1`. -/
theorem card_qubitIdx {q : ℕ} (hq : 1 ≤ q) :
    Fintype.card (Bool × Fin (2 ^ (q - 1))) = 2 ^ q := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 * 2 ^ (q - 1) = 2 ^ (q - 1 + 1) := by rw [pow_succ']
  rw [hpow, Nat.sub_add_cancel hq]

/-- Cardinality of the first-half projection subspace is `2^{q-1}`. -/
theorem card_firstHalf (q : ℕ) : (firstHalf q).card = 2 ^ (q - 1) := by
  have heq : firstHalf q = Finset.univ.map
      ⟨fun k : Fin (2 ^ (q - 1)) => (false, k), fun a b h => (Prod.mk.inj h).2⟩ := by
    ext ⟨b, k⟩
    cases b
    · simp only [firstHalf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, true_iff]
      exact ⟨k, rfl⟩
    · simp only [firstHalf, Finset.mem_filter, Finset.mem_univ, Bool.true_eq_false, and_false,
        Finset.mem_map, false_iff, not_exists]
      intro x hx
      exact absurd (Prod.mk.inj hx.2).1 Bool.false_ne_true
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Explicit diagonal form of `A = σ_z ⊗ I^{⊗(q-1)}`: `+1` on the first half and `-1` on the
second half. -/
theorem pauliZTensor_eq_diagonal (q : ℕ) :
    pauliZTensor q = Matrix.diagonal fun p : Bool × Fin (2 ^ (q - 1)) =>
      if p.1 then (-1 : ℂ) else 1 := by
  ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
  simp only [pauliZTensor, pauliZ, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hb : b₁ = b₂ <;> by_cases hk : k₁ = k₂ <;> simp [hb, hk]

/-- `A = σ_z ⊗ I^{⊗(q-1)}` is Hermitian for every `q`. -/
theorem pauliZTensor_isHermitian (q : ℕ) : (pauliZTensor q).IsHermitian := by
  rw [pauliZTensor_eq_diagonal, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext ⟨b, k⟩
  cases b <;> simp

/-- `A² = I` for `A = σ_z ⊗ I^{⊗(q-1)}`. -/
theorem pauliZTensor_sq_eq_one (q : ℕ) : pauliZTensor q * pauliZTensor q = 1 := by
  rw [pauliZTensor_eq_diagonal, Matrix.diagonal_mul_diagonal]
  ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
  cases b₁ <;> cases b₂ <;> simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Operator norm `‖σ_z ⊗ I^{⊗(q-1)}‖ = 1` for every `q`. -/
theorem pauliZTensor_norm_eq_one (q : ℕ) : ‖pauliZTensor q‖ = 1 := by
  rw [pauliZTensor_eq_diagonal, Matrix.l2_opNorm_diagonal]
  have hne : Nonempty (Bool × Fin (2 ^ (q - 1))) := ⟨(false, ⟨0, Nat.two_pow_pos _⟩)⟩
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro ⟨b, k⟩
    cases b <;> simp
  · have hle := norm_le_pi_norm (fun p : Bool × Fin (2 ^ (q - 1)) =>
        if p.1 then (-1 : ℂ) else 1) (false, ⟨0, Nat.two_pow_pos _⟩)
    simpa using hle

/-- `A = σ_z ⊗ I^{⊗(q-1)}` is nonzero for every `q`. -/
theorem pauliZTensor_ne_zero (q : ℕ) : pauliZTensor q ≠ 0 := by
  intro h
  have hnorm := pauliZTensor_norm_eq_one q
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Exact normalized observable `Ã = (A + ‖A‖ I) / (2 ‖A‖) = diag(1,…,1,0,…,0)`
(SI Section S5, Eq. S17, `main.tex:423-425`). -/
theorem normalizedObservable_pauliZTensor (q : ℕ) :
    normalizedObservable (pauliZTensor q) =
      Matrix.diagonal fun p : Bool × Fin (2 ^ (q - 1)) => if p.1 then (0 : ℂ) else 1 := by
  rw [normalizedObservable_eq_smul, pauliZTensor_norm_eq_one, pauliZTensor_eq_diagonal]
  ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply,
    smul_eq_mul, mul_one, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_ofNat]
  by_cases hb : b₁ = b₂
  · by_cases hk : k₁ = k₂
    · subst hb; subst hk
      cases b₁ <;> norm_num
    · simp [hb, hk]
  · simp [hb]

/-- Formalization note disproof (`main.tex:425`, Eq. S17): for every `q`, `A = σ_z ⊗ I^{⊗(q-1)}`
does NOT equal the diagonal projector `Ã = diag(1,…,1,0,…,0)` because `A` has `-1` (not `0`)
on the second half. -/
theorem pauliZTensor_ne_normalized (q : ℕ) :
    pauliZTensor q ≠ normalizedObservable (pauliZTensor q) := by
  intro heq
  let p : Bool × Fin (2 ^ (q - 1)) := (true, ⟨0, Nat.two_pow_pos _⟩)
  have h1 : pauliZTensor q p p = -1 := by
    rw [pauliZTensor_eq_diagonal]
    simp [p]
  have h2 : normalizedObservable (pauliZTensor q) p p = 0 := by
    rw [normalizedObservable_pauliZTensor]
    simp [p]
  have := congr_fun (congr_fun heq p) p
  rw [h1, h2] at this
  exact neg_ne_zero.2 one_ne_zero this

/-- Sharp repair of Eq. (S17) (`main.tex:425`): the Hermitian idempotent projector `L = Ã`
satisfies `Lᴴ = L`, `L * Lᴴ = Ã`, and `IsContraction Lᴴ`. -/
theorem normalizedObservable_pauliZTensor_factor (q : ℕ) :
    let L := normalizedObservable (pauliZTensor q)
    Lᴴ = L ∧ L * Lᴴ = normalizedObservable (pauliZTensor q) ∧ IsContraction Lᴴ := by
  intro L
  have hL_herm : Lᴴ = L := by
    change (normalizedObservable (pauliZTensor q))ᴴ = normalizedObservable (pauliZTensor q)
    rw [normalizedObservable_pauliZTensor, Matrix.diagonal_conjTranspose]
    congr 1
    funext ⟨b, k⟩
    cases b <;> simp
  have hL_sq : L * Lᴴ = normalizedObservable (pauliZTensor q) := by
    rw [hL_herm]
    change normalizedObservable (pauliZTensor q) * normalizedObservable (pauliZTensor q) =
      normalizedObservable (pauliZTensor q)
    rw [normalizedObservable_pauliZTensor, Matrix.diagonal_mul_diagonal]
    congr 1
    funext ⟨b, k⟩
    cases b <;> simp
  refine ⟨hL_herm, hL_sq, ?_⟩
  rw [isContraction_iff_conjTranspose_mul_le_one, Matrix.conjTranspose_conjTranspose, hL_sq]
  exact normalizedObservable_le_one (pauliZTensor_isHermitian q)

/-- Exact expectation identity (SI Section S5, Eq. S18, `main.tex:432`): for every `q`-qubit state
`ψ`, `Tr(Lᴴ |ψ⟩⟨ψ| L) = Tr(Ã |ψ⟩⟨ψ|) = measureProb ψ (firstHalf q) = ∑_{p ∈ firstHalf} |c_p|²`. -/
theorem trace_normalized_pauliZTensor_pureState (q : ℕ)
    (ψ : EuclideanSpace ℂ (Bool × Fin (2 ^ (q - 1)))) :
    let L := normalizedObservable (pauliZTensor q)
    Matrix.trace (Lᴴ * pureState ψ * L) = ((measureProb ψ (firstHalf q) : ℝ) : ℂ) ∧
    Matrix.trace (normalizedObservable (pauliZTensor q) * pureState ψ) =
      ((measureProb ψ (firstHalf q) : ℝ) : ℂ) := by
  intro L
  obtain ⟨_, hfac, _⟩ := normalizedObservable_pauliZTensor_factor q
  have hcyc : Matrix.trace (Lᴴ * pureState ψ * L) =
      Matrix.trace (normalizedObservable (pauliZTensor q) * pureState ψ) := by
    rw [Matrix.trace_mul_cycle Lᴴ (pureState ψ) L]
    change Matrix.trace (L * Lᴴ * pureState ψ) = _
    rw [hfac]
  have htr : Matrix.trace (normalizedObservable (pauliZTensor q) * pureState ψ) =
      ((measureProb ψ (firstHalf q) : ℝ) : ℂ) := by
    rw [normalizedObservable_pauliZTensor, Matrix.trace, measureProb,
      Complex.ofReal_sum, firstHalf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, pureState_apply, Complex.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
    cases hp : p.1 <;> simp
  exact ⟨hcyc.trans htr, htr⟩

/-- Exact observable recovery identity (SI Section S5, Eq. S19, `main.tex:433`):
for every unit `q`-qubit state `ψ`, `⟨A⟩ = 2 ⟨Ã⟩ - 1 = 2 measureProb ψ (firstHalf q) - 1`. -/
theorem trace_pauliZTensor_pureState (q : ℕ)
    {ψ : EuclideanSpace ℂ (Bool × Fin (2 ^ (q - 1)))} (hψ : ‖ψ‖ = 1) :
    Matrix.trace (pauliZTensor q * pureState ψ) =
      2 * ((measureProb ψ (firstHalf q) : ℝ) : ℂ) - 1 := by
  have htr1 : (pureState ψ).trace = 1 := by
    rw [trace_pureState, hψ, one_pow, Complex.ofReal_one]
  rw [trace_observable_recovery (pauliZTensor_ne_zero q) htr1, pauliZTensor_norm_eq_one,
    (trace_normalized_pauliZTensor_pureState q ψ).2]
  push_cast
  ring

end PauliZObservable

section QueryComplexityLowerBounds

/-- Adaptive deterministic classical coordinate-query algorithm querying complex amplitudes
`c_i = ψ.ofLp i` of a state vector `ψ : EuclideanSpace ℂ ι` and returning an estimate in `γ`. -/
inductive AmpQueryTree (ι γ : Type*) : Type _
  | leaf (val : γ) : AmpQueryTree ι γ
  | query (idx : ι) (branch : ℂ → AmpQueryTree ι γ) : AmpQueryTree ι γ

namespace AmpQueryTree

/-- Evaluate an adaptive coordinate-query decision tree on an amplitude vector `x : ι → ℂ`. -/
@[expose] def eval {ι γ : Type*} : AmpQueryTree ι γ → (ι → ℂ) → γ
  | leaf v, _ => v
  | query idx br, x => eval (br (x idx)) x

/-- Exact set of basis coordinates queried when executing `T` on amplitude vector `x`. -/
@[expose] def queriedSet {ι γ : Type*} [DecidableEq ι] :
    AmpQueryTree ι γ → (ι → ℂ) → Finset ι
  | leaf _, _ => ∅
  | query idx br, x => insert idx (queriedSet (br (x idx)) x)

/-- Exact number of coordinate queries performed when executing `T` on amplitude vector `x`. -/
@[expose] def queryCount {ι γ : Type*} : AmpQueryTree ι γ → (ι → ℂ) → ℕ
  | leaf _, _ => 0
  | query idx br, x => 1 + queryCount (br (x idx)) x

/-- The number of distinct queried coordinates never exceeds the query count. -/
theorem card_queriedSet_le_queryCount {ι γ : Type*} [DecidableEq ι] (T : AmpQueryTree ι γ)
    (x : ι → ℂ) : (T.queriedSet x).card ≤ T.queryCount x := by
  induction T with
  | leaf v => simp [queriedSet, queryCount]
  | query idx br ih =>
    simp only [queriedSet, queryCount]
    have hsub := ih (x idx)
    exact (Finset.card_insert_le _ _).trans (by omega)

/-- Adversary invariance: if two amplitude vectors `x` and `y` agree on every coordinate queried
during the execution of `T` on `x`, then `T` returns the exact same output on `x` and `y`. -/
theorem eval_eq_of_eq_on_queried {ι γ : Type*} [DecidableEq ι] (T : AmpQueryTree ι γ)
    {x y : ι → ℂ} (h : ∀ i ∈ T.queriedSet x, x i = y i) :
    T.eval x = T.eval y := by
  induction T with
  | leaf v => rfl
  | query idx br ih =>
    have hidx : x idx = y idx := h idx (Finset.mem_insert_self _ _)
    simp only [eval, hidx]
    refine ih (y idx) fun i hi => h i ?_
    rw [queriedSet, hidx]
    exact Finset.mem_insert_of_mem hi

end AmpQueryTree

/-- **Deterministic adaptive exponential query-complexity lower bound** (SI Section S5,
`main.tex:418, 436`): any deterministic classical algorithm querying fewer than `2^{q-1}`
amplitudes (on the zero-oracle path, hence in particular any algorithm with worst-case query budget
`< 2^{q-1}`) incurs additive error at least `1/2` on `⟨Ã⟩ = measureProb ψ (firstHalf q)` (and
hence error at least `1` on `⟨A⟩ = 2 ⟨Ã⟩ - 1`) for some unit `q`-qubit state `ψ`. -/
theorem deterministic_query_lower_bound (q : ℕ)
    (T : AmpQueryTree (Bool × Fin (2 ^ (q - 1))) ℝ)
    (hbudget : T.queryCount 0 < 2 ^ (q - 1)) :
    ∃ ψ : EuclideanSpace ℂ (Bool × Fin (2 ^ (q - 1))),
      ‖ψ‖ = 1 ∧ 1 / 2 ≤ |T.eval ψ.ofLp - measureProb ψ (firstHalf q)| := by
  set Q := T.queriedSet 0
  have hQcard : Q.card < 2 ^ (q - 1) :=
    (T.card_queriedSet_le_queryCount 0).trans_lt hbudget
  have hcard0 : Q.card < (firstHalf q).card := by rwa [card_firstHalf]
  have hcard1 : Q.card < (firstHalf q)ᶜ.card := by
    have hcompl : (firstHalf q)ᶜ.card = 2 ^ (q - 1) := by
      have hsum := Finset.card_add_card_compl (firstHalf q)
      have htot : Fintype.card (Bool × Fin (2 ^ (q - 1))) = 2 * 2 ^ (q - 1) := by
        simp [Fintype.card_prod]
      rw [card_firstHalf, htot] at hsum
      omega
    omega
  obtain ⟨i₀, hi₀_mem, hi₀_notQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard0
  obtain ⟨i₁, hi₁_mem, hi₁_notQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard1
  have heval0 : T.eval (ket i₀).ofLp = T.eval 0 := by
    symm
    refine T.eval_eq_of_eq_on_queried fun j hj => ?_
    have hjne : j ≠ i₀ := fun h => hi₀_notQ (h ▸ hj)
    simp [ket_apply, hjne]
  have heval1 : T.eval (ket i₁).ofLp = T.eval 0 := by
    symm
    refine T.eval_eq_of_eq_on_queried fun j hj => ?_
    have hjne : j ≠ i₁ := fun h => hi₁_notQ (h ▸ hj)
    simp [ket_apply, hjne]
  have hm0 : measureProb (ket i₀) (firstHalf q) = 1 := by
    simp [measureProb_ket, hi₀_mem]
  have hm1 : measureProb (ket i₁) (firstHalf q) = 0 := by
    simp [measureProb_ket, Finset.mem_compl.1 hi₁_mem]
  by_cases hhalf : T.eval 0 ≤ 1 / 2
  · refine ⟨ket i₀, norm_ket i₀, ?_⟩
    rw [heval0, hm0, abs_of_nonpos (by linarith)]
    linarith
  · refine ⟨ket i₁, norm_ket i₁, ?_⟩
    rw [heval1, hm1, sub_zero, abs_of_pos (by linarith)]
    linarith

/-- Helper: real-valued probability of a decidable event under a finite `PMF`. -/
private lemma pmf_toOuterMeasure_toReal_eq_sum {α : Type*} [Fintype α] (R : PMF α)
    (P : α → Prop) [DecidablePred P] :
    (R.toOuterMeasure {a | P a}).toReal = ∑ a : α, if P a then (R a).toReal else 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : P a <;> simp [Set.indicator, ha]
  · intro a _
    by_cases ha : P a
    · simpa [Set.indicator, ha] using R.apply_ne_top a
    · simp [Set.indicator, ha]

/-- **Randomized adaptive exponential query-complexity lower bound via Yao's minimax principle**
(SI Section S5, `main.tex:418, 436`): any finite distribution `R` over adaptive coordinate-query
trees `T_a` with expected query count at most `d` on the zero-oracle path (in particular, any
randomized algorithm with worst-case query budget `d`) that estimates `measureProb ψ (firstHalf q)`
within additive error `< 1/2` with failure probability `≤ δ` on every unit `q`-qubit state `ψ`
must make at least `(1 - 2 δ) · 2^{q-1}` queries. -/
theorem randomized_query_lower_bound {α : Type*} [Fintype α] (q : ℕ) (R : PMF α)
    (T : α → AmpQueryTree (Bool × Fin (2 ^ (q - 1))) ℝ) {d δ : ℝ}
    (hbudget : ∑ a : α, (R a).toReal * ((T a).queryCount 0 : ℝ) ≤ d)
    (hacc : ∀ ψ : EuclideanSpace ℂ (Bool × Fin (2 ^ (q - 1))), ‖ψ‖ = 1 →
      (R.toOuterMeasure {a | 1 / 2 ≤ |(T a).eval ψ.ofLp - measureProb ψ (firstHalf q)|}).toReal
        ≤ δ) :
    (1 - 2 * δ) * (2 ^ (q - 1) : ℝ) ≤ d := by
  classical
  let err0 : α → Fin (2 ^ (q - 1)) → ℝ := fun a k =>
    if 1 / 2 ≤ |(T a).eval (ket (false, k)).ofLp -
        measureProb (ket (false, k)) (firstHalf q)| then 1 else 0
  let err1 : α → Fin (2 ^ (q - 1)) → ℝ := fun a k =>
    if 1 / 2 ≤ |(T a).eval (ket (true, k)).ofLp -
        measureProb (ket (true, k)) (firstHalf q)| then 1 else 0
  let hit0 : α → Fin (2 ^ (q - 1)) → ℝ := fun a k =>
    if (false, k) ∈ (T a).queriedSet 0 then 1 else 0
  let hit1 : α → Fin (2 ^ (q - 1)) → ℝ := fun a k =>
    if (true, k) ∈ (T a).queriedSet 0 then 1 else 0
  have hpointwise : ∀ (a : α) (k : Fin (2 ^ (q - 1))),
      (1 : ℝ) ≤ err0 a k + err1 a k + hit0 a k + hit1 a k := by
    intro a k
    by_cases h0 : (false, k) ∈ (T a).queriedSet 0
    · have herr0 : 0 ≤ err0 a k := by dsimp [err0]; split_ifs <;> norm_num
      have herr1 : 0 ≤ err1 a k := by dsimp [err1]; split_ifs <;> norm_num
      have hhit1 : 0 ≤ hit1 a k := by dsimp [hit1]; split_ifs <;> norm_num
      have hhit0 : hit0 a k = 1 := by simp [hit0, h0]
      linarith
    · by_cases h1 : (true, k) ∈ (T a).queriedSet 0
      · have herr0 : 0 ≤ err0 a k := by dsimp [err0]; split_ifs <;> norm_num
        have herr1 : 0 ≤ err1 a k := by dsimp [err1]; split_ifs <;> norm_num
        have hhit0 : 0 ≤ hit0 a k := by simp [hit0, h0]
        have hhit1 : hit1 a k = 1 := by simp [hit1, h1]
        linarith
      · have heval0 : (T a).eval (ket (false, k)).ofLp = (T a).eval 0 := by
          symm
          refine (T a).eval_eq_of_eq_on_queried fun j hj => ?_
          have hjne : j ≠ (false, k) := fun h => h0 (h ▸ hj)
          simp [ket_apply, hjne]
        have heval1 : (T a).eval (ket (true, k)).ofLp = (T a).eval 0 := by
          symm
          refine (T a).eval_eq_of_eq_on_queried fun j hj => ?_
          have hjne : j ≠ (true, k) := fun h => h1 (h ▸ hj)
          simp [ket_apply, hjne]
        have hm0 : measureProb (ket (false, k)) (firstHalf q) = 1 := by
          rw [measureProb_ket]
          simp [firstHalf]
        have hm1 : measureProb (ket (true, k)) (firstHalf q) = 0 := by
          rw [measureProb_ket]
          simp [firstHalf]
        have hhit0 : hit0 a k = 0 := by simp [hit0, h0]
        have hhit1 : hit1 a k = 0 := by simp [hit1, h1]
        by_cases hhalf : (T a).eval 0 ≤ 1 / 2
        · have he0 : 1 / 2 ≤ |(T a).eval (ket (false, k)).ofLp -
              measureProb (ket (false, k)) (firstHalf q)| := by
            rw [heval0, hm0, abs_of_nonpos (by linarith)]
            linarith
          have herr0 : err0 a k = 1 := by dsimp [err0]; simp only [he0, ↓reduceIte]
          have herr1 : 0 ≤ err1 a k := by dsimp [err1]; split_ifs <;> norm_num
          linarith
        · have he1 : 1 / 2 ≤ |(T a).eval (ket (true, k)).ofLp -
              measureProb (ket (true, k)) (firstHalf q)| := by
            rw [heval1, hm1, sub_zero, abs_of_pos (by linarith)]
            linarith
          have herr1 : err1 a k = 1 := by dsimp [err1]; simp only [he1, ↓reduceIte]
          have herr0 : 0 ≤ err0 a k := by dsimp [err0]; split_ifs <;> norm_num
          linarith
  have hsum_le :
      ∑ a : α, ∑ k : Fin (2 ^ (q - 1)), (R a).toReal * (1 : ℝ) ≤
        ∑ a : α, ∑ k : Fin (2 ^ (q - 1)),
          (R a).toReal * (err0 a k + err1 a k + hit0 a k + hit1 a k) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_left (hpointwise a k) ENNReal.toReal_nonneg
  have hlhs : ∑ a : α, ∑ _k : Fin (2 ^ (q - 1)), (R a).toReal * (1 : ℝ) = (2 ^ (q - 1) : ℝ) := by
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, pmf_sum_toReal, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have herr0_le : ∑ a : α, ∑ k : Fin (2 ^ (q - 1)), (R a).toReal * err0 a k ≤
      δ * (2 ^ (q - 1) : ℝ) := by
    rw [Finset.sum_comm]
    calc
      ∑ k : Fin (2 ^ (q - 1)), ∑ a : α, (R a).toReal * err0 a k
          ≤ ∑ _k : Fin (2 ^ (q - 1)), δ := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h := hacc (ket (false, k)) (norm_ket _)
            rw [pmf_toOuterMeasure_toReal_eq_sum] at h
            refine le_trans ?_ h
            refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
            dsimp [err0]
            split_ifs <;> ring
      _ = δ * (2 ^ (q - 1) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
            push_cast; rfl
  have herr1_le : ∑ a : α, ∑ k : Fin (2 ^ (q - 1)), (R a).toReal * err1 a k ≤
      δ * (2 ^ (q - 1) : ℝ) := by
    rw [Finset.sum_comm]
    calc
      ∑ k : Fin (2 ^ (q - 1)), ∑ a : α, (R a).toReal * err1 a k
          ≤ ∑ _k : Fin (2 ^ (q - 1)), δ := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h := hacc (ket (true, k)) (norm_ket _)
            rw [pmf_toOuterMeasure_toReal_eq_sum] at h
            refine le_trans ?_ h
            refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
            dsimp [err1]
            split_ifs <;> ring
      _ = δ * (2 ^ (q - 1) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
            push_cast; rfl
  have hhit_le : ∑ a : α, ∑ k : Fin (2 ^ (q - 1)),
      (R a).toReal * (hit0 a k + hit1 a k) ≤ d := by
    have hcard_eq : ∀ a : α,
        ∑ k : Fin (2 ^ (q - 1)), (hit0 a k + hit1 a k) = (((T a).queriedSet 0).card : ℝ) := by
      intro a
      have htot : (∑ p : Bool × Fin (2 ^ (q - 1)),
          if p ∈ (T a).queriedSet 0 then (1 : ℝ) else 0) =
          (((T a).queriedSet 0).card : ℝ) := by
        simp [Finset.sum_ite_mem]
      rw [← htot, Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
    calc
      ∑ a : α, ∑ k : Fin (2 ^ (q - 1)), (R a).toReal * (hit0 a k + hit1 a k)
          = ∑ a : α, (R a).toReal * (((T a).queriedSet 0).card : ℝ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum, hcard_eq a]
      _ ≤ ∑ a : α, (R a).toReal * ((T a).queryCount 0 : ℝ) := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            exact_mod_cast (T a).card_queriedSet_le_queryCount 0
      _ ≤ d := hbudget
  have hrhs_split :
      ∑ a : α, ∑ k : Fin (2 ^ (q - 1)),
        (R a).toReal * (err0 a k + err1 a k + hit0 a k + hit1 a k) =
      (∑ a : α, ∑ k : Fin (2 ^ (q - 1)), (R a).toReal * err0 a k) +
      (∑ a : α, ∑ k : Fin (2 ^ (q - 1)), (R a).toReal * err1 a k) +
      (∑ a : α, ∑ k : Fin (2 ^ (q - 1)), (R a).toReal * (hit0 a k + hit1 a k)) := by
    have hterm : ∀ (a : α) (k : Fin (2 ^ (q - 1))),
        (R a).toReal * (err0 a k + err1 a k + hit0 a k + hit1 a k) =
          (R a).toReal * err0 a k + (R a).toReal * err1 a k +
            (R a).toReal * (hit0 a k + hit1 a k) := fun a k => by ring
    simp_rw [hterm, Finset.sum_add_distrib]
  rw [hlhs, hrhs_split] at hsum_le
  linarith

end QueryComplexityLowerBounds

section TotalComplexityComparison

/-- Total quantum complexity `P * Q` from `P` independent measurement circuits of execution cost
`Q` (SI Section S5, `main.tex:418`). -/
@[expose] def quantumTotalCost (P Q : ℝ) : ℝ := P * Q

/-- Total classical complexity `Q + c * n` combining execution cost `Q` with `O(n)` classical
observable readout (SI Section S5, `main.tex:418`). -/
@[expose] def classicalTotalCost (Q c n : ℝ) : ℝ := Q + c * n

/-- Total complexity separation for sublinear execution cost (`Q(n) = o(n)`, `main.tex:418, 436`):
for any fixed shot budget `P > 0` and classical readout constant `c > 0`, `quantumTotalCost P (Q n)`
is strictly smaller than `classicalTotalCost (Q n) c n` for all sufficiently large `n`. -/
theorem quantumTotalCost_lt_classicalTotalCost_of_sublinear {P c : ℝ} (hP : 0 < P) (hc : 0 < c)
    {Q : ℕ → ℝ} (hQ : Tendsto (fun n : ℕ => Q n / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, quantumTotalCost P (Q n) < classicalTotalCost (Q n) c (n : ℝ) := by
  have hbound : 0 < c / (P + 1) := by positivity
  have hev := (Metric.tendsto_atTop.1 hQ) (c / (P + 1)) hbound
  rcases hev with ⟨N, hN⟩
  refine Filter.eventually_atTop.2 ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hdist := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero] at hdist
  have hq_le : Q n / (n : ℝ) < c / (P + 1) := (le_abs_self _).trans_lt hdist
  have hQn_lt : Q n < (c / (P + 1)) * (n : ℝ) := (div_lt_iff₀ hnpos).1 hq_le
  have hPQ : (P - 1) * Q n < c * (n : ℝ) := by
    by_cases hP1 : P ≤ 1
    · have hneg : -(c / (P + 1)) < Q n / (n : ℝ) := by
        have := (abs_lt.1 hdist).1; linarith
      have hQn_gt : -(c / (P + 1)) * (n : ℝ) < Q n := by
        have := (lt_div_iff₀ hnpos).1 hneg; linarith
      have h1 : (P - 1) * Q n ≤ (1 - P) * ((c / (P + 1)) * (n : ℝ)) := by nlinarith
      have h2 : (1 - P) / (P + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have h3 : (1 - P) * ((c / (P + 1)) * (n : ℝ)) = ((1 - P) / (P + 1)) * (c * (n : ℝ)) := by
        ring
      nlinarith [mul_pos hc hnpos]
    · have hP1' : 0 < P - 1 := by linarith
      have h1 : (P - 1) * Q n < (P - 1) * ((c / (P + 1)) * (n : ℝ)) :=
        mul_lt_mul_of_pos_left hQn_lt hP1'
      have h2 : (P - 1) / (P + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have h3 : (P - 1) * ((c / (P + 1)) * (n : ℝ)) = ((P - 1) / (P + 1)) * (c * (n : ℝ)) := by
        ring
      nlinarith [mul_pos hc hnpos]
  simp only [quantumTotalCost, classicalTotalCost]
  linarith

/-- Total complexity separation for logarithmic execution cost `Q(n) = C log n + D`
(SI Section S5, `main.tex:418, 436`). -/
theorem quantumTotalCost_lt_classicalTotalCost_log {P c : ℝ} (hP : 0 < P) (hc : 0 < c)
    (C D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      quantumTotalCost P (C * Real.log (n : ℝ) + D) <
        classicalTotalCost (C * Real.log (n : ℝ) + D) c (n : ℝ) := by
  refine quantumTotalCost_lt_classicalTotalCost_of_sublinear hP hc ?_
  have hlog_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => D / (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := D)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using h
  have hcomb := ((tendsto_const_nhds (x := C)).mul hlog_div).add hinv
  have hzero : C * 0 + 0 = (0 : ℝ) := by ring
  rw [hzero] at hcomb
  refine hcomb.congr fun n => ?_
  ring

/-- Threshold converse (SI Section S5, `main.tex:418`): when execution complexity `Q` scales at
least linearly (`c₀ n ≤ Q`), the quantum algorithm has no asymptotic total-complexity advantage
over classical evaluation: `classicalTotalCost Q c n ≤ (1 + c / c₀) * quantumTotalCost P Q`. -/
theorem classicalTotalCost_le_const_mul_quantumTotalCost_of_linear {P Q c c₀ n : ℝ}
    (hP : 1 ≤ P) (hc : 0 ≤ c) (hc₀ : 0 < c₀) (hQ : c₀ * n ≤ Q) (hQ_nonneg : 0 ≤ Q) :
    classicalTotalCost Q c n ≤ (1 + c / c₀) * quantumTotalCost P Q := by
  have hn_le : n ≤ Q / c₀ := (le_div_iff₀ hc₀).2 (by linarith)
  have hcn : c * n ≤ (c / c₀) * Q := by
    calc
      c * n ≤ c * (Q / c₀) := mul_le_mul_of_nonneg_left hn_le hc
      _ = (c / c₀) * Q := by ring
  have hQ_le_PQ : Q ≤ P * Q := by nlinarith
  have hc_ratio_nonneg : 0 ≤ c / c₀ := div_nonneg hc hc₀.le
  simp only [classicalTotalCost, quantumTotalCost]
  nlinarith

/-- Non-degenerate joint witness on `q = 2` qubits (`n = 4` dimensions): verifies the exact
observable identities, Eq. (S17) disproof + sharp repair, non-trivial projection probability
`3 / 4`, and strict quantum total-complexity advantage for constant-cost observable readout. -/
theorem complexityAdvantage_nonvacuity_witness :
    ∃ (ψ : EuclideanSpace ℂ (Bool × Fin (2 ^ (2 - 1)))),
      ‖ψ‖ = 1 ∧
      pauliZTensor 2 ≠ normalizedObservable (pauliZTensor 2) ∧
      measureProb ψ (firstHalf 2) = 3 / 4 ∧
      Matrix.trace (pauliZTensor 2 * pureState ψ) = (1 / 2 : ℂ) ∧
      quantumTotalCost 10 1 < classicalTotalCost 1 1 100 := by
  let ψ : EuclideanSpace ℂ (Bool × Fin (2 ^ (2 - 1))) :=
    WithLp.toLp 2 fun p =>
      if p = (false, ⟨0, by decide⟩) then ((Real.sqrt (3 / 4 : ℝ) : ℝ) : ℂ)
      else if p = (true, ⟨0, by decide⟩) then ((1 / 2 : ℝ) : ℂ)
      else 0
  have hnorm_sq : ‖ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ y : Fin 2, ‖ψ.ofLp (true, y)‖ ^ 2) + (∑ y : Fin 2, ‖ψ.ofLp (false, y)‖ ^ 2) = 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ψ]
    norm_num
    rw [div_pow, sq_abs, sq_abs, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hψ : ‖ψ‖ = 1 := by
    nlinarith [norm_nonneg ψ]
  have hmp : measureProb ψ (firstHalf 2) = 3 / 4 := by
    rw [measureProb, firstHalf, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ y : Fin 2, if (true, y).1 = false then ‖ψ.ofLp (true, y)‖ ^ 2 else 0) +
      (∑ y : Fin 2, if (false, y).1 = false then ‖ψ.ofLp (false, y)‖ ^ 2 else 0) = 3 / 4
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ψ]
    norm_num
    rw [div_pow, sq_abs, sq_abs, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  refine ⟨ψ, hψ, pauliZTensor_ne_normalized 2, hmp, ?_, ?_⟩
  · rw [trace_pauliZTensor_pureState 2 hψ, hmp]
    push_cast
    ring
  · norm_num [quantumTotalCost, classicalTotalCost]

end TotalComplexityComparison

end Papers.arxiv_2101_05287
