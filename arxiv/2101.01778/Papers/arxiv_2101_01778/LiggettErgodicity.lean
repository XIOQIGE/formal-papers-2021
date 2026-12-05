module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_01778.Defs
public import «Papers».arxiv_2101_01778.ErgodicityConstants
public import «Papers».arxiv_2101_01778.FellerSemigroup
public import «Papers».arxiv_2101_01778.OscillationSeminorm
public import «Papers».arxiv_2101_01778.OscillationContraction

import PaperLib.Analysis.Semigroups.Approximation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Ergodicity of the Interacting Particle System for Game $C'$ (Theorem 1)

This module proves Theorem 1 (``) of Choi (2021): whenever
$p_0, p_1, p_2, p_3 \in [0, 1]$, $\gamma \in [0, 1]$, and `ergodicityCondition p γ` holds,
the infinite-volume interacting particle system `cPrimeSemigroup` is ergodic
(`IsErgodicSemigroup`), admitting a unique invariant probability measure $\pi$ on
$\Sigma := \{0, 1\}^{\mathbb{Z}}$ with uniform convergence $S(t)f \to \int f \, d\pi$ for every
$f \in C(\Sigma, \mathbb{R})$.

The proof passes finite-circle resolvent contraction (`OscillationContraction.lean`) through the
Yosida approximation to `discCPrimeSemigroup`, transfers exponential oscillation decay to
`cPrimeSemigroup` via varying-space Trotter--Kato convergence, and extracts the invariant
probability measure by the Riesz--Markov--Kakutani representation theorem.

## Main declarations

- `Papers.arxiv_2101_01778.IsInvariantProbMeasure`,
  `Papers.arxiv_2101_01778.IsErgodicSemigroup`: semigroup invariance and ergodicity predicates.
- `Papers.arxiv_2101_01778.totalOsc_exp_yosidaApproximation_le`,
  `Papers.arxiv_2101_01778.totalOsc_discCPrimeSemigroup_le`,
  `Papers.arxiv_2101_01778.abs_cPrimeSemigroup_sub_le_of_hasCylinderSupport`: finite- and
  infinite-volume exponential oscillation decay under `ergodicityCondition`.
- `Papers.arxiv_2101_01778.cPrimeSemigroup_unique_invariant_of_ergodicityCondition`,
  `Papers.arxiv_2101_01778.cPrimeSemigroup_ergodic`: Theorem 1 (``).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`):
- Section 2, Theorem 1 (``, lines 250–256): `cPrimeSemigroup_ergodic`,
  `cPrimeSemigroup_unique_invariant_of_ergodicityCondition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory ProbabilityTheory Filter
open scoped CompactlySupported NNReal Topology

noncomputable section

/-! ### Invariant probability measures and semigroup ergodicity -/

section ErgodicityPredicates

/-- A probability measure $\pi$ on $\Sigma := \mathbb{Z} \to \mathrm{Bool}$ is invariant for a
strongly continuous semigroup $S$ on $C(\Sigma, \mathbb{R})$ if
$\int S(t) f \, d\pi = \int f \, d\pi$ for all $t \ge 0$ and $f \in C(\Sigma, \mathbb{R})$. -/
def IsInvariantProbMeasure
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ))
    (π : ProbabilityMeasure (ℤ → Bool)) : Prop :=
  ∀ (t : ℝ≥0) (f : C(ℤ → Bool, ℝ)),
    ∫ η, S t f η ∂(π : Measure (ℤ → Bool)) = ∫ η, f η ∂(π : Measure (ℤ → Bool))

/-- Definitional unfolding of `IsInvariantProbMeasure`. -/
theorem isInvariantProbMeasure_def
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ))
    (π : ProbabilityMeasure (ℤ → Bool)) :
    IsInvariantProbMeasure S π =
      (∀ (t : ℝ≥0) (f : C(ℤ → Bool, ℝ)),
        ∫ η, S t f η ∂(π : Measure (ℤ → Bool)) = ∫ η, f η ∂(π : Measure (ℤ → Bool))) := by
  simp [IsInvariantProbMeasure]

/-- Characterization of `IsInvariantProbMeasure`. -/
@[simp, grind =]
theorem isInvariantProbMeasure_iff
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ)}
    {π : ProbabilityMeasure (ℤ → Bool)} :
    IsInvariantProbMeasure S π ↔
      ∀ (t : ℝ≥0) (f : C(ℤ → Bool, ℝ)),
        ∫ η, S t f η ∂(π : Measure (ℤ → Bool)) = ∫ η, f η ∂(π : Measure (ℤ → Bool)) := by
  simp [IsInvariantProbMeasure]

/-- A strongly continuous semigroup $S$ on $C(\Sigma, \mathbb{R})$ is ergodic if there exists a
unique invariant probability measure $\pi$ such that $\|S(t)f - \int f \, d\pi\|_\infty \to 0$ as
$t \to \infty$ for every $f \in C(\Sigma, \mathbb{R})$. -/
def IsErgodicSemigroup
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ)) : Prop :=
  ∃! π : ProbabilityMeasure (ℤ → Bool),
    IsInvariantProbMeasure S π ∧
      ∀ f : C(ℤ → Bool, ℝ),
        Tendsto
          (fun t : ℝ≥0 ↦
            ‖S t f - ContinuousMap.const (ℤ → Bool) (∫ η, f η ∂(π : Measure (ℤ → Bool)))‖)
          atTop (𝓝 0)

/-- Definitional unfolding of `IsErgodicSemigroup`. -/
theorem isErgodicSemigroup_def
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ)) :
    IsErgodicSemigroup S =
      (∃! π : ProbabilityMeasure (ℤ → Bool),
        IsInvariantProbMeasure S π ∧
          ∀ f : C(ℤ → Bool, ℝ),
            Tendsto
              (fun t : ℝ≥0 ↦
                ‖S t f - ContinuousMap.const (ℤ → Bool) (∫ η, f η ∂(π : Measure (ℤ → Bool)))‖)
              atTop (𝓝 0)) := by
  simp [IsErgodicSemigroup]

/-- Characterization of `IsErgodicSemigroup`. -/
@[simp, grind =]
theorem isErgodicSemigroup_iff
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ)} :
    IsErgodicSemigroup S ↔
      ∃! π : ProbabilityMeasure (ℤ → Bool),
        IsInvariantProbMeasure S π ∧
          ∀ f : C(ℤ → Bool, ℝ),
            Tendsto
              (fun t : ℝ≥0 ↦
                ‖S t f - ContinuousMap.const (ℤ → Bool) (∫ η, f η ∂(π : Measure (ℤ → Bool)))‖)
              atTop (𝓝 0) := by
  simp [IsErgodicSemigroup]

private theorem integral_const_real_prob (ν : ProbabilityMeasure (ℤ → Bool)) (c : ℝ) :
    ∫ _ : ℤ → Bool, c ∂(ν : Measure (ℤ → Bool)) = c := by
  rw [integral_const, smul_eq_mul, ProbabilityMeasure.measureReal_eq_coe_coeFn,
    ProbabilityMeasure.coeFn_univ, NNReal.coe_one, one_mul]

/-- Weak convergence $\int S(t) f \, d\nu \to \int f \, d\pi$ for any initial probability
measure $\nu$ when $S(t)f \to \int f \, d\pi$ uniformly. -/
theorem tendsto_integral_of_tendsto_const
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ)}
    {π : ProbabilityMeasure (ℤ → Bool)}
    (hconv : ∀ f : C(ℤ → Bool, ℝ),
      Tendsto
        (fun t : ℝ≥0 ↦
          ‖S t f - ContinuousMap.const (ℤ → Bool) (∫ η, f η ∂(π : Measure (ℤ → Bool)))‖)
        atTop (𝓝 0))
    (ν : ProbabilityMeasure (ℤ → Bool)) (f : C(ℤ → Bool, ℝ)) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ η, S t f η ∂(ν : Measure (ℤ → Bool)))
      atTop (𝓝 (∫ η, f η ∂(π : Measure (ℤ → Bool)))) := by
  let c : ℝ := ∫ η, f η ∂(π : Measure (ℤ → Bool))
  let μ : Measure (ℤ → Bool) := ν
  have hint : ∀ g : C(ℤ → Bool, ℝ), Integrable g μ := fun g ↦
    Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Eventually.of_forall g.norm_coe_le_norm)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (hconv f)
  have hc : c = ∫ η, ContinuousMap.const (ℤ → Bool) c η ∂μ := by
    simpa only [ContinuousMap.const_apply] using (integral_const_real_prob ν c).symm
  have hsub : (∫ η, S t f η ∂μ) - c =
      ∫ η, (S t f - ContinuousMap.const (ℤ → Bool) c) η ∂μ := by
    conv_lhs => rw [hc]
    rw [← integral_sub (hint (S t f)) (hint (ContinuousMap.const (ℤ → Bool) c))]
    rfl
  rw [Real.norm_eq_abs, hsub]
  calc |∫ η, (S t f - ContinuousMap.const (ℤ → Bool) c) η ∂μ|
      ≤ ∫ η, |(S t f - ContinuousMap.const (ℤ → Bool) c) η| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          fun η ↦ (S t f - ContinuousMap.const (ℤ → Bool) c) η
    _ ≤ ∫ _ : ℤ → Bool, ‖S t f - ContinuousMap.const (ℤ → Bool) c‖ ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _) (Eventually.of_forall fun η ↦
            (S t f - ContinuousMap.const (ℤ → Bool) c).norm_coe_le_norm η)
    _ = ‖S t f - ContinuousMap.const (ℤ → Bool) c‖ := integral_const_real_prob ν _

private lemma eq_of_tendsto_const_of_isInvariantProbMeasure
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ)}
    {π π' : ProbabilityMeasure (ℤ → Bool)}
    (hconv : ∀ f : C(ℤ → Bool, ℝ),
      Tendsto
        (fun t : ℝ≥0 ↦
          ‖S t f - ContinuousMap.const (ℤ → Bool) (∫ η, f η ∂(π : Measure (ℤ → Bool)))‖)
        atTop (𝓝 0))
    (hπ' : IsInvariantProbMeasure S π') : π' = π := by
  have heq : ∀ f : C(ℤ → Bool, ℝ),
      ∫ η, f η ∂(π' : Measure (ℤ → Bool)) = ∫ η, f η ∂(π : Measure (ℤ → Bool)) := by
    intro f
    have hlim := tendsto_integral_of_tendsto_const hconv π' f
    have hconst : (fun t : ℝ≥0 ↦ ∫ η, S t f η ∂(π' : Measure (ℤ → Bool))) =
        fun _ ↦ ∫ η, f η ∂(π' : Measure (ℤ → Bool)) := funext fun t ↦ hπ' t f
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  exact Subtype.ext <| ext_of_forall_integral_eq_of_IsFiniteMeasure
    (μ := (π' : Measure (ℤ → Bool))) (ν := (π : Measure (ℤ → Bool)))
    fun g ↦ heq g.toContinuousMap

/-- Every ergodic semigroup admits a unique invariant probability measure. -/
theorem IsErgodicSemigroup.existsUnique_isInvariantProbMeasure
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ)}
    (hS : IsErgodicSemigroup S) :
    ∃! π : ProbabilityMeasure (ℤ → Bool), IsInvariantProbMeasure S π := by
  obtain ⟨π, ⟨hπ, hconv⟩, _⟩ := hS
  exact ⟨π, hπ, fun π' hπ' ↦ eq_of_tendsto_const_of_isInvariantProbMeasure hconv hπ'⟩

/-- Any two invariant probability measures for an ergodic semigroup coincide. -/
theorem IsErgodicSemigroup.eq_of_isInvariantProbMeasure
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup C(ℤ → Bool, ℝ)}
    (hS : IsErgodicSemigroup S) {π π' : ProbabilityMeasure (ℤ → Bool)}
    (hπ : IsInvariantProbMeasure S π) (hπ' : IsInvariantProbMeasure S π') : π' = π := by
  obtain ⟨π₀, -, huniq⟩ := hS.existsUnique_isInvariantProbMeasure
  exact (huniq π' hπ').trans (huniq π hπ).symm

end ErgodicityPredicates

/-! ### Yosida passage, finite-circle decay, and infinite-volume oscillation decay -/

section ExponentialDecay

/-- Finite-circle Yosida exponential oscillation decay:
$\|\exp(t A_\mu) g\|_\mathrm{osc} \le \exp(-t\mu\theta / (\mu + \theta)) \|g\|_\mathrm{osc}$. -/
theorem totalOsc_exp_yosidaApproximation_le {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) {μ : ℝ} (hμ : 0 < μ) (t : ℝ≥0) (n : ℕ) (g : Z_N n) :
    totalOsc n (NormedSpace.exp
        ((t : ℝ) • LinearPMap.yosidaApproximation (discCPrimeSemigroup p γ n).generator μ) g) ≤
      Real.exp (-((t : ℝ) * μ * (liggettEps p γ - liggettM p γ) /
        (μ + (liggettEps p γ - liggettM p γ)))) * totalOsc n g := by
  let Sₙ := discCPrimeSemigroup p γ n
  let θ : ℝ := liggettEps p γ - liggettM p γ
  have hθ : 0 < θ := sub_pos.mpr ((liggettM_lt_liggettEps_iff p γ).mpr hErg)
  have hμθ : 0 < μ + θ := add_pos hμ hθ
  let r : ℝ := μ / (μ + θ)
  have hr0 : 0 ≤ r := div_nonneg hμ.le hμθ.le
  let Tμ : Z_N n →L[ℝ] Z_N n := μ • LinearPMap.resolvent Sₙ.generator μ
  have hTpow : ∀ k : ℕ, ∀ v : Z_N n, totalOsc n ((Tμ ^ k) v) ≤ r ^ k * totalOsc n v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ']
      change totalOsc n (Tμ ((Tμ ^ k) v)) ≤ r ^ (k + 1) * totalOsc n v
      calc totalOsc n (Tμ ((Tμ ^ k) v))
          ≤ r * totalOsc n ((Tμ ^ k) v) :=
            totalOsc_smul_resolvent_discCPrimeSemigroup_le hp hγ0 hγ1 hErg hμ n _
        _ ≤ r * (r ^ k * totalOsc n v) := mul_le_mul_of_nonneg_left (ih v) hr0
        _ = r ^ (k + 1) * totalOsc n v := by rw [pow_succ']; ring
  let s : ℝ := (t : ℝ) * μ
  have hs0 : 0 ≤ s := mul_nonneg t.coe_nonneg hμ.le
  have hsplit :
      NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation Sₙ.generator μ) g =
        Real.exp (-s) • NormedSpace.exp (s • Tμ) g := by
    have hsmul : ((t : ℝ) * μ ^ 2) • LinearPMap.resolvent Sₙ.generator μ = s • Tμ := by
      dsimp only [s, Tμ]
      rw [smul_smul]
      congr 1
      ring
    rw [TauCeti.Semigroups.exp_yosidaApproximation, NormedSpace.exp_real_smul_one, hsmul]
    rfl
  have hhasSum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * s ^ k) • (Tμ ^ k) g)
      (NormedSpace.exp (s • Tμ) g) := by
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • Tμ)).mapL
      (ContinuousLinearMap.apply ℝ (Z_N n) g)).congr_fun fun k ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, smul_pow, FunLike.coe_smul,
      Pi.smul_apply, smul_smul]
  have htend_lhs :
      Tendsto (fun M : ℕ ↦
          totalOsc n (∑ k ∈ Finset.range M, ((k.factorial : ℝ)⁻¹ * s ^ k) • (Tμ ^ k) g))
        atTop (𝓝 (totalOsc n (NormedSpace.exp (s • Tμ) g))) :=
    (continuous_totalOsc n).continuousAt.tendsto.comp hhasSum.tendsto_sum_nat
  have htend_rhs :
      Tendsto (fun M : ℕ ↦
          (∑ k ∈ Finset.range M, (k.factorial : ℝ)⁻¹ * (s * r) ^ k) * totalOsc n g)
        atTop (𝓝 (Real.exp (s * r) * totalOsc n g)) := by
    have hreal : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (s * r) ^ k) (Real.exp (s * r)) := by
      simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s * r)
    exact hreal.tendsto_sum_nat.mul_const (totalOsc n g)
  have hpart : ∀ M : ℕ,
      totalOsc n (∑ k ∈ Finset.range M, ((k.factorial : ℝ)⁻¹ * s ^ k) • (Tμ ^ k) g) ≤
        (∑ k ∈ Finset.range M, (k.factorial : ℝ)⁻¹ * (s * r) ^ k) * totalOsc n g := by
    intro M
    refine (totalOsc_finset_sum_le n (Finset.range M) _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hc : 0 ≤ (k.factorial : ℝ)⁻¹ * s ^ k :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hs0 k)
    rw [totalOsc_smul, abs_of_nonneg hc]
    calc ((k.factorial : ℝ)⁻¹ * s ^ k) * totalOsc n ((Tμ ^ k) g)
        ≤ ((k.factorial : ℝ)⁻¹ * s ^ k) * (r ^ k * totalOsc n g) :=
          mul_le_mul_of_nonneg_left (hTpow k g) hc
      _ = (k.factorial : ℝ)⁻¹ * (s * r) ^ k * totalOsc n g := by rw [mul_pow]; ring
  have hexp_bound : totalOsc n (NormedSpace.exp (s • Tμ) g) ≤ Real.exp (s * r) * totalOsc n g :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hpart)
  rw [hsplit, totalOsc_smul, abs_of_pos (Real.exp_pos (-s))]
  calc Real.exp (-s) * totalOsc n (NormedSpace.exp (s • Tμ) g)
      ≤ Real.exp (-s) * (Real.exp (s * r) * totalOsc n g) :=
        mul_le_mul_of_nonneg_left hexp_bound (Real.exp_nonneg _)
    _ = Real.exp (-s + s * r) * totalOsc n g := by rw [← mul_assoc, ← Real.exp_add]
    _ = Real.exp (-((t : ℝ) * μ * θ / (μ + θ))) * totalOsc n g := by
        congr 2
        dsimp only [s, r]
        field_simp [hμθ.ne']
        ring

/-- Finite-circle exponential oscillation decay:
$\|S_{n}(t) g\|_\mathrm{osc} \le \exp(-(\varepsilon - M) t) \|g\|_\mathrm{osc}$ for all $t \ge 0$
and $g \in Z_n$. -/
theorem totalOsc_discCPrimeSemigroup_le {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) (t : ℝ≥0) (n : ℕ) (g : Z_N n) :
    totalOsc n (discCPrimeSemigroup p γ n t g) ≤
      Real.exp (-(liggettEps p γ - liggettM p γ) * (t : ℝ)) * totalOsc n g := by
  let Sₙ := discCPrimeSemigroup p γ n
  let θ : ℝ := liggettEps p γ - liggettM p γ
  have htend_lhs :
      Tendsto (fun μ : ℝ ↦ totalOsc n (NormedSpace.exp
        ((t : ℝ) • LinearPMap.yosidaApproximation Sₙ.generator μ) g))
        atTop (𝓝 (totalOsc n (Sₙ t g))) :=
    (continuous_totalOsc n).continuousAt.tendsto.comp
      (Sₙ.tendsto_exp_yosidaApproximation_generator t g)
  have hfrac : Tendsto (fun μ : ℝ ↦ μ / (μ + θ)) atTop (𝓝 1) := by
    have hdiv0 : Tendsto (fun μ : ℝ ↦ θ / (μ + θ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    have h1 : (fun μ : ℝ ↦ 1 - θ / (μ + θ)) =ᶠ[atTop] fun μ ↦ μ / (μ + θ) := by
      filter_upwards [eventually_gt_atTop (max (-θ) 0)] with μ hμ
      have hne : μ + θ ≠ 0 := by linarith [le_max_left (-θ) 0]
      field_simp [hne]
      ring
    have hsub : Tendsto (fun μ : ℝ ↦ 1 - θ / (μ + θ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv0
    rw [sub_zero] at hsub
    exact hsub.congr' h1
  have htend_rhs :
      Tendsto (fun μ : ℝ ↦
        Real.exp (-((t : ℝ) * μ * θ / (μ + θ))) * totalOsc n g)
        atTop (𝓝 (Real.exp (-θ * (t : ℝ)) * totalOsc n g)) := by
    have harg : Tendsto (fun μ : ℝ ↦ -((t : ℝ) * μ * θ / (μ + θ))) atTop (𝓝 (-θ * (t : ℝ))) := by
      have heq : (fun μ : ℝ ↦ (-θ * (t : ℝ)) * (μ / (μ + θ))) =
          fun μ ↦ -((t : ℝ) * μ * θ / (μ + θ)) := funext fun μ ↦ by ring
      simpa only [heq, mul_one] using ((tendsto_const_nhds (x := -θ * (t : ℝ))).mul hfrac)
    exact ((Real.continuous_exp.tendsto _).comp harg).mul_const (totalOsc n g)
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
  exact totalOsc_exp_yosidaApproximation_le hp hγ0 hγ1 hErg hμ t n g

/-- Infinite-volume exponential oscillation decay for cylinder observables: if $f$ depends only on
$[-K, K]$ and `ergodicityCondition p γ` holds, then for all $t \ge 0$ and
$\eta_1, \eta_2 \in \Sigma$,
$|(S(t)f)(\eta_1) - (S(t)f)(\eta_2)| \le \exp(-(\varepsilon - M) t) \cdot 2(2K+1)\|f\|$. -/
theorem abs_cPrimeSemigroup_sub_le_of_hasCylinderSupport {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) {K : ℕ} {f : C(ℤ → Bool, ℝ)}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    (t : ℝ≥0) (η₁ η₂ : ℤ → Bool) :
    |(cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t f η₁ -
      (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t f η₂| ≤
      Real.exp (-(liggettEps p γ - liggettM p γ) * (t : ℝ)) *
        ((2 * (K : ℝ) + 1) * (2 * ‖f‖)) := by
  let S := (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup
  let θ : ℝ := liggettEps p γ - liggettM p γ
  have hproj := (tendstoSemigroupSOT_discCPrimeSemigroup hp hγ0 hγ1).tendsto_proj t f
  have hev1 := ((continuous_eval_const (F := C(ℤ → Bool, ℝ)) η₁).tendsto _).comp hproj
  have hev2 := ((continuous_eval_const (F := C(ℤ → Bool, ℝ)) η₂).tendsto _).comp hproj
  have hlim :
      Tendsto (fun n ↦
        |embedCLM n (discCPrimeSemigroup p γ n t (psiCLM n f)) η₁ -
         embedCLM n (discCPrimeSemigroup p γ n t (psiCLM n f)) η₂|)
        atTop (𝓝 |S t f η₁ - S t f η₂|) :=
    (hev1.sub hev2).abs
  refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  rw [embedCLM_apply, embedCLM_apply]
  have h1 := abs_sub_le_totalOsc n (discCPrimeSemigroup p γ n t (psiCLM n f))
    (fun x ↦ η₁ x.1) (fun x ↦ η₂ x.1)
  have h2 := totalOsc_discCPrimeSemigroup_le hp hγ0 hγ1 hErg t n (psiCLM n f)
  have h3 := totalOsc_psiCLM_le hf n
  calc |discCPrimeSemigroup p γ n t (psiCLM n f) (fun x ↦ η₁ x.1) -
        discCPrimeSemigroup p γ n t (psiCLM n f) (fun x ↦ η₂ x.1)|
      ≤ Real.exp (-θ * (t : ℝ)) * totalOsc n (psiCLM n f) := h1.trans h2
    _ ≤ Real.exp (-θ * (t : ℝ)) * ((2 * (K : ℝ) + 1) * (2 * ‖f‖)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)

end ExponentialDecay

/-! ### Uniform convergence, Riesz representation, uniqueness, and Theorem 1 -/

section TheoremOneErgodicity

private lemma tendsto_exp_neg_mul_coe_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t : ℝ≥0 ↦ Real.exp (-θ * (t : ℝ))) atTop (𝓝 0) := by
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 0, le_max_right b 0⟩, fun _ ha ↦
      (le_max_left b 0).trans ha⟩
  have hbot : Tendsto (fun t : ℝ≥0 ↦ -θ * (t : ℝ)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [hcoe.eventually (eventually_ge_atTop (-b / θ))] with t ht
    have hmul := mul_le_mul_of_nonneg_left ht hθ.le
    have hcancel : θ * (-b / θ) = -b := mul_div_cancel₀ _ hθ.ne'
    linarith
  exact Real.tendsto_exp_atBot.comp hbot

private lemma cauchySeq_cPrimeSemigroup_of_hasCylinderSupport {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) {K : ℕ} {f : C(ℤ → Bool, ℝ)}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f) :
    CauchySeq
      (fun t : ℝ≥0 ↦ (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t f) := by
  let S := (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup
  let θ : ℝ := liggettEps p γ - liggettM p γ
  have hθ : 0 < θ := sub_pos.mpr ((liggettM_lt_liggettEps_iff p γ).mpr hErg)
  have hpos := isPositiveSemigroup_cPrimeSemigroup hp hγ0 hγ1
  have hcons := isConservativeSemigroup_cPrimeSemigroup hp hγ0 hγ1
  let C : ℝ := (2 * (K : ℝ) + 1) * (2 * ‖f‖)
  have hC : 0 ≤ C := by positivity
  have hstep : ∀ t s : ℝ≥0, ‖S (t + s) f - S t f‖ ≤ C * Real.exp (-θ * (t : ℝ)) := by
    intro t s
    obtain ⟨ηmin, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (S t f).continuous.continuousOn
    obtain ⟨ηmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (S t f).continuous.continuousOn
    have hSconst : ∀ c : ℝ, S s (ContinuousMap.const (ℤ → Bool) c) =
        ContinuousMap.const (ℤ → Bool) c := fun c ↦ by
      have hc : ContinuousMap.const (ℤ → Bool) c = c • (1 : C(ℤ → Bool, ℝ)) := by
        ext; simp
      rw [hc, (S s).map_smul, hcons.apply_one s]
    have hlow : ∀ ζ : ℤ → Bool, S t f ηmin ≤ S (t + s) f ζ := fun ζ ↦ by
      calc S t f ηmin
          = S s (ContinuousMap.const (ℤ → Bool) (S t f ηmin)) ζ := by rw [hSconst]; rfl
        _ ≤ S s (S t f) ζ := hpos.mono s (fun ξ ↦ hmin (Set.mem_univ ξ)) ζ
        _ = S (t + s) f ζ := by rw [add_comm t s, S.map_add]; rfl
    have hhigh : ∀ ζ : ℤ → Bool, S (t + s) f ζ ≤ S t f ηmax := fun ζ ↦ by
      calc S (t + s) f ζ
          = S s (S t f) ζ := by rw [add_comm t s, S.map_add]; rfl
        _ ≤ S s (ContinuousMap.const (ℤ → Bool) (S t f ηmax)) ζ :=
            hpos.mono s (fun ξ ↦ hmax (Set.mem_univ ξ)) ζ
        _ = S t f ηmax := by rw [hSconst]; rfl
    have hgap : S t f ηmax - S t f ηmin ≤ C * Real.exp (-θ * (t : ℝ)) := by
      have h1 := abs_cPrimeSemigroup_sub_le_of_hasCylinderSupport hp hγ0 hγ1 hErg hf t ηmax ηmin
      exact (le_abs_self _).trans (h1.trans_eq (mul_comm _ _))
    refine (ContinuousMap.norm_le _ (mul_nonneg hC (Real.exp_nonneg _))).mpr fun ζ ↦ ?_
    rw [Real.norm_eq_abs, ContinuousMap.coe_sub, Pi.sub_apply, abs_sub_le_iff]
    have hζmin : S t f ηmin ≤ S t f ζ := hmin (Set.mem_univ ζ)
    have hζmax : S t f ζ ≤ S t f ηmax := hmax (Set.mem_univ ζ)
    constructor <;> linarith [hlow ζ, hhigh ζ]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨T, hT⟩ := ((tendsto_exp_neg_mul_coe_zero hθ).const_mul C).eventually
    (Iio_mem_nhds (by simpa only [mul_zero] using hε)) |>.exists_forall_of_atTop
  refine ⟨T, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rw [dist_eq_norm]
  rcases le_total t₁ t₂ with h12 | h21
  · have hadd : t₁ + (t₂ - t₁) = t₂ := add_tsub_cancel_of_le h12
    have hle1 : (T : ℝ) ≤ (t₁ : ℝ) := ht₁
    calc ‖S t₁ f - S t₂ f‖
        = ‖S (t₁ + (t₂ - t₁)) f - S t₁ f‖ := by rw [hadd, norm_sub_rev]
      _ ≤ C * Real.exp (-θ * (t₁ : ℝ)) := hstep t₁ (t₂ - t₁)
      _ ≤ C * Real.exp (-θ * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC
      _ < ε := hT T le_rfl
  · have hadd : t₂ + (t₁ - t₂) = t₁ := add_tsub_cancel_of_le h21
    have hle2 : (T : ℝ) ≤ (t₂ : ℝ) := ht₂
    calc ‖S t₁ f - S t₂ f‖
        = ‖S (t₂ + (t₁ - t₂)) f - S t₂ f‖ := by rw [hadd]
      _ ≤ C * Real.exp (-θ * (t₂ : ℝ)) := hstep t₂ (t₁ - t₂)
      _ ≤ C * Real.exp (-θ * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC
      _ < ε := hT T le_rfl

private lemma exists_tendsto_cPrimeSemigroup_const {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) (f : C(ℤ → Bool, ℝ)) :
    ∃ c : ℝ,
      Tendsto
        (fun t : ℝ≥0 ↦ (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t f)
        atTop (𝓝 (ContinuousMap.const (ℤ → Bool) c)) := by
  let S := (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup
  let θ : ℝ := liggettEps p γ - liggettM p γ
  have hθ : 0 < θ := sub_pos.mpr ((liggettM_lt_liggettEps_iff p γ).mpr hErg)
  have hcon : ∀ t : ℝ≥0, ‖S t‖ ≤ 1 := fun t ↦
    (cPrimeSemigroup p γ hp hγ0 hγ1).contracting t
  have hcauchy : CauchySeq (fun t : ℝ≥0 ↦ S t f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨g, hgmem, hfg⟩ := dense_cylinderSubmodule.exists_dist_lt f (by positivity : 0 < ε / 3)
    obtain ⟨K, hgK⟩ := mem_cylinderSet_iff.mp (mem_cylinderSubmodule_iff.mp hgmem)
    obtain ⟨T, hT⟩ := Metric.cauchySeq_iff.mp
      (cauchySeq_cPrimeSemigroup_of_hasCylinderSupport hp hγ0 hγ1 hErg hgK) (ε / 3) (by positivity)
    refine ⟨T, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    rw [dist_eq_norm] at hfg ⊢
    have hnorm : ∀ t : ℝ≥0, ‖S t f - S t g‖ ≤ ‖f - g‖ := fun t ↦ by
      rw [← map_sub]
      exact ((S t).le_of_opNorm_le (hcon t) (f - g)).trans_eq (one_mul _)
    have ht12 : ‖S t₁ g - S t₂ g‖ < ε / 3 := by
      simpa only [dist_eq_norm] using hT t₁ ht₁ t₂ ht₂
    have htri : ‖S t₁ f - S t₂ f‖ ≤ ‖S t₁ f - S t₁ g‖ + ‖S t₁ g - S t₂ g‖ + ‖S t₂ g - S t₂ f‖ := by
      calc ‖S t₁ f - S t₂ f‖
          = ‖(S t₁ f - S t₁ g) + ((S t₁ g - S t₂ g) + (S t₂ g - S t₂ f))‖ := by
            congr 1; abel
        _ ≤ ‖S t₁ f - S t₁ g‖ + ‖(S t₁ g - S t₂ g) + (S t₂ g - S t₂ f)‖ := norm_add_le _ _
        _ ≤ ‖S t₁ f - S t₁ g‖ + (‖S t₁ g - S t₂ g‖ + ‖S t₂ g - S t₂ f‖) := by
            linarith [norm_add_le (S t₁ g - S t₂ g) (S t₂ g - S t₂ f)]
        _ = ‖S t₁ f - S t₁ g‖ + ‖S t₁ g - S t₂ g‖ + ‖S t₂ g - S t₂ f‖ := by ring
    calc ‖S t₁ f - S t₂ f‖
        ≤ ‖S t₁ f - S t₁ g‖ + ‖S t₁ g - S t₂ g‖ + ‖S t₂ g - S t₂ f‖ := htri
      _ ≤ ‖f - g‖ + ‖S t₁ g - S t₂ g‖ + ‖f - g‖ := by
          have hn2 : ‖S t₂ g - S t₂ f‖ ≤ ‖f - g‖ := by
            rw [norm_sub_rev]
            exact hnorm t₂
          linarith [hnorm t₁, hn2]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hconst_L : ∀ η₁ η₂ : ℤ → Bool, L η₁ = L η₂ := by
    intro η₁ η₂
    have hdiff_lt : ∀ ε : ℝ, 0 < ε → |L η₁ - L η₂| < ε := by
      intro ε hε
      obtain ⟨g, hgmem, hfg⟩ := dense_cylinderSubmodule.exists_dist_lt f (by positivity : 0 < ε / 5)
      obtain ⟨K, hgK⟩ := mem_cylinderSet_iff.mp (mem_cylinderSubmodule_iff.mp hgmem)
      rw [dist_eq_norm] at hfg
      have h1 : Tendsto (fun t : ℝ≥0 ↦ ‖S t f - L‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hL
      have h2 : Tendsto (fun t : ℝ≥0 ↦
          Real.exp (-θ * (t : ℝ)) * ((2 * (K : ℝ) + 1) * (2 * ‖g‖))) atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_exp_neg_mul_coe_zero hθ).mul_const _
      obtain ⟨t, ht1, ht2⟩ := ((h1.eventually (Iio_mem_nhds (by positivity : 0 < ε / 5))).and
        (h2.eventually (Iio_mem_nhds (by positivity : 0 < ε / 5)))).exists
      have hbound_eta : ∀ η : ℤ → Bool,
          |L η - S t g η| ≤ |L η - S t f η| + |S t f η - S t g η| :=
        fun η ↦ abs_sub_le _ _ _
      have hLf1 : |L η₁ - S t f η₁| < ε / 5 := by
        rw [abs_sub_comm]
        exact ((S t f - L).norm_coe_le_norm η₁).trans_lt ht1
      have hLf2 : |L η₂ - S t f η₂| < ε / 5 := by
        rw [abs_sub_comm]
        exact ((S t f - L).norm_coe_le_norm η₂).trans_lt ht1
      have hfg1 : |S t f η₁ - S t g η₁| < ε / 5 := by
        calc |S t f η₁ - S t g η₁|
            = |(S t (f - g)) η₁| := by rw [map_sub]; rfl
          _ ≤ ‖S t (f - g)‖ := (S t (f - g)).norm_coe_le_norm η₁
          _ ≤ ‖f - g‖ := ((S t).le_of_opNorm_le (hcon t) (f - g)).trans_eq (one_mul _)
          _ < ε / 5 := hfg
      have hfg2 : |S t f η₂ - S t g η₂| < ε / 5 := by
        calc |S t f η₂ - S t g η₂|
            = |(S t (f - g)) η₂| := by rw [map_sub]; rfl
          _ ≤ ‖S t (f - g)‖ := (S t (f - g)).norm_coe_le_norm η₂
          _ ≤ ‖f - g‖ := ((S t).le_of_opNorm_le (hcon t) (f - g)).trans_eq (one_mul _)
          _ < ε / 5 := hfg
      have hg12 : |S t g η₁ - S t g η₂| < ε / 5 :=
        (abs_cPrimeSemigroup_sub_le_of_hasCylinderSupport hp hγ0 hγ1 hErg hgK t η₁ η₂).trans_lt
          ht2
      have hL1 : |L η₁ - S t g η₁| < ε / 5 + ε / 5 :=
        (hbound_eta η₁).trans_lt (add_lt_add hLf1 hfg1)
      have hL2 : |S t g η₂ - L η₂| < ε / 5 + ε / 5 := by
        rw [abs_sub_comm]
        exact (hbound_eta η₂).trans_lt (add_lt_add hLf2 hfg2)
      have htri2 :
          |L η₁ - L η₂| ≤ |L η₁ - S t g η₁| + (|S t g η₁ - S t g η₂| + |S t g η₂ - L η₂|) :=
        (abs_sub_le (L η₁) (S t g η₁) (L η₂)).trans
          (by linarith [abs_sub_le (S t g η₁) (S t g η₂) (L η₂)])
      linarith
    by_contra hne
    have hpos_d : 0 < |L η₁ - L η₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hdiff_lt (|L η₁ - L η₂| / 2) (half_pos hpos_d)]
  let η₀ : ℤ → Bool := fun _ ↦ false
  refine ⟨L η₀, ?_⟩
  have hLeq : L = ContinuousMap.const (ℤ → Bool) (L η₀) := by
    ext η; exact hconst_L η η₀
  rwa [← hLeq]

private def limitVal {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hErg : ergodicityCondition p γ)
    (f : C(ℤ → Bool, ℝ)) : ℝ :=
  (exists_tendsto_cPrimeSemigroup_const hp hγ0 hγ1 hErg f).choose

private lemma tendsto_cPrimeSemigroup_limitVal {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) (f : C(ℤ → Bool, ℝ)) :
    Tendsto
      (fun t : ℝ≥0 ↦ (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t f)
      atTop (𝓝 (ContinuousMap.const (ℤ → Bool) (limitVal hp hγ0 hγ1 hErg f))) :=
  (exists_tendsto_cPrimeSemigroup_const hp hγ0 hγ1 hErg f).choose_spec

private lemma limitVal_eq_of_tendsto {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) {f : C(ℤ → Bool, ℝ)} {c : ℝ}
    (hc : Tendsto
      (fun t : ℝ≥0 ↦ (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t f)
      atTop (𝓝 (ContinuousMap.const (ℤ → Bool) c))) :
    limitVal hp hγ0 hγ1 hErg f = c := by
  have h1 := tendsto_cPrimeSemigroup_limitVal hp hγ0 hγ1 hErg f
  have heq : ContinuousMap.const (ℤ → Bool) (limitVal hp hγ0 hγ1 hErg f) =
      ContinuousMap.const (ℤ → Bool) c := tendsto_nhds_unique h1 hc
  exact congrArg (fun g : C(ℤ → Bool, ℝ) ↦ g (fun _ ↦ false)) heq

private lemma limitVal_add {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) (f g : C(ℤ → Bool, ℝ)) :
    limitVal hp hγ0 hγ1 hErg (f + g) =
      limitVal hp hγ0 hγ1 hErg f + limitVal hp hγ0 hγ1 hErg g := by
  refine limitVal_eq_of_tendsto hp hγ0 hγ1 hErg ?_
  have hf := tendsto_cPrimeSemigroup_limitVal hp hγ0 hγ1 hErg f
  have hg := tendsto_cPrimeSemigroup_limitVal hp hγ0 hγ1 hErg g
  have hsum :
      (fun t : ℝ≥0 ↦
        (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t (f + g)) =
      fun t : ℝ≥0 ↦
        (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t f +
          (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t g :=
    funext fun t ↦ map_add _ f g
  rw [hsum, show ContinuousMap.const (ℤ → Bool)
      (limitVal hp hγ0 hγ1 hErg f + limitVal hp hγ0 hγ1 hErg g) =
    ContinuousMap.const (ℤ → Bool) (limitVal hp hγ0 hγ1 hErg f) +
      ContinuousMap.const (ℤ → Bool) (limitVal hp hγ0 hγ1 hErg g) by ext; simp]
  exact hf.add hg

private lemma limitVal_smul {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) (a : ℝ) (f : C(ℤ → Bool, ℝ)) :
    limitVal hp hγ0 hγ1 hErg (a • f) = a * limitVal hp hγ0 hγ1 hErg f := by
  refine limitVal_eq_of_tendsto hp hγ0 hγ1 hErg ?_
  have hf := tendsto_cPrimeSemigroup_limitVal hp hγ0 hγ1 hErg f
  have hsmul :
      (fun t : ℝ≥0 ↦
        (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t (a • f)) =
      fun t : ℝ≥0 ↦
        a • (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t f :=
    funext fun t ↦ map_smul _ a f
  rw [hsmul, show ContinuousMap.const (ℤ → Bool) (a * limitVal hp hγ0 hγ1 hErg f) =
    a • ContinuousMap.const (ℤ → Bool) (limitVal hp hγ0 hγ1 hErg f) by ext; simp]
  exact hf.const_smul a

private lemma limitVal_nonneg {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) {f : C(ℤ → Bool, ℝ)} (hf : ∀ η, 0 ≤ f η) :
    0 ≤ limitVal hp hγ0 hγ1 hErg f := by
  have hpos := isPositiveSemigroup_cPrimeSemigroup hp hγ0 hγ1
  have hev := ((continuous_eval_const (F := C(ℤ → Bool, ℝ)) (fun _ ↦ false)).tendsto _).comp
    (tendsto_cPrimeSemigroup_limitVal hp hγ0 hγ1 hErg f)
  exact ge_of_tendsto hev (Eventually.of_forall fun t ↦ hpos t f hf _)

private lemma limitVal_one {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) :
    limitVal hp hγ0 hγ1 hErg 1 = 1 := by
  refine limitVal_eq_of_tendsto hp hγ0 hγ1 hErg ?_
  have hcons := isConservativeSemigroup_cPrimeSemigroup hp hγ0 hγ1
  have heq :
      (fun t : ℝ≥0 ↦
        (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup t 1) =
      fun _ ↦ ContinuousMap.const (ℤ → Bool) 1 := funext fun t ↦ by
    rw [hcons.apply_one t]
    rfl
  rw [heq]
  exact tendsto_const_nhds

private lemma limitVal_semigroup {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) (s : ℝ≥0) (f : C(ℤ → Bool, ℝ)) :
    limitVal hp hγ0 hγ1 hErg
        ((cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup s f) =
      limitVal hp hγ0 hγ1 hErg f := by
  refine limitVal_eq_of_tendsto hp hγ0 hγ1 hErg ?_
  let S := (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup
  have hshift : Tendsto (fun t : ℝ≥0 ↦ t + s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ ht.trans le_self_add⟩
  have hlim := (tendsto_cPrimeSemigroup_limitVal hp hγ0 hγ1 hErg f).comp hshift
  refine hlim.congr fun t ↦ ?_
  change S (t + s) f = S t (S s f)
  rw [S.map_add]
  rfl

private def limitPositiveLinearMap {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) : C_c(ℤ → Bool, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ limitVal hp hγ0 hγ1 hErg f.toContinuousMap
      map_add' := fun f g ↦ by
        have h : (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := by ext; rfl
        rw [h, limitVal_add]
      map_smul' := fun c f ↦ by
        have h : (c • f).toContinuousMap = c • f.toContinuousMap := by ext; rfl
        rw [h, RingHom.id_apply, limitVal_smul, smul_eq_mul] }
    fun f hf ↦ limitVal_nonneg hp hγ0 hγ1 hErg fun η ↦ hf η

private def limitProbMeasure {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) : ProbabilityMeasure (ℤ → Bool) :=
  let Λ := limitPositiveLinearMap hp hγ0 hγ1 hErg
  let μ : Measure (ℤ → Bool) := RealRMK.rieszMeasure Λ
  have huniv : μ Set.univ = 1 := by
    have h1 : ∫ x, (1 : ℝ) ∂μ = 1 := by
      have hcc : ∫ x, (CompactlySupportedContinuousMap.continuousMapEquiv 1) x ∂μ =
          Λ (CompactlySupportedContinuousMap.continuousMapEquiv 1) :=
        RealRMK.integral_rieszMeasure Λ _
      have hleft : ∫ x, (CompactlySupportedContinuousMap.continuousMapEquiv (α := ℤ → Bool)
          (β := ℝ) 1) x ∂μ = ∫ _ : ℤ → Bool, (1 : ℝ) ∂μ := rfl
      have hright : Λ (CompactlySupportedContinuousMap.continuousMapEquiv 1) = 1 :=
        limitVal_one hp hγ0 hγ1 hErg
      rw [hleft, hright] at hcc
      exact hcc
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h1
    exact (ENNReal.toReal_eq_one_iff (μ Set.univ)).mp h1
  ⟨μ, ⟨huniv⟩⟩

private lemma integral_limitProbMeasure {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) (f : C(ℤ → Bool, ℝ)) :
    ∫ η, f η ∂((limitProbMeasure hp hγ0 hγ1 hErg : ProbabilityMeasure (ℤ → Bool)) :
      Measure (ℤ → Bool)) = limitVal hp hγ0 hγ1 hErg f := by
  let Λ := limitPositiveLinearMap hp hγ0 hγ1 hErg
  let fcc : C_c(ℤ → Bool, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv f
  change ∫ η, fcc η ∂(RealRMK.rieszMeasure Λ) = Λ fcc
  exact RealRMK.integral_rieszMeasure Λ fcc

/-- Under `ergodicityCondition p γ`, `cPrimeSemigroup` has a unique invariant probability measure
on $\Sigma := \mathbb{Z} \to \mathrm{Bool}$. -/
theorem cPrimeSemigroup_unique_invariant_of_ergodicityCondition {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) :
    ∃! π : ProbabilityMeasure (ℤ → Bool),
      IsInvariantProbMeasure (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup π := by
  let S := (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup
  let π := limitProbMeasure hp hγ0 hγ1 hErg
  have hinv : IsInvariantProbMeasure S π := by
    intro t f
    rw [integral_limitProbMeasure, integral_limitProbMeasure]
    exact limitVal_semigroup hp hγ0 hγ1 hErg t f
  have hconv : ∀ f : C(ℤ → Bool, ℝ),
      Tendsto
        (fun t : ℝ≥0 ↦
          ‖S t f - ContinuousMap.const (ℤ → Bool) (∫ η, f η ∂(π : Measure (ℤ → Bool)))‖)
        atTop (𝓝 0) := fun f ↦ by
    rw [integral_limitProbMeasure]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_cPrimeSemigroup_limitVal hp hγ0 hγ1 hErg f)
  refine ⟨π, hinv, fun π' hπ' ↦ ?_⟩
  have heq : ∀ f : C(ℤ → Bool, ℝ),
      ∫ η, f η ∂(π' : Measure (ℤ → Bool)) = ∫ η, f η ∂(π : Measure (ℤ → Bool)) := by
    intro f
    have hlim := tendsto_integral_of_tendsto_const hconv π' f
    have hconst : (fun t : ℝ≥0 ↦ ∫ η, S t f η ∂(π' : Measure (ℤ → Bool))) =
        fun _ ↦ ∫ η, f η ∂(π' : Measure (ℤ → Bool)) := funext fun t ↦ hπ' t f
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  exact Subtype.ext <| ext_of_forall_integral_eq_of_IsFiniteMeasure
    (μ := (π' : Measure (ℤ → Bool))) (ν := (π : Measure (ℤ → Bool)))
    fun g ↦ heq g.toContinuousMap

/-- Whenever $p_m \in [0, 1]$ for each $m$, $0 \le \gamma \le 1$, and `ergodicityCondition p γ`
holds, the infinite-volume interacting particle system `cPrimeSemigroup` is ergodic
(`IsErgodicSemigroup`). -/
theorem cPrimeSemigroup_ergodic {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) :
    IsErgodicSemigroup (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup := by
  let S := (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup
  let π := limitProbMeasure hp hγ0 hγ1 hErg
  have hinv : IsInvariantProbMeasure S π := by
    intro t f
    rw [integral_limitProbMeasure, integral_limitProbMeasure]
    exact limitVal_semigroup hp hγ0 hγ1 hErg t f
  have hconv : ∀ f : C(ℤ → Bool, ℝ),
      Tendsto
        (fun t : ℝ≥0 ↦
          ‖S t f - ContinuousMap.const (ℤ → Bool) (∫ η, f η ∂(π : Measure (ℤ → Bool)))‖)
        atTop (𝓝 0) := fun f ↦ by
    rw [integral_limitProbMeasure]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_cPrimeSemigroup_limitVal hp hγ0 hγ1 hErg f)
  refine ⟨π, ⟨hinv, hconv⟩, fun π' ⟨hπ'_inv, _⟩ ↦ ?_⟩
  obtain ⟨π₀, -, huniq⟩ := cPrimeSemigroup_unique_invariant_of_ergodicityCondition hp hγ0 hγ1 hErg
  exact (huniq π' hπ'_inv).trans (huniq π hinv).symm

end TheoremOneErgodicity

end

end Papers.arxiv_2101_01778
