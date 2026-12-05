module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, "$p$-adic dynamical systems
   of the function $a x^{-2}$", arXiv:2101.05750 (v1), https://arxiv.org/abs/2101.05750.
   Original paper copyright (c) 2021 U. A. Rozikov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Padics.Complex
public import Papers.arxiv_2101_05750.DynamicalDefs

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Ball-Analytic Maps and Non-Archimedean Fixed-Point Basin and Siegel Disk Criteria

This module develops the ball-analytic power-series framework and ultrametric Taylor derivative
criteria (Theorem 3, ``, of U. A. Rozikov, *"$p$-adic dynamical systems of the
function $a x^{-2}$"*, arXiv:2101.05750v1) on top of the Section 1 dynamical definitions in
`Papers.arxiv_2101_05750.DynamicalDefs`, formalized under standard Lean axioms:

- **Ball-analytic maps and monomial analyticity**: `Dynamics.IsBallAnalyticOn`, closure under
  restriction, congruence, constants, identity, scalar multiplication, multiplication, powers,
  inversion `z ↦ z⁻¹`, and arbitrary integer-power monomials `z ↦ c * z ^ k` on `{0}ᶜ`.
- **Taylor series and `taylorBoundFrom`**: `Dynamics.iteratedDeriv_div_factorial_eq_apply_one`,
  `Dynamics.hasSum_taylorSeries_of_hasFPowerSeriesOnBall`, and `Dynamics.taylorBoundFrom` with
  bridges to `IsGreatest`, `BddAbove`, and `sSup`.
- **Ultrametric basin and Siegel disk criteria**:
  `Dynamics.ball_subset_basinOn_of_taylorBoundFrom_lt_one`,
  `Dynamics.ball_subset_basinOn_of_isGreatest_lt_one`,
  `Dynamics.IsIndifferentFixedPt.exists_isSiegelDiskRadiusOn`,
  `Dynamics.isSiegelDiskRadiusOn_of_taylorBoundFrom_lt`,
  `Dynamics.isSiegelDiskRadiusOn_of_isGreatest_lt`,
  `Dynamics.ball_subset_maxSiegelDiskOn_of_isGreatest_lt`, and
  `Dynamics.IsAttractiveFixedPt.isAttractorOn`.
- **`ℂ_[p]` specializations and witnesses**: specializations to `ℂ_[p]` together with
  unconditional non-degenerate witnesses on `ℂ_[2]` and `ℂ_[3]`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2101_05750

namespace Dynamics

/-! ### Ball-analytic maps and monomial analyticity -/

/-- A map `φ : K → K` is ball-analytic on `U` if `U` is open and on every open ball
`Metric.ball x r ⊆ U` (`r > 0`, `x ∈ U`), `φ` admits a formal power series converging to `φ` on
`Metric.eball x (ENNReal.ofReal r)`. -/
def IsBallAnalyticOn (K : Type*) [NontriviallyNormedField K] (U : Set K) (φ : K → K) : Prop :=
  IsOpen U ∧ ∀ x ∈ U, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ U →
    ∃ F : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall φ F x (ENNReal.ofReal r)

/-- Definitional unfolding of `IsBallAnalyticOn`. -/
theorem isBallAnalyticOn_def (K : Type*) [NontriviallyNormedField K] (U : Set K) (φ : K → K) :
    IsBallAnalyticOn K U φ = (IsOpen U ∧ ∀ x ∈ U, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ U →
      ∃ F : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall φ F x (ENNReal.ofReal r)) :=
  rfl

section BallAnalyticBasic

variable {K : Type*} [NontriviallyNormedField K] {U V : Set K} {φ ψ : K → K} {x₀ : K} {r : ℝ}

/-- The domain `U` of a ball-analytic map is open. -/
theorem IsBallAnalyticOn.isOpen (h : IsBallAnalyticOn K U φ) : IsOpen U := h.1

/-- Existence of a converging formal power series on any ball `Metric.ball x₀ r ⊆ U` (`0 < r`). -/
theorem IsBallAnalyticOn.exists_hasFPowerSeriesOnBall (h : IsBallAnalyticOn K U φ)
    (hx₀ : x₀ ∈ U) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U) :
    ∃ F : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall φ F x₀ (ENNReal.ofReal r) :=
  h.2 x₀ hx₀ r hr hball

/-- Every ball-analytic map on `U` is analytic at each point of `U`. -/
theorem IsBallAnalyticOn.analyticAt (h : IsBallAnalyticOn K U φ) (hx₀ : x₀ ∈ U) :
    AnalyticAt K φ x₀ :=
  let ⟨_, hr, hball⟩ := Metric.isOpen_iff.mp h.isOpen x₀ hx₀
  let ⟨_, hF⟩ := h.exists_hasFPowerSeriesOnBall hx₀ hr hball
  hF.analyticAt

/-- Every ball-analytic map on `U` satisfies `AnalyticOnNhd K φ U`. -/
theorem IsBallAnalyticOn.analyticOnNhd (h : IsBallAnalyticOn K U φ) : AnalyticOnNhd K φ U :=
  fun _ hx ↦ h.analyticAt hx

/-- Restriction of a ball-analytic map to an open subset. -/
theorem IsBallAnalyticOn.mono (h : IsBallAnalyticOn K U φ) (hVU : V ⊆ U) (hV : IsOpen V) :
    IsBallAnalyticOn K V φ :=
  ⟨hV, fun x hx r hr hball ↦ h.2 x (hVU hx) r hr (hball.trans hVU)⟩

/-- Congruence of `IsBallAnalyticOn` under `Set.EqOn` on `U`. -/
theorem IsBallAnalyticOn.congr (h : IsBallAnalyticOn K U φ) (heq : Set.EqOn φ ψ U) :
    IsBallAnalyticOn K U ψ := by
  refine ⟨h.1, fun x hx r hr hball ↦ ?_⟩
  obtain ⟨F, hF⟩ := h.2 x hx r hr hball
  refine ⟨F, hF.congr fun y hy ↦ heq (hball ?_)⟩
  rw [Metric.mem_eball, edist_dist] at hy
  exact Metric.mem_ball.mpr ((ENNReal.ofReal_lt_ofReal_iff hr).mp hy)

/-- Ball-analyticity of constant maps on any open set. -/
theorem isBallAnalyticOn_const (hU : IsOpen U) (c : K) : IsBallAnalyticOn K U (fun _ ↦ c) :=
  ⟨hU, fun _ _ _ hr _ ↦ ⟨constFormalMultilinearSeries K K c,
    hasFPowerSeriesOnBall_const.mono (ENNReal.ofReal_pos.mpr hr) le_top⟩⟩

/-- Ball-analyticity of the identity map on any open set. -/
theorem isBallAnalyticOn_id (hU : IsOpen U) : IsBallAnalyticOn K U (fun z ↦ z) :=
  ⟨hU, fun x _ _ hr _ ↦ ⟨(ContinuousLinearMap.id K K).fpowerSeries x,
    ((ContinuousLinearMap.id K K).hasFPowerSeriesOnBall x).mono
      (ENNReal.ofReal_pos.mpr hr) le_top⟩⟩

/-- Scalar multiplication preserves `IsBallAnalyticOn`. -/
theorem IsBallAnalyticOn.const_smul (h : IsBallAnalyticOn K U φ) (c : K) :
    IsBallAnalyticOn K U (fun z ↦ c * φ z) := by
  refine ⟨h.1, fun x hx r hr hball ↦ ?_⟩
  obtain ⟨F, hF⟩ := h.2 x hx r hr hball
  exact ⟨c • F, by simpa only [Pi.smul_def, smul_eq_mul] using hF.const_smul (c := c)⟩

end BallAnalyticBasic

section Monomial

variable {K : Type*} [NontriviallyNormedField K]

private theorem apply_const_eq_mul_pow {n : ℕ} (m : K [×n]→L[K] K) (y : K) :
    m (fun _ ↦ y) = m (fun _ ↦ 1) * y ^ n := by
  have hy : (fun _ : Fin n ↦ y) = fun _ : Fin n ↦ y • (1 : K) := by ext; simp
  rw [hy, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Inversion `z ↦ z⁻¹` is ball-analytic on `{0}ᶜ` over any nontrivially normed field. -/
theorem isBallAnalyticOn_compl_zero_inv : IsBallAnalyticOn K ({0}ᶜ) (fun z : K ↦ z⁻¹) := by
  refine ⟨isOpen_compl_singleton, fun x hx r hr hball ↦ ?_⟩
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
  have hr_le : r ≤ ‖x‖ := by
    by_contra hlt
    push Not at hlt
    exact Set.mem_compl_singleton_iff.mp (hball (by simpa [Metric.mem_ball] using hlt)) rfl
  let u : K →L[K] K := x⁻¹ • ContinuousLinearMap.id K K
  have hu_enorm : ‖u‖ₑ ≤ ENNReal.ofReal ‖x‖⁻¹ := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ‖u‖ = ‖x⁻¹‖ * ‖ContinuousLinearMap.id K K‖ := norm_smul _ _
      _ ≤ ‖x‖⁻¹ * 1 := by rw [norm_inv]; gcongr; exact ContinuousLinearMap.norm_id_le
      _ = ‖x‖⁻¹ := mul_one _
  have h0 : HasFPowerSeriesOnBall (fun w : K ↦ (1 + w)⁻¹) (alternatingGeometricSeries K K)
      (u 0) 1 := by
    simpa only [map_zero] using hasFPowerSeriesOnBall_inv_one_add K K
  have hrad : ENNReal.ofReal r ≤ 1 / ‖u‖ₑ := by
    calc
      ENNReal.ofReal r ≤ ENNReal.ofReal ‖x‖ := ENNReal.ofReal_le_ofReal hr_le
      _ = 1 / ENNReal.ofReal ‖x‖⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hx0), one_div, inv_inv]
      _ ≤ 1 / ‖u‖ₑ := ENNReal.div_le_div_left hu_enorm 1
  have h2 : HasFPowerSeriesOnBall (fun y : K ↦ x⁻¹ * (1 + x⁻¹ * y)⁻¹)
      (x⁻¹ • (alternatingGeometricSeries K K).compContinuousLinearMap u) 0 (ENNReal.ofReal r) := by
    simpa [Function.comp_def, u, Pi.smul_def, smul_eq_mul] using
      (h0.compContinuousLinearMap.mono (ENNReal.ofReal_pos.mpr hr) hrad).const_smul (c := x⁻¹)
  have h3 : HasFPowerSeriesOnBall (fun z : K ↦ x⁻¹ * (1 + x⁻¹ * (z - x))⁻¹)
      (x⁻¹ • (alternatingGeometricSeries K K).compContinuousLinearMap u) x (ENNReal.ofReal r) := by
    simpa only [zero_add] using h2.comp_sub x
  refine ⟨_, h3.congr fun z _ ↦ ?_⟩
  calc
    x⁻¹ * (1 + x⁻¹ * (z - x))⁻¹ = (x * (1 + x⁻¹ * (z - x)))⁻¹ := (mul_inv _ _).symm
    _ = z⁻¹ := by
      congr 1
      rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul, add_sub_cancel]

section Complete

variable [CompleteSpace K]

private theorem hasFPowerSeriesOnBall_mul {f g : K → K}
    {pf pg : FormalMultilinearSeries K K K} {x : K} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f pf x R) (hg : HasFPowerSeriesOnBall g pg x R) :
    ∃ pq : FormalMultilinearSeries K K K,
      HasFPowerSeriesOnBall (fun z ↦ f z * g z) pq x R := by
  let a : ℕ → K := fun n ↦ pf n (fun _ ↦ 1)
  let b : ℕ → K := fun n ↦ pg n (fun _ ↦ 1)
  let c : ℕ → K := fun n ↦ ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2
  have ha_le : ∀ n, ‖a n‖ ≤ ‖pf n‖ := fun n ↦ by
    have := (pf n).le_opNorm (fun _ ↦ (1 : K)); simp [a] at this ⊢
  have hb_le : ∀ n, ‖b n‖ ≤ ‖pg n‖ := fun n ↦ by
    have := (pg n).le_opNorm (fun _ ↦ (1 : K)); simp [b] at this ⊢
  refine ⟨FormalMultilinearSeries.ofScalars K c, ?_, hf.r_pos, ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
    have ha : Summable (fun n ↦ ‖‖a n‖ * (r' : ℝ) ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact ha_le n)
        (pf.summable_norm_mul_pow (hr'.trans_le hf.r_le))
    have hb : Summable (fun n ↦ ‖‖b n‖ * (r' : ℝ) ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact hb_le n)
        (pg.summable_norm_mul_pow (hr'.trans_le hg.r_le))
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm ha hb))
    rw [FormalMultilinearSeries.ofScalars_norm]
    calc
      ‖c n‖ * (r' : ℝ) ^ n
        ≤ (∑ kl ∈ Finset.antidiagonal n, ‖a kl.1 * b kl.2‖) * (r' : ℝ) ^ n := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ kl ∈ Finset.antidiagonal n,
            (‖a kl.1‖ * (r' : ℝ) ^ kl.1) * (‖b kl.2‖ * (r' : ℝ) ^ kl.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun kl hkl ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hkl, pow_add, norm_mul]
          ring
  · intro y hy
    have hyR : (‖y‖₊ : ℝ≥0∞) < R := by
      simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hy
    have ha_norm : Summable (fun n ↦ ‖a n * y ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [norm_mul, norm_pow, ← coe_nnNorm y]; gcongr; exact ha_le n)
        (pf.summable_norm_mul_pow (hyR.trans_le hf.r_le))
    have hb_norm : Summable (fun n ↦ ‖b n * y ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [norm_mul, norm_pow, ← coe_nnNorm y]; gcongr; exact hb_le n)
        (pg.summable_norm_mul_pow (hyR.trans_le hg.r_le))
    have hfy : HasSum (fun n ↦ a n * y ^ n) (f (x + y)) :=
      (funext fun n ↦ apply_const_eq_mul_pow (pf n) y) ▸ hf.hasSum hy
    have hgy : HasSum (fun n ↦ b n * y ^ n) (g (x + y)) :=
      (funext fun n ↦ apply_const_eq_mul_pow (pg n) y) ▸ hg.hasSum hy
    have hsum_eq : (fun n ↦ FormalMultilinearSeries.ofScalars K c n (fun _ ↦ y)) =
        fun n ↦ ∑ kl ∈ Finset.antidiagonal n, (a kl.1 * y ^ kl.1) * (b kl.2 * y ^ kl.2) := by
      ext n
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hkl, pow_add]
      ring
    rw [hsum_eq]
    have hcsum :=
      summable_sum_mul_antidiagonal_of_summable_norm' ha_norm hfy.summable hb_norm hgy.summable
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
    rw [hfy.tsum_eq, hgy.tsum_eq] at htsum
    exact htsum ▸ hcsum.hasSum

/-- Pointwise multiplication preserves `IsBallAnalyticOn` over a complete normed field. -/
theorem IsBallAnalyticOn.mul {U : Set K} {φ ψ : K → K}
    (hφ : IsBallAnalyticOn K U φ) (hψ : IsBallAnalyticOn K U ψ) :
    IsBallAnalyticOn K U (fun z ↦ φ z * ψ z) := by
  refine ⟨hφ.1, fun x hx r hr hball ↦ ?_⟩
  obtain ⟨F, hF⟩ := hφ.2 x hx r hr hball
  obtain ⟨G, hG⟩ := hψ.2 x hx r hr hball
  exact hasFPowerSeriesOnBall_mul hF hG

/-- Natural powers preserve `IsBallAnalyticOn` over a complete normed field. -/
theorem IsBallAnalyticOn.pow {U : Set K} {φ : K → K} (hφ : IsBallAnalyticOn K U φ) (n : ℕ) :
    IsBallAnalyticOn K U (fun z ↦ φ z ^ n) := by
  induction n with
  | zero => simpa using isBallAnalyticOn_const hφ.isOpen 1
  | succ m ih => simp_rw [pow_succ]; exact ih.mul hφ

/-- Every integer power `z ↦ z ^ k` (`k : ℤ`) is ball-analytic on `{0}ᶜ`. -/
theorem isBallAnalyticOn_compl_zero_zpow (k : ℤ) : IsBallAnalyticOn K ({0}ᶜ) (fun z : K ↦ z ^ k) :=
  match k with
  | Int.ofNat n => by simpa using (isBallAnalyticOn_id isOpen_compl_singleton).pow n
  | Int.negSucc n => by
      simpa [zpow_negSucc, inv_pow] using isBallAnalyticOn_compl_zero_inv.pow (n + 1)

/-- Every monomial `z ↦ c * z ^ k` (`c : K`, `k : ℤ`) is ball-analytic on `{0}ᶜ`. -/
theorem isBallAnalyticOn_compl_zero_const_mul_zpow (c : K) (k : ℤ) :
    IsBallAnalyticOn K ({0}ᶜ) (fun z : K ↦ c * z ^ k) :=
  (isBallAnalyticOn_compl_zero_zpow k).const_smul c

end Complete

end Monomial

/-! ### Taylor coefficient identification and `taylorBoundFrom` -/

section Taylor

variable {K : Type*} [NontriviallyNormedField K]

section Coeff

variable [CompleteSpace K] [CharZero K] {φ : K → K} {F : FormalMultilinearSeries K K K}
  {x₀ y : K} {R : ℝ≥0∞} {r : ℝ}

/-- Over a complete characteristic-zero normed field, `F n (fun _ ↦ 1) = iteratedDeriv n φ x₀ / n!`.
-/
theorem iteratedDeriv_div_factorial_eq_apply_one (hF : HasFPowerSeriesOnBall φ F x₀ R) (n : ℕ) :
    iteratedDeriv n φ x₀ / (n.factorial : K) = F n (fun _ ↦ 1) := by
  have hsum : iteratedDeriv n φ x₀ = (n.factorial : K) * F n (fun _ ↦ 1) := by
    rw [iteratedDeriv, hF.iteratedFDeriv_eq_sum_of_completeSpace (fun _ ↦ 1), Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- If `HasFPowerSeriesOnBall φ F x₀ (ENNReal.ofReal r)` over a complete characteristic-zero
normed field, then for every `y` with `‖y‖ < r`, the Taylor series of `φ` at `x₀` converges to
`φ (x₀ + y)`. -/
theorem hasSum_taylorSeries_of_hasFPowerSeriesOnBall
    (hF : HasFPowerSeriesOnBall φ F x₀ (ENNReal.ofReal r)) (hy : ‖y‖ < r) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n φ x₀ / (n.factorial : K)) * y ^ n) (φ (x₀ + y)) := by
  have hr : 0 < r := (norm_nonneg y).trans_lt hy
  have hy_eball : y ∈ Metric.eball (0 : K) (ENNReal.ofReal r) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hy
  have hterm : (fun n : ℕ ↦ (iteratedDeriv n φ x₀ / (n.factorial : K)) * y ^ n) =
      fun n : ℕ ↦ F n (fun _ ↦ y) := by
    ext n
    rw [apply_const_eq_mul_pow, iteratedDeriv_div_factorial_eq_apply_one hF n]
  exact hterm ▸ hF.hasSum hy_eball

end Coeff

/-- Extended-nonnegative supremum of scaled Taylor derivative norms from order `k` onward:
`⨆ n : ℕ, ENNReal.ofReal (‖iteratedDeriv (n + k) φ x₀ / (n + k)!‖ * r ^ (n + k - 1))`. -/
noncomputable def taylorBoundFrom (k : ℕ) (φ : K → K) (x₀ : K) (r : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal
    (‖iteratedDeriv (n + k) φ x₀ / ((n + k).factorial : K)‖ * r ^ (n + k - 1))

/-- Definitional unfolding of `taylorBoundFrom`. -/
theorem taylorBoundFrom_def (k : ℕ) (φ : K → K) (x₀ : K) (r : ℝ) :
    taylorBoundFrom k φ x₀ r = ⨆ n : ℕ, ENNReal.ofReal
      (‖iteratedDeriv (n + k) φ x₀ / ((n + k).factorial : K)‖ * r ^ (n + k - 1)) := rfl

/-- Explicit `k = 1` formula for `taylorBoundFrom`. -/
theorem taylorBoundFrom_one (φ : K → K) (x₀ : K) (r : ℝ) :
    taylorBoundFrom 1 φ x₀ r =
      ⨆ n : ℕ, ENNReal.ofReal (‖iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : K)‖ * r ^ n) :=
  rfl

/-- Explicit `k = 2` formula for `taylorBoundFrom`. -/
theorem taylorBoundFrom_two (φ : K → K) (x₀ : K) (r : ℝ) :
    taylorBoundFrom 2 φ x₀ r = ⨆ n : ℕ, ENNReal.ofReal
      (‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : K)‖ * r ^ (n + 1)) := rfl

/-- Bridge from `IsGreatest` (`max`) in `ℝ` to `taylorBoundFrom` in `ℝ≥0∞`. -/
theorem taylorBoundFrom_eq_ofReal_of_isGreatest {k : ℕ} {φ : K → K} {x₀ : K} {r M : ℝ}
    (hM : IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + k) φ x₀ / ((n + k).factorial : K)‖ * r ^ (n + k - 1)) M) :
    taylorBoundFrom k φ x₀ r = ENNReal.ofReal M := by
  refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hM.2 ⟨n, rfl⟩)) ?_
  obtain ⟨n, rfl⟩ := hM.1
  rw [taylorBoundFrom_def]
  exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal
    (‖iteratedDeriv (m + k) φ x₀ / ((m + k).factorial : K)‖ * r ^ (m + k - 1))) n

/-- `taylorBoundFrom k φ x₀ r ≠ ⊤` iff the real sequence of scaled Taylor norms is `BddAbove`. -/
theorem taylorBoundFrom_ne_top_iff_bddAbove {k : ℕ} {φ : K → K} {x₀ : K} {r : ℝ} :
    taylorBoundFrom k φ x₀ r ≠ ⊤ ↔
      BddAbove (Set.range fun n : ℕ ↦
        ‖iteratedDeriv (n + k) φ x₀ / ((n + k).factorial : K)‖ * r ^ (n + k - 1)) := by
  constructor
  · intro hne
    refine ⟨(taylorBoundFrom k φ x₀ r).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (ENNReal.ofReal_le_iff_le_toReal hne).mp ?_
    rw [taylorBoundFrom_def]
    exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal
      (‖iteratedDeriv (m + k) φ x₀ / ((m + k).factorial : K)‖ * r ^ (m + k - 1))) n
  · rintro ⟨B, hB⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hB ⟨n, rfl⟩))

/-- Bridge from `BddAbove` + `sSup` in `ℝ` to `taylorBoundFrom` in `ℝ≥0∞`. -/
theorem taylorBoundFrom_eq_ofReal_sSup {k : ℕ} {φ : K → K} {x₀ : K} {r : ℝ}
    (hbdd : BddAbove (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + k) φ x₀ / ((n + k).factorial : K)‖ * r ^ (n + k - 1))) :
    taylorBoundFrom k φ x₀ r = ENNReal.ofReal (sSup (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + k) φ x₀ / ((n + k).factorial : K)‖ * r ^ (n + k - 1))) := by
  refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨n, rfl⟩)) ?_
  have hne : taylorBoundFrom k φ x₀ r ≠ ⊤ := taylorBoundFrom_ne_top_iff_bddAbove.mpr hbdd
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨n, rfl⟩
  refine (ENNReal.ofReal_le_iff_le_toReal hne).mp ?_
  rw [taylorBoundFrom_def]
  exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal
    (‖iteratedDeriv (m + k) φ x₀ / ((m + k).factorial : K)‖ * r ^ (m + k - 1))) n

/-- Any nonnegative real sequence converging to `0` attains its global maximum on `ℕ`. -/
theorem exists_isGreatest_range_of_tendsto_zero {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (htend : Filter.Tendsto a Filter.atTop (nhds 0)) :
    ∃ M : ℝ, IsGreatest (Set.range a) M := by
  by_cases hall : ∀ n, a n = 0
  · exact ⟨0, ⟨0, hall 0⟩, by rintro _ ⟨n, rfl⟩; simp [hall n]⟩
  · push Not at hall
    obtain ⟨n₀, hn₀⟩ := hall
    have hpos : 0 < a n₀ := lt_of_le_of_ne (ha n₀) (Ne.symm hn₀)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos))
    let S : Finset ℕ := Finset.range (max N (n₀ + 1))
    have hn₀S : n₀ ∈ S :=
      Finset.mem_range.mpr ((Nat.lt_succ_self n₀).trans_le (le_max_right N (n₀ + 1)))
    obtain ⟨m, _, hmax⟩ := S.exists_max_image a ⟨n₀, hn₀S⟩
    refine ⟨a m, ⟨m, rfl⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hnS : n ∈ S
    · exact hmax n hnS
    · rw [Finset.mem_range, not_lt] at hnS
      exact (hN n ((le_max_left N (n₀ + 1)).trans hnS)).le.trans (hmax n₀ hn₀S)

end Taylor

/-! ### Ultrametric fixed-point criteria (attractive basins and Siegel disks) -/

section UltrametricCriteria

private theorem norm_le_of_hasSum {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {g : ℕ → E} {s : E} {B : ℝ} (hsum : HasSum g s) (hB : ∀ n, ‖g n‖ ≤ B) :
    ‖s‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hfin : ∀ t : Finset ℕ, ‖∑ n ∈ t, g n‖ ≤ B := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simpa using hB0
    | cons n t _ ih =>
      rw [Finset.sum_cons]
      exact (IsUltrametricDist.norm_add_le_max (g n) (∑ i ∈ t, g i)).trans (max_le (hB n) ih)
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hsum)
    (Filter.Eventually.of_forall hfin)

private theorem norm_add_eq_left_of_norm_lt {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {a b : E} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans (max_eq_left h.le).le) ?_
  have h1 : ‖a‖ ≤ max ‖a + b‖ ‖-b‖ := by simpa using IsUltrametricDist.norm_add_le_max (a + b) (-b)
  rw [norm_neg] at h1
  exact (le_max_iff.mp h1).resolve_right (not_le_of_gt h)

private theorem exists_radius_taylorBoundFrom_two_le_half
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {U : Set K} {φ : K → K} {x₀ : K} (hφ : IsBallAnalyticOn K U φ) (hx₀ : x₀ ∈ U) :
    ∃ r₀ > 0, Metric.ball x₀ r₀ ⊆ U ∧ taylorBoundFrom 2 φ x₀ r₀ ≤ ENNReal.ofReal (1 / 2) := by
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hφ.isOpen x₀ hx₀
  obtain ⟨F, hF⟩ := hφ.exists_hasFPowerSeriesOnBall hx₀ hR_pos hR_ball
  let r₁ : ℝ≥0 := ⟨R / 2, (half_pos hR_pos).le⟩
  have hr₁_pos : 0 < (r₁ : ℝ) := half_pos hR_pos
  have hr₁_lt : (r₁ : ℝ≥0∞) < F.radius := by
    refine lt_of_lt_of_le ?_ hF.r_le
    have hcoe : (r₁ : ℝ≥0∞) = ENNReal.ofReal (R / 2) :=
      (ENNReal.ofReal_eq_coe_nnreal (half_pos hR_pos).le).symm
    rw [hcoe]
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (half_lt_self hR_pos)
  obtain ⟨C, hC_pos, hC⟩ := F.norm_mul_pow_le_of_lt_radius hr₁_lt
  set r₀ : ℝ := min (r₁ : ℝ) ((r₁ : ℝ) ^ 2 / (2 * C))
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (by positivity)
  have hr₀_le_r₁ : r₀ ≤ (r₁ : ℝ) := min_le_left _ _
  have hr₀_le_C : r₀ ≤ (r₁ : ℝ) ^ 2 / (2 * C) := min_le_right _ _
  refine ⟨r₀, hr₀_pos,
    (Metric.ball_subset_ball (hr₀_le_r₁.trans (half_lt_self hR_pos).le)).trans hR_ball,
    iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_⟩
  have hcoeff : ‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : K)‖ ≤ ‖F (n + 2)‖ := by
    rw [iteratedDeriv_div_factorial_eq_apply_one hF (n + 2)]
    have := (F (n + 2)).le_opNorm (fun _ ↦ (1 : K))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_one, one_pow,
      mul_one] using this
  have hpow : r₀ ^ (n + 1) ≤ (r₁ : ℝ) ^ (n + 2) * (r₀ / (r₁ : ℝ) ^ 2) := by
    have hq_le : (r₀ / (r₁ : ℝ)) ^ n ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hr₁_pos).mpr hr₀_le_r₁)
    have hr₁_ne : (r₁ : ℝ) ≠ 0 := hr₁_pos.ne'
    have hident :
        (r₁ : ℝ) ^ (n + 2) * (r₀ / (r₁ : ℝ)) ^ n * (r₀ / (r₁ : ℝ) ^ 2) = r₀ ^ (n + 1) := by
      rw [div_pow]; field_simp; ring
    calc
      r₀ ^ (n + 1)
        = (r₁ : ℝ) ^ (n + 2) * (r₀ / (r₁ : ℝ)) ^ n * (r₀ / (r₁ : ℝ) ^ 2) := hident.symm
      _ ≤ (r₁ : ℝ) ^ (n + 2) * 1 * (r₀ / (r₁ : ℝ) ^ 2) := by gcongr
      _ = (r₁ : ℝ) ^ (n + 2) * (r₀ / (r₁ : ℝ) ^ 2) := by ring
  calc
    ‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : K)‖ * r₀ ^ (n + 1)
      ≤ ‖F (n + 2)‖ * ((r₁ : ℝ) ^ (n + 2) * (r₀ / (r₁ : ℝ) ^ 2)) := by gcongr
    _ = (‖F (n + 2)‖ * (r₁ : ℝ) ^ (n + 2)) * (r₀ / (r₁ : ℝ) ^ 2) := (mul_assoc _ _ _).symm
    _ ≤ C * (r₀ / (r₁ : ℝ) ^ 2) := by gcongr; exact hC (n + 2)
    _ ≤ C * (((r₁ : ℝ) ^ 2 / (2 * C)) / (r₁ : ℝ) ^ 2) := by gcongr
    _ = 1 / 2 := by
        have hr₁_ne : (r₁ : ℝ) ≠ 0 := hr₁_pos.ne'
        have hC_ne : C ≠ 0 := hC_pos.ne'
        field_simp

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {U : Set K} {φ : K → K} {x₀ : K} {r : ℝ}

private theorem norm_apply_sub_fixedPt_le (hφ : IsBallAnalyticOn K U φ)
    (hfix : Function.IsFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    {q : ℝ} (hq : taylorBoundFrom 1 φ x₀ r ≤ ENNReal.ofReal q) (hq0 : 0 ≤ q)
    {x : K} (hx : x ∈ Metric.ball x₀ r) :
    ‖φ x - x₀‖ ≤ q * ‖x - x₀‖ := by
  obtain ⟨F, hF⟩ := hφ.exists_hasFPowerSeriesOnBall (hball (Metric.mem_ball_self hr)) hr hball
  set y : K := x - x₀
  have hy : ‖y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm, y] using hx
  have hsum0 := hasSum_taylorSeries_of_hasFPowerSeriesOnBall hF hy
  rw [add_sub_cancel] at hsum0
  have hsum1 := (hasSum_nat_add_iff' 1).mpr hsum0
  simp only [Finset.sum_range_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_zero, mul_one, hfix.eq] at hsum1
  refine norm_le_of_hasSum hsum1 fun n ↦ ?_
  have hn_le : ‖iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : K)‖ * r ^ n ≤ q :=
    (ENNReal.ofReal_le_ofReal_iff hq0).mp
      ((le_iSup (fun m : ℕ ↦ ENNReal.ofReal
        (‖iteratedDeriv (m + 1) φ x₀ / ((m + 1).factorial : K)‖ * r ^ m)) n).trans hq)
  calc
    ‖(iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : K)) * y ^ (n + 1)‖
      = (‖iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : K)‖ * ‖y‖ ^ n) * ‖y‖ := by
        rw [norm_mul, norm_pow, pow_succ, mul_assoc]
    _ ≤ (‖iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : K)‖ * r ^ n) * ‖y‖ := by gcongr
    _ ≤ q * ‖y‖ := by gcongr

/-- Ultrametric attractive basin criterion (`taylorBoundFrom` form): if `x₀` is an attractive fixed
point of a ball-analytic map `φ` on `U`, `0 < r`, `Metric.ball x₀ r ⊆ U`, and
`taylorBoundFrom 1 φ x₀ r < 1`, then `Metric.ball x₀ r ⊆ basinOn φ U x₀`. -/
theorem ball_subset_basinOn_of_taylorBoundFrom_lt_one (hφ : IsBallAnalyticOn K U φ)
    (hattr : IsAttractiveFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hQ : taylorBoundFrom 1 φ x₀ r < 1) :
    Metric.ball x₀ r ⊆ basinOn φ U x₀ := by
  have hQtop : taylorBoundFrom 1 φ x₀ r ≠ ⊤ := ne_top_of_lt hQ
  set q : ℝ := (taylorBoundFrom 1 φ x₀ r).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q < 1 := by simpa [q] using (ENNReal.toReal_lt_toReal hQtop ENNReal.one_ne_top).mpr hQ
  have hq_le : taylorBoundFrom 1 φ x₀ r ≤ ENNReal.ofReal q := by
    simp [q, ENNReal.ofReal_toReal hQtop]
  have hstep : ∀ z ∈ Metric.ball x₀ r, ‖φ z - x₀‖ ≤ q * ‖z - x₀‖ :=
    fun z hz ↦ norm_apply_sub_fixedPt_le hφ hattr.isFixedPt hr hball hq_le hq0 hz
  intro x hx
  refine ⟨hball hx, ?_⟩
  have hiter : ∀ m : ℕ, φ^[m] x ∈ Metric.ball x₀ r ∧ dist (φ^[m] x) x₀ ≤ q ^ m * dist x x₀ := by
    intro m
    induction m with
    | zero => simp [hx]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hd : dist (φ (φ^[m] x)) x₀ ≤ q * dist (φ^[m] x) x₀ := by
        simpa [dist_eq_norm] using hstep (φ^[m] x) ih.1
      refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
      · calc
          dist (φ (φ^[m] x)) x₀ ≤ q * dist (φ^[m] x) x₀ := hd
          _ ≤ 1 * dist (φ^[m] x) x₀ := by gcongr
          _ < r := by simpa using Metric.mem_ball.mp ih.1
      · calc
          dist (φ (φ^[m] x)) x₀ ≤ q * dist (φ^[m] x) x₀ := hd
          _ ≤ q * (q ^ m * dist x x₀) := by gcongr; exact ih.2
          _ = q ^ (m + 1) * dist x x₀ := by rw [pow_succ']; ring
  rw [_root_.Dynamics.mem_attractingBasin_iff, Metric.tendsto_atTop]
  have hpow : Filter.Tendsto (fun m : ℕ ↦ q ^ m * dist x x₀) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (dist x x₀)
  have hd0 := squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hiter m).2) hpow
  exact fun ε hε ↦ Filter.eventually_atTop.mp (hd0.eventually (gt_mem_nhds hε))

/-- Global-basin corollary of `ball_subset_basinOn_of_taylorBoundFrom_lt_one`. -/
theorem ball_subset_basin_of_taylorBoundFrom_lt_one (hφ : IsBallAnalyticOn K U φ)
    (hattr : IsAttractiveFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hQ : taylorBoundFrom 1 φ x₀ r < 1) :
    Metric.ball x₀ r ⊆ basin φ x₀ :=
  (ball_subset_basinOn_of_taylorBoundFrom_lt_one hφ hattr hr hball hQ).trans basinOn_subset_basin

/-- Attractor corollary of `ball_subset_basinOn_of_taylorBoundFrom_lt_one`. -/
theorem isAttractorOn_of_taylorBoundFrom_lt_one (hφ : IsBallAnalyticOn K U φ)
    (hattr : IsAttractiveFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hQ : taylorBoundFrom 1 φ x₀ r < 1) :
    IsAttractorOn φ U x₀ :=
  have hsub := ball_subset_basinOn_of_taylorBoundFrom_lt_one hφ hattr hr hball hQ
  ⟨hball (Metric.mem_ball_self hr), hattr.isFixedPt, Metric.ball x₀ r,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr), fun _ hx ↦ (hsub hx).2⟩

/-- Ultrametric attractive basin criterion (`IsGreatest` / `max` form). -/
theorem ball_subset_basinOn_of_isGreatest_lt_one (hφ : IsBallAnalyticOn K U φ)
    (hattr : IsAttractiveFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hQ : ∃ Q < 1, IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : K)‖ * r ^ n) Q) :
    Metric.ball x₀ r ⊆ basinOn φ U x₀ := by
  obtain ⟨Q, hQ1, hQmax⟩ := hQ
  apply ball_subset_basinOn_of_taylorBoundFrom_lt_one hφ hattr hr hball
  rw [taylorBoundFrom_eq_ofReal_of_isGreatest hQmax]
  exact ENNReal.ofReal_lt_one.mpr hQ1

/-- Global-basin version of `ball_subset_basinOn_of_isGreatest_lt_one`. -/
theorem ball_subset_basin_of_isGreatest_lt_one (hφ : IsBallAnalyticOn K U φ)
    (hattr : IsAttractiveFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hQ : ∃ Q < 1, IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : K)‖ * r ^ n) Q) :
    Metric.ball x₀ r ⊆ basin φ x₀ :=
  (ball_subset_basinOn_of_isGreatest_lt_one hφ hattr hr hball hQ).trans basinOn_subset_basin

/-- Attractor corollary of `ball_subset_basinOn_of_isGreatest_lt_one`. -/
theorem isAttractorOn_of_isGreatest_lt_one (hφ : IsBallAnalyticOn K U φ)
    (hattr : IsAttractiveFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hQ : ∃ Q < 1, IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : K)‖ * r ^ n) Q) :
    IsAttractorOn φ U x₀ := by
  obtain ⟨Q, hQ1, hQmax⟩ := hQ
  apply isAttractorOn_of_taylorBoundFrom_lt_one hφ hattr hr hball
  rw [taylorBoundFrom_eq_ofReal_of_isGreatest hQmax]
  exact ENNReal.ofReal_lt_one.mpr hQ1

/-- Ultrametric Siegel disk criterion (`taylorBoundFrom` form): if `x₀` is an indifferent fixed
point of a ball-analytic map `φ` on `U`, `0 < r`, `Metric.ball x₀ r ⊆ U`, and
`taylorBoundFrom 2 φ x₀ r < ENNReal.ofReal ‖deriv φ x₀‖`, then `IsSiegelDiskRadiusOn φ U x₀ r`. -/
theorem isSiegelDiskRadiusOn_of_taylorBoundFrom_lt (hφ : IsBallAnalyticOn K U φ)
    (hind : IsIndifferentFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hS : taylorBoundFrom 2 φ x₀ r < ENNReal.ofReal ‖deriv φ x₀‖) :
    IsSiegelDiskRadiusOn φ U x₀ r := by
  rw [isSiegelDiskRadiusOn_iff_mapsTo_sphere]
  refine ⟨hr, hball, fun ρ hρ x hx ↦ ?_⟩
  rw [Metric.mem_sphere, dist_eq_norm] at hx ⊢
  have hρ0 : 0 ≤ ρ := hx ▸ norm_nonneg _
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simp [sub_eq_zero.mp (norm_eq_zero.mp hx), hind.isFixedPt.eq]
  · obtain ⟨F, hF⟩ := hφ.exists_hasFPowerSeriesOnBall (hball (Metric.mem_ball_self hr)) hr hball
    set y : K := x - x₀
    have hy_norm : ‖y‖ = ρ := hx
    have hsum0 := hasSum_taylorSeries_of_hasFPowerSeriesOnBall hF (hy_norm ▸ hρ)
    rw [add_sub_cancel] at hsum0
    have hsum2 := (hasSum_nat_add_iff' 2).mpr hsum0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, iteratedDeriv_one,
      Nat.factorial_one, pow_one, hind.isFixedPt.eq] at hsum2
    have hStop : taylorBoundFrom 2 φ x₀ r ≠ ⊤ := ne_top_of_lt hS
    set s : ℝ := (taylorBoundFrom 2 φ x₀ r).toReal
    have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
    have hs_lt : s < ‖deriv φ x₀‖ := by
      have := (ENNReal.toReal_lt_toReal hStop ENNReal.ofReal_ne_top).mpr hS
      rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at this
    have hrem_le : ‖φ x - (x₀ + deriv φ x₀ * y)‖ ≤ s * ρ := by
      refine norm_le_of_hasSum hsum2 fun n ↦ ?_
      have hn_le : ‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : K)‖ * r ^ (n + 1) ≤ s := by
        refine (ENNReal.ofReal_le_ofReal_iff hs0).mp ?_
        rw [ENNReal.ofReal_toReal hStop]
        exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal
          (‖iteratedDeriv (m + 2) φ x₀ / ((m + 2).factorial : K)‖ * r ^ (m + 1))) n
      calc
        ‖(iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : K)) * y ^ (n + 2)‖
          = (‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : K)‖ * ρ ^ (n + 1)) * ρ := by
            rw [norm_mul, norm_pow, hy_norm, pow_succ, mul_assoc]
        _ ≤ (‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : K)‖ * r ^ (n + 1)) * ρ := by
            gcongr
        _ ≤ s * ρ := by gcongr
    have hdom : ‖φ x - (x₀ + deriv φ x₀ * y)‖ < ‖deriv φ x₀ * y‖ := by
      rw [norm_mul, hy_norm]
      exact hrem_le.trans_lt (mul_lt_mul_of_pos_right hs_lt hρ_pos)
    have hsplit : φ x - x₀ = deriv φ x₀ * y + (φ x - (x₀ + deriv φ x₀ * y)) := by ring
    rw [hsplit, norm_add_eq_left_of_norm_lt hdom, norm_mul, hind.norm_deriv_eq_one, one_mul,
      hy_norm]

/-- Maximum Siegel disk inclusion from `taylorBoundFrom 2 φ x₀ r < ENNReal.ofReal ‖deriv φ x₀‖`. -/
theorem ball_subset_maxSiegelDiskOn_of_taylorBoundFrom_lt (hφ : IsBallAnalyticOn K U φ)
    (hind : IsIndifferentFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hS : taylorBoundFrom 2 φ x₀ r < ENNReal.ofReal ‖deriv φ x₀‖) :
    Metric.ball x₀ r ⊆ maxSiegelDiskOn φ U x₀ :=
  ball_subset_maxSiegelDiskOn_of_isSiegelDiskRadiusOn
    (isSiegelDiskRadiusOn_of_taylorBoundFrom_lt hφ hind hr hball hS)

/-- Ultrametric Siegel disk criterion (`IsGreatest` / `max` form). -/
theorem isSiegelDiskRadiusOn_of_isGreatest_lt (hφ : IsBallAnalyticOn K U φ)
    (hind : IsIndifferentFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hS : ∃ S < ‖deriv φ x₀‖, IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : K)‖ * r ^ (n + 1)) S) :
    IsSiegelDiskRadiusOn φ U x₀ r := by
  obtain ⟨S, hSlt, hSmax⟩ := hS
  apply isSiegelDiskRadiusOn_of_taylorBoundFrom_lt hφ hind hr hball
  rw [taylorBoundFrom_eq_ofReal_of_isGreatest hSmax]
  exact (ENNReal.ofReal_lt_ofReal_iff (by rw [hind.norm_deriv_eq_one]; exact zero_lt_one)).mpr hSlt

/-- Maximum Siegel disk inclusion (`IsGreatest` / `max` form). -/
theorem ball_subset_maxSiegelDiskOn_of_isGreatest_lt (hφ : IsBallAnalyticOn K U φ)
    (hind : IsIndifferentFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hS : ∃ S < ‖deriv φ x₀‖, IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : K)‖ * r ^ (n + 1)) S) :
    Metric.ball x₀ r ⊆ maxSiegelDiskOn φ U x₀ :=
  ball_subset_maxSiegelDiskOn_of_isSiegelDiskRadiusOn
    (isSiegelDiskRadiusOn_of_isGreatest_lt hφ hind hr hball hS)

/-- Every indifferent fixed point `x₀ ∈ U` of a ball-analytic map `φ` on an ultrametric complete
characteristic-zero normed field is the center of a Siegel disk contained in `U`. -/
theorem IsIndifferentFixedPt.exists_isSiegelDiskRadiusOn (hind : IsIndifferentFixedPt φ x₀)
    (hφ : IsBallAnalyticOn K U φ) (hx₀ : x₀ ∈ U) :
    ∃ r > 0, IsSiegelDiskRadiusOn φ U x₀ r := by
  obtain ⟨r₀, hr₀_pos, hr₀_ball, hbound⟩ := exists_radius_taylorBoundFrom_two_le_half hφ hx₀
  refine ⟨r₀, hr₀_pos, isSiegelDiskRadiusOn_of_taylorBoundFrom_lt hφ hind hr₀_pos hr₀_ball ?_⟩
  rw [hind.norm_deriv_eq_one, ENNReal.ofReal_one]
  exact hbound.trans_lt (by norm_num)

/-- Every attractive fixed point `x₀ ∈ U` of a ball-analytic map `φ` on an ultrametric complete
characteristic-zero normed field is an attractor relative to `U`. -/
theorem IsAttractiveFixedPt.isAttractorOn (hattr : IsAttractiveFixedPt φ x₀)
    (hφ : IsBallAnalyticOn K U φ) (hx₀ : x₀ ∈ U) :
    IsAttractorOn φ U x₀ := by
  obtain ⟨r₀, hr₀_pos, hr₀_ball, hbound⟩ := exists_radius_taylorBoundFrom_two_le_half hφ hx₀
  apply isAttractorOn_of_taylorBoundFrom_lt_one hφ hattr hr₀_pos hr₀_ball
  refine lt_of_le_of_lt (b := max (ENNReal.ofReal ‖deriv φ x₀‖) (ENNReal.ofReal (1 / 2)))
    (iSup_le fun n ↦ ?_) (max_lt (ENNReal.ofReal_lt_one.mpr hattr.norm_deriv_lt_one) (by norm_num))
  rcases n with _ | m
  · simp only [zero_add, Nat.sub_self, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one,
      pow_zero, mul_one, le_max_iff, le_refl, true_or]
  · refine le_max_of_le_right ((le_trans ?_ hbound))
    rw [taylorBoundFrom_two]
    exact le_iSup (fun j : ℕ ↦ ENNReal.ofReal
      (‖iteratedDeriv (j + 2) φ x₀ / ((j + 2).factorial : K)‖ * r₀ ^ (j + 1))) m

end UltrametricCriteria

/-! ### Explicit specializations to `ℂ_[p]` -/

section PadicComplex

variable {p : ℕ} [Fact p.Prime] {U : Set ℂ_[p]} {φ : ℂ_[p] → ℂ_[p]} {x₀ : ℂ_[p]} {r : ℝ}

/-- Attractive fixed-point basin inclusion on `ℂ_[p]` (`taylorBoundFrom` form). -/
theorem padicComplex_ball_subset_basinOn_of_taylorBoundFrom_lt_one
    (hφ : IsBallAnalyticOn ℂ_[p] U φ) (hattr : IsAttractiveFixedPt φ x₀)
    (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U) (hQ : taylorBoundFrom 1 φ x₀ r < 1) :
    Metric.ball x₀ r ⊆ basinOn φ U x₀ :=
  ball_subset_basinOn_of_taylorBoundFrom_lt_one hφ hattr hr hball hQ

/-- Global-basin attractive fixed-point inclusion on `ℂ_[p]` (`taylorBoundFrom` form). -/
theorem padicComplex_ball_subset_basin_of_taylorBoundFrom_lt_one
    (hφ : IsBallAnalyticOn ℂ_[p] U φ) (hattr : IsAttractiveFixedPt φ x₀)
    (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U) (hQ : taylorBoundFrom 1 φ x₀ r < 1) :
    Metric.ball x₀ r ⊆ basin φ x₀ :=
  ball_subset_basin_of_taylorBoundFrom_lt_one hφ hattr hr hball hQ

/-- Attractive fixed-point basin inclusion on `ℂ_[p]` (`IsGreatest` / `max` form). -/
theorem padicComplex_ball_subset_basinOn_of_isGreatest_lt_one
    (hφ : IsBallAnalyticOn ℂ_[p] U φ) (hattr : IsAttractiveFixedPt φ x₀)
    (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hQ : ∃ Q < 1, IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : ℂ_[p])‖ * r ^ n) Q) :
    Metric.ball x₀ r ⊆ basinOn φ U x₀ :=
  ball_subset_basinOn_of_isGreatest_lt_one hφ hattr hr hball hQ

/-- Attractor criterion on `ℂ_[p]` (`taylorBoundFrom` form). -/
theorem padicComplex_isAttractorOn_of_taylorBoundFrom_lt_one
    (hφ : IsBallAnalyticOn ℂ_[p] U φ) (hattr : IsAttractiveFixedPt φ x₀)
    (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U) (hQ : taylorBoundFrom 1 φ x₀ r < 1) :
    IsAttractorOn φ U x₀ :=
  isAttractorOn_of_taylorBoundFrom_lt_one hφ hattr hr hball hQ

/-- Every indifferent fixed point `x₀ ∈ U` of a ball-analytic map `φ` on `ℂ_[p]` is the center of a
Siegel disk contained in `U`. -/
theorem padicComplex_exists_isSiegelDiskRadiusOn (hφ : IsBallAnalyticOn ℂ_[p] U φ)
    (hx₀ : x₀ ∈ U) (hind : IsIndifferentFixedPt φ x₀) :
    ∃ r > 0, IsSiegelDiskRadiusOn φ U x₀ r :=
  hind.exists_isSiegelDiskRadiusOn hφ hx₀

/-- Siegel disk radius criterion on `ℂ_[p]` (`taylorBoundFrom` form). -/
theorem padicComplex_isSiegelDiskRadiusOn_of_taylorBoundFrom_lt
    (hφ : IsBallAnalyticOn ℂ_[p] U φ) (hind : IsIndifferentFixedPt φ x₀)
    (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hS : taylorBoundFrom 2 φ x₀ r < ENNReal.ofReal ‖deriv φ x₀‖) :
    IsSiegelDiskRadiusOn φ U x₀ r :=
  isSiegelDiskRadiusOn_of_taylorBoundFrom_lt hφ hind hr hball hS

/-- Maximum Siegel disk inclusion on `ℂ_[p]` (`taylorBoundFrom` form). -/
theorem padicComplex_ball_subset_maxSiegelDiskOn_of_taylorBoundFrom_lt
    (hφ : IsBallAnalyticOn ℂ_[p] U φ) (hind : IsIndifferentFixedPt φ x₀)
    (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hS : taylorBoundFrom 2 φ x₀ r < ENNReal.ofReal ‖deriv φ x₀‖) :
    Metric.ball x₀ r ⊆ maxSiegelDiskOn φ U x₀ :=
  ball_subset_maxSiegelDiskOn_of_taylorBoundFrom_lt hφ hind hr hball hS

/-- Siegel disk radius criterion on `ℂ_[p]` (`IsGreatest` / `max` form). -/
theorem padicComplex_isSiegelDiskRadiusOn_of_isGreatest_lt
    (hφ : IsBallAnalyticOn ℂ_[p] U φ) (hind : IsIndifferentFixedPt φ x₀)
    (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hS : ∃ S < ‖deriv φ x₀‖, IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : ℂ_[p])‖ * r ^ (n + 1)) S) :
    IsSiegelDiskRadiusOn φ U x₀ r :=
  isSiegelDiskRadiusOn_of_isGreatest_lt hφ hind hr hball hS

/-- Maximum Siegel disk inclusion on `ℂ_[p]` (`IsGreatest` / `max` form). -/
theorem padicComplex_ball_subset_maxSiegelDiskOn_of_isGreatest_lt
    (hφ : IsBallAnalyticOn ℂ_[p] U φ) (hind : IsIndifferentFixedPt φ x₀)
    (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hS : ∃ S < ‖deriv φ x₀‖, IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : ℂ_[p])‖ * r ^ (n + 1)) S) :
    Metric.ball x₀ r ⊆ maxSiegelDiskOn φ U x₀ :=
  ball_subset_maxSiegelDiskOn_of_isGreatest_lt hφ hind hr hball hS

private theorem iterate_deriv_const_succ {K : Type*} [NontriviallyNormedField K] (c : K) (m : ℕ) :
    deriv^[m + 1] (fun _ : K ↦ c) = fun _ ↦ 0 := by
  induction m with
  | zero => ext y; exact deriv_const y c
  | succ m ih => rw [Function.iterate_succ_apply', ih]; ext y; exact deriv_const y (0 : K)

/-- Unconditional non-degenerate witness on `ℂ_[2]` verifying all joint hypotheses and
conclusion of `ball_subset_basinOn_of_isGreatest_lt_one` (`φ x = 2 * x` on `Set.univ`, `x₀ = 0`,
`r = 1`, `Q = 1 / 2 < 1`). -/
theorem exists_isGreatest_basin_witness_two :
    ∃ (U : Set ℂ_[2]) (φ : ℂ_[2] → ℂ_[2]) (x₀ : ℂ_[2]) (r Q : ℝ),
      IsBallAnalyticOn ℂ_[2] U φ ∧
      IsAttractiveFixedPt φ x₀ ∧
      0 < r ∧
      Metric.ball x₀ r ⊆ U ∧
      Q < 1 ∧
      IsGreatest (Set.range fun n : ℕ ↦
        ‖iteratedDeriv (n + 1) φ x₀ / ((n + 1).factorial : ℂ_[2])‖ * r ^ n) Q ∧
      Metric.ball x₀ r ⊆ basinOn φ U x₀ := by
  let φ : ℂ_[2] → ℂ_[2] := fun x ↦ (2 : ℂ_[2]) * x
  have hφ : IsBallAnalyticOn ℂ_[2] Set.univ φ :=
    (isBallAnalyticOn_id isOpen_univ).const_smul (2 : ℂ_[2])
  have hderiv_all : ∀ x : ℂ_[2], deriv φ x = (2 : ℂ_[2]) := fun x ↦ by
    have hd : HasDerivAt φ ((2 : ℂ_[2]) * 1) x := by
      simpa only [φ, id_eq] using (hasDerivAt_id x).const_mul (2 : ℂ_[2])
    simpa only [mul_one] using hd.deriv
  have hnorm2 : ‖(2 : ℂ_[2])‖ = (1 / 2 : ℝ) := by
    have hcast : (((2 : ℕ) : ℚ_[2]) : ℂ_[2]) = (2 : ℂ_[2]) :=
      map_ofNat (algebraMap ℚ_[2] ℂ_[2]) 2
    rw [← hcast, _root_.PadicComplex.norm_extends', Padic.norm_p]; norm_num
  have hattr : IsAttractiveFixedPt φ 0 := by
    rw [isAttractiveFixedPt_iff, hderiv_all 0, hnorm2]
    exact ⟨by simp [Function.IsFixedPt, φ], by norm_num, by norm_num⟩
  have hterm0 : ‖iteratedDeriv 1 φ 0 / ((Nat.factorial 1 : ℕ) : ℂ_[2])‖ *
      (1 : ℝ) ^ (0 : ℕ) = 1 / 2 := by
    simp only [iteratedDeriv_one, hderiv_all 0, Nat.factorial_one, Nat.cast_one,
      div_one, pow_zero, mul_one, hnorm2]
  have hQmax : IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 1) φ 0 / ((n + 1).factorial : ℂ_[2])‖ * (1 : ℝ) ^ n) (1 / 2) := by
    refine ⟨⟨0, hterm0⟩, ?_⟩
    rintro _ ⟨_ | k, rfl⟩
    · exact hterm0.le
    · have hzero : iteratedDeriv (k + 1 + 1) φ 0 = 0 := by
        rw [iteratedDeriv_eq_iterate, show k + 1 + 1 = (k + 1) + 1 by omega,
          Function.iterate_succ_apply, show deriv φ = fun _ ↦ (2 : ℂ_[2]) from funext hderiv_all,
          iterate_deriv_const_succ]
      simp [hzero]
  exact ⟨Set.univ, φ, 0, 1, 1 / 2, hφ, hattr, zero_lt_one, Set.subset_univ _, by norm_num, hQmax,
    ball_subset_basinOn_of_isGreatest_lt_one hφ hattr zero_lt_one (Set.subset_univ _)
      ⟨1 / 2, by norm_num, hQmax⟩⟩

/-- Unconditional non-degenerate witness on `ℂ_[3]` verifying all joint hypotheses and
conclusion of `ball_subset_maxSiegelDiskOn_of_isGreatest_lt` (`φ x = x + x ^ 2` on `Set.univ`,
`x₀ = 0`, `r = 1 / 3`, `S = 1 / 3 < ‖deriv φ 0‖`). -/
theorem exists_isGreatest_siegelDisk_witness_three :
    ∃ (U : Set ℂ_[3]) (φ : ℂ_[3] → ℂ_[3]) (x₀ : ℂ_[3]) (r S : ℝ),
      IsBallAnalyticOn ℂ_[3] U φ ∧
      IsIndifferentFixedPt φ x₀ ∧
      0 < r ∧
      Metric.ball x₀ r ⊆ U ∧
      S < ‖deriv φ x₀‖ ∧
      IsGreatest (Set.range fun n : ℕ ↦
        ‖iteratedDeriv (n + 2) φ x₀ / ((n + 2).factorial : ℂ_[3])‖ * r ^ (n + 1)) S ∧
      Metric.ball x₀ r ⊆ maxSiegelDiskOn φ U x₀ := by
  let φ : ℂ_[3] → ℂ_[3] := fun x ↦ x + x ^ 2
  have hφ : IsBallAnalyticOn ℂ_[3] Set.univ φ := by
    refine ⟨isOpen_univ, fun x _ r hr _ ↦ ?_⟩
    obtain ⟨F1, hF1⟩ := (isBallAnalyticOn_id (K := ℂ_[3]) isOpen_univ).2 x (Set.mem_univ x) r hr
      (Set.subset_univ _)
    obtain ⟨F2, hF2⟩ := ((isBallAnalyticOn_id (K := ℂ_[3]) isOpen_univ).pow 2).2 x
      (Set.mem_univ x) r hr (Set.subset_univ _)
    exact ⟨F1 + F2, hF1.add hF2⟩
  have hderiv_all : ∀ x : ℂ_[3], deriv φ x = 1 + 2 * x := fun x ↦ by
    have hd : HasDerivAt (fun z : ℂ_[3] ↦ z + z * z) (1 + (1 * x + x * 1)) x :=
      (hasDerivAt_id x).add ((hasDerivAt_id x).mul (hasDerivAt_id x))
    have hfeq : (fun z : ℂ_[3] ↦ z + z * z) = φ := by ext z; simp [φ, sq]
    rw [hfeq, show 1 + (1 * x + x * 1) = 1 + 2 * x by ring] at hd
    exact hd.deriv
  have hind : IsIndifferentFixedPt φ 0 := by
    rw [isIndifferentFixedPt_iff, hderiv_all 0]
    exact ⟨by simp [Function.IsFixedPt, φ], by simp⟩
  have hSlt : (1 / 3 : ℝ) < ‖deriv φ 0‖ := by
    rw [hderiv_all 0]; simp only [mul_zero, add_zero, norm_one]; norm_num
  have hSmax : IsGreatest (Set.range fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) φ 0 / ((n + 2).factorial : ℂ_[3])‖ * (1 / 3 : ℝ) ^ (n + 1))
      (1 / 3) := by
    have hderiv2_all : ∀ x : ℂ_[3], deriv (deriv φ) x = 2 := fun x ↦ by
      rw [show deriv φ = fun z : ℂ_[3] ↦ 1 + 2 * z from funext hderiv_all]
      have hd : HasDerivAt (fun z : ℂ_[3] ↦ (1 : ℂ_[3]) + 2 * z) (0 + 2 * 1) x :=
        (hasDerivAt_const x (1 : ℂ_[3])).add ((hasDerivAt_id x).const_mul (2 : ℂ_[3]))
      have hd' := hd.deriv; simp [hd']
    have hterm0 : ‖iteratedDeriv 2 φ 0 / ((Nat.factorial 2 : ℕ) : ℂ_[3])‖ *
        (1 / 3 : ℝ) ^ (0 + 1) = 1 / 3 := by
      rw [iteratedDeriv_eq_iterate, show (deriv^[2] φ 0) = 2 from hderiv2_all 0]
      have hdiv : (2 : ℂ_[3]) / ((Nat.factorial 2 : ℕ) : ℂ_[3]) = 1 := by norm_num [Nat.factorial]
      rw [hdiv, norm_one, one_mul, zero_add, pow_one]
    refine ⟨⟨0, hterm0⟩, ?_⟩
    rintro _ ⟨_ | k, rfl⟩
    · exact hterm0.le
    · have hzero : iteratedDeriv (k + 1 + 2) φ 0 = 0 := by
        rw [iteratedDeriv_eq_iterate, show k + 1 + 2 = (k + 1) + 2 by omega,
          Function.iterate_add_apply]
        change deriv^[k + 1] (deriv (deriv φ)) 0 = 0
        rw [show deriv (deriv φ) = fun _ ↦ (2 : ℂ_[3]) from funext hderiv2_all,
          iterate_deriv_const_succ]
      simp [hzero]
  exact ⟨Set.univ, φ, 0, 1 / 3, 1 / 3, hφ, hind, by norm_num, Set.subset_univ _, hSlt, hSmax,
    ball_subset_maxSiegelDiskOn_of_isGreatest_lt hφ hind (by norm_num) (Set.subset_univ _)
      ⟨1 / 3, hSlt, hSmax⟩⟩

end PadicComplex

end Dynamics

end Papers.arxiv_2101_05750
