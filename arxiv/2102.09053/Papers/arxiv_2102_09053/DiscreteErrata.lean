module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09053.Defs
public import Papers.arxiv_2102_09053.DiscreteHalf
public import Papers.arxiv_2102_09053.GaussianVariance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexamples for Unguarded Literal `Theorem 2` (`thm:discrete_0.5`, `arXiv:2102.09053v1`)

Formalizes two counterexamples (using only standard Lean axioms) under the equicorrelated Gaussian
model `S_ij = 1` showing why the hypotheses added in `DiscreteHalf.lean` (`0 < θ` and
logarithmic grid reachability when `θ ≤ 2 / 5`) are necessary in `Theorem 2` (`thm:discrete_0.5`):

1. `erratum_discreteHalf_theta_zero`: at the omitted boundary endpoint `θ = 0` (`δ ≡ 1`), no
   bounding sequence satisfying Property `(b)` at fixed `α = 1 / 10` can yield asymptotic
   upper-bound consistency `P(π̂*_δ > (1 - 1 / 2) π_n) → 1`, even with `A_n = n + 2 → ∞`.
2. `erratum_discreteHalf_super_sparse`: when `θ = 1 / 10 ≤ 2 / 5` and `π_n = p_n^{-9 / 10}`
   violates grid reachability (`9 / 10 > 5 θ / 2 = 1 / 4`), every hypothesis of literal
   `thm:discrete_0.5` holds (`A_n = p_n → ∞` satisfies `cond:theta_05`), yet no bounding sequence
   satisfying Property `(b)` at `α = 1 / 10` achieves upper-bound consistency.

## Main declarations

* `Papers.arxiv_2102_09053.erratum_discreteHalf_theta_zero`
* `Papers.arxiv_2102_09053.erratum_discreteHalf_super_sparse`

## Source correspondence

* `Proportion.tex` (`arXiv:2102.09053v1`, `thm:discrete_0.5`,
  lines 253–268).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09053

/-! ### 1. Equicorrelated Gaussian Model (`S_ij = 1`) and Tail Bounds -/

private def S_eq (p : ℕ) : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1

private lemma posSemidef_S_eq (p : ℕ) : (S_eq p).PosSemidef := by
  let L : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have h : S_eq p = L * L.conjTranspose := by
    ext i j; simp [S_eq, L, Matrix.mul_apply]
  rw [h]; exact Matrix.posSemidef_self_mul_conjTranspose L

private lemma S_eq_diag (p : ℕ) (i : Fin p) : S_eq p i i = 1 := rfl

private lemma meanAbsCorr_S_eq {p : ℕ} (hp : 0 < p) : meanAbsCorr (S_eq p) = 1 := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [meanAbsCorr_def]
  simp only [S_eq, Matrix.of_apply, abs_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hpR.ne']

private def equicorrVec {p : ℕ} (I₁ : Finset (Fin p)) (A x : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ (if j ∈ I₁ then A else 0) + x

private lemma hasLaw_equicorrVec {p : ℕ} (I₁ : Finset (Fin p)) (A : ℝ) :
    HasLaw (equicorrVec I₁ A) (multivariateGaussian (signalMean I₁ A) (S_eq p))
      (gaussianReal 0 1) := by
  have hmeas_vec : Measurable (equicorrVec I₁ A) := by
    rw [show equicorrVec I₁ A = fun x ↦ signalMean I₁ A + WithLp.toLp 2 (fun _ : Fin p ↦ x) from
      funext fun x ↦ by ext j; simp [equicorrVec, signalMean_apply]]
    exact measurable_const.add (by fun_prop)
  refine ⟨hmeas_vec.aemeasurable, ?_⟩
  have hpi : (gaussianReal 0 1).map (fun (x : ℝ) (_ : Fin 1) ↦ x) =
      Measure.pi (fun _ : Fin 1 ↦ gaussianReal 0 1) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hm : Measurable (fun (x : ℝ) (_ : Fin 1) ↦ x) := by fun_prop
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun (x : ℝ) (_ : Fin 1) ↦ x) ⁻¹' Set.univ.pi s = s 0 := by
      ext x; simp
    rw [hpre, Fin.prod_univ_one]
  have h1d : (gaussianReal 0 1).map (fun x : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [multivariateGaussian_one_eq_map_pi]
    simp_rw [PiLp.zero_apply]
    have hm2 : Measurable (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) := by fun_prop
    rw [← hpi, Measure.map_map hm2 (by fun_prop)]
    rfl
  let L : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
    (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)) L (signalMean I₁ A)
  have hL0 : L.toEuclideanLin 0 + signalMean I₁ A = signalMean I₁ A := by simp
  have hLS : L * (1 : Matrix (Fin 1) (Fin 1) ℝ) * L.transpose = S_eq p := by
    ext i j; simp [L, S_eq, Matrix.mul_apply]
  rw [hL0, hLS] at haff
  have hcomp : equicorrVec I₁ A = (fun v ↦ L.toEuclideanLin v + signalMean I₁ A) ∘
      (fun x : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x) := by
    ext x j
    simp [equicorrVec, signalMean_apply, L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h1d, haff]

private lemma measureReal_gaussianReal_Icc_neg_one_one :
    (1 / 3 : ℝ) < (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
  have hcc : (gaussianReal 0 1).real (Set.Icc (-1) 1) =
      cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1) := by
    simpa using measureReal_gaussianReal_eq_cdf_zero_one (m := 0) one_ne_zero (l := -1) (r := 1)
      (by norm_num) Set.Ioo_subset_Icc_self Subset.rfl
  have heq : (gaussianReal 0 1).real (Set.Icc (-1) 1) = 1 - 2 * stdGaussianSurv 1 := by
    rw [hcc, ← stdGaussianSurv_eq_cdf_neg, stdGaussianSurv_def]; ring
  have hsurv : stdGaussianSurv 1 ≤ (1 / 2 : ℝ) * Real.exp (-1 / 2) := by
    simpa using stdGaussianSurv_le_half_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hexp : Real.exp (-1 / 2 : ℝ) < 2 / 3 := by
    have h2 : (3 / 2 : ℝ) ^ 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hsqrt : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      refine (Real.sqrt_lt_sqrt (by positivity) h2).trans_eq ?_
      rw [← hsq, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg]
    exact ((inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hsqrt).trans_eq (by norm_num)
  linarith

private lemma one_sixth_lt_two_stdGaussianSurv_one : (1 / 6 : ℝ) < 2 * stdGaussianSurv 1 := by
  have hge := stdGaussianSurv_ge_exp_div (by norm_num : (1 : ℝ) ≤ 1)
  have hexp : (1 / 2 : ℝ) < Real.exp (-1 ^ 2 / 2 : ℝ) := by
    have h4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hsqrt : Real.exp (1 / 2) < 2 := by
      rw [← Real.sqrt_mul_self (Real.exp_pos (1 / 2 : ℝ)).le,
        ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      exact Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
    rw [show (-1 ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hsqrt |>.trans_eq' (by norm_num)
  have h2pi : 2 * Real.sqrt (2 * π) * 1 < 6 := by
    have hlt : Real.sqrt (2 * π) < 3 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.pi_lt_four])
    linarith
  have h1 : (1 / 12 : ℝ) < stdGaussianSurv 1 := by
    have hden_pos : 0 < 2 * Real.sqrt (2 * π) * 1 :=
      mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))) one_pos
    have hdiv : (1 / 2 : ℝ) / 6 < Real.exp (-1 ^ 2 / 2 : ℝ) / (2 * Real.sqrt (2 * π) * 1) :=
      div_lt_div₀ hexp h2pi.le (Real.exp_pos _).le hden_pos
    linarith
  linarith

private lemma equicorr_c_lower_bound {p : ℕ} (hp : 2 ≤ p) {θ c : ℝ} (hθ0 : 0 ≤ θ)
    (hb : (gaussianReal 0 1).real
      {x : ℝ | c < discreteNullStat (fun i ↦ equicorrVec (∅ : Finset (Fin p)) 0 x i)
        (thetaBoundingFun θ)} < 1 / 10) :
    (1 / 6 : ℝ) < c := by
  have hsub : ¬ (Set.Icc (-1 : ℝ) 1 ⊆
      {x : ℝ | c < discreteNullStat (fun i ↦ equicorrVec (∅ : Finset (Fin p)) 0 x i)
        (thetaBoundingFun θ)}) := fun h ↦ by
    have hm := measureReal_mono h (measure_ne_top (gaussianReal 0 1) _)
    linarith [measureReal_gaussianReal_Icc_neg_one_one]
  rw [Set.not_subset] at hsub
  rcases hsub with ⟨x, hx, hnx⟩
  have hle : discreteNullStat (fun i ↦ equicorrVec (∅ : Finset (Fin p)) 0 x i)
      (thetaBoundingFun θ) ≤ c := not_lt.mp hnx
  have hk1 : 1 ∈ discreteGrid p := mem_discreteGrid_iff.mpr ⟨le_rfl, by
    rcases discreteGrid_nonempty hp with ⟨g, hg⟩
    exact (mem_discreteGrid_iff.mp hg).1.trans (mem_discreteGrid_iff.mp hg).2⟩
  have h1 := (le_discreteNullStat _ (thetaBoundingFun θ) hk1).trans hle
  have hemp : empTailProp (fun i ↦ equicorrVec (∅ : Finset (Fin p)) 0 x i) (1 : ℕ) = 0 := by
    rw [empTailProp_def]; simp only [mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
    right; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ ((1 : ℕ) : ℝ) < |equicorrVec (∅ : Finset (Fin p)) 0 x j| := by
      simpa [equicorrVec] using (abs_le.mpr hx)
    simp only [hnot, ↓reduceIte]
  rw [hemp, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two (stdGaussianSurv_nonneg _)),
    Nat.cast_one] at h1
  have hrpow : thetaBoundingFun θ 1 ≤ 1 := by
    rw [thetaBoundingFun_def]
    exact Real.rpow_le_one (stdGaussianSurv_nonneg 1) (stdGaussianSurv_lt_one 1).le hθ0
  have hdiv : 2 * stdGaussianSurv 1 ≤ 2 * stdGaussianSurv 1 / thetaBoundingFun θ 1 :=
    le_div_self (mul_nonneg zero_le_two (stdGaussianSurv_nonneg 1)) (thetaBoundingFun_pos θ 1) hrpow
  linarith [one_sixth_lt_two_stdGaussianSurv_one]

private lemma equicorr_piHat_le_zero_of_bound {p : ℕ} (hp : 2 ≤ p) {I₁ : Finset (Fin p)}
    {A θ c x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hdom : ∀ k ∈ discreteGrid p, signalProp p I₁ ≤ c * thetaBoundingFun θ k) :
    discretePiHat (fun i ↦ equicorrVec I₁ A x i) (thetaBoundingFun θ) c ≤ 0 := by
  rw [discretePiHat_def]
  simp only [discreteGrid_nonempty hp, ↓reduceDIte]
  refine Finset.sup'_le (discreteGrid_nonempty hp) _ fun k hk ↦ ?_
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (mem_discreteGrid_iff.mp hk).1
  refine div_nonpos_of_nonpos_of_nonneg ?_ (one_sub_two_mul_stdGaussianSurv_pos hkpos).le
  have hemp : empTailProp (fun i ↦ equicorrVec I₁ A x i) k ≤ signalProp p I₁ := by
    rw [empTailProp_def, signalProp_def, div_eq_mul_inv, mul_comm (I₁.card : ℝ) _]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ j : Fin p, (if (k : ℝ) < |equicorrVec I₁ A x j| then (1 : ℝ) else 0)
        ≤ ∑ j : Fin p, (if j ∈ I₁ then (1 : ℝ) else 0) := Finset.sum_le_sum fun j _ ↦ by
          by_cases hj : j ∈ I₁
          · simp [hj]; split_ifs <;> norm_num
          · have hnot : ¬ (k : ℝ) < |equicorrVec I₁ A x j| := by
              simp only [equicorrVec, hj, ↓reduceIte, zero_add, not_lt]
              exact (abs_le.mpr hx).trans (by exact_mod_cast (mem_discreteGrid_iff.mp hk).1)
            simp [hj, hnot]
      _ = (I₁.card : ℝ) := by simp
  linarith [hdom k hk, stdGaussianSurv_nonneg (k : ℝ)]

/-! ### 2. Boundary Endpoint `θ = 0` (`erratum_discreteHalf_theta_zero`) -/

/-- Counterexample showing `Theorem 2` (`thm:discrete_0.5`) fails at the endpoint `θ = 0`
(`δ(t) = 1`): under the equicorrelated Gaussian model `S = Matrix.of fun _ _ ↦ 1` with
`p_n = (n + 2)^2`, `π_n = 1 / p_n → 0`, and `A_n = n + 2 → ∞`, every bounding sequence
satisfying Property `(b)` at `α = 1 / 10` fails upper-bound consistency. -/
theorem erratum_discreteHalf_theta_zero :
    let p : ℕ → ℕ := fun n ↦ (n + 2) ^ 2
    let S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let I₁ : ∀ n, Finset (Fin (p n)) := fun _ ↦ {0}
    let A : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)
    let P : Measure ℝ := gaussianReal 0 1
    let Z : ∀ n, ℝ → EuclideanSpace ℝ (Fin (p n)) :=
      fun n x ↦ WithLp.toLp 2 fun j ↦ (if j ∈ I₁ n then A n else 0) + x
    let W : ∀ n, ℝ → EuclideanSpace ℝ (Fin (p n)) := fun _ x ↦ WithLp.toLp 2 fun _ ↦ x
    IsProbabilityMeasure P ∧
    (∀ n, 0 < (I₁ n).card) ∧
    (∀ n, 0 < ((I₁ n)ᶜ : Finset (Fin (p n))).card) ∧
    (∀ n, (S n).PosSemidef) ∧
    (∀ n i, S n i i = 1) ∧
    (∀ n, HasLaw (Z n) (multivariateGaussian (signalMean (I₁ n) (A n)) (S n)) P) ∧
    (∀ n, HasLaw (W n) (multivariateGaussian 0 (S n)) P) ∧
    (∀ n, P.map (fun ω (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ Z n ω j.1) =
      P.map (fun ω (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ W n ω j.1)) ∧
    (∀ n, 0 < signalProp (p n) (I₁ n)) ∧ (∀ n, signalProp (p n) (I₁ n) < 1) ∧
    Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0) ∧
    Tendsto A atTop atTop ∧
    (∀ (c : ℕ → ℝ), (∀ n, 0 ≤ c n) →
      (∀ n, P.real {ω | c n < discreteNullStat (fun i ↦ W n ω i) (thetaBoundingFun 0)} < 1 / 10) →
      ¬ Tendsto (fun n ↦ P.real {ω | (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
        discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun 0) (c n)}) atTop (𝓝 1)) := by
  intro p S I₁ A P Z W
  have hp4 : ∀ n, 4 ≤ p n := fun n ↦ by
    dsimp [p]; nlinarith [show 2 ≤ n + 2 from by omega]
  have hπ_eq : ∀ n, signalProp (p n) (I₁ n) = ((n + 2 : ℝ) ^ 2)⁻¹ := fun n ↦ by
    rw [signalProp_def, Finset.card_singleton, Nat.cast_one, one_div]; dsimp [p]; push_cast; rfl
  refine ⟨inferInstance, fun _ ↦ by simp [I₁], fun n ↦ by
      have h1 := (Finset.card_compl_add_card (I₁ n)).trans (Fintype.card_fin (p n))
      have h2 : (I₁ n).card = 1 := Finset.card_singleton 0
      have h4 := hp4 n; omega,
    fun n ↦ posSemidef_S_eq (p n), fun n i ↦ S_eq_diag (p n) i,
    fun n ↦ hasLaw_equicorrVec (I₁ n) (A n),
    fun n ↦ by
      have h0 : signalMean (∅ : Finset (Fin (p n))) 0 = 0 := by
        ext j; simp [signalMean_apply]
      have hw := hasLaw_equicorrVec (∅ : Finset (Fin (p n))) 0
      rw [h0] at hw
      change HasLaw (W n) (multivariateGaussian 0 (S_eq (p n))) P
      rw [show W n = equicorrVec (∅ : Finset (Fin (p n))) 0 from funext fun x ↦ by
        ext j; simp [W, equicorrVec]]
      exact hw,
    fun n ↦ congrArg P.map (funext fun x ↦ funext fun ⟨j, hj⟩ ↦ by
      have hnot : j ∉ I₁ n := Finset.mem_compl.mp hj
      simp [Z, W, hnot]),
    fun n ↦ by rw [hπ_eq n]; positivity,
    fun n ↦ by
      rw [hπ_eq n]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (n := 2) (by exact_mod_cast (by omega : 1 < n + 2))
        (by decide)),
    ?_, (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))), ?_⟩
  · simp_rw [hπ_eq]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  · intro c _ hb htend
    have hev : ∀ᶠ n in atTop, P.real {ω | (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
        discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun 0) (c n)} ≤ 2 / 3 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hp2 : 2 ≤ p n := by have := hp4 n; omega
      have hb' : P.real {x | c n < discreteNullStat
          (fun i ↦ equicorrVec (∅ : Finset (Fin (p n))) 0 x i) (thetaBoundingFun 0)} < 1 / 10 := by
        simpa [W, equicorrVec] using hb n
      have hc_lb := equicorr_c_lower_bound hp2 (θ := 0) le_rfl hb'
      have hdom : ∀ k ∈ discreteGrid (p n), signalProp (p n) (I₁ n) ≤ c n * thetaBoundingFun 0 k :=
        fun k _ ↦ by
          rw [thetaBoundingFun_def, Real.rpow_zero, mul_one, hπ_eq n]
          have hn3 : (3 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 3 ≤ n + 2)
          have h9 : ((n + 2 : ℝ) ^ 2)⁻¹ ≤ 1 / 9 :=
            (one_div (9 : ℝ) ▸ inv_anti₀ (by norm_num) (by nlinarith : (9 : ℝ) ≤ (n + 2 : ℝ) ^ 2))
          linarith
      have hsub : {ω | (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
          discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun 0) (c n)} ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ :=
        fun x hx hIcc ↦ by
          have hπ_pos : 0 < signalProp (p n) (I₁ n) := by rw [hπ_eq n]; positivity
          change (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
            discretePiHat (fun i ↦ equicorrVec (I₁ n) (A n) x i) (thetaBoundingFun 0) (c n) at hx
          linarith [equicorr_piHat_le_zero_of_bound (A := A n) hp2 hIcc hdom]
      have hc_meas : MeasurableSet (Set.Icc (-1 : ℝ) 1) := measurableSet_Icc
      have := measureReal_mono hsub (measure_ne_top P _)
      rw [probReal_compl_eq_one_sub hc_meas] at this
      linarith [measureReal_gaussianReal_Icc_neg_one_one]
    have hle := le_of_tendsto htend hev; norm_num at hle

/-! ### 3. Super-Sparse Failure Without Grid Reachability (`θ = 1 / 10`, `π = p^{-9 / 10}`) -/

/-- Counterexample showing literal `Theorem 2` (`thm:discrete_0.5`) fails when `θ ≤ 2 / 5`
(`θ = 1 / 10`) and grid reachability is violated (`π_n = p_n^{-9 / 10}` with `p_n = (n + 2)^{10}`):
every stated condition including `cond:theta_05` (`A_n = p_n → ∞`) holds, yet no bounding sequence
satisfying Property `(b)` at `α = 1 / 10` achieves upper-bound consistency. -/
theorem erratum_discreteHalf_super_sparse :
    let θ : ℝ := 1 / 10
    let p : ℕ → ℕ := fun n ↦ (n + 2) ^ 10
    let S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let I₁ : ∀ n, Finset (Fin (p n)) := fun n ↦ Finset.univ.filter fun j ↦ j.1 < n + 2
    let A : ℕ → ℝ := fun n ↦ (p n : ℝ)
    let P : Measure ℝ := gaussianReal 0 1
    let Z : ∀ n, ℝ → EuclideanSpace ℝ (Fin (p n)) :=
      fun n x ↦ WithLp.toLp 2 fun j ↦ (if j ∈ I₁ n then A n else 0) + x
    let W : ∀ n, ℝ → EuclideanSpace ℝ (Fin (p n)) := fun _ x ↦ WithLp.toLp 2 fun _ ↦ x
    IsProbabilityMeasure P ∧
    (∀ n, 0 < (I₁ n).card) ∧
    (∀ n, 0 < ((I₁ n)ᶜ : Finset (Fin (p n))).card) ∧
    (∀ n, (S n).PosSemidef) ∧
    (∀ n i, S n i i = 1) ∧
    (∀ n, HasLaw (Z n) (multivariateGaussian (signalMean (I₁ n) (A n)) (S n)) P) ∧
    (∀ n, HasLaw (W n) (multivariateGaussian 0 (S n)) P) ∧
    (∀ n, P.map (fun ω (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ Z n ω j.1) =
      P.map (fun ω (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ W n ω j.1)) ∧
    (∀ n, 0 < signalProp (p n) (I₁ n)) ∧ (∀ n, signalProp (p n) (I₁ n) < 1) ∧
    Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0) ∧
    Tendsto A atTop atTop ∧
    (∀ᶠ n in atTop, signalProp (p n) (I₁ n) < Real.sqrt (meanAbsCorr (S n) *
      (Real.log (p n)) ^ (θ + 1 / 2))) ∧
    Tendsto (fun n ↦ A n - stdGaussianSurvInv ((signalProp (p n) (I₁ n) ^ (1 / θ)) /
      ((meanAbsCorr (S n)) ^ (1 / (2 * θ)) *
      (Real.log (p n)) ^ ((θ + 1 / 2) / (2 * θ))))) atTop atTop ∧
    (∀ (c : ℕ → ℝ), (∀ n, 0 ≤ c n) →
      (∀ n, P.real {ω | c n < discreteNullStat (fun i ↦ W n ω i) (thetaBoundingFun θ)} < 1 / 10) →
      ¬ Tendsto (fun n ↦ P.real {ω | (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
        discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun θ) (c n)}) atTop (𝓝 1)) := by
  intro θ p S I₁ A P Z W
  have hs_lt : ∀ n, n + 2 < p n := fun n ↦ by
    have h9 : 1 < (n + 2) ^ 9 := one_lt_pow₀ (by omega : 1 < n + 2) (by decide)
    nlinarith [show p n = (n + 2) * (n + 2) ^ 9 from by dsimp [p]; ring]
  have hp_pos_all : ∀ n, 0 < p n := fun n ↦ lt_of_lt_of_le (by omega) (hs_lt n).le
  have hp2 : ∀ n, 2 ≤ p n := fun n ↦ by have := hs_lt n; omega
  have hI1_card : ∀ n, (I₁ n).card = n + 2 := fun n ↦
    (Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ by simpa [I₁] using hj)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ⟨⟨x, (Finset.mem_range.mp hx).trans (hs_lt n)⟩,
        by simpa [I₁] using hx, rfl⟩)).trans (Finset.card_range _)
  have hI0_card : ∀ n, ((I₁ n)ᶜ : Finset (Fin (p n))).card = p n - (n + 2) := fun n ↦ by
    have := (Finset.card_compl_add_card (I₁ n)).trans (Fintype.card_fin (p n))
    rw [hI1_card n] at this; omega
  have hπ_eq : ∀ n, signalProp (p n) (I₁ n) = ((n + 2 : ℝ) ^ 9)⁻¹ := fun n ↦ by
    rw [signalProp_def, hI1_card n]; dsimp [p]; push_cast
    have hx : (n + 2 : ℝ) ≠ 0 := by positivity
    rw [show (n + 2 : ℝ) ^ 10 = (n + 2 : ℝ) * (n + 2 : ℝ) ^ 9 by ring]; field_simp [hx]
  have hp_tend10 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) ^ 10) atTop atTop :=
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hp_tend : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop atTop :=
    hp_tend10.congr fun n ↦ by dsimp [p]; push_cast; rfl
  have hlog_pos : ∀ n, 0 < Real.log (p n) := fun n ↦ Real.log_pos (by exact_mod_cast hp2 n)
  have hlog_ge1 : ∀ n, 1 ≤ Real.log (p n) := fun n ↦ by
    have hp3 : (3 : ℝ) ≤ p n := by
      have h4 : (4 : ℕ) ≤ (n + 2) ^ 10 := by
        have := Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 10; norm_num at this ⊢; omega
      have h4' : 3 ≤ p n := by dsimp [p]; omega
      exact_mod_cast h4'
    exact (Real.le_log_iff_exp_le (by positivity)).mpr
      ((Real.exp_one_lt_d9.trans (by norm_num : _ < (3 : ℝ))).le.trans hp3)
  refine ⟨inferInstance, fun n ↦ by rw [hI1_card n]; omega,
    fun n ↦ by rw [hI0_card n]; have := hs_lt n; omega,
    fun n ↦ posSemidef_S_eq (p n), fun n i ↦ S_eq_diag (p n) i,
    fun n ↦ hasLaw_equicorrVec (I₁ n) (A n),
    fun n ↦ by
      have h0 : signalMean (∅ : Finset (Fin (p n))) 0 = 0 := by
        ext j; simp [signalMean_apply]
      have hw := hasLaw_equicorrVec (∅ : Finset (Fin (p n))) 0
      rw [h0] at hw
      change HasLaw (W n) (multivariateGaussian 0 (S_eq (p n))) P
      rw [show W n = equicorrVec (∅ : Finset (Fin (p n))) 0 from funext fun x ↦ by
        ext j; simp [W, equicorrVec]]
      exact hw,
    fun n ↦ congrArg P.map (funext fun x ↦ funext fun ⟨j, hj⟩ ↦ by
      have hnot : j ∉ I₁ n := Finset.mem_compl.mp hj
      simp [Z, W, hnot]),
    fun n ↦ by rw [hπ_eq n]; positivity,
    fun n ↦ by rw [hπ_eq n]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (n := 9) (by
      exact_mod_cast (by omega : 1 < n + 2)) (by decide)),
    ?_, hp_tend, ?_, ?_, ?_⟩
  · simp_rw [hπ_eq]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 9 ≠ 0)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  · filter_upwards [eventually_ge_atTop (0 : ℕ)] with n _
    rw [show S n = S_eq (p n) from rfl, meanAbsCorr_S_eq (hp_pos_all n), one_mul]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((Real.log (p n)) ^ (θ + 1 / 2)) :=
      Real.one_le_sqrt.mpr (Real.one_le_rpow (hlog_ge1 n) (by dsimp [θ]; norm_num))
    have hπ1 : signalProp (p n) (I₁ n) < 1 := by
      rw [hπ_eq n]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (n := 9) (by
        exact_mod_cast (by omega : 1 < n + 2)) (by decide))
    linarith
  · have hA_lb : ∀ᶠ (n : ℕ) in atTop,
        (n + 2 : ℝ) ^ 10 - Real.sqrt (200 * Real.log (n + 2 : ℝ)) ≤
        A n - stdGaussianSurvInv ((signalProp (p n) (I₁ n) ^ (1 / θ)) /
          ((meanAbsCorr (S n)) ^ (1 / (2 * θ)) *
          (Real.log (p n)) ^ ((θ + 1 / 2) / (2 * θ)))) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hx : (3 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 3 ≤ n + 2)
      have hx_pos : (0 : ℝ) < n + 2 := by positivity
      have harg : (signalProp (p n) (I₁ n) ^ (1 / θ)) /
          ((meanAbsCorr (S n)) ^ (1 / (2 * θ)) *
          (Real.log (p n)) ^ ((θ + 1 / 2) / (2 * θ))) =
          ((n + 2 : ℝ) ^ 90)⁻¹ / (Real.log (p n)) ^ 3 := by
        rw [show S n = S_eq (p n) from rfl, meanAbsCorr_S_eq (hp_pos_all n), Real.one_rpow,
          one_mul, hπ_eq n]
        have h10 : 1 / θ = ((10 : ℕ) : ℝ) := by dsimp [θ]; norm_num
        have h3 : (θ + 1 / 2) / (2 * θ) = ((3 : ℕ) : ℝ) := by dsimp [θ]; norm_num
        rw [h10, h3, Real.rpow_natCast, Real.rpow_natCast, inv_pow, ← pow_mul]
      have hq_mem : ((n + 2 : ℝ) ^ 90)⁻¹ / (Real.log (p n)) ^ 3 ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos (by positivity) (pow_pos (hlog_pos n) 3), ?_⟩
        exact div_lt_one (pow_pos (hlog_pos n) 3) |>.mpr ((inv_lt_one_of_one_lt₀
          (one_lt_pow₀ (n := 90) (by linarith) (by decide))).trans_le (one_le_pow₀ (hlog_ge1 n)))
      let T : ℝ := Real.sqrt (200 * Real.log (n + 2 : ℝ))
      have hsurv_le : stdGaussianSurv T ≤ ((n + 2 : ℝ) ^ 90)⁻¹ / (Real.log (p n)) ^ 3 := by
        have hT2 : T ^ 2 / 2 = 100 * Real.log (n + 2 : ℝ) := by
          dsimp [T]
          rw [Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))]; ring
        have h1 : stdGaussianSurv T ≤ (1 / 2 : ℝ) * (n + 2 : ℝ) ^ (-(100 : ℝ)) := by
          refine (stdGaussianSurv_le_half_exp (Real.sqrt_nonneg _)).trans_eq ?_
          rw [show -(T ^ 2) / 2 = -(100 * Real.log (n + 2 : ℝ)) by linarith [hT2],
            Real.rpow_def_of_pos hx_pos]; congr 2; ring
        have hlog_le : Real.log (p n) ≤ 10 * (n + 2 : ℝ) := by
          have hp_r : (p n : ℝ) = (n + 2 : ℝ) ^ 10 := by dsimp [p]; push_cast; rfl
          rw [hp_r, Real.log_pow, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hx_pos).trans (by linarith))
            (by norm_num)
        have hpow_le : (Real.log (p n)) ^ 3 ≤ 1000 * (n + 2 : ℝ) ^ 3 := by
          calc (Real.log (p n)) ^ 3 ≤ (10 * (n + 2 : ℝ)) ^ 3 :=
                pow_le_pow_left₀ (hlog_pos n).le hlog_le 3
            _ = 1000 * (n + 2 : ℝ) ^ 3 := by ring
        have hpow7 : (2000 : ℝ) ≤ (n + 2 : ℝ) ^ 7 := by
          have h3_7 : (2187 : ℝ) ≤ (n + 2 : ℝ) ^ 7 := by
            have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hx 7
            norm_num at hle ⊢; exact hle
          linarith
        have h2 : (1 / 2 : ℝ) * (n + 2 : ℝ) ^ (-(100 : ℝ)) ≤
            ((n + 2 : ℝ) ^ 90)⁻¹ / (Real.log (p n)) ^ 3 := by
          rw [show (-(100 : ℝ)) = -((100 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
            Real.rpow_natCast, le_div_iff₀ (pow_pos (hlog_pos n) 3)]
          calc (1 / 2 : ℝ) * ((n + 2 : ℝ) ^ 100)⁻¹ * (Real.log (p n)) ^ 3
              ≤ (1 / 2 : ℝ) * ((n + 2 : ℝ) ^ 100)⁻¹ * (1000 * (n + 2 : ℝ) ^ 3) := by gcongr
            _ = 500 * ((n + 2 : ℝ) ^ 3 / (n + 2 : ℝ) ^ 100) := by ring
            _ ≤ ((n + 2 : ℝ) ^ 7 / 2) * ((n + 2 : ℝ) ^ 3 / (n + 2 : ℝ) ^ 100) := by
                gcongr; linarith
            _ ≤ ((n + 2 : ℝ) ^ 7) * ((n + 2 : ℝ) ^ 3 / (n + 2 : ℝ) ^ 100) := by
                exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) one_le_two)
                  (by positivity)
            _ = ((n + 2 : ℝ) ^ 90)⁻¹ := by
                rw [show (n + 2 : ℝ) ^ 100 = (n + 2 : ℝ) ^ 10 * (n + 2 : ℝ) ^ 90 by ring]
                field_simp [hx_pos.ne']
        exact h1.trans h2
      have hinv_le : stdGaussianSurvInv (((n + 2 : ℝ) ^ 90)⁻¹ / (Real.log (p n)) ^ 3) ≤ T :=
        not_lt.mp fun hlt ↦ not_le_of_gt ((stdGaussianSurv_stdGaussianSurvInv hq_mem).symm.trans_lt
          (strictAnti_stdGaussianSurv hlt)) hsurv_le
      rw [harg]; dsimp [A, p] at hinv_le ⊢; push_cast at hinv_le ⊢; linarith
    have hlow_tend : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) ^ 10 -
        Real.sqrt (200 * Real.log (n + 2 : ℝ))) atTop atTop := by
      have hmain : ∀ᶠ (n : ℕ) in atTop, ((n + 2 : ℝ) ^ 10) / 2 ≤
          (n + 2 : ℝ) ^ 10 - Real.sqrt (200 * Real.log (n + 2 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
        have hx : (4 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 4 ≤ n + 2)
        have hsqrt : Real.sqrt (200 * Real.log (n + 2 : ℝ)) ≤ 20 * (n + 2 : ℝ) := by
          have hl : Real.log (n + 2 : ℝ) ≤ n + 2 :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          refine (Real.sqrt_le_sqrt (by nlinarith : 200 * Real.log (n + 2 : ℝ) ≤
            (20 * (n + 2 : ℝ)) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
        have hx9 : (40 : ℝ) ≤ (n + 2 : ℝ) ^ 9 := by
          have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hx 9
          norm_num at hle ⊢; linarith
        have h1 : 20 * (n + 2 : ℝ) ≤ ((n + 2 : ℝ) ^ 10) / 2 := by
          nlinarith [show (n + 2 : ℝ) ^ 10 = (n + 2 : ℝ) * (n + 2 : ℝ) ^ 9 by ring]
        linarith
      exact tendsto_atTop_mono' atTop hmain (hp_tend10.atTop_div_const zero_lt_two)
    exact tendsto_atTop_mono' atTop hA_lb hlow_tend
  · intro c _ hb htend
    have hratio : Tendsto (fun n : ℕ ↦ signalProp (p n) (I₁ n) /
        ((1 / 6 : ℝ) * thetaBoundingFun θ (Nat.floor (Real.sqrt (5 * Real.log (p n))))))
        atTop (𝓝 0) := by
      have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      have hmaj : Tendsto (fun n : ℕ ↦ 6 * (2 * Real.sqrt (2 * π) * Real.sqrt 50) ^ (1 / 10 : ℝ) *
          ((Real.log (n + 2 : ℝ)) ^ (1 / 20 : ℝ) *
            Real.exp (-((13 / 2 : ℝ) * Real.log (n + 2 : ℝ))))) atTop (𝓝 0) := by
        have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 20 : ℝ) (13 / 2 : ℝ)
          (by norm_num)).comp hlog_top
        simpa [mul_assoc] using h0.const_mul (6 * (2 * Real.sqrt (2 * π) * Real.sqrt 50) ^
          (1 / 10 : ℝ))
      refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (by rw [hπ_eq n]; positivity)
        (mul_nonneg (by norm_num) (thetaBoundingFun_pos _ _).le)) ?_ hmaj
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      let L := Real.log (n + 2 : ℝ)
      have hL1 : 1 ≤ L := by
        have hx : (3 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 3 ≤ n + 2)
        exact (Real.le_log_iff_exp_le (by positivity)).mpr
          (Real.exp_one_lt_d9.le.trans (by linarith))
      have hL_pos : 0 < L := zero_lt_one.trans_le hL1
      let M := Nat.floor (Real.sqrt (5 * Real.log (p n)))
      have hM_le : (M : ℝ) ≤ Real.sqrt (50 * L) := by
        refine (Nat.floor_le (Real.sqrt_nonneg _)).trans_eq ?_
        rw [show p n = (n + 2) ^ 10 from rfl, Nat.cast_pow, Real.log_pow,
          Nat.cast_add, Nat.cast_ofNat]
        dsimp [L]; ring_nf
      have hM_ge1 : (1 : ℝ) ≤ M := by
        have hfl := Nat.floor_mono (by
          have : (5 : ℝ) ≤ 5 * Real.log (p n) := by nlinarith [hlog_ge1 n]
          exact Real.one_le_sqrt.mpr (by linarith) : 1 ≤ Real.sqrt (5 * Real.log (p n)))
        rw [Nat.floor_one] at hfl
        exact_mod_cast hfl
      have hsurv_ge : Real.exp (-(25 : ℝ) * L) / (2 * Real.sqrt (2 * π) * Real.sqrt 50 *
          L ^ (1 / 2 : ℝ)) ≤ stdGaussianSurv M := by
        have hge := stdGaussianSurv_ge_exp_div hM_ge1
        have hM2 : (M : ℝ) ^ 2 ≤ 50 * L := by
          have := pow_le_pow_left₀ (by linarith) hM_le 2
          rwa [Real.sq_sqrt (by positivity)] at this
        have hnum : Real.exp (-(25 : ℝ) * L) ≤ Real.exp (-(M : ℝ) ^ 2 / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hden : 2 * Real.sqrt (2 * π) * (M : ℝ) ≤
            2 * Real.sqrt (2 * π) * Real.sqrt 50 * L ^ (1 / 2 : ℝ) := by
          rw [mul_assoc (2 * Real.sqrt (2 * π)) _ _, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 50)]
          exact mul_le_mul_of_nonneg_left hM_le (by positivity)
        exact (div_le_div₀ (Real.exp_pos _).le hnum (by positivity) hden).trans hge
      have hpow_ge : Real.exp (-(5 / 2 : ℝ) * L) /
          ((2 * Real.sqrt (2 * π) * Real.sqrt 50) ^ (1 / 10 : ℝ) * L ^ (1 / 20 : ℝ)) ≤
          thetaBoundingFun θ (M : ℝ) := by
        rw [thetaBoundingFun_def]
        have hr := Real.rpow_le_rpow (by positivity) hsurv_ge (by dsimp [θ]; norm_num : 0 ≤ θ)
        refine hr.trans_eq' ?_
        dsimp [θ]
        rw [Real.div_rpow (Real.exp_pos _).le (by positivity),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hL_pos.le _),
          ← Real.exp_mul, ← Real.rpow_mul hL_pos.le]
        ring_nf
      have hπ_exp : signalProp (p n) (I₁ n) = Real.exp (-(9 : ℝ) * L) := by
        rw [hπ_eq n, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
          Real.rpow_def_of_pos (by positivity)]; dsimp [L]; ring_nf
      rw [hπ_exp]
      have hden_pos : 0 < (2 * Real.sqrt (2 * π) * Real.sqrt 50) ^ (1 / 10 : ℝ) *
          L ^ (1 / 20 : ℝ) := by positivity
      calc Real.exp (-(9 : ℝ) * L) / ((1 / 6 : ℝ) * thetaBoundingFun θ (M : ℝ))
          ≤ Real.exp (-(9 : ℝ) * L) / ((1 / 6 : ℝ) * (Real.exp (-(5 / 2 : ℝ) * L) /
              ((2 * Real.sqrt (2 * π) * Real.sqrt 50) ^ (1 / 10 : ℝ) * L ^ (1 / 20 : ℝ)))) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
              (mul_le_mul_of_nonneg_left hpow_ge (by norm_num))
        _ = 6 * (2 * Real.sqrt (2 * π) * Real.sqrt 50) ^ (1 / 10 : ℝ) *
              (L ^ (1 / 20 : ℝ) * (Real.exp (-(9 : ℝ) * L) / Real.exp (-(5 / 2 : ℝ) * L))) := by
            field_simp [hden_pos.ne', (Real.exp_pos _).ne']
        _ = 6 * (2 * Real.sqrt (2 * π) * Real.sqrt 50) ^ (1 / 10 : ℝ) *
              (L ^ (1 / 20 : ℝ) * Real.exp (-((13 / 2 : ℝ) * L))) := by
            rw [← Real.exp_sub]; ring_nf
    have hev : ∀ᶠ n in atTop, P.real {ω | (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
        discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun θ) (c n)} ≤ 2 / 3 := by
      filter_upwards [hratio.eventually (gt_mem_nhds one_pos)] with n hn
      have hb' : P.real {x | c n < discreteNullStat
          (fun i ↦ equicorrVec (∅ : Finset (Fin (p n))) 0 x i) (thetaBoundingFun θ)} < 1 / 10 := by
        simpa [W, equicorrVec] using hb n
      have hc_lb := equicorr_c_lower_bound (hp2 n) (θ := θ) (by dsimp [θ]; norm_num) hb'
      have hdom : ∀ k ∈ discreteGrid (p n),
          signalProp (p n) (I₁ n) ≤ c n * thetaBoundingFun θ k := fun k hk ↦ by
        have hanti : thetaBoundingFun θ (Nat.floor (Real.sqrt (5 * Real.log (p n)))) ≤
            thetaBoundingFun θ k := antitone_thetaBoundingFun (by dsimp [θ]; norm_num)
          (by exact_mod_cast (mem_discreteGrid_iff.mp hk).2)
        have h1 : signalProp (p n) (I₁ n) ≤ (1 / 6 : ℝ) *
            thetaBoundingFun θ (Nat.floor (Real.sqrt (5 * Real.log (p n)))) :=
          (div_lt_one (mul_pos (by norm_num) (thetaBoundingFun_pos _ _))).mp hn |>.le
        exact h1.trans (mul_le_mul hc_lb.le hanti (thetaBoundingFun_pos _ _).le (by positivity))
      have hsub : {ω | (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
          discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun θ) (c n)} ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ :=
        fun x hx hIcc ↦ by
          have hπ_pos : 0 < signalProp (p n) (I₁ n) := by rw [hπ_eq n]; positivity
          change (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
            discretePiHat (fun i ↦ equicorrVec (I₁ n) (A n) x i) (thetaBoundingFun θ) (c n) at hx
          linarith [equicorr_piHat_le_zero_of_bound (A := A n) (hp2 n) hIcc hdom]
      have := measureReal_mono hsub (measure_ne_top P _)
      rw [probReal_compl_eq_one_sub measurableSet_Icc] at this
      linarith [measureReal_gaussianReal_Icc_neg_one_one]
    have hle := le_of_tendsto htend hev; norm_num at hle

end Papers.arxiv_2102_09053
