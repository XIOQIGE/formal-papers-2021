module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Feng Zhu, Cunhua Pan, Hong
   Ren, Kezhi Wang, "Statistical CSI-Based Transmission Design for Reconfigurable Intelligent
   Surface-aided Massive MIMO Systems with Hardware Impairments", arXiv:2110.06439 (v1),
   https://arxiv.org/abs/2110.06439. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06439.Defs
public import Papers.arxiv_2110_06439.Moments
public import Papers.arxiv_2110_06439.GaussianTools
public import Papers.arxiv_2110_06439.ChannelMoments
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Fourth-Order Complex Gaussian Wick Tools & RIS Phase-Noise Moments

Formalizes fourth-order phase-noise moments `E[|f_k(Θ̃)|^4]`, complex-Gaussian Wick and
quadratic product-measure expectations over i.i.d. `CN(0, 1)`, and `risMeas` Fubini/`MemLp`
infrastructure for Dai et al., `arXiv:2110.06439v1`.
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

/-! ### 1. Exact Phase-Noise Fourth Moment `E[|f_k(\tilde{\Theta})|^4]` -/

/-- Fourth-order RIS phase-noise moment `E[|f_k(\tilde{\Theta})|^4]`
(`HWI.tex`, compiled eq. (12) ``). -/
noncomputable def phaseNoiseFourthMoment (sys : SystemParams) (k : Fin sys.K)
    (θ : Fin sys.N → ℝ) : ℝ :=
  ∫ θ_hat : Fin sys.N → ℝ, ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 4
    ∂θNoiseMeas sys

/-- Definitional unfolding lemma for `phaseNoiseFourthMoment`. -/
theorem phaseNoiseFourthMoment_def (sys : SystemParams) (k : Fin sys.K) (θ : Fin sys.N → ℝ) :
    phaseNoiseFourthMoment sys k θ =
      ∫ θ_hat : Fin sys.N → ℝ, ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 4
        ∂θNoiseMeas sys := by unfold phaseNoiseFourthMoment; rfl

/-- Evaluation of any `θNoiseMeas` expectation when `k_r = 0`. -/
lemma integral_θNoiseMeas_of_kr_zero (sys : SystemParams) (hkr : sys.k_r = 0)
    (f : (Fin sys.N → ℝ) → ℝ) : (∫ θ_hat, f θ_hat ∂θNoiseMeas sys) = f 0 := by
  let μ0 : Fin sys.N → Measure ℝ := fun _ ↦ Measure.dirac 0
  have hθ : θNoiseMeas sys = Measure.pi μ0 := by
    simp [μ0, θNoiseMeas_def, hkr, uniformCentered_def]
  have hc : ∀ n, ∀ᵐ t : Fin sys.N → ℝ ∂Measure.pi μ0, t n = 0 := fun n ↦
    (measurePreserving_eval μ0 n).quasiMeasurePreserving.ae (by simp [μ0] : ∀ᵐ x ∂μ0 n, x = 0)
  have hae : f =ᵐ[θNoiseMeas sys] fun _ ↦ f 0 := by
    rw [hθ]; filter_upwards [ae_all_iff.mpr hc] with t ht; rw [show t = 0 from funext ht]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- When `k_r = 0`, `phaseNoiseFourthMoment` collapses to `phaseNoiseCoeff ^ 2`. -/
theorem phaseNoiseFourthMoment_of_kr_zero (sys : SystemParams) (hkr : sys.k_r = 0)
    (k : Fin sys.K) (θ : Fin sys.N → ℝ) :
    phaseNoiseFourthMoment sys k θ = phaseNoiseCoeff sys k θ ^ 2 := by
  rw [phaseNoiseFourthMoment_def, integral_θNoiseMeas_of_kr_zero sys hkr]
  simp [phaseNoiseCoeff_def, hkr, risAngleProj_noisyRisPhaseMatrix, risAngleProj_risPhaseMatrix]
  ring

/-! ### 2. Complex Gaussian Fourth-Order Wick Integration Tools -/

private noncomputable abbrev cgPi (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ : ι ↦ complexGaussian1D 0 1

private lemma star_mul_self_eq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma norm_exp_add_I' (x y : ℝ) : ‖Complex.exp (((x : ℂ) + y) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_add]; exact Complex.norm_exp_ofReal_mul_I _

private lemma memLp_star {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun x ↦ star (f x)) p μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma memLp_add_fun {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f g : α → E} {p : ℝ≥0∞} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun x ↦ f x + g x) p μ := hf.add hg

private lemma int_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma int_mul {α E : Type*} [MeasurableSpace α] [NormedRing E] {μ : Measure α}
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg

private lemma memLp_eval_cgPi {ι : Type*} [Fintype ι] (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ z i) p (cgPi ι) :=
  memLp_eval_pi (fun _ : ι ↦ complexGaussian1D 0 1) i (memLp_id_complexGaussian1D 0 1 p hp)

private lemma memLp_lin_cgPi {ι : Type*} [Fintype ι] (b : ι → ℂ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ ∑ n : ι, b n * z n) p (cgPi ι) :=
  memLp_finset_sum_aux Finset.univ _ fun n _ ↦ (memLp_eval_cgPi n p hp).const_mul _

private lemma complex_norm_add_sq (a w : ℂ) :
    ‖a + w‖ ^ 2 = ‖a‖ ^ 2 + ‖w‖ ^ 2 + 2 * (a * star w).re := by
  have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [hns, star_add, add_mul, mul_add, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

private lemma re_mul_re_eq (u v : ℂ) :
    u.re * v.re = (1 / 2 : ℝ) * ((u * v).re + (u * star v).re) := by
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma integral_add3 {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f₁ f₂ f₃ : α → E} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ x, f₁ x + f₂ x + f₃ x ∂μ) = (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + ∫ x, f₃ x ∂μ := by
  rw [integral_add (int_add h₁ h₂) h₃, integral_add h₁ h₂]

private lemma sum_mul_sum_eq {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Semiring R]
    (f : ι₁ → R) (g : ι₂ → R) : (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

private lemma integral_sum2 {α ι₁ ι₂ E : Type*} [MeasurableSpace α] [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (f : ι₁ → ι₂ → α → E)
    (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ x, ∑ i, ∑ j, f i j x ∂μ) = ∑ i, ∑ j, ∫ x, f i j x ∂μ := by
  rw [integral_finset_sum_integrable Finset.univ _ fun i _ ↦
    integrable_finset_sum_aux Finset.univ _ fun j _ ↦ hf i j]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_finset_sum_integrable Finset.univ _ fun j _ ↦ hf i j

/-- Continuity of finite sums of continuous functions. -/
lemma continuous_finset_sum_aux {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cg_pow_val (k₁ k₂ : ℕ) (hk1 : k₁ ≤ 2) (hk2 : k₂ ≤ 2) :
    (∫ w : ℂ, star w ^ k₁ * w ^ k₂ ∂complexGaussian1D 0 1) =
      if k₁ = k₂ then if k₁ = 0 then 1 else if k₁ = 1 then 1 else 2 else 0 := by
  have hk : ∀ k ≤ 2, k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk k₁ hk1 with rfl | rfl | rfl <;> rcases hk k₂ hk2 with rfl | rfl | rfl <;>
    simp only [pow_zero, pow_one, mul_one, one_mul, ↓reduceIte, Nat.zero_ne_add_one,
      Nat.add_one_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat,
      OfNat.ofNat_ne_one]
  · simp
  · exact integral_id_complexGaussian1D 0 1
  · exact integral_sq_complexGaussian1D_zero zero_le_one
  · exact integral_star_complexGaussian1D_zero 1
  · simp_rw [star_mul_self_eq]; rw [integral_complex_ofReal,
      integral_norm_sq_complexGaussian1D zero_le_one]; norm_num
  · rw [show (fun w : ℂ ↦ star w * w ^ 2) = fun w ↦ (‖w‖ ^ 2 : ℂ) * w from funext fun w ↦ by
      rw [sq, ← mul_assoc, star_mul_self_eq, Complex.ofReal_pow]]
    exact integral_norm_sq_mul_complexGaussian1D_zero zero_le_one
  · rw [show (fun w : ℂ ↦ star w ^ 2) = fun w ↦ starRingEnd ℂ (w ^ 2) from funext fun _ ↦ by
      simp [sq], integral_conj, integral_sq_complexGaussian1D_zero zero_le_one, map_zero]
  · rw [show (fun w : ℂ ↦ star w ^ 2 * w) = fun w ↦ starRingEnd ℂ ((‖w‖ ^ 2 : ℂ) * w) from
      funext fun w ↦ by rw [sq, mul_assoc, star_mul_self_eq, Complex.ofReal_pow]; simp [mul_comm],
      integral_conj, integral_norm_sq_mul_complexGaussian1D_zero zero_le_one, map_zero]
  · rw [show (fun w : ℂ ↦ star w ^ 2 * w ^ 2) = fun w ↦ ((‖w‖ ^ 4 : ℝ) : ℂ) from
      funext fun w ↦ by rw [show star w ^ 2 * w ^ 2 = (star w * w) ^ 2 by ring,
        star_mul_self_eq, ← Complex.ofReal_pow]; congr 1; ring,
      integral_complex_ofReal, integral_norm_pow_four_complexGaussian1D_zero zero_le_one]
    norm_num

private lemma prod_cg_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    (∏ i : ι, let k := (if i = a then (1 : ℕ) else 0) + (if i = b then 1 else 0)
      if k = 0 then (1 : ℂ) else if k = 1 then 1 else 2) = if a = b then 2 else 1 := by
  by_cases h : a = b
  · subst h; rw [Finset.prod_eq_single a (fun _ _ hi ↦ by simp [hi]) (by simp)]; simp
  · rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h), ← Finset.mul_prod_erase Finset.univ _
        (Finset.mem_univ a), Finset.prod_eq_single b (fun _ hi h3 ↦ by simp [(Finset.mem_erase.mp
          hi).1, h3]) (fun hc ↦ absurd (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩) hc)]
    simp [h, Ne.symm h]

/-- Four-factor complex Gaussian expectation `E[z_{n₁}^* z_{n₂} z_{n₃}^* z_{n₄}]` over i.i.d.
`CN(0, 1)`. -/
lemma integral_four_complexGaussianPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n₁ n₂ n₃ n₄ : ι) :
    (∫ z : ι → ℂ, star (z n₁) * z n₂ * star (z n₃) * z n₄
      ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) =
    (if n₁ = n₂ ∧ n₃ = n₄ then (1 : ℂ) else 0) +
      (if n₁ = n₄ ∧ n₃ = n₂ then (1 : ℂ) else 0) := by
  let k₁ : ι → ℕ := fun i ↦ (if i = n₁ then 1 else 0) + (if i = n₃ then 1 else 0)
  let k₂ : ι → ℕ := fun i ↦ (if i = n₂ then 1 else 0) + (if i = n₄ then 1 else 0)
  have hpow : ∀ (x : ι → ℂ) (a b i : ι), x i ^ ((if i = a then 1 else 0) +
      (if i = b then 1 else 0)) = (if i = a then x a else 1) * (if i = b then x b else 1) := by
    intro x a b i; by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [sq]
  rw [show (fun z : ι → ℂ ↦ star (z n₁) * z n₂ * star (z n₃) * z n₄) = fun z : ι → ℂ ↦
      ∏ i : ι, (star (z i) ^ k₁ i * z i ^ k₂ i) from funext fun z ↦ by
      simp_rw [k₁, k₂, hpow (fun i ↦ star (z i)) n₁ n₃, hpow z n₂ n₄, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true]; ring,
    integral_fintype_prod_eq_prod (f := fun i w ↦ star w ^ k₁ i * w ^ k₂ i)]
  let f : ι → ℂ := fun i ↦
    if k₁ i = k₂ i then if k₁ i = 0 then 1 else if k₁ i = 1 then 1 else 2 else 0
  simp_rw [show ∀ i, (∫ w : ℂ, star w ^ k₁ i * w ^ k₂ i ∂complexGaussian1D 0 1) = f i from
    fun i ↦ cg_pow_val (k₁ i) (k₂ i) (by dsimp [k₁]; split_ifs <;> omega)
      (by dsimp [k₂]; split_ifs <;> omega)]
  have hz : ∀ i, k₁ i ≠ k₂ i → ∏ j : ι, f j = 0 := fun i hne ↦
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hne])
  by_cases h12 : n₁ = n₂ <;> [subst h12; skip]
  · by_cases h34 : n₃ = n₄
    · subst h34; simp only [f, k₁, k₂, ↓reduceIte]; rw [prod_cg_of_eq]
      by_cases h13 : n₁ = n₃ <;> simp [h13, Ne.symm]; norm_num
    · rw [hz n₃ (by dsimp [k₁, k₂]; split_ifs <;> simp_all)]
      by_cases h14 : n₁ = n₄ <;> simp [h14, h34]
  · by_cases h14 : n₁ = n₄ <;> [subst h14; skip]
    · by_cases h32 : n₃ = n₂
      · subst h32; have hk : ∀ i, k₁ i = k₂ i := fun i ↦ by dsimp [k₁, k₂]; omega
        simp only [f, hk, ↓reduceIte]; rw [show (∏ i : ι, if k₂ i = 0 then (1 : ℂ) else
          if k₂ i = 1 then 1 else 2) = if n₃ = n₁ then 2 else 1 from prod_cg_of_eq n₃ n₁]
        simp [h12, Ne.symm h12]
      · rw [hz n₃ (by dsimp [k₁, k₂]; split_ifs <;> simp_all)]; simp [h12, h32]
    · rw [hz n₁ (by dsimp [k₁, k₂]; split_ifs <;> simp_all)]; simp [h12, h14]

/-- Fourth-order Wick contraction for four linear forms in i.i.d. `CN(0, 1)`. -/
lemma integral_wick_four_sum_complexGaussianPi {ι : Type*} [Fintype ι] (a b c d : ι → ℂ) :
    (∫ z : ι → ℂ, star (∑ n : ι, a n * z n) * (∑ n : ι, b n * z n) *
        star (∑ n : ι, c n * z n) * (∑ n : ι, d n * z n)
      ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) =
    (∑ n : ι, star (a n) * b n) * (∑ n : ι, star (c n) * d n) +
    (∑ n : ι, star (a n) * d n) * (∑ n : ι, star (c n) * b n) := by
  classical
  have hexp2 : ∀ (x y z : ι → ℂ), star (∑ n, x n * z n) * (∑ n, y n * z n) =
      ∑ n₁, ∑ n₂, (star (x n₁) * y n₂) * (star (z n₁) * z n₂) := fun x y z ↦ by
    simp only [star_sum, star_mul, sum_mul_sum_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp : ∀ z : ι → ℂ, star (∑ n, a n * z n) * (∑ n, b n * z n) *
      star (∑ n, c n * z n) * (∑ n, d n * z n) =
      ∑ n₁, ∑ n₂, ∑ n₃, ∑ n₄, (star (a n₁) * b n₂ * star (c n₃) * d n₄) *
        (star (z n₁) * z n₂ * star (z n₃) * z n₄) := fun z ↦ by
    rw [mul_assoc (_ * _), hexp2 a b z, hexp2 c d z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ n₁ n₂ n₃ n₄, Integrable (fun z : ι → ℂ ↦ (star (a n₁) * b n₂ * star (c n₃) *
      d n₄) * (star (z n₁) * z n₂ * star (z n₃) * z n₄)) (cgPi ι) := fun n₁ n₂ n₃ n₄ ↦ by
    let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
    let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
    have hm : ∀ i j, MemLp (fun z : ι → ℂ ↦ star (z i) * z j) 2 (cgPi ι) := fun i j ↦
      (memLp_star (memLp_eval_cgPi i 4 (by simp))).mul (memLp_eval_cgPi j 4 (by simp))
    exact ((int_mul (hm n₁ n₂) (hm n₃ n₄)).const_mul
      (star (a n₁) * b n₂ * star (c n₃) * d n₄)).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)
  simp_rw [hexp]; rw [integral_sum2 _ fun _ _ ↦ integrable_finset_sum_aux _ _ fun _ _ ↦
    integrable_finset_sum_aux _ _ fun _ _ ↦ hint _ _ _ _]
  simp_rw [integral_sum2 _ (hint _ _), integral_const_mul, integral_four_complexGaussianPi,
    mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.sum_eq_single n₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
    rw [Finset.sum_eq_single n₃ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp; ring
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
    rw [Finset.sum_eq_single n₃ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp),
      Finset.sum_eq_single n₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp; ring

/-- Unitary coordinate scaling `z ↦ (u z_i)_i` (`‖u‖ = 1`) preserves i.i.d. `CN(0, 1)`. -/
lemma measurePreserving_smul_complexGaussianPi {ι : Type*} [Fintype ι] {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ι → ℂ ↦ fun i ↦ u * z i)
      (Measure.pi fun _ : ι ↦ complexGaussian1D 0 1)
      (Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) := by
  refine measurePreserving_pi _ _ fun _ ↦ ⟨(continuous_const.mul continuous_id).measurable, ?_⟩
  rw [map_const_mul_complexGaussian1D u 0 zero_le_one, mul_zero, hu, one_pow, mul_one]

/-- Measurable functions negated by unitary scaling `z ↦ (u z_i)_i` (`‖u‖ = 1`) integrate
to zero under i.i.d. `CN(0, 1)`. -/
lemma integral_eq_zero_of_smul_neg_complexGaussianPi {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ} (hu : ‖u‖ = 1) (f : (ι → ℂ) → E)
    (hf_meas : AEStronglyMeasurable f (Measure.pi fun _ : ι ↦ complexGaussian1D 0 1))
    (hf : ∀ z, f (fun i ↦ u * z i) = - f z) :
    (∫ z : ι → ℂ, f z ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) = 0 := by
  have h1 := integral_measurePreserving (measurePreserving_smul_complexGaussianPi (ι := ι) hu)
    (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).measurable f hf_meas
  simp_rw [hf, integral_neg] at h1
  exact (smul_eq_zero.mp (by rw [two_smul ℝ]; exact add_eq_zero_iff_eq_neg.mpr h1.symm :
    (2 : ℝ) • ∫ z, f z ∂cgPi ι = 0)).resolve_left two_ne_zero

/-- Cross second-order Wick product `E[‖∑_n a_n z_n‖^2 ‖∑_n b_n z_n‖^2]` over `CN(0, 1)`. -/
lemma integral_norm_sq_mul_sum_complexGaussianPi {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    (∫ z : ι → ℂ, ‖∑ n : ι, a n * z n‖ ^ 2 * ‖∑ n : ι, b n * z n‖ ^ 2
      ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) =
      (∑ n : ι, ‖a n‖ ^ 2) * (∑ n : ι, ‖b n‖ ^ 2) + ‖∑ n : ι, star (a n) * b n‖ ^ 2 := by
  have h := congrArg Complex.re (integral_wick_four_sum_complexGaussianPi a a b b)
  simp_rw [show ∀ z : ι → ℂ, star (∑ n, a n * z n) * (∑ n, a n * z n) *
    star (∑ n, b n * z n) * (∑ n, b n * z n) = ((‖∑ n, a n * z n‖ ^ 2 *
    ‖∑ n, b n * z n‖ ^ 2 : ℝ) : ℂ) from fun _ ↦ by
      rw [mul_assoc, star_mul_self_eq, star_mul_self_eq, Complex.ofReal_mul]] at h
  have hnorm : ∀ c : ι → ℂ, (∑ n, star (c n) * c n) = ((∑ n, ‖c n‖ ^ 2 : ℝ) : ℂ) := fun c ↦ by
    simp only [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun n _ ↦ star_mul_self_eq (c n)
  have hconj : (∑ n, star (b n) * a n) = star (∑ n, star (a n) * b n) := by
    rw [star_sum]; exact Finset.sum_congr rfl fun n _ ↦ by simp [mul_comm]
  rw [integral_complex_ofReal, Complex.ofReal_re] at h
  rw [h, hnorm a, hnorm b, hconj, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re,
    mul_comm _ (star _), star_mul_self_eq, Complex.ofReal_re]

/-- Conjugate-linear inner expectation `E[(∑_n a_n z_n^*)(∑_n b_n z_n)] = ∑_n a_n b_n`. -/
lemma integral_sum_star_mul_sum_complexGaussianPi {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    (∫ z : ι → ℂ, (∑ n : ι, a n * star (z n)) * (∑ n : ι, b n * z n)
      ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) = ∑ n : ι, a n * b n := by
  classical
  let μ0 := fun _ : ι ↦ complexGaussian1D 0 1
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  simp_rw [show ∀ z : ι → ℂ, (∑ n, a n * star (z n)) * (∑ n, b n * z n) =
      ∑ n₁, ∑ n₂, (a n₁ * b n₂) * (star (z n₁) * z n₂) from fun _ ↦ by
    rw [sum_mul_sum_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [integral_sum2 _ fun n₁ n₂ ↦ (int_mul (memLp_star (memLp_eval_cgPi n₁ 2 (by simp)))
    (memLp_eval_cgPi n₂ 2 (by simp))).const_mul _]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [Finset.sum_eq_single n₁ _ (fun h ↦ absurd (Finset.mem_univ n₁) h)]
  · rw [integral_const_mul, integral_eval_pi μ0 n₁ (fun w : ℂ ↦ star w * w) (by fun_prop)]
    simp_rw [star_mul_self_eq]; rw [integral_complex_ofReal,
      integral_norm_sq_complexGaussian1D zero_le_one]; norm_num
  · intro n₂ _ hne; rw [integral_const_mul, integral_eval_pair_pi μ0 hne.symm
      (fun p : ℂ × ℂ ↦ star p.1 * p.2) (by fun_prop), integral_prod_mul (f := star)
      (g := fun w : ℂ ↦ w), integral_star_complexGaussian1D_zero 1, zero_mul, mul_zero]

/-- Real-part cross expectation
`E[\mathrm{Re}(∑_n a_n z_n^*) \mathrm{Re}(∑_n b_n z_n^*)]` over `CN(0, 1)`. -/
lemma integral_re_mul_star_pair_pi {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    (∫ z : ι → ℂ, (∑ n : ι, a n * star (z n)).re * (∑ n : ι, b n * star (z n)).re
      ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) =
      (1 / 2 : ℝ) * (∑ n : ι, a n * star (b n)).re := by
  let μ := cgPi ι; let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have hmem : ∀ c : ι → ℂ, MemLp (fun z : ι → ℂ ↦ ∑ n, c n * star (z n)) 2 μ := fun c ↦
    memLp_finset_sum_aux Finset.univ _ fun n _ ↦
      (memLp_star (memLp_eval_cgPi n 2 (by simp))).const_mul _
  have hi1 : Integrable (fun z ↦ ((∑ n, a n * star (z n)) * (∑ n, b n * star (z n))).re) μ :=
    (int_mul (hmem a) (hmem b)).re
  have hi2c : Integrable (fun z ↦ (∑ n, a n * star (z n)) * star (∑ n, b n * star (z n))) μ :=
    int_mul (hmem a) (memLp_star (hmem b))
  have hi2 : Integrable (fun z ↦
      ((∑ n, a n * star (z n)) * star (∑ n, b n * star (z n))).re) μ := hi2c.re
  have hzero : (∫ z, ((∑ n, a n * star (z n)) * (∑ n, b n * star (z n))).re ∂μ) = 0 := by
    refine integral_eq_zero_of_smul_neg_complexGaussianPi (u := Complex.I) Complex.norm_I _
      hi1.aestronglyMeasurable fun z ↦ ?_
    have hUV : ∀ c : ι → ℂ, (∑ n, c n * star (Complex.I * z n)) =
        -Complex.I * ∑ n, c n * star (z n) := fun c ↦ by
      simp only [star_mul, Complex.star_def, Complex.conj_I, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only; rw [hUV a, hUV b, show (-Complex.I * ∑ n, a n * star (z n)) *
      (-Complex.I * ∑ n, b n * star (z n)) = (Complex.I * Complex.I) *
        ((∑ n, a n * star (z n)) * (∑ n, b n * star (z n))) by ring, Complex.I_mul_I]; simp
  have hinner : (∫ z, ((∑ n, a n * star (z n)) * star (∑ n, b n * star (z n))).re ∂μ) =
      (∑ n, a n * star (b n)).re := by
    have hre := integral_re hi2c; simp only [RCLike.re_to_complex] at hre; rw [hre]
    simp_rw [show ∀ z : ι → ℂ, (∑ n, a n * star (z n)) * star (∑ n, b n * star (z n)) =
      (∑ n, a n * star (z n)) * (∑ n, star (b n) * z n) from fun _ ↦ by
        simp only [star_sum, star_mul, star_star]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)]
    rw [integral_sum_star_mul_sum_complexGaussianPi]
  simp_rw [re_mul_re_eq]
  rw [integral_const_mul, integral_add hi1 hi2, hzero, zero_add, hinner]

/-- Shifted cross fourth moment `E[‖c₁ + ∑_n u₁_n z_n‖^2 ‖c₂ + ∑_n u₂_n z_n‖^2]` over
`CN(0, 1)`. -/
lemma integral_norm_sq_add_mul_norm_sq_add_pi {ι : Type*} [Fintype ι]
    (c₁ c₂ : ℂ) (u₁ u₂ : ι → ℂ) :
    (∫ z : ι → ℂ, ‖c₁ + ∑ n : ι, u₁ n * z n‖ ^ 2 * ‖c₂ + ∑ n : ι, u₂ n * z n‖ ^ 2
      ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) =
    ‖star c₁ * c₂ + ∑ n : ι, star (u₁ n) * u₂ n‖ ^ 2 +
      ‖c₁‖ ^ 2 * (∑ n : ι, ‖u₂ n‖ ^ 2) + ‖c₂‖ ^ 2 * (∑ n : ι, ‖u₁ n‖ ^ 2) +
      (∑ n : ι, ‖u₁ n‖ ^ 2) * (∑ n : ι, ‖u₂ n‖ ^ 2) := by
  let μ := cgPi ι; let W₁ := fun z : ι → ℂ ↦ ∑ n, u₁ n * z n
  let W₂ := fun z : ι → ℂ ↦ ∑ n, u₂ n * z n
  have hW₁ := memLp_lin_cgPi u₁ 4 (by simp); have hW₂ := memLp_lin_cgPi u₂ 4 (by simp)
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have hre : ∀ (c : ℂ) (W : (ι → ℂ) → ℂ), MemLp W 4 μ →
      MemLp (fun z ↦ (c * star (W z)).re) 2 μ := fun c W hW ↦
    (Complex.reCLM.comp_memLp' ((memLp_star hW).const_mul c)).mono_exponent (by norm_num)
  have hi_re : Integrable (fun z ↦ 4 * (c₁ * star (W₁ z)).re * (c₂ * star (W₂ z)).re) μ :=
    ((int_mul (hre c₁ W₁ hW₁) (hre c₂ W₂ hW₂)).const_mul 4).congr
      (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hi_odd : Integrable (fun z ↦ 2 * (‖c₁‖ ^ 2 + ‖W₁ z‖ ^ 2) * (c₂ * star (W₂ z)).re +
      2 * (‖c₂‖ ^ 2 + ‖W₂ z‖ ^ 2) * (c₁ * star (W₁ z)).re) μ :=
    int_add ((int_mul (memLp_add_fun (memLp_const (‖c₁‖ ^ 2)) (memLp_norm_sq_two_of_four hW₁))
        ((hre c₂ W₂ hW₂).const_mul 2)).congr (ae_of_all _ fun _ ↦ by dsimp; ring))
      ((int_mul (memLp_add_fun (memLp_const (‖c₂‖ ^ 2)) (memLp_norm_sq_two_of_four hW₂))
        ((hre c₁ W₁ hW₁).const_mul 2)).congr (ae_of_all _ fun _ ↦ by dsimp; ring))
  have hodd0 : (∫ z, 2 * (‖c₁‖ ^ 2 + ‖W₁ z‖ ^ 2) * (c₂ * star (W₂ z)).re +
      2 * (‖c₂‖ ^ 2 + ‖W₂ z‖ ^ 2) * (c₁ * star (W₁ z)).re ∂μ) = 0 :=
    integral_eq_zero_of_smul_neg_complexGaussianPi (u := -1) (by simp) _
      hi_odd.aestronglyMeasurable fun z ↦ by
        have hw : ∀ u : ι → ℂ, (∑ n, u n * ((-1 : ℂ) * z n)) = -∑ n, u n * z n := fun u ↦ by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        dsimp only [W₁, W₂]; rw [hw u₁, hw u₂]; simp [Complex.neg_re]; ring
  have hcross : (∫ z, 4 * (c₁ * star (W₁ z)).re * (c₂ * star (W₂ z)).re ∂μ) =
      2 * (star c₁ * c₂ * star (∑ n, star (u₁ n) * u₂ n)).re := by
    have hc : ∀ (c : ℂ) (u z : ι → ℂ), c * star (∑ n, u n * z n) =
        ∑ n, (c * star (u n)) * star (z n) := fun c u z ↦ by
      simp only [star_sum, star_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [μ, W₁, W₂]; simp_rw [mul_assoc, hc c₁ u₁, hc c₂ u₂, integral_const_mul,
      integral_re_mul_star_pair_pi]
    have hs : (∑ n, (c₁ * star (u₁ n)) * star (c₂ * star (u₂ n))).re =
        (star c₁ * c₂ * star (∑ n, star (u₁ n) * u₂ n)).re := by
      rw [← Complex.conj_re (star c₁ * c₂ * star _), ← Complex.star_def]; congr 1
      simp only [star_mul, star_star, star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  have hi_w1 := integrable_norm_sq_of_four hW₁; have hi_w2 := integrable_norm_sq_of_four hW₂
  have hi3 := int_add (int_add (integrable_const (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2))
    (hi_w2.const_mul (‖c₁‖ ^ 2))) (hi_w1.const_mul (‖c₂‖ ^ 2))
  have hi4 := int_add hi3 (integrable_norm_sq_mul_of_four hW₁ hW₂)
  change (∫ z, ‖c₁ + W₁ z‖ ^ 2 * ‖c₂ + W₂ z‖ ^ 2 ∂μ) = _
  simp_rw [show ∀ z, ‖c₁ + W₁ z‖ ^ 2 * ‖c₂ + W₂ z‖ ^ 2 = (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 +
      ‖c₁‖ ^ 2 * ‖W₂ z‖ ^ 2 + ‖c₂‖ ^ 2 * ‖W₁ z‖ ^ 2 + ‖W₁ z‖ ^ 2 * ‖W₂ z‖ ^ 2 +
      4 * (c₁ * star (W₁ z)).re * (c₂ * star (W₂ z)).re) +
      (2 * (‖c₁‖ ^ 2 + ‖W₁ z‖ ^ 2) * (c₂ * star (W₂ z)).re +
        2 * (‖c₂‖ ^ 2 + ‖W₂ z‖ ^ 2) * (c₁ * star (W₁ z)).re) from fun z ↦ by
    rw [complex_norm_add_sq c₁ (W₁ z), complex_norm_add_sq c₂ (W₂ z)]; ring]
  rw [integral_add (int_add hi4 hi_re) hi_odd, hodd0, add_zero, integral_add hi4 hi_re,
    integral_add hi3 (integrable_norm_sq_mul_of_four hW₁ hW₂),
    integral_add3 (integrable_const _) (hi_w2.const_mul _) (hi_w1.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_norm_sq_mul_sum_complexGaussianPi, hcross,
    integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one) u₁,
    integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one) u₂,
    complex_norm_add_sq (star c₁ * c₂) (∑ n, star (u₁ n) * u₂ n)]
  simp only [norm_mul, norm_star, mul_pow, one_mul]; ring

/-- Shifted fourth moment `E[‖c + ∑_n b_n z_n‖^4]` over i.i.d. `CN(0, 1)`. -/
lemma integral_norm_pow_four_const_add_sum_mul_complexGaussianPi {ι : Type*} [Fintype ι]
    (c : ℂ) (b : ι → ℂ) :
    (∫ z : ι → ℂ, ‖c + ∑ n : ι, b n * z n‖ ^ 4
      ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) =
      ‖c‖ ^ 4 + 4 * ‖c‖ ^ 2 * (∑ n : ι, ‖b n‖ ^ 2) + 2 * (∑ n : ι, ‖b n‖ ^ 2) ^ 2 := by
  simp_rw [show ∀ z : ι → ℂ, ‖c + ∑ n, b n * z n‖ ^ 4 =
    ‖c + ∑ n, b n * z n‖ ^ 2 * ‖c + ∑ n, b n * z n‖ ^ 2 from fun _ ↦ by ring,
    integral_norm_sq_add_mul_norm_sq_add_pi c c b b]
  have hsum : star c * c + ∑ n, star (b n) * b n = ((‖c‖ ^ 2 + ∑ n, ‖b n‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_mul_self_eq, Complex.ofReal_add, Complex.ofReal_sum]
    exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ star_mul_self_eq (b n))
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]; ring

/-- Second moment of squared `\ell_2` norm `E[(∑_i ‖v_i + \sqrt{s} z_i‖^2)^2]` over `CN(0, 1)`. -/
lemma integral_sum_norm_sq_sq_add_smul_pi {ι : Type*} [Fintype ι] (v : ι → ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ z : ι → ℂ, (∑ i : ι, ‖v i + (Real.sqrt s : ℂ) * z i‖ ^ 2) ^ 2
      ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) =
      (∑ i : ι, ‖v i‖ ^ 2) ^ 2 + 2 * ((Fintype.card ι : ℝ) + 1) * s * (∑ i : ι, ‖v i‖ ^ 2) +
        ((Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ)) * s ^ 2 := by
  classical
  let μ0 := fun _ : ι ↦ complexGaussian1D 0 1
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have hmem : ∀ i : ι, MemLp (fun z : ι → ℂ ↦ ‖v i + (Real.sqrt s : ℂ) * z i‖ ^ 2) 2
      (Measure.pi μ0) := fun i ↦
    memLp_norm_sq_two_of_four ((memLp_const _).add ((memLp_eval_cgPi i 4 (by simp)).const_mul _))
  simp_rw [show ∀ z : ι → ℂ, (∑ i, ‖v i + (Real.sqrt s : ℂ) * z i‖ ^ 2) ^ 2 =
      ∑ i, ∑ j, ‖v i + (Real.sqrt s : ℂ) * z i‖ ^ 2 * ‖v j + (Real.sqrt s : ℂ) * z j‖ ^ 2 from
    fun _ ↦ by rw [sq, sum_mul_sum_eq]]
  rw [integral_sum2 _ fun i j ↦ int_mul (hmem i) (hmem j)]
  have hpair : ∀ i j : ι, (∫ z : ι → ℂ, ‖v i + (Real.sqrt s : ℂ) * z i‖ ^ 2 *
      ‖v j + (Real.sqrt s : ℂ) * z j‖ ^ 2 ∂Measure.pi μ0) =
      (‖v i‖ ^ 2 + s) * (‖v j‖ ^ 2 + s) + (if i = j then 2 * s * ‖v i‖ ^ 2 + s ^ 2 else 0) := by
    intro i j; by_cases hij : i = j
    · subst hij; simp_rw [show ∀ z : ι → ℂ, ‖v i + (Real.sqrt s : ℂ) * z i‖ ^ 2 *
        ‖v i + (Real.sqrt s : ℂ) * z i‖ ^ 2 = ‖v i + (Real.sqrt s : ℂ) * z i‖ ^ 4 from
        fun _ ↦ by ring]
      rw [integral_eval_pi μ0 i (fun w : ℂ ↦ ‖v i + (Real.sqrt s : ℂ) * w‖ ^ 4) (by fun_prop),
        integral_norm_pow_four_const_add_ofReal_mul_complexGaussian1D, Real.sq_sqrt hs,
        show Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 from by ring, Real.sq_sqrt hs]; simp; ring
    · rw [integral_eval_pair_pi μ0 hij (fun p : ℂ × ℂ ↦ ‖v i + (Real.sqrt s : ℂ) * p.1‖ ^ 2 *
          ‖v j + (Real.sqrt s : ℂ) * p.2‖ ^ 2) (by fun_prop),
        integral_prod_mul (f := fun w : ℂ ↦ ‖v i + (Real.sqrt s : ℂ) * w‖ ^ 2)
          (g := fun w : ℂ ↦ ‖v j + (Real.sqrt s : ℂ) * w‖ ^ 2),
        integral_norm_sq_const_add_mul_complexGaussian1D _ _ zero_le_one,
        integral_norm_sq_const_add_mul_complexGaussian1D _ _ zero_le_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs, one_mul]; simp [hij]
  simp_rw [hpair, Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; ring

/-- Mixed quadratic-norm expectation `E[‖c_0 + ∑_n b_n z_n‖^2 ∑_m ‖u_m + z_m‖^2]`. -/
lemma integral_norm_sq_const_add_sum_mul_sum_norm_sq_pi {ι : Type*} [Fintype ι]
    (c₀ : ℂ) (b u : ι → ℂ) :
    (∫ z : ι → ℂ, ‖c₀ + ∑ n : ι, b n * z n‖ ^ 2 * (∑ m : ι, ‖u m + z m‖ ^ 2)
      ∂Measure.pi fun _ : ι ↦ complexGaussian1D 0 1) =
    (‖c₀‖ ^ 2 + ∑ n : ι, ‖b n‖ ^ 2) * (∑ m : ι, ‖u m‖ ^ 2 + (Fintype.card ι : ℝ)) +
      2 * (c₀ * star (∑ m : ι, b m * u m)).re + ∑ m : ι, ‖b m‖ ^ 2 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum_integrable Finset.univ _ fun m _ ↦ integrable_norm_sq_mul_of_four
    (memLp_add_fun (memLp_const c₀) (memLp_lin_cgPi b 4 (by simp)))
    (memLp_add_fun (memLp_const (u m)) (memLp_eval_cgPi m 4 (by simp)))]
  have hm : ∀ m : ι, (∫ z : ι → ℂ, ‖c₀ + ∑ n, b n * z n‖ ^ 2 * ‖u m + z m‖ ^ 2 ∂cgPi ι) =
      ‖c₀‖ ^ 2 * ‖u m‖ ^ 2 + ‖b m‖ ^ 2 + 2 * (c₀ * star (b m * u m)).re + ‖c₀‖ ^ 2 +
        ‖u m‖ ^ 2 * ∑ n, ‖b n‖ ^ 2 + ∑ n, ‖b n‖ ^ 2 := fun m ↦ by
    let e : ι → ℂ := fun n ↦ if n = m then 1 else 0
    simp_rw [show ∀ z : ι → ℂ, u m + z m = u m + ∑ n, e n * z n from fun _ ↦ by simp [e]]
    rw [integral_norm_sq_add_mul_norm_sq_add_pi c₀ (u m) b e]
    have hre : ((star c₀ * u m) * b m).re = (c₀ * star (b m * u m)).re := by
      rw [← Complex.conj_re, ← Complex.star_def]; congr 1; simp only [star_mul, star_star]; ring
    rw [show (∑ n, star (b n) * e n) = star (b m) by simp [e],
      show (∑ n, ‖e n‖ ^ 2) = 1 by simp [e, apply_ite (fun x : ℂ ↦ ‖x‖ ^ 2)],
      complex_norm_add_sq, star_star, hre]; simp [mul_pow]
  simp_rw [hm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.re_sum,
    ← Finset.mul_sum, ← star_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### 3. `RisSpace` Fubini, `MemLp` & Phase-Projection Integrability Helpers -/

/-- `MemLp` of `H̃_{m,n}` on `risMeas sys`. -/
lemma memLp_risH (sys : SystemParams) (m : Fin sys.M) (n : Fin sys.N) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun q : RisSpace sys ↦ q.2.1 m n) p (risMeas sys) :=
  risMeas_def sys ▸ risBsNlosMeas_def sys ▸ memLp_comp_measurePreserving
    (measurePreserving_fst.comp measurePreserving_snd) (memLp_pi_pi_entry m n p hp)

/-- `MemLp` of `h̃_{k,n}` on `risMeas sys`. -/
lemma memLp_rish (sys : SystemParams) (k : Fin sys.K) (n : Fin sys.N) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun q : RisSpace sys ↦ q.2.2 k n) p (risMeas sys) :=
  risMeas_def sys ▸ userRisNlosMeas_def sys ▸ memLp_comp_measurePreserving
    (measurePreserving_snd.comp measurePreserving_snd) (memLp_pi_pi_entry k n p hp)

/-- Bounded `MemLp` (`⊤`) of `e^{j(\theta_n + \hat{\theta}_n)}` on `risMeas sys`. -/
lemma memLp_risExp (sys : SystemParams) (θ : Fin sys.N → ℝ) (n : Fin sys.N) :
    MemLp (fun q : RisSpace sys ↦ Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I)) ⊤
      (risMeas sys) :=
  memLp_top_of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

/-- `MemLp` of `H̃_{m,n}` on the inner `(risBsNlosMeas sys).prod (userRisNlosMeas sys)` space. -/
lemma memLp_risProd_H (sys : SystemParams) (m : Fin sys.M) (n : Fin sys.N) (p : ℝ≥0∞)
    (hp : p ≠ ∞) :
    MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦ r.1 m n) p
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) :=
  memLp_comp_measurePreserving (measurePreserving_fst (μ := risBsNlosMeas sys)
    (ν := userRisNlosMeas sys)) (risBsNlosMeas_def sys ▸ memLp_pi_pi_entry m n p hp)

/-- `MemLp` of `h̃_{k,n}` on the inner `(risBsNlosMeas sys).prod (userRisNlosMeas sys)` space. -/
lemma memLp_risProd_h (sys : SystemParams) (k : Fin sys.K) (n : Fin sys.N) (p : ℝ≥0∞)
    (hp : p ≠ ∞) :
    MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦ r.2 k n) p
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) :=
  memLp_comp_measurePreserving (measurePreserving_snd (μ := risBsNlosMeas sys)
    (ν := userRisNlosMeas sys)) (userRisNlosMeas_def sys ▸ memLp_pi_pi_entry k n p hp)

/-- Fubini decomposition of `risMeas sys` integral into `(\hat{\theta}, H, h)` layers. -/
lemma integral_risMeas_θHh (sys : SystemParams) (f : RisSpace sys → ℝ)
    (hf : Integrable f (risMeas sys))
    (hfH : ∀ θ_hat, Integrable (fun r : (Fin sys.M → Fin sys.N → ℂ) ×
      (Fin sys.K → Fin sys.N → ℂ) ↦ f (θ_hat, r.1, r.2))
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys))) :
    (∫ q : RisSpace sys, f q ∂risMeas sys) = ∫ θ_hat, ∫ H, ∫ h, f (θ_hat, H, h)
      ∂userRisNlosMeas sys ∂risBsNlosMeas sys ∂θNoiseMeas sys := by
  rw [risMeas_def] at hf ⊢; rw [integral_prod _ hf]
  exact integral_congr_ae (ae_of_all _ fun θ_hat ↦ integral_prod _ (hfH θ_hat))

/-- Fubini decomposition of `risMeas sys` integral into `(\hat{\theta}, h, H)` layers. -/
lemma integral_risMeas_θhH (sys : SystemParams) (f : RisSpace sys → ℝ)
    (hf : Integrable f (risMeas sys))
    (hfH : ∀ θ_hat, Integrable (fun r : (Fin sys.M → Fin sys.N → ℂ) ×
      (Fin sys.K → Fin sys.N → ℂ) ↦ f (θ_hat, r.1, r.2))
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys))) :
    (∫ q : RisSpace sys, f q ∂risMeas sys) = ∫ θ_hat, ∫ h, ∫ H, f (θ_hat, H, h)
      ∂risBsNlosMeas sys ∂userRisNlosMeas sys ∂θNoiseMeas sys := by
  rw [risMeas_def] at hf ⊢; rw [integral_prod _ hf]
  exact integral_congr_ae (ae_of_all _ fun θ_hat ↦ integral_prod_symm _ (hfH θ_hat))

/-- Uniform upper bound `‖f_k(Θ̃)‖ ≤ N`. -/
lemma norm_risAngleProj_le (sys : SystemParams) (k : Fin sys.K) (θ t : Fin sys.N → ℝ) :
    ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ≤ sys.N := by
  rw [risAngleProj_noisyRisPhaseMatrix]
  exact (norm_sum_le _ _).trans <| le_of_eq <| by simp [norm_exp_add_I']

/-- Integrability of `‖f_k(Θ̃)‖^p` under `θNoiseMeas sys`. -/
lemma integrable_risAngleProj_pow (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K)
    (p : ℕ) : Integrable (fun θ_hat : Fin sys.N → ℝ ↦
      ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ p) (θNoiseMeas sys) := by
  refine Integrable.of_bound
    ((continuous_risAngleProj_noisy sys θ k).norm.pow p).aestronglyMeasurable
    ((sys.N : ℝ) ^ p) (ae_of_all _ fun θ_hat ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_risAngleProj_le sys k θ θ_hat) p

end

end Papers.arxiv_2110_06439
