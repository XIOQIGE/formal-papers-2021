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
public import Papers.arxiv_2110_06439.HwiDerivations
public import Papers.arxiv_2110_06439.GaussianFourthMoments
public import Papers.arxiv_2110_06439.SingleUserMoments
public import Papers.arxiv_2110_06439.ClosedFormRates
public import Papers.arxiv_2110_06439.CrossMoments
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Cross-User Fourth-Order Moments (`E[|v_{i_m}|^2 |v_{k_m}|^2]`, `E[|g_{i_m}|^2 |g_{k_m}|^2]`)

Formalizes Appendix A.2 compiled eq. (31) (``), compiled eq. (30) (``),
and repaired compiled eq. (16) (``) of Dai et al., `arXiv:2110.06439v1`.
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

private noncomputable abbrev cgPi (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ : ι ↦ complexGaussian1D 0 1

private abbrev RisProd (sys : SystemParams) :=
  (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ)

private noncomputable abbrev risProdMeas (sys : SystemParams) : Measure (RisProd sys) :=
  (risBsNlosMeas sys).prod (userRisNlosMeas sys)

private lemma norm_exp_add_I' (x y : ℝ) : ‖Complex.exp (((x : ℂ) + y) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_add]; exact Complex.norm_exp_ofReal_mul_I _

private lemma memLp_star {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun x ↦ star (f x)) p μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma int_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma int_mul {α E : Type*} [MeasurableSpace α] [NormedRing E] {μ : Measure α}
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg

private lemma integral_add3 {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f₁ f₂ f₃ : α → E} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ x, f₁ x + f₂ x + f₃ x ∂μ) = (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + ∫ x, f₃ x ∂μ := by
  rw [integral_add (int_add h₁ h₂) h₃, integral_add h₁ h₂]

private lemma memLp_eval_cgPi {ι : Type*} [Fintype ι] (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ z i) p (cgPi ι) :=
  memLp_eval_pi (fun _ : ι ↦ complexGaussian1D 0 1) i (memLp_id_complexGaussian1D 0 1 p hp)

private lemma memLp_lin_cgPi {ι : Type*} [Fintype ι] (b : ι → ℂ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ ∑ n : ι, b n * z n) p (cgPi ι) :=
  memLp_finset_sum_aux Finset.univ _ fun n _ ↦ (memLp_eval_cgPi n p hp).const_mul _

private lemma channelScale_nonneg (sys : SystemParams) (hvalid : sys.Valid) (k : Fin sys.K) :
    0 ≤ channelScale sys k := by
  rw [channelScale_def]
  positivity [hvalid.ν_nonneg, hvalid.μ_nonneg k, hvalid.ρ_nonneg, hvalid.ε_nonneg k]

/-! ### 1. Gaussian Quadratic Pair Integral & Repaired Compiled Eq. (31) (``) -/

private lemma integral_sum_norm_sq_cgPi {ι : Type*} [Fintype ι] :
    (∫ z : ι → ℂ, ∑ n, ‖z n‖ ^ 2 ∂cgPi ι) = (Fintype.card ι : ℝ) := by
  rw [integral_finset_sum_integrable Finset.univ _ fun n _ ↦ integrable_eval_pi
    (fun _ : ι ↦ complexGaussian1D 0 1) n (integrable_norm_sq_complexGaussian1D 0 1)]
  simp_rw [show ∀ n, (∫ z : ι → ℂ, ‖z n‖ ^ 2 ∂cgPi ι) = 1 from fun n ↦ by
    rw [integral_eval_pi (fun _ : ι ↦ complexGaussian1D 0 1) n
      (fun w : ℂ ↦ ‖w‖ ^ 2) (by fun_prop), integral_norm_sq_complexGaussian1D zero_le_one]]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma integral_lin_pair_sq {ι : Type*} [Fintype ι] (c₁ c₂ : ℝ) (a₁ b₁ a₂ b₂ : ι → ℂ) :
    (∫ z : ι → ℂ, (c₁ + ‖∑ n, a₁ n * z n‖ ^ 2 + ‖∑ n, b₁ n * z n‖ ^ 2) *
        (c₂ + ‖∑ n, a₂ n * z n‖ ^ 2 + ‖∑ n, b₂ n * z n‖ ^ 2) ∂cgPi ι) =
      (c₁ + ∑ n, ‖a₁ n‖ ^ 2 + ∑ n, ‖b₁ n‖ ^ 2) *
        (c₂ + ∑ n, ‖a₂ n‖ ^ 2 + ∑ n, ‖b₂ n‖ ^ 2) +
      ‖∑ n, star (a₁ n) * a₂ n‖ ^ 2 + ‖∑ n, star (a₁ n) * b₂ n‖ ^ 2 +
      ‖∑ n, star (b₁ n) * a₂ n‖ ^ 2 + ‖∑ n, star (b₁ n) * b₂ n‖ ^ 2 := by
  let μ := cgPi ι; let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  let f₁ (z : ι → ℂ) := ‖∑ n, a₁ n * z n‖ ^ 2; let g₁ (z : ι → ℂ) := ‖∑ n, b₁ n * z n‖ ^ 2
  let f₂ (z : ι → ℂ) := ‖∑ n, a₂ n * z n‖ ^ 2; let g₂ (z : ι → ℂ) := ‖∑ n, b₂ n * z n‖ ^ 2
  have mf : ∀ v : ι → ℂ, MemLp (fun z : ι → ℂ ↦ ‖∑ n, v n * z n‖ ^ 2) 2 μ := fun v ↦
    memLp_norm_sq_two_of_four (memLp_lin_cgPi v 4 (by simp))
  have inf : ∀ v : ι → ℂ, Integrable (fun z : ι → ℂ ↦ ‖∑ n, v n * z n‖ ^ 2) μ := fun v ↦
    integrable_norm_sq_of_four (memLp_lin_cgPi v 4 (by simp))
  have i1 := int_add (int_add (integrable_const (c₁ * c₂)) ((inf a₂).const_mul c₁))
    ((inf b₂).const_mul c₁)
  have i2 := int_add ((inf a₁).const_mul c₂) ((inf b₁).const_mul c₂)
  have i3 := int_add (int_mul (mf a₁) (mf a₂)) (int_mul (mf a₁) (mf b₂))
  have i4 := int_add (int_mul (mf b₁) (mf a₂)) (int_mul (mf b₁) (mf b₂))
  change (∫ z, (c₁ + f₁ z + g₁ z) * (c₂ + f₂ z + g₂ z) ∂μ) = _
  rw [show (fun z ↦ (c₁ + f₁ z + g₁ z) * (c₂ + f₂ z + g₂ z)) = fun z ↦
      ((c₁ * c₂ + c₁ * f₂ z + c₁ * g₂ z) + (c₂ * f₁ z + c₂ * g₁ z)) +
        ((f₁ z * f₂ z + f₁ z * g₂ z) + (g₁ z * f₂ z + g₁ z * g₂ z)) from funext fun _ ↦ by ring,
    integral_add (int_add i1 i2) (int_add i3 i4), integral_add i1 i2, integral_add i3 i4,
    integral_add3 (integrable_const _) ((inf a₂).const_mul _) ((inf b₂).const_mul _),
    integral_add ((inf a₁).const_mul _) ((inf b₁).const_mul _),
    integral_add (int_mul (mf a₁) (mf a₂)) (int_mul (mf a₁) (mf b₂)),
    integral_add (int_mul (mf b₁) (mf a₂)) (int_mul (mf b₁) (mf b₂)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  dsimp only [μ, f₁, g₁, f₂, g₂]
  simp only [integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one), one_mul,
    integral_norm_sq_mul_sum_complexGaussianPi]; ring

private noncomputable def quadCg {ι : Type*} [Fintype ι] (c₀ : ℝ) (b : ι → ℂ)
    (z : ι → ℂ) : ℝ := c₀ + ‖∑ n, b n * z n‖ ^ 2 + ∑ n, ‖z n‖ ^ 2

private lemma integral_user_pair_z1 (sys : SystemParams) {k i : Fin sys.K} (hki : k ≠ i)
    (c₁ c₂ c₃ : ℝ) (b : Fin sys.N → ℂ) (hb : ∑ n, ‖b n‖ ^ 2 = sys.ρ * sys.N) :
    (∫ h : Fin sys.K → Fin sys.N → ℂ,
        quadCg c₁ b (h k) * quadCg c₂ b (h i) + c₃ +
          sys.ε k * ‖∑ n, star (userRisSteeringVec sys k n) * h i n‖ ^ 2 +
          sys.ε i * ‖∑ n, star (userRisSteeringVec sys i n) * h k n‖ ^ 2 +
          ‖∑ n, star (h k n) * h i n‖ ^ 2 ∂userRisNlosMeas sys) =
      (c₁ + sys.ρ * sys.N + sys.N) * (c₂ + sys.ρ * sys.N + sys.N) + c₃ +
        sys.ε k * sys.N + sys.ε i * sys.N + sys.N := by
  let μ := (cgPi (Fin sys.N)).prod (cgPi (Fin sys.N))
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  have hcq : ∀ c, Continuous (quadCg c b) := fun c ↦ by unfold quadCg; fun_prop
  have hmq : ∀ c, MemLp (quadCg c b) 2 (cgPi (Fin sys.N)) := fun c ↦
    ((memLp_const c).add (memLp_norm_sq_two_of_four (memLp_lin_cgPi b 4 (by simp)))).add
      (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
        memLp_norm_sq_two_of_four (memLp_eval_cgPi n 4 (by simp)))
  have hiq : ∀ c, (∫ z : Fin sys.N → ℂ, quadCg c b z ∂cgPi (Fin sys.N)) =
      c + (∑ n, ‖b n‖ ^ 2) + (Fintype.card (Fin sys.N) : ℝ) := fun c ↦ by
    have h1 := integrable_norm_sq_of_four (memLp_lin_cgPi b 4 (by simp))
    have h2 : Integrable (fun z : Fin sys.N → ℂ ↦ ∑ n, ‖z n‖ ^ 2) (cgPi (Fin sys.N)) :=
      integrable_finset_sum_aux Finset.univ _ fun n _ ↦ integrable_eval_pi
        (fun _ ↦ complexGaussian1D 0 1) n (integrable_norm_sq_complexGaussian1D 0 1)
    simp only [quadCg]; rw [integral_add (int_add (integrable_const c) h1) h2,
      integral_add (integrable_const c) h1, integral_const, probReal_univ, one_smul,
      integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one),
      integral_sum_norm_sq_cgPi]; simp only [one_mul]
  have hcont : Continuous fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
      quadCg c₁ b p.1 * quadCg c₂ b p.2 + c₃ +
        sys.ε k * ‖∑ n, star (userRisSteeringVec sys k n) * p.2 n‖ ^ 2 +
        sys.ε i * ‖∑ n, star (userRisSteeringVec sys i n) * p.1 n‖ ^ 2 +
        ‖∑ n, star (p.1 n) * p.2 n‖ ^ 2 :=
    (((((hcq c₁).comp continuous_fst).mul ((hcq c₂).comp continuous_snd)).add
      continuous_const).add (by fun_prop)).add (by fun_prop) |>.add (by fun_prop)
  rw [userRisNlosMeas_def, integral_eval_pair_pi (fun _ : Fin sys.K ↦ cgPi (Fin sys.N)) hki _
    hcont.aestronglyMeasurable]
  have iFF : Integrable (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
      quadCg c₁ b p.1 * quadCg c₂ b p.2) μ :=
    ((hmq c₁).integrable (by simp)).mul_prod ((hmq c₂).integrable (by simp))
  have i32 : Integrable (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
      sys.ε k * ‖∑ n, star (userRisSteeringVec sys k n) * p.2 n‖ ^ 2) μ :=
    measurePreserving_snd.integrable_comp_of_integrable
      ((integrable_norm_sq_of_four (memLp_lin_cgPi _ 4 (by simp))).const_mul _)
  have i31 : Integrable (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
      sys.ε i * ‖∑ n, star (userRisSteeringVec sys i n) * p.1 n‖ ^ 2) μ :=
    measurePreserving_fst.integrable_comp_of_integrable
      ((integrable_norm_sq_of_four (memLp_lin_cgPi _ 4 (by simp))).const_mul _)
  have i44 : Integrable (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
      ‖∑ n, star (p.1 n) * p.2 n‖ ^ 2) μ :=
    integrable_norm_sq_of_four (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
      (memLp_comp_measurePreserving measurePreserving_fst
        (memLp_star (memLp_eval_cgPi n 8 (by simp)))).mul
        (memLp_comp_measurePreserving measurePreserving_snd (memLp_eval_cgPi n 8 (by simp))))
  rw [integral_add (int_add (int_add (int_add iFF (integrable_const _)) i32) i31) i44,
    integral_add (int_add (int_add iFF (integrable_const _)) i32) i31,
    integral_add (int_add iFF (integrable_const _)) i32,
    integral_add iFF (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_prod_mul (f := quadCg c₁ b) (g := quadCg c₂ b), hiq, hiq, hb, Fintype.card_fin]
  dsimp only [μ]
  rw [integral_prod _ i32, integral_prod_symm _ i31, integral_prod _ i44]
  simp_rw [integral_const_mul, integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one),
    norm_star, norm_userRisSteeringVec, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul, integral_const, probReal_univ, one_smul,
    integral_sum_norm_sq_cgPi, Fintype.card_fin]

/-- Repaired compiled eq. (31) (``):
`E[(∑_{ω=1}^4 |v^ω_{k_m}|^2)(∑_{ω=1}^4 |v^ω_{i_m}|^2)]` (`k ≠ i`). -/
theorem integral_sum_sq_risComp_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) {k i : Fin sys.K} (hki : k ≠ i) (m : Fin sys.M) :
    (∫ ω₀, (‖risComp1 sys θ ω₀ k m‖ ^ 2 + ‖risComp2 sys θ ω₀ k m‖ ^ 2 +
          ‖risComp3 sys θ ω₀ k m‖ ^ 2 + ‖risComp4 sys θ ω₀ k m‖ ^ 2) *
        (‖risComp1 sys θ ω₀ i m‖ ^ 2 + ‖risComp2 sys θ ω₀ i m‖ ^ 2 +
          ‖risComp3 sys θ ω₀ i m‖ ^ 2 + ‖risComp4 sys θ ω₀ i m‖ ^ 2) ∂baseMeasure sys) =
      sys.ρ ^ 2 * sys.ε k * sys.ε i * phaseNoiseCrossFourthMoment sys k i θ +
        sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ * (sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
        sys.ρ * sys.N *
          (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ + sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
        sys.ε k * sys.N * (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ +
          sys.ρ * sys.N + sys.ε i * sys.N + sys.N + 1) +
        sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
        (sys.N : ℝ) * (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ +
          sys.ρ * sys.N + sys.ε i * (sys.N + 1) + sys.N + 1) := by
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  let S (q : RisSpace sys) (j : Fin sys.K) := ‖rc1 sys θ q j m‖ ^ 2 +
    ‖rc2 sys θ q j m‖ ^ 2 + ‖rc3 sys θ q j m‖ ^ 2 + ‖rc4 sys θ q j m‖ ^ 2
  have hm_ris : ∀ j, MemLp (fun q : RisSpace sys ↦ S q j) 2 (risMeas sys) := fun j ↦
    ((memLp_norm_sq_two_of_four (memLp_rc1 sys θ j m)).add
      (memLp_norm_sq_two_of_four (memLp_rc2 sys θ j m))).add
      (memLp_norm_sq_two_of_four (memLp_rc3 sys θ j m)) |>.add
      (memLp_norm_sq_two_of_four (memLp_rc4 sys θ j m))
  have hm_23 : ∀ t j, MemLp (fun r : RisProd sys ↦ S (t, r.1, r.2) j) 2 (risProdMeas sys) :=
    fun t j ↦ ((memLp_norm_sq_two_of_four (memLp_rc23_1 sys θ t j m)).add
      (memLp_norm_sq_two_of_four (memLp_rc23_2 sys θ t j m))).add
      (memLp_norm_sq_two_of_four (memLp_rc23_3 sys θ t j m)) |>.add
      (memLp_norm_sq_two_of_four (memLp_rc23_4 sys θ t j m))
  have hint := int_mul (hm_ris k) (hm_ris i)
  rw [show (fun ω₀ : BaseSample sys ↦
        (‖risComp1 sys θ ω₀ k m‖ ^ 2 + ‖risComp2 sys θ ω₀ k m‖ ^ 2 +
          ‖risComp3 sys θ ω₀ k m‖ ^ 2 + ‖risComp4 sys θ ω₀ k m‖ ^ 2) *
        (‖risComp1 sys θ ω₀ i m‖ ^ 2 + ‖risComp2 sys θ ω₀ i m‖ ^ 2 +
          ‖risComp3 sys θ ω₀ i m‖ ^ 2 + ‖risComp4 sys θ ω₀ i m‖ ^ 2)) =
      fun ω₀ ↦ S (ω₀.1, ω₀.2.1, ω₀.2.2.1) k * S (ω₀.1, ω₀.2.1, ω₀.2.2.1) i from funext fun _ ↦ by
        simp only [S, risComp1_apply, risComp2_apply, risComp3_apply, risComp4_apply,
          rc1_def, rc2_def, rc3_def, rc4_def]]
  rw [integral_baseMeasure_ris sys _ hint.1,
    integral_risMeas_θhH sys _ hint fun t ↦ int_mul (hm_23 t k) (hm_23 t i)]
  let b (t : Fin sys.N → ℝ) (n : Fin sys.N) := (Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m *
    star (risBsSteeringVec sys n) * Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)
  let c0 (t : Fin sys.N → ℝ) (j : Fin sys.K) := ‖rc1 sys θ (t, 0, 0) j m‖ ^ 2 + sys.ε j * sys.N
  have hH : ∀ (t : Fin sys.N → ℝ) (h : Fin sys.K → Fin sys.N → ℂ),
      (∫ H, S (t, H, h) k * S (t, H, h) i ∂risBsNlosMeas sys) =
        quadCg (c0 t k) (b t) (h k) * quadCg (c0 t i) (b t) (h i) +
          sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
          sys.ε k * ‖∑ n, star (userRisSteeringVec sys k n) * h i n‖ ^ 2 +
          sys.ε i * ‖∑ n, star (userRisSteeringVec sys i n) * h k n‖ ^ 2 +
          ‖∑ n, star (h k n) * h i n‖ ^ 2 := fun t h ↦ by
    let u3 (j : Fin sys.K) (n : Fin sys.N) := (Real.sqrt (sys.ε j) : ℂ) *
      Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) * userRisSteeringVec sys j n
    let u4 (j : Fin sys.K) (n : Fin sys.N) :=
      Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) * h j n
    let c12 (j : Fin sys.K) := ‖rc1 sys θ (t, 0, h) j m‖ ^ 2 + ‖rc2 sys θ (t, 0, h) j m‖ ^ 2
    have hS_row : ∀ j H, S (t, H, h) j =
        c12 j + ‖∑ n, u3 j n * H m n‖ ^ 2 + ‖∑ n, u4 j n * H m n‖ ^ 2 := fun j H ↦ by
      simp only [S, c12, rc1_def, rc2_def, rc3_def, rc4_def, u3, u4, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
      · congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hS_row, risBsNlosMeas_def, integral_eval_pi_row m (fun Hm : Fin sys.N → ℂ ↦
      (c12 k + ‖∑ n, u3 k n * Hm n‖ ^ 2 + ‖∑ n, u4 k n * Hm n‖ ^ 2) *
      (c12 i + ‖∑ n, u3 i n * Hm n‖ ^ 2 + ‖∑ n, u4 i n * Hm n‖ ^ 2)) (by fun_prop),
      integral_lin_pair_sq]
    have hu3 : ∀ j, (∑ n, ‖u3 j n‖ ^ 2) = sys.ε j * sys.N := fun j ↦ by
      simp [u3, norm_exp_add_I', Real.sq_sqrt (hvalid.ε_nonneg j)]; ring
    have hu4 : ∀ j, (∑ n, ‖u4 j n‖ ^ 2) = ∑ n, ‖h j n‖ ^ 2 := fun j ↦ by
      simp [u4, norm_exp_add_I']
    have hp33 : ‖∑ n, star (u3 k n) * u3 i n‖ ^ 2 =
        sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 := by
      have hs : (∑ n, star (u3 k n) * u3 i n) = ((Real.sqrt (sys.ε k) : ℂ) *
          (Real.sqrt (sys.ε i) : ℂ)) * losUserInnerProd sys k i := by
        rw [losUserInnerProd_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [u3, star_mul, Complex.star_def, Complex.conj_ofReal]
        calc _ = ((Real.sqrt (sys.ε k) : ℂ) * (Real.sqrt (sys.ε i) : ℂ)) *
              (star (Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
                Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
              (starRingEnd ℂ (userRisSteeringVec sys k n) * userRisSteeringVec sys i n) := by
              rw [Complex.star_def]; ring
          _ = _ := by rw [star_exp_mul_exp]; ring
      rw [hs, norm_mul, mul_pow, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt (hvalid.ε_nonneg k), Real.sq_sqrt (hvalid.ε_nonneg i)]
    have hp34 : ∀ a b', ‖∑ n, star (u3 a n) * u4 b' n‖ ^ 2 =
        sys.ε a * ‖∑ n, star (userRisSteeringVec sys a n) * h b' n‖ ^ 2 := fun a b' ↦ by
      have hs : (∑ n, star (u3 a n) * u4 b' n) =
          (Real.sqrt (sys.ε a) : ℂ) * ∑ n, star (userRisSteeringVec sys a n) * h b' n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [u3, u4, star_mul, Complex.star_def, Complex.conj_ofReal]
        calc _ = (Real.sqrt (sys.ε a) : ℂ) *
              (star (Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
                Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
              (starRingEnd ℂ (userRisSteeringVec sys a n) * h b' n) := by
              rw [Complex.star_def]; ring
          _ = _ := by rw [star_exp_mul_exp]; ring
      rw [hs, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hvalid.ε_nonneg a)]
    have hp43 : ‖∑ n, star (u4 k n) * u3 i n‖ ^ 2 =
        sys.ε i * ‖∑ n, star (userRisSteeringVec sys i n) * h k n‖ ^ 2 := by
      have hst : (∑ n, star (u4 k n) * u3 i n) = star (∑ n, star (u3 i n) * u4 k n) := by
        rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      rw [hst, norm_star, hp34]
    have hp44 : ‖∑ n, star (u4 k n) * u4 i n‖ ^ 2 = ‖∑ n, star (h k n) * h i n‖ ^ 2 := by
      congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [u4, star_mul]
      calc _ = (star (Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) * (star (h k n) * h i n) := by ring
        _ = _ := by rw [star_exp_mul_exp, one_mul]
    have hc12_eq : ∀ j, c12 j + sys.ε j * sys.N + ∑ n, ‖h j n‖ ^ 2 =
        quadCg (c0 t j) (b t) (h j) := fun j ↦ by
      dsimp only [quadCg, c12, c0]
      simp only [rc1_def, rc2_def]
      rw [show (∑ n, b t n * h j n) = (Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m *
          ∑ n, star (risBsSteeringVec sys n) *
            Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) * h j n from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [b]; ring]; ring
    rw [hu3 k, hu3 i, hu4 k, hu4 i, hp33, hp34, hp43, hp44, hc12_eq k, hc12_eq i]
  have hb_norm : ∀ t, (∑ n, ‖b t n‖ ^ 2) = sys.ρ * sys.N := fun t ↦ by
    simp [b, norm_exp_add_I', Real.sq_sqrt hvalid.ρ_nonneg]; ring
  have hh : ∀ t : Fin sys.N → ℝ, (∫ h, quadCg (c0 t k) (b t) (h k) *
        quadCg (c0 t i) (b t) (h i) + sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
        sys.ε k * ‖∑ n, star (userRisSteeringVec sys k n) * h i n‖ ^ 2 +
        sys.ε i * ‖∑ n, star (userRisSteeringVec sys i n) * h k n‖ ^ 2 +
        ‖∑ n, star (h k n) * h i n‖ ^ 2 ∂userRisNlosMeas sys) =
      (sys.ρ * sys.ε k * ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 +
          sys.ρ * sys.N + sys.ε k * sys.N + sys.N) *
        (sys.ρ * sys.ε i * ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2 +
          sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
        sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
        sys.ε k * sys.N + sys.ε i * sys.N + sys.N := fun t ↦ by
    rw [integral_user_pair_z1 sys hki (c0 t k) (c0 t i)
      (sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2) (b t) (hb_norm t)]
    have hc0 : ∀ j, c0 t j = sys.ρ * sys.ε j *
        ‖risAngleProj sys j (noisyRisPhaseMatrix θ t)‖ ^ 2 + sys.ε j * sys.N := fun j ↦ by
      simp [c0, rc1_def, mul_pow, Real.sq_sqrt (mul_nonneg hvalid.ρ_nonneg (hvalid.ε_nonneg j))]
    rw [hc0 k, hc0 i]; ring
  simp_rw [hH, hh]
  let fk (t : Fin sys.N → ℝ) := ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2
  let fi (t : Fin sys.N → ℝ) := ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2
  have hk_int := integrable_risAngleProj_pow sys θ k 2
  have hi_int := integrable_risAngleProj_pow sys θ i 2
  have hki_int := integrable_risAngleProj_sq_mul sys θ k i
  let A := sys.ρ ^ 2 * sys.ε k * sys.ε i
  let B := sys.ρ * sys.ε k * (sys.ρ * sys.N + sys.ε i * sys.N + sys.N)
  let C := sys.ρ * sys.ε i * (sys.ρ * sys.N + sys.ε k * sys.N + sys.N)
  let D := (sys.ρ * sys.N + sys.ε k * sys.N + sys.N) *
    (sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
    sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
    sys.ε k * sys.N + sys.ε i * sys.N + sys.N
  rw [show (fun t : Fin sys.N → ℝ ↦
        (sys.ρ * sys.ε k * fk t + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) *
          (sys.ρ * sys.ε i * fi t + sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
          sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
          sys.ε k * sys.N + sys.ε i * sys.N + sys.N) =
      fun t ↦ (A * (fk t * fi t) + B * fk t + C * fi t) + D from
      funext fun _ ↦ by dsimp only [A, B, C, D, fk, fi]; ring,
    integral_add (int_add (int_add (hki_int.const_mul _) (hk_int.const_mul _))
      (hi_int.const_mul _)) (integrable_const _),
    integral_add3 (hki_int.const_mul _) (hk_int.const_mul _) (hi_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, show (∫ t, fk t * fi t ∂θNoiseMeas sys) = phaseNoiseCrossFourthMoment sys k i θ from
      (phaseNoiseCrossFourthMoment_def sys k i θ).symm,
    show (∫ t, fk t ∂θNoiseMeas sys) = phaseNoiseCoeff sys k θ from
      θNoiseMeas_def sys ▸ integral_risAngleProj_norm_sq sys hvalid θ k,
    show (∫ t, fi t ∂θNoiseMeas sys) = phaseNoiseCoeff sys i θ from
      θNoiseMeas_def sys ▸ integral_risAngleProj_norm_sq sys hvalid θ i]
  dsimp only [A, B, C, D]; ring

/-! ### 2. Involutions, Compiled Eq. (30) (``), & Repaired Eq. (16) (``) -/

private noncomputable def negRowMap {K N : ℕ} (j : Fin K) :
    (Fin K → Fin N → ℂ) → (Fin K → Fin N → ℂ) :=
  fun h r ↦ (if r = j then fun x n ↦ -x n else id) (h r)

private noncomputable def negHRis (sys : SystemParams) : RisSpace sys → RisSpace sys :=
  Prod.map id (Prod.map (fun H m n ↦ -H m n) id)

private noncomputable def negRowRis (sys : SystemParams) (j : Fin sys.K) :
    RisSpace sys → RisSpace sys :=
  Prod.map id (Prod.map id (negRowMap j))

private lemma measurable_negHRis (sys : SystemParams) : Measurable (negHRis sys) :=
  measurable_id.prodMap ((measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun n ↦
    measurable_neg.comp ((measurable_pi_apply n).comp (measurable_pi_apply m))).prodMap
    measurable_id)

private lemma measurable_negRowRis (sys : SystemParams) (j : Fin sys.K) :
    Measurable (negRowRis sys j) :=
  measurable_id.prodMap (measurable_id.prodMap (measurable_pi_iff.mpr fun r ↦ by
    dsimp only [negRowMap]; split_ifs
    · exact measurable_pi_iff.mpr fun n ↦
        measurable_neg.comp ((measurable_pi_apply n).comp (measurable_pi_apply r))
    · exact measurable_pi_apply r))

private lemma measurePreserving_neg_cgPi {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun z : ι → ℂ ↦ fun n ↦ -z n) (cgPi ι) (cgPi ι) := by
  have h : (fun z : ι → ℂ ↦ fun n ↦ -z n) = fun z n ↦ (-1 : ℂ) * z n :=
    funext fun z ↦ funext fun n ↦ by ring
  exact h ▸ measurePreserving_smul_complexGaussianPi (u := -1) (by simp)

/-- Compiled eq. (30) (``): `E[|v_{i_m}|^2 |v_{k_m}|^2]` (`i ≠ k`). -/
theorem integral_norm_sq_mul_risChannelElem_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) {i k : Fin sys.K} (hik : i ≠ k) (m : Fin sys.M) :
    (∫ ω₀, ‖risChannelElem sys θ ω₀ i m‖ ^ 2 * ‖risChannelElem sys θ ω₀ k m‖ ^ 2
        ∂baseMeasure sys) =
      channelScale sys k * channelScale sys i *
        (4 * ((sys.ρ * sys.ε i * sys.ε k / 2) * phaseNoiseCrossCoeff sys k i θ +
            (sys.ρ * sys.ε k / 2) * phaseNoiseCoeff sys k θ +
            (sys.ρ * sys.ε i / 2) * phaseNoiseCoeff sys i θ + sys.ρ * (sys.N : ℝ) / 2) +
          (sys.ρ ^ 2 * sys.ε k * sys.ε i * phaseNoiseCrossFourthMoment sys k i θ +
            sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
              (sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
            sys.ρ * sys.N * (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ +
              sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
            sys.ε k * sys.N * (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ +
              sys.ρ * sys.N + sys.ε i * sys.N + sys.N + 1) +
            sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
            (sys.N : ℝ) * (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ +
              sys.ρ * sys.N + sys.ε i * (sys.N + 1) + sys.N + 1))) := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  let S (j : Fin sys.K) (q : RisSpace sys) := ‖rc1 sys θ q j m‖ ^ 2 + ‖rc2 sys θ q j m‖ ^ 2 +
    ‖rc3 sys θ q j m‖ ^ 2 + ‖rc4 sys θ q j m‖ ^ 2
  let C (j : Fin sys.K) (q : RisSpace sys) :=
    2 * (rc1 sys θ q j m * star (rc3 sys θ q j m)).re +
      2 * (rc2 sys θ q j m * star (rc4 sys θ q j m)).re
  let X (j : Fin sys.K) (q : RisSpace sys) := S j q + C j q
  let Y (j : Fin sys.K) (q : RisSpace sys) :=
    2 * ((rc1 sys θ q j m + rc3 sys θ q j m) * star (rc2 sys θ q j m + rc4 sys θ q j m)).re
  have hXY : ∀ j q, ‖rc1 sys θ q j m + rc2 sys θ q j m + rc3 sys θ q j m + rc4 sys θ q j m‖ ^ 2 =
      X j q + Y j q := fun j q ↦ by
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [X, Y, S, C, hns, star_add, add_mul, mul_add, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hm_S : ∀ j, MemLp (S j) 2 (risMeas sys) := fun j ↦
    ((memLp_norm_sq_two_of_four (memLp_rc1 sys θ j m)).add
      (memLp_norm_sq_two_of_four (memLp_rc2 sys θ j m))).add
      (memLp_norm_sq_two_of_four (memLp_rc3 sys θ j m)) |>.add
      (memLp_norm_sq_two_of_four (memLp_rc4 sys θ j m))
  have hm_C : ∀ j, MemLp (C j) 2 (risMeas sys) := fun j ↦
    (Complex.reCLM.comp_memLp' ((memLp_rc1 sys θ j m).mul
      (memLp_star (memLp_rc3 sys θ j m)))).const_mul 2 |>.add
      ((Complex.reCLM.comp_memLp' ((memLp_rc2 sys θ j m).mul
        (memLp_star (memLp_rc4 sys θ j m)))).const_mul 2)
  have hm_X : ∀ j, MemLp (X j) 2 (risMeas sys) := fun j ↦ (hm_S j).add (hm_C j)
  have hm_Y : ∀ j, MemLp (Y j) 2 (risMeas sys) := fun j ↦
    (memLp_norm_sq_two_of_four (((memLp_rc1 sys θ j m).add (memLp_rc2 sys θ j m)).add
      (memLp_rc3 sys θ j m) |>.add (memLp_rc4 sys θ j m))).sub (hm_X j) |>.ae_eq
      (ae_of_all _ fun q ↦ by dsimp; linarith [hXY j q])
  have hmp_H : MeasurePreserving (negHRis sys) (risMeas sys) (risMeas sys) := by
    rw [risMeas_def, risBsNlosMeas_def]
    exact (MeasurePreserving.id _).prod ((measurePreserving_pi _ _ fun _ ↦
      measurePreserving_neg_cgPi).prod (MeasurePreserving.id _))
  have hmp_R : ∀ j, MeasurePreserving (negRowRis sys j) (risMeas sys) (risMeas sys) := fun j ↦ by
    rw [risMeas_def, userRisNlosMeas_def]
    exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (measurePreserving_pi _ _
      fun r ↦ by by_cases hr : r = j
                 · simp only [hr, ↓reduceIte]; exact measurePreserving_neg_cgPi
                 · simp only [hr, ↓reduceIte]; exact MeasurePreserving.id _))
  have hneg_SC_H : ∀ j q, S j (negHRis sys q) = S j q ∧ C j (negHRis sys q) = -C j q :=
    fun j q ↦ by
      have hr1 : rc1 sys θ (negHRis sys q) j m = rc1 sys θ q j m := by
        simp only [rc1_def, negHRis, Prod.map, id_eq]
      have hr2 : rc2 sys θ (negHRis sys q) j m = rc2 sys θ q j m := by
        simp only [rc2_def, negHRis, Prod.map, id_eq]
      have hr3 : rc3 sys θ (negHRis sys q) j m = -rc3 sys θ q j m := by
        simp only [rc3_def, negHRis, Prod.map, id_eq, neg_mul, Finset.sum_neg_distrib, mul_neg]
      have hr4 : rc4 sys θ (negHRis sys q) j m = -rc4 sys θ q j m := by
        simp only [rc4_def, negHRis, Prod.map, id_eq, neg_mul, Finset.sum_neg_distrib]
      exact ⟨by simp only [S, hr1, hr2, hr3, hr4, norm_neg],
        by simp only [C, hr1, hr2, hr3, hr4, mul_neg, star_neg, Complex.neg_re]; ring⟩
  have hneg_X : ∀ r j q, X j (negRowRis sys r q) = X j q := fun r j q ↦ by
    by_cases hr : r = j
    · subst hr; simp only [X, S, C, rc1_def, rc2_def, rc3_def, rc4_def, negRowRis, negRowMap,
        Prod.map, id_eq, ↓reduceIte, mul_neg, Finset.sum_neg_distrib, norm_neg, star_neg, neg_mul,
        neg_neg]
    · simp only [X, S, C, rc1_def, rc2_def, rc3_def, rc4_def, negRowRis, negRowMap, Prod.map,
        id_eq, Ne.symm hr, ↓reduceIte]
  have hneg_Y : ∀ r j q, Y j (negRowRis sys r q) = if r = j then -Y j q else Y j q := fun r j q ↦ by
    by_cases hr : r = j
    · subst hr; simp only [Y, rc1_def, rc2_def, rc3_def, rc4_def, negRowRis, negRowMap, Prod.map,
        id_eq, ↓reduceIte, mul_neg, Finset.sum_neg_distrib, ← neg_add, star_neg, Complex.neg_re]
    · simp only [Y, rc1_def, rc2_def, rc3_def, rc4_def, negRowRis, negRowMap, Prod.map, id_eq, hr,
        Ne.symm hr, ↓reduceIte]
  have hz_XY : (∫ q, X k q * Y i q ∂risMeas sys) = 0 :=
    integral_eq_zero_of_invol_ris sys (negRowRis sys i) (hmp_R i) (measurable_negRowRis sys i) _
      (int_mul (hm_X k) (hm_Y i)).1 fun q ↦ by rw [hneg_X, hneg_Y]; simp
  have hz_YX : (∫ q, Y k q * (X i + Y i) q ∂risMeas sys) = 0 :=
    integral_eq_zero_of_invol_ris sys (negRowRis sys k) (hmp_R k) (measurable_negRowRis sys k) _
      (int_mul (hm_Y k) ((hm_X i).add (hm_Y i))).1 fun q ↦ by
      dsimp only [Pi.add_apply]; rw [hneg_Y, hneg_X, hneg_Y]; simp [hik.symm]
  have hz_SC : (∫ q, S k q * C i q + C k q * S i q ∂risMeas sys) = 0 :=
    integral_eq_zero_of_invol_ris sys (negHRis sys) hmp_H (measurable_negHRis sys) _
      (int_add (int_mul (hm_S k) (hm_C i)) (int_mul (hm_C k) (hm_S i))).1 fun q ↦ by
      rw [(hneg_SC_H k q).1, (hneg_SC_H k q).2, (hneg_SC_H i q).1, (hneg_SC_H i q).2]; ring
  rw [show (fun ω₀ : BaseSample sys ↦
        ‖risChannelElem sys θ ω₀ i m‖ ^ 2 * ‖risChannelElem sys θ ω₀ k m‖ ^ 2) =
      fun ω₀ ↦ channelScale sys k * channelScale sys i *
        ((X k (ω₀.1, ω₀.2.1, ω₀.2.2.1) + Y k (ω₀.1, ω₀.2.1, ω₀.2.2.1)) *
          (X i (ω₀.1, ω₀.2.1, ω₀.2.2.1) + Y i (ω₀.1, ω₀.2.1, ω₀.2.2.1))) from funext fun ω₀ ↦ by
      simp_rw [risChannelElem_eq_rc sys hvalid, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (channelScale_nonneg sys hvalid _), hXY]; ring,
    integral_const_mul, integral_baseMeasure_ris sys (fun q ↦ (X k q + Y k q) * (X i q + Y i q))
      (int_mul ((hm_X k).add (hm_Y k)) ((hm_X i).add (hm_Y i))).1]
  rw [show (fun q ↦ (X k q + Y k q) * (X i q + Y i q)) = fun q ↦
        (X k q * X i q + X k q * Y i q) + Y k q * (X i + Y i) q from funext fun _ ↦ by
        dsimp only [Pi.add_apply]; ring,
    integral_add (int_add (int_mul (hm_X k) (hm_X i)) (int_mul (hm_X k) (hm_Y i)))
      (int_mul (hm_Y k) ((hm_X i).add (hm_Y i))),
    hz_YX, add_zero, integral_add (int_mul (hm_X k) (hm_X i)) (int_mul (hm_X k) (hm_Y i)),
    hz_XY, add_zero, show (fun q ↦ X k q * X i q) = fun q ↦
      (S k q * S i q + C k q * C i q) + (S k q * C i q + C k q * S i q) from funext fun _ ↦ by
      dsimp [X]; ring,
    integral_add (int_add (int_mul (hm_S k) (hm_S i)) (int_mul (hm_C k) (hm_C i)))
      (int_add (int_mul (hm_S k) (hm_C i)) (int_mul (hm_C k) (hm_S i))), hz_SC, add_zero,
    integral_add (int_mul (hm_S k) (hm_S i)) (int_mul (hm_C k) (hm_C i))]
  have hz1 := ((integral_baseMeasure_ris sys (fun q ↦ S k q * S i q)
    (int_mul (hm_S k) (hm_S i)).1).symm.trans (integral_congr_ae (ae_of_all _ fun ω₀ ↦ by
      simp only [S, risComp1_apply, risComp2_apply, risComp3_apply, risComp4_apply,
        rc1_def, rc2_def, rc3_def, rc4_def]))).trans
    (integral_sum_sq_risComp_eq sys hvalid θ hik.symm m)
  have i13 := integrable_ris_re_prod _ _ _ _ (memLp_rc1 sys θ k m) (memLp_rc3 sys θ k m)
    (memLp_rc1 sys θ i m) (memLp_rc3 sys θ i m)
  have i14 := integrable_ris_re_prod _ _ _ _ (memLp_rc1 sys θ k m) (memLp_rc3 sys θ k m)
    (memLp_rc2 sys θ i m) (memLp_rc4 sys θ i m)
  have i23 := integrable_ris_re_prod _ _ _ _ (memLp_rc2 sys θ k m) (memLp_rc4 sys θ k m)
    (memLp_rc1 sys θ i m) (memLp_rc3 sys θ i m)
  have i24 := integrable_ris_re_prod _ _ _ _ (memLp_rc2 sys θ k m) (memLp_rc4 sys θ k m)
    (memLp_rc2 sys θ i m) (memLp_rc4 sys θ i m)
  have hCC : (∫ q, C k q * C i q ∂risMeas sys) = 4 *
      ((sys.ρ * sys.ε i * sys.ε k / 2) * phaseNoiseCrossCoeff sys k i θ +
        (sys.ρ * sys.ε k / 2) * phaseNoiseCoeff sys k θ +
        (sys.ρ * sys.ε i / 2) * phaseNoiseCoeff sys i θ + sys.ρ * (sys.N : ℝ) / 2) := by
    rw [show (fun q ↦ C k q * C i q) = fun q ↦ 4 *
          (((rc1 sys θ q k m * star (rc3 sys θ q k m)).re *
              (rc1 sys θ q i m * star (rc3 sys θ q i m)).re +
            (rc1 sys θ q k m * star (rc3 sys θ q k m)).re *
              (rc2 sys θ q i m * star (rc4 sys θ q i m)).re) +
           ((rc2 sys θ q k m * star (rc4 sys θ q k m)).re *
              (rc1 sys θ q i m * star (rc3 sys θ q i m)).re +
            (rc2 sys θ q k m * star (rc4 sys θ q k m)).re *
              (rc2 sys θ q i m * star (rc4 sys θ q i m)).re)) from funext fun _ ↦ by
          dsimp [C]; ring,
      integral_const_mul, integral_add (int_add i13 i14) (int_add i23 i24),
      integral_add i13 i14, integral_add i23 i24,
      ← integral_baseMeasure_ris sys _ i13.1, ← integral_baseMeasure_ris sys _ i14.1,
      ← integral_baseMeasure_ris sys _ i23.1, ← integral_baseMeasure_ris sys _ i24.1]
    have hr1 : ∀ (ω₀ : BaseSample sys) j, rc1 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) j m =
        risComp1 sys θ ω₀ j m := fun _ _ ↦ by rw [rc1_def, risComp1_apply]
    have hr2 : ∀ (ω₀ : BaseSample sys) j, rc2 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) j m =
        risComp2 sys θ ω₀ j m := fun _ _ ↦ by rw [rc2_def, risComp2_apply]
    have hr3 : ∀ (ω₀ : BaseSample sys) j, rc3 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) j m =
        risComp3 sys θ ω₀ j m := fun _ _ ↦ by rw [rc3_def, risComp3_apply]
    have hr4 : ∀ (ω₀ : BaseSample sys) j, rc4 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) j m =
        risComp4 sys θ ω₀ j m := fun _ _ ↦ by rw [rc4_def, risComp4_apply]
    simp_rw [hr1, hr2, hr3, hr4, integral_re_risComp13_mul_eq sys hvalid θ k i m,
      integral_re_risComp13_mul_24_eq sys hvalid θ k i m,
      integral_re_risComp24_mul_13_eq sys hvalid θ k i m,
      integral_re_risComp24_mul_eq sys hvalid θ hik.symm m]; ring
  rw [hz1, hCC]; ring

/-- Repaired compiled eq. (16) (``): `E[|g_{i_m}|^2 |g_{k_m}|^2]` for all `i, k`. -/
theorem integral_norm_sq_mul_combinedChannelVec_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k i : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 * ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2
        ∂baseMeasure sys) =
      if i = k then
        channelScale sys k ^ 2 * (sys.ρ ^ 2 * sys.ε k ^ 2 * phaseNoiseFourthMoment sys k θ +
          4 * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
            ((sys.N : ℝ) * (sys.ρ + sys.ε k + 1) + 2) +
          2 * (sys.N : ℝ) ^ 2 * (sys.ρ + sys.ε k + 1) ^ 2 +
          2 * (sys.N : ℝ) * (2 * sys.ρ + 2 * sys.ε k + 1)) +
        4 * sys.ξ k * channelScale sys k *
          (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) +
        2 * sys.ξ k ^ 2
      else
        sys.ξ i * sys.ξ k +
          sys.ξ i * channelScale sys k *
            (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ +
              sys.ρ * sys.N + sys.ε k * sys.N + sys.N) +
          sys.ξ k * channelScale sys i *
            (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ +
              sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
          channelScale sys k * channelScale sys i *
            (sys.ρ ^ 2 * sys.ε k * sys.ε i * phaseNoiseCrossFourthMoment sys k i θ +
              2 * sys.ρ * sys.ε k * sys.ε i * phaseNoiseCrossCoeff sys k i θ +
              sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
                (sys.ρ * sys.N + sys.ε i * sys.N + sys.N + 2) +
              sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ *
                (sys.ρ * sys.N + sys.ε k * sys.N + sys.N + 2) +
              (sys.N : ℝ) ^ 2 * (sys.ρ ^ 2 + sys.ρ * (sys.ε k + sys.ε i + 2) +
                (sys.ε k + 1) * (sys.ε i + 1)) +
              sys.N * (2 * sys.ρ + sys.ε k + sys.ε i + 1) +
              sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2) := by
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]
    simp_rw [show ∀ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 *
        ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 = ‖combinedChannelVec sys θ ω₀ i m‖ ^ 4
      from fun _ ↦ by ring]
    exact integral_norm_pow_four_combinedChannelVec sys hvalid θ i m
  · simp only [hik, ↓reduceIte]
    rw [integral_norm_sq_mul_combinedChannelVec_decomp sys hvalid θ hik m,
      integral_norm_sq_risChannelElem sys hvalid θ k m,
      integral_norm_sq_risChannelElem sys hvalid θ i m,
      integral_norm_sq_mul_risChannelElem_eq sys hvalid θ hik m]; ring

end

end Papers.arxiv_2110_06439
