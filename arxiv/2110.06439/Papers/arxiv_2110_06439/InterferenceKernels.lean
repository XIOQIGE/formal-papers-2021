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
public import Papers.arxiv_2110_06439.GaussianFourthMoments
public import Papers.arxiv_2110_06439.SingleUserMoments
public import Papers.arxiv_2110_06439.CrossMoments
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Cross-User Interference Integration Kernels (`rfA`, `rfU`, `rfS`)

Formalizes the bilinear BS/user-RIS integration kernels (`integral_risBs_dot_sq` and
`integral_user_dot_sq`) supporting the repaired closed-form interference moment `expInterf_eq`
(`HWI.tex`, compiled eq. (13) ``) of Dai et al., `arXiv:2110.06439v1`.
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

private noncomputable abbrev cgPi (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ : ι ↦ complexGaussian1D 0 1

private lemma star_mul_self_eq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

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

private lemma complex_norm_add_sq (a w : ℂ) :
    ‖a + w‖ ^ 2 = ‖a‖ ^ 2 + ‖w‖ ^ 2 + 2 * (a * star w).re := by
  have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [hns, star_add, add_mul, mul_add, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

/-! ### 1. Bilinear RIS Kernel Definitions & BS NLoS Inner-Product Expectation -/

/-- Conditional LoS+user-RIS amplitude factor `A_k(t, h)` in `risElemOnRis`. -/
noncomputable def rfA (sys : SystemParams) (θ t : Fin sys.N → ℝ)
    (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) : ℂ :=
  (Real.sqrt (sys.ρ * sys.ε k) : ℂ) * risAngleProj sys k (noisyRisPhaseMatrix θ t) +
    (Real.sqrt sys.ρ : ℂ) * ∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
      Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) * h k n

/-- Definitional unfolding lemma for `rfA`. -/
lemma rfA_def (sys : SystemParams) (θ t : Fin sys.N → ℝ)
    (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) :
    rfA sys θ t h k = (Real.sqrt (sys.ρ * sys.ε k) : ℂ) *
        risAngleProj sys k (noisyRisPhaseMatrix θ t) +
      (Real.sqrt sys.ρ : ℂ) * ∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
        Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) * h k n := by
  unfold rfA; rfl

/-- Conditional user-RIS coefficient `U_{k,n}(t, h)` multiplying `H_{m,n}` in `risElemOnRis`. -/
noncomputable def rfU (sys : SystemParams) (θ t : Fin sys.N → ℝ)
    (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) (n : Fin sys.N) : ℂ :=
  Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) *
    ((Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n + h k n)

/-- Definitional unfolding lemma for `rfU`. -/
lemma rfU_def (sys : SystemParams) (θ t : Fin sys.N → ℝ)
    (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) (n : Fin sys.N) :
    rfU sys θ t h k n = Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) *
      ((Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n + h k n) := by
  unfold rfU; rfl

/-- Conditional squared norm `S_k(h) = ∑_n ‖√ε_k \bar{h}_{k,n} + h̃_{k,n}‖^2`. -/
noncomputable def rfS (sys : SystemParams) (h : Fin sys.K → Fin sys.N → ℂ)
    (k : Fin sys.K) : ℝ :=
  ∑ n : Fin sys.N, ‖(Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n + h k n‖ ^ 2

/-- Definitional unfolding lemma for `rfS`. -/
lemma rfS_def (sys : SystemParams) (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) :
    rfS sys h k = ∑ n : Fin sys.N,
      ‖(Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n + h k n‖ ^ 2 := by
  unfold rfS; rfl

/-- Factorization of `risElemOnRis` into `rfA` and `rfU`. -/
lemma risElemOnRis_eq_rf (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (q : RisSpace sys) (k : Fin sys.K) (m : Fin sys.M) :
    risElemOnRis sys θ k m q = (Real.sqrt (channelScale sys k) : ℂ) *
      (bsSteeringVec sys m * rfA sys θ q.1 q.2.2 k +
        ∑ n : Fin sys.N, rfU sys θ q.1 q.2.2 k n * q.2.1 m n) := by
  let ω₀ : BaseSample sys := (q.1, q.2.1, q.2.2, 0, 0, 0, 0)
  have h1 := risChannelElem_eq_risElemOnRis sys θ k m ω₀
  have h2 := risChannelElem_eq_four_terms sys hvalid θ ω₀ k m
  rw [h1] at h2; dsimp only [ω₀] at h2; rw [h2]; congr 1
  simp only [risComp1_apply, risComp2_apply, risComp3_apply, risComp4_apply, rfA, rfU, mul_add]
  rw [Finset.mul_sum (a := (Real.sqrt (sys.ε k) : ℂ)),
    show (Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m * ∑ n, star (risBsSteeringVec sys n) *
      Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * q.2.2 k n =
      bsSteeringVec sys m * ((Real.sqrt sys.ρ : ℂ) * ∑ n, star (risBsSteeringVec sys n) *
        Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * q.2.2 k n) from by ring,
    add_assoc (_ + _) (∑ _, _) (∑ _, _), ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- `MemLp 4` for `risElemOnRis` on `(risBsNlosMeas sys).prod (userRisNlosMeas sys)`. -/
lemma memLp_risElemOnRis_23 (sys : SystemParams) (θ t : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦
        risElemOnRis sys θ k m (t, r.1, r.2)) 4
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four; simp_rw [risElemOnRis_def]
  exact memLp_finset_sum_aux Finset.univ _ fun n _ ↦
    (((((memLp_const _).add ((memLp_risProd_H sys m n 8 (by simp)).const_mul _)).const_mul _
      ).mul_const _).mul (((memLp_const _).add
      ((memLp_risProd_h sys k n 8 (by simp)).const_mul _)).const_mul _)).ae_eq
      (ae_of_all _ fun _ ↦ rfl)

private lemma integral_star_add_mul_add_cgPi {ι : Type*} [Fintype ι] (c₁ c₂ : ℂ)
    (u₁ u₂ : ι → ℂ) :
    (∫ z : ι → ℂ, star (c₁ + ∑ n, u₁ n * z n) * (c₂ + ∑ n, u₂ n * z n) ∂cgPi ι) =
      star c₁ * c₂ + ∑ n, star (u₁ n) * u₂ n := by
  let μ := cgPi ι; let W₁ : (ι → ℂ) → ℂ := fun z ↦ ∑ n, u₁ n * z n
  let W₂ : (ι → ℂ) → ℂ := fun z ↦ ∑ n, u₂ n * z n
  have hW₁ := memLp_lin_cgPi u₁ 2 (by simp); have hW₂ := memLp_lin_cgPi u₂ 2 (by simp)
  have h0₂ : (∫ z, W₂ z ∂μ) = 0 := integral_sum_mul_complexGaussianPi_zero (fun _ ↦ 1) u₂
  have h0₁ : (∫ z, star (W₁ z) ∂μ) = 0 := by
    simp only [Complex.star_def]; rw [integral_conj, integral_sum_mul_complexGaussianPi_zero
      (fun _ ↦ 1) u₁, map_zero]
  have h4 : (∫ z, star (W₁ z) * W₂ z ∂μ) = ∑ n, star (u₁ n) * u₂ n := by
    simp_rw [show ∀ z, star (W₁ z) * W₂ z = (∑ n, star (u₁ n) * star (z n)) * W₂ z from
      fun z ↦ by simp only [W₁, star_sum, star_mul]; congr 1
                 exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact integral_sum_star_mul_sum_complexGaussianPi (fun n ↦ star (u₁ n)) u₂
  change (∫ z, star (c₁ + W₁ z) * (c₂ + W₂ z) ∂μ) = _
  rw [show (fun z ↦ star (c₁ + W₁ z) * (c₂ + W₂ z)) = fun z ↦ (star c₁ * c₂ + star c₁ * W₂ z) +
      (star (W₁ z) * c₂ + star (W₁ z) * W₂ z) from funext fun _ ↦ by simp only [star_add]; ring,
    integral_add (int_add (integrable_const _) ((hW₂.integrable (by simp)).const_mul _))
      (int_add (((memLp_star hW₁).integrable (by simp)).mul_const _)
        (int_mul (memLp_star hW₁) hW₂)),
    integral_add (integrable_const _) ((hW₂.integrable (by simp)).const_mul _),
    integral_add (((memLp_star hW₁).integrable (by simp)).mul_const _)
      (int_mul (memLp_star hW₁) hW₂),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const,
    h0₂, h0₁, h4]; simp only [mul_zero, zero_mul, add_zero, zero_add]

/-- Conditional BS NLoS expectation `E_H[|v_k^H v_i|^2]`. -/
lemma integral_risBs_dot_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ t : Fin sys.N → ℝ) (h : Fin sys.K → Fin sys.N → ℂ) (k i : Fin sys.K) :
    (∫ H : Fin sys.M → Fin sys.N → ℂ,
        ‖∑ m : Fin sys.M,
          star (risElemOnRis sys θ k m (t, H, h)) * risElemOnRis sys θ i m (t, H, h)‖ ^ 2
        ∂risBsNlosMeas sys) =
      channelScale sys k * channelScale sys i *
        ((sys.M : ℝ) ^ 2 * ‖star (rfA sys θ t h k) * rfA sys θ t h i +
            ∑ n, star (rfU sys θ t h k n) * rfU sys θ t h i n‖ ^ 2 +
          (sys.M : ℝ) * (‖rfA sys θ t h k‖ ^ 2 * rfS sys h i +
            ‖rfA sys θ t h i‖ ^ 2 * rfS sys h k + rfS sys h k * rfS sys h i)) := by
  let Ak := rfA sys θ t h k; let Ai := rfA sys θ t h i
  let Uk := rfU sys θ t h k; let Ui := rfU sys θ t h i
  let Sk := rfS sys h k; let Si := rfS sys h i
  let μki := star Ak * Ai + ∑ n, star (Uk n) * Ui n
  let w : Fin sys.M → (Fin sys.N → ℂ) → ℂ := fun m Hm ↦
    star (bsSteeringVec sys m * Ak + ∑ n, Uk n * Hm n) *
      (bsSteeringVec sys m * Ai + ∑ n, Ui n * Hm n)
  have hmem : ∀ m, MemLp (w m) 2 (cgPi (Fin sys.N)) := fun m ↦ by
    let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
    exact (memLp_star ((memLp_const _).add (memLp_lin_cgPi Uk 4 (by simp)))).mul
      ((memLp_const _).add (memLp_lin_cgPi Ui 4 (by simp)))
  have hrew : ∀ H, ‖∑ m, star (risElemOnRis sys θ k m (t, H, h)) *
      risElemOnRis sys θ i m (t, H, h)‖ ^ 2 = channelScale sys k * channelScale sys i *
      (∑ m₁, ∑ m₂, star (w m₁ (H m₁)) * w m₂ (H m₂)).re := fun H ↦ by
    have hs : (∑ m, star (risElemOnRis sys θ k m (t, H, h)) * risElemOnRis sys θ i m (t, H, h)) =
        ((Real.sqrt (channelScale sys k) * Real.sqrt (channelScale sys i) : ℝ) : ℂ) *
          ∑ m, w m (H m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [risElemOnRis_eq_rf sys hvalid θ (t, H, h) k m,
        risElemOnRis_eq_rf sys hvalid θ (t, H, h) i m]
      dsimp only [w, Ak, Ai, Uk, Ui]; simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hns : (‖∑ m, w m (H m)‖ ^ 2 : ℝ) = (∑ m₁, ∑ m₂, star (w m₁ (H m₁)) * w m₂ (H m₂)).re := by
      rw [← Complex.ofReal_re (‖∑ m, w m (H m)‖ ^ 2), ← star_mul_self_eq, star_sum,
        Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hs, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (channelScale_nonneg sys hvalid k),
      Real.sq_sqrt (channelScale_nonneg sys hvalid i), hns]
  simp_rw [hrew, integral_const_mul]
  have hint_m : ∀ m₁ m₂, Integrable (fun H : Fin sys.M → Fin sys.N → ℂ ↦
      star (w m₁ (H m₁)) * w m₂ (H m₂)) (risBsNlosMeas sys) := fun m₁ m₂ ↦ by
    let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one; rw [risBsNlosMeas_def]
    exact int_mul (memLp_eval_pi (fun _ ↦ cgPi (Fin sys.N)) m₁ (memLp_star (hmem m₁)))
      (memLp_eval_pi (fun _ ↦ cgPi (Fin sys.N)) m₂ (hmem m₂))
  have hre := integral_re (integrable_finset_sum_aux Finset.univ _ fun m₁ _ ↦
    integrable_finset_sum_aux Finset.univ _ fun m₂ _ ↦ hint_m m₁ m₂)
  simp only [RCLike.re_to_complex] at hre; rw [hre]
  rw [integral_finset_sum_integrable Finset.univ _ fun m₁ _ ↦
    integrable_finset_sum_aux Finset.univ _ fun m₂ _ ↦ hint_m m₁ m₂]
  simp_rw [integral_finset_sum_integrable Finset.univ _ fun m₂ _ ↦ hint_m _ m₂]
  have hst_bs : ∀ m, star (bsSteeringVec sys m * Ak) * (bsSteeringVec sys m * Ai) =
      star Ak * Ai := fun m ↦ by
    calc star (bsSteeringVec sys m * Ak) * (bsSteeringVec sys m * Ai)
        = (star (bsSteeringVec sys m) * bsSteeringVec sys m) * (star Ak * Ai) := by
          simp only [star_mul]; ring
      _ = star Ak * Ai := by rw [star_mul_self_eq, norm_bsSteeringVec]; simp
  have hpair : ∀ m₁ m₂, (∫ H, star (w m₁ (H m₁)) * w m₂ (H m₂) ∂risBsNlosMeas sys) =
      ((‖μki‖ ^ 2 : ℝ) : ℂ) + if m₁ = m₂ then ((‖Ak‖ ^ 2 * Si + ‖Ai‖ ^ 2 * Sk +
        Sk * Si : ℝ) : ℂ) else 0 := fun m₁ m₂ ↦ by
    by_cases hm : m₁ = m₂
    · subst hm; simp only [↓reduceIte]
      have hsc : ∀ Hm : Fin sys.N → ℂ, star (w m₁ Hm) * w m₁ Hm =
          ((‖bsSteeringVec sys m₁ * Ak + ∑ n, Uk n * Hm n‖ ^ 2 *
            ‖bsSteeringVec sys m₁ * Ai + ∑ n, Ui n * Hm n‖ ^ 2 : ℝ) : ℂ) := fun Hm ↦ by
        rw [Complex.ofReal_mul, ← star_mul_self_eq, ← star_mul_self_eq]
        dsimp only [w]; simp only [star_mul, star_star]; ring
      simp_rw [hsc, risBsNlosMeas_def, integral_complex_ofReal, integral_eval_pi_row m₁
        (fun Hm ↦ ‖bsSteeringVec sys m₁ * Ak + ∑ n, Uk n * Hm n‖ ^ 2 *
          ‖bsSteeringVec sys m₁ * Ai + ∑ n, Ui n * Hm n‖ ^ 2) (by fun_prop),
        integral_norm_sq_add_mul_norm_sq_add_pi]
      have hSk : (∑ n, ‖Uk n‖ ^ 2) = Sk := by simp [Uk, rfU, norm_exp_add_I', Sk, rfS]
      have hSi : (∑ n, ‖Ui n‖ ^ 2) = Si := by simp [Ui, rfU, norm_exp_add_I', Si, rfS]
      rw [hst_bs m₁, hSk, hSi]; simp only [μki, norm_bsSteeringVec, norm_mul, one_mul]
      push_cast; ring
    · simp only [hm, ↓reduceIte, add_zero]
      have h12 : (∫ Hm, star (w m₁ Hm) ∂cgPi (Fin sys.N)) = star μki := by
        simp_rw [Complex.star_def]
        rw [integral_conj, integral_star_add_mul_add_cgPi, ← Complex.star_def, hst_bs m₁]
      have h22 : (∫ Hm, w m₂ Hm ∂cgPi (Fin sys.N)) = μki := by
        rw [integral_star_add_mul_add_cgPi, hst_bs m₂]
      rw [risBsNlosMeas_def, integral_eval_pair_pi (fun _ ↦ cgPi (Fin sys.N)) hm
          (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦ star (w m₁ p.1) * w m₂ p.2) (by fun_prop),
        integral_prod_mul (f := fun z ↦ star (w m₁ z)) (g := w m₂), h12, h22, star_mul_self_eq]
  simp_rw [hpair, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Complex.add_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

/-! ### 2. User-RIS NLoS Cross Kernel Expectation -/

/-- `MemLp` of `rfA` viewed as a function of a single `CN(0, 1)` vector. -/
lemma memLp_rfA_cgPi (sys : SystemParams) (θ t : Fin sys.N → ℝ) (j : Fin sys.K)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : Fin sys.N → ℂ ↦
      (Real.sqrt (sys.ρ * sys.ε j) : ℂ) * risAngleProj sys j (noisyRisPhaseMatrix θ t) +
        (Real.sqrt sys.ρ : ℂ) * ∑ n, star (risBsSteeringVec sys n) *
          Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) * z n)
      p (Measure.pi fun _ : Fin sys.N ↦ complexGaussian1D 0 1) := by
  refine (memLp_const _).add ((memLp_lin_cgPi (fun n ↦ (Real.sqrt sys.ρ : ℂ) *
    star (risBsSteeringVec sys n) * Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) p hp).ae_eq
    (ae_of_all _ fun z ↦ ?_))
  dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Phase-cancellation identity for `star (rfU _ k n) * rfU _ i n`. -/
lemma star_rfU_mul_rfU (sys : SystemParams) (θ t : Fin sys.N → ℝ)
    (h : Fin sys.K → Fin sys.N → ℂ) (k i : Fin sys.K) (n : Fin sys.N) :
    star (rfU sys θ t h k n) * rfU sys θ t h i n =
      (star ((Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n) + star (h k n)) *
        ((Real.sqrt (sys.ε i) : ℂ) * userRisSteeringVec sys i n + h i n) := by
  rw [rfU, rfU, star_mul, star_add]
  calc _ = (star (Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
        ((star ((Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n) + star (h k n)) *
          ((Real.sqrt (sys.ε i) : ℂ) * userRisSteeringVec sys i n + h i n)) := by ring
    _ = _ := by rw [star_exp_mul_exp, one_mul]

/-- Conditional user-RIS NLoS expectation of `‖A_k^* A_i + U_k^H U_i‖^2` (`k ≠ i`). -/
lemma integral_user_dot_sq (sys : SystemParams) (hvalid : sys.Valid) (θ t : Fin sys.N → ℝ)
    {k i : Fin sys.K} (hki : k ≠ i) :
    (∫ h : Fin sys.K → Fin sys.N → ℂ,
        ‖star (rfA sys θ t h k) * rfA sys θ t h i +
          ∑ n, star (rfU sys θ t h k n) * rfU sys θ t h i n‖ ^ 2 ∂userRisNlosMeas sys) =
      let fk := ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2
      let fi := ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2
      let cr := (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
        star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i).re
      sys.ρ ^ 2 * sys.ε k * sys.ε i * fk * fi +
        sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 + 2 * sys.ρ * sys.ε k * sys.ε i * cr +
        sys.ρ ^ 2 * sys.ε i * sys.N * fi + sys.ε i * sys.N + 2 * sys.ρ * sys.ε i * fi +
        sys.ρ ^ 2 * sys.ε k * sys.N * fk + sys.ε k * sys.N + 2 * sys.ρ * sys.ε k * fk +
        sys.N * (1 + 2 * sys.ρ) + (sys.N : ℝ) ^ 2 * sys.ρ ^ 2 := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  let b : Fin sys.N → ℂ := fun n ↦ (Real.sqrt sys.ρ : ℂ) * star (risBsSteeringVec sys n) *
    Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)
  let c0 : Fin sys.K → ℂ := fun j ↦
    (Real.sqrt (sys.ρ * sys.ε j) : ℂ) * risAngleProj sys j (noisyRisPhaseMatrix θ t)
  let u : Fin sys.K → Fin sys.N → ℂ := fun j n ↦
    (Real.sqrt (sys.ε j) : ℂ) * userRisSteeringVec sys j n
  let Afun (j : Fin sys.K) (z : Fin sys.N → ℂ) := c0 j + ∑ n, b n * z n
  let μfun (zk zi : Fin sys.N → ℂ) :=
    star (Afun k zk) * Afun i zi + ∑ n, (star (u k n) + star (zk n)) * (u i n + zi n)
  let μ := (cgPi (Fin sys.N)).prod (cgPi (Fin sys.N))
  have hmA : ∀ j, MemLp (Afun j) 4 (cgPi (Fin sys.N)) := fun j ↦
    (memLp_const _).add (memLp_lin_cgPi b 4 (by simp))
  have hm_prod : Integrable (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦ ‖μfun p.1 p.2‖ ^ 2) μ :=
    integrable_norm_sq_of_memLp_two
      (((memLp_comp_measurePreserving measurePreserving_fst (memLp_star (hmA k))).mul
        (memLp_comp_measurePreserving measurePreserving_snd (hmA i))).add
        (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
          ((memLp_const _).add (memLp_comp_measurePreserving measurePreserving_fst
            (memLp_star (memLp_eval_cgPi n 4 (by simp))))).mul
            ((memLp_const _).add (memLp_comp_measurePreserving measurePreserving_snd
              (memLp_eval_cgPi n 4 (by simp))))))
  have hrew_full : ∀ h : Fin sys.K → Fin sys.N → ℂ,
      ‖star (rfA sys θ t h k) * rfA sys θ t h i +
          ∑ n, star (rfU sys θ t h k n) * rfU sys θ t h i n‖ ^ 2 =
        ‖μfun (h k) (h i)‖ ^ 2 := fun h ↦ by
    have hA : ∀ j, rfA sys θ t h j = Afun j (h j) := fun j ↦ by
      simp only [rfA, Afun, c0, b, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hA, star_rfU_mul_rfU]; rfl
  simp_rw [hrew_full]
  rw [userRisNlosMeas_def, integral_eval_pair_pi (fun _ ↦ cgPi (Fin sys.N)) hki
    (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦ ‖μfun p.1 p.2‖ ^ 2) (by fun_prop),
    integral_prod _ hm_prod]
  let const_i : (Fin sys.N → ℂ) → ℂ := fun zk ↦
    star (Afun k zk) * c0 i + ∑ n, star (u k n) * u i n + ∑ n, u i n * star (zk n)
  let w : (Fin sys.N → ℂ) → Fin sys.N → ℂ := fun zk n ↦
    star (Afun k zk) * b n + star (u k n) + star (zk n)
  have hstep_i : ∀ zk : Fin sys.N → ℂ, (∫ zi : Fin sys.N → ℂ, ‖μfun zk zi‖ ^ 2
      ∂cgPi (Fin sys.N)) = ‖const_i zk‖ ^ 2 + ∑ n, ‖w zk n‖ ^ 2 := fun zk ↦ by
    have heq : ∀ zi, μfun zk zi = const_i zk + ∑ n, w zk n * zi n := fun zi ↦ by
      simp only [μfun, const_i, w, Afun, mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib,
        mul_assoc]
      rw [show (∑ n, u i n * star (zk n)) = ∑ n, star (zk n) * u i n from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
    simp_rw [heq, integral_norm_sq_add_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one), one_mul]
  simp_rw [hstep_i]
  have hbu : ∀ j, (∑ n, b n * u j n) = c0 j := fun j ↦ by
    simp only [c0, b, u, risAngleProj_noisyRisPhaseMatrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Real.sqrt_mul hvalid.ρ_nonneg]; push_cast; ring
  have hb_norm : ∀ n, ‖b n‖ ^ 2 = sys.ρ := fun n ↦ by
    simp [b, norm_exp_add_I', Real.sq_sqrt hvalid.ρ_nonneg]
  have hbb : ∀ n, star (b n) * b n = (sys.ρ : ℂ) := fun n ↦ by rw [star_mul_self_eq, hb_norm]
  have hu_norm : ∀ j n, ‖u j n‖ ^ 2 = sys.ε j := fun j n ↦ by
    simp [u, Real.sq_sqrt (hvalid.ε_nonneg j)]
  have hc_norm : ∀ j, ‖c0 j‖ ^ 2 =
      sys.ρ * sys.ε j * ‖risAngleProj sys j (noisyRisPhaseMatrix θ t)‖ ^ 2 := fun j ↦ by
    simp [c0, mul_pow, Real.sq_sqrt (mul_nonneg hvalid.ρ_nonneg (hvalid.ε_nonneg j))]
  have hconst_int : (∫ zk : Fin sys.N → ℂ, ‖const_i zk‖ ^ 2 ∂cgPi (Fin sys.N)) =
      sys.ρ ^ 2 * sys.ε k * sys.ε i * ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 *
          ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2 +
        sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
        2 * sys.ρ * sys.ε k * sys.ε i * (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
          star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i).re +
        sys.ρ ^ 2 * sys.ε i * sys.N * ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2 +
        sys.ε i * sys.N + 2 * sys.ρ * sys.ε i *
          ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2 := by
    let α0 := star (c0 k) * c0 i + ∑ n, star (u k n) * u i n
    let β0 : Fin sys.N → ℂ := fun n ↦ star (c0 i * star (b n) + u i n)
    have hce : ∀ zk, ‖const_i zk‖ ^ 2 = ‖star α0 + ∑ n, β0 n * zk n‖ ^ 2 := fun zk ↦ by
      rw [← norm_star (const_i zk)]; congr 2
      have hb_sum : (∑ n, star (c0 i) * (b n * zk n)) = ∑ n, b n * star (c0 i) * zk n :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have hu_sum : (∑ n, zk n * star (u i n)) = ∑ n, star (u i n) * zk n :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp only [const_i, Afun, α0, β0, star_add, star_mul, star_sum, star_star, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, hb_sum, hu_sum]
      abel
    simp_rw [hce, integral_norm_sq_add_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one), one_mul]
    have hα : ‖star α0‖ ^ 2 = sys.ρ ^ 2 * sys.ε k * sys.ε i *
        ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 *
          ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2 +
        sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
        2 * sys.ρ * sys.ε k * sys.ε i * (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
          star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i).re := by
      rw [norm_star]; simp only [α0]; rw [complex_norm_add_sq]
      have h1 : ‖star (c0 k) * c0 i‖ ^ 2 = sys.ρ ^ 2 * sys.ε k * sys.ε i *
          ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 *
            ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2 := by
        rw [norm_mul, norm_star, mul_pow, hc_norm k, hc_norm i]; ring
      have h2 : ‖∑ n, star (u k n) * u i n‖ ^ 2 =
          sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 := by
        have hs : (∑ n, star (u k n) * u i n) =
            (Real.sqrt (sys.ε k * sys.ε i) : ℂ) * losUserInnerProd sys k i := by
          rw [losUserInnerProd_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [u, star_mul, Complex.star_def, Complex.conj_ofReal]
          rw [Real.sqrt_mul (hvalid.ε_nonneg k)]; push_cast; ring
        rw [hs, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (mul_nonneg (hvalid.ε_nonneg k) (hvalid.ε_nonneg i))]
      have h3 : (star (c0 k) * c0 i * star (∑ n, star (u k n) * u i n)).re =
          sys.ρ * sys.ε k * sys.ε i * (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
            star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i).re := by
        have hs : star (∑ n, star (u k n) * u i n) =
            (Real.sqrt (sys.ε k * sys.ε i) : ℂ) * star (losUserInnerProd sys k i) := by
          rw [losUserInnerProd_def, star_sum, star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [u, star_mul, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
          rw [Real.sqrt_mul (hvalid.ε_nonneg k)]; push_cast; ring
        rw [hs, ← Complex.conj_re, ← Complex.star_def]
        simp only [star_mul, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
        have hs1 : (Real.sqrt (sys.ε k * sys.ε i) : ℂ) * (Real.sqrt (sys.ρ * sys.ε i) : ℂ) *
            (Real.sqrt (sys.ρ * sys.ε k) : ℂ) = ((sys.ρ * sys.ε k * sys.ε i : ℝ) : ℂ) := by
          rw [Real.sqrt_mul (hvalid.ε_nonneg k), Real.sqrt_mul hvalid.ρ_nonneg,
            Real.sqrt_mul hvalid.ρ_nonneg]; push_cast
          have hsq : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x : ℂ) * Real.sqrt x = (x : ℂ) := fun x hx ↦ by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
          calc _ = ((Real.sqrt sys.ρ : ℂ) * Real.sqrt sys.ρ) *
                ((Real.sqrt (sys.ε k) : ℂ) * Real.sqrt (sys.ε k)) *
                ((Real.sqrt (sys.ε i) : ℂ) * Real.sqrt (sys.ε i)) := by ring
            _ = _ := by
              rw [hsq _ hvalid.ρ_nonneg, hsq _ (hvalid.ε_nonneg k), hsq _ (hvalid.ε_nonneg i)]
        have hre_eq : losUserInnerProd sys k i * (Real.sqrt (sys.ε k * sys.ε i) : ℂ) *
              (starRingEnd ℂ (c0 i) * c0 k) = ((sys.ρ * sys.ε k * sys.ε i : ℝ) : ℂ) *
              (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
                starRingEnd ℂ (risAngleProj sys i (noisyRisPhaseMatrix θ t)) *
                losUserInnerProd sys k i) := by
          rw [← hs1]; simp only [c0, map_mul, Complex.conj_ofReal]; ring
        rw [hre_eq, Complex.re_ofReal_mul]
      rw [h1, h2, h3]; ring
    have hβ : (∑ n, ‖β0 n‖ ^ 2) =
        sys.ρ ^ 2 * sys.ε i * sys.N * ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2 +
          sys.ε i * sys.N + 2 * sys.ρ * sys.ε i *
            ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2 := by
      simp only [β0, norm_star, complex_norm_add_sq, Finset.sum_add_distrib]
      simp_rw [norm_mul, mul_pow, norm_star, hb_norm, hu_norm, hc_norm,
        show ∀ n, (c0 i * star (b n) * star (u i n)).re =
          (c0 i * star (b n * u i n)).re from fun n ↦ by
            rw [mul_assoc (c0 i), ← star_mul, mul_comm (u i n) (b n)],
        ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, ← star_sum, hbu i,
        show (c0 i * star (c0 i)).re = ‖c0 i‖ ^ 2 from by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re],
        hc_norm i]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hα, hβ]; ring
  have hw_int : ∀ n, (∫ zk : Fin sys.N → ℂ, ‖w zk n‖ ^ 2 ∂cgPi (Fin sys.N)) =
      sys.ρ ^ 2 * sys.ε k * ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 +
        sys.ε k + 2 * ((star (c0 k) * b n) * u k n).re + (1 + 2 * sys.ρ + sys.N * sys.ρ ^ 2) :=
      fun n ↦ by
    let α1 := star (c0 k) * b n + star (u k n)
    let β1 : Fin sys.N → ℂ := fun m ↦ star ((if m = n then (1 : ℂ) else 0) + b n * star (b m))
    have hwe : ∀ zk, ‖w zk n‖ ^ 2 = ‖star α1 + ∑ m, β1 m * zk m‖ ^ 2 := fun zk ↦ by
      rw [← norm_star (w zk n)]; congr 2
      simp only [w, Afun, α1, β1, star_add, star_mul, star_sum, star_star, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [show (∑ m, star (if m = n then (1 : ℂ) else 0) * zk m) = zk n by simp [apply_ite star],
        show (∑ x, star (b n) * (b x * zk x)) = ∑ x, b x * (star (b n) * zk x) from
          Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
    simp_rw [hwe, integral_norm_sq_add_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one), one_mul]
    have hα1 : ‖star α1‖ ^ 2 = sys.ρ ^ 2 * sys.ε k *
        ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 +
        sys.ε k + 2 * ((star (c0 k) * b n) * u k n).re := by
      rw [norm_star]; simp only [α1]; rw [complex_norm_add_sq]
      simp [mul_pow, hb_norm, hu_norm, hc_norm]; ring
    have hβ1 : (∑ m, ‖β1 m‖ ^ 2) = 1 + 2 * sys.ρ + sys.N * sys.ρ ^ 2 := by
      simp only [β1, norm_star, complex_norm_add_sq, Finset.sum_add_distrib]
      have hs1 : (∑ m, ‖if m = n then (1 : ℂ) else 0‖ ^ 2) = 1 := by
        rw [Finset.sum_eq_single n (fun _ _ h ↦ by simp [h]) (by simp)]; simp
      have hs2 : (∑ m, ‖b n * star (b m)‖ ^ 2) = sys.N * sys.ρ ^ 2 := by
        simp_rw [norm_mul, mul_pow, norm_star, hb_norm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hs3 : (∑ m, 2 * ((if m = n then (1 : ℂ) else 0) * star (b n * star (b m))).re) =
          2 * sys.ρ := by
        simp only [ite_mul, one_mul, zero_mul, apply_ite Complex.re, Complex.zero_re, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_mul, star_star]
        rw [mul_comm (b n), hbb n, Complex.ofReal_re]
      rw [hs1, hs2, hs3]; ring
    rw [hα1, hβ1]
  have hm_c : Integrable (fun zk ↦ ‖const_i zk‖ ^ 2) (cgPi (Fin sys.N)) :=
    integrable_norm_sq_of_four (((memLp_star (hmA k)).mul_const (c0 i)).add (memLp_const _) |>.add
      (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
        (memLp_star (memLp_eval_cgPi n 4 (by simp))).const_mul _))
  have hm_w : ∀ n, Integrable (fun zk ↦ ‖w zk n‖ ^ 2) (cgPi (Fin sys.N)) := fun n ↦
    integrable_norm_sq_of_four ((memLp_star ((memLp_const _).add (memLp_lin_cgPi b 4
      (by simp)))).mul_const (b n) |>.add (memLp_const _) |>.add
      (memLp_star (memLp_eval_cgPi n 4 (by simp))))
  rw [integral_add hm_c (integrable_finset_sum_aux Finset.univ _ fun n _ ↦ hm_w n),
    integral_finset_sum_integrable Finset.univ _ fun n _ ↦ hm_w n, hconst_int]
  simp_rw [hw_int, Finset.sum_add_distrib]
  have hcross_k : (∑ n, 2 * ((star (c0 k) * b n) * u k n).re) =
      2 * sys.ρ * sys.ε k * ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, mul_assoc (star (c0 k)), ← Complex.re_sum, ← Finset.mul_sum,
      hbu k, show (star (c0 k) * c0 k).re = ‖c0 k‖ ^ 2 from by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re], hc_norm k]; ring
  rw [hcross_k]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end

end Papers.arxiv_2110_06439
