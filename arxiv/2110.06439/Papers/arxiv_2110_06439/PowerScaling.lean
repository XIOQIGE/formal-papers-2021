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
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2110_06439.ChannelMoments
import Papers.arxiv_2110_06439.HwiDerivations

/-!
# Pure-NLoS Finite-Antenna Moments & Power-Scaling Limit

Formalizes Section III (`HWI.tex:289-295`, compiled eq. (17) ``) of Dai et al.,
`arXiv:2110.06439v1`: pure-NLoS (`ρ = 0`, `ε_k = 0`) finite-`M` channel moments and the
asymptotic power-scaling limit `R_k → R_k^∞` under `p_k = p / M` as `M → ∞`.
-/

open scoped ENNReal NNReal BigOperators
open Filter MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

/-! ### 1. Pure-NLoS Asymptotic Definitions (`HWI.tex`, compiled eq. (17) ``) -/

/-- Pure-NLoS signal limit coefficient `A_1 = ν μ_k N (ν μ_k N + ν μ_k + 2 ξ_k) + ξ_k^2`. -/
def nlosRateLimitA1 (sys : SystemParams) (k : Fin sys.K) : ℝ :=
  sys.ν * sys.μ k * (sys.N : ℝ) *
    (sys.ν * sys.μ k * (sys.N : ℝ) + sys.ν * sys.μ k + 2 * sys.ξ k) + sys.ξ k ^ 2
/-- Definitional unfolding of `nlosRateLimitA1`. -/
theorem nlosRateLimitA1_def (sys : SystemParams) (k : Fin sys.K) : nlosRateLimitA1 sys k =
    sys.ν * sys.μ k * (sys.N : ℝ) * (sys.ν * sys.μ k * (sys.N : ℝ) + sys.ν * sys.μ k +
      2 * sys.ξ k) + sys.ξ k ^ 2 := by unfold nlosRateLimitA1; rfl

/-- Pure-NLoS inter-user interference limit coefficient `A_2 = ν^2 μ_k μ_i N`. -/
def nlosRateLimitA2 (sys : SystemParams) (k i : Fin sys.K) : ℝ :=
  sys.ν ^ 2 * sys.μ k * sys.μ i * (sys.N : ℝ)
/-- Definitional unfolding of `nlosRateLimitA2`. -/
theorem nlosRateLimitA2_def (sys : SystemParams) (k i : Fin sys.K) : nlosRateLimitA2 sys k i =
    sys.ν ^ 2 * sys.μ k * sys.μ i * (sys.N : ℝ) := by unfold nlosRateLimitA2; rfl

/-- Pure-NLoS noise limit coefficient `A_3 = ν μ_k N + ξ_k`. -/
def nlosRateLimitA3 (sys : SystemParams) (k : Fin sys.K) : ℝ :=
  sys.ν * sys.μ k * (sys.N : ℝ) + sys.ξ k
/-- Definitional unfolding of `nlosRateLimitA3`. -/
theorem nlosRateLimitA3_def (sys : SystemParams) (k : Fin sys.K) : nlosRateLimitA3 sys k =
    sys.ν * sys.μ k * (sys.N : ℝ) + sys.ξ k := by unfold nlosRateLimitA3; rfl

/-- Single-antenna cross-channel pure-NLoS factor `E[|g_{i,m}|^2 |g_{k,m}|^2]`. -/
def nlosSingleAntCross (sys : SystemParams) (k i : Fin sys.K) : ℝ :=
  if i = k then 2 * nlosRateLimitA1 sys k
  else sys.ξ i * sys.ξ k + (sys.N : ℝ) * (sys.ν * sys.μ i * sys.ξ k + sys.ν * sys.μ k * sys.ξ i)
    + sys.ν ^ 2 * sys.μ k * sys.μ i * (sys.N : ℝ) * ((sys.N : ℝ) + 1)
/-- Definitional unfolding of `nlosSingleAntCross`. -/
theorem nlosSingleAntCross_def (sys : SystemParams) (k i : Fin sys.K) :
    nlosSingleAntCross sys k i = if i = k then 2 * nlosRateLimitA1 sys k else sys.ξ i * sys.ξ k +
      (sys.N : ℝ) * (sys.ν * sys.μ i * sys.ξ k + sys.ν * sys.μ k * sys.ξ i) +
      sys.ν ^ 2 * sys.μ k * sys.μ i * (sys.N : ℝ) * ((sys.N : ℝ) + 1) := by
  unfold nlosSingleAntCross; rfl

/-- Asymptotic pure-NLoS rate `R_k^∞` under `p_k = p / M`, `M → ∞`
(`HWI.tex`, compiled eq. (17) ``). -/
noncomputable def nlosAsymptoticRate (sys : SystemParams) (p : ℝ) (k : Fin sys.K) : ℝ :=
  Real.logb 2 (1 + p * nlosRateLimitA1 sys k /
    (p * (1 + sys.k_u) * (∑ i ∈ Finset.univ.erase k, nlosRateLimitA2 sys k i) +
      p * sys.k_u * nlosRateLimitA1 sys k + nlosRateLimitA3 sys k * sys.σSq))
/-- Definitional unfolding of `nlosAsymptoticRate`. -/
theorem nlosAsymptoticRate_def (sys : SystemParams) (p : ℝ) (k : Fin sys.K) :
    nlosAsymptoticRate sys p k = Real.logb 2 (1 + p * nlosRateLimitA1 sys k /
      (p * (1 + sys.k_u) * (∑ i ∈ Finset.univ.erase k, nlosRateLimitA2 sys k i) +
        p * sys.k_u * nlosRateLimitA1 sys k + nlosRateLimitA3 sys k * sys.σSq)) := by
  unfold nlosAsymptoticRate; rfl

/-- Update a base system configuration with `M` BS antennas and transmit power vector `p`. -/
@[expose] def sysWithAntennas (sys : SystemParams) (M : ℕ) (p : Fin sys.K → ℝ) : SystemParams :=
  { sys with M := M, p := p }
/-- Definitional unfolding of `sysWithAntennas`. -/
theorem sysWithAntennas_def (sys : SystemParams) (M : ℕ) (p : Fin sys.K → ℝ) :
    sysWithAntennas sys M p = { sys with M := M, p := p } := rfl
/-- Updating `M` and `p` preserves `SystemParams.Valid` when all transmit powers `p k ≥ 0`. -/
theorem sysWithAntennas_valid {sys : SystemParams} (hvalid : sys.Valid) (M : ℕ)
    {p : Fin sys.K → ℝ} (hp : ∀ k, 0 ≤ p k) : (sysWithAntennas sys M p).Valid :=
  ⟨hvalid.wavelength_pos, hvalid.spacing_nonneg, hvalid.ν_nonneg, hvalid.ρ_nonneg,
   hvalid.μ_nonneg, hvalid.ε_nonneg, hvalid.ξ_nonneg, hp, hvalid.k_r_nonneg,
   hvalid.k_u_nonneg, hvalid.k_b_nonneg, hvalid.σSq_nonneg⟩

/-! ### 2. Complex Gaussian Fourth-Order Wick Helpers -/

private noncomputable abbrev cg1 : Measure ℂ := complexGaussian1D 0 1
private noncomputable abbrev stdCGPi (L : ℕ) : Measure (Fin L → ℂ) := Measure.pi fun _ ↦ cg1
private lemma memLp_eval_stdCGPi (L : ℕ) (j : Fin L) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : Fin L → ℂ ↦ z j) p (stdCGPi L) :=
  memLp_eval_pi (fun _ : Fin L ↦ cg1) j (memLp_id_complexGaussian1D 0 1 p hp)
private lemma memLp_star_aux {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun x ↦ star (f x)) p μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf
private lemma sq_norm_sqrt {x : ℝ} (hx : 0 ≤ x) : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]
private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
private lemma integral_star_mul_self_cg {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, star z * z ∂complexGaussian1D 0 v = (v : ℂ) := by
  simp_rw [star_mul_self_eq_norm_sq]; rw [integral_complex_ofReal,
    integral_norm_sq_complexGaussian1D hv]
private lemma integrable_conj_mul_quad {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f₁ f₂ f₃ f₄ : α → ℂ} (h₁ : MemLp f₁ 4 μ) (h₂ : MemLp f₂ 4 μ)
    (h₃ : MemLp f₃ 4 μ) (h₄ : MemLp f₄ 4 μ) :
    Integrable (fun x ↦ star (f₁ x) * f₂ x * (f₃ x * star (f₄ x))) μ := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  exact (((memLp_star_aux h₁).mul h₂ : MemLp _ 2 μ).mul
    (h₃.mul (memLp_star_aux h₄) : MemLp _ 2 μ)).integrable le_rfl
private lemma sum_mul_sum_prod {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Semiring R]
    (f : ι₁ → R) (g : ι₂ → R) :
    (∑ i : ι₁, f i) * (∑ j : ι₂, g j) = ∑ p : ι₁ × ι₂, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
private lemma sum_row_diag_offdiag {M : ℕ} (m₁ : Fin M) (f : Fin M → ℝ) (d c : ℝ) (hd : f m₁ = d)
    (ho : ∀ m₂, m₂ ≠ m₁ → f m₂ = c) : ∑ m₂ : Fin M, f m₂ = (M : ℝ) * c + (d - c) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ m₁), hd, Finset.sum_congr rfl fun m₂
    hm ↦ ho m₂ (Finset.mem_erase.mp hm).1, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ m₁), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases M with | zero => exact Fin.elim0 m₁ | succ _ => push_cast; ring
private def gaussFourMaskVal (b₁ b₂ b₃ b₄ : Bool) : ℂ :=
  if b₁ && b₂ && b₃ && b₄ then 2
  else if (b₁ == b₂) && (b₃ == b₄) || (b₁ == b₄) && (b₂ == b₃) then 1 else 0
private lemma integral_gauss_four_mask (b₁ b₂ b₃ b₄ : Bool) :
    (∫ z : ℂ, (if b₁ then star z else 1) * (if b₂ then z else 1) * (if b₃ then star z else 1) *
      (if b₄ then z else 1) ∂complexGaussian1D 0 1) = gaussFourMaskVal b₁ b₂ b₃ b₄ := by
  have hm := star_mul_self_eq_norm_sq
  have h1 := integral_norm_sq_mul_complexGaussian1D_zero zero_le_one
  have h4 : (fun z : ℂ ↦ star z * z * star z * z) = fun z ↦ ((‖z‖ ^ 4 : ℝ) : ℂ) := funext fun z ↦
    by rw [mul_assoc (star z * z), ← mul_assoc _ (star z) z, hm, mul_assoc, hm]; push_cast; ring
  have h12 : (fun z : ℂ ↦ star z * z * z) = fun z ↦ (‖z‖ ^ 2 : ℂ) * z :=
    funext fun _ ↦ by rw [hm, Complex.ofReal_pow]
  have hss1 : (fun z : ℂ ↦ star z * star z * z) = fun z ↦ starRingEnd ℂ ((‖z‖ ^ 2 : ℂ) * z) :=
    funext fun _ ↦ by rw [mul_right_comm (star _), hm, Complex.ofReal_pow]; simp [mul_comm]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp only [gaussFourMaskVal,
    Bool.false_eq_true, Bool.not_true, Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true,
    beq_self_eq_true, Bool.true_beq, Bool.false_beq, ↓reduceIte, mul_one, one_mul,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  all_goals first
    | exact integral_id_complexGaussian1D 0 1 | exact integral_star_complexGaussian1D_zero 1
    | (simpa using integral_star_mul_self_cg zero_le_one)
    | (simp_rw [mul_comm _ (star _)]; simpa using integral_star_mul_self_cg zero_le_one)
    | (simpa [sq] using integral_sq_complexGaussian1D_zero zero_le_one) | (rw [h12]; exact h1)
    | (rw [show (fun z : ℂ ↦ star z * star z) = fun z ↦ starRingEnd ℂ (z ^ 2) from funext fun _
        ↦ by simp [sq], integral_conj, integral_sq_complexGaussian1D_zero zero_le_one, map_zero])
    | (rw [hss1, integral_conj, h1, map_zero])
    | (rw [show (fun z : ℂ ↦ z * star z * z) = fun z ↦ star z * z * z from funext fun z ↦ by
        rw [mul_comm z (star z)], h12]; exact h1)
    | (rw [show (fun z : ℂ ↦ star z * z * star z) = fun z ↦ star z * star z * z from funext fun z
        ↦ by rw [mul_right_comm (star z)], hss1, integral_conj, h1, map_zero])
    | (rw [h4, integral_complex_ofReal, integral_norm_pow_four_complexGaussian1D_zero zero_le_one]
       norm_num)
private lemma prod_gaussFourMaskVal_one {L : ℕ} (n₁ n₂ n₃ n₄ : Fin L) :
    (∏ n : Fin L, gaussFourMaskVal (n == n₁) (n == n₂) (n == n₃) (n == n₄)) =
      (if n₁ = n₂ ∧ n₃ = n₄ then 1 else 0) + (if n₁ = n₄ ∧ n₂ = n₃ then 1 else 0) := by
  by_cases hA : n₁ = n₂ ∧ n₃ = n₄ <;> by_cases hB : n₁ = n₄ ∧ n₂ = n₃
  · rcases hA with ⟨rfl, rfl⟩; obtain ⟨h13, _⟩ := hB; subst h13
    rw [Finset.prod_eq_single n₁ (fun _ _ h ↦ by simp [gaussFourMaskVal, h]) (by simp)]
    simp [gaussFourMaskVal]; norm_num
  · rcases hA with ⟨rfl, rfl⟩; have hne : n₁ ≠ n₃ := fun h ↦ hB ⟨h, h⟩
    rw [Finset.prod_eq_one fun n _ ↦ by by_cases ha : n = n₁ <;> by_cases hb : n = n₃ <;>
      simp [gaussFourMaskVal, hne.symm, *]]; simp [hne]
  · rcases hB with ⟨rfl, rfl⟩; have hne : n₁ ≠ n₂ := fun h ↦ hA ⟨h, h.symm⟩
    rw [Finset.prod_eq_one fun n _ ↦ by by_cases ha : n = n₁ <;> by_cases hb : n = n₂ <;>
      simp [gaussFourMaskVal, hne.symm, *]]; simp [hne]
  · obtain ⟨m, hm⟩ : ∃ m, gaussFourMaskVal (m == n₁) (m == n₂) (m == n₃) (m == n₄) = 0 := by
      by_cases h12 : n₁ = n₂
      · subst h12; have h34 : n₃ ≠ n₄ := fun h ↦ hA ⟨rfl, h⟩
        by_cases h31 : n₃ = n₁ <;> [subst h31; skip] <;> exact ⟨n₃, by simp [gaussFourMaskVal, *]⟩
      · by_cases h14 : n₁ = n₄
        · subst h14; have h23 : n₂ ≠ n₃ := fun h ↦ hB ⟨rfl, h⟩
          exact ⟨n₂, by simp [gaussFourMaskVal, Ne.symm h12, h23]⟩
        · by_cases h13 : n₁ = n₃ <;> [subst h13; skip] <;>
            exact ⟨n₁, by simp [gaussFourMaskVal, *]⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ m) hm]; simp [hA, hB]
private lemma integral_prod_four_pi_complexGaussian1D {L : ℕ} (n₁ n₂ n₃ n₄ : Fin L) :
    (∫ z : Fin L → ℂ, star (z n₁) * z n₂ * star (z n₃) * z n₄ ∂stdCGPi L) =
    (if n₁ = n₂ ∧ n₃ = n₄ then 1 else 0) + (if n₁ = n₄ ∧ n₂ = n₃ then 1 else 0) := by
  let f : Fin L → ℂ → ℂ := fun n w ↦ (if n == n₁ then star w else 1) *
    (if n == n₂ then w else 1) * (if n == n₃ then star w else 1) * (if n == n₄ then w else 1)
  rw [show (fun z : Fin L → ℂ ↦ star (z n₁) * z n₂ * star (z n₃) * z n₄) = fun z ↦
      ∏ n : Fin L, f n (z n) from funext fun z ↦ by simp only [f, beq_iff_eq,
      Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte],
    integral_fintype_prod_eq_prod]; simp_rw [f, integral_gauss_four_mask]
  exact prod_gaussFourMaskVal_one n₁ n₂ n₃ n₄
private lemma integral_norm_sq_mul_sum_pi_complexGaussian1D {L : ℕ} (a c : Fin L → ℂ) :
    (∫ z : Fin L → ℂ, ‖∑ n : Fin L, a n * z n‖ ^ 2 * ‖∑ n : Fin L, c n * z n‖ ^ 2 ∂stdCGPi L) =
      (∑ n : Fin L, ‖a n‖ ^ 2) * (∑ n : Fin L, ‖c n‖ ^ 2) +
        ‖∑ n : Fin L, star (a n) * c n‖ ^ 2 := by
  have hz := fun j ↦ memLp_eval_stdCGPi L j 4 (by simp)
  let cf (x : (Fin L × Fin L) × (Fin L × Fin L)) :=
    star (a x.1.1) * a x.1.2 * star (c x.2.1) * c x.2.2
  have hint_t x : Integrable (fun z : Fin L → ℂ ↦
      cf x * (star (z x.1.1) * z x.1.2 * star (z x.2.1) * z x.2.2)) (stdCGPi L) :=
    ((integrable_conj_mul_quad (hz x.1.1) (hz x.1.2) (hz x.2.2) (hz x.2.1)).congr
      (ae_of_all _ fun _ ↦ by ring)).const_mul _
  have hrw : (fun z : Fin L → ℂ ↦ ‖∑ n, a n * z n‖ ^ 2 * ‖∑ n, c n * z n‖ ^ 2) = fun z ↦
      (∑ x, cf x * (star (z x.1.1) * z x.1.2 * star (z x.2.1) * z x.2.2)).re := funext fun z ↦ by
    rw [← Complex.ofReal_re (‖_‖ ^ 2 * ‖_‖ ^ 2), Complex.ofReal_mul, ← star_mul_self_eq_norm_sq,
      ← star_mul_self_eq_norm_sq]; simp only [star_sum, star_mul, mul_comm (star (z _))]
    simp_rw [sum_mul_sum_prod]
    exact congrArg Complex.re (Finset.sum_congr rfl fun _ _ ↦ by dsimp only [cf]; ring)
  have hre := integral_re (integrable_finset_sum_aux Finset.univ _ fun x _ ↦ hint_t x)
  simp only [RCLike.re_to_complex] at hre
  rw [hrw, hre, integral_finset_sum_integrable Finset.univ _ fun x _ ↦ hint_t x]
  simp_rw [integral_const_mul, integral_prod_four_pi_complexGaussian1D, mul_add, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have hA1 n₁ : (∑ n₂, ∑ n₃, ∑ n₄, if n₁ = n₂ ∧ n₃ = n₄ then cf ((n₁, n₂), (n₃, n₄)) else 0) =
      ((‖a n₁‖ ^ 2 : ℝ) : ℂ) * ((∑ n, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single n₁ (fun _ _ h ↦ by simp [h.symm]) (by simp)]
    simp only [true_and, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
    rw [Finset.sum_eq_single n₃ (fun _ _ h ↦ by simp [h.symm]) (by simp)]
    simp only [↓reduceIte, cf, ← star_mul_self_eq_norm_sq]; ring
  have hB1 n₁ : (∑ n₂, ∑ n₃, ∑ n₄, if n₁ = n₄ ∧ n₂ = n₃ then cf ((n₁, n₂), (n₃, n₄)) else 0) =
      (star (a n₁) * c n₁) * star (∑ n, star (a n) * c n) := by
    simp only [star_sum, star_mul, star_star, Finset.mul_sum]; refine Finset.sum_congr rfl fun n₂
      _ ↦ ?_; rw [Finset.sum_eq_single n₂ (fun _ _ h ↦ by simp [h.symm]) (by simp),
      Finset.sum_eq_single n₁ (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp [cf]; ring
  simp_rw [hA1, hB1, ← Finset.sum_mul]
  rw [Complex.add_re, mul_comm (∑ n, star (a n) * c n), star_mul_self_eq_norm_sq]
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
private lemma integral_sum_two_pi_complexGaussian1D {L : ℕ} (a b : Fin L → ℂ) :
    (∫ z : Fin L → ℂ, (∑ n : Fin L, star (a n) * star (z n)) * (∑ n : Fin L, b n * z n)
      ∂stdCGPi L) = ∑ n : Fin L, star (a n) * b n := by
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have hint n₁ n₂ : Integrable (fun z : Fin L → ℂ ↦ (star (a n₁) * b n₂) *
      (star (z n₁) * z n₂)) (stdCGPi L) := (((memLp_star_aux (memLp_eval_stdCGPi L n₁ 2
    (by simp))).mul (memLp_eval_stdCGPi L n₂ 2 (by simp))).integrable le_rfl).const_mul _
  simp_rw [sum_mul_sum_prod, Fintype.sum_prod_type, mul_mul_mul_comm]
  rw [integral_finset_sum_integrable Finset.univ _ fun n₁ _ ↦
    integrable_finset_sum_aux Finset.univ _ fun n₂ _ ↦ hint n₁ n₂]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [integral_finset_sum_integrable Finset.univ _ fun n₂ _ ↦ hint n₁ n₂,
    Finset.sum_eq_single n₁ (fun n₂ _ hne ↦ by rw [integral_const_mul, integral_eval_pair_pi
      (fun _ : Fin L ↦ cg1) hne.symm (fun p : ℂ × ℂ ↦ star p.1 * p.2) (by fun_prop),
      integral_prod_mul (f := fun w : ℂ ↦ star w) (g := fun w : ℂ ↦ w),
      integral_star_complexGaussian1D_zero, zero_mul, mul_zero]) (by simp), integral_const_mul,
    integral_eval_pi (fun _ : Fin L ↦ cg1) n₁ (fun w : ℂ ↦ star w * w) (by fun_prop),
    integral_star_mul_self_cg zero_le_one]; simp
private lemma integral_sum_norm_sq_pi_complexGaussian1D (L : ℕ) :
    (∫ z : Fin L → ℂ, ∑ n : Fin L, ‖z n‖ ^ 2 ∂stdCGPi L) = (L : ℝ) := by
  rw [integral_finset_sum_integrable Finset.univ _ fun n _ ↦
    integrable_eval_pi (fun _ : Fin L ↦ cg1) n (integrable_norm_sq_complexGaussian1D 0 1)]
  simp [integral_eval_pi (fun _ : Fin L ↦ cg1) _ (fun w : ℂ ↦ ‖w‖ ^ 2) (by fun_prop),
    integral_norm_sq_complexGaussian1D zero_le_one]
private lemma integral_sum_norm_sq_sq_pi_complexGaussian1D (L : ℕ) :
    (∫ z : Fin L → ℂ, (∑ n : Fin L, ‖z n‖ ^ 2) ^ 2 ∂stdCGPi L) = (L : ℝ) * ((L : ℝ) + 1) := by
  have hint n₁ n₂ := integrable_norm_sq_mul_of_four
    (memLp_eval_stdCGPi L n₁ 4 (by simp)) (memLp_eval_stdCGPi L n₂ 4 (by simp))
  rw [show (fun z : Fin L → ℂ ↦ (∑ n, ‖z n‖ ^ 2) ^ 2) = fun z ↦ ∑ n₁, ∑ n₂, ‖z n₁‖ ^ 2 *
      ‖z n₂‖ ^ 2 from funext fun _ ↦ by rw [sq, sum_mul_sum_prod, Fintype.sum_prod_type],
    integral_finset_sum_integrable Finset.univ _ fun n₁ _ ↦
      integrable_finset_sum_aux Finset.univ _ fun n₂ _ ↦ hint n₁ n₂]
  have hrow n₁ : (∫ z : Fin L → ℂ, ∑ n₂ : Fin L, ‖z n₁‖ ^ 2 * ‖z n₂‖ ^ 2 ∂stdCGPi L) =
      (L : ℝ) + 1 := by
    rw [integral_finset_sum_integrable Finset.univ _ fun n₂ _ ↦ hint n₁ n₂,
      sum_row_diag_offdiag n₁ _ 2 1 (by
        rw [show (fun z : Fin L → ℂ ↦ ‖z n₁‖ ^ 2 * ‖z n₁‖ ^ 2) = fun z ↦ ‖z n₁‖ ^ 4 from
          funext fun _ ↦ by ring, integral_eval_pi (fun _ ↦ cg1) n₁ (fun w : ℂ ↦ ‖w‖ ^ 4)
          (by fun_prop), integral_norm_pow_four_complexGaussian1D_zero zero_le_one]; norm_num)
      (fun n₂ hne ↦ by rw [integral_eval_pair_pi (fun _ ↦ cg1) hne.symm (fun p : ℂ × ℂ ↦
          ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) (by fun_prop), integral_prod_mul (f := fun w : ℂ ↦ ‖w‖ ^ 2)
          (g := fun w : ℂ ↦ ‖w‖ ^ 2), integral_norm_sq_complexGaussian1D zero_le_one, one_mul])]
    ring
  simp [hrow]; ring
private lemma integrable_norm_sq_inner_pi_complexGaussian1D (L : ℕ) :
    Integrable (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ ‖∑ n : Fin L, star (p.1 n) * p.2 n‖ ^ 2)
      ((stdCGPi L).prod (stdCGPi L)) := by
  let e (n : Fin L) := integrable_eval_pi (fun _ : Fin L ↦ cg1) n
    (integrable_norm_sq_complexGaussian1D 0 1)
  refine ((integrable_finset_sum_aux Finset.univ _ fun n _ ↦ (e n).mul_prod (e n)).const_mul
      (L : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by
    simpa [mul_pow] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun n ↦ ‖star (p.1 n) * p.2 n‖))
private lemma integral_norm_sq_inner_pi_complexGaussian1D (L : ℕ) :
    (∫ p : (Fin L → ℂ) × (Fin L → ℂ), ‖∑ n : Fin L, star (p.1 n) * p.2 n‖ ^ 2
      ∂(stdCGPi L).prod (stdCGPi L)) = (L : ℝ) := by
  rw [integral_prod _ (integrable_norm_sq_inner_pi_complexGaussian1D L)]
  simp_rw [show ∀ u : Fin L → ℂ, (∫ v : Fin L → ℂ, ‖∑ n : Fin L, star (u n) * v n‖ ^ 2
      ∂stdCGPi L) = ∑ n : Fin L, ‖u n‖ ^ 2 from fun u ↦ by
    rw [integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one) (fun n ↦ star (u n))]
    simp]
  exact integral_sum_norm_sq_pi_complexGaussian1D L

/-! ### 3. Pure-NLoS (`ρ = 0`, `ε_k = 0`) Finite-`M` Moments -/

private noncomputable def risPh {N : ℕ} (θ θ_hat : Fin N → ℝ) (n : Fin N) : ℂ :=
  Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I)
private noncomputable def risRowSum {N : ℕ} (θ θ_hat : Fin N → ℝ) (Hm hj : Fin N → ℂ) : ℂ :=
  ∑ n : Fin N, Hm n * risPh θ θ_hat n * hj n
private noncomputable def nlosChan (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (d : Fin sys.K → Fin sys.M → ℂ) (j : Fin sys.K) (m : Fin sys.M) : ℂ :=
  (Real.sqrt (sys.ξ j) : ℂ) * d j m +
    (Real.sqrt (sys.ν * sys.μ j) : ℂ) * risRowSum θ q.1 (q.2.1 m) (q.2.2 j)
private abbrev Ris23 (sys : SystemParams) :=
  (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ)
private noncomputable abbrev ris23Meas (sys : SystemParams) : Measure (Ris23 sys) :=
  (risBsNlosMeas sys).prod (userRisNlosMeas sys)
private lemma memLp_risRowSum_ris (sys : SystemParams) (θ : Fin sys.N → ℝ) (j : Fin sys.K)
    (m : Fin sys.M) :
    MemLp (fun q : RisSpace sys ↦ risRowSum θ q.1 (q.2.1 m) (q.2.2 j)) 4 (risMeas sys) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  let _ : ENNReal.HolderTriple ⊤ 4 4 := ⟨by simp⟩
  refine memLp_finset_sum_aux Finset.univ _ fun n _ ↦ ?_
  have hH : MemLp (fun q : RisSpace sys ↦ q.2.1 m n) 8 (risMeas sys) := risMeas_def sys ▸
    risBsNlosMeas_def sys ▸ memLp_comp_measurePreserving
      (measurePreserving_fst.comp measurePreserving_snd) (memLp_pi_pi_entry m n 8 (by simp))
  have hh : MemLp (fun q : RisSpace sys ↦ q.2.2 j n) 8 (risMeas sys) := risMeas_def sys ▸
    userRisNlosMeas_def sys ▸ memLp_comp_measurePreserving
      (measurePreserving_snd.comp measurePreserving_snd) (memLp_pi_pi_entry j n 8 (by simp))
  have he : MemLp (fun q : RisSpace sys ↦ risPh θ q.1 n) ⊤ (risMeas sys) := memLp_top_of_bound
    (by unfold risPh; fun_prop) 1
    (ae_of_all _ fun _ ↦ by rw [risPh, Complex.norm_exp_ofReal_mul_I])
  exact (he.mul (hH.mul hh : MemLp _ 4 (risMeas sys))).ae_eq
    (ae_of_all _ fun q ↦ by dsimp only [Pi.mul_apply]; ring)
private lemma memLp_risRowSum_23 (sys : SystemParams) (θ θ_hat : Fin sys.N → ℝ) (j : Fin sys.K)
    (m : Fin sys.M) :
    MemLp (fun r : Ris23 sys ↦ risRowSum θ θ_hat (r.1 m) (r.2 j)) 4 (ris23Meas sys) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  refine memLp_finset_sum_aux Finset.univ _ fun n _ ↦ ?_
  have hH : MemLp (fun r : Ris23 sys ↦ r.1 m n) 8
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := risBsNlosMeas_def sys ▸
    memLp_comp_measurePreserving measurePreserving_fst (memLp_pi_pi_entry m n 8 (by simp))
  have hh : MemLp (fun r : Ris23 sys ↦ r.2 j n) 8
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := userRisNlosMeas_def sys ▸
    memLp_comp_measurePreserving measurePreserving_snd (memLp_pi_pi_entry j n 8 (by simp))
  exact ((hH.mul hh).const_mul (risPh θ θ_hat n)).ae_eq
    (ae_of_all _ fun r ↦ by dsimp only [risRowSum, Pi.mul_apply]; ring)
private lemma memLp_nlosChan (sys : SystemParams) (θ : Fin sys.N → ℝ) (j : Fin sys.K)
    (m : Fin sys.M) :
    MemLp (fun p : ChanSpace sys ↦ nlosChan sys θ p.1 p.2 j m) 4 (chanMeas sys) :=
  (chanMeas_def sys ▸ directNlosMeas_def sys ▸ (memLp_comp_measurePreserving
    measurePreserving_snd (memLp_pi_pi_entry j m 4 (by simp))).const_mul _).add
    (chanMeas_def sys ▸ (memLp_comp_measurePreserving measurePreserving_fst
      (memLp_risRowSum_ris sys θ j m)).const_mul _)

/-- Pure-NLoS (`ρ = 0`, `ε_k = 0`) expression for `risChannelElem`
(`HWI.tex`, compiled eq. (24)). -/
theorem nlos_risChannelElem_eq (sys : SystemParams) (hvalid : sys.Valid) (hρ : sys.ρ = 0)
    {k : Fin sys.K} (hε : sys.ε k = 0) (θ : Fin sys.N → ℝ) (ω₀ : BaseSample sys) (m : Fin sys.M) :
    risChannelElem sys θ ω₀ k m = (Real.sqrt (sys.ν * sys.μ k) : ℂ) * ∑ n : Fin sys.N,
      ω₀.2.1 m n * Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * ω₀.2.2.1 k n := by
  rw [risChannelElem_eq_sum]; simp only [risBsChannel_apply, userRisChannel_apply, hρ, hε,
    Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_add, div_one, Real.sqrt_one,
    Complex.ofReal_one, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.sqrt_mul hvalid.ν_nonneg]; push_cast; ring

/-- Pure-NLoS (`ρ = 0`, `ε_k = 0`) noise expectation `E^k_{noise}(Θ) = M (ν μ_k N + ξ_k)`
(`HWI.tex`, compiled eqs. (14) & (17)). -/
theorem nlos_expNoise_eq (sys : SystemParams) (hvalid : sys.Valid) (hρ : sys.ρ = 0)
    {k : Fin sys.K} (hε : sys.ε k = 0) (θ : Fin sys.N → ℝ) :
    expNoise sys θ k = (sys.M : ℝ) * (sys.ν * sys.μ k * (sys.N : ℝ) + sys.ξ k) := by
  rw [expNoise_eq sys hvalid θ k]; simp [channelScale_def, hρ, hε]

private lemma integral_risSpace_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (sys : SystemParams)
    (f : (Fin sys.N → ℝ) → (Fin sys.M → Fin sys.N → ℂ) → (Fin sys.K → Fin sys.N → ℂ) → E)
    (g : _ → E) (hf : Integrable (fun q : RisSpace sys ↦ f q.1 q.2.1 q.2.2) (risMeas sys))
    (hf23 : ∀ θ_hat, Integrable (fun r : Ris23 sys ↦ f θ_hat r.1 r.2) (ris23Meas sys))
    (hH : ∀ θ_hat h, (∫ H, f θ_hat H h ∂risBsNlosMeas sys) = g h) :
    (∫ q : RisSpace sys, f q.1 q.2.1 q.2.2 ∂risMeas sys) = ∫ h, g h ∂userRisNlosMeas sys := by
  have h1 θ_hat : (∫ r : Ris23 sys, f θ_hat r.1 r.2 ∂ris23Meas sys) =
      ∫ h, g h ∂userRisNlosMeas sys := by
    rw [integral_prod _ (hf23 θ_hat), integral_integral_swap (hf23 θ_hat)]; simp_rw [hH θ_hat]
  rw [risMeas_def, integral_prod _ (by rw [← risMeas_def]; exact hf)]
  simp_rw [h1, integral_const, probReal_univ, one_smul]
private lemma integral_risSpace_row (sys : SystemParams) (m : Fin sys.M)
    (F : (Fin sys.N → ℝ) → (Fin sys.N → ℂ) → (Fin sys.K → Fin sys.N → ℂ) → ℝ) (g : _ → ℝ)
    (hf : Integrable (fun q : RisSpace sys ↦ F q.1 (q.2.1 m) q.2.2) (risMeas sys))
    (hf23 : ∀ θ_hat, Integrable (fun r : Ris23 sys ↦ F θ_hat (r.1 m) r.2) (ris23Meas sys))
    (hc : ∀ θ_hat h, Continuous fun Hm : Fin sys.N → ℂ ↦ F θ_hat Hm h)
    (hHm : ∀ θ_hat h, (∫ Hm : Fin sys.N → ℂ, F θ_hat Hm h ∂stdCGPi sys.N) = g h) :
    (∫ q : RisSpace sys, F q.1 (q.2.1 m) q.2.2 ∂risMeas sys) = ∫ h, g h ∂userRisNlosMeas sys :=
  integral_risSpace_swap sys (fun θ_hat H h ↦ F θ_hat (H m) h) g hf hf23 fun θ_hat h ↦ by
    rw [risBsNlosMeas_def, integral_eval_pi_row m _ (hc θ_hat h), hHm θ_hat h]
private lemma integral_risSpace_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (sys : SystemParams) {m₁ m₂ : Fin sys.M} (hm : m₁ ≠ m₂)
    (F : (Fin sys.N → ℝ) → (Fin sys.N → ℂ) → (Fin sys.N → ℂ) → (Fin sys.K → Fin sys.N → ℂ) → E)
    (g : _ → E)
    (hf : Integrable (fun q : RisSpace sys ↦ F q.1 (q.2.1 m₁) (q.2.1 m₂) q.2.2) (risMeas sys))
    (hf23 : ∀ θ_hat, Integrable (fun r : Ris23 sys ↦ F θ_hat (r.1 m₁) (r.1 m₂) r.2)
      (ris23Meas sys))
    (hc : ∀ θ_hat h, Continuous fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦ F θ_hat p.1 p.2 h)
    (hHm : ∀ θ_hat h, (∫ p, F θ_hat p.1 p.2 h ∂(stdCGPi sys.N).prod (stdCGPi sys.N)) = g h) :
    (∫ q : RisSpace sys, F q.1 (q.2.1 m₁) (q.2.1 m₂) q.2.2 ∂risMeas sys) =
      ∫ h, g h ∂userRisNlosMeas sys :=
  integral_risSpace_swap sys (fun θ_hat H h ↦ F θ_hat (H m₁) (H m₂) h) g hf hf23 fun θ_hat h ↦ by
    rw [risBsNlosMeas_def, integral_eval_pair_pi (fun _ : Fin sys.M ↦ stdCGPi sys.N) hm _
      (hc θ_hat h).aestronglyMeasurable, hHm θ_hat h]
private lemma norm_risPh {N : ℕ} (θ θ_hat : Fin N → ℝ) (n : Fin N) : ‖risPh θ θ_hat n‖ = 1 := by
  rw [risPh, Complex.norm_exp_ofReal_mul_I]
private lemma risRowSum_mul {N : ℕ} (θ θ_hat : Fin N → ℝ) (Hm hk : Fin N → ℂ) :
    risRowSum θ θ_hat Hm hk = ∑ n, (risPh θ θ_hat n * hk n) * Hm n :=
  Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma risRowSum_conj_mul_eq {N : ℕ} (θ θ_hat : Fin N → ℝ) (h₁ h₂ : Fin N → ℂ) :
    (∑ n, star (risPh θ θ_hat n * h₁ n) * (risPh θ θ_hat n * h₂ n)) =
      ∑ n, star (h₁ n) * h₂ n := Finset.sum_congr rfl fun n _ ↦ by
  rw [star_mul, mul_assoc, ← mul_assoc (star (risPh θ θ_hat n)), star_mul_self_eq_norm_sq,
    norm_risPh]; simp only [one_pow, Complex.ofReal_one, one_mul]
private lemma integral_risRowSum_norm_sq_row {N : ℕ} (θ θ_hat : Fin N → ℝ) (hk : Fin N → ℂ) :
    (∫ Hm : Fin N → ℂ, ‖risRowSum θ θ_hat Hm hk‖ ^ 2 ∂stdCGPi N) = ∑ n : Fin N, ‖hk n‖ ^ 2 := by
  simp_rw [risRowSum_mul, integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_mul, norm_mul, norm_risPh, one_mul]
private lemma integral_risRowSum_pair_prod {N : ℕ} (θ θ_hat : Fin N → ℝ) (hk hi : Fin N → ℂ) :
    (∫ Hm : Fin N → ℂ, star (risRowSum θ θ_hat Hm hk) * risRowSum θ θ_hat Hm hi ∂stdCGPi N) =
      ∑ n : Fin N, star (hk n) * hi n := by
  simp_rw [risRowSum_mul, star_sum, star_mul (risPh θ θ_hat _ * hk _)]
  simp_rw [mul_comm (star (_ : ℂ)) (star (risPh θ θ_hat _ * hk _))]
  rw [integral_sum_two_pi_complexGaussian1D]; exact risRowSum_conj_mul_eq θ θ_hat hk hi
private lemma integral_risRowSum_cross_row {N : ℕ} (θ θ_hat : Fin N → ℝ) (hi hk : Fin N → ℂ) :
    (∫ Hm : Fin N → ℂ, ‖risRowSum θ θ_hat Hm hi‖ ^ 2 * ‖risRowSum θ θ_hat Hm hk‖ ^ 2
      ∂stdCGPi N) = (∑ n, ‖hi n‖ ^ 2) * (∑ n, ‖hk n‖ ^ 2) + ‖∑ n, star (hi n) * hk n‖ ^ 2 := by
  simp_rw [risRowSum_mul, integral_norm_sq_mul_sum_pi_complexGaussian1D, risRowSum_conj_mul_eq]
  simp [norm_risPh]
private lemma integral_risRowSum_sq_ris (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K)
    (m : Fin sys.M) : (∫ q : RisSpace sys, ‖risRowSum θ q.1 (q.2.1 m) (q.2.2 k)‖ ^ 2 ∂risMeas sys)
      = (sys.N : ℝ) := by
  rw [integral_risSpace_row sys m (fun θ_hat Hm h ↦ ‖risRowSum θ θ_hat Hm (h k)‖ ^ 2)
      (fun h ↦ ∑ n : Fin sys.N, ‖h k n‖ ^ 2) (integrable_norm_sq_of_four (memLp_risRowSum_ris
      sys θ k m)) (fun θ_hat ↦ integrable_norm_sq_of_four (memLp_risRowSum_23 sys θ θ_hat k m))
      (fun _ _ ↦ by unfold risRowSum risPh; fun_prop) (fun θ_hat h ↦
      integral_risRowSum_norm_sq_row θ θ_hat (h k)), userRisNlosMeas_def, integral_eval_pi_row k
      (fun hk : Fin sys.N → ℂ ↦ ∑ n, ‖hk n‖ ^ 2) (by fun_prop),
    integral_sum_norm_sq_pi_complexGaussian1D sys.N]
private lemma integral_risRowSum_sq_pair_ris (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) {m₁ m₂ : Fin sys.M} (hm : m₁ ≠ m₂) :
    (∫ q : RisSpace sys, ‖risRowSum θ q.1 (q.2.1 m₁) (q.2.2 k)‖ ^ 2 *
      ‖risRowSum θ q.1 (q.2.1 m₂) (q.2.2 k)‖ ^ 2 ∂risMeas sys) =
      (sys.N : ℝ) * ((sys.N : ℝ) + 1) := by
  rw [integral_risSpace_pair sys hm (fun θ_hat H₁ H₂ h ↦ ‖risRowSum θ θ_hat H₁ (h k)‖ ^ 2 *
        ‖risRowSum θ θ_hat H₂ (h k)‖ ^ 2) (fun h ↦ (∑ n : Fin sys.N, ‖h k n‖ ^ 2) ^ 2)
      (integrable_norm_sq_mul_of_four (memLp_risRowSum_ris sys θ k m₁)
        (memLp_risRowSum_ris sys θ k m₂)) (fun θ_hat ↦ integrable_norm_sq_mul_of_four
        (memLp_risRowSum_23 sys θ θ_hat k m₁) (memLp_risRowSum_23 sys θ θ_hat k m₂))
      (fun _ _ ↦ by unfold risRowSum risPh; fun_prop) (fun θ_hat h ↦ by
        rw [integral_prod_mul (f := fun Hm ↦ ‖risRowSum θ θ_hat Hm (h k)‖ ^ 2)
          (g := fun Hm ↦ ‖risRowSum θ θ_hat Hm (h k)‖ ^ 2), integral_risRowSum_norm_sq_row, sq]),
    userRisNlosMeas_def, integral_eval_pi_row k (fun hk : Fin sys.N → ℂ ↦ (∑ n, ‖hk n‖ ^ 2) ^ 2)
      (by fun_prop), integral_sum_norm_sq_sq_pi_complexGaussian1D sys.N]
private lemma nlos_risElem_cross_gen (sys : SystemParams) (hvalid : sys.Valid) (hρ : sys.ρ = 0)
    (i k : Fin sys.K) (hεi : sys.ε i = 0) (hεk : sys.ε k = 0) (θ : Fin sys.N → ℝ) (m : Fin sys.M)
    : (∫ ω₀, ‖risChannelElem sys θ ω₀ i m‖ ^ 2 * ‖risChannelElem sys θ ω₀ k m‖ ^ 2
      ∂baseMeasure sys) = (if i = k then 2 else 1) *
        sys.ν ^ 2 * sys.μ k * sys.μ i * (sys.N : ℝ) * ((sys.N : ℝ) + 1) := by
  let F (θ_hat : Fin sys.N → ℝ) (Hm : Fin sys.N → ℂ) (h : Fin sys.K → Fin sys.N → ℂ) :=
    ‖risRowSum θ θ_hat Hm (h i)‖ ^ 2 * ‖risRowSum θ θ_hat Hm (h k)‖ ^ 2
  let s (u : Fin sys.N → ℂ) := ∑ n : Fin sys.N, ‖u n‖ ^ 2
  have hint := integrable_norm_sq_mul_of_four
    (memLp_risRowSum_ris sys θ i m) (memLp_risRowSum_ris sys θ k m)
  rw [show (fun ω₀ : BaseSample sys ↦ ‖risChannelElem sys θ ω₀ i m‖ ^ 2 *
      ‖risChannelElem sys θ ω₀ k m‖ ^ 2) = fun ω₀ ↦ (sys.ν * sys.μ i * (sys.ν * sys.μ k)) *
      F ω₀.1 (ω₀.2.1 m) ω₀.2.2.1 from funext fun ω₀ ↦ by
      rw [nlos_risChannelElem_eq sys hvalid hρ hεi θ ω₀ m, nlos_risChannelElem_eq sys hvalid hρ
        hεk θ ω₀ m]; simp only [F, risRowSum, risPh, norm_mul, mul_pow,
        sq_norm_sqrt (mul_nonneg hvalid.ν_nonneg (hvalid.μ_nonneg _))]; ring,
    integral_baseMeasure_ris sys _ (hint.const_mul _).1, integral_const_mul,
    integral_risSpace_row sys m F (fun h ↦ s (h i) * s (h k) + ‖∑ n, star (h i n) * h k n‖ ^ 2)
      hint (fun θ_hat ↦ integrable_norm_sq_mul_of_four (memLp_risRowSum_23 sys θ θ_hat i m)
        (memLp_risRowSum_23 sys θ θ_hat k m)) (fun _ _ ↦ by unfold F risRowSum risPh; fun_prop)
      (fun θ_hat h ↦ integral_risRowSum_cross_row θ θ_hat (h i) (h k)), userRisNlosMeas_def]
  by_cases hik : i = k
  · subst hik; simp_rw [show ∀ h : Fin sys.K → Fin sys.N → ℂ, s (h i) * s (h i) +
      ‖∑ n, star (h i n) * h i n‖ ^ 2 = 2 * s (h i) ^ 2 from fun h ↦ (by
        simp only [s, star_mul_self_eq_norm_sq, ← Complex.ofReal_sum, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring)]
    rw [integral_eval_pi_row i (fun hk ↦ 2 * s hk ^ 2) (by dsimp only [s]; fun_prop),
      integral_const_mul, integral_sum_norm_sq_sq_pi_complexGaussian1D sys.N]; simp; ring
  · have hi_sq : Integrable s (stdCGPi sys.N) := integrable_finset_sum_aux Finset.univ _ fun n _ ↦
      integrable_eval_pi (fun _ : Fin sys.N ↦ cg1) n (integrable_norm_sq_complexGaussian1D 0 1)
    rw [integral_eval_pair_pi (fun _ : Fin sys.K ↦ stdCGPi sys.N) hik (fun p : _ × _ ↦
        s p.1 * s p.2 + ‖∑ n, star (p.1 n) * p.2 n‖ ^ 2) (by dsimp only [s]; fun_prop),
      integral_add (hi_sq.mul_prod hi_sq) (integrable_norm_sq_inner_pi_complexGaussian1D sys.N),
      integral_prod_mul (f := s) (g := s), integral_sum_norm_sq_pi_complexGaussian1D sys.N,
      integral_norm_sq_inner_pi_complexGaussian1D sys.N, ite_eq_right hik]; ring

/-- Pure-NLoS (`ρ = 0`, `ε = 0`) single-antenna fourth-order cross expectation
`E{|g_{i,m}|^2 |g_{k,m}|^2} = nlosSingleAntCross sys k i`. -/
theorem nlos_integral_norm_sq_mul_eq (sys : SystemParams) (hvalid : sys.Valid)
    (hρ : sys.ρ = 0) (k i : Fin sys.K) (hεk : sys.ε k = 0) (hεi : sys.ε i = 0)
    (θ : Fin sys.N → ℝ) (m : Fin sys.M) :
    (∫ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 *
      ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2 ∂baseMeasure sys) = nlosSingleAntCross sys k i := by
  by_cases hik : i = k
  · subst hik; have h4 (x : ℝ) : x ^ 2 * x ^ 2 = x ^ 4 := by ring
    simp_rw [h4, integral_norm_pow_four_combinedChannelVec_decomp sys hvalid θ i m, ← h4,
      nlos_risElem_cross_gen sys hvalid hρ i i hεi hεi θ m,
      integral_norm_sq_risChannelElem sys hvalid θ i m,
      integral_re_risChannelElem_mul_star_direct_sq sys hvalid θ i m, nlosSingleAntCross_def,
      nlosRateLimitA1_def]; simp only [↓reduceIte, channelScale_def, hρ, hεk]; ring
  · rw [integral_norm_sq_mul_combinedChannelVec_decomp sys hvalid θ hik m,
      nlos_risElem_cross_gen sys hvalid hρ i k hεi hεk θ m, ite_eq_right hik,
      integral_norm_sq_risChannelElem sys hvalid θ i m,
      integral_norm_sq_risChannelElem sys hvalid θ k m, nlosSingleAntCross_def, ite_eq_right hik]
    simp only [channelScale_def, hρ, hεi, hεk]; ring

private lemma combinedChannelVec_eq_nlosChan (sys : SystemParams) (hvalid : sys.Valid)
    (hρ : sys.ρ = 0) {j : Fin sys.K} (hε : sys.ε j = 0) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (m : Fin sys.M) : combinedChannelVec sys θ ω₀ j m =
      nlosChan sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) ω₀.2.2.2.1 j m := by
  simp only [nlosChan, combinedChannelVec_eq_direct_add_ris, directChannel_apply,
    nlos_risChannelElem_eq sys hvalid hρ hε θ ω₀, risRowSum, risPh]
private lemma integral_direct_pair_norm_sq_affine {M : ℕ} {m₁ m₂ : Fin M} (hm : m₁ ≠ m₂)
    (b a₁ a₂ : ℂ) : (∫ r : Fin M → ℂ, ‖b * r m₁ + a₁‖ ^ 2 * ‖b * r m₂ + a₂‖ ^ 2 ∂stdCGPi M) =
      (‖a₁‖ ^ 2 + ‖b‖ ^ 2) * (‖a₂‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [integral_eval_pair_pi (fun _ : Fin M ↦ cg1) hm (fun p : ℂ × ℂ ↦ ‖b * p.1 + a₁‖ ^ 2 *
      ‖b * p.2 + a₂‖ ^ 2) (by fun_prop), integral_prod_mul (f := fun z : ℂ ↦ ‖b * z + a₁‖ ^ 2)
      (g := fun z : ℂ ↦ ‖b * z + a₂‖ ^ 2)]
  simp_rw [add_comm (b * _), integral_norm_sq_const_add_mul_complexGaussian1D _ _ zero_le_one,
    one_mul]
private lemma integral_norm_sq_diff_antennas_nlos (sys : SystemParams) (hvalid : sys.Valid)
    (hρ : sys.ρ = 0) {k : Fin sys.K} (hε : sys.ε k = 0) (θ : Fin sys.N → ℝ)
    {m₁ m₂ : Fin sys.M} (hm : m₁ ≠ m₂) :
    (∫ ω₀, ‖combinedChannelVec sys θ ω₀ k m₁‖ ^ 2 *
      ‖combinedChannelVec sys θ ω₀ k m₂‖ ^ 2 ∂baseMeasure sys) = nlosRateLimitA1 sys k := by
  let R (m : Fin sys.M) (q : RisSpace sys) := ‖risRowSum θ q.1 (q.2.1 m) (q.2.2 k)‖ ^ 2
  simp_rw [combinedChannelVec_eq_nlosChan sys hvalid hρ hε θ]
  rw [integral_baseMeasure_ris_dir sys (fun q d ↦ ‖nlosChan sys θ q d k m₁‖ ^ 2 *
      ‖nlosChan sys θ q d k m₂‖ ^ 2) (integrable_norm_sq_mul_of_four (memLp_nlosChan sys θ k m₁)
      (memLp_nlosChan sys θ k m₂))]
  have hstep_d (q : RisSpace sys) : (∫ d : Fin sys.K → Fin sys.M → ℂ,
      ‖nlosChan sys θ q d k m₁‖ ^ 2 * ‖nlosChan sys θ q d k m₂‖ ^ 2 ∂directNlosMeas sys) =
      ((sys.ν * sys.μ k) ^ 2 * (R m₁ q * R m₂ q) + (sys.ν * sys.μ k * sys.ξ k) *
        (R m₁ q + R m₂ q)) + sys.ξ k ^ 2 := by
    dsimp only [nlosChan, R]; rw [directNlosMeas_def, integral_eval_pi (fun _ : Fin sys.K ↦
        stdCGPi sys.M) k (fun r : Fin sys.M → ℂ ↦ ‖_ * r m₁ + _‖ ^ 2 * ‖_ * r m₂ + _‖ ^ 2)
        (by fun_prop), integral_direct_pair_norm_sq_affine hm]
    simp only [norm_mul, mul_pow, sq_norm_sqrt (hvalid.ξ_nonneg k),
      sq_norm_sqrt (mul_nonneg hvalid.ν_nonneg (hvalid.μ_nonneg k))]; ring
  simp_rw [hstep_d]
  have hm_i := fun m ↦ integrable_norm_sq_of_four (memLp_risRowSum_ris sys θ k m)
  have h12 : Integrable (fun q : RisSpace sys ↦ (sys.ν * sys.μ k) ^ 2 * (R m₁ q * R m₂ q))
      (risMeas sys) := (integrable_norm_sq_mul_of_four (memLp_risRowSum_ris sys θ k m₁)
    (memLp_risRowSum_ris sys θ k m₂)).const_mul _
  have hs : Integrable (fun q : RisSpace sys ↦ (sys.ν * sys.μ k * sys.ξ k) *
      (R m₁ q + R m₂ q)) (risMeas sys) := ((hm_i m₁).add (hm_i m₂)).const_mul _
  have h12s : Integrable (fun q : RisSpace sys ↦ (sys.ν * sys.μ k) ^ 2 * (R m₁ q * R m₂ q) +
      (sys.ν * sys.μ k * sys.ξ k) * (R m₁ q + R m₂ q)) (risMeas sys) := h12.add hs
  rw [integral_add h12s (integrable_const _), integral_add h12 hs, integral_const_mul,
    integral_const_mul, integral_add (hm_i m₁) (hm_i m₂), integral_const, probReal_univ,
    one_smul]; dsimp only [R]; rw [integral_risRowSum_sq_pair_ris sys θ k hm,
    integral_risRowSum_sq_ris sys θ k m₁, integral_risRowSum_sq_ris sys θ k m₂,
    nlosRateLimitA1_def]; ring

/-- Pure-NLoS (`ρ = 0`, `ε_k = 0`) signal expectation `E^k_{signal}(Θ) = (M^2 + M) A_1`
(`HWI.tex`, compiled eqs. (12) & (17)). -/
theorem nlos_expSignal_eq (sys : SystemParams) (hvalid : sys.Valid)
    (hρ : sys.ρ = 0) {k : Fin sys.K} (hε : sys.ε k = 0) (θ : Fin sys.N → ℝ) :
    expSignal sys θ k = ((sys.M : ℝ) ^ 2 + (sys.M : ℝ)) * nlosRateLimitA1 sys k := by
  rw [expSignal_def]; let g := combinedChannelVec sys θ
  have hint := fun m₁ m₂ : Fin sys.M ↦ integrable_norm_sq_mul_of_four
    (memLp_combinedChannelVec_base sys θ k m₁) (memLp_combinedChannelVec_base sys θ k m₂)
  rw [show (fun ω₀ ↦ (∑ m, ‖g ω₀ k m‖ ^ 2) ^ 2) = fun ω₀ ↦ ∑ m₁, ∑ m₂, ‖g ω₀ k m₁‖ ^ 2 *
      ‖g ω₀ k m₂‖ ^ 2 from funext fun _ ↦ by rw [sq, sum_mul_sum_prod, Fintype.sum_prod_type],
    integral_finset_sum_integrable Finset.univ _ fun m₁ _ ↦
      integrable_finset_sum_aux Finset.univ _ fun m₂ _ ↦ hint m₁ m₂]
  have hrow m₁ : (∫ ω₀, ∑ m₂ : Fin sys.M, ‖g ω₀ k m₁‖ ^ 2 * ‖g ω₀ k m₂‖ ^ 2 ∂baseMeasure sys) =
      ((sys.M : ℝ) + 1) * nlosRateLimitA1 sys k := by
    rw [integral_finset_sum_integrable Finset.univ _ fun m₂ _ ↦ hint m₁ m₂,
      sum_row_diag_offdiag m₁ _ (2 * nlosRateLimitA1 sys k) (nlosRateLimitA1 sys k) (by
        rw [nlos_integral_norm_sq_mul_eq sys hvalid hρ k k hε hε θ m₁, nlosSingleAntCross_def]
        simp only [↓reduceIte])
      (fun m₂ hm₂ ↦ integral_norm_sq_diff_antennas_nlos sys hvalid hρ hε θ hm₂.symm)]; ring
  rw [Finset.sum_congr rfl fun m₁ _ ↦ hrow m₁, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integral_direct_pair_affine {M : ℕ} {m₁ m₂ : Fin M} (hm : m₁ ≠ m₂) (b a₁ a₂ : ℂ) :
    (∫ r : Fin M → ℂ, star (b * r m₁ + a₁) * (b * r m₂ + a₂) ∂stdCGPi M) = star a₁ * a₂ := by
  have h1 a : (∫ z : ℂ, b * z + a ∂cg1) = a := by
    rw [integral_add ((integrable_id_complexGaussian1D_zero 1).const_mul _) (integrable_const _),
      integral_const_mul, integral_id_complexGaussian1D, mul_zero, zero_add]; simp
  have h2 a : (∫ z : ℂ, star (b * z + a) ∂cg1) = star a := by
    rw [show (fun z ↦ star (b * z + a)) = fun z ↦ starRingEnd ℂ (b * z + a) from rfl,
      integral_conj, h1 a]; rfl
  rw [integral_eval_pair_pi (fun _ : Fin M ↦ cg1) hm (fun p : ℂ × ℂ ↦ star (b * p.1 + a₁) *
      (b * p.2 + a₂)) (by fun_prop), integral_prod_mul (f := fun z ↦ star (b * z + a₁))
      (g := fun z ↦ b * z + a₂), h2, h1]
private lemma integral_cross_diff_antennas_nlos (sys : SystemParams) (hvalid : sys.Valid)
    (hρ : sys.ρ = 0) {k i : Fin sys.K} (hki : k ≠ i) (hεk : sys.ε k = 0) (hεi : sys.ε i = 0)
    (θ : Fin sys.N → ℝ) {m₁ m₂ : Fin sys.M} (hm : m₁ ≠ m₂) :
    (∫ ω₀, (star (combinedChannelVec sys θ ω₀ k m₁) * combinedChannelVec sys θ ω₀ i m₁ *
      (combinedChannelVec sys θ ω₀ k m₂ * star (combinedChannelVec sys θ ω₀ i m₂))).re
      ∂baseMeasure sys) = nlosRateLimitA2 sys k i := by
  let g := combinedChannelVec sys θ
  let F (p : ChanSpace sys) := star (nlosChan sys θ p.1 p.2 k m₁) * nlosChan sys θ p.1 p.2 i m₁
    * (nlosChan sys θ p.1 p.2 k m₂ * star (nlosChan sys θ p.1 p.2 i m₂))
  have hint_F := integrable_conj_mul_quad (memLp_nlosChan sys θ k m₁) (memLp_nlosChan sys θ i m₁)
    (memLp_nlosChan sys θ k m₂) (memLp_nlosChan sys θ i m₂)
  have hrew : (fun ω₀ ↦ star (g ω₀ k m₁) * g ω₀ i m₁ * (g ω₀ k m₂ * star (g ω₀ i m₂))) =
      fun ω₀ ↦ F ((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1) := funext fun ω₀ ↦ by
    simp only [F, g, combinedChannelVec_eq_nlosChan sys hvalid hρ hεk θ,
      combinedChannelVec_eq_nlosChan sys hvalid hρ hεi θ]
  have hc_val : (∫ ω₀, F ((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1) ∂baseMeasure sys) =
      (nlosRateLimitA2 sys k i : ℂ) := by
    rw [integral_measurePreserving (measurePreserving_chan sys) (by fun_prop) F hint_F.1,
      chanMeas_def, integral_prod _ (by rw [← chanMeas_def]; exact hint_F)]
    let r (q : RisSpace sys) j m := risRowSum θ q.1 (q.2.1 m) (q.2.2 j)
    have hstep_d (q : RisSpace sys) : (∫ d, F (q, d) ∂directNlosMeas sys) =
        (((sys.ν * sys.μ k : ℝ) : ℂ) * ((sys.ν * sys.μ i : ℝ) : ℂ)) *
          ((star (r q k m₁) * r q i m₁) * (r q k m₂ * star (r q i m₂))) := by
      let c j := (Real.sqrt (sys.ν * sys.μ j) : ℂ)
      let blk j a b (w : Fin sys.M → ℂ) := star ((Real.sqrt (sys.ξ j) : ℂ) * w a + c j * r q j a)
        * ((Real.sqrt (sys.ξ j) : ℂ) * w b + c j * r q j b)
      have hsq j : star (c j) * c j = ((sys.ν * sys.μ j : ℝ) : ℂ) := by
        rw [star_mul_self_eq_norm_sq,
          sq_norm_sqrt (mul_nonneg hvalid.ν_nonneg (hvalid.μ_nonneg _))]
      rw [show (fun d ↦ F (q, d)) = fun d ↦ blk k m₁ m₂ (d k) * blk i m₂ m₁ (d i) from
          funext fun d ↦ by simp only [F, blk, nlosChan, c, r]; ring, directNlosMeas_def,
        integral_eval_pair_pi (fun _ : Fin sys.K ↦ stdCGPi sys.M) hki (fun w : (Fin sys.M → ℂ)
          × (Fin sys.M → ℂ) ↦ blk k m₁ m₂ w.1 * blk i m₂ m₁ w.2) (by dsimp only [blk]; fun_prop),
        integral_prod_mul (f := blk k m₁ m₂) (g := blk i m₂ m₁)]
      simp only [blk, integral_direct_pair_affine hm, integral_direct_pair_affine hm.symm]
      rw [← hsq k, ← hsq i]; simp only [star_mul]; ring
    simp_rw [hstep_d]; dsimp only [r]
    have hR := memLp_risRowSum_ris sys θ; have h23 θ_hat := memLp_risRowSum_23 sys θ θ_hat
    rw [integral_const_mul, integral_risSpace_pair sys hm (fun θ_hat H₁ H₂ h ↦
        (star (risRowSum θ θ_hat H₁ (h k)) * risRowSum θ θ_hat H₁ (h i)) *
          (risRowSum θ θ_hat H₂ (h k) * star (risRowSum θ θ_hat H₂ (h i))))
      (fun h ↦ ((‖∑ n : Fin sys.N, star (h k n) * h i n‖ ^ 2 : ℝ) : ℂ))
      (integrable_conj_mul_quad (hR k m₁) (hR i m₁) (hR k m₂) (hR i m₂))
      (fun θ_hat ↦ integrable_conj_mul_quad (h23 θ_hat k m₁) (h23 θ_hat i m₁)
        (h23 θ_hat k m₂) (h23 θ_hat i m₂)) (fun _ _ ↦ by unfold risRowSum risPh; fun_prop)
      (fun θ_hat h ↦ by let R Hm j := risRowSum θ θ_hat Hm (h j); rw [integral_prod_mul
        (f := fun Hm ↦ star (R Hm k) * R Hm i) (g := fun Hm ↦ R Hm k * star (R Hm i)),
        show (fun Hm ↦ R Hm k * star (R Hm i)) = fun Hm ↦ starRingEnd ℂ (star (R Hm k) * R Hm i)
          from funext fun _ ↦ by simp [mul_comm], integral_conj, integral_risRowSum_pair_prod,
        ← Complex.star_def, mul_comm, star_mul_self_eq_norm_sq]), userRisNlosMeas_def,
      integral_eval_pair_pi (fun _ : Fin sys.K ↦ stdCGPi sys.N) hki (fun p : (Fin sys.N → ℂ) ×
        (Fin sys.N → ℂ) ↦ ((‖∑ n : Fin sys.N, star (p.1 n) * p.2 n‖ ^ 2 : ℝ) : ℂ)) (by fun_prop),
      integral_complex_ofReal, integral_norm_sq_inner_pi_complexGaussian1D sys.N,
      nlosRateLimitA2_def]; push_cast; ring
  have hint_base : Integrable (fun ω₀ ↦ star (g ω₀ k m₁) * g ω₀ i m₁ *
      (g ω₀ k m₂ * star (g ω₀ i m₂))) (baseMeasure sys) :=
    hrew ▸ (measurePreserving_chan sys).integrable_comp_of_integrable hint_F
  have hre := integral_re hint_base; simp only [RCLike.re_to_complex] at hre
  exact hre.trans (by rw [hrew, hc_val, Complex.ofReal_re])

/-- Pure-NLoS (`ρ = 0`, `ε = 0`) inter-user interference expectation `E^{k,i}_{interf}(Θ)`
(`HWI.tex`, compiled eqs. (13) & (17)). -/
theorem nlos_expInterf_eq (sys : SystemParams) (hvalid : sys.Valid)
    (hρ : sys.ρ = 0) {k i : Fin sys.K} (hki : k ≠ i)
    (hεk : sys.ε k = 0) (hεi : sys.ε i = 0) (θ : Fin sys.N → ℝ) :
    expInterf sys θ k i = (sys.M : ℝ) ^ 2 * nlosRateLimitA2 sys k i + (sys.M : ℝ) *
      (sys.ν ^ 2 * sys.μ k * sys.μ i * (sys.N : ℝ) ^ 2 + sys.ν * sys.μ i * sys.ξ k * (sys.N : ℝ)
        + sys.ν * sys.μ k * sys.ξ i * (sys.N : ℝ) + sys.ξ i * sys.ξ k) := by
  rw [expInterf_def]; let g := combinedChannelVec sys θ
  have hint m₁ m₂ : Integrable (fun ω₀ ↦ (star (g ω₀ k m₁) * g ω₀ i m₁ *
      (g ω₀ k m₂ * star (g ω₀ i m₂))).re) (baseMeasure sys) := by
    simpa only [RCLike.re_to_complex] using (integrable_conj_mul_quad
      (memLp_combinedChannelVec_base sys θ k m₁) (memLp_combinedChannelVec_base sys θ i m₁)
      (memLp_combinedChannelVec_base sys θ k m₂) (memLp_combinedChannelVec_base sys θ i m₂)).re
  rw [show (fun ω₀ ↦ ‖∑ m, star (g ω₀ k m) * g ω₀ i m‖ ^ 2) = fun ω₀ ↦ ∑ m₁, ∑ m₂,
      (star (g ω₀ k m₁) * g ω₀ i m₁ * (g ω₀ k m₂ * star (g ω₀ i m₂))).re from funext fun ω₀ ↦ by
      rw [← Complex.ofReal_re (‖_‖ ^ 2), ← star_mul_self_eq_norm_sq, mul_comm, star_sum,
        Finset.sum_mul, Complex.re_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_mul, star_star]; ring_nf,
    integral_finset_sum_integrable Finset.univ _ fun m₁ _ ↦
      integrable_finset_sum_aux Finset.univ _ fun m₂ _ ↦ hint m₁ m₂]
  have hrow m₁ : (∫ ω₀, ∑ m₂ : Fin sys.M, (star (g ω₀ k m₁) * g ω₀ i m₁ *
      (g ω₀ k m₂ * star (g ω₀ i m₂))).re ∂baseMeasure sys) = (sys.M : ℝ) * nlosRateLimitA2 sys k i
      + (nlosSingleAntCross sys k i - nlosRateLimitA2 sys k i) := by
    have hdiag : (fun ω₀ ↦ (star (g ω₀ k m₁) * g ω₀ i m₁ * (g ω₀ k m₁ * star (g ω₀ i m₁))).re) =
        fun ω₀ ↦ ‖g ω₀ i m₁‖ ^ 2 * ‖g ω₀ k m₁‖ ^ 2 := funext fun ω₀ ↦ by
      rw [← Complex.ofReal_re (‖_‖ ^ 2 * ‖_‖ ^ 2), Complex.ofReal_mul, ← star_mul_self_eq_norm_sq,
        ← star_mul_self_eq_norm_sq]; exact congrArg Complex.re (by ring)
    rw [integral_finset_sum_integrable Finset.univ _ fun m₂ _ ↦ hint m₁ m₂,
      sum_row_diag_offdiag m₁ _ (nlosSingleAntCross sys k i) (nlosRateLimitA2 sys k i)
        (by rw [hdiag, nlos_integral_norm_sq_mul_eq sys hvalid hρ k i hεk hεi θ m₁])
        (fun m₂ hm₂ ↦ integral_cross_diff_antennas_nlos sys hvalid hρ hki hεk hεi θ hm₂.symm)]
  rw [Finset.sum_congr rfl fun m₁ _ ↦ hrow m₁, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, nlosSingleAntCross_def, ite_eq_right hki.symm,
    nlosRateLimitA2_def]; ring

/-- Pure-NLoS (`ρ = 0`, `ε = 0`) exact HWI power expectation `E^k_{hwi}(Θ)`
(`HWI.tex`, compiled eq. (15)). -/
theorem nlos_expHwi_eq (sys : SystemParams) (hvalid : sys.Valid) (hρ : sys.ρ = 0) {k : Fin sys.K}
    (hε : ∀ j, sys.ε j = 0) (θ : Fin sys.N → ℝ) : expHwi sys θ k =
    sys.k_u * ((∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i) +
      sys.p k * expSignal sys θ k) + (1 + sys.k_u) * sys.k_b * (sys.M : ℝ) *
      ∑ i : Fin sys.K, sys.p i * nlosSingleAntCross sys k i := by
  rw [expHwi_eq sys hvalid θ k]
  simp_rw [fun i ↦ nlos_integral_norm_sq_mul_eq sys hvalid hρ k i (hε k) (hε i) θ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_left_comm (sys.p _) (sys.M : ℝ), ← Finset.mul_sum]; ring

/-! ### 4. Power-Scaling Limit (`HWI.tex`, compiled eq. (17) ``) -/

/-- Strict positivity of the asymptotic pure-NLoS rate limit `R_k^∞` (`HWI.tex`, line 295). -/
theorem nlosAsymptoticRate_pos (sys : SystemParams) {p : ℝ} (hp : 0 < p) (k : Fin sys.K)
    (hA1 : 0 < nlosRateLimitA1 sys k) (hden : 0 < p * (1 + sys.k_u) *
      (∑ i ∈ Finset.univ.erase k, nlosRateLimitA2 sys k i) + p * sys.k_u * nlosRateLimitA1 sys k +
      nlosRateLimitA3 sys k * sys.σSq) : 0 < nlosAsymptoticRate sys p k := by
  rw [nlosAsymptoticRate_def]; exact Real.logb_pos (by norm_num)
    (lt_add_of_pos_right 1 (div_pos (mul_pos hp hA1) hden))

/-- Under `ρ = 0`, `ε = 0`, and `p_k = p / M`, the achievable rate `R_k` converges to
`nlosAsymptoticRate sys p k` as `M → ∞` (`HWI.tex`, compiled eq. (17) ``). -/
theorem tendsto_achievableRate_nlos_powerScaling (sys : SystemParams) (hvalid : sys.Valid)
    (hρ : sys.ρ = 0) (hε : ∀ j, sys.ε j = 0) {p : ℝ} (hp : 0 ≤ p) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (hden : 0 < p * (1 + sys.k_u) *
      (∑ i ∈ Finset.univ.erase k, nlosRateLimitA2 sys k i) + p * sys.k_u * nlosRateLimitA1 sys k +
      nlosRateLimitA3 sys k * sys.σSq) : Tendsto (fun M : ℕ ↦ achievableRate
      (sysWithAntennas sys M (fun _ ↦ p / (M : ℝ))) θ k) atTop
      (nhds (nlosAsymptoticRate sys p k)) := by
  let A1 := nlosRateLimitA1 sys k; let A2s := ∑ i ∈ Finset.univ.erase k, nlosRateLimitA2 sys k i
  let A3 := nlosRateLimitA3 sys k; let Xs := ∑ i : Fin sys.K, nlosSingleAntCross sys k i
  let Cs := ∑ i ∈ Finset.univ.erase k, (sys.ν ^ 2 * sys.μ k * sys.μ i * (sys.N : ℝ) ^ 2 +
    sys.ν * sys.μ i * sys.ξ k * (sys.N : ℝ) + sys.ν * sys.μ k * sys.ξ i * (sys.N : ℝ) +
    sys.ξ i * sys.ξ k)
  let num (M : ℕ) := p * (1 + (M : ℝ)⁻¹) * A1
  let den (M : ℕ) := (1 + sys.k_u) * (p * A2s + (M : ℝ)⁻¹ * (p * Cs)) +
    sys.k_u * (p * (1 + (M : ℝ)⁻¹) * A1) + (M : ℝ)⁻¹ * ((1 + sys.k_u) * sys.k_b * p * Xs) +
    A3 * sys.σSq
  have hev : ∀ᶠ M : ℕ in atTop, achievableRate (sysWithAntennas sys M (fun _ ↦ p / (M : ℝ))) θ k
      = Real.logb 2 (1 + num M / den M) := eventually_atTop.mpr ⟨1, fun M hM ↦ by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let pf : Fin sys.K → ℝ := fun _ ↦ p / (M : ℝ)
    have hvM : ({ sys with M := M, p := pf } : SystemParams).Valid :=
      sysWithAntennas_valid hvalid M fun _ ↦ div_nonneg hp (Nat.cast_nonneg M)
    dsimp only [sysWithAntennas]
    rw [achievableRate_def { sys with M := M, p := pf } θ k, nlos_expHwi_eq _ hvM hρ hε θ,
      nlos_expNoise_eq _ hvM hρ (hε k) θ, nlos_expSignal_eq _ hvM hρ (hε k) θ]; dsimp only [pf]
    have hsumX : (M : ℝ) * ∑ i : Fin sys.K, p / (M : ℝ) *
        nlosSingleAntCross { sys with M := M, p := pf } k i = p * Xs := by
      simp only [Xs, Finset.mul_sum, show ∀ i, nlosSingleAntCross { sys with M := M, p := pf } k i
        = nlosSingleAntCross sys k i from fun _ ↦ rfl]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hM0]
    have hsumI : (∑ i ∈ Finset.univ.erase k, p / (M : ℝ) * expInterf { sys with M := M, p := pf }
        θ k i) = (M : ℝ) * (p * A2s) + p * Cs := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [nlos_expInterf_eq _ hvM hρ
        (Finset.mem_erase.mp hi).1.symm (hε k) (hε i) θ, show nlosRateLimitA2
        { sys with M := M, p := pf } k i = nlosRateLimitA2 sys k i from rfl]]
      dsimp only [A2s, Cs]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hM0]
    rw [show nlosRateLimitA1 { sys with M := M, p := pf } k = A1 from rfl,
      mul_assoc ((1 + sys.k_u) * sys.k_b) (M : ℝ), hsumX, hsumI,
      ← mul_div_mul_left (num M) (den M) hM0]
    congr 3 <;> [(dsimp only [num]; field_simp [hM0]; try ring);
      (dsimp only [den]; rw [show A3 = sys.ν * sys.μ k * (sys.N : ℝ) + sys.ξ k from
        nlosRateLimitA3_def sys k]; field_simp [hM0]; ring)]⟩
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hnum_t : Tendsto num atTop (nhds (p * A1)) := by
    simpa [num] using ((tendsto_const_nhds (x := (1 : ℝ)).add hinv).const_mul p).mul_const A1
  have hden_t : Tendsto den atTop (nhds (p * (1 + sys.k_u) * A2s + p * sys.k_u * A1 +
      A3 * sys.σSq)) := by
    have h1 := ((hinv.mul_const (p * Cs)).const_add (p * A2s)).const_mul (1 + sys.k_u)
    simpa [den, num, add_zero, zero_mul, mul_left_comm, mul_comm, mul_assoc] using
      ((h1.add (hnum_t.const_mul sys.k_u)).add (hinv.mul_const ((1 + sys.k_u) * sys.k_b * p *
        Xs))).add_const (A3 * sys.σSq)
  have hrat := tendsto_const_nhds (x := (1 : ℝ)).add (hnum_t.div hden_t (ne_of_gt hden))
  have hA1_nn : 0 ≤ A1 := by
    have := hvalid.ν_nonneg; have := hvalid.μ_nonneg k; have := hvalid.ξ_nonneg k
    dsimp only [A1]; rw [nlosRateLimitA1_def]; positivity
  have hpos : 0 < 1 + p * A1 / (p * (1 + sys.k_u) * A2s + p * sys.k_u * A1 + A3 * sys.σSq) :=
    lt_add_of_lt_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hp hA1_nn) hden.le)
  rw [nlosAsymptoticRate_def]; simp_rw [Real.logb]
  exact (((Real.continuousAt_log (ne_of_gt hpos)).tendsto.comp hrat).div_const _).congr'
    (hev.mono fun _ h ↦ h.symm)

end

end Papers.arxiv_2110_06439
