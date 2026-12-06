module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Jian Chen, Yuanwei Liu,
   Qingqing Wu, Bingtao He, Long Yang, "On the Secrecy Design of STAR-RIS assisted Uplink NOMA
   Networks", arXiv:2111.02642 (v1), https://arxiv.org/abs/2111.02642. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02642.SampleNetwork
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Matrix.Diagonal
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Exact Statistical-CSI Secrecy Outage Probability Derivation

Formalization of the normalized wiretap random variables $\xi_{\mathrm{E},\mathrm{I}}$ and
$\xi_{\mathrm{E},\mathrm{O}}$, rotated planar Gaussian coordinates and orthogonality, conjugation
invariance of $\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$, complex Gaussian and exponential laws of
$\xi_{\mathrm{E},\rho}$ and $|\xi_{\mathrm{E},\rho}|^2$, exact integral and closed-form SOP
formulas, and the strict order-isomorphism with the surrogates $\varsigma_{\mathrm{I}},
\varsigma_{\mathrm{O}}$.

## Main declarations

- `Papers.arxiv_2111_02642.xiElemI`, `Papers.arxiv_2111_02642.xiI`,
  `Papers.arxiv_2111_02642.xiO`, `Papers.arxiv_2111_02642.eveChannelI_legChannel_eq`,
  `Papers.arxiv_2111_02642.eveSnrI_legChannel_eq`,
  `Papers.arxiv_2111_02642.eveChannelO_legChannel_eq`,
  `Papers.arxiv_2111_02642.eveSnrO_legChannel_eq`: normalized wiretap sums and channel/SNR links.
- `Papers.arxiv_2111_02642.tildeP`, `Papers.arxiv_2111_02642.tildeQ`,
  `Papers.arxiv_2111_02642.gaussA`, `Papers.arxiv_2111_02642.gaussB`,
  `Papers.arxiv_2111_02642.coord_mul_eq_gaussAB`, `Papers.arxiv_2111_02642.xiElemI_eq_gaussAB`,
  `Papers.arxiv_2111_02642.linear_comb_gaussAB`,
  `Papers.arxiv_2111_02642.tildeP_sq_add_tildeQ_sq`,
  `Papers.arxiv_2111_02642.integral_gaussA_mul_gaussB`: planar Gaussian coordinate identities.
- `Papers.arxiv_2111_02642.map_star_properComplexGaussianMeasure_one`,
  `Papers.arxiv_2111_02642.fadingWeightI`, `Papers.arxiv_2111_02642.fadingWeightO`,
  `Papers.arxiv_2111_02642.map_xiI_properComplexGaussianMeasure`,
  `Papers.arxiv_2111_02642.map_xiO_properComplexGaussianMeasure`,
  `Papers.arxiv_2111_02642.map_normSq_xiI_properComplexGaussianMeasure`,
  `Papers.arxiv_2111_02642.map_normSq_xiO_properComplexGaussianMeasure`: complex Gaussian and
  exponential laws.
- `Papers.arxiv_2111_02642.sopEventI_eq`, `Papers.arxiv_2111_02642.sopI_eq_integral`,
  `Papers.arxiv_2111_02642.sopI_eq_exp`, `Papers.arxiv_2111_02642.sopEventO_eq`,
  `Papers.arxiv_2111_02642.sopO_eq_integral`, `Papers.arxiv_2111_02642.sopO_eq_exp`,
  `Papers.arxiv_2111_02642.IsStatCsiFeasible.sopI_and_sopO_eq_exp`,
  `Papers.arxiv_2111_02642.sopSurrogateI`, `Papers.arxiv_2111_02642.sopSurrogateO`,
  `Papers.arxiv_2111_02642.maxSop_le_maxSop_iff_surrogate`: exact SOP expressions and surrogate
  order-isomorphism.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`):

- Section IV-A (`STAR_NOMA_PLS_arxiv.tex:542-578`, eqs. `(32)`–`(35)`): `xiElemI`, `xiI`, `xiO`,
  `tildeP`, `tildeQ`, `gaussA`, `gaussB`, `coord_mul_eq_gaussAB`, `linear_comb_gaussAB`,
  `tildeP_sq_add_tildeQ_sq`, `integral_gaussA_mul_gaussB`, `fadingWeightI`, `fadingWeightO`,
  `sopEventI_eq`, `sopI_eq_integral`, `sopI_eq_exp`, `sopEventO_eq`, `sopO_eq_integral`,
  `sopO_eq_exp`, `IsStatCsiFeasible.sopI_and_sopO_eq_exp`.
- Section IV-B (`STAR_NOMA_PLS_arxiv.tex:612-619`, surrogate $\varsigma_\rho$ in `(36a)`):
  `sopSurrogateI`, `sopSurrogateO`, `sopI_eq_exp_surrogate`, `sopO_eq_exp_surrogate`,
  `maxSop_le_maxSop_iff_surrogate`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal ComplexOrder
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2111_02642

/-! ### Normalized wiretap channel variables and rotated planar Gaussian coordinates -/

section WiretapVariables

variable {M N : ℕ}

/-- Single-element normalized indoor wiretap term $\xi_{\mathrm{E},\mathrm{I}}^n =
\tilde{h}_{\mathrm{E},\mathrm{S}_n}^* \sqrt{\beta^{\mathrm{t}}_n} e^{j \theta^{\mathrm{t}}_n}
\tilde{h}_{\mathrm{I},\mathrm{S}_n}$. -/
def xiElemI (S : StarRisSurface N) (hTildeI hE : Fin N → ℂ) (n : Fin N) : ℂ :=
  star (hE n) * (S.vecT n * hTildeI n)

/-- Definitional unfolding of `xiElemI`. -/
theorem xiElemI_def (S : StarRisSurface N) (hTildeI hE : Fin N → ℂ) (n : Fin N) :
    xiElemI S hTildeI hE n = star (hE n) * (S.vecT n * hTildeI n) := by rfl

/-- Normalized indoor wiretap channel sum $\xi_{\mathrm{E},\mathrm{I}} = \sum_n
\xi_{\mathrm{E},\mathrm{I}}^n$. -/
def xiI (S : StarRisSurface N) (hTildeI hE : Fin N → ℂ) : ℂ :=
  ∑ n : Fin N, xiElemI S hTildeI hE n

/-- Definitional unfolding of `xiI`. -/
theorem xiI_def (S : StarRisSurface N) (hTildeI hE : Fin N → ℂ) :
    xiI S hTildeI hE = ∑ n : Fin N, xiElemI S hTildeI hE n := by rfl

/-- Normalized outdoor wiretap channel sum $\xi_{\mathrm{E},\mathrm{O}} = \sum_n
\tilde{h}_{\mathrm{E},\mathrm{S}_n}^* \sqrt{\beta^{\mathrm{r}}_n} e^{j \theta^{\mathrm{r}}_n}
\tilde{h}_{\mathrm{O},\mathrm{S}_n}$. -/
def xiO (S : StarRisSurface N) (hTildeO hE : Fin N → ℂ) : ℂ :=
  ∑ n : Fin N, star (hE n) * (S.vecR n * hTildeO n)

/-- Definitional unfolding of `xiO`. -/
theorem xiO_def (S : StarRisSurface N) (hTildeO hE : Fin N → ℂ) :
    xiO S hTildeO hE = ∑ n : Fin N, star (hE n) * (S.vecR n * hTildeO n) := by rfl

/-- Factorization of the indoor wiretap channel into path-loss factors times `xiI`. -/
theorem eveChannelI_legChannel_eq (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (hE : Fin N → ℂ) :
    eveChannelI (prob.legChannel hE) S =
      (prob.pathLossE * prob.pathLossI : ℂ) * xiI S prob.hTildeI hE := by
  rw [eveChannelI_eq_sum (prob.legChannel hE) S, xiI_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [StatCsiProblem.legChannel_hE, StatCsiProblem.legChannel_hI, Pi.smul_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, xiElemI_def]; ring

/-- Factorization of the outdoor wiretap channel into path-loss factors times `xiO`. -/
theorem eveChannelO_legChannel_eq (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (hE : Fin N → ℂ) :
    eveChannelO (prob.legChannel hE) S =
      (prob.pathLossE * prob.pathLossO : ℂ) * xiO S prob.hTildeO hE := by
  rw [eveChannelO_eq_sum (prob.legChannel hE) S, xiO_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [StatCsiProblem.legChannel_hE, StatCsiProblem.legChannel_hO, Pi.smul_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]; ring

private lemma normSq_real_prod_mul (a b : ℝ) (z : ℂ) :
    ‖(a * b : ℂ) * z‖ ^ 2 = a ^ 2 * b ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- Expression of `eveSnrI` in terms of $\|\xi_{\mathrm{E},\mathrm{I}}\|^2$. -/
theorem eveSnrI_legChannel_eq (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (hE : Fin N → ℂ) (pI : ℝ) :
    eveSnrI (prob.legChannel hE) S pI =
      (pI * prob.pathLossE ^ 2 * prob.pathLossI ^ 2 * ‖xiI S prob.hTildeI hE‖ ^ 2) /
        prob.noiseVar := by
  rw [eveSnrI_def, eveGainI_def, eveChannelI_legChannel_eq prob S hE,
    StatCsiProblem.legChannel_noiseVar, normSq_real_prod_mul]; ring

/-- Expression of `eveSnrO` in terms of $\|\xi_{\mathrm{E},\mathrm{O}}\|^2$. -/
theorem eveSnrO_legChannel_eq (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (hE : Fin N → ℂ) (pO : ℝ) :
    eveSnrO (prob.legChannel hE) S pO =
      (pO * prob.pathLossE ^ 2 * prob.pathLossO ^ 2 * ‖xiO S prob.hTildeO hE‖ ^ 2) /
        prob.noiseVar := by
  rw [eveSnrO_def, eveGainO_def, eveChannelO_legChannel_eq prob S hE,
    StatCsiProblem.legChannel_noiseVar, normSq_real_prod_mul]; ring

end WiretapVariables

/-- Phase-rotated real part $\tilde{p} = \cos\theta \, p - \sin\theta \, q$. -/
def tildeP (θ p q : ℝ) : ℝ := Real.cos θ * p - Real.sin θ * q

/-- Definitional unfolding of `tildeP`. -/
theorem tildeP_def (θ p q : ℝ) : tildeP θ p q = Real.cos θ * p - Real.sin θ * q := by rfl

/-- Phase-rotated imaginary part $\tilde{q} = \sin\theta \, p + \cos\theta \, q$. -/
def tildeQ (θ p q : ℝ) : ℝ := Real.sin θ * p + Real.cos θ * q

/-- Definitional unfolding of `tildeQ`. -/
theorem tildeQ_def (θ p q : ℝ) : tildeQ θ p q = Real.sin θ * p + Real.cos θ * q := by rfl

/-- Unscaled real coordinate $a = x \tilde{p} - y \tilde{q}$ of the wiretap element product. -/
def gaussA (θ p q x y : ℝ) : ℝ := x * tildeP θ p q - y * tildeQ θ p q

/-- Definitional unfolding of `gaussA`. -/
theorem gaussA_def (θ p q x y : ℝ) :
    gaussA θ p q x y = x * tildeP θ p q - y * tildeQ θ p q := by rfl

/-- Unscaled imaginary coordinate $b = x \tilde{q} + y \tilde{p}$ of the wiretap element product. -/
def gaussB (θ p q x y : ℝ) : ℝ := x * tildeQ θ p q + y * tildeP θ p q

/-- Definitional unfolding of `gaussB`. -/
theorem gaussB_def (θ p q x y : ℝ) :
    gaussB θ p q x y = x * tildeQ θ p q + y * tildeP θ p q := by rfl

/-- Coordinate decomposition of $\overline{(x - j y)} (\sqrt{\beta}(\cos\theta + j\sin\theta))
(p + j q)$ into $\sqrt{\beta}(a + j b)$. -/
theorem coord_mul_eq_gaussAB (θ p q x y β : ℝ) :
    star ((x : ℂ) - Complex.I * (y : ℂ)) *
        ((Real.sqrt β : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) *
        ((p : ℂ) + Complex.I * (q : ℂ)) =
      (Real.sqrt β : ℂ) * ((gaussA θ p q x y : ℂ) + Complex.I * (gaussB θ p q x y : ℂ)) := by
  apply Complex.ext <;> simp [gaussA_def, gaussB_def, tildeP_def, tildeQ_def] <;> ring

/-- Direct decomposition of `xiElemI` into $\sqrt{\beta^{\mathrm{t}}_n}(a_n + j b_n)$ in real and
imaginary channel coordinates ($x_n = \mathrm{Re}(\tilde{h}_{\mathrm{E},\mathrm{S}_n}), y_n =
-\mathrm{Im}(\tilde{h}_{\mathrm{E},\mathrm{S}_n})$). -/
theorem xiElemI_eq_gaussAB {N : ℕ} (S : StarRisSurface N) (hTildeI hE : Fin N → ℂ) (n : Fin N) :
    xiElemI S hTildeI hE n =
      (Real.sqrt (S.betaT n) : ℂ) *
        ((gaussA (S.thetaT n) (hTildeI n).re (hTildeI n).im (hE n).re (-(hE n).im) : ℂ) +
          Complex.I *
            (gaussB (S.thetaT n) (hTildeI n).re (hTildeI n).im (hE n).re (-(hE n).im) : ℂ)) := by
  have hhE : hE n = ((hE n).re : ℂ) - Complex.I * ((-(hE n).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hexp : Complex.exp (Complex.I * (S.thetaT n : ℂ)) =
      (Real.cos (S.thetaT n) : ℂ) + Complex.I * (Real.sin (S.thetaT n) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
      mul_comm _ Complex.I]
  have hhI : hTildeI n = ((hTildeI n).re : ℂ) + Complex.I * ((hTildeI n).im : ℂ) := by
    apply Complex.ext <;> simp
  conv_lhs => rw [xiElemI_def, StarRisSurface.vecT_apply, hhE, hexp, hhI, ← mul_assoc]
  exact coord_mul_eq_gaussAB (S.thetaT n) (hTildeI n).re (hTildeI n).im (hE n).re (-(hE n).im)
    (S.betaT n)

/-- Orthogonal weight decomposition of any linear combination $\psi_1 a + \psi_2 b$. -/
theorem linear_comb_gaussAB (ψ₁ ψ₂ θ p q x y : ℝ) :
    ψ₁ * gaussA θ p q x y + ψ₂ * gaussB θ p q x y =
      x * (tildeP θ p q * ψ₁ + tildeQ θ p q * ψ₂) -
        y * (tildeP θ p q * (-ψ₂) + tildeQ θ p q * ψ₁) := by
  rw [gaussA_def, gaussB_def]; ring

/-- Squared Euclidean norm preservation $\tilde{p}^2 + \tilde{q}^2 = p^2 + q^2$. -/
theorem tildeP_sq_add_tildeQ_sq (θ p q : ℝ) :
    tildeP θ p q ^ 2 + tildeQ θ p q ^ 2 = p ^ 2 + q ^ 2 := by
  calc
    tildeP θ p q ^ 2 + tildeQ θ p q ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (p ^ 2 + q ^ 2) := by
          rw [tildeP_def, tildeQ_def]; ring
    _ = p ^ 2 + q ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]

private lemma quarterTurn_map_prod_gaussian (v : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun z : ℝ × ℝ ↦ (-z.2, z.1)) =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
  have hneg : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
    have h := gaussianReal_map_const_add_const_mul 0 v 0 (-1)
    have heq : (fun x : ℝ ↦ (0 : ℝ) + (-1) * x) = Neg.neg := by ext x; ring
    have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * v = v := by ext; norm_num
    simpa [heq, hv] using h
  have hcomp : (fun z : ℝ × ℝ ↦ (-z.2, z.1)) = Prod.map Neg.neg id ∘ Prod.swap := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.prod_swap,
    ← Measure.map_prod_map (gaussianReal 0 v) (gaussianReal 0 v) (by fun_prop) (by fun_prop),
    hneg, Measure.map_id]

/-- Zero cross-correlation $\mathbb{E}[a \, b] = 0$ under independent $\mathcal{N}(0, 1/2)$
coordinates. -/
theorem integral_gaussA_mul_gaussB (θ p q : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ gaussA θ p q z.1 z.2 * gaussB θ p q z.1 z.2)
        ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) ∧
      ∫ z : ℝ × ℝ, gaussA θ p q z.1 z.2 * gaussB θ p q z.1 z.2
        ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) = 0 := by
  set μ := (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))
  set f : ℝ × ℝ → ℝ := fun z ↦ gaussA θ p q z.1 z.2 * gaussB θ p q z.1 z.2
  have hf_cont : Continuous f := by simp only [f, gaussA_def, gaussB_def]; fun_prop
  have hf_int : Integrable f μ := by
    have h_exp_p : Integrable (fun x : ℝ ↦ Real.exp x) (gaussianReal 0 (1 / 2)) := by
      simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1 / 2) 1
    have h_exp_n : Integrable (fun x : ℝ ↦ Real.exp (-x)) (gaussianReal 0 (1 / 2)) := by
      simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1 / 2) (-1)
    have h_sq_bound : ∀ x : ℝ, ‖x ^ 2‖ ≤ 4 * (Real.exp x + Real.exp (-x)) := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
      have h1 : (|x| / 2 + 1) ^ 2 ≤ Real.exp |x| := by
        have hlin : |x| / 2 + 1 ≤ Real.exp (|x| / 2) := by
          linarith [Real.add_one_le_exp (|x| / 2)]
        have hsq := pow_le_pow_left₀ (by positivity) hlin 2
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at hsq
      have h2 : x ^ 2 ≤ 4 * Real.exp |x| := by
        have : x ^ 2 ≤ 4 * (|x| / 2 + 1) ^ 2 := by
          rw [← sq_abs x]
          nlinarith [abs_nonneg x]
        linarith
      have h3 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
        · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
      linarith
    have h_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 (1 / 2)) :=
      ((h_exp_p.add h_exp_n).const_mul 4).mono' (by fun_prop) (ae_of_all _ h_sq_bound)
    have h_sum_sq : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) μ :=
      (h_sq.comp_fst (gaussianReal 0 (1 / 2))).add (h_sq.comp_snd (gaussianReal 0 (1 / 2)))
    refine (h_sum_sq.const_mul (p ^ 2 + q ^ 2)).mono' hf_cont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have hmul : |gaussA θ p q z.1 z.2 * gaussB θ p q z.1 z.2| ≤
        gaussA θ p q z.1 z.2 ^ 2 + gaussB θ p q z.1 z.2 ^ 2 := by
      have hab : 2 * |gaussA θ p q z.1 z.2| * |gaussB θ p q z.1 z.2| ≤
          |gaussA θ p q z.1 z.2| ^ 2 + |gaussB θ p q z.1 z.2| ^ 2 :=
        two_mul_le_add_sq _ _
      rw [sq_abs, sq_abs] at hab
      rw [abs_mul]
      linarith [mul_nonneg (abs_nonneg (gaussA θ p q z.1 z.2)) (abs_nonneg (gaussB θ p q z.1 z.2))]
    have hid : gaussA θ p q z.1 z.2 ^ 2 + gaussB θ p q z.1 z.2 ^ 2 =
        (p ^ 2 + q ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by
      calc
        gaussA θ p q z.1 z.2 ^ 2 + gaussB θ p q z.1 z.2 ^ 2
            = (tildeP θ p q ^ 2 + tildeQ θ p q ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by
                simp only [gaussA_def, gaussB_def]; ring
        _ = (p ^ 2 + q ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by rw [tildeP_sq_add_tildeQ_sq]
    linarith
  refine ⟨hf_int, ?_⟩
  let rot : ℝ × ℝ → ℝ × ℝ := fun z ↦ (-z.2, z.1)
  have hanti : ∀ z : ℝ × ℝ, f (rot z) = -f z := fun ⟨_, _⟩ ↦ by
    simp only [f, rot, gaussA_def, gaussB_def]; ring
  have hmap : μ.map rot = μ := quarterTurn_map_prod_gaussian (1 / 2)
  have heq : ∫ z, f z ∂μ = -∫ z, f z ∂μ := by
    calc
      ∫ z, f z ∂μ = ∫ z, f z ∂(μ.map rot) := by rw [hmap]
      _ = ∫ z, f (rot z) ∂μ := integral_map (by fun_prop) (hmap ▸ hf_cont.aestronglyMeasurable)
      _ = ∫ z, -f z ∂μ := by simp_rw [hanti]
      _ = -∫ z, f z ∂μ := integral_neg f
  linarith

/-! ### Complex Gaussian and exponential distributions of $\xi_{\mathrm{E},\rho}$ -/

private lemma complexGaussianRealCovariance_one (N : ℕ) :
    complexGaussianRealCovariance (1 : Matrix (Fin N) (Fin N) ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
  ext a b
  cases a <;> cases b <;> (rename_i i j; by_cases h : i = j <;> simp [h, div_eq_inv_mul])

/-- Complex conjugation preserves the circularly symmetric standard complex Gaussian measure
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$. -/
theorem map_star_properComplexGaussianMeasure_one {N : ℕ} :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map star =
      properComplexGaussianMeasure (0 : Fin N → ℂ) 1 := by
  let d : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := Matrix.diagonal d
  have hD_sq : D * Dᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b; by_cases h : a = b
    · subst h; cases a <;> simp [d]
    · simp [h]
  have hcov_eq : D * complexGaussianRealCovariance (1 : Matrix (Fin N) (Fin N) ℂ) * Dᵀ =
      complexGaussianRealCovariance (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [complexGaussianRealCovariance_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hD_sq]
  have hpsd := (posSemidef_complexGaussianRealCovariance_iff
    (1 : Matrix (Fin N) (Fin N) ℂ)).mpr Matrix.PosSemidef.one
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) hpsd D 0
  simp only [map_zero, add_zero, hcov_eq] at haff
  have hcomm : (star : (Fin N → ℂ) → (Fin N → ℂ)) ∘ (complexToRealEuclidean (Fin N)).symm =
      (complexToRealEuclidean (Fin N)).symm ∘ D.toEuclideanLin := by
    funext x; apply (complexToRealEuclidean (Fin N)).injective; ext k
    cases k <;> simp [D, d, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  have hmeas_D : Measurable (D.toEuclideanLin : EuclideanSpace ℝ (Fin N ⊕ Fin N) → _) :=
    D.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  rw [properComplexGaussianMeasure_def, map_zero,
    Measure.map_map continuous_star.measurable
      (complexToRealEuclidean (Fin N)).symm.continuous.measurable,
    hcomm, ← Measure.map_map (complexToRealEuclidean (Fin N)).symm.continuous.measurable hmeas_D,
    haff]

/-- Effective indoor small-scale fading variance
$\sum_{n=1}^N \beta^{\mathrm{t}}_n |\tilde{h}_{\mathrm{I},\mathrm{S}_n}|^2$. -/
def fadingWeightI {N : ℕ} (S : StarRisSurface N) (hTildeI : Fin N → ℂ) : ℝ :=
  ∑ n : Fin N, S.betaT n * ‖hTildeI n‖ ^ 2

/-- Definitional unfolding of `fadingWeightI`. -/
theorem fadingWeightI_def {N : ℕ} (S : StarRisSurface N) (hTildeI : Fin N → ℂ) :
    fadingWeightI S hTildeI = ∑ n : Fin N, S.betaT n * ‖hTildeI n‖ ^ 2 := by rfl

/-- Nonnegativity of `fadingWeightI`. -/
theorem fadingWeightI_nonneg {N : ℕ} (S : StarRisSurface N) (hTildeI : Fin N → ℂ) :
    0 ≤ fadingWeightI S hTildeI := by
  rw [fadingWeightI_def]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (S.betaT_nonneg n) (sq_nonneg _)

/-- Effective outdoor small-scale fading variance
$\sum_{n=1}^N \beta^{\mathrm{r}}_n |\tilde{h}_{\mathrm{O},\mathrm{S}_n}|^2$. -/
def fadingWeightO {N : ℕ} (S : StarRisSurface N) (hTildeO : Fin N → ℂ) : ℝ :=
  ∑ n : Fin N, S.betaR n * ‖hTildeO n‖ ^ 2

/-- Definitional unfolding of `fadingWeightO`. -/
theorem fadingWeightO_def {N : ℕ} (S : StarRisSurface N) (hTildeO : Fin N → ℂ) :
    fadingWeightO S hTildeO = ∑ n : Fin N, S.betaR n * ‖hTildeO n‖ ^ 2 := by rfl

/-- Nonnegativity of `fadingWeightO`. -/
theorem fadingWeightO_nonneg {N : ℕ} (S : StarRisSurface N) (hTildeO : Fin N → ℂ) :
    0 ≤ fadingWeightO S hTildeO := by
  rw [fadingWeightO_def]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (S.betaR_nonneg n) (sq_nonneg _)

private lemma map_star_dot_properComplexGaussianMeasure {N : ℕ} (v : Fin N → ℂ) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (fun hE (_ : Fin 1) ↦ ∑ n : Fin N, star (hE n) * v n) =
      properComplexGaussianMeasure 0
        (Matrix.of fun _ _ ↦ ((∑ n : Fin N, ‖v n‖ ^ 2 : ℝ) : ℂ)) ∧
      (Matrix.of fun (_ _ : Fin 1) ↦ ((∑ n : Fin N, ‖v n‖ ^ 2 : ℝ) : ℂ)).PosSemidef := by
  let L : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ n ↦ v n
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ =
      Matrix.of fun _ _ ↦ ((∑ n : Fin N, ‖v n‖ ^ 2 : ℝ) : ℂ) := by
    ext i j
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm (v n), Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hpsd : (Matrix.of fun (_ _ : Fin 1) ↦ ((∑ n : Fin N, ‖v n‖ ^ 2 : ℝ) : ℂ)).PosSemidef :=
    hcov ▸ Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hfun : (fun hE : Fin N → ℂ ↦ fun _ : Fin 1 ↦ ∑ n : Fin N, star (hE n) * v n) =
      (fun z : Fin N → ℂ ↦ L *ᵥ z + 0) ∘ star := by
    funext hE; ext i
    simp only [Function.comp_apply, add_zero, Matrix.mulVec, dotProduct, L,
      Matrix.of_apply, Pi.star_apply]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  refine ⟨?_, hpsd⟩
  rw [hfun, ← Measure.map_map (by fun_prop) continuous_star.measurable,
    map_star_properComplexGaussianMeasure_one,
    map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0,
    Matrix.mulVec_zero, add_zero, hcov]

private lemma map_normSq_star_dot_properComplexGaussianMeasure {N : ℕ} (v : Fin N → ℂ) {w : ℝ}
    (hsum : (∑ n : Fin N, ‖v n‖ ^ 2) = w) (hw : 0 < w) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
      (fun hE ↦ ‖∑ n : Fin N, star (hE n) * v n‖ ^ 2) = expMeasure (1 / w) := by
  obtain ⟨hmap, hpsd⟩ := map_star_dot_properComplexGaussianMeasure v
  rw [hsum] at hmap hpsd
  have hmod := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hpsd 0
  simp only [Pi.zero_apply, sub_zero, Matrix.of_apply, Complex.ofReal_re] at hmod
  have hcont : Continuous (fun hE : Fin N → ℂ ↦ ∑ n : Fin N, star (hE n) * v n) := by fun_prop
  have hmeas1 : Measurable (fun hE : Fin N → ℂ ↦ fun _ : Fin 1 ↦ ∑ n : Fin N, star (hE n) * v n) :=
    (continuous_pi fun _ ↦ hcont).measurable
  have hmeas2 : Measurable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) :=
    ((continuous_norm.comp (continuous_apply 0)).pow 2).measurable
  calc
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (fun hE ↦ ‖∑ n : Fin N, star (hE n) * v n‖ ^ 2)
      = ((properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
          (fun hE (_ : Fin 1) ↦ ∑ n : Fin N, star (hE n) * v n)).map
            (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) := by rw [Measure.map_map hmeas2 hmeas1]; rfl
    _ = (expMeasure 1).map (fun x ↦ w * x) := by rw [hmap, hmod]
    _ = expMeasure (1 / w) := expMeasure_map_const_mul hw

/-- Exact complex Gaussian law of $\xi_{\mathrm{E},\mathrm{I}}$ under
$\tilde{\mathbf{h}}_{\mathrm{E},\mathrm{S}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$. -/
theorem map_xiI_properComplexGaussianMeasure {N : ℕ} (S : StarRisSurface N)
    (hTildeI : Fin N → ℂ) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map (fun hE (_ : Fin 1) ↦ xiI S hTildeI hE) =
      properComplexGaussianMeasure 0 (Matrix.of fun _ _ ↦ (fadingWeightI S hTildeI : ℂ)) := by
  have hsum : (∑ n : Fin N, ‖S.vecT n * hTildeI n‖ ^ 2) = fadingWeightI S hTildeI := by
    rw [fadingWeightI_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, mul_pow, S.normSq_vecT n]
  simpa only [xiI_def, xiElemI_def, hsum] using
    (map_star_dot_properComplexGaussianMeasure (fun n ↦ S.vecT n * hTildeI n)).1

/-- Exact complex Gaussian law of $\xi_{\mathrm{E},\mathrm{O}}$ under
$\tilde{\mathbf{h}}_{\mathrm{E},\mathrm{S}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$. -/
theorem map_xiO_properComplexGaussianMeasure {N : ℕ} (S : StarRisSurface N)
    (hTildeO : Fin N → ℂ) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map (fun hE (_ : Fin 1) ↦ xiO S hTildeO hE) =
      properComplexGaussianMeasure 0 (Matrix.of fun _ _ ↦ (fadingWeightO S hTildeO : ℂ)) := by
  have hsum : (∑ n : Fin N, ‖S.vecR n * hTildeO n‖ ^ 2) = fadingWeightO S hTildeO := by
    rw [fadingWeightO_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, mul_pow, S.normSq_vecR n]
  simpa only [xiO_def, hsum] using
    (map_star_dot_properComplexGaussianMeasure (fun n ↦ S.vecR n * hTildeO n)).1

/-- Exponential distribution of $|\xi_{\mathrm{E},\mathrm{I}}|^2$ with rate
$(\sum_{n=1}^N \beta^{\mathrm{t}}_n |\tilde{h}_{\mathrm{I},\mathrm{S}_n}|^2)^{-1}$. -/
theorem map_normSq_xiI_properComplexGaussianMeasure {N : ℕ} (S : StarRisSurface N)
    (hTildeI : Fin N → ℂ) (hw : 0 < fadingWeightI S hTildeI) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map (fun hE ↦ ‖xiI S hTildeI hE‖ ^ 2) =
      expMeasure (1 / fadingWeightI S hTildeI) := by
  have hsum : (∑ n : Fin N, ‖S.vecT n * hTildeI n‖ ^ 2) = fadingWeightI S hTildeI := by
    rw [fadingWeightI_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, mul_pow, S.normSq_vecT n]
  simpa only [xiI_def, xiElemI_def] using
    map_normSq_star_dot_properComplexGaussianMeasure (fun n ↦ S.vecT n * hTildeI n) hsum hw

/-- Exponential distribution of $|\xi_{\mathrm{E},\mathrm{O}}|^2$ with rate
$(\sum_{n=1}^N \beta^{\mathrm{r}}_n |\tilde{h}_{\mathrm{O},\mathrm{S}_n}|^2)^{-1}$. -/
theorem map_normSq_xiO_properComplexGaussianMeasure {N : ℕ} (S : StarRisSurface N)
    (hTildeO : Fin N → ℂ) (hw : 0 < fadingWeightO S hTildeO) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map (fun hE ↦ ‖xiO S hTildeO hE‖ ^ 2) =
      expMeasure (1 / fadingWeightO S hTildeO) := by
  have hsum : (∑ n : Fin N, ‖S.vecR n * hTildeO n‖ ^ 2) = fadingWeightO S hTildeO := by
    rw [fadingWeightO_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, mul_pow, S.normSq_vecR n]
  simpa only [xiO_def] using
    map_normSq_star_dot_properComplexGaussianMeasure (fun n ↦ S.vecR n * hTildeO n) hsum hw

/-! ### Exact closed-form and integral SOP formulas and surrogate order-isomorphism -/

private lemma lt_channelCapacity_iff {r γ : ℝ} (hγ : -1 < γ) :
    r < channelCapacity γ ↔ (2 : ℝ) ^ r - 1 < γ := by
  rw [channelCapacity_def, Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num)),
    ← Real.exp_lt_exp, Real.exp_log (by linarith), mul_comm, ← Real.rpow_def_of_pos (by norm_num)]
  constructor <;> intro h <;> linarith

private lemma two_rpow_sub_one_pos {a b : ℝ} (hab : a < b) :
    0 < (2 : ℝ) ^ (b - a) - 1 := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (b - a) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr hab)
  linarith

section ExactSop

variable {M N : ℕ}

/-- Exact threshold characterization of `prob.sopEventI` for $P_{\mathrm{I}} > 0$. -/
theorem sopEventI_eq (prob : StatCsiProblem M N) (S : StarRisSurface N) {pI : ℝ} (hpI : 0 < pI) :
    prob.sopEventI S pI =
      {hE | (((2 : ℝ) ^ (prob.rcI - prob.rsI) - 1) * prob.noiseVar) /
        (pI * prob.pathLossE ^ 2 * prob.pathLossI ^ 2) < ‖xiI S prob.hTildeI hE‖ ^ 2} := by
  ext hE; rw [StatCsiProblem.mem_sopEventI_iff, Set.mem_ofPred_eq]
  have hγ_nn := eveSnrI_nonneg (prob.legChannel hE) S hpI.le
  have hsub : prob.rcI - channelCapacity (eveSnrI (prob.legChannel hE) S pI) < prob.rsI ↔
      prob.rcI - prob.rsI < channelCapacity (eveSnrI (prob.legChannel hE) S pI) := by
    constructor <;> intro h <;> linarith
  have hden := mul_pos (mul_pos hpI (sq_pos_of_pos prob.pathLossE_pos))
    (sq_pos_of_pos prob.pathLossI_pos)
  rw [hsub, lt_channelCapacity_iff (by linarith), eveSnrI_legChannel_eq,
    lt_div_iff₀ prob.noiseVar_pos, div_lt_iff₀ hden, mul_comm _ (‖xiI S prob.hTildeI hE‖ ^ 2)]

/-- Exact threshold characterization of `prob.sopEventO` for $P_{\mathrm{O}} > 0$. -/
theorem sopEventO_eq (prob : StatCsiProblem M N) (S : StarRisSurface N) {pO : ℝ} (hpO : 0 < pO) :
    prob.sopEventO S pO =
      {hE | (((2 : ℝ) ^ (prob.rcO - prob.rsO) - 1) * prob.noiseVar) /
        (pO * prob.pathLossE ^ 2 * prob.pathLossO ^ 2) < ‖xiO S prob.hTildeO hE‖ ^ 2} := by
  ext hE; rw [StatCsiProblem.mem_sopEventO_iff, Set.mem_ofPred_eq]
  have hγ_nn := eveSnrO_nonneg (prob.legChannel hE) S hpO.le
  have hsub : prob.rcO - channelCapacity (eveSnrO (prob.legChannel hE) S pO) < prob.rsO ↔
      prob.rcO - prob.rsO < channelCapacity (eveSnrO (prob.legChannel hE) S pO) := by
    constructor <;> intro h <;> linarith
  have hden := mul_pos (mul_pos hpO (sq_pos_of_pos prob.pathLossE_pos))
    (sq_pos_of_pos prob.pathLossO_pos)
  rw [hsub, lt_channelCapacity_iff (by linarith), eveSnrO_legChannel_eq,
    lt_div_iff₀ prob.noiseVar_pos, div_lt_iff₀ hden, mul_comm _ (‖xiO S prob.hTildeO hE‖ ^ 2)]

private lemma gaussian_normSq_tail_integral_and_exp {f : (Fin N → ℂ) → ℂ} {w θ : ℝ}
    (hf : Continuous f)
    (hlaw : (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map (fun hE ↦ ‖f hE‖ ^ 2) =
      expMeasure (1 / w))
    (hw : 0 < w) (hθ : 0 < θ) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).real {hE | θ < ‖f hE‖ ^ 2} =
        (∫ x in Set.Ioi θ, (1 / w) * Real.exp (-x / w)) ∧
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).real {hE | θ < ‖f hE‖ ^ 2} =
        Real.exp (-((1 / w) * θ)) := by
  have hmeas : Measurable (fun hE : Fin N → ℂ ↦ ‖f hE‖ ^ 2) :=
    ((continuous_norm.comp hf).pow 2).measurable
  have hpre : {hE : Fin N → ℂ | θ < ‖f hE‖ ^ 2} = (fun hE ↦ ‖f hE‖ ^ 2) ⁻¹' Set.Ioi θ := rfl
  have hreal : (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).real {hE | θ < ‖f hE‖ ^ 2} =
      (expMeasure (1 / w)).real (Set.Ioi θ) := by
    rw [hpre, ← map_measureReal_apply hmeas measurableSet_Ioi, hlaw]
  refine ⟨?_, ?_⟩
  · let g : ℝ → ℝ := (Set.Ioi θ).indicator fun _ ↦ 1
    have h1 : ∫ x, g x ∂expMeasure (1 / w) = (expMeasure (1 / w)).real (Set.Ioi θ) := by
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
    have h2 := integral_expMeasure_eq_integral_Ioi (one_div_pos.mpr hw) g
    have hind : (fun x ↦ (1 / w * Real.exp (-(1 / w * x))) • g x) =
        (Set.Ioi θ).indicator fun x ↦ (1 / w) * Real.exp (-x / w) := by
      ext x; by_cases hx : x ∈ Set.Ioi θ
      · simp only [g, Set.indicator_of_mem hx, smul_eq_mul, mul_one]; congr 2; ring
      · simp [g, Set.indicator_of_notMem hx]
    rw [hreal, ← h1, h2, hind, setIntegral_indicator measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_right hθ.le]
  · rw [hreal, measureReal_Ioi_expMeasure (one_div_pos.mpr hw) θ]; simp [hθ.le]

/-- Exact exponential tail integral representation of $P_{\mathrm{SOP},\mathrm{I}}$. -/
theorem sopI_eq_integral (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (heve : prob.eveMeasure = properComplexGaussianMeasure 0 1) {pI : ℝ} (hpI : 0 < pI)
    (hw : 0 < fadingWeightI S prob.hTildeI) :
    prob.sopI S pI =
      ∫ x in Set.Ioi ((((2 : ℝ) ^ (prob.rcI - prob.rsI) - 1) * prob.noiseVar) /
          (pI * prob.pathLossE ^ 2 * prob.pathLossI ^ 2)),
        (1 / fadingWeightI S prob.hTildeI) * Real.exp (-x / fadingWeightI S prob.hTildeI) := by
  have hcont : Continuous (fun hE : Fin N → ℂ ↦ xiI S prob.hTildeI hE) := by
    simp only [xiI_def, xiElemI_def]; fun_prop
  have hθ := div_pos (mul_pos (two_rpow_sub_one_pos prob.rsI_lt_rcI) prob.noiseVar_pos)
    (mul_pos (mul_pos hpI (sq_pos_of_pos prob.pathLossE_pos)) (sq_pos_of_pos prob.pathLossI_pos))
  rw [StatCsiProblem.sopI_def, sopEventI_eq prob S hpI, heve]
  exact (gaussian_normSq_tail_integral_and_exp hcont
    (map_normSq_xiI_properComplexGaussianMeasure S prob.hTildeI hw) hw hθ).1

/-- Exact closed-form exponential expression for $P_{\mathrm{SOP},\mathrm{I}}$. -/
theorem sopI_eq_exp (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (heve : prob.eveMeasure = properComplexGaussianMeasure 0 1) {pI : ℝ} (hpI : 0 < pI)
    (hw : 0 < fadingWeightI S prob.hTildeI) :
    prob.sopI S pI =
      Real.exp (-(((2 : ℝ) ^ (prob.rcI - prob.rsI) - 1) * prob.noiseVar) /
        (pI * prob.pathLossE ^ 2 * prob.pathLossI ^ 2 * fadingWeightI S prob.hTildeI)) := by
  have hcont : Continuous (fun hE : Fin N → ℂ ↦ xiI S prob.hTildeI hE) := by
    simp only [xiI_def, xiElemI_def]; fun_prop
  have hθ := div_pos (mul_pos (two_rpow_sub_one_pos prob.rsI_lt_rcI) prob.noiseVar_pos)
    (mul_pos (mul_pos hpI (sq_pos_of_pos prob.pathLossE_pos)) (sq_pos_of_pos prob.pathLossI_pos))
  rw [StatCsiProblem.sopI_def, sopEventI_eq prob S hpI, heve,
    (gaussian_normSq_tail_integral_and_exp hcont
      (map_normSq_xiI_properComplexGaussianMeasure S prob.hTildeI hw) hw hθ).2]
  congr 1; ring

/-- Exact exponential tail integral representation of $P_{\mathrm{SOP},\mathrm{O}}$. -/
theorem sopO_eq_integral (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (heve : prob.eveMeasure = properComplexGaussianMeasure 0 1) {pO : ℝ} (hpO : 0 < pO)
    (hw : 0 < fadingWeightO S prob.hTildeO) :
    prob.sopO S pO =
      ∫ x in Set.Ioi ((((2 : ℝ) ^ (prob.rcO - prob.rsO) - 1) * prob.noiseVar) /
          (pO * prob.pathLossE ^ 2 * prob.pathLossO ^ 2)),
        (1 / fadingWeightO S prob.hTildeO) * Real.exp (-x / fadingWeightO S prob.hTildeO) := by
  have hcont : Continuous (fun hE : Fin N → ℂ ↦ xiO S prob.hTildeO hE) := by
    simp only [xiO_def]; fun_prop
  have hθ := div_pos (mul_pos (two_rpow_sub_one_pos prob.rsO_lt_rcO) prob.noiseVar_pos)
    (mul_pos (mul_pos hpO (sq_pos_of_pos prob.pathLossE_pos)) (sq_pos_of_pos prob.pathLossO_pos))
  rw [StatCsiProblem.sopO_def, sopEventO_eq prob S hpO, heve]
  exact (gaussian_normSq_tail_integral_and_exp hcont
    (map_normSq_xiO_properComplexGaussianMeasure S prob.hTildeO hw) hw hθ).1

/-- Exact closed-form exponential expression for $P_{\mathrm{SOP},\mathrm{O}}$. -/
theorem sopO_eq_exp (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (heve : prob.eveMeasure = properComplexGaussianMeasure 0 1) {pO : ℝ} (hpO : 0 < pO)
    (hw : 0 < fadingWeightO S prob.hTildeO) :
    prob.sopO S pO =
      Real.exp (-(((2 : ℝ) ^ (prob.rcO - prob.rsO) - 1) * prob.noiseVar) /
        (pO * prob.pathLossE ^ 2 * prob.pathLossO ^ 2 * fadingWeightO S prob.hTildeO)) := by
  have hcont : Continuous (fun hE : Fin N → ℂ ↦ xiO S prob.hTildeO hE) := by
    simp only [xiO_def]; fun_prop
  have hθ := div_pos (mul_pos (two_rpow_sub_one_pos prob.rsO_lt_rcO) prob.noiseVar_pos)
    (mul_pos (mul_pos hpO (sq_pos_of_pos prob.pathLossE_pos)) (sq_pos_of_pos prob.pathLossO_pos))
  rw [StatCsiProblem.sopO_def, sopEventO_eq prob S hpO, heve,
    (gaussian_normSq_tail_integral_and_exp hcont
      (map_normSq_xiO_properComplexGaussianMeasure S prob.hTildeO hw) hw hθ).2]
  congr 1; ring

/-- Every statistical-CSI feasible candidate satisfies the exact exponential SOP expressions for
both users without any extra positivity hypotheses. -/
theorem IsStatCsiFeasible.sopI_and_sopO_eq_exp {prob : StatCsiProblem M N} {order : SicOrder}
    {cand : FullCsiCandidate M N} (h : IsStatCsiFeasible prob order cand)
    (heve : prob.eveMeasure = properComplexGaussianMeasure 0 1) :
    prob.sopI cand.surface cand.pI =
        Real.exp (-(((2 : ℝ) ^ (prob.rcI - prob.rsI) - 1) * prob.noiseVar) /
          (cand.pI * prob.pathLossE ^ 2 * prob.pathLossI ^ 2 *
            fadingWeightI cand.surface prob.hTildeI)) ∧
      prob.sopO cand.surface cand.pO =
        Real.exp (-(((2 : ℝ) ^ (prob.rcO - prob.rsO) - 1) * prob.noiseVar) /
          (cand.pO * prob.pathLossE ^ 2 * prob.pathLossO ^ 2 *
            fadingWeightO cand.surface prob.hTildeO)) := by
  rcases h.pos_powers_and_weights with ⟨hpI, hpO, _, _, hwI, hwO⟩
  rw [← fadingWeightI_def] at hwI
  rw [← fadingWeightO_def] at hwO
  exact ⟨sopI_eq_exp prob cand.surface heve hpI hwI, sopO_eq_exp prob cand.surface heve hpO hwO⟩

/-! ### Linear-power SOP surrogates $\varsigma_{\mathrm{I}}, \varsigma_{\mathrm{O}}$ and
monotonicity -/

/-- Indoor SOP surrogate variable $\varsigma_{\mathrm{I}} = \frac{P_{\mathrm{I}}
L_{\mathrm{E},\mathrm{S}}^2 L_{\mathrm{I},\mathrm{S}}^2}{2^{R_{\mathrm{c},\mathrm{I}} -
R_{\mathrm{s},\mathrm{I}}} - 1} \sum_{n=1}^N \beta^{\mathrm{t}}_n
|\tilde{h}_{\mathrm{I},\mathrm{S}_n}|^2$. -/
def sopSurrogateI (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI : ℝ) : ℝ :=
  (pI * prob.pathLossE ^ 2 * prob.pathLossI ^ 2 / ((2 : ℝ) ^ (prob.rcI - prob.rsI) - 1)) *
    fadingWeightI S prob.hTildeI

/-- Definitional unfolding of `sopSurrogateI`. -/
theorem sopSurrogateI_def (prob : StatCsiProblem M N) (S : StarRisSurface N) (pI : ℝ) :
    sopSurrogateI prob S pI =
      (pI * prob.pathLossE ^ 2 * prob.pathLossI ^ 2 / ((2 : ℝ) ^ (prob.rcI - prob.rsI) - 1)) *
        fadingWeightI S prob.hTildeI := by rfl

/-- Strict positivity of `sopSurrogateI` for $P_{\mathrm{I}} > 0$ and positive fading weight. -/
theorem sopSurrogateI_pos (prob : StatCsiProblem M N) (S : StarRisSurface N) {pI : ℝ}
    (hpI : 0 < pI) (hw : 0 < fadingWeightI S prob.hTildeI) :
    0 < sopSurrogateI prob S pI := by
  rw [sopSurrogateI_def prob S pI]
  exact mul_pos (div_pos
    (mul_pos (mul_pos hpI (sq_pos_of_pos prob.pathLossE_pos)) (sq_pos_of_pos prob.pathLossI_pos))
    (two_rpow_sub_one_pos prob.rsI_lt_rcI)) hw

/-- Monotonicity of `sopSurrogateI` in $P_{\mathrm{I}}$. -/
theorem sopSurrogateI_mono (prob : StatCsiProblem M N) (S : StarRisSurface N) {pI₁ pI₂ : ℝ}
    (hp : pI₁ ≤ pI₂) : sopSurrogateI prob S pI₁ ≤ sopSurrogateI prob S pI₂ := by
  rw [sopSurrogateI_def, sopSurrogateI_def]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_
    (two_rpow_sub_one_pos prob.rsI_lt_rcI).le) (fadingWeightI_nonneg S prob.hTildeI)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) (sq_nonneg _)

/-- Outdoor SOP surrogate variable $\varsigma_{\mathrm{O}} = \frac{P_{\mathrm{O}}
L_{\mathrm{E},\mathrm{S}}^2 L_{\mathrm{O},\mathrm{S}}^2}{2^{R_{\mathrm{c},\mathrm{O}} -
R_{\mathrm{s},\mathrm{O}}} - 1} \sum_{n=1}^N \beta^{\mathrm{r}}_n
|\tilde{h}_{\mathrm{O},\mathrm{S}_n}|^2$. -/
def sopSurrogateO (prob : StatCsiProblem M N) (S : StarRisSurface N) (pO : ℝ) : ℝ :=
  (pO * prob.pathLossE ^ 2 * prob.pathLossO ^ 2 / ((2 : ℝ) ^ (prob.rcO - prob.rsO) - 1)) *
    fadingWeightO S prob.hTildeO

/-- Definitional unfolding of `sopSurrogateO`. -/
theorem sopSurrogateO_def (prob : StatCsiProblem M N) (S : StarRisSurface N) (pO : ℝ) :
    sopSurrogateO prob S pO =
      (pO * prob.pathLossE ^ 2 * prob.pathLossO ^ 2 / ((2 : ℝ) ^ (prob.rcO - prob.rsO) - 1)) *
        fadingWeightO S prob.hTildeO := by rfl

/-- Strict positivity of `sopSurrogateO` for $P_{\mathrm{O}} > 0$ and positive fading weight. -/
theorem sopSurrogateO_pos (prob : StatCsiProblem M N) (S : StarRisSurface N) {pO : ℝ}
    (hpO : 0 < pO) (hw : 0 < fadingWeightO S prob.hTildeO) :
    0 < sopSurrogateO prob S pO := by
  rw [sopSurrogateO_def prob S pO]
  exact mul_pos (div_pos
    (mul_pos (mul_pos hpO (sq_pos_of_pos prob.pathLossE_pos)) (sq_pos_of_pos prob.pathLossO_pos))
    (two_rpow_sub_one_pos prob.rsO_lt_rcO)) hw

/-- Monotonicity of `sopSurrogateO` in $P_{\mathrm{O}}$. -/
theorem sopSurrogateO_mono (prob : StatCsiProblem M N) (S : StarRisSurface N) {pO₁ pO₂ : ℝ}
    (hp : pO₁ ≤ pO₂) : sopSurrogateO prob S pO₁ ≤ sopSurrogateO prob S pO₂ := by
  rw [sopSurrogateO_def, sopSurrogateO_def]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_
    (two_rpow_sub_one_pos prob.rsO_lt_rcO).le) (fadingWeightO_nonneg S prob.hTildeO)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) (sq_nonneg _)

/-- Representation of $P_{\mathrm{SOP},\mathrm{I}}$ as
$\exp(-\sigma^2 / \varsigma_{\mathrm{I}})$. -/
theorem sopI_eq_exp_surrogate (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (heve : prob.eveMeasure = properComplexGaussianMeasure 0 1) {pI : ℝ} (hpI : 0 < pI)
    (hw : 0 < fadingWeightI S prob.hTildeI) :
    prob.sopI S pI = Real.exp (-prob.noiseVar / sopSurrogateI prob S pI) := by
  rw [sopI_eq_exp prob S heve hpI hw, sopSurrogateI_def]
  have h2 := (two_rpow_sub_one_pos prob.rsI_lt_rcI).ne'
  have hp := hpI.ne'; have he := prob.pathLossE_pos.ne'
  have hi := prob.pathLossI_pos.ne'; have hwf := hw.ne'
  congr 1; field_simp

/-- Representation of $P_{\mathrm{SOP},\mathrm{O}}$ as
$\exp(-\sigma^2 / \varsigma_{\mathrm{O}})$. -/
theorem sopO_eq_exp_surrogate (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (heve : prob.eveMeasure = properComplexGaussianMeasure 0 1) {pO : ℝ} (hpO : 0 < pO)
    (hw : 0 < fadingWeightO S prob.hTildeO) :
    prob.sopO S pO = Real.exp (-prob.noiseVar / sopSurrogateO prob S pO) := by
  rw [sopO_eq_exp prob S heve hpO hw, sopSurrogateO_def]
  have h2 := (two_rpow_sub_one_pos prob.rsO_lt_rcO).ne'
  have hp := hpO.ne'; have he := prob.pathLossE_pos.ne'
  have ho := prob.pathLossO_pos.ne'; have hwf := hw.ne'
  congr 1; field_simp

private lemma exp_neg_div_le_iff {σ u v : ℝ} (hσ : 0 < σ) (hu : 0 < u) (hv : 0 < v) :
    Real.exp (-σ / u) ≤ Real.exp (-σ / v) ↔ u ≤ v := by
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hv hu]
  exact mul_le_mul_iff_right₀ hσ

private lemma max_exp_neg_div_eq {σ u v : ℝ} (hσ : 0 < σ) (hu : 0 < u) (hv : 0 < v) :
    max (Real.exp (-σ / u)) (Real.exp (-σ / v)) = Real.exp (-σ / max u v) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right ((exp_neg_div_le_iff hσ hu hv).mpr h)]
  · rw [max_eq_left h, max_eq_left ((exp_neg_div_le_iff hσ hv hu).mpr h)]

/-- Order-isomorphism between $\max(P_{\mathrm{SOP},\mathrm{I}}, P_{\mathrm{SOP},\mathrm{O}})$ and
$\max(\varsigma_{\mathrm{I}}, \varsigma_{\mathrm{O}})$ under standard complex Gaussian
eavesdropping channels. -/
theorem maxSop_le_maxSop_iff_surrogate (prob : StatCsiProblem M N)
    (heve : prob.eveMeasure = properComplexGaussianMeasure 0 1)
    {S₁ S₂ : StarRisSurface N} {pI₁ pO₁ pI₂ pO₂ : ℝ}
    (hpI₁ : 0 < pI₁) (hpO₁ : 0 < pO₁) (hpI₂ : 0 < pI₂) (hpO₂ : 0 < pO₂)
    (hwI₁ : 0 < fadingWeightI S₁ prob.hTildeI) (hwO₁ : 0 < fadingWeightO S₁ prob.hTildeO)
    (hwI₂ : 0 < fadingWeightI S₂ prob.hTildeI) (hwO₂ : 0 < fadingWeightO S₂ prob.hTildeO) :
    prob.maxSop S₁ pI₁ pO₁ ≤ prob.maxSop S₂ pI₂ pO₂ ↔
      max (sopSurrogateI prob S₁ pI₁) (sopSurrogateO prob S₁ pO₁) ≤
        max (sopSurrogateI prob S₂ pI₂) (sopSurrogateO prob S₂ pO₂) := by
  have hsI₁ := sopSurrogateI_pos prob S₁ hpI₁ hwI₁
  have hsO₁ := sopSurrogateO_pos prob S₁ hpO₁ hwO₁
  have hsI₂ := sopSurrogateI_pos prob S₂ hpI₂ hwI₂
  have hsO₂ := sopSurrogateO_pos prob S₂ hpO₂ hwO₂
  rw [StatCsiProblem.maxSop_def, StatCsiProblem.maxSop_def,
    sopI_eq_exp_surrogate prob S₁ heve hpI₁ hwI₁, sopO_eq_exp_surrogate prob S₁ heve hpO₁ hwO₁,
    sopI_eq_exp_surrogate prob S₂ heve hpI₂ hwI₂, sopO_eq_exp_surrogate prob S₂ heve hpO₂ hwO₂,
    max_exp_neg_div_eq prob.noiseVar_pos hsI₁ hsO₁,
    max_exp_neg_div_eq prob.noiseVar_pos hsI₂ hsO₂]
  exact exp_neg_div_le_iff prob.noiseVar_pos (lt_max_of_lt_left hsI₁) (lt_max_of_lt_left hsI₂)

/-- Inclusion of `sopEventI` under $0 \le P_{\mathrm{I},1} \le P_{\mathrm{I},2}$. -/
theorem StatCsiProblem.sopEventI_mono (prob : StatCsiProblem M N) (S : StarRisSurface N)
    {pI₁ pI₂ : ℝ} (hpI₁ : 0 ≤ pI₁) (hle : pI₁ ≤ pI₂) :
    prob.sopEventI S pI₁ ⊆ prob.sopEventI S pI₂ := by
  intro hE hhE; rw [StatCsiProblem.mem_sopEventI_iff] at hhE ⊢
  have hsnr : eveSnrI (prob.legChannel hE) S pI₁ ≤ eveSnrI (prob.legChannel hE) S pI₂ := by
    rw [eveSnrI_def, eveSnrI_def]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (eveGainI_nonneg _ _))
      (prob.legChannel hE).noiseVar_nonneg
  linarith [channelCapacity_mono (eveSnrI_nonneg _ _ hpI₁) hsnr]

/-- Inclusion of `sopEventO` under $0 \le P_{\mathrm{O},1} \le P_{\mathrm{O},2}$. -/
theorem StatCsiProblem.sopEventO_mono (prob : StatCsiProblem M N) (S : StarRisSurface N)
    {pO₁ pO₂ : ℝ} (hpO₁ : 0 ≤ pO₁) (hle : pO₁ ≤ pO₂) :
    prob.sopEventO S pO₁ ⊆ prob.sopEventO S pO₂ := by
  intro hE hhE; rw [StatCsiProblem.mem_sopEventO_iff] at hhE ⊢
  have hsnr : eveSnrO (prob.legChannel hE) S pO₁ ≤ eveSnrO (prob.legChannel hE) S pO₂ := by
    rw [eveSnrO_def, eveSnrO_def]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (eveGainO_nonneg _ _))
      (prob.legChannel hE).noiseVar_nonneg
  linarith [channelCapacity_mono (eveSnrO_nonneg _ _ hpO₁) hsnr]

/-- Monotonicity of `prob.sopI` in $P_{\mathrm{I}} \ge 0$ for arbitrary eavesdropper laws. -/
theorem StatCsiProblem.sopI_mono (prob : StatCsiProblem M N) (S : StarRisSurface N)
    {pI₁ pI₂ : ℝ} (hpI₁ : 0 ≤ pI₁) (hle : pI₁ ≤ pI₂) :
    prob.sopI S pI₁ ≤ prob.sopI S pI₂ := by
  rw [StatCsiProblem.sopI_def, StatCsiProblem.sopI_def]
  exact measureReal_mono (prob.sopEventI_mono S hpI₁ hle)

/-- Monotonicity of `prob.sopO` in $P_{\mathrm{O}} \ge 0$ for arbitrary eavesdropper laws. -/
theorem StatCsiProblem.sopO_mono (prob : StatCsiProblem M N) (S : StarRisSurface N)
    {pO₁ pO₂ : ℝ} (hpO₁ : 0 ≤ pO₁) (hle : pO₁ ≤ pO₂) :
    prob.sopO S pO₁ ≤ prob.sopO S pO₂ := by
  rw [StatCsiProblem.sopO_def, StatCsiProblem.sopO_def]
  exact measureReal_mono (prob.sopEventO_mono S hpO₁ hle)

/-- Componentwise transmit-power monotonicity of `prob.maxSop` for arbitrary eavesdropper laws. -/
theorem StatCsiProblem.maxSop_mono (prob : StatCsiProblem M N) (S : StarRisSurface N)
    {pI₁ pO₁ pI₂ pO₂ : ℝ} (hpI₁ : 0 ≤ pI₁) (hpO₁ : 0 ≤ pO₁) (hpI : pI₁ ≤ pI₂)
    (hpO : pO₁ ≤ pO₂) : prob.maxSop S pI₁ pO₁ ≤ prob.maxSop S pI₂ pO₂ := by
  rw [StatCsiProblem.maxSop_def, StatCsiProblem.maxSop_def]
  exact max_le_max (prob.sopI_mono S hpI₁ hpI) (prob.sopO_mono S hpO₁ hpO)

end ExactSop

end Papers.arxiv_2111_02642

end
