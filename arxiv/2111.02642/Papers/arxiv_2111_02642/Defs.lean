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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Matrix.Diagonal

/-!
# STAR-RIS Surface, Baseband Channel, and Receive Beamformer Carriers

Formalization of the successive interference cancellation (SIC) decoding order, the
energy-splitting simultaneously transmitting and reflecting reconfigurable intelligent surface
(STAR-RIS) configuration, uniform $q$-bit phase and amplitude quantization grids, the baseband
channel model (including Rician fading and distance-dependent path loss), and the unit-norm
multi-antenna base-station receive beamformer.

## Main declarations

- `Papers.arxiv_2111_02642.SicOrder`, `Papers.arxiv_2111_02642.SicOrder.uI`,
  `Papers.arxiv_2111_02642.SicOrder.uO`, `Papers.arxiv_2111_02642.SicOrder.swap`:
  SIC decoding orders and binary indicator weights.
- `Papers.arxiv_2111_02642.StarRisSurface`, `Papers.arxiv_2111_02642.StarRisSurface.vecT`,
  `Papers.arxiv_2111_02642.StarRisSurface.vecR`, `Papers.arxiv_2111_02642.StarRisSurface.matT`,
  `Papers.arxiv_2111_02642.StarRisSurface.matR`,
  `Papers.arxiv_2111_02642.exists_Ioc_two_pi_exp_eq`: energy-splitting STAR-RIS amplitude/phase
  configuration, diagonal transmission/reflection matrices, and $(0, 2\pi]$ phase equivalence.
- `Papers.arxiv_2111_02642.quantizedPhaseSet`,
  `Papers.arxiv_2111_02642.quantizedAmplitudeSet`: uniform $q$-bit phase and amplitude
  quantization sets.
- `Papers.arxiv_2111_02642.StarRisChannel`, `Papers.arxiv_2111_02642.ricianChannel`,
  `Papers.arxiv_2111_02642.largeScalePathLoss`, `Papers.arxiv_2111_02642.ReceiveBeamformer`:
  instantaneous baseband channel state, Rician fading model, large-scale path loss, and unit-norm
  receive beamformer.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`):

- Section II (`STAR_NOMA_PLS_arxiv.tex:86-156`): `SicOrder`, `StarRisSurface`,
  `exists_Ioc_two_pi_exp_eq`, `StarRisChannel`, `ricianChannel`, `ReceiveBeamformer`.
- Section V (`STAR_NOMA_PLS_arxiv.tex:739, 810`): `largeScalePathLoss`, `quantizedPhaseSet`,
  `quantizedAmplitudeSet`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_02642

/-! ### SIC decoding order -/

/-- Successive interference cancellation (SIC) decoding order at the base station for the indoor
user (IU) and outdoor user (OU). -/
inductive SicOrder where
  /-- Decode the indoor user signal first ($u_{\mathrm{I}} = 1, u_{\mathrm{O}} = 0$). -/
  | indoorFirst
  /-- Decode the outdoor user signal first ($u_{\mathrm{I}} = 0, u_{\mathrm{O}} = 1$). -/
  | outdoorFirst
  deriving DecidableEq, Repr

namespace SicOrder

/-- Binary SIC indicator weight $u_{\mathrm{I}} \in \{0, 1\}$ for the indoor user. -/
def uI : SicOrder → ℝ
  | .indoorFirst => 1
  | .outdoorFirst => 0

/-- Binary SIC indicator weight $u_{\mathrm{O}} \in \{0, 1\}$ for the outdoor user. -/
def uO : SicOrder → ℝ
  | .indoorFirst => 0
  | .outdoorFirst => 1

/-- Swap the SIC decoding order between the indoor and outdoor users. -/
def swap : SicOrder → SicOrder
  | .indoorFirst => .outdoorFirst
  | .outdoorFirst => .indoorFirst

@[simp] theorem uI_indoorFirst : uI .indoorFirst = 1 := by rfl
@[simp] theorem uI_outdoorFirst : uI .outdoorFirst = 0 := by rfl
@[simp] theorem uO_indoorFirst : uO .indoorFirst = 0 := by rfl
@[simp] theorem uO_outdoorFirst : uO .outdoorFirst = 1 := by rfl
@[simp] theorem swap_indoorFirst : swap .indoorFirst = .outdoorFirst := by rfl
@[simp] theorem swap_outdoorFirst : swap .outdoorFirst = .indoorFirst := by rfl

/-- The two SIC indicator weights sum to $1$: $u_{\mathrm{I}} + u_{\mathrm{O}} = 1$. -/
@[simp] theorem uI_add_uO (order : SicOrder) : order.uI + order.uO = 1 := by
  cases order <;> simp

/-- The product of the two SIC indicator weights vanishes: $u_{\mathrm{I}} u_{\mathrm{O}} = 0$. -/
@[simp] theorem uI_mul_uO (order : SicOrder) : order.uI * order.uO = 0 := by
  cases order <;> simp

/-- The commuted product of the SIC indicator weights vanishes:
$u_{\mathrm{O}} u_{\mathrm{I}} = 0$. -/
@[simp] theorem uO_mul_uI (order : SicOrder) : order.uO * order.uI = 0 := by
  cases order <;> simp

/-- The indoor SIC indicator weight belongs to $\{0, 1\}$. -/
@[simp] theorem uI_mem_zero_one (order : SicOrder) : order.uI = 0 ∨ order.uI = 1 := by
  cases order
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The outdoor SIC indicator weight belongs to $\{0, 1\}$. -/
@[simp] theorem uO_mem_zero_one (order : SicOrder) : order.uO = 0 ∨ order.uO = 1 := by
  cases order
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Swapping the SIC decoding order twice returns the original order. -/
@[simp] theorem swap_swap (order : SicOrder) : order.swap.swap = order := by
  cases order <;> simp

/-- Indoor indicator weight after swapping equals the outdoor indicator weight. -/
@[simp] theorem uI_swap (order : SicOrder) : order.swap.uI = order.uO := by
  cases order <;> simp

/-- Outdoor indicator weight after swapping equals the indoor indicator weight. -/
@[simp] theorem uO_swap (order : SicOrder) : order.swap.uO = order.uI := by
  cases order <;> simp

/-- Nonnegativity of $u_{\mathrm{I}}$. -/
theorem uI_nonneg (order : SicOrder) : 0 ≤ order.uI := by cases order <;> simp

/-- Nonnegativity of $u_{\mathrm{O}}$. -/
theorem uO_nonneg (order : SicOrder) : 0 ≤ order.uO := by cases order <;> simp

end SicOrder

/-! ### Energy-splitting STAR-RIS surface and quantization grids -/

/-- Energy-splitting STAR-RIS configuration with $N$ elements, specifying transmission and
reflection power-splitting coefficients $\beta^{\mathrm{t}}_n, \beta^{\mathrm{r}}_n \ge 0$
satisfying $\beta^{\mathrm{t}}_n + \beta^{\mathrm{r}}_n \le 1$ and phase shifts
$\theta^{\mathrm{t}}_n, \theta^{\mathrm{r}}_n \in [0, 2\pi]$. -/
@[ext]
structure StarRisSurface (N : ℕ) where
  /-- Transmission power-splitting ratios $\beta^{\mathrm{t}}_n$. -/
  betaT : Fin N → ℝ
  /-- Reflection power-splitting ratios $\beta^{\mathrm{r}}_n$. -/
  betaR : Fin N → ℝ
  /-- Transmission phase shifts $\theta^{\mathrm{t}}_n \in [0, 2\pi]$. -/
  thetaT : Fin N → ℝ
  /-- Reflection phase shifts $\theta^{\mathrm{r}}_n \in [0, 2\pi]$. -/
  thetaR : Fin N → ℝ
  /-- Nonnegativity of transmission amplitude coefficients. -/
  betaT_nonneg : ∀ n, 0 ≤ betaT n
  /-- Nonnegativity of reflection amplitude coefficients. -/
  betaR_nonneg : ∀ n, 0 ≤ betaR n
  /-- Energy conservation constraint $\beta^{\mathrm{t}}_n + \beta^{\mathrm{r}}_n \le 1$. -/
  energy_conservation : ∀ n, betaT n + betaR n ≤ 1
  /-- Lower phase bound $0 \le \theta^{\mathrm{t}}_n$. -/
  thetaT_nonneg : ∀ n, 0 ≤ thetaT n
  /-- Upper phase bound $\theta^{\mathrm{t}}_n \le 2\pi$. -/
  thetaT_le_two_pi : ∀ n, thetaT n ≤ 2 * Real.pi
  /-- Lower phase bound $0 \le \theta^{\mathrm{r}}_n$. -/
  thetaR_nonneg : ∀ n, 0 ≤ thetaR n
  /-- Upper phase bound $\theta^{\mathrm{r}}_n \le 2\pi$. -/
  thetaR_le_two_pi : ∀ n, thetaR n ≤ 2 * Real.pi

namespace StarRisSurface

/-- Complex transmission coefficient vector
$n \mapsto \sqrt{\beta^{\mathrm{t}}_n} e^{j \theta^{\mathrm{t}}_n}$. -/
def vecT {N : ℕ} (S : StarRisSurface N) (n : Fin N) : ℂ :=
  (Real.sqrt (S.betaT n) : ℂ) * Complex.exp (Complex.I * (S.thetaT n : ℂ))

/-- Definitional unfolding of `StarRisSurface.vecT`. -/
theorem vecT_def {N : ℕ} (S : StarRisSurface N) : S.vecT =
    fun n ↦ (Real.sqrt (S.betaT n) : ℂ) * Complex.exp (Complex.I * (S.thetaT n : ℂ)) := by rfl

/-- Coordinate evaluation of `StarRisSurface.vecT`. -/
theorem vecT_apply {N : ℕ} (S : StarRisSurface N) (n : Fin N) :
    S.vecT n = (Real.sqrt (S.betaT n) : ℂ) * Complex.exp (Complex.I * (S.thetaT n : ℂ)) := by rfl

/-- Complex reflection coefficient vector
$n \mapsto \sqrt{\beta^{\mathrm{r}}_n} e^{j \theta^{\mathrm{r}}_n}$. -/
def vecR {N : ℕ} (S : StarRisSurface N) (n : Fin N) : ℂ :=
  (Real.sqrt (S.betaR n) : ℂ) * Complex.exp (Complex.I * (S.thetaR n : ℂ))

/-- Definitional unfolding of `StarRisSurface.vecR`. -/
theorem vecR_def {N : ℕ} (S : StarRisSurface N) : S.vecR =
    fun n ↦ (Real.sqrt (S.betaR n) : ℂ) * Complex.exp (Complex.I * (S.thetaR n : ℂ)) := by rfl

/-- Coordinate evaluation of `StarRisSurface.vecR`. -/
theorem vecR_apply {N : ℕ} (S : StarRisSurface N) (n : Fin N) :
    S.vecR n = (Real.sqrt (S.betaR n) : ℂ) * Complex.exp (Complex.I * (S.thetaR n : ℂ)) := by rfl

/-- Diagonal STAR-RIS transmission matrix
$\bm{\Theta}^{\mathrm{t}} = \mathrm{diag}(\mathrm{vecT})$. -/
def matT {N : ℕ} (S : StarRisSurface N) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal S.vecT

/-- Definitional unfolding of `StarRisSurface.matT`. -/
theorem matT_def {N : ℕ} (S : StarRisSurface N) : S.matT = Matrix.diagonal S.vecT := by rfl

/-- Entrywise evaluation of `StarRisSurface.matT`. -/
@[simp] theorem matT_apply {N : ℕ} (S : StarRisSurface N) (i j : Fin N) :
    S.matT i j = if i = j then S.vecT i else 0 := Matrix.diagonal_apply S.vecT i j

/-- Matrix-vector action of `StarRisSurface.matT`. -/
theorem matT_mulVec {N : ℕ} (S : StarRisSurface N) (v : Fin N → ℂ) (n : Fin N) :
    (S.matT *ᵥ v) n = S.vecT n * v n := Matrix.mulVec_diagonal S.vecT v n

/-- Diagonal STAR-RIS reflection matrix
$\bm{\Theta}^{\mathrm{r}} = \mathrm{diag}(\mathrm{vecR})$. -/
def matR {N : ℕ} (S : StarRisSurface N) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal S.vecR

/-- Definitional unfolding of `StarRisSurface.matR`. -/
theorem matR_def {N : ℕ} (S : StarRisSurface N) : S.matR = Matrix.diagonal S.vecR := by rfl

/-- Entrywise evaluation of `StarRisSurface.matR`. -/
@[simp] theorem matR_apply {N : ℕ} (S : StarRisSurface N) (i j : Fin N) :
    S.matR i j = if i = j then S.vecR i else 0 := Matrix.diagonal_apply S.vecR i j

/-- Matrix-vector action of `StarRisSurface.matR`. -/
theorem matR_mulVec {N : ℕ} (S : StarRisSurface N) (v : Fin N → ℂ) (n : Fin N) :
    (S.matR *ᵥ v) n = S.vecR n * v n := Matrix.mulVec_diagonal S.vecR v n

/-- Squared modulus of each transmission coefficient equals $\beta^{\mathrm{t}}_n$. -/
@[simp] theorem normSq_vecT {N : ℕ} (S : StarRisSurface N) (n : Fin N) :
    ‖S.vecT n‖ ^ 2 = S.betaT n := by
  rw [vecT_apply]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp : ‖Complex.exp (Complex.I * (S.thetaT n : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (S.thetaT n)
  rw [hexp, mul_one, Real.sq_sqrt (S.betaT_nonneg n)]

/-- Squared modulus of each reflection coefficient equals $\beta^{\mathrm{r}}_n$. -/
@[simp] theorem normSq_vecR {N : ℕ} (S : StarRisSurface N) (n : Fin N) :
    ‖S.vecR n‖ ^ 2 = S.betaR n := by
  rw [vecR_apply]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp : ‖Complex.exp (Complex.I * (S.thetaR n : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (S.thetaR n)
  rw [hexp, mul_one, Real.sq_sqrt (S.betaR_nonneg n)]

/-- Upper bound $\beta^{\mathrm{t}}_n \le 1$ implied by energy conservation. -/
@[simp] theorem betaT_le_one {N : ℕ} (S : StarRisSurface N) (n : Fin N) : S.betaT n ≤ 1 := by
  linarith [S.betaR_nonneg n, S.energy_conservation n]

/-- Upper bound $\beta^{\mathrm{r}}_n \le 1$ implied by energy conservation. -/
@[simp] theorem betaR_le_one {N : ℕ} (S : StarRisSurface N) (n : Fin N) : S.betaR n ≤ 1 := by
  linarith [S.betaT_nonneg n, S.energy_conservation n]

/-- Modulus bound $\|\mathrm{vecT}_n\| \le 1$ for every STAR-RIS element. -/
theorem norm_vecT_le_one {N : ℕ} (S : StarRisSurface N) (n : Fin N) : ‖S.vecT n‖ ≤ 1 := by
  nlinarith [S.normSq_vecT n, S.betaT_le_one n, norm_nonneg (S.vecT n)]

/-- Modulus bound $\|\mathrm{vecR}_n\| \le 1$ for every STAR-RIS element. -/
theorem norm_vecR_le_one {N : ℕ} (S : StarRisSurface N) (n : Fin N) : ‖S.vecR n‖ ≤ 1 := by
  nlinarith [S.normSq_vecR n, S.betaR_le_one n, norm_nonneg (S.vecR n)]

end StarRisSurface

/-- Every closed-interval phase $\theta \in [0, 2\pi]$ has an equivalent half-open phase
$\theta' \in (0, 2\pi]$ with $e^{j \theta'} = e^{j \theta}$, reconciling the $(0, 2\pi]$ model
domain with the $[0, 2\pi]$ optimization constraint. -/
theorem exists_Ioc_two_pi_exp_eq {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    ∃ θ' ∈ Set.Ioc 0 (2 * Real.pi),
      Complex.exp (Complex.I * (θ' : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hpos
  · refine ⟨2 * Real.pi, ⟨Real.two_pi_pos, le_rfl⟩, ?_⟩
    simp [mul_comm Complex.I]
  · exact ⟨θ, ⟨hpos, hθ.2⟩, rfl⟩

/-- Uniform $q$-bit phase quantization grid
$\{ 2\pi k / 2^q \mid 0 \le k < 2^q \} \subseteq [0, 2\pi]$. -/
def quantizedPhaseSet (q : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ q)).image (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) / ((2 : ℝ) ^ q))

/-- Definitional unfolding of `quantizedPhaseSet`. -/
theorem quantizedPhaseSet_def (q : ℕ) : quantizedPhaseSet q =
    (Finset.range (2 ^ q)).image (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) / ((2 : ℝ) ^ q)) := by rfl

/-- Every $q$-bit quantized phase lies in $[0, 2\pi]$. -/
theorem quantizedPhaseSet_subset_Icc (q : ℕ) :
    (quantizedPhaseSet q : Set ℝ) ⊆ Set.Icc 0 (2 * Real.pi) := by
  intro θ hθ
  rw [quantizedPhaseSet_def] at hθ
  rcases Finset.mem_image.mp hθ with ⟨k, hk, rfl⟩
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ q := by
    exact_mod_cast Finset.mem_range.mp hk
  have hpow : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hpow]
  nlinarith [Real.pi_pos, hk_lt]

/-- Uniform $q$-bit amplitude quantization grid
$\{ k / (2^q - 1) \mid 0 \le k \le 2^q - 1 \} \subseteq [0, 1]$ for $q \ge 1$. -/
def quantizedAmplitudeSet (q : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ q)).image (fun k : ℕ ↦ (k : ℝ) / (((2 : ℝ) ^ q) - 1))

/-- Definitional unfolding of `quantizedAmplitudeSet`. -/
theorem quantizedAmplitudeSet_def (q : ℕ) : quantizedAmplitudeSet q =
    (Finset.range (2 ^ q)).image (fun k : ℕ ↦ (k : ℝ) / (((2 : ℝ) ^ q) - 1)) := by rfl

/-- Every $q$-bit quantized amplitude ($q \ge 1$) lies in $[0, 1]$. -/
theorem quantizedAmplitudeSet_subset_Icc {q : ℕ} (hq : 1 ≤ q) :
    (quantizedAmplitudeSet q : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro β hβ
  rw [quantizedAmplitudeSet_def] at hβ
  rcases Finset.mem_image.mp hβ with ⟨k, hk, rfl⟩
  have hk_le : k ≤ 2 ^ q - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
  have htwo : 2 ≤ 2 ^ q := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hden : (0 : ℝ) < (2 : ℝ) ^ q - 1 := by
    have hcast : (2 : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast htwo
    linarith
  have hk_real : (k : ℝ) ≤ (2 : ℝ) ^ q - 1 := by
    have h1 : (1 : ℕ) ≤ 2 ^ q := by omega
    exact_mod_cast hk_le
  exact ⟨div_nonneg (Nat.cast_nonneg k) hden.le, (div_le_one hden).mpr hk_real⟩

/-! ### Channel model, Rician fading, path loss, and receive beamformer -/

/-- Instantaneous baseband channel state of the STAR-RIS assisted uplink NOMA network with an
$M$-antenna base station and an $N$-element STAR-RIS. -/
@[ext]
structure StarRisChannel (M N : ℕ) where
  /-- Baseband channel matrix $\mathbf{G} \in \mathbb{C}^{N \times M}$ from STAR-RIS to BS. -/
  G : Matrix (Fin N) (Fin M) ℂ
  /-- Baseband channel vector $\mathbf{h}_{\mathrm{I},\mathrm{S}} \in \mathbb{C}^N$ for IU. -/
  hI : Fin N → ℂ
  /-- Baseband channel vector $\mathbf{h}_{\mathrm{O},\mathrm{S}} \in \mathbb{C}^N$ for OU. -/
  hO : Fin N → ℂ
  /-- Baseband channel vector $\mathbf{h}_{\mathrm{E},\mathrm{S}} \in \mathbb{C}^N$ for E. -/
  hE : Fin N → ℂ
  /-- Additive white Gaussian noise variance $\sigma^2 > 0$. -/
  noiseVar : ℝ
  /-- Strict positivity of the receiver noise variance $\sigma^2 > 0$. -/
  noiseVar_pos : 0 < noiseVar

namespace StarRisChannel

/-- Nonnegativity of the receiver noise variance $\sigma^2$. -/
theorem noiseVar_nonneg {M N : ℕ} (C : StarRisChannel M N) : 0 ≤ C.noiseVar := C.noiseVar_pos.le

/-- Nonvanishing of the receiver noise variance $\sigma^2$. -/
theorem noiseVar_ne_zero {M N : ℕ} (C : StarRisChannel M N) : C.noiseVar ≠ 0 := C.noiseVar_pos.ne'

end StarRisChannel

/-- Rician fading channel matrix
$\mathbf{G} = \sqrt{\frac{\kappa}{1 + \kappa}} \hat{\mathbf{G}} +
\sqrt{\frac{1}{1 + \kappa}} \tilde{\mathbf{G}}$ with Rician factor $\kappa$, line-of-sight
component $\hat{\mathbf{G}}$, and non-line-of-sight component $\tilde{\mathbf{G}}$. -/
def ricianChannel {M N : ℕ} (κ : ℝ) (G_los G_nlos : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  (Real.sqrt (κ / (1 + κ)) : ℂ) • G_los + (Real.sqrt (1 / (1 + κ)) : ℂ) • G_nlos

/-- Definitional unfolding of `ricianChannel`. -/
theorem ricianChannel_def {M N : ℕ} (κ : ℝ) (G_los G_nlos : Matrix (Fin N) (Fin M) ℂ) :
    ricianChannel κ G_los G_nlos =
      (Real.sqrt (κ / (1 + κ)) : ℂ) • G_los + (Real.sqrt (1 / (1 + κ)) : ℂ) • G_nlos := by rfl

/-- At Rician factor $\kappa = 0$, the Rician channel reduces to the non-line-of-sight Rayleigh
component $\tilde{\mathbf{G}}$. -/
@[simp] theorem ricianChannel_zero {M N : ℕ} (G_los G_nlos : Matrix (Fin N) (Fin M) ℂ) :
    ricianChannel 0 G_los G_nlos = G_nlos := by simp [ricianChannel_def]

/-- Distance-dependent large-scale path-loss factor $L = L_0 d^{-\alpha}$. -/
def largeScalePathLoss (L₀ d α : ℝ) : ℝ := L₀ * d ^ (-α)

/-- Definitional unfolding of `largeScalePathLoss`. -/
theorem largeScalePathLoss_def (L₀ d α : ℝ) : largeScalePathLoss L₀ d α = L₀ * d ^ (-α) := by rfl

/-- Strict positivity of `largeScalePathLoss` for positive reference gain $L_0 > 0$ and distance
$d > 0$. -/
theorem largeScalePathLoss_pos {L₀ d : ℝ} (hL₀ : 0 < L₀) (hd : 0 < d) (α : ℝ) :
    0 < largeScalePathLoss L₀ d α := by
  rw [largeScalePathLoss_def]
  exact mul_pos hL₀ (Real.rpow_pos_of_pos hd (-α))

/-- Unit-norm receive beamforming vector $\mathbf{w} \in \mathbb{C}^M$ at the base station,
satisfying $\|\mathbf{w}\|^2 = \sum_{m=1}^M |w_m|^2 = 1$. -/
@[ext]
structure ReceiveBeamformer (M : ℕ) where
  /-- Complex receive beamforming weights $\mathbf{w} \in \mathbb{C}^M$. -/
  vec : Fin M → ℂ
  /-- Unit-norm normalization constraint $\|\mathbf{w}\|^2 = 1$. -/
  normSq_eq_one : (∑ m : Fin M, ‖vec m‖ ^ 2) = 1

namespace ReceiveBeamformer

/-- Simplification of the squared Euclidean norm of a normalized receive beamformer. -/
@[simp] theorem sum_normSq_vec {M : ℕ} (w : ReceiveBeamformer M) :
    (∑ m : Fin M, ‖w.vec m‖ ^ 2) = 1 := w.normSq_eq_one

/-- Existence of a normalized receive beamformer implies at least one BS antenna ($0 < M$). -/
theorem pos_antennas {M : ℕ} (w : ReceiveBeamformer M) : 0 < M := by
  by_contra h
  have hM : M = 0 := Nat.eq_zero_of_not_pos h
  subst hM
  have hsum := w.normSq_eq_one
  simp at hsum

/-- Each coordinate of a unit-norm receive beamformer has modulus at most $1$. -/
theorem norm_vec_le_one {M : ℕ} (w : ReceiveBeamformer M) (m : Fin M) : ‖w.vec m‖ ≤ 1 := by
  have hsq : ‖w.vec m‖ ^ 2 ≤ 1 := by
    rw [← w.normSq_eq_one]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w.vec i‖) (Finset.mem_univ m)
  nlinarith [norm_nonneg (w.vec m)]

end ReceiveBeamformer

end Papers.arxiv_2111_02642

end
