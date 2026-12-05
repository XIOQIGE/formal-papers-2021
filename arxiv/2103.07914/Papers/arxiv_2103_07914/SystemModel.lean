module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Xu, Bruno Clerckx, Shiwa Chen,
   Yijie Mao, Jianyun Zhang, "Rate-Splitting Multiple Access for Multi-Antenna Joint Radar and
   Communications", arXiv:2103.07914 (v1), https://arxiv.org/abs/2103.07914, DOI:
   https://doi.org/10.1109/JSTSP.2021.3110312. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Multi-Antenna RSMA-Assisted DFRC System Model, Metrics, and Joint Optimization

This module formalizes Sections II and III of *Rate-Splitting Multiple Access for Multi-Antenna
Joint Radar and Communications* (`arXiv:2103.07914v1`), covering:

* The multi-antenna Dual-Functional Radar-Communication (DFRC) baseband transmission model with
  Rate-Splitting Multiple Access (RSMA), common stream precoding, private stream precoding for $K$
  downlink users, and dedicated radar sequence precoding across $N_{\mathrm{t}}$ transmit antennas.
* Stream power metrics, transmit waveform covariance matrix $\mathbf{P}\mathbf{P}^H$, per-antenna
  average transmit power $\mathrm{diag}(\mathbf{P}\mathbf{P}^H)$, and total transmit power
  $\mathrm{tr}(\mathbf{P}\mathbf{P}^H)$.
* Downlink received signal model at each user and the six operating modes combining multiple access
  schemes (RSMA vs. SDMA) with radar sequence modes (disabled, enabled with SIC, enabled without
  SIC), as well as Time-Division Radar-Communication (TDRC) and Frequency-Division
  Radar-Communication (FDRC) resource allocations.
* Common-stream and private-stream Signal-to-Interference-plus-Noise Ratios (SINRs), achievable
  rates, common-stream decodability constraints, and Weighted Sum Rate (WSR).
* Uniform Linear Array (ULA) transmit steering vectors $\mathbf{a}(\theta)$, transmit beampattern
  $B(\mathbf{P},\theta) = \mathbf{a}(\theta)^H \mathbf{P}\mathbf{P}^H \mathbf{a}(\theta)$, and
  radar beampattern approximation Mean Square Error (MSE) and Root Mean Square Error (RMSE).
* The joint WSR-maximization and radar beampattern MSE-minimization optimization problem under
  common-rate split and uniform per-antenna power constraints, together with structural theorems
  proving that the common stream of RSMA subsumes the radar sequence in both beampattern matching
  and multiuser interference management.

## Main declarations

* `Papers.arxiv_2103_07914.commonCol`, `Papers.arxiv_2103_07914.privateCol`,
  `Papers.arxiv_2103_07914.radarCol`: column indices of the common stream, user-$k$ private
  stream, and radar sequence in $\mathbf{P} \in \mathbb{C}^{N_{\mathrm{t}} \times (K+2)}$.
* `Papers.arxiv_2103_07914.commonPrecoder`, `Papers.arxiv_2103_07914.privatePrecoder`,
  `Papers.arxiv_2103_07914.radarPrecoder`, `Papers.arxiv_2103_07914.mkPrecoder`: extraction and
  construction of $\mathbf{P} = [\mathbf{p}_{\mathrm{c}}, \mathbf{p}_1, \dots, \mathbf{p}_K,
  \mathbf{p}_{\mathrm{r}}]$.
* `Papers.arxiv_2103_07914.transmitSignal`: baseband transmit signal
  $\mathbf{x} = \mathbf{P}\mathbf{s}$.
* `Papers.arxiv_2103_07914.receivedSignal`: downlink received signal
  $y_k = \mathbf{h}_k^H \mathbf{x} + n_k$.
* `Papers.arxiv_2103_07914.commonSinr`, `Papers.arxiv_2103_07914.privateSinr`: SINRs
  $\gamma_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}})$ and
  $\gamma_k(\mathbf{P},\delta_{\mathrm{c}})$.
* `Papers.arxiv_2103_07914.commonRate`, `Papers.arxiv_2103_07914.privateRate`,
  `Papers.arxiv_2103_07914.weightedSumRate`: achievable rates and WSR.
* `Papers.arxiv_2103_07914.steeringVector`, `Papers.arxiv_2103_07914.transmitBeampattern`,
  `Papers.arxiv_2103_07914.beampatternMse`, `Papers.arxiv_2103_07914.beampatternRmse`: ULA
  steering vector, transmit beampattern, and beampattern approximation MSE and RMSE.
* `Papers.arxiv_2103_07914.dfrcObjective`, `Papers.arxiv_2103_07914.IsDfrcFeasible`: joint DFRC
  regularized objective and feasibility predicate.
* `Papers.arxiv_2103_07914.absorbRadarIntoCommon`: precoder transformation absorbing the radar
  sequence into the RSMA common stream while preserving the transmit covariance matrix, per-antenna
  power, radar beampattern MSE, and private communication rates.

## Source correspondence

* Section II-A (``, ``, ``,
  `RS_Radcom.tex:530-551`): `commonPrecoder`, `privatePrecoder`, `radarPrecoder`, `mkPrecoder`,
  `transmitSignal`, `transmitSignal_eq_streams`, `receivedSignal`, `receivedSignal_eq_streams`.
* Section II-B and II-C (``, Table I ``,
  `RS_Radcom.tex:552-571`): `IsRadarDisabledMode`, `IsRadarSicMode`, `IsRadarNoSicMode`,
  `IsSdmaMode`, `IsRsmaNoRadarMode`, `IsRsmaRadarSicMode`, `IsRsmaRadarNoSicMode`,
  `IsSdmaNoRadarMode`, `IsSdmaRadarSicMode`, `IsSdmaRadarNoSicMode`.
* Section II-D (Table II ``, `RS_Radcom.tex:572-589`): `IsTdrcAllocation`,
  `IsFdrcAllocation`.
* Section III-A (``, ``, ``,
  `RS_Radcom.tex:592-613`): `commonSinr`, `privateSinr`, `commonRate`, `privateRate`,
  `weightedSumRate`, `sdmaWeightedSumRate`.
* Section III-B (``, `RS_Radcom.tex:615-628`): `steeringVector`, `transmitBeampattern`,
  `beampatternMse`, `beampatternRmse`.
* Section III-C (``, ``, ``,
  ``, ``, `RS_Radcom.tex:629-641`): `dfrcObjective`,
  `IsCommonRateFeasible`, `IsNonnegRateSplit`, `IsPerAntennaPowerFeasible`, `IsDfrcFeasible`,
  `totalTransmitPower_eq_of_isPerAntennaPowerFeasible`,
  `dfrcObjective_sdma_le_rsma_noRadar_of_absorbRadar`.

## Formalization Notes

None in Sections II and III.
-/

@[expose] public section

namespace Papers.arxiv_2103_07914

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

/-! ### Inner product and norm helpers on finite complex vectors -/

section VectorHelpers

variable {n : Type*} [Fintype n]

/-- Hermitian inner product $\mathbf{u}^H \mathbf{v} = \sum_i \overline{u_i} v_i$ of complex column
vectors. -/
def hermitianInner (u v : n → ℂ) : ℂ :=
  star u ⬝ᵥ v

lemma hermitianInner_def (u v : n → ℂ) : hermitianInner u v = star u ⬝ᵥ v := rfl

lemma hermitianInner_apply (u v : n → ℂ) :
    hermitianInner u v = ∑ i : n, star (u i) * v i := rfl

@[simp]
lemma hermitianInner_zero_left (v : n → ℂ) : hermitianInner 0 v = 0 := by
  simp [hermitianInner]

@[simp]
lemma hermitianInner_zero_right (u : n → ℂ) : hermitianInner u 0 = 0 := by
  simp [hermitianInner]

lemma hermitianInner_add_left (u₁ u₂ v : n → ℂ) :
    hermitianInner (u₁ + u₂) v = hermitianInner u₁ v + hermitianInner u₂ v := by
  simp [hermitianInner, add_dotProduct]

lemma hermitianInner_add_right (u v₁ v₂ : n → ℂ) :
    hermitianInner u (v₁ + v₂) = hermitianInner u v₁ + hermitianInner u v₂ := by
  simp [hermitianInner, dotProduct_add]

lemma hermitianInner_smul_left (c : ℂ) (u v : n → ℂ) :
    hermitianInner (c • u) v = star c * hermitianInner u v := by
  simp [hermitianInner, smul_dotProduct, smul_eq_mul]

lemma hermitianInner_smul_right (c : ℂ) (u v : n → ℂ) :
    hermitianInner u (c • v) = c * hermitianInner u v := by
  simp [hermitianInner, dotProduct_smul, smul_eq_mul]

@[simp]
lemma star_hermitianInner (u v : n → ℂ) :
    star (hermitianInner u v) = hermitianInner v u := by
  simp [hermitianInner_apply, mul_comm]

/-- Squared Euclidean norm $\lVert \mathbf{u} \rVert_2^2 = \sum_i \lvert u_i \rvert^2$ of a complex
column vector. -/
def vecNormSq (u : n → ℂ) : ℝ :=
  ∑ i : n, Complex.normSq (u i)

lemma vecNormSq_def (u : n → ℂ) : vecNormSq u = ∑ i : n, Complex.normSq (u i) := rfl

@[simp]
lemma vecNormSq_zero : vecNormSq (0 : n → ℂ) = 0 := by
  simp [vecNormSq]

lemma vecNormSq_nonneg (u : n → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (u i)

@[simp]
lemma vecNormSq_eq_zero_iff (u : n → ℂ) : vecNormSq u = 0 ↔ u = 0 := by
  rw [vecNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg (u i))]
  simp [funext_iff]

lemma hermitianInner_self_eq_ofReal_vecNormSq (u : n → ℂ) :
    hermitianInner u u = (vecNormSq u : ℂ) := by
  simp only [hermitianInner_apply, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

@[simp]
lemma hermitianInner_self_re (u : n → ℂ) :
    (hermitianInner u u).re = vecNormSq u := by
  rw [hermitianInner_self_eq_ofReal_vecNormSq, Complex.ofReal_re]

@[simp]
lemma hermitianInner_self_im (u : n → ℂ) :
    (hermitianInner u u).im = 0 := by
  rw [hermitianInner_self_eq_ofReal_vecNormSq, Complex.ofReal_im]

/-- Euclidean $2$-norm $\lVert \mathbf{u} \rVert_2 = \sqrt{\sum_i \lvert u_i \rvert^2}$ of a
complex column vector. -/
noncomputable def vecNorm (u : n → ℂ) : ℝ :=
  Real.sqrt (vecNormSq u)

lemma vecNorm_def (u : n → ℂ) : vecNorm u = Real.sqrt (vecNormSq u) := rfl

lemma vecNorm_nonneg (u : n → ℂ) : 0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

@[simp]
lemma vecNorm_sq (u : n → ℂ) : vecNorm u ^ 2 = vecNormSq u :=
  Real.sq_sqrt (vecNormSq_nonneg u)

@[simp]
lemma vecNorm_zero : vecNorm (0 : n → ℂ) = 0 := by
  simp [vecNorm]

@[simp]
lemma vecNorm_eq_zero_iff (u : n → ℂ) : vecNorm u = 0 ↔ u = 0 := by
  rw [vecNorm, Real.sqrt_eq_zero (vecNormSq_nonneg u), vecNormSq_eq_zero_iff]

end VectorHelpers

/-! ### Section II-A: Stream indices, precoder matrix decomposition, and signals -/

section SystemModel

variable {N_t K : ℕ}

/-- Column index $0$ corresponding to the common stream $s_{\mathrm{c}}$ in the $(K+2)$-column
precoder matrix $\mathbf{P} = [\mathbf{p}_{\mathrm{c}}, \mathbf{p}_1, \dots, \mathbf{p}_K,
\mathbf{p}_{\mathrm{r}}]$. -/
def commonCol (K : ℕ) : Fin (K + 2) :=
  Fin.castSucc 0

/-- Column index $k+1$ corresponding to user $k$'s private stream $s_k$ in the $(K+2)$-column
precoder matrix $\mathbf{P}$. -/
def privateCol {K : ℕ} (k : Fin K) : Fin (K + 2) :=
  k.succ.castSucc

/-- Column index $K+1$ corresponding to the radar sequence $s_{\mathrm{r}}$ in the $(K+2)$-column
precoder matrix $\mathbf{P}$. -/
def radarCol (K : ℕ) : Fin (K + 2) :=
  Fin.last (K + 1)

@[simp]
lemma commonCol_val (K : ℕ) : (commonCol K).1 = 0 := rfl

@[simp]
lemma privateCol_val (k : Fin K) : (privateCol k).1 = k.1 + 1 := rfl

@[simp]
lemma radarCol_val (K : ℕ) : (radarCol K).1 = K + 1 := rfl

@[simp]
lemma commonCol_ne_privateCol (k : Fin K) : commonCol K ≠ privateCol k := by
  intro h
  have hval : (0 : ℕ) = k.1 + 1 := congrArg Fin.val h
  omega

@[simp]
lemma privateCol_ne_commonCol (k : Fin K) : privateCol k ≠ commonCol K :=
  (commonCol_ne_privateCol k).symm

@[simp]
lemma commonCol_ne_radarCol : commonCol K ≠ radarCol K := by
  intro h
  have hval : (0 : ℕ) = K + 1 := congrArg Fin.val h
  omega

@[simp]
lemma radarCol_ne_commonCol : radarCol K ≠ commonCol K :=
  commonCol_ne_radarCol.symm

@[simp]
lemma privateCol_ne_radarCol (k : Fin K) : privateCol k ≠ radarCol K := by
  intro h
  have hval : k.1 + 1 = K + 1 := congrArg Fin.val h
  omega

@[simp]
lemma radarCol_ne_privateCol (k : Fin K) : radarCol K ≠ privateCol k :=
  (privateCol_ne_radarCol k).symm

@[simp]
lemma privateCol_inj {k j : Fin K} : privateCol k = privateCol j ↔ k = j := by
  constructor
  · intro h
    ext
    have hval : k.1 + 1 = j.1 + 1 := congrArg Fin.val h
    omega
  · rintro rfl
    rfl

/-- Partition lemma decomposing a sum over all $K+2$ streams into the common stream, the $K$
private streams, and the radar sequence. -/
lemma sum_streams {M : Type*} [AddCommMonoid M] (f : Fin (K + 2) → M) :
    ∑ i : Fin (K + 2), f i =
      f (commonCol K) + (∑ k : Fin K, f (privateCol k)) + f (radarCol K) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [commonCol, privateCol, radarCol]

/-- The common-stream precoder vector $\mathbf{p}_{\mathrm{c}} \in \mathbb{C}^{N_{\mathrm{t}}}$ from
$\mathbf{P} = [\mathbf{p}_{\mathrm{c}}, \mathbf{p}_1, \dots, \mathbf{p}_K,
\mathbf{p}_{\mathrm{r}}]$. -/
def commonPrecoder (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : Fin N_t → ℂ :=
  fun n ↦ P n (commonCol K)

/-- The private-stream precoder vector $\mathbf{p}_k \in \mathbb{C}^{N_{\mathrm{t}}}$ for user $k$
from $\mathbf{P}$. -/
def privatePrecoder (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (k : Fin K) : Fin N_t → ℂ :=
  fun n ↦ P n (privateCol k)

/-- The radar-sequence precoder vector $\mathbf{p}_{\mathrm{r}} \in \mathbb{C}^{N_{\mathrm{t}}}$
from $\mathbf{P}$. -/
def radarPrecoder (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : Fin N_t → ℂ :=
  fun n ↦ P n (radarCol K)

lemma commonPrecoder_def (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    commonPrecoder P = fun n ↦ P n (commonCol K) := rfl

lemma privatePrecoder_def (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (k : Fin K) :
    privatePrecoder P k = fun n ↦ P n (privateCol k) := rfl

lemma radarPrecoder_def (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    radarPrecoder P = fun n ↦ P n (radarCol K) := rfl

lemma commonPrecoder_apply (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (n : Fin N_t) :
    commonPrecoder P n = P n (commonCol K) := rfl

lemma privatePrecoder_apply (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (k : Fin K) (n : Fin N_t) :
    privatePrecoder P k n = P n (privateCol k) := rfl

lemma radarPrecoder_apply (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (n : Fin N_t) :
    radarPrecoder P n = P n (radarCol K) := rfl

/-- Assembles the precoder matrix $\mathbf{P} = [\mathbf{p}_{\mathrm{c}}, \mathbf{p}_1, \dots,
\mathbf{p}_K, \mathbf{p}_{\mathrm{r}}] \in \mathbb{C}^{N_{\mathrm{t}} \times (K+2)}$ from its
common, private, and radar precoder columns. -/
def mkPrecoder (p_c : Fin N_t → ℂ) (p_priv : Fin K → Fin N_t → ℂ) (p_r : Fin N_t → ℂ) :
    Matrix (Fin N_t) (Fin (K + 2)) ℂ :=
  Matrix.of fun n i ↦
    if i.1 = 0 then p_c n
    else if hk : i.1 - 1 < K then p_priv ⟨i.1 - 1, hk⟩ n
    else p_r n

@[simp, grind =]
lemma commonPrecoder_mkPrecoder (p_c : Fin N_t → ℂ) (p_priv : Fin K → Fin N_t → ℂ)
    (p_r : Fin N_t → ℂ) :
    commonPrecoder (mkPrecoder p_c p_priv p_r) = p_c := by
  ext n
  simp [commonPrecoder, mkPrecoder, commonCol]

@[simp, grind =]
lemma privatePrecoder_mkPrecoder (p_c : Fin N_t → ℂ) (p_priv : Fin K → Fin N_t → ℂ)
    (p_r : Fin N_t → ℂ) (k : Fin K) :
    privatePrecoder (mkPrecoder p_c p_priv p_r) k = p_priv k := by
  ext n
  simp [privatePrecoder, mkPrecoder, privateCol, k.2]

@[simp, grind =]
lemma radarPrecoder_mkPrecoder (p_c : Fin N_t → ℂ) (p_priv : Fin K → Fin N_t → ℂ)
    (p_r : Fin N_t → ℂ) :
    radarPrecoder (mkPrecoder p_c p_priv p_r) = p_r := by
  ext n
  simp [radarPrecoder, mkPrecoder, radarCol]

@[simp]
lemma mkPrecoder_eta (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    mkPrecoder (commonPrecoder P) (privatePrecoder P) (radarPrecoder P) = P := by
  ext n i
  simp only [mkPrecoder, Matrix.of_apply, commonPrecoder, privatePrecoder, radarPrecoder]
  split_ifs with h0 hk
  · congr 1
    ext
    exact h0.symm
  · congr 1
    ext
    simp only [privateCol_val]
    omega
  · congr 1
    ext
    simp only [radarCol_val]
    omega

/-- The common-stream symbol $s_{\mathrm{c}}$ from the transmit vector
$\mathbf{s} = [s_{\mathrm{c}}, s_1, \dots, s_K, s_{\mathrm{r}}]^T \in \mathbb{C}^{K+2}$. -/
def commonSymbol (s : Fin (K + 2) → ℂ) : ℂ :=
  s (commonCol K)

/-- User $k$'s private-stream symbol $s_k$ from $\mathbf{s} \in \mathbb{C}^{K+2}$. -/
def privateSymbol (s : Fin (K + 2) → ℂ) (k : Fin K) : ℂ :=
  s (privateCol k)

/-- The radar-sequence symbol $s_{\mathrm{r}}$ from $\mathbf{s} \in \mathbb{C}^{K+2}$. -/
def radarSymbol (s : Fin (K + 2) → ℂ) : ℂ :=
  s (radarCol K)

/-- The common-stream power parameter
$P_{\mathrm{c}} = \lVert \mathbf{p}_{\mathrm{c}} \rVert_2$. -/
noncomputable def commonStreamPower (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  vecNorm (commonPrecoder P)

/-- The radar-sequence power parameter
$P_{\mathrm{r}} = \lVert \mathbf{p}_{\mathrm{r}} \rVert_2$. -/
noncomputable def radarStreamPower (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  vecNorm (radarPrecoder P)

@[simp]
lemma commonStreamPower_eq_zero_iff (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    commonStreamPower P = 0 ↔ commonPrecoder P = 0 :=
  vecNorm_eq_zero_iff _

@[simp]
lemma radarStreamPower_eq_zero_iff (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    radarStreamPower P = 0 ↔ radarPrecoder P = 0 :=
  vecNorm_eq_zero_iff _

/-- Baseband transmit signal $\mathbf{x} = \mathbf{P}\mathbf{s} \in \mathbb{C}^{N_{\mathrm{t}}}$. -/
def transmitSignal (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (s : Fin (K + 2) → ℂ) : Fin N_t → ℂ :=
  P *ᵥ s

lemma transmitSignal_def (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (s : Fin (K + 2) → ℂ) :
    transmitSignal P s = P *ᵥ s := rfl

/-- Decomposition of the baseband transmit signal into the common stream, private streams, and
radar sequence:
$\mathbf{x} = \mathbf{p}_{\mathrm{c}} s_{\mathrm{c}} + \sum_{k \in \mathcal{K}} \mathbf{p}_k s_k +
\mathbf{p}_{\mathrm{r}} s_{\mathrm{r}}$. -/
theorem transmitSignal_eq_streams (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (s : Fin (K + 2) → ℂ) :
    transmitSignal P s =
      commonSymbol s • commonPrecoder P +
        (∑ k : Fin K, privateSymbol s k • privatePrecoder P k) +
        radarSymbol s • radarPrecoder P := by
  ext n
  simp only [transmitSignal, mulVec, dotProduct, sum_streams, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, mul_comm (P n _), commonSymbol, commonPrecoder, privateSymbol,
    privatePrecoder, radarSymbol, radarPrecoder]

/-- Downlink received signal $y_k = \mathbf{h}_k^H \mathbf{x} + n_k$ at user $k$. -/
def receivedSignal (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (s : Fin (K + 2) → ℂ) (n_k : ℂ) : ℂ :=
  hermitianInner h_k (transmitSignal P s) + n_k

lemma receivedSignal_def (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (s : Fin (K + 2) → ℂ) (n_k : ℂ) :
    receivedSignal h_k P s n_k = hermitianInner h_k (transmitSignal P s) + n_k := rfl

/-- Expansion of the received signal at user $k$ into radar sequence, common stream, private
streams, and receiver noise:
$y_k = \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} s_{\mathrm{r}} +
\mathbf{h}_k^H \mathbf{p}_{\mathrm{c}} s_{\mathrm{c}} +
\mathbf{h}_k^H \sum_{j \in \mathcal{K}} \mathbf{p}_j s_j + n_k$. -/
theorem receivedSignal_eq_streams (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (s : Fin (K + 2) → ℂ) (n_k : ℂ) :
    receivedSignal h_k P s n_k =
      hermitianInner h_k (radarPrecoder P) * radarSymbol s +
        hermitianInner h_k (commonPrecoder P) * commonSymbol s +
        (∑ j : Fin K, hermitianInner h_k (privatePrecoder P j) * privateSymbol s j) + n_k := by
  rw [receivedSignal, transmitSignal_eq_streams, hermitianInner_add_right,
    hermitianInner_add_right, hermitianInner_smul_right, hermitianInner_smul_right]
  have hsum :
      hermitianInner h_k (∑ j : Fin K, privateSymbol s j • privatePrecoder P j) =
        ∑ j : Fin K, hermitianInner h_k (privatePrecoder P j) * privateSymbol s j := by
    simp only [hermitianInner_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum]
  ring

/-- The transmit waveform covariance matrix $\mathbf{R}_{\mathbf{x}} = \mathbf{P}\mathbf{P}^H$ under
$\mathbb{E}\{\mathbf{s}\mathbf{s}^H\} = \mathbf{I}_{K+2}$. -/
def transmitCovariance (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  P * Pᴴ

lemma transmitCovariance_def (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    transmitCovariance P = P * Pᴴ := rfl

theorem transmitCovariance_isHermitian (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    (transmitCovariance P).IsHermitian :=
  isHermitian_mul_conjTranspose_self P

theorem transmitCovariance_posSemidef (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    (transmitCovariance P).PosSemidef :=
  posSemidef_self_mul_conjTranspose P

/-- Rank-one outer product $\mathbf{u}\mathbf{u}^H$ of a complex column vector $\mathbf{u}$. -/
def outerProduct {n : Type*} (u : n → ℂ) : Matrix n n ℂ :=
  vecMulVec u (star u)

@[simp, grind =]
lemma outerProduct_apply {n : Type*} (u : n → ℂ) (i j : n) :
    outerProduct u i j = u i * star (u j) := rfl

/-- Decomposition of the transmit covariance matrix into common, private, and radar rank-one blocks:
$\mathbf{P}\mathbf{P}^H = \mathbf{p}_{\mathrm{c}}\mathbf{p}_{\mathrm{c}}^H +
\sum_{k \in \mathcal{K}} \mathbf{p}_k \mathbf{p}_k^H +
\mathbf{p}_{\mathrm{r}}\mathbf{p}_{\mathrm{r}}^H$. -/
theorem transmitCovariance_eq_outerProducts (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    transmitCovariance P =
      outerProduct (commonPrecoder P) +
        (∑ k : Fin K, outerProduct (privatePrecoder P k)) +
        outerProduct (radarPrecoder P) := by
  ext m n
  simp only [transmitCovariance, Matrix.mul_apply, conjTranspose_apply, sum_streams,
    Matrix.add_apply, Matrix.sum_apply, outerProduct_apply, commonPrecoder_apply,
    privatePrecoder_apply, radarPrecoder_apply]

/-- Average transmit power at antenna $n$:
$\mathrm{diag}(\mathbf{P}\mathbf{P}^H)_n = \sum_{i=1}^{K+2} \lvert P_{n,i} \rvert^2$. -/
def antennaTransmitPower (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (n : Fin N_t) : ℝ :=
  ∑ i : Fin (K + 2), Complex.normSq (P n i)

lemma antennaTransmitPower_def (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (n : Fin N_t) :
    antennaTransmitPower P n = ∑ i : Fin (K + 2), Complex.normSq (P n i) := rfl

lemma antennaTransmitPower_nonneg (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (n : Fin N_t) :
    0 ≤ antennaTransmitPower P n :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (P n i)

/-- The $(n,n)$-diagonal entry of $\mathbf{P}\mathbf{P}^H$ equals the real antenna power
`antennaTransmitPower P n`. -/
theorem transmitCovariance_diag_apply (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (n : Fin N_t) :
    transmitCovariance P n n = (antennaTransmitPower P n : ℂ) := by
  simp only [transmitCovariance, Matrix.mul_apply, conjTranspose_apply, antennaTransmitPower,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj]

/-- Total transmit power $\mathrm{tr}(\mathbf{P}\mathbf{P}^H) = \sum_{n=1}^{N_{\mathrm{t}}}
\mathrm{diag}(\mathbf{P}\mathbf{P}^H)_n$. -/
def totalTransmitPower (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  ∑ n : Fin N_t, antennaTransmitPower P n

lemma totalTransmitPower_def (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    totalTransmitPower P = ∑ n : Fin N_t, antennaTransmitPower P n := rfl

lemma totalTransmitPower_nonneg (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    0 ≤ totalTransmitPower P :=
  Finset.sum_nonneg fun n _ ↦ antennaTransmitPower_nonneg P n

/-- The trace of $\mathbf{P}\mathbf{P}^H$ equals `totalTransmitPower P`. -/
theorem trace_transmitCovariance (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    (transmitCovariance P).trace = (totalTransmitPower P : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, transmitCovariance_diag_apply, totalTransmitPower,
    Complex.ofReal_sum]

/-- Streamwise decomposition of the total transmit power:
$\mathrm{tr}(\mathbf{P}\mathbf{P}^H) = \lVert \mathbf{p}_{\mathrm{c}} \rVert_2^2 +
\sum_{k \in \mathcal{K}} \lVert \mathbf{p}_k \rVert_2^2 +
\lVert \mathbf{p}_{\mathrm{r}} \rVert_2^2$. -/
theorem totalTransmitPower_eq_streamNormSq (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    totalTransmitPower P =
      vecNormSq (commonPrecoder P) +
        (∑ k : Fin K, vecNormSq (privatePrecoder P k)) +
        vecNormSq (radarPrecoder P) := by
  simp only [totalTransmitPower, antennaTransmitPower, vecNormSq, commonPrecoder, privatePrecoder,
    radarPrecoder]
  rw [Finset.sum_comm]
  rw [sum_streams (fun i ↦ ∑ n : Fin N_t, Complex.normSq (P n i))]

/-! ### Section II-B, II-C, and II-D: Operating modes and baseline resource models -/

/-- Radar sequence disabled mode ($P_{\mathrm{r}} = 0$ and $\delta_{\mathrm{c}} = 0$). -/
def IsRadarDisabledMode (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : Prop :=
  radarPrecoder P = 0 ∧ δ_c = 0

/-- Radar sequence enabled with SIC mode ($\delta_{\mathrm{c}} = 0$). -/
def IsRadarSicMode (δ_c : ℝ) : Prop :=
  δ_c = 0

/-- Radar sequence enabled without SIC mode ($\delta_{\mathrm{c}} = 1$). -/
def IsRadarNoSicMode (δ_c : ℝ) : Prop :=
  δ_c = 1

/-- SDMA mode where the common stream is disabled ($P_{\mathrm{c}} = 0$). -/
def IsSdmaMode (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : Prop :=
  commonPrecoder P = 0

/-- Table I configuration 1: RSMA-assisted DFRC with radar sequence disabled
($P_{\mathrm{r}} = 0, \delta_{\mathrm{c}} = 0$). -/
def IsRsmaNoRadarMode (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : Prop :=
  radarPrecoder P = 0 ∧ δ_c = 0

/-- Table I configuration 2: RSMA-assisted DFRC with radar sequence enabled with SIC
($\delta_{\mathrm{c}} = 0$). -/
def IsRsmaRadarSicMode (δ_c : ℝ) : Prop :=
  δ_c = 0

/-- Table I configuration 3: RSMA-assisted DFRC with radar sequence enabled without SIC
($\delta_{\mathrm{c}} = 1$). -/
def IsRsmaRadarNoSicMode (δ_c : ℝ) : Prop :=
  δ_c = 1

/-- Table I configuration 4: SDMA-assisted DFRC with radar sequence disabled
($P_{\mathrm{c}} = 0, P_{\mathrm{r}} = 0, \delta_{\mathrm{c}} = 0$). -/
def IsSdmaNoRadarMode (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : Prop :=
  commonPrecoder P = 0 ∧ radarPrecoder P = 0 ∧ δ_c = 0

/-- Table I configuration 5: SDMA-assisted DFRC with radar sequence enabled with SIC
($P_{\mathrm{c}} = 0, \delta_{\mathrm{c}} = 0$). -/
def IsSdmaRadarSicMode (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : Prop :=
  commonPrecoder P = 0 ∧ δ_c = 0

/-- Table I configuration 6: SDMA-assisted DFRC with radar sequence enabled without SIC
($P_{\mathrm{c}} = 0, \delta_{\mathrm{c}} = 1$). -/
def IsSdmaRadarNoSicMode (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : Prop :=
  commonPrecoder P = 0 ∧ δ_c = 1

lemma isSdmaNoRadarMode_imp_isRsmaNoRadarMode {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} {δ_c : ℝ}
    (h : IsSdmaNoRadarMode P δ_c) : IsRsmaNoRadarMode P δ_c :=
  ⟨h.2.1, h.2.2⟩

lemma isSdmaNoRadarMode_imp_isSdmaRadarSicMode {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} {δ_c : ℝ}
    (h : IsSdmaNoRadarMode P δ_c) : IsSdmaRadarSicMode P δ_c :=
  ⟨h.1, h.2.2⟩

lemma isRsmaNoRadarMode_imp_isRsmaRadarSicMode {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} {δ_c : ℝ}
    (h : IsRsmaNoRadarMode P δ_c) : IsRsmaRadarSicMode δ_c :=
  h.2

/-- Table II Time-Division Radar-Communication (TDRC) resource allocation: communication time
fraction $t_{\mathrm{C}} = \alpha \in [0, 1]$, radar time fraction $t_{\mathrm{R}} = 1 - \alpha$,
and equal function power budgets $P_{\mathrm{R}} = P_{\mathrm{C}} = P_{\mathrm{t}}$. -/
def IsTdrcAllocation (α t_C t_R P_C P_R P_t : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ t_C = α ∧ t_R = 1 - α ∧ P_C = P_t ∧ P_R = P_t

/-- Table II Frequency-Division Radar-Communication (FDRC) resource allocation: full time allocation
$t_{\mathrm{C}} = t_{\mathrm{R}} = 1$ in orthogonal frequency bands with split power budget
$P_{\mathrm{R}} + P_{\mathrm{C}} = P_{\mathrm{t}}$. -/
def IsFdrcAllocation (t_C t_R P_C P_R P_t : ℝ) : Prop :=
  t_C = 1 ∧ t_R = 1 ∧ 0 ≤ P_C ∧ 0 ≤ P_R ∧ P_R + P_C = P_t

lemma tdrc_time_sum_eq_one {α t_C t_R P_C P_R P_t : ℝ}
    (h : IsTdrcAllocation α t_C t_R P_C P_R P_t) : t_C + t_R = 1 := by
  rcases h with ⟨_, _, rfl, rfl, _, _⟩
  ring

/-! ### Section III-A: SINRs, achievable rates, and Weighted Sum Rate (WSR) -/

/-- Denominator of the common-stream SINR $\gamma_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}})$ at
user $k$:
$\sum_{j \in \mathcal{K}} \lvert \mathbf{h}_k^H \mathbf{p}_j \rvert^2 +
\delta_{\mathrm{c}} \lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} \rvert^2 + 1$. -/
def commonSinrDenom (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : ℝ :=
  (∑ j : Fin K, Complex.normSq (hermitianInner h_k (privatePrecoder P j))) +
    δ_c * Complex.normSq (hermitianInner h_k (radarPrecoder P)) + 1

lemma commonSinrDenom_def (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) :
    commonSinrDenom h_k P δ_c =
      (∑ j : Fin K, Complex.normSq (hermitianInner h_k (privatePrecoder P j))) +
        δ_c * Complex.normSq (hermitianInner h_k (radarPrecoder P)) + 1 := rfl

/-- Denominator of the private-stream SINR $\gamma_k(\mathbf{P},\delta_{\mathrm{c}})$ at user $k$:
$\sum_{j \in \mathcal{K}, j \ne k} \lvert \mathbf{h}_k^H \mathbf{p}_j \rvert^2 +
\delta_{\mathrm{c}} \lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} \rvert^2 + 1$. -/
def privateSinrDenom (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ)
    (k : Fin K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, Complex.normSq (hermitianInner h_k (privatePrecoder P j))) +
    δ_c * Complex.normSq (hermitianInner h_k (radarPrecoder P)) + 1

lemma privateSinrDenom_def (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) :
    privateSinrDenom h_k P δ_c k =
      (∑ j ∈ Finset.univ.erase k, Complex.normSq (hermitianInner h_k (privatePrecoder P j))) +
        δ_c * Complex.normSq (hermitianInner h_k (radarPrecoder P)) + 1 := rfl

lemma one_le_privateSinrDenom (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    1 ≤ privateSinrDenom h_k P δ_c k := by
  unfold privateSinrDenom
  have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase k,
      Complex.normSq (hermitianInner h_k (privatePrecoder P j)) :=
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have h2 : 0 ≤ δ_c * Complex.normSq (hermitianInner h_k (radarPrecoder P)) :=
    mul_nonneg hδ (Complex.normSq_nonneg _)
  linarith

lemma privateSinrDenom_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    0 < privateSinrDenom h_k P δ_c k :=
  lt_of_lt_of_le zero_lt_one (one_le_privateSinrDenom h_k P hδ k)

lemma commonSinrDenom_eq_privateSinrDenom_add (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) (k : Fin K) :
    commonSinrDenom h_k P δ_c =
      privateSinrDenom h_k P δ_c k +
        Complex.normSq (hermitianInner h_k (privatePrecoder P k)) := by
  unfold commonSinrDenom privateSinrDenom
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  ring

lemma one_le_commonSinrDenom (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    1 ≤ commonSinrDenom h_k P δ_c := by
  unfold commonSinrDenom
  have h1 : 0 ≤ ∑ j : Fin K, Complex.normSq (hermitianInner h_k (privatePrecoder P j)) :=
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have h2 : 0 ≤ δ_c * Complex.normSq (hermitianInner h_k (radarPrecoder P)) :=
    mul_nonneg hδ (Complex.normSq_nonneg _)
  linarith

lemma commonSinrDenom_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    0 < commonSinrDenom h_k P δ_c :=
  lt_of_lt_of_le zero_lt_one (one_le_commonSinrDenom h_k P hδ)

/-- SINR $\gamma_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}})$ of decoding the common stream
$s_{\mathrm{c}}$ at user $k$:
$$\gamma_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}}) =
\frac{\lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{c}} \rvert^2}
{\sum_{j \in \mathcal{K}} \lvert \mathbf{h}_k^H \mathbf{p}_j \rvert^2 +
\delta_{\mathrm{c}} \lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} \rvert^2 + 1}.$$ -/
noncomputable def commonSinr (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) : ℝ :=
  Complex.normSq (hermitianInner h_k (commonPrecoder P)) / commonSinrDenom h_k P δ_c

lemma commonSinr_def (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) :
    commonSinr h_k P δ_c =
      Complex.normSq (hermitianInner h_k (commonPrecoder P)) / commonSinrDenom h_k P δ_c := rfl

/-- SINR $\gamma_k(\mathbf{P},\delta_{\mathrm{c}})$ of decoding the private stream $s_k$ at
user $k$:
$$\gamma_k(\mathbf{P},\delta_{\mathrm{c}}) =
\frac{\lvert \mathbf{h}_k^H \mathbf{p}_k \rvert^2}
{\sum_{j \in \mathcal{K}, j \ne k} \lvert \mathbf{h}_k^H \mathbf{p}_j \rvert^2 +
\delta_{\mathrm{c}} \lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} \rvert^2 + 1}.$$ -/
noncomputable def privateSinr (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) : ℝ :=
  Complex.normSq (hermitianInner h_k (privatePrecoder P k)) / privateSinrDenom h_k P δ_c k

lemma privateSinr_def (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) :
    privateSinr h_k P δ_c k =
      Complex.normSq (hermitianInner h_k (privatePrecoder P k)) /
        privateSinrDenom h_k P δ_c k := rfl

lemma commonSinr_nonneg (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    0 ≤ commonSinr h_k P δ_c :=
  div_nonneg (Complex.normSq_nonneg _) (commonSinrDenom_pos h_k P hδ).le

lemma privateSinr_nonneg (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    0 ≤ privateSinr h_k P δ_c k :=
  div_nonneg (Complex.normSq_nonneg _) (privateSinrDenom_pos h_k P hδ k).le

@[simp]
lemma commonSinr_eq_zero_of_isSdmaMode (h_k : Fin N_t → ℂ)
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} (hP : IsSdmaMode P) (δ_c : ℝ) :
    commonSinr h_k P δ_c = 0 := by
  unfold IsSdmaMode at hP
  simp [commonSinr, hP]

lemma commonSinr_eq_of_radarPrecoder_eq_zero (h_k : Fin N_t → ℂ)
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} (hr : radarPrecoder P = 0) (δ₁ δ₂ : ℝ) :
    commonSinr h_k P δ₁ = commonSinr h_k P δ₂ := by
  simp [commonSinr, commonSinrDenom, hr]

lemma privateSinr_eq_of_radarPrecoder_eq_zero (h_k : Fin N_t → ℂ)
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} (hr : radarPrecoder P = 0) (δ₁ δ₂ : ℝ) (k : Fin K) :
    privateSinr h_k P δ₁ k = privateSinr h_k P δ₂ k := by
  simp [privateSinr, privateSinrDenom, hr]

/-- Enabling SIC on the radar sequence ($\delta_{\mathrm{c}} = 0$ vs. $\delta_{\mathrm{c}} = 1$)
never decreases the common-stream SINR. -/
theorem commonSinr_one_le_zero (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    commonSinr h_k P 1 ≤ commonSinr h_k P 0 := by
  refine div_le_div_of_nonneg_left (Complex.normSq_nonneg _)
    (commonSinrDenom_pos h_k P le_rfl) ?_
  unfold commonSinrDenom
  have hr : 0 ≤ Complex.normSq (hermitianInner h_k (radarPrecoder P)) :=
    Complex.normSq_nonneg _
  linarith

/-- Enabling SIC on the radar sequence ($\delta_{\mathrm{c}} = 0$ vs. $\delta_{\mathrm{c}} = 1$)
never decreases the private-stream SINR. -/
theorem privateSinr_one_le_zero (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (k : Fin K) :
    privateSinr h_k P 1 k ≤ privateSinr h_k P 0 k := by
  refine div_le_div_of_nonneg_left (Complex.normSq_nonneg _)
    (privateSinrDenom_pos h_k P le_rfl k) ?_
  unfold privateSinrDenom
  have hr : 0 ≤ Complex.normSq (hermitianInner h_k (radarPrecoder P)) :=
    Complex.normSq_nonneg _
  linarith

/-- Achievable rate $R_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}}) =
\log_2(1 + \gamma_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}}))$ of decoding the common stream
$s_{\mathrm{c}}$ at user $k$. -/
noncomputable def commonRate (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) : ℝ :=
  Real.logb 2 (1 + commonSinr h_k P δ_c)

lemma commonRate_def (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) :
    commonRate h_k P δ_c = Real.logb 2 (1 + commonSinr h_k P δ_c) := rfl

/-- Achievable rate $R_k(\mathbf{P},\delta_{\mathrm{c}}) =
\log_2(1 + \gamma_k(\mathbf{P},\delta_{\mathrm{c}}))$ of decoding the private stream $s_k$ at
user $k$. -/
noncomputable def privateRate (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + privateSinr h_k P δ_c k)

lemma privateRate_def (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) :
    privateRate h_k P δ_c k = Real.logb 2 (1 + privateSinr h_k P δ_c k) := rfl

lemma commonRate_nonneg (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    0 ≤ commonRate h_k P δ_c := by
  refine Real.logb_nonneg one_lt_two ?_
  linarith [commonSinr_nonneg h_k P hδ]

lemma privateRate_nonneg (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    0 ≤ privateRate h_k P δ_c k := by
  refine Real.logb_nonneg one_lt_two ?_
  linarith [privateSinr_nonneg h_k P hδ k]

@[simp]
lemma commonRate_eq_zero_of_isSdmaMode (h_k : Fin N_t → ℂ)
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} (hP : IsSdmaMode P) (δ_c : ℝ) :
    commonRate h_k P δ_c = 0 := by
  simp [commonRate, hP]

theorem commonRate_one_le_zero (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    commonRate h_k P 1 ≤ commonRate h_k P 0 := by
  refine Real.logb_le_logb_of_le one_lt_two ?_ ?_
  · linarith [commonSinr_nonneg h_k P zero_le_one]
  · linarith [commonSinr_one_le_zero h_k P]

theorem privateRate_one_le_zero (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (k : Fin K) :
    privateRate h_k P 1 k ≤ privateRate h_k P 0 k := by
  refine Real.logb_le_logb_of_le one_lt_two ?_ ?_
  · linarith [privateSinr_nonneg h_k P zero_le_one k]
  · linarith [privateSinr_one_le_zero h_k P k]

/-- Common stream rate $R_{\mathrm{c}}(\mathbf{P},\delta_{\mathrm{c}}) =
\min_{k \in \mathcal{K}} R_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}})$ decodable by all $K$
users. -/
noncomputable def minCommonRate [NeZero K] (h : Fin K → Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ commonRate (h k) P δ_c

lemma minCommonRate_le [NeZero K] (h : Fin K → Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) (k : Fin K) :
    minCommonRate h P δ_c ≤ commonRate (h k) P δ_c :=
  Finset.inf'_le _ (Finset.mem_univ k)

lemma le_minCommonRate_iff [NeZero K] (h : Fin K → Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) (r : ℝ) :
    r ≤ minCommonRate h P δ_c ↔ ∀ k : Fin K, r ≤ commonRate (h k) P δ_c := by
  simp [minCommonRate]

/-- Weighted Sum Rate (WSR) for the RSMA-assisted DFRC system:
$$\mathrm{WSR}(\mathbf{P},\delta_{\mathrm{c}}) =
\sum_{k \in \mathcal{K}} \mu_k \left(C_k + R_k(\mathbf{P},\delta_{\mathrm{c}})\right).$$ -/
noncomputable def weightedSumRate (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ) (c : Fin K → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : ℝ :=
  ∑ k : Fin K, μ k * (c k + privateRate (h k) P δ_c k)

lemma weightedSumRate_def (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ) (c : Fin K → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) :
    weightedSumRate h μ c P δ_c =
      ∑ k : Fin K, μ k * (c k + privateRate (h k) P δ_c k) := rfl

/-- Weighted Sum Rate for SDMA-assisted DFRC obtained by setting $C_k = 0$ for all $k \in
\mathcal{K}$. -/
noncomputable def sdmaWeightedSumRate (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : ℝ :=
  ∑ k : Fin K, μ k * privateRate (h k) P δ_c k

@[simp]
lemma weightedSumRate_zero_common (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) :
    weightedSumRate h μ 0 P δ_c = sdmaWeightedSumRate h μ P δ_c := by
  simp [weightedSumRate, sdmaWeightedSumRate]

lemma sdmaWeightedSumRate_le_weightedSumRate (h : Fin K → Fin N_t → ℂ)
    {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k) {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) :
    sdmaWeightedSumRate h μ P δ_c ≤ weightedSumRate h μ c P δ_c := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hc k)) (hμ k)

/-! ### Section III-B: ULA steering vector and radar beampattern approximation MSE -/

/-- Uniform Linear Array (ULA) transmit steering vector
$\mathbf{a}(\theta) = [1, e^{\mathrm{j} 2\pi \Delta \sin\theta}, \dots,
e^{\mathrm{j} 2\pi (N_{\mathrm{t}}-1) \Delta \sin\theta}]^T \in \mathbb{C}^{N_{\mathrm{t}}}$. -/
noncomputable def steeringVector (N_t : ℕ) (Δ θ : ℝ) : Fin N_t → ℂ :=
  fun n ↦ Complex.exp (Complex.I * (2 * Real.pi * (n.1 : ℝ) * Δ * Real.sin θ : ℝ))

lemma steeringVector_def (N_t : ℕ) (Δ θ : ℝ) (n : Fin N_t) :
    steeringVector N_t Δ θ n =
      Complex.exp (Complex.I * (2 * Real.pi * (n.1 : ℝ) * Δ * Real.sin θ : ℝ)) := rfl

@[simp]
lemma normSq_steeringVector_apply (N_t : ℕ) (Δ θ : ℝ) (n : Fin N_t) :
    Complex.normSq (steeringVector N_t Δ θ n) = 1 := by
  rw [steeringVector_def, mul_comm Complex.I, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, one_pow]

@[simp]
lemma vecNormSq_steeringVector (N_t : ℕ) (Δ θ : ℝ) :
    vecNormSq (steeringVector N_t Δ θ) = (N_t : ℝ) := by
  simp [vecNormSq]

@[simp]
lemma hermitianInner_steeringVector_self (N_t : ℕ) (Δ θ : ℝ) :
    hermitianInner (steeringVector N_t Δ θ) (steeringVector N_t Δ θ) = (N_t : ℂ) := by
  rw [hermitianInner_self_eq_ofReal_vecNormSq, vecNormSq_steeringVector, Complex.ofReal_natCast]

/-- Transmit beampattern value $B(\mathbf{P},\theta) =
\mathbf{a}^H(\theta)\mathbf{P}\mathbf{P}^H\mathbf{a}(\theta)$ at azimuth angle $\theta$. -/
noncomputable def transmitBeampattern (Δ θ : ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  ∑ i : Fin (K + 2), Complex.normSq (hermitianInner (steeringVector N_t Δ θ) (fun n ↦ P n i))

lemma transmitBeampattern_def (Δ θ : ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    transmitBeampattern Δ θ P =
      ∑ i : Fin (K + 2),
        Complex.normSq (hermitianInner (steeringVector N_t Δ θ) (fun n ↦ P n i)) := rfl

lemma transmitBeampattern_nonneg (Δ θ : ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    0 ≤ transmitBeampattern Δ θ P :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Quadratic form identity showing that
$\mathbf{a}^H(\theta)\mathbf{P}\mathbf{P}^H\mathbf{a}(\theta)$ equals the real nonnegative
`transmitBeampattern Δ θ P`. -/
theorem hermitianInner_transmitCovariance_steeringVector (Δ θ : ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    hermitianInner (steeringVector N_t Δ θ)
        (transmitCovariance P *ᵥ steeringVector N_t Δ θ) =
      (transmitBeampattern Δ θ P : ℂ) := by
  have hquad :
      hermitianInner (steeringVector N_t Δ θ)
          (transmitCovariance P *ᵥ steeringVector N_t Δ θ) =
        hermitianInner (Pᴴ *ᵥ steeringVector N_t Δ θ) (Pᴴ *ᵥ steeringVector N_t Δ θ) := by
    rw [hermitianInner, hermitianInner, transmitCovariance, ← mulVec_mulVec, dotProduct_mulVec,
      star_mulVec, conjTranspose_conjTranspose]
  rw [hquad, hermitianInner_self_eq_ofReal_vecNormSq]
  congr 1
  unfold vecNormSq transmitBeampattern
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol :
      (Pᴴ *ᵥ steeringVector N_t Δ θ) i =
        star (hermitianInner (steeringVector N_t Δ θ) (fun n ↦ P n i)) := by
    simp [hermitianInner_apply, mulVec, dotProduct, mul_comm]
  rw [hcol, Complex.star_def, Complex.normSq_conj]

/-- Decomposition of the transmit beampattern at angle $\theta$ into contributions from the common
stream, private streams, and radar sequence:
$\mathbf{a}^H(\theta)\mathbf{P}\mathbf{P}^H\mathbf{a}(\theta) =
\lvert \mathbf{a}^H(\theta)\mathbf{p}_{\mathrm{c}} \rvert^2 +
\sum_{k \in \mathcal{K}} \lvert \mathbf{a}^H(\theta)\mathbf{p}_k \rvert^2 +
\lvert \mathbf{a}^H(\theta)\mathbf{p}_{\mathrm{r}} \rvert^2$. -/
theorem transmitBeampattern_eq_streams (Δ θ : ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    transmitBeampattern Δ θ P =
      Complex.normSq (hermitianInner (steeringVector N_t Δ θ) (commonPrecoder P)) +
        (∑ k : Fin K,
          Complex.normSq (hermitianInner (steeringVector N_t Δ θ) (privatePrecoder P k))) +
        Complex.normSq (hermitianInner (steeringVector N_t Δ θ) (radarPrecoder P)) := by
  unfold transmitBeampattern
  exact sum_streams (fun i ↦
    Complex.normSq (hermitianInner (steeringVector N_t Δ θ) (fun n ↦ P n i)))

/-- Radar beampattern approximation Mean Square Error (MSE) over $M$ azimuth angle grids:
$$\mathrm{MSE}(\mathbf{P}) =
\sum_{m=1}^M \left\lvert P_{\mathrm{d}}(\theta_m) -
\mathbf{a}^H(\theta_m)\mathbf{P}\mathbf{P}^H\mathbf{a}(\theta_m) \right\rvert^2.$$ -/
noncomputable def beampatternMse {M : ℕ} (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  ∑ m : Fin M, (P_d m - transmitBeampattern Δ (θ m) P) ^ 2

lemma beampatternMse_def {M : ℕ} (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    beampatternMse Δ θ P_d P =
      ∑ m : Fin M, (P_d m - transmitBeampattern Δ (θ m) P) ^ 2 := rfl

lemma beampatternMse_nonneg {M : ℕ} (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    0 ≤ beampatternMse Δ θ P_d P :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Radar beampattern approximation Root Mean Square Error (RMSE). -/
noncomputable def beampatternRmse {M : ℕ} (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  Real.sqrt (beampatternMse Δ θ P_d P)

lemma beampatternRmse_nonneg {M : ℕ} (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    0 ≤ beampatternRmse Δ θ P_d P :=
  Real.sqrt_nonneg _

@[simp]
lemma beampatternRmse_sq {M : ℕ} (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    beampatternRmse Δ θ P_d P ^ 2 = beampatternMse Δ θ P_d P :=
  Real.sq_sqrt (beampatternMse_nonneg Δ θ P_d P)

/-- Two precoder matrices with the same transmit covariance $\mathbf{P}\mathbf{P}^H$ have identical
transmit beampattern at every angle $\theta$. -/
theorem transmitBeampattern_eq_of_transmitCovariance_eq (Δ θ : ℝ)
    {P₁ P₂ : Matrix (Fin N_t) (Fin (K + 2)) ℂ}
    (hcov : transmitCovariance P₁ = transmitCovariance P₂) :
    transmitBeampattern Δ θ P₁ = transmitBeampattern Δ θ P₂ := by
  have h1 := hermitianInner_transmitCovariance_steeringVector Δ θ P₁
  have h2 := hermitianInner_transmitCovariance_steeringVector Δ θ P₂
  rw [hcov] at h1
  exact Complex.ofReal_injective (h1.symm.trans h2)

/-- Two precoder matrices with the same transmit covariance $\mathbf{P}\mathbf{P}^H$ have identical
beampattern approximation MSE. -/
theorem beampatternMse_eq_of_transmitCovariance_eq {M : ℕ} (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) {P₁ P₂ : Matrix (Fin N_t) (Fin (K + 2)) ℂ}
    (hcov : transmitCovariance P₁ = transmitCovariance P₂) :
    beampatternMse Δ θ P_d P₁ = beampatternMse Δ θ P_d P₂ := by
  simp only [beampatternMse, transmitBeampattern_eq_of_transmitCovariance_eq Δ _ hcov]

/-! ### Section III-C: Joint DFRC optimization problem formulation and mode comparison -/

/-- Joint DFRC objective function combining WSR maximization and radar beampattern approximation
MSE minimization with regularization weight $\lambda \in [0, 1]$:
$$(1 - \lambda)\sum_{k \in \mathcal{K}} \mu_k\left(C_k + R_k(\mathbf{P},\delta_{\mathrm{c}})\right)
- \lambda \sum_{m=1}^M \left\lvert P_{\mathrm{d}}(\theta_m) -
\mathbf{a}^H(\theta_m)\mathbf{P}\mathbf{P}^H\mathbf{a}(\theta_m) \right\rvert^2.$$ -/
noncomputable def dfrcObjective {M : ℕ} (lam : ℝ) (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ) (δ_c : ℝ)
    (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  (1 - lam) * weightedSumRate h μ c P δ_c - lam * beampatternMse Δ θ P_d P

lemma dfrcObjective_def {M : ℕ} (lam : ℝ) (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ) (δ_c : ℝ)
    (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    dfrcObjective lam h μ Δ θ P_d δ_c c P =
      (1 - lam) * weightedSumRate h μ c P δ_c - lam * beampatternMse Δ θ P_d P := rfl

/-- Common-stream decodability constraint:
$\sum_{k' \in \mathcal{K}} C_{k'} \le R_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}})$ for all
$k \in \mathcal{K}$. -/
def IsCommonRateFeasible (h : Fin K → Fin N_t → ℂ) (δ_c : ℝ) (c : Fin K → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : Prop :=
  ∀ k : Fin K, (∑ k' : Fin K, c k') ≤ commonRate (h k) P δ_c

lemma isCommonRateFeasible_iff (h : Fin K → Fin N_t → ℂ) (δ_c : ℝ) (c : Fin K → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    IsCommonRateFeasible h δ_c c P ↔
      ∀ k : Fin K, (∑ k' : Fin K, c k') ≤ commonRate (h k) P δ_c :=
  Iff.rfl

/-- Nonnegativity constraint $\mathbf{c} \ge 0$ on the common-rate split vector. -/
def IsNonnegRateSplit (c : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, 0 ≤ c k

/-- Uniform per-antenna average transmit power constraint:
$\mathrm{diag}(\mathbf{P}\mathbf{P}^H)_n = P_{\mathrm{t}} / N_{\mathrm{t}}$ for all
$n \in \{1, \dots, N_{\mathrm{t}}\}$. -/
def IsPerAntennaPowerFeasible (P_t : ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : Prop :=
  ∀ n : Fin N_t, antennaTransmitPower P n = P_t / (N_t : ℝ)

/-- Full feasibility predicate for the joint RSMA-assisted DFRC optimization problem. -/
def IsDfrcFeasible (h : Fin K → Fin N_t → ℂ) (P_t δ_c : ℝ) (c : Fin K → ℝ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : Prop :=
  IsCommonRateFeasible h δ_c c P ∧ IsNonnegRateSplit c ∧ IsPerAntennaPowerFeasible P_t P

/-- Any precoder matrix satisfying the uniform per-antenna power constraint
$\mathrm{diag}(\mathbf{P}\mathbf{P}^H) = \frac{P_{\mathrm{t}}}{N_{\mathrm{t}}} \mathbf{1}$ has
total transmit power $\mathrm{tr}(\mathbf{P}\mathbf{P}^H) = P_{\mathrm{t}}$. -/
theorem totalTransmitPower_eq_of_isPerAntennaPowerFeasible [NeZero N_t] {P_t : ℝ}
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} (hP : IsPerAntennaPowerFeasible P_t P) :
    totalTransmitPower P = P_t := by
  have hNt : (N_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_t)
  unfold IsPerAntennaPowerFeasible at hP
  unfold totalTransmitPower
  simp [hP, mul_div_cancel₀ _ hNt]

/-- Consequently, the uniform per-antenna power constraint implies the total transmit power budget
inequality $\mathrm{tr}(\mathbf{P}\mathbf{P}^H) \le P_{\mathrm{t}}$. -/
theorem totalTransmitPower_le_of_isPerAntennaPowerFeasible [NeZero N_t] {P_t : ℝ}
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} (hP : IsPerAntennaPowerFeasible P_t P) :
    totalTransmitPower P ≤ P_t :=
  (totalTransmitPower_eq_of_isPerAntennaPowerFeasible hP).le

/-- Streamwise decomposition of the average transmit power at antenna $n$. -/
theorem antennaTransmitPower_eq_streams (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (n : Fin N_t) :
    antennaTransmitPower P n =
      Complex.normSq (commonPrecoder P n) +
        (∑ k : Fin K, Complex.normSq (privatePrecoder P k n)) +
        Complex.normSq (radarPrecoder P n) :=
  sum_streams (fun i ↦ Complex.normSq (P n i))

/-- Precoder transformation that absorbs the radar sequence precoder $\mathbf{p}_{\mathrm{r}}$ of an
SDMA-with-radar-sequence precoder ($\mathbf{p}_{\mathrm{c}} = 0$) into the RSMA common-stream
precoder while disabling the dedicated radar sequence ($\mathbf{p}_{\mathrm{r}}' = 0$). -/
def absorbRadarIntoCommon (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    Matrix (Fin N_t) (Fin (K + 2)) ℂ :=
  mkPrecoder (radarPrecoder P) (privatePrecoder P) 0

@[simp]
lemma commonPrecoder_absorbRadarIntoCommon (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    commonPrecoder (absorbRadarIntoCommon P) = radarPrecoder P :=
  commonPrecoder_mkPrecoder _ _ _

@[simp]
lemma privatePrecoder_absorbRadarIntoCommon (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (k : Fin K) :
    privatePrecoder (absorbRadarIntoCommon P) k = privatePrecoder P k :=
  privatePrecoder_mkPrecoder _ _ _ k

@[simp]
lemma radarPrecoder_absorbRadarIntoCommon (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    radarPrecoder (absorbRadarIntoCommon P) = 0 :=
  radarPrecoder_mkPrecoder _ _ _

/-- For any SDMA precoder ($\mathbf{p}_{\mathrm{c}} = 0$), absorbing the radar sequence into the
RSMA common stream preserves the transmit covariance matrix $\mathbf{P}\mathbf{P}^H$ identically. -/
theorem transmitCovariance_absorbRadarIntoCommon {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ}
    (hSdma : IsSdmaMode P) :
    transmitCovariance (absorbRadarIntoCommon P) = transmitCovariance P := by
  unfold IsSdmaMode at hSdma
  rw [transmitCovariance_eq_outerProducts, transmitCovariance_eq_outerProducts]
  simp only [commonPrecoder_absorbRadarIntoCommon, privatePrecoder_absorbRadarIntoCommon,
    radarPrecoder_absorbRadarIntoCommon, hSdma]
  have hzero : outerProduct (0 : Fin N_t → ℂ) = 0 := by
    ext i j
    simp [outerProduct]
  rw [hzero, zero_add, add_zero, add_comm]

/-- Absorbing the radar sequence of an SDMA precoder into the RSMA common stream preserves each
antenna's average transmit power $\mathrm{diag}(\mathbf{P}\mathbf{P}^H)_n$. -/
theorem antennaTransmitPower_absorbRadarIntoCommon {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ}
    (hSdma : IsSdmaMode P) (n : Fin N_t) :
    antennaTransmitPower (absorbRadarIntoCommon P) n = antennaTransmitPower P n := by
  have h1 := transmitCovariance_diag_apply (absorbRadarIntoCommon P) n
  have h2 := transmitCovariance_diag_apply P n
  rw [transmitCovariance_absorbRadarIntoCommon hSdma] at h1
  exact Complex.ofReal_injective (h1.symm.trans h2)

/-- Absorbing the radar sequence of an SDMA precoder into the RSMA common stream preserves the
beampattern approximation MSE. -/
theorem beampatternMse_absorbRadarIntoCommon {M : ℕ} (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} (hSdma : IsSdmaMode P) :
    beampatternMse Δ θ P_d (absorbRadarIntoCommon P) = beampatternMse Δ θ P_d P :=
  beampatternMse_eq_of_transmitCovariance_eq Δ θ P_d
    (transmitCovariance_absorbRadarIntoCommon hSdma)

/-- Absorbing the radar sequence into the RSMA common stream (which is canceled by RSMA SIC before
decoding private streams) matches the private-stream SINR of SDMA with radar sequence and SIC
($\delta_{\mathrm{c}} = 0$). -/
theorem privateSinr_absorbRadarIntoCommon (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (k : Fin K) :
    privateSinr h_k (absorbRadarIntoCommon P) 0 k = privateSinr h_k P 0 k := by
  simp [privateSinr, privateSinrDenom]

/-- Absorbing the radar sequence into the RSMA common stream matches the private-stream rate of
SDMA with radar sequence and SIC ($\delta_{\mathrm{c}} = 0$). -/
theorem privateRate_absorbRadarIntoCommon (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (k : Fin K) :
    privateRate h_k (absorbRadarIntoCommon P) 0 k = privateRate h_k P 0 k := by
  simp [privateRate, privateSinr_absorbRadarIntoCommon]

/-- Any feasible point of SDMA-assisted DFRC with radar sequence and SIC ($\mathbf{p}_{\mathrm{c}} =
0, \mathbf{c} = 0, \delta_{\mathrm{c}} = 0$) embeds via `absorbRadarIntoCommon` into RSMA-assisted
DFRC without radar sequence ($\mathbf{p}_{\mathrm{r}}' = 0, \delta_{\mathrm{c}} = 0$) with at least
as high a joint DFRC objective value for every nonnegative common-rate split $\mathbf{c} \ge 0$
satisfying the common-rate constraint. -/
theorem dfrcObjective_sdma_le_rsma_noRadar_of_absorbRadar {M : ℕ} {lam : ℝ} (hlam : lam ≤ 1)
    (h : Fin K → Fin N_t → ℂ) {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ) {P_t : ℝ}
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} (hSdma : IsSdmaMode P)
    (hPow : IsPerAntennaPowerFeasible P_t P)
    {c : Fin K → ℝ} (hc_nonneg : IsNonnegRateSplit c)
    (hc_rate : IsCommonRateFeasible h 0 c (absorbRadarIntoCommon P)) :
    IsRsmaNoRadarMode (absorbRadarIntoCommon P) 0 ∧
      IsDfrcFeasible h P_t 0 c (absorbRadarIntoCommon P) ∧
      dfrcObjective lam h μ Δ θ P_d 0 0 P ≤
        dfrcObjective lam h μ Δ θ P_d 0 c (absorbRadarIntoCommon P) := by
  refine ⟨⟨radarPrecoder_absorbRadarIntoCommon P, rfl⟩, ?_, ?_⟩
  · refine ⟨hc_rate, hc_nonneg, fun n ↦ ?_⟩
    rw [antennaTransmitPower_absorbRadarIntoCommon hSdma n, hPow n]
  · unfold dfrcObjective
    rw [beampatternMse_absorbRadarIntoCommon Δ θ P_d hSdma]
    refine sub_le_sub_right ?_ _
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hlam)
    rw [weightedSumRate_zero_common]
    have hpriv :
        sdmaWeightedSumRate h μ P 0 =
          sdmaWeightedSumRate h μ (absorbRadarIntoCommon P) 0 := by
      unfold sdmaWeightedSumRate
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [privateRate_absorbRadarIntoCommon]
    rw [hpriv]
    exact sdmaWeightedSumRate_le_weightedSumRate h hμ hc_nonneg (absorbRadarIntoCommon P) 0

/-- Any feasible point of SDMA-assisted DFRC with radar sequence without SIC
($\mathbf{p}_{\mathrm{c}} = 0, \mathbf{c} = 0, \delta_{\mathrm{c}} = 1$) also embeds via
`absorbRadarIntoCommon` into RSMA-assisted DFRC without radar sequence
($\mathbf{p}_{\mathrm{r}}' = 0, \delta_{\mathrm{c}} = 0$) with at least as high a joint DFRC
objective value. -/
theorem dfrcObjective_sdmaNoSic_le_rsma_noRadar_of_absorbRadar {M : ℕ} {lam : ℝ} (hlam : lam ≤ 1)
    (h : Fin K → Fin N_t → ℂ) {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ) {P_t : ℝ}
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ} (hSdma : IsSdmaMode P)
    (hPow : IsPerAntennaPowerFeasible P_t P)
    {c : Fin K → ℝ} (hc_nonneg : IsNonnegRateSplit c)
    (hc_rate : IsCommonRateFeasible h 0 c (absorbRadarIntoCommon P)) :
    IsRsmaNoRadarMode (absorbRadarIntoCommon P) 0 ∧
      IsDfrcFeasible h P_t 0 c (absorbRadarIntoCommon P) ∧
      dfrcObjective lam h μ Δ θ P_d 1 0 P ≤
        dfrcObjective lam h μ Δ θ P_d 0 c (absorbRadarIntoCommon P) := by
  have h0 := dfrcObjective_sdma_le_rsma_noRadar_of_absorbRadar hlam h hμ Δ θ P_d hSdma hPow
    hc_nonneg hc_rate
  refine ⟨h0.1, h0.2.1, le_trans ?_ h0.2.2⟩
  unfold dfrcObjective
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hlam)) _
  rw [weightedSumRate_zero_common, weightedSumRate_zero_common]
  refine Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (privateRate_one_le_zero _ P k) (hμ k)

/-- Concrete non-vacuity witness showing that the joint DFRC feasibility constraints
(`IsDfrcFeasible`) are jointly satisfiable on a non-degenerate multi-antenna multi-user system
($N_{\mathrm{t}} = 2, K = 2, P_{\mathrm{t}} = 2$) with active common and private precoders and a
strictly positive common-rate split. -/
theorem exists_nondegenerate_isDfrcFeasible :
    ∃ (h : Fin 2 → Fin 2 → ℂ) (c : Fin 2 → ℝ) (P : Matrix (Fin 2) (Fin (2 + 2)) ℂ),
      commonPrecoder P ≠ 0 ∧
      (∀ k : Fin 2, privatePrecoder P k ≠ 0) ∧
      (∀ k : Fin 2, 0 < c k) ∧
      IsRsmaNoRadarMode P 0 ∧
      IsDfrcFeasible h 2 0 c P := by
  let h : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1
  let p_c : Fin 2 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  let p_priv : Fin 2 → Fin 2 → ℂ :=
    fun k _ ↦ if k.1 = 0 then (1 / 2 : ℂ) else (Real.sqrt 2 / 2 : ℂ)
  let P : Matrix (Fin 2) (Fin (2 + 2)) ℂ := mkPrecoder p_c p_priv 0
  let c : Fin 2 → ℝ := fun _ ↦ commonRate (h 0) P 0 / 2
  have hrate_pos : 0 < commonRate (h 0) P 0 := by
    rw [commonRate_def]
    refine Real.logb_pos one_lt_two ?_
    have hsinr_pos : 0 < commonSinr (h 0) P 0 := by
      rw [commonSinr_def]
      refine div_pos ?_ (commonSinrDenom_pos (h 0) P le_rfl)
      have hinner : hermitianInner (h 0) (commonPrecoder P) = 1 := by
        rw [hermitianInner_apply, Fin.sum_univ_two]
        simp [P, h, p_c]
        norm_num
      rw [hinner]
      norm_num
    linarith
  refine ⟨h, c, P, ?_, ?_, fun _ ↦ half_pos hrate_pos, ?_, ?_⟩
  · intro hc
    have h0 : p_c 0 = 0 := by
      simpa [P] using congrFun hc 0
    norm_num [p_c] at h0
  · intro k hk
    have h0 : p_priv k 0 = 0 := by
      simpa [P] using congrFun hk 0
    fin_cases k <;> norm_num [p_priv] at h0
  · exact ⟨by simp [P], rfl⟩
  · refine ⟨fun k ↦ ?_, fun _ ↦ (half_pos hrate_pos).le, fun n ↦ ?_⟩
    · have hk : h k = h 0 := rfl
      rw [hk, Fin.sum_univ_two]
      simp only [c]
      linarith
    · rw [antennaTransmitPower_eq_streams, Fin.sum_univ_two]
      simp only [P, commonPrecoder_mkPrecoder, privatePrecoder_mkPrecoder,
        radarPrecoder_mkPrecoder, p_c, p_priv, Fin.val_zero, ↓reduceIte, Fin.val_one,
        one_ne_zero, Pi.zero_apply, map_zero, add_zero, map_div₀, Complex.normSq_one,
        Complex.normSq_ofNat, Complex.normSq_ofReal]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith

end SystemModel

end Papers.arxiv_2103_07914
