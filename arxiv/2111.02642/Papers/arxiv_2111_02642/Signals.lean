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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2111_02642.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Received Signals, SINRs/SNRs, and Secrecy Capacities

Formalization of the effective legitimate and wiretap channel vectors/gains, received signals at
the base station and eavesdropper, successive interference cancellation (SIC) SINRs, worst-case
interference-free eavesdropper SNRs, Shannon channel capacity, and adaptive-rate wiretap secrecy
capacities.

## Main declarations

- `Papers.arxiv_2111_02642.effChannelI`, `Papers.arxiv_2111_02642.effChannelO`,
  `Papers.arxiv_2111_02642.eveChannelI`, `Papers.arxiv_2111_02642.eveChannelO`:
  effective legitimate and wiretap channels.
- `Papers.arxiv_2111_02642.bsReceivedSignal`, `Papers.arxiv_2111_02642.bsCombinedSignal`,
  `Papers.arxiv_2111_02642.eveReceivedSignal`: received signals at the BS and eavesdropper.
- `Papers.arxiv_2111_02642.legGainI`, `Papers.arxiv_2111_02642.legGainO`,
  `Papers.arxiv_2111_02642.legGainI_le_channelBound`,
  `Papers.arxiv_2111_02642.legGainO_le_channelBound`,
  `Papers.arxiv_2111_02642.eveGainI`, `Papers.arxiv_2111_02642.eveGainO`:
  effective channel gains and uniform Cauchy–Schwarz upper bounds.
- `Papers.arxiv_2111_02642.sinrI`, `Papers.arxiv_2111_02642.sinrO`,
  `Papers.arxiv_2111_02642.eveSnrI`, `Papers.arxiv_2111_02642.eveSnrO`,
  `Papers.arxiv_2111_02642.channelCapacity`, `Papers.arxiv_2111_02642.secrecyCapacity`,
  `Papers.arxiv_2111_02642.secrecyCapacityI`, `Papers.arxiv_2111_02642.secrecyCapacityO`,
  `Papers.arxiv_2111_02642.minSecrecyCapacity`: legitimate SINRs, wiretap SNRs, and secrecy
  capacities.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`):

- Section II (`STAR_NOMA_PLS_arxiv.tex:118-164`, eqs. `(1)`–`(6)`): `effChannelI`, `effChannelO`,
  `eveChannelI`, `eveChannelO`, `bsReceivedSignal`, `bsCombinedSignal`, `bsCombinedSignal_eq`,
  `eveReceivedSignal`, `legGainI`, `legGainO`, `eveGainI`, `eveGainO`, `sinrI`, `sinrO`,
  `eveSnrI`, `eveSnrO`.
- Section II-A (`STAR_NOMA_PLS_arxiv.tex:166-173`, eq. `(7)`): `channelCapacity`,
  `secrecyCapacity`, `secrecyCapacityI`, `secrecyCapacityO`, `minSecrecyCapacity`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_02642

/-! ### Received signals and channel gains -/

section SignalModel

variable {M N : ℕ}

/-- Effective STAR-RIS-assisted legitimate channel vector
$\mathbf{G}^H \bm{\Theta}^{\mathrm{t}} \mathbf{h}_{\mathrm{I},\mathrm{S}} \in \mathbb{C}^M$ for
the indoor user. -/
def effChannelI (C : StarRisChannel M N) (S : StarRisSurface N) : Fin M → ℂ :=
  C.Gᴴ *ᵥ (S.matT *ᵥ C.hI)

/-- Definitional unfolding of `effChannelI`. -/
theorem effChannelI_def (C : StarRisChannel M N) (S : StarRisSurface N) :
    effChannelI C S = C.Gᴴ *ᵥ (S.matT *ᵥ C.hI) := by rfl

/-- Effective STAR-RIS-assisted legitimate channel vector
$\mathbf{G}^H \bm{\Theta}^{\mathrm{r}} \mathbf{h}_{\mathrm{O},\mathrm{S}} \in \mathbb{C}^M$ for
the outdoor user. -/
def effChannelO (C : StarRisChannel M N) (S : StarRisSurface N) : Fin M → ℂ :=
  C.Gᴴ *ᵥ (S.matR *ᵥ C.hO)

/-- Definitional unfolding of `effChannelO`. -/
theorem effChannelO_def (C : StarRisChannel M N) (S : StarRisSurface N) :
    effChannelO C S = C.Gᴴ *ᵥ (S.matR *ᵥ C.hO) := by rfl

/-- Effective STAR-RIS-assisted wiretap channel coefficient
$\mathbf{h}_{\mathrm{E},\mathrm{S}}^H \bm{\Theta}^{\mathrm{t}} \mathbf{h}_{\mathrm{I},\mathrm{S}}
\in \mathbb{C}$ for the indoor user. -/
def eveChannelI (C : StarRisChannel M N) (S : StarRisSurface N) : ℂ :=
  star C.hE ⬝ᵥ (S.matT *ᵥ C.hI)

/-- Definitional unfolding of `eveChannelI`. -/
theorem eveChannelI_def (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveChannelI C S = star C.hE ⬝ᵥ (S.matT *ᵥ C.hI) := by rfl

/-- Elementwise sum expansion of `eveChannelI`. -/
theorem eveChannelI_eq_sum (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveChannelI C S = ∑ n : Fin N, star (C.hE n) * (S.vecT n * C.hI n) := by
  simp [eveChannelI_def C S, dotProduct, StarRisSurface.matT_mulVec]

/-- Effective STAR-RIS-assisted wiretap channel coefficient
$\mathbf{h}_{\mathrm{E},\mathrm{S}}^H \bm{\Theta}^{\mathrm{r}} \mathbf{h}_{\mathrm{O},\mathrm{S}}
\in \mathbb{C}$ for the outdoor user. -/
def eveChannelO (C : StarRisChannel M N) (S : StarRisSurface N) : ℂ :=
  star C.hE ⬝ᵥ (S.matR *ᵥ C.hO)

/-- Definitional unfolding of `eveChannelO`. -/
theorem eveChannelO_def (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveChannelO C S = star C.hE ⬝ᵥ (S.matR *ᵥ C.hO) := by rfl

/-- Elementwise sum expansion of `eveChannelO`. -/
theorem eveChannelO_eq_sum (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveChannelO C S = ∑ n : Fin N, star (C.hE n) * (S.vecR n * C.hO n) := by
  simp [eveChannelO_def C S, dotProduct, StarRisSurface.matR_mulVec]

/-- Base-station received signal vector
$\mathbf{x}_{\mathrm{B}} = (\mathbf{G}^H \bm{\Theta}^{\mathrm{t}}
\mathbf{h}_{\mathrm{I},\mathrm{S}}) \sqrt{P_{\mathrm{I}}} s_{\mathrm{I}} +
(\mathbf{G}^H \bm{\Theta}^{\mathrm{r}} \mathbf{h}_{\mathrm{O},\mathrm{S}})
\sqrt{P_{\mathrm{O}}} s_{\mathrm{O}} + \mathbf{n}_{\mathrm{B}}$. -/
def bsReceivedSignal (C : StarRisChannel M N) (S : StarRisSurface N)
    (pI pO : ℝ) (sI sO : ℂ) (nB : Fin M → ℂ) : Fin M → ℂ :=
  ((Real.sqrt pI : ℂ) * sI) • effChannelI C S +
    ((Real.sqrt pO : ℂ) * sO) • effChannelO C S + nB

/-- Definitional unfolding of `bsReceivedSignal`. -/
theorem bsReceivedSignal_def (C : StarRisChannel M N) (S : StarRisSurface N)
    (pI pO : ℝ) (sI sO : ℂ) (nB : Fin M → ℂ) : bsReceivedSignal C S pI pO sI sO nB =
    ((Real.sqrt pI : ℂ) * sI) • effChannelI C S +
      ((Real.sqrt pO : ℂ) * sO) • effChannelO C S + nB := by rfl

/-- Combined scalar signal at the base station after receive beamforming:
$y_{\mathrm{B}} = \mathbf{w}^H \mathbf{x}_{\mathrm{B}}$. -/
def bsCombinedSignal (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (pI pO : ℝ) (sI sO : ℂ) (nB : Fin M → ℂ) : ℂ :=
  star w.vec ⬝ᵥ bsReceivedSignal C S pI pO sI sO nB

/-- Definitional unfolding of `bsCombinedSignal`. -/
theorem bsCombinedSignal_def (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (pI pO : ℝ) (sI sO : ℂ) (nB : Fin M → ℂ) :
    bsCombinedSignal C S w pI pO sI sO nB =
      star w.vec ⬝ᵥ bsReceivedSignal C S pI pO sI sO nB := by rfl

/-- Expansion of the receive-beamformed base-station signal $y_{\mathrm{B}}$ into indoor signal,
outdoor signal, and combined noise terms. -/
theorem bsCombinedSignal_eq (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (pI pO : ℝ) (sI sO : ℂ) (nB : Fin M → ℂ) :
    bsCombinedSignal C S w pI pO sI sO nB =
      (star w.vec ⬝ᵥ effChannelI C S) * (Real.sqrt pI : ℂ) * sI +
        (star w.vec ⬝ᵥ effChannelO C S) * (Real.sqrt pO : ℂ) * sO +
        star w.vec ⬝ᵥ nB := by
  rw [bsCombinedSignal_def C S w, bsReceivedSignal_def C S]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Wiretapped scalar signal at the eavesdropper:
$y_{\mathrm{E}} = (\mathbf{h}_{\mathrm{E},\mathrm{S}}^H \bm{\Theta}^{\mathrm{t}}
\mathbf{h}_{\mathrm{I},\mathrm{S}}) \sqrt{P_{\mathrm{I}}} s_{\mathrm{I}} +
(\mathbf{h}_{\mathrm{E},\mathrm{S}}^H \bm{\Theta}^{\mathrm{r}} \mathbf{h}_{\mathrm{O},\mathrm{S}})
\sqrt{P_{\mathrm{O}}} s_{\mathrm{O}} + n_{\mathrm{E}}$. -/
def eveReceivedSignal (C : StarRisChannel M N) (S : StarRisSurface N)
    (pI pO : ℝ) (sI sO nE : ℂ) : ℂ :=
  eveChannelI C S * (Real.sqrt pI : ℂ) * sI +
    eveChannelO C S * (Real.sqrt pO : ℂ) * sO + nE

/-- Definitional unfolding of `eveReceivedSignal`. -/
theorem eveReceivedSignal_def (C : StarRisChannel M N) (S : StarRisSurface N)
    (pI pO : ℝ) (sI sO nE : ℂ) : eveReceivedSignal C S pI pO sI sO nE =
    eveChannelI C S * (Real.sqrt pI : ℂ) * sI +
      eveChannelO C S * (Real.sqrt pO : ℂ) * sO + nE := by rfl

/-- Legitimate effective channel gain $|\mathbf{w}^H \mathbf{G}^H \bm{\Theta}^{\mathrm{t}}
\mathbf{h}_{\mathrm{I},\mathrm{S}}|^2$ for the indoor user. -/
def legGainI (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M) : ℝ :=
  ‖star w.vec ⬝ᵥ effChannelI C S‖ ^ 2

/-- Definitional unfolding of `legGainI`. -/
theorem legGainI_def (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M) :
    legGainI C S w = ‖star w.vec ⬝ᵥ effChannelI C S‖ ^ 2 := by rfl

/-- Nonnegativity of `legGainI`. -/
@[simp] theorem legGainI_nonneg (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) : 0 ≤ legGainI C S w := by
  rw [legGainI_def C S w]
  exact sq_nonneg _

/-- Legitimate effective channel gain $|\mathbf{w}^H \mathbf{G}^H \bm{\Theta}^{\mathrm{r}}
\mathbf{h}_{\mathrm{O},\mathrm{S}}|^2$ for the outdoor user. -/
def legGainO (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M) : ℝ :=
  ‖star w.vec ⬝ᵥ effChannelO C S‖ ^ 2

/-- Definitional unfolding of `legGainO`. -/
theorem legGainO_def (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M) :
    legGainO C S w = ‖star w.vec ⬝ᵥ effChannelO C S‖ ^ 2 := by rfl

/-- Nonnegativity of `legGainO`. -/
@[simp] theorem legGainO_nonneg (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) : 0 ≤ legGainO C S w := by
  rw [legGainO_def C S w]
  exact sq_nonneg _

private lemma norm_dotProduct_sq_le {K : ℕ} (u v : Fin K → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ k : Fin K, ‖u k‖ ^ 2) * (∑ k : Fin K, ‖v k‖ ^ 2) := by
  calc
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ k : Fin K, ‖star (u k) * v k‖) ^ 2 := by
      gcongr
      exact norm_sum_le Finset.univ (fun k ↦ star (u k) * v k)
    _ = (∑ k : Fin K, ‖u k‖ * ‖v k‖) ^ 2 := by simp
    _ ≤ (∑ k : Fin K, ‖u k‖ ^ 2) * (∑ k : Fin K, ‖v k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖u k‖) (fun k ↦ ‖v k‖)

private lemma sum_norm_conjTranspose_mulVec_sq_le (G : Matrix (Fin N) (Fin M) ℂ)
    (z : Fin N → ℂ) :
    (∑ m : Fin M, ‖(Gᴴ *ᵥ z) m‖ ^ 2) ≤
      (∑ m : Fin M, ∑ n : Fin N, ‖G n m‖ ^ 2) * (∑ n : Fin N, ‖z n‖ ^ 2) := by
  calc
    (∑ m : Fin M, ‖(Gᴴ *ᵥ z) m‖ ^ 2)
      = ∑ m : Fin M, ‖star (fun n ↦ G n m) ⬝ᵥ z‖ ^ 2 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rfl
    _ ≤ ∑ m : Fin M, (∑ n : Fin N, ‖G n m‖ ^ 2) * (∑ n : Fin N, ‖z n‖ ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ norm_dotProduct_sq_le (fun n ↦ G n m) z
    _ = (∑ m : Fin M, ∑ n : Fin N, ‖G n m‖ ^ 2) * (∑ n : Fin N, ‖z n‖ ^ 2) := by
          rw [← Finset.sum_mul]

/-- Uniform channel-dependent upper bound on `legGainI` across all STAR-RIS configurations and
unit-norm receive beamformers. -/
theorem legGainI_le_channelBound (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) :
    legGainI C S w ≤
      (∑ m : Fin M, ∑ n : Fin N, ‖C.G n m‖ ^ 2) * (∑ n : Fin N, ‖C.hI n‖ ^ 2) := by
  rw [legGainI_def, effChannelI_def]
  calc
    ‖star w.vec ⬝ᵥ (C.Gᴴ *ᵥ (S.matT *ᵥ C.hI))‖ ^ 2
      ≤ (∑ m : Fin M, ‖w.vec m‖ ^ 2) * (∑ m : Fin M, ‖(C.Gᴴ *ᵥ (S.matT *ᵥ C.hI)) m‖ ^ 2) :=
          norm_dotProduct_sq_le w.vec _
    _ = ∑ m : Fin M, ‖(C.Gᴴ *ᵥ (S.matT *ᵥ C.hI)) m‖ ^ 2 := by rw [w.sum_normSq_vec, one_mul]
    _ ≤ (∑ m : Fin M, ∑ n : Fin N, ‖C.G n m‖ ^ 2) * (∑ n : Fin N, ‖(S.matT *ᵥ C.hI) n‖ ^ 2) :=
          sum_norm_conjTranspose_mulVec_sq_le C.G (S.matT *ᵥ C.hI)
    _ ≤ (∑ m : Fin M, ∑ n : Fin N, ‖C.G n m‖ ^ 2) * (∑ n : Fin N, ‖C.hI n‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          rw [StarRisSurface.matT_mulVec, norm_mul, mul_pow, S.normSq_vecT]
          exact mul_le_of_le_one_left (sq_nonneg _) (S.betaT_le_one n)

/-- Uniform channel-dependent upper bound on `legGainO` across all STAR-RIS configurations and
unit-norm receive beamformers. -/
theorem legGainO_le_channelBound (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) :
    legGainO C S w ≤
      (∑ m : Fin M, ∑ n : Fin N, ‖C.G n m‖ ^ 2) * (∑ n : Fin N, ‖C.hO n‖ ^ 2) := by
  rw [legGainO_def, effChannelO_def]
  calc
    ‖star w.vec ⬝ᵥ (C.Gᴴ *ᵥ (S.matR *ᵥ C.hO))‖ ^ 2
      ≤ (∑ m : Fin M, ‖w.vec m‖ ^ 2) * (∑ m : Fin M, ‖(C.Gᴴ *ᵥ (S.matR *ᵥ C.hO)) m‖ ^ 2) :=
          norm_dotProduct_sq_le w.vec _
    _ = ∑ m : Fin M, ‖(C.Gᴴ *ᵥ (S.matR *ᵥ C.hO)) m‖ ^ 2 := by rw [w.sum_normSq_vec, one_mul]
    _ ≤ (∑ m : Fin M, ∑ n : Fin N, ‖C.G n m‖ ^ 2) * (∑ n : Fin N, ‖(S.matR *ᵥ C.hO) n‖ ^ 2) :=
          sum_norm_conjTranspose_mulVec_sq_le C.G (S.matR *ᵥ C.hO)
    _ ≤ (∑ m : Fin M, ∑ n : Fin N, ‖C.G n m‖ ^ 2) * (∑ n : Fin N, ‖C.hO n‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          rw [StarRisSurface.matR_mulVec, norm_mul, mul_pow, S.normSq_vecR]
          exact mul_le_of_le_one_left (sq_nonneg _) (S.betaR_le_one n)

/-- Wiretap effective channel gain $|\mathbf{h}_{\mathrm{E},\mathrm{S}}^H \bm{\Theta}^{\mathrm{t}}
\mathbf{h}_{\mathrm{I},\mathrm{S}}|^2$ for the indoor user. -/
def eveGainI (C : StarRisChannel M N) (S : StarRisSurface N) : ℝ := ‖eveChannelI C S‖ ^ 2

/-- Definitional unfolding of `eveGainI`. -/
theorem eveGainI_def (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveGainI C S = ‖eveChannelI C S‖ ^ 2 := by rfl

/-- Nonnegativity of `eveGainI`. -/
@[simp] theorem eveGainI_nonneg (C : StarRisChannel M N) (S : StarRisSurface N) :
    0 ≤ eveGainI C S := by
  rw [eveGainI_def C S]
  exact sq_nonneg _

/-- Wiretap effective channel gain $|\mathbf{h}_{\mathrm{E},\mathrm{S}}^H \bm{\Theta}^{\mathrm{r}}
\mathbf{h}_{\mathrm{O},\mathrm{S}}|^2$ for the outdoor user. -/
def eveGainO (C : StarRisChannel M N) (S : StarRisSurface N) : ℝ := ‖eveChannelO C S‖ ^ 2

/-- Definitional unfolding of `eveGainO`. -/
theorem eveGainO_def (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveGainO C S = ‖eveChannelO C S‖ ^ 2 := by rfl

/-- Nonnegativity of `eveGainO`. -/
@[simp] theorem eveGainO_nonneg (C : StarRisChannel M N) (S : StarRisSurface N) :
    0 ≤ eveGainO C S := by
  rw [eveGainO_def C S]
  exact sq_nonneg _

/-! ### Legitimate SINRs and worst-case eavesdropper SNRs -/

/-- Received SINR at the base station for decoding the indoor user signal $s_{\mathrm{I}}$. -/
def sinrI (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
    (order : SicOrder) (pI pO : ℝ) : ℝ :=
  (pI * legGainI C S w) /
    (order.uI * pO * legGainO C S w + C.noiseVar * ∑ m : Fin M, ‖w.vec m‖ ^ 2)

/-- Definitional unfolding of `sinrI`. -/
theorem sinrI_def (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
    (order : SicOrder) (pI pO : ℝ) : sinrI C S w order pI pO =
    (pI * legGainI C S w) /
      (order.uI * pO * legGainO C S w + C.noiseVar * ∑ m : Fin M, ‖w.vec m‖ ^ 2) := by rfl

/-- Simplified expression for `sinrI` using $\|\mathbf{w}\|^2 = 1$. -/
theorem sinrI_eq (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
    (order : SicOrder) (pI pO : ℝ) :
    sinrI C S w order pI pO =
      (pI * legGainI C S w) / (order.uI * pO * legGainO C S w + C.noiseVar) := by
  rw [sinrI_def C S w order pI pO, w.sum_normSq_vec, mul_one]

/-- Indoor-user SINR when the indoor user is decoded first ($u_{\mathrm{I}} = 1$). -/
@[simp] theorem sinrI_indoorFirst (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (pI pO : ℝ) :
    sinrI C S w .indoorFirst pI pO =
      (pI * legGainI C S w) / (pO * legGainO C S w + C.noiseVar) := by
  rw [sinrI_eq C S w .indoorFirst pI pO, SicOrder.uI_indoorFirst, one_mul]

/-- Indoor-user SNR when the outdoor user is decoded first ($u_{\mathrm{I}} = 0$). -/
@[simp] theorem sinrI_outdoorFirst (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (pI pO : ℝ) :
    sinrI C S w .outdoorFirst pI pO = (pI * legGainI C S w) / C.noiseVar := by
  rw [sinrI_eq C S w .outdoorFirst pI pO, SicOrder.uI_outdoorFirst, zero_mul, zero_mul, zero_add]

/-- Nonnegativity of `sinrI` for nonnegative transmit powers
$P_{\mathrm{I}}, P_{\mathrm{O}} \ge 0$. -/
theorem sinrI_nonneg (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
    (order : SicOrder) {pI pO : ℝ} (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    0 ≤ sinrI C S w order pI pO := by
  rw [sinrI_eq]
  exact div_nonneg (mul_nonneg hpI (legGainI_nonneg C S w))
    (add_nonneg (mul_nonneg (mul_nonneg order.uI_nonneg hpO) (legGainO_nonneg C S w))
      C.noiseVar_nonneg)

/-- Received SINR at the base station for decoding the outdoor user signal $s_{\mathrm{O}}$. -/
def sinrO (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
    (order : SicOrder) (pI pO : ℝ) : ℝ :=
  (pO * legGainO C S w) /
    (order.uO * pI * legGainI C S w + C.noiseVar * ∑ m : Fin M, ‖w.vec m‖ ^ 2)

/-- Definitional unfolding of `sinrO`. -/
theorem sinrO_def (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
    (order : SicOrder) (pI pO : ℝ) : sinrO C S w order pI pO =
    (pO * legGainO C S w) /
      (order.uO * pI * legGainI C S w + C.noiseVar * ∑ m : Fin M, ‖w.vec m‖ ^ 2) := by rfl

/-- Simplified expression for `sinrO` using $\|\mathbf{w}\|^2 = 1$. -/
theorem sinrO_eq (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
    (order : SicOrder) (pI pO : ℝ) :
    sinrO C S w order pI pO =
      (pO * legGainO C S w) / (order.uO * pI * legGainI C S w + C.noiseVar) := by
  rw [sinrO_def C S w order pI pO, w.sum_normSq_vec, mul_one]

/-- Outdoor-user SNR when the indoor user is decoded first ($u_{\mathrm{O}} = 0$). -/
@[simp] theorem sinrO_indoorFirst (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (pI pO : ℝ) :
    sinrO C S w .indoorFirst pI pO = (pO * legGainO C S w) / C.noiseVar := by
  rw [sinrO_eq C S w .indoorFirst pI pO, SicOrder.uO_indoorFirst, zero_mul, zero_mul, zero_add]

/-- Outdoor-user SINR when the outdoor user is decoded first ($u_{\mathrm{O}} = 1$). -/
@[simp] theorem sinrO_outdoorFirst (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (pI pO : ℝ) :
    sinrO C S w .outdoorFirst pI pO =
      (pO * legGainO C S w) / (pI * legGainI C S w + C.noiseVar) := by
  rw [sinrO_eq C S w .outdoorFirst pI pO, SicOrder.uO_outdoorFirst, one_mul]

/-- Nonnegativity of `sinrO` for nonnegative transmit powers
$P_{\mathrm{I}}, P_{\mathrm{O}} \ge 0$. -/
theorem sinrO_nonneg (C : StarRisChannel M N) (S : StarRisSurface N) (w : ReceiveBeamformer M)
    (order : SicOrder) {pI pO : ℝ} (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    0 ≤ sinrO C S w order pI pO := by
  rw [sinrO_eq]
  exact div_nonneg (mul_nonneg hpO (legGainO_nonneg C S w))
    (add_nonneg (mul_nonneg (mul_nonneg order.uO_nonneg hpI) (legGainI_nonneg C S w))
      C.noiseVar_nonneg)

/-- Worst-case interference-free received SNR at the eavesdropper for the indoor user signal. -/
def eveSnrI (C : StarRisChannel M N) (S : StarRisSurface N) (pI : ℝ) : ℝ :=
  (pI * eveGainI C S) / C.noiseVar

/-- Definitional unfolding of `eveSnrI`. -/
theorem eveSnrI_def (C : StarRisChannel M N) (S : StarRisSurface N) (pI : ℝ) :
    eveSnrI C S pI = (pI * eveGainI C S) / C.noiseVar := by rfl

/-- Nonnegativity of `eveSnrI` for nonnegative transmit power $P_{\mathrm{I}} \ge 0$. -/
theorem eveSnrI_nonneg (C : StarRisChannel M N) (S : StarRisSurface N) {pI : ℝ} (hpI : 0 ≤ pI) :
    0 ≤ eveSnrI C S pI := by
  rw [eveSnrI_def]
  exact div_nonneg (mul_nonneg hpI (eveGainI_nonneg C S)) C.noiseVar_nonneg

/-- Worst-case interference-free received SNR at the eavesdropper for the outdoor user signal. -/
def eveSnrO (C : StarRisChannel M N) (S : StarRisSurface N) (pO : ℝ) : ℝ :=
  (pO * eveGainO C S) / C.noiseVar

/-- Definitional unfolding of `eveSnrO`. -/
theorem eveSnrO_def (C : StarRisChannel M N) (S : StarRisSurface N) (pO : ℝ) :
    eveSnrO C S pO = (pO * eveGainO C S) / C.noiseVar := by rfl

/-- Nonnegativity of `eveSnrO` for nonnegative transmit power $P_{\mathrm{O}} \ge 0$. -/
theorem eveSnrO_nonneg (C : StarRisChannel M N) (S : StarRisSurface N) {pO : ℝ} (hpO : 0 ≤ pO) :
    0 ≤ eveSnrO C S pO := by
  rw [eveSnrO_def]
  exact div_nonneg (mul_nonneg hpO (eveGainO_nonneg C S)) C.noiseVar_nonneg

@[simp] theorem sinrI_zero_left (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pO : ℝ) :
    sinrI C S w order 0 pO = 0 := by simp [sinrI_eq C S w order 0 pO]

@[simp] theorem sinrO_zero_right (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI : ℝ) :
    sinrO C S w order pI 0 = 0 := by simp [sinrO_eq C S w order pI 0]

@[simp] theorem eveSnrI_zero (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveSnrI C S 0 = 0 := by simp [eveSnrI_def C S 0]

@[simp] theorem eveSnrO_zero (C : StarRisChannel M N) (S : StarRisSurface N) :
    eveSnrO C S 0 = 0 := by simp [eveSnrO_def C S 0]

end SignalModel

/-! ### Channel capacity and adaptive-rate wiretap secrecy capacities -/

/-- Shannon channel capacity $\log_2(1 + \gamma)$ in bits/s/Hz for SINR/SNR $\gamma$. -/
def channelCapacity (γ : ℝ) : ℝ := Real.logb 2 (1 + γ)

/-- Definitional unfolding of `channelCapacity`. -/
theorem channelCapacity_def (γ : ℝ) : channelCapacity γ = Real.logb 2 (1 + γ) := by rfl

/-- Zero SNR yields zero channel capacity: $\log_2(1 + 0) = 0$. -/
@[simp] theorem channelCapacity_zero : channelCapacity 0 = 0 := by simp [channelCapacity_def]

/-- Nonnegativity of `channelCapacity` for nonnegative SINR/SNR $\gamma \ge 0$. -/
theorem channelCapacity_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ channelCapacity γ := by
  rw [channelCapacity_def]
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- Monotonicity of `channelCapacity` on $[0, \infty)$. -/
theorem channelCapacity_mono {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) :
    channelCapacity γ₁ ≤ channelCapacity γ₂ := by
  rw [channelCapacity_def, channelCapacity_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Equivalence between `r ≤ channelCapacity γ` and `2 ^ r - 1 ≤ γ` for $1 + \gamma > 0$. -/
theorem le_channelCapacity_iff {r γ : ℝ} (hγ : -1 < γ) :
    r ≤ channelCapacity γ ↔ (2 : ℝ) ^ r - 1 ≤ γ := by
  rw [channelCapacity_def, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num)),
    ← Real.exp_le_exp, Real.exp_log (by linarith), mul_comm, ← Real.rpow_def_of_pos (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Equivalence between `channelCapacity γ < r` and `γ < 2 ^ r - 1` for $1 + \gamma > 0$. -/
theorem channelCapacity_lt_iff {r γ : ℝ} (hγ : -1 < γ) :
    channelCapacity γ < r ↔ γ < (2 : ℝ) ^ r - 1 := by
  rw [← not_le, le_channelCapacity_iff hγ, not_le]

/-- Secrecy capacity $[C - C_{\mathrm{E}}]^+ =
\max(\log_2(1 + \gamma) - \log_2(1 + \gamma_{\mathrm{E}}), 0)$ for legitimate SINR $\gamma$ and
eavesdropper SNR $\gamma_{\mathrm{E}}$. -/
def secrecyCapacity (γ γE : ℝ) : ℝ := max (channelCapacity γ - channelCapacity γE) 0

/-- Definitional unfolding of `secrecyCapacity`. -/
theorem secrecyCapacity_def (γ γE : ℝ) :
    secrecyCapacity γ γE = max (channelCapacity γ - channelCapacity γE) 0 := by rfl

/-- Nonnegativity of `secrecyCapacity`. -/
@[simp] theorem secrecyCapacity_nonneg (γ γE : ℝ) : 0 ≤ secrecyCapacity γ γE := by
  rw [secrecyCapacity_def]
  exact le_max_right _ _

/-- Secrecy capacity vanishes when the legitimate and eavesdropper SNRs coincide. -/
@[simp] theorem secrecyCapacity_self (γ : ℝ) : secrecyCapacity γ γ = 0 := by
  simp [secrecyCapacity_def]

/-- Ratio representation of secrecy capacity:
$[C - C_{\mathrm{E}}]^+ =
\max\left(\log_2\left(\frac{1 + \gamma}{1 + \gamma_{\mathrm{E}}}\right), 0\right)$
for $\gamma \ge 0$ and $\gamma_{\mathrm{E}} \ge 0$. -/
theorem secrecyCapacity_eq_logb_div {γ γE : ℝ} (hγ : 0 ≤ γ) (hγE : 0 ≤ γE) :
    secrecyCapacity γ γE = max (Real.logb 2 ((1 + γ) / (1 + γE))) 0 := by
  rw [secrecyCapacity_def, channelCapacity_def, channelCapacity_def,
    Real.logb_div (by linarith) (by linarith)]

/-- Monotonicity of secrecy capacity with respect to the SNR ratio
$\frac{1 + \gamma}{1 + \gamma_{\mathrm{E}}}$ for nonnegative SNRs. -/
theorem secrecyCapacity_mono {γ₁ γE₁ γ₂ γE₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγE₁ : 0 ≤ γE₁) (hγ₂ : 0 ≤ γ₂) (hγE₂ : 0 ≤ γE₂)
    (hratio : (1 + γ₁) / (1 + γE₁) ≤ (1 + γ₂) / (1 + γE₂)) :
    secrecyCapacity γ₁ γE₁ ≤ secrecyCapacity γ₂ γE₂ := by
  rw [secrecyCapacity_eq_logb_div hγ₁ hγE₁, secrecyCapacity_eq_logb_div hγ₂ hγE₂]
  have hpos : 0 < (1 + γ₁) / (1 + γE₁) := div_pos (by linarith) (by linarith)
  exact max_le_max_right 0 (Real.logb_le_logb_of_le (by norm_num) hpos hratio)

/-- Monotonicity of `secrecyCapacity` in the legitimate SINR $\gamma$. -/
theorem secrecyCapacity_mono_left {γ₁ γ₂ γE : ℝ} (hγ₁ : 0 ≤ γ₁) (hγE : 0 ≤ γE)
    (hle : γ₁ ≤ γ₂) : secrecyCapacity γ₁ γE ≤ secrecyCapacity γ₂ γE := by
  refine secrecyCapacity_mono hγ₁ hγE (hγ₁.trans hle) hγE ?_
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Antitonicity of `secrecyCapacity` in the eavesdropper SNR $\gamma_{\mathrm{E}}$. -/
theorem secrecyCapacity_anti_right {γ γE₁ γE₂ : ℝ} (hγ : 0 ≤ γ) (hγE₁ : 0 ≤ γE₁)
    (hle : γE₁ ≤ γE₂) : secrecyCapacity γ γE₂ ≤ secrecyCapacity γ γE₁ := by
  refine secrecyCapacity_mono hγ (hγE₁.trans hle) hγ hγE₁ ?_
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- Strict positivity of `secrecyCapacity` whenever $0 \le \gamma_{\mathrm{E}} < \gamma$. -/
theorem secrecyCapacity_pos_of_lt {γ γE : ℝ} (hγE : 0 ≤ γE) (hlt : γE < γ) :
    0 < secrecyCapacity γ γE := by
  rw [secrecyCapacity_def, channelCapacity_def, channelCapacity_def, Real.logb, Real.logb]
  have hlog : Real.log (1 + γE) / Real.log 2 < Real.log (1 + γ) / Real.log 2 :=
    div_lt_div_of_pos_right (Real.log_lt_log (by linarith) (by linarith))
      (Real.log_pos (by norm_num))
  exact lt_of_lt_of_le (sub_pos.mpr hlog) (le_max_left _ _)

/-- Upper bound `secrecyCapacity γ γE ≤ channelCapacity γ` for nonnegative SNRs. -/
theorem secrecyCapacity_le_channelCapacity {γ γE : ℝ} (hγ : 0 ≤ γ) (hγE : 0 ≤ γE) :
    secrecyCapacity γ γE ≤ channelCapacity γ := by
  rw [secrecyCapacity_def]
  exact max_le (sub_le_self _ (channelCapacity_nonneg hγE)) (channelCapacity_nonneg hγ)

section SecrecyRates

variable {M N : ℕ}

/-- Achievable secrecy capacity
$R_{\mathrm{s},\mathrm{I}} = [C_{\mathrm{I}} - C_{\mathrm{E},\mathrm{I}}]^+$ of the indoor user. -/
def secrecyCapacityI (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) : ℝ :=
  secrecyCapacity (sinrI C S w order pI pO) (eveSnrI C S pI)

/-- Definitional unfolding of `secrecyCapacityI`. -/
theorem secrecyCapacityI_def (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    secrecyCapacityI C S w order pI pO =
      secrecyCapacity (sinrI C S w order pI pO) (eveSnrI C S pI) := by rfl

/-- Nonnegativity of `secrecyCapacityI`. -/
@[simp] theorem secrecyCapacityI_nonneg (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    0 ≤ secrecyCapacityI C S w order pI pO := by
  rw [secrecyCapacityI_def C S w order pI pO]
  exact secrecyCapacity_nonneg _ _

/-- Achievable secrecy capacity
$R_{\mathrm{s},\mathrm{O}} = [C_{\mathrm{O}} - C_{\mathrm{E},\mathrm{O}}]^+$ of the outdoor user. -/
def secrecyCapacityO (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) : ℝ :=
  secrecyCapacity (sinrO C S w order pI pO) (eveSnrO C S pO)

/-- Definitional unfolding of `secrecyCapacityO`. -/
theorem secrecyCapacityO_def (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    secrecyCapacityO C S w order pI pO =
      secrecyCapacity (sinrO C S w order pI pO) (eveSnrO C S pO) := by rfl

/-- Nonnegativity of `secrecyCapacityO`. -/
@[simp] theorem secrecyCapacityO_nonneg (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    0 ≤ secrecyCapacityO C S w order pI pO := by
  rw [secrecyCapacityO_def C S w order pI pO]
  exact secrecyCapacity_nonneg _ _

/-- Minimum secrecy capacity $\min(R_{\mathrm{s},\mathrm{I}}, R_{\mathrm{s},\mathrm{O}})$ across
the indoor and outdoor users. -/
def minSecrecyCapacity (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) : ℝ :=
  min (secrecyCapacityI C S w order pI pO) (secrecyCapacityO C S w order pI pO)

/-- Definitional unfolding of `minSecrecyCapacity`. -/
theorem minSecrecyCapacity_def (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    minSecrecyCapacity C S w order pI pO =
      min (secrecyCapacityI C S w order pI pO) (secrecyCapacityO C S w order pI pO) := by rfl

/-- Nonnegativity of `minSecrecyCapacity`. -/
@[simp] theorem minSecrecyCapacity_nonneg (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    0 ≤ minSecrecyCapacity C S w order pI pO := by
  rw [minSecrecyCapacity_def]
  exact le_min (secrecyCapacityI_nonneg C S w order pI pO)
    (secrecyCapacityO_nonneg C S w order pI pO)

/-- Upper bound `minSecrecyCapacity ≤ secrecyCapacityI`. -/
theorem minSecrecyCapacity_le_I (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    minSecrecyCapacity C S w order pI pO ≤ secrecyCapacityI C S w order pI pO := by
  rw [minSecrecyCapacity_def C S w order pI pO]
  exact min_le_left _ _

/-- Upper bound `minSecrecyCapacity ≤ secrecyCapacityO`. -/
theorem minSecrecyCapacity_le_O (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    minSecrecyCapacity C S w order pI pO ≤ secrecyCapacityO C S w order pI pO := by
  rw [minSecrecyCapacity_def C S w order pI pO]
  exact min_le_right _ _

@[simp] theorem minSecrecyCapacity_zero_powers (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) :
    minSecrecyCapacity C S w order 0 0 = 0 := by
  simp [minSecrecyCapacity_def C S w order 0 0, secrecyCapacityI_def, secrecyCapacityO_def]

end SecrecyRates

end Papers.arxiv_2111_02642

end
