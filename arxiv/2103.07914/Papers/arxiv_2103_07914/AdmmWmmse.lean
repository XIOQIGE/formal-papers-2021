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

public import Papers.arxiv_2103_07914.SystemModel
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# ADMM Consensus Decomposition and WMMSE Communication Subproblem

This module formalizes Sections IV and V-A of *Rate-Splitting Multiple Access for Multi-Antenna
Joint Radar and Communications* (`arXiv:2103.07914v1`), covering:

* Stacked optimization variable $\mathbf{v} = [\mathbf{c}^T, \mathbf{p}_{\mathrm{vec}}^T]^T \in
  \mathbb{R}_+^K \times \mathbb{C}^{N_{\mathrm{t}}(K+2)}$ with $\mathbf{p}_{\mathrm{vec}} =
  \mathrm{vec}(\mathbf{P})$, selection operators $\mathbf{D}_{\mathrm{p}}, \mathbf{D}_{\mathrm{c}},
  \mathbf{D}_{\mathrm{r}}, \mathbf{D}_k$, and coordinate functionals $\mathbf{e}_k$.
* The ADMM consensus reformulation separating the communication objective $f_{\mathrm{c}}$ and
  feasible set $\mathcal{C}$ from the radar beampattern objective $f_{\mathrm{r}}$ and per-antenna
  power feasible set $\mathcal{R}$, together with the equivalence theorem proving that the total
  power bound $\mathbf{v}^H\mathbf{D}_{\mathrm{p}}^H\mathbf{D}_{\mathrm{p}}\mathbf{v} \le
  P_{\mathrm{t}}$ in $\mathcal{C}$ is redundant under consensus $\mathbf{D}_{\mathrm{p}}(\mathbf{v}
  - \mathbf{u}) = 0$ and $\mathbf{u} \in \mathcal{R}$.
* Augmented Lagrangian subproblem objectives for the $\mathbf{v}$-update, $\mathbf{u}$-update,
  scaled dual update $\mathbf{d}^{t+1} = \mathbf{d}^t + \mathbf{D}_{\mathrm{p}}(\mathbf{v}^{t+1} -
  \mathbf{u}^{t+1})$, and primal/dual residuals $\mathbf{r}^{t+1}, \mathbf{q}^{t+1}$.
* Equalized downlink signals $\tilde{y}_k^{\delta_{\mathrm{c}}}$, common and private Mean Square
  Errors $\varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(g_{\mathrm{c},k})$ and
  $\varepsilon_k^{\delta_{\mathrm{c}}}(g_k)$, received power terms
  $T_{\mathrm{c},k}^{\delta_{\mathrm{c}}}$ and $T_k^{\delta_{\mathrm{c}}}$, Minimum MSE (MMSE)
  equalizers $g_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}}$ and
  $g_k^{\mathrm{MMSE},\delta_{\mathrm{c}}}$, and MMSE values
  $\varepsilon_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}}$ and
  $\varepsilon_k^{\mathrm{MMSE},\delta_{\mathrm{c}}}$.
* Exact completion-of-the-square optimality of the MMSE equalizers, SINR-MMSE identities
  $\gamma = (\varepsilon^{\mathrm{MMSE}})^{-1} - 1$, Rate-MMSE identities
  $R = -\log_2(\varepsilon^{\mathrm{MMSE}})$, augmented Weighted MSE (WMSE) functions
  $\xi_{\mathrm{c},k}^{\delta_{\mathrm{c}}}$ and $\xi_k^{\delta_{\mathrm{c}}}$, Rate-WMMSE
  identities at the MMSE weights and equalizers, and equivalence of the WMMSE subproblem with the
  ADMM $\mathbf{v}$-update problem.

## Main declarations

* `Papers.arxiv_2103_07914.AdmmVar`: stacked variable $\mathbf{v} = (\mathbf{c},
  \mathbf{p}_{\mathrm{vec}})$.
* `Papers.arxiv_2103_07914.precoderOfPVec`, `Papers.arxiv_2103_07914.selectPVec`,
  `Papers.arxiv_2103_07914.selectCommon`, `Papers.arxiv_2103_07914.selectPrivate`,
  `Papers.arxiv_2103_07914.selectRadar`, `Papers.arxiv_2103_07914.selectRate`: selection
  operators $\mathbf{D}_{\mathrm{p}}, \mathbf{D}_{\mathrm{c}}, \mathbf{D}_k,
  \mathbf{D}_{\mathrm{r}}, \mathbf{e}_k$.
* `Papers.arxiv_2103_07914.admmCommObjective`, `Papers.arxiv_2103_07914.IsAdmmCommFeasible`,
  `Papers.arxiv_2103_07914.admmRadarObjective`, `Papers.arxiv_2103_07914.IsAdmmRadarFeasible`:
  ADMM consensus problem components $f_{\mathrm{c}}, \mathcal{C}, f_{\mathrm{r}}, \mathcal{R}$.
* `Papers.arxiv_2103_07914.isAdmmConsensusFeasible_iff_isDfrcFeasible`: exact equivalence between
  the ADMM consensus problem and the joint DFRC optimization problem.
* `Papers.arxiv_2103_07914.commonRxPower`, `Papers.arxiv_2103_07914.privateRxPower`,
  `Papers.arxiv_2103_07914.commonMse`, `Papers.arxiv_2103_07914.privateMse`,
  `Papers.arxiv_2103_07914.commonMmseEqualizer`, `Papers.arxiv_2103_07914.privateMmseEqualizer`,
  `Papers.arxiv_2103_07914.commonMmse`, `Papers.arxiv_2103_07914.privateMmse`: MSE and MMSE
  definitions and equalizers.
* `Papers.arxiv_2103_07914.commonMse_eq_mmse_add_sq`,
  `Papers.arxiv_2103_07914.privateMse_eq_mmse_add_sq`,
  `Papers.arxiv_2103_07914.commonSinr_eq_inv_commonMmse_sub_one`,
  `Papers.arxiv_2103_07914.privateSinr_eq_inv_privateMmse_sub_one`,
  `Papers.arxiv_2103_07914.commonRate_eq_neg_logb_commonMmse`,
  `Papers.arxiv_2103_07914.privateRate_eq_neg_logb_privateMmse`: completion-of-the-square MMSE
  optimality and SINR/Rate-MMSE identities.
* `Papers.arxiv_2103_07914.commonWmse`, `Papers.arxiv_2103_07914.privateWmse`,
  `Papers.arxiv_2103_07914.commonWmse_at_mmse`, `Papers.arxiv_2103_07914.privateWmse_at_mmse`,
  `Papers.arxiv_2103_07914.normalizedCommonWmse_ge_one_sub_commonRate`,
  `Papers.arxiv_2103_07914.normalizedPrivateWmse_ge_one_sub_privateRate`: Rate-WMMSE identities
  and variational minimization theorems.

## Source correspondence

* Section IV (``, ``, ``, ``,
  ``, Algorithm 1 ``, `RS_Radcom.tex:642-713`): `AdmmVar`,
  `precoderOfPVec`, `selectPVec`, `selectCommon`, `selectPrivate`, `selectRadar`, `selectRate`,
  `admmCommObjective`, `IsAdmmCommFeasible`, `admmRadarObjective`, `IsAdmmRadarFeasible`,
  `isAdmmConsensusFeasible_iff_isDfrcFeasible`, `admmVUpdateObjective`, `admmUUpdateObjective`,
  `admmDualUpdate`, `admmPrimalResidual`, `admmDualResidual`.
* Section V-A (``, ``, ``,
  ``, ``, Algorithm 2 ``,
  `RS_Radcom.tex:715-813`): `equalizedSignal`, `commonRxPower`, `privateRxPower`, `commonMse`,
  `privateMse`, `commonMmseEqualizer`, `privateMmseEqualizer`, `commonMmse`, `privateMmse`,
  `commonMse_eq_mmse_add_sq`, `privateMse_eq_mmse_add_sq`, `commonMmse_le_commonMse`,
  `privateMmse_le_privateMse`, `commonSinr_eq_inv_commonMmse_sub_one`,
  `privateSinr_eq_inv_privateMmse_sub_one`, `commonRate_eq_neg_logb_commonMmse`,
  `privateRate_eq_neg_logb_privateMmse`, `commonWmse`, `privateWmse`, `commonMmseWeight`,
  `privateMmseWeight`, `commonWmse_at_mmse`, `privateWmse_at_mmse`,
  `normalizedCommonWmse_ge_one_sub_commonRate`, `normalizedPrivateWmse_ge_one_sub_privateRate`,
  `wmmseVUpdateObjective`, `wmmseVUpdateObjective_at_mmse_eq`.

## Formalization Notes

* In Section V-A (``, `RS_Radcom.tex:776-785`), the augmented WMSE is
  written with base-$2$ logarithm $\xi(w, g) = w \varepsilon(g) - \log_2(w)$ while using the
  natural-logarithm stationary weight $w^* = (\varepsilon^{\mathrm{MMSE}})^{-1}$. At
  $(w^*, g^{\mathrm{MMSE}})$, $\xi(w^*, g^{\mathrm{MMSE}}) = 1 - R$ holds as an exact evaluation
  identity (`commonWmse_at_mmse`, `privateWmse_at_mmse`), whereas unrestricted minimization of
  $w \varepsilon - \log_2 w$ over $w > 0$ attains its minimum at
  $w = (\varepsilon^{\mathrm{MMSE}} \ln 2)^{-1}$ with value
  $(\ln 2)^{-1} + \log_2(\ln 2) - R < 1 - R$ (`commonWmse_lt_one_sub_commonRate_at_scaled_weight`),
  and $w^* = (\varepsilon^{\mathrm{MMSE}})^{-1}$ is the unique global minimizer of the
  $(\ln 2)$-normalized augmented WMSE $\frac{w \varepsilon(g) - 1}{\ln 2} - \log_2 w + 1$
  (`normalizedCommonWmse_ge_one_sub_commonRate`, `normalizedPrivateWmse_ge_one_sub_privateRate`).
* In Section V-A (``, `RS_Radcom.tex:789`), the reformulated WMMSE objective writes
  $-(1 - \lambda)\sum_{k \in \mathcal{K}} \mu_k(-C_k + \xi_k^{\delta_{\mathrm{c}}})$, retaining the
  outer minus sign from `\eqref{updatevorigin}` after already negating $C_k + R_k$ to
  $-C_k + (1 - R_k)$ inside the sum. Dropping the duplicate outer minus sign gives
  `(1 - \lambda) * ∑ k, μ k * (-C_k + \xi_k)`, which matches `\eqref{updatevorigin}` up to the
  constant $(1 - \lambda)\sum_k \mu_k$ at the MMSE weights and equalizers
  (`wmmseVUpdateObjective_at_mmse_eq`), while the doubly negated expression reverses the sign of
  the communication objective (`literalWmmseObjective_double_negation_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2103_07914

open Matrix Complex
open scoped BigOperators Matrix

/-! ### Section IV: Vectorized optimization variables, selection operators, and ADMM consensus -/

section AdmmFramework

variable {N_t K M : ℕ}

/-- Stacked optimization variable $\mathbf{v} = [\mathbf{c}^T, \mathbf{p}_{\mathrm{vec}}^T]^T \in
\mathbb{R}^K \times \mathbb{C}^{(K+2)N_{\mathrm{t}}}$ containing the common-rate split vector
$\mathbf{c}$ and vectorized precoder $\mathbf{p}_{\mathrm{vec}} = \mathrm{vec}(\mathbf{P})$. -/
@[ext]
structure AdmmVar (N_t K : ℕ) where
  /-- Common-rate allocation vector $\mathbf{c} = [C_1, \dots, C_K]^T \in \mathbb{R}^K$. -/
  c : Fin K → ℝ
  /-- Vectorized precoder $\mathbf{p}_{\mathrm{vec}} = \mathrm{vec}(\mathbf{P}) \in
  \mathbb{C}^{(K+2)N_{\mathrm{t}}}$. -/
  pVec : Fin (K + 2) × Fin N_t → ℂ

/-- Reconstructs the $N_{\mathrm{t}} \times (K+2)$ precoder matrix $\mathbf{P}$ from its
vectorization $\mathbf{p}_{\mathrm{vec}} = \mathrm{vec}(\mathbf{P})$. -/
def precoderOfPVec (pVec : Fin (K + 2) × Fin N_t → ℂ) : Matrix (Fin N_t) (Fin (K + 2)) ℂ :=
  Matrix.of fun n i ↦ pVec (i, n)

lemma precoderOfPVec_def (pVec : Fin (K + 2) × Fin N_t → ℂ) :
    precoderOfPVec pVec = Matrix.of fun n i ↦ pVec (i, n) := rfl

@[simp, grind =]
lemma precoderOfPVec_apply (pVec : Fin (K + 2) × Fin N_t → ℂ) (n : Fin N_t) (i : Fin (K + 2)) :
    precoderOfPVec pVec n i = pVec (i, n) := rfl

@[simp]
lemma precoderOfPVec_vec (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    precoderOfPVec P.vec = P := by
  ext n i
  rfl

@[simp]
lemma vec_precoderOfPVec (pVec : Fin (K + 2) × Fin N_t → ℂ) :
    (precoderOfPVec pVec).vec = pVec := by
  ext ⟨i, n⟩
  rfl

/-- Constructs the stacked variable $\mathbf{v} = [\mathbf{c}^T, \mathrm{vec}(\mathbf{P})^T]^T$ from
a common-rate vector $\mathbf{c}$ and precoder matrix $\mathbf{P}$. -/
def admmVarOfPrecoder (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : AdmmVar N_t K :=
  ⟨c, P.vec⟩

@[simp]
lemma admmVarOfPrecoder_c (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    (admmVarOfPrecoder c P).c = c := rfl

@[simp]
lemma admmVarOfPrecoder_pVec (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    (admmVarOfPrecoder c P).pVec = P.vec := rfl

/-- Selection operator $\mathbf{D}_{\mathrm{p}}\mathbf{v} = \mathbf{p}_{\mathrm{vec}}$ extracting
the vectorized precoder from $\mathbf{v}$. -/
def selectPVec (v : AdmmVar N_t K) : Fin (K + 2) × Fin N_t → ℂ :=
  v.pVec

/-- Selection operator $\mathbf{D}_{\mathrm{c}}\mathbf{v} = \mathbf{p}_{\mathrm{c}}$ extracting the
common-stream precoder from $\mathbf{v}$. -/
def selectCommon (v : AdmmVar N_t K) : Fin N_t → ℂ :=
  fun n ↦ v.pVec (commonCol K, n)

/-- Selection operator $\mathbf{D}_k\mathbf{v} = \mathbf{p}_k$ extracting user $k$'s private-stream
precoder from $\mathbf{v}$. -/
def selectPrivate (k : Fin K) (v : AdmmVar N_t K) : Fin N_t → ℂ :=
  fun n ↦ v.pVec (privateCol k, n)

/-- Selection operator $\mathbf{D}_{\mathrm{r}}\mathbf{v} = \mathbf{p}_{\mathrm{r}}$ extracting the
radar-sequence precoder from $\mathbf{v}$. -/
def selectRadar (v : AdmmVar N_t K) : Fin N_t → ℂ :=
  fun n ↦ v.pVec (radarCol K, n)

/-- Selection functional $\mathbf{e}_k^T \mathbf{v} = C_k$ extracting user $k$'s common-rate
allocation from $\mathbf{v}$. -/
def selectRate (k : Fin K) (v : AdmmVar N_t K) : ℝ :=
  v.c k

@[simp]
lemma selectCommon_eq_commonPrecoder (v : AdmmVar N_t K) :
    selectCommon v = commonPrecoder (precoderOfPVec v.pVec) := rfl

@[simp]
lemma selectPrivate_eq_privatePrecoder (k : Fin K) (v : AdmmVar N_t K) :
    selectPrivate k v = privatePrecoder (precoderOfPVec v.pVec) k := rfl

@[simp]
lemma selectRadar_eq_radarPrecoder (v : AdmmVar N_t K) :
    selectRadar v = radarPrecoder (precoderOfPVec v.pVec) := rfl

@[simp]
lemma vecNormSq_pVec_eq_totalTransmitPower (pVec : Fin (K + 2) × Fin N_t → ℂ) :
    vecNormSq pVec = totalTransmitPower (precoderOfPVec pVec) := by
  simp only [vecNormSq_def, totalTransmitPower_def, antennaTransmitPower_def, precoderOfPVec_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Vectorized common-stream achievable rate $\eta_{\mathrm{c},k}^{\delta_{\mathrm{c}}}
(\mathbf{p}_{\mathrm{vec}}) = R_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}})$. -/
noncomputable def vecCommonRate (h_k : Fin N_t → ℂ) (δ_c : ℝ)
    (pVec : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  commonRate h_k (precoderOfPVec pVec) δ_c

/-- Vectorized private-stream achievable rate $\eta_k^{\delta_{\mathrm{c}}}
(\mathbf{p}_{\mathrm{vec}}) = R_k(\mathbf{P},\delta_{\mathrm{c}})$. -/
noncomputable def vecPrivateRate (h_k : Fin N_t → ℂ) (δ_c : ℝ) (k : Fin K)
    (pVec : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  privateRate h_k (precoderOfPVec pVec) δ_c k

/-- ADMM communication objective function:
$$f_{\mathrm{c}}(\mathbf{v}) =
-(1 - \lambda)\sum_{k \in \mathcal{K}} \mu_k\left(\mathbf{e}_k^T \mathbf{v} +
\eta_k^{\delta_{\mathrm{c}}}(\mathbf{D}_{\mathrm{p}}\mathbf{v})\right).$$ -/
noncomputable def admmCommObjective (lam : ℝ) (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    (δ_c : ℝ) (v : AdmmVar N_t K) : ℝ :=
  -(1 - lam) * ∑ k : Fin K, μ k * (selectRate k v + vecPrivateRate (h k) δ_c k (selectPVec v))

/-- ADMM communication feasible set $\mathcal{C}$ combining the common-rate decodability bound
$\sum_{k' \in \mathcal{K}} \mathbf{e}_{k'}^T \mathbf{v} \le
\eta_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(\mathbf{D}_{\mathrm{p}}\mathbf{v})$, total transmit power
bound $\mathbf{v}^H \mathbf{D}_{\mathrm{p}}^H \mathbf{D}_{\mathrm{p}} \mathbf{v} \le
P_{\mathrm{t}}$, and nonnegativity $\mathbf{c} \ge 0$. -/
def IsAdmmCommFeasible (h : Fin K → Fin N_t → ℂ) (P_t δ_c : ℝ) (v : AdmmVar N_t K) : Prop :=
  (∀ k : Fin K, (∑ k' : Fin K, selectRate k' v) ≤ vecCommonRate (h k) δ_c (selectPVec v)) ∧
    vecNormSq (selectPVec v) ≤ P_t ∧
    IsNonnegRateSplit v.c

/-- Reconstructed transmit covariance matrix from the ADMM radar variable $\mathbf{u}$:
$\mathbf{D}_{\mathrm{c}}\mathbf{u}(\mathbf{D}_{\mathrm{c}}\mathbf{u})^H +
\sum_{k \in \mathcal{K}} \mathbf{D}_k\mathbf{u}(\mathbf{D}_k\mathbf{u})^H +
\mathbf{D}_{\mathrm{r}}\mathbf{u}(\mathbf{D}_{\mathrm{r}}\mathbf{u})^H$. -/
def admmRadarCovariance (u : AdmmVar N_t K) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  outerProduct (selectCommon u) +
    (∑ k : Fin K, outerProduct (selectPrivate k u)) +
    outerProduct (selectRadar u)

@[simp]
lemma admmRadarCovariance_eq_transmitCovariance (u : AdmmVar N_t K) :
    admmRadarCovariance u = transmitCovariance (precoderOfPVec u.pVec) :=
  (transmitCovariance_eq_outerProducts (precoderOfPVec u.pVec)).symm

/-- ADMM radar objective function:
$$f_{\mathrm{r}}(\mathbf{u}) =
\lambda \sum_{m=1}^M \left\lvert P_{\mathrm{d}}(\theta_m) -
\mathbf{a}^H(\theta_m)\left(\mathbf{D}_{\mathrm{c}}\mathbf{u}\mathbf{u}^H\mathbf{D}_{\mathrm{c}}^H +
\sum_{k \in \mathcal{K}} \mathbf{D}_k\mathbf{u}\mathbf{u}^H\mathbf{D}_k^H +
\mathbf{D}_{\mathrm{r}}\mathbf{u}\mathbf{u}^H\mathbf{D}_{\mathrm{r}}^H\right)
\mathbf{a}(\theta_m)\right\rvert^2.$$ -/
noncomputable def admmRadarObjective (lam : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (u : AdmmVar N_t K) : ℝ :=
  lam * beampatternMse Δ θ P_d (precoderOfPVec u.pVec)

lemma admmRadarObjective_def (lam : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (u : AdmmVar N_t K) :
    admmRadarObjective lam Δ θ P_d u =
      lam * beampatternMse Δ θ P_d (precoderOfPVec u.pVec) := rfl

/-- ADMM radar feasible set $\mathcal{R}$ enforcing the uniform per-antenna power constraint
$\mathrm{diag}(\mathbf{D}_{\mathrm{c}}\mathbf{u}\mathbf{u}^H\mathbf{D}_{\mathrm{c}}^H +
\sum_{k \in \mathcal{K}} \mathbf{D}_k\mathbf{u}\mathbf{u}^H\mathbf{D}_k^H +
\mathbf{D}_{\mathrm{r}}\mathbf{u}\mathbf{u}^H\mathbf{D}_{\mathrm{r}}^H) =
\frac{P_{\mathrm{t}}}{N_{\mathrm{t}}} \mathbf{1}$. -/
def IsAdmmRadarFeasible (P_t : ℝ) (u : AdmmVar N_t K) : Prop :=
  IsPerAntennaPowerFeasible P_t (precoderOfPVec u.pVec)

/-- ADMM consensus constraint $\mathbf{D}_{\mathrm{p}}(\mathbf{v} - \mathbf{u}) = 0$. -/
def IsAdmmConsensus (v u : AdmmVar N_t K) : Prop :=
  selectPVec v = selectPVec u

/-- Under the ADMM consensus constraint $\mathbf{D}_{\mathrm{p}}(\mathbf{v} - \mathbf{u}) = 0$, the
sum of the ADMM communication and radar objectives equals the negative of the joint DFRC objective
function. -/
theorem admmCommObjective_add_admmRadarObjective_eq_neg_dfrcObjective
    (lam : ℝ) (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (δ_c : ℝ) {v u : AdmmVar N_t K} (hcons : IsAdmmConsensus v u) :
    admmCommObjective lam h μ δ_c v + admmRadarObjective lam Δ θ P_d u =
      -dfrcObjective lam h μ Δ θ P_d δ_c v.c (precoderOfPVec v.pVec) := by
  unfold admmCommObjective admmRadarObjective selectRate vecPrivateRate selectPVec
  rw [dfrcObjective_def, weightedSumRate_def]
  have hp : u.pVec = v.pVec := hcons.symm
  rw [hp]
  ring

/-- Whenever $\mathbf{u} \in \mathcal{R}$ and $\mathbf{D}_{\mathrm{p}}(\mathbf{v} - \mathbf{u}) =
0$, the total transmit power condition $\mathbf{v}^H\mathbf{D}_{\mathrm{p}}^H
\mathbf{D}_{\mathrm{p}}\mathbf{v} \le P_{\mathrm{t}}$ in $\mathcal{C}$ is automatically satisfied
with equality $\lVert \mathbf{D}_{\mathrm{p}}\mathbf{v} \rVert_2^2 = P_{\mathrm{t}}$. -/
theorem vecNormSq_selectPVec_eq_of_isAdmmRadarFeasible [NeZero N_t] {P_t : ℝ}
    {v u : AdmmVar N_t K} (hcons : IsAdmmConsensus v u) (hu : IsAdmmRadarFeasible P_t u) :
    vecNormSq (selectPVec v) = P_t := by
  rw [hcons, selectPVec, vecNormSq_pVec_eq_totalTransmitPower]
  exact totalTransmitPower_eq_of_isPerAntennaPowerFeasible hu

/-- Exact equivalence between the ADMM consensus constraints ($\mathbf{v} \in \mathcal{C}$,
$\mathbf{u} \in \mathcal{R}$, $\mathbf{D}_{\mathrm{p}}(\mathbf{v} - \mathbf{u}) = 0$) and the joint
DFRC feasibility predicate `IsDfrcFeasible`. -/
theorem isAdmmConsensusFeasible_iff_isDfrcFeasible [NeZero N_t] (h : Fin K → Fin N_t → ℂ)
    (P_t δ_c : ℝ) (v u : AdmmVar N_t K) :
    (IsAdmmCommFeasible h P_t δ_c v ∧ IsAdmmRadarFeasible P_t u ∧ IsAdmmConsensus v u) ↔
      (IsDfrcFeasible h P_t δ_c v.c (precoderOfPVec v.pVec) ∧ selectPVec v = selectPVec u) := by
  constructor
  · rintro ⟨⟨hc_rate, _, hc_nonneg⟩, hu_rad, hcons⟩
    refine ⟨⟨hc_rate, hc_nonneg, ?_⟩, hcons⟩
    have hp : v.pVec = u.pVec := hcons
    simpa [IsAdmmRadarFeasible, hp] using hu_rad
  · rintro ⟨⟨hc_rate, hc_nonneg, hpow⟩, hcons⟩
    have hu_rad : IsAdmmRadarFeasible P_t u := by
      have hp : u.pVec = v.pVec := hcons.symm
      simpa [IsAdmmRadarFeasible, hp] using hpow
    refine ⟨⟨hc_rate, ?_, hc_nonneg⟩, hu_rad, hcons⟩
    exact (vecNormSq_selectPVec_eq_of_isAdmmRadarFeasible hcons hu_rad).le

/-- Augmented Lagrangian objective for the ADMM $\mathbf{v}$-update step:
$$f_{\mathrm{c}}(\mathbf{v}) + \frac{\rho}{2}\lVert \mathbf{D}_{\mathrm{p}}(\mathbf{v} -
\mathbf{u}^t) + \mathbf{d}^t \rVert_2^2.$$ -/
noncomputable def admmVUpdateObjective (lam ρ : ℝ) (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    (δ_c : ℝ) (u_t : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ) (v : AdmmVar N_t K) : ℝ :=
  admmCommObjective lam h μ δ_c v +
    (ρ / 2) * vecNormSq (selectPVec v - selectPVec u_t + d_t)

/-- Augmented Lagrangian objective for the ADMM $\mathbf{u}$-update step:
$$f_{\mathrm{r}}(\mathbf{u}) + \frac{\rho}{2}\lVert \mathbf{D}_{\mathrm{p}}(\mathbf{v}^{t+1} -
\mathbf{u}) + \mathbf{d}^t \rVert_2^2.$$ -/
noncomputable def admmUUpdateObjective (lam ρ : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (v_next : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ) (u : AdmmVar N_t K) : ℝ :=
  admmRadarObjective lam Δ θ P_d u +
    (ρ / 2) * vecNormSq (selectPVec v_next - selectPVec u + d_t)

lemma admmUUpdateObjective_def (lam ρ : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (v_next : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ) (u : AdmmVar N_t K) :
    admmUUpdateObjective lam ρ Δ θ P_d v_next d_t u =
      admmRadarObjective lam Δ θ P_d u +
        (ρ / 2) * vecNormSq (selectPVec v_next - selectPVec u + d_t) := rfl

/-- Scaled dual variable update $\mathbf{d}^{t+1} = \mathbf{d}^t +
\mathbf{D}_{\mathrm{p}}(\mathbf{v}^{t+1} - \mathbf{u}^{t+1})$. -/
def admmDualUpdate (d_t : Fin (K + 2) × Fin N_t → ℂ) (v_next u_next : AdmmVar N_t K) :
    Fin (K + 2) × Fin N_t → ℂ :=
  d_t + (selectPVec v_next - selectPVec u_next)

/-- ADMM primal residual $\mathbf{r}^{t+1} = \mathbf{D}_{\mathrm{p}}(\mathbf{v}^{t+1} -
\mathbf{u}^{t+1})$. -/
def admmPrimalResidual (v_next u_next : AdmmVar N_t K) : Fin (K + 2) × Fin N_t → ℂ :=
  selectPVec v_next - selectPVec u_next

/-- ADMM dual residual $\mathbf{q}^{t+1} = \mathbf{D}_{\mathrm{p}}(\mathbf{u}^{t+1} -
\mathbf{u}^t)$. -/
def admmDualResidual (u_next u_t : AdmmVar N_t K) : Fin (K + 2) × Fin N_t → ℂ :=
  selectPVec u_next - selectPVec u_t

@[simp]
lemma admmDualUpdate_sub_self (d_t : Fin (K + 2) × Fin N_t → ℂ)
    (v_next u_next : AdmmVar N_t K) :
    admmDualUpdate d_t v_next u_next - d_t = admmPrimalResidual v_next u_next :=
  add_sub_cancel_left _ _

@[simp]
lemma admmPrimalResidual_eq_zero_iff (v_next u_next : AdmmVar N_t K) :
    admmPrimalResidual v_next u_next = 0 ↔ IsAdmmConsensus v_next u_next :=
  sub_eq_zero

end AdmmFramework

/-! ### Section V-A: Equalized MSEs, MMSE equalizers, and Rate-WMMSE relationships -/

section WmmseAlgorithm

variable {N_t K : ℕ}

/-- Pre-equalizer signal $\tilde{y}_k^{\delta_{\mathrm{c}}} = y_k -
(1 - \delta_{\mathrm{c}})\mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} s_{\mathrm{r}}$ after optional
radar-sequence SIC. -/
noncomputable def equalizedSignal (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (s : Fin (K + 2) → ℂ) (n_k : ℂ) (δ_c : ℝ) : ℂ :=
  if δ_c = 0 then
    receivedSignal h_k P s n_k - hermitianInner h_k (radarPrecoder P) * radarSymbol s
  else
    receivedSignal h_k P s n_k

@[simp]
lemma equalizedSignal_zero (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (s : Fin (K + 2) → ℂ) (n_k : ℂ) :
    equalizedSignal h_k P s n_k 0 =
      hermitianInner h_k (commonPrecoder P) * commonSymbol s +
        (∑ j : Fin K, hermitianInner h_k (privatePrecoder P j) * privateSymbol s j) + n_k := by
  simp only [equalizedSignal, ↓reduceIte, receivedSignal_eq_streams]
  ring

@[simp]
lemma equalizedSignal_one (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (s : Fin (K + 2) → ℂ) (n_k : ℂ) :
    equalizedSignal h_k P s n_k 1 = receivedSignal h_k P s n_k := by
  simp [equalizedSignal]

/-- Total received signal power $T_{\mathrm{c},k}^{\delta_{\mathrm{c}}}$ when decoding the common
stream at user $k$:
$$T_{\mathrm{c},k}^{\delta_{\mathrm{c}}} =
\lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{c}} \rvert^2 +
\sum_{j \in \mathcal{K}} \lvert \mathbf{h}_k^H \mathbf{p}_j \rvert^2 +
\delta_{\mathrm{c}} \lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} \rvert^2 + 1.$$ -/
def commonRxPower (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : ℝ :=
  Complex.normSq (hermitianInner h_k (commonPrecoder P)) + commonSinrDenom h_k P δ_c

/-- Total received signal power $T_k^{\delta_{\mathrm{c}}}$ when decoding the private stream $s_k$
at user $k$ after common-stream SIC:
$$T_k^{\delta_{\mathrm{c}}} =
\sum_{j \in \mathcal{K}} \lvert \mathbf{h}_k^H \mathbf{p}_j \rvert^2 +
\delta_{\mathrm{c}} \lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} \rvert^2 + 1.$$ -/
def privateRxPower (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) : ℝ :=
  commonSinrDenom h_k P δ_c

lemma commonRxPower_def (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) :
    commonRxPower h_k P δ_c =
      Complex.normSq (hermitianInner h_k (commonPrecoder P)) + commonSinrDenom h_k P δ_c := rfl

lemma privateRxPower_def (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) :
    privateRxPower h_k P δ_c = commonSinrDenom h_k P δ_c := rfl

lemma privateRxPower_eq_privateSinrDenom_add (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) (k : Fin K) :
    privateRxPower h_k P δ_c =
      privateSinrDenom h_k P δ_c k +
        Complex.normSq (hermitianInner h_k (privatePrecoder P k)) :=
  commonSinrDenom_eq_privateSinrDenom_add h_k P δ_c k

lemma one_le_commonRxPower (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    1 ≤ commonRxPower h_k P δ_c := by
  unfold commonRxPower
  linarith [Complex.normSq_nonneg (hermitianInner h_k (commonPrecoder P)),
    one_le_commonSinrDenom h_k P hδ]

lemma commonRxPower_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    0 < commonRxPower h_k P δ_c :=
  lt_of_lt_of_le zero_lt_one (one_le_commonRxPower h_k P hδ)

lemma one_le_privateRxPower (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    1 ≤ privateRxPower h_k P δ_c :=
  one_le_commonSinrDenom h_k P hδ

lemma privateRxPower_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    0 < privateRxPower h_k P δ_c :=
  commonSinrDenom_pos h_k P hδ

/-- Mean Square Error $\varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(g_{\mathrm{c},k})$ of
estimating the common stream $s_{\mathrm{c}}$ at user $k$ with scalar equalizer $g_{\mathrm{c},k}$:
$$\varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(g_{\mathrm{c},k}) =
\lvert g_{\mathrm{c},k} \rvert^2 T_{\mathrm{c},k}^{\delta_{\mathrm{c}}} -
2 \mathfrak{R}\{g_{\mathrm{c},k} \mathbf{h}_k^H \mathbf{p}_{\mathrm{c}}\} + 1.$$ -/
def commonMse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ)
    (g_ck : ℂ) : ℝ :=
  Complex.normSq g_ck * commonRxPower h_k P δ_c -
    2 * (g_ck * hermitianInner h_k (commonPrecoder P)).re + 1

/-- Mean Square Error $\varepsilon_k^{\delta_{\mathrm{c}}}(g_k)$ of estimating the private stream
$s_k$ at user $k$ with scalar equalizer $g_k$:
$$\varepsilon_k^{\delta_{\mathrm{c}}}(g_k) =
\lvert g_k \rvert^2 T_k^{\delta_{\mathrm{c}}} -
2 \mathfrak{R}\{g_k \mathbf{h}_k^H \mathbf{p}_k\} + 1.$$ -/
def privateMse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) (k : Fin K)
    (g_k : ℂ) : ℝ :=
  Complex.normSq g_k * privateRxPower h_k P δ_c -
    2 * (g_k * hermitianInner h_k (privatePrecoder P k)).re + 1

/-- MMSE equalizer $g_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}} =
\mathbf{p}_{\mathrm{c}}^H \mathbf{h}_k (T_{\mathrm{c},k}^{\delta_{\mathrm{c}}})^{-1}$ for the common
stream at user $k$. -/
noncomputable def commonMmseEqualizer (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) : ℂ :=
  hermitianInner (commonPrecoder P) h_k / (commonRxPower h_k P δ_c : ℂ)

/-- MMSE equalizer $g_k^{\mathrm{MMSE},\delta_{\mathrm{c}}} =
\mathbf{p}_k^H \mathbf{h}_k (T_k^{\delta_{\mathrm{c}}})^{-1}$ for the private stream at user $k$. -/
noncomputable def privateMmseEqualizer (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) : ℂ :=
  hermitianInner (privatePrecoder P k) h_k / (privateRxPower h_k P δ_c : ℂ)

/-- Minimum Mean Square Error $\varepsilon_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}} =
(T_{\mathrm{c},k}^{\delta_{\mathrm{c}}})^{-1}(T_{\mathrm{c},k}^{\delta_{\mathrm{c}}} -
\lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{c}} \rvert^2)$ for the common stream at user $k$. -/
noncomputable def commonMmse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) : ℝ :=
  (commonRxPower h_k P δ_c - Complex.normSq (hermitianInner h_k (commonPrecoder P))) /
    commonRxPower h_k P δ_c

/-- Minimum Mean Square Error $\varepsilon_k^{\mathrm{MMSE},\delta_{\mathrm{c}}} =
(T_k^{\delta_{\mathrm{c}}})^{-1}(T_k^{\delta_{\mathrm{c}}} -
\lvert \mathbf{h}_k^H \mathbf{p}_k \rvert^2)$ for the private stream at user $k$. -/
noncomputable def privateMmse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) : ℝ :=
  (privateRxPower h_k P δ_c - Complex.normSq (hermitianInner h_k (privatePrecoder P k))) /
    privateRxPower h_k P δ_c

lemma commonMmse_eq_denom_div_rxPower (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) :
    commonMmse h_k P δ_c = commonSinrDenom h_k P δ_c / commonRxPower h_k P δ_c := by
  unfold commonMmse commonRxPower
  ring

lemma privateMmse_eq_denom_div_rxPower (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) (k : Fin K) :
    privateMmse h_k P δ_c k = privateSinrDenom h_k P δ_c k / privateRxPower h_k P δ_c := by
  unfold privateMmse
  rw [privateRxPower_eq_privateSinrDenom_add h_k P δ_c k]
  ring

lemma commonMmse_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    0 < commonMmse h_k P δ_c := by
  rw [commonMmse_eq_denom_div_rxPower]
  exact div_pos (commonSinrDenom_pos h_k P hδ) (commonRxPower_pos h_k P hδ)

lemma privateMmse_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    0 < privateMmse h_k P δ_c k := by
  rw [privateMmse_eq_denom_div_rxPower]
  exact div_pos (privateSinrDenom_pos h_k P hδ k) (privateRxPower_pos h_k P hδ)

lemma commonMmse_le_one (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    commonMmse h_k P δ_c ≤ 1 := by
  rw [commonMmse_eq_denom_div_rxPower, div_le_one (commonRxPower_pos h_k P hδ)]
  unfold commonRxPower
  linarith [Complex.normSq_nonneg (hermitianInner h_k (commonPrecoder P))]

lemma privateMmse_le_one (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    privateMmse h_k P δ_c k ≤ 1 := by
  rw [privateMmse_eq_denom_div_rxPower, div_le_one (privateRxPower_pos h_k P hδ)]
  rw [privateRxPower_eq_privateSinrDenom_add h_k P δ_c k]
  linarith [Complex.normSq_nonneg (hermitianInner h_k (privatePrecoder P k))]

/-- General complex square-completion helper for scalar MMSE equalization:
for $T > 0$ and any $g, \alpha \in \mathbb{C}$,
$\lvert g \rvert^2 T - 2 \mathfrak{R}(g \alpha) + 1 =
T \lvert g - \overline{\alpha} / T \rvert^2 + (T - \lvert \alpha \rvert^2) / T$. -/
private lemma complex_quad_complete_square (g α : ℂ) {T : ℝ} (hT : T ≠ 0) :
    Complex.normSq g * T - 2 * (g * α).re + 1 =
      T * Complex.normSq (g - star α / (T : ℂ)) + (T - Complex.normSq α) / T := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  field_simp [hT]
  ring

/-- Completion of the square for the common-stream MSE:
$$\varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(g) =
T_{\mathrm{c},k}^{\delta_{\mathrm{c}}}
\left\lvert g - g_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}} \right\rvert^2 +
\varepsilon_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}}.$$ -/
theorem commonMse_eq_mmse_add_sq (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (g : ℂ) :
    commonMse h_k P δ_c g =
      commonRxPower h_k P δ_c * Complex.normSq (g - commonMmseEqualizer h_k P δ_c) +
        commonMmse h_k P δ_c := by
  unfold commonMse commonMmseEqualizer commonMmse
  rw [← star_hermitianInner h_k (commonPrecoder P)]
  exact complex_quad_complete_square g (hermitianInner h_k (commonPrecoder P))
    (commonRxPower_pos h_k P hδ).ne'

/-- Completion of the square for the private-stream MSE:
$$\varepsilon_k^{\delta_{\mathrm{c}}}(g) =
T_k^{\delta_{\mathrm{c}}}
\left\lvert g - g_k^{\mathrm{MMSE},\delta_{\mathrm{c}}} \right\rvert^2 +
\varepsilon_k^{\mathrm{MMSE},\delta_{\mathrm{c}}}.$$ -/
theorem privateMse_eq_mmse_add_sq (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) (g : ℂ) :
    privateMse h_k P δ_c k g =
      privateRxPower h_k P δ_c * Complex.normSq (g - privateMmseEqualizer h_k P δ_c k) +
        privateMmse h_k P δ_c k := by
  unfold privateMse privateMmseEqualizer privateMmse
  rw [← star_hermitianInner h_k (privatePrecoder P k)]
  exact complex_quad_complete_square g (hermitianInner h_k (privatePrecoder P k))
    (privateRxPower_pos h_k P hδ).ne'

@[simp]
lemma commonMse_at_mmseEqualizer (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    commonMse h_k P δ_c (commonMmseEqualizer h_k P δ_c) = commonMmse h_k P δ_c := by
  rw [commonMse_eq_mmse_add_sq h_k P hδ]
  simp

@[simp]
lemma privateMse_at_mmseEqualizer (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    privateMse h_k P δ_c k (privateMmseEqualizer h_k P δ_c k) = privateMmse h_k P δ_c k := by
  rw [privateMse_eq_mmse_add_sq h_k P hδ k]
  simp

/-- The MMSE equalizer $g_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}}$ globally minimizes
$\varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(g)$ over all $g \in \mathbb{C}$. -/
theorem commonMmse_le_commonMse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (g : ℂ) :
    commonMmse h_k P δ_c ≤ commonMse h_k P δ_c g := by
  rw [commonMse_eq_mmse_add_sq h_k P hδ g]
  linarith [mul_nonneg (commonRxPower_pos h_k P hδ).le (Complex.normSq_nonneg
    (g - commonMmseEqualizer h_k P δ_c))]

/-- The MMSE equalizer $g_k^{\mathrm{MMSE},\delta_{\mathrm{c}}}$ globally minimizes
$\varepsilon_k^{\delta_{\mathrm{c}}}(g)$ over all $g \in \mathbb{C}$. -/
theorem privateMmse_le_privateMse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) (g : ℂ) :
    privateMmse h_k P δ_c k ≤ privateMse h_k P δ_c k g := by
  rw [privateMse_eq_mmse_add_sq h_k P hδ k g]
  linarith [mul_nonneg (privateRxPower_pos h_k P hδ).le (Complex.normSq_nonneg
    (g - privateMmseEqualizer h_k P δ_c k))]

lemma commonMse_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (g : ℂ) :
    0 < commonMse h_k P δ_c g :=
  lt_of_lt_of_le (commonMmse_pos h_k P hδ) (commonMmse_le_commonMse h_k P hδ g)

lemma privateMse_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) (g : ℂ) :
    0 < privateMse h_k P δ_c k g :=
  lt_of_lt_of_le (privateMmse_pos h_k P hδ k) (privateMmse_le_privateMse h_k P hδ k g)

/-- Exact identity $1 + \gamma_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}}) =
(\varepsilon_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}})^{-1}$. -/
theorem one_add_commonSinr_eq_inv_commonMmse (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    1 + commonSinr h_k P δ_c = (commonMmse h_k P δ_c)⁻¹ := by
  rw [commonSinr_def, commonMmse_eq_denom_div_rxPower, inv_div, commonRxPower]
  have hd : commonSinrDenom h_k P δ_c ≠ 0 := (commonSinrDenom_pos h_k P hδ).ne'
  field_simp [hd]
  ring

/-- Exact SINR-MMSE relationship for the common stream:
$\gamma_{\mathrm{c},k}^{\delta_{\mathrm{c}}} =
(1 / \varepsilon_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}}) - 1$. -/
theorem commonSinr_eq_inv_commonMmse_sub_one (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    commonSinr h_k P δ_c = (commonMmse h_k P δ_c)⁻¹ - 1 := by
  linarith [one_add_commonSinr_eq_inv_commonMmse h_k P hδ]

/-- Exact identity $1 + \gamma_k(\mathbf{P},\delta_{\mathrm{c}}) =
(\varepsilon_k^{\mathrm{MMSE},\delta_{\mathrm{c}}})^{-1}$. -/
theorem one_add_privateSinr_eq_inv_privateMmse (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    1 + privateSinr h_k P δ_c k = (privateMmse h_k P δ_c k)⁻¹ := by
  rw [privateSinr_def, privateMmse_eq_denom_div_rxPower, inv_div,
    privateRxPower_eq_privateSinrDenom_add h_k P δ_c k]
  have hd : privateSinrDenom h_k P δ_c k ≠ 0 := (privateSinrDenom_pos h_k P hδ k).ne'
  field_simp [hd]

/-- Exact SINR-MMSE relationship for the private stream:
$\gamma_k^{\delta_{\mathrm{c}}} =
(1 / \varepsilon_k^{\mathrm{MMSE},\delta_{\mathrm{c}}}) - 1$. -/
theorem privateSinr_eq_inv_privateMmse_sub_one (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    privateSinr h_k P δ_c k = (privateMmse h_k P δ_c k)⁻¹ - 1 := by
  linarith [one_add_privateSinr_eq_inv_privateMmse h_k P hδ k]

/-- Exact Rate-MMSE relationship for the common stream:
$R_{\mathrm{c},k}^{\delta_{\mathrm{c}}} =
-\log_2(\varepsilon_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}})$. -/
theorem commonRate_eq_neg_logb_commonMmse (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    commonRate h_k P δ_c = -Real.logb 2 (commonMmse h_k P δ_c) := by
  rw [commonRate_def, one_add_commonSinr_eq_inv_commonMmse h_k P hδ, Real.logb_inv]

/-- Exact Rate-MMSE relationship for the private stream:
$R_k^{\delta_{\mathrm{c}}} =
-\log_2(\varepsilon_k^{\mathrm{MMSE},\delta_{\mathrm{c}}})$. -/
theorem privateRate_eq_neg_logb_privateMmse (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    privateRate h_k P δ_c k = -Real.logb 2 (privateMmse h_k P δ_c k) := by
  rw [privateRate_def, one_add_privateSinr_eq_inv_privateMmse h_k P hδ k, Real.logb_inv]

/-- Augmented Weighted MSE (WMSE) for the common stream at user $k$:
$\xi_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(w_{\mathrm{c},k}, g_{\mathrm{c},k}) =
w_{\mathrm{c},k} \varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(g_{\mathrm{c},k}) -
\log_2(w_{\mathrm{c},k})$. -/
noncomputable def commonWmse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (w_ck : ℝ) (g_ck : ℂ) : ℝ :=
  w_ck * commonMse h_k P δ_c g_ck - Real.logb 2 w_ck

/-- Augmented Weighted MSE (WMSE) for the private stream at user $k$:
$\xi_k^{\delta_{\mathrm{c}}}(w_k, g_k) =
w_k \varepsilon_k^{\delta_{\mathrm{c}}}(g_k) - \log_2(w_k)$. -/
noncomputable def privateWmse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) (w_k : ℝ) (g_k : ℂ) : ℝ :=
  w_k * privateMse h_k P δ_c k g_k - Real.logb 2 w_k

/-- MMSE weight $w_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}} =
(\varepsilon_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}})^{-1}$ for the common stream at
user $k$. -/
noncomputable def commonMmseWeight (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) : ℝ :=
  (commonMmse h_k P δ_c)⁻¹

/-- MMSE weight $w_k^{\mathrm{MMSE},\delta_{\mathrm{c}}} =
(\varepsilon_k^{\mathrm{MMSE},\delta_{\mathrm{c}}})^{-1}$ for the private stream at user $k$. -/
noncomputable def privateMmseWeight (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) : ℝ :=
  (privateMmse h_k P δ_c k)⁻¹

lemma commonMmseWeight_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    0 < commonMmseWeight h_k P δ_c :=
  inv_pos.mpr (commonMmse_pos h_k P hδ)

lemma privateMmseWeight_pos (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    0 < privateMmseWeight h_k P δ_c k :=
  inv_pos.mpr (privateMmse_pos h_k P hδ k)

/-- Rate-WMMSE identity for the common stream at the MMSE weight and equalizer:
$$\xi_{\mathrm{c},k}^{\delta_{\mathrm{c}}}\left(
w_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}},
g_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}}\right) =
1 - R_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}}).$$ -/
theorem commonWmse_at_mmse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    commonWmse h_k P δ_c (commonMmseWeight h_k P δ_c) (commonMmseEqualizer h_k P δ_c) =
      1 - commonRate h_k P δ_c := by
  unfold commonWmse commonMmseWeight
  rw [commonMse_at_mmseEqualizer h_k P hδ,
    inv_mul_cancel₀ (commonMmse_pos h_k P hδ).ne',
    Real.logb_inv, commonRate_eq_neg_logb_commonMmse h_k P hδ]

/-- Rate-WMMSE identity for the private stream at the MMSE weight and equalizer:
$$\xi_k^{\delta_{\mathrm{c}}}\left(
w_k^{\mathrm{MMSE},\delta_{\mathrm{c}}},
g_k^{\mathrm{MMSE},\delta_{\mathrm{c}}}\right) =
1 - R_k(\mathbf{P},\delta_{\mathrm{c}}).$$ -/
theorem privateWmse_at_mmse (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    privateWmse h_k P δ_c k (privateMmseWeight h_k P δ_c k)
        (privateMmseEqualizer h_k P δ_c k) =
      1 - privateRate h_k P δ_c k := by
  unfold privateWmse privateMmseWeight
  rw [privateMse_at_mmseEqualizer h_k P hδ k,
    inv_mul_cancel₀ (privateMmse_pos h_k P hδ k).ne',
    Real.logb_inv, privateRate_eq_neg_logb_privateMmse h_k P hδ k]

/-- Normalized base-$2$ augmented WMSE for the common stream
$\xi_{\mathrm{c},k}^{\mathrm{norm},\delta_{\mathrm{c}}}(w, g) =
\frac{w \varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(g) - 1}{\ln 2} - \log_2(w) + 1$,
whose first-order optimality condition with respect to $w > 0$ yields $w^* =
(\varepsilon_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}})^{-1}$ and global minimum
$1 - R_{\mathrm{c},k}^{\delta_{\mathrm{c}}}$. -/
noncomputable def normalizedCommonWmse (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) (w_ck : ℝ) (g_ck : ℂ) : ℝ :=
  (w_ck * commonMse h_k P δ_c g_ck - 1) / Real.log 2 - Real.logb 2 w_ck + 1

/-- Normalized base-$2$ augmented WMSE for the private stream
$\xi_k^{\mathrm{norm},\delta_{\mathrm{c}}}(w, g) =
\frac{w \varepsilon_k^{\delta_{\mathrm{c}}}(g) - 1}{\ln 2} - \log_2(w) + 1$. -/
noncomputable def normalizedPrivateWmse (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) (δ_c : ℝ) (k : Fin K) (w_k : ℝ) (g_k : ℂ) : ℝ :=
  (w_k * privateMse h_k P δ_c k g_k - 1) / Real.log 2 - Real.logb 2 w_k + 1

@[simp]
lemma normalizedCommonWmse_at_mmse (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    normalizedCommonWmse h_k P δ_c (commonMmseWeight h_k P δ_c)
        (commonMmseEqualizer h_k P δ_c) =
      1 - commonRate h_k P δ_c := by
  unfold normalizedCommonWmse commonMmseWeight
  rw [commonMse_at_mmseEqualizer h_k P hδ,
    inv_mul_cancel₀ (commonMmse_pos h_k P hδ).ne', sub_self, zero_div, zero_sub,
    Real.logb_inv, commonRate_eq_neg_logb_commonMmse h_k P hδ]
  ring

@[simp]
lemma normalizedPrivateWmse_at_mmse (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) :
    normalizedPrivateWmse h_k P δ_c k (privateMmseWeight h_k P δ_c k)
        (privateMmseEqualizer h_k P δ_c k) =
      1 - privateRate h_k P δ_c k := by
  unfold normalizedPrivateWmse privateMmseWeight
  rw [privateMse_at_mmseEqualizer h_k P hδ k,
    inv_mul_cancel₀ (privateMmse_pos h_k P hδ k).ne', sub_self, zero_div, zero_sub,
    Real.logb_inv, privateRate_eq_neg_logb_privateMmse h_k P hδ k]
  ring

/-- Global variational lower bound for the $(\ln 2)$-normalized common-stream augmented WMSE:
for all $w > 0$ and $g \in \mathbb{C}$,
$1 - R_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}}) \le
\xi_{\mathrm{c},k}^{\mathrm{norm},\delta_{\mathrm{c}}}(w, g)$, with equality at
$(w_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}},
g_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}})$. -/
theorem normalizedCommonWmse_ge_one_sub_commonRate (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c)
    {w : ℝ} (hw : 0 < w) (g : ℂ) :
    1 - commonRate h_k P δ_c ≤ normalizedCommonWmse h_k P δ_c w g := by
  have heps_pos : 0 < commonMmse h_k P δ_c := commonMmse_pos h_k P hδ
  have hmse_ge : commonMmse h_k P δ_c ≤ commonMse h_k P δ_c g :=
    commonMmse_le_commonMse h_k P hδ g
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ineq : Real.log (w * commonMmse h_k P δ_c) ≤ w * commonMmse h_k P δ_c - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos hw heps_pos)
  have hmul_le : w * commonMmse h_k P δ_c - 1 ≤ w * commonMse h_k P δ_c g - 1 := by
    nlinarith
  have hdiv :
      Real.log w / Real.log 2 + Real.log (commonMmse h_k P δ_c) / Real.log 2 ≤
        (w * commonMse h_k P δ_c g - 1) / Real.log 2 := by
    rw [← add_div, ← Real.log_mul hw.ne' heps_pos.ne']
    exact (div_le_div_iff_of_pos_right hlog2).mpr (hlog_ineq.trans hmul_le)
  unfold normalizedCommonWmse Real.logb
  rw [commonRate_eq_neg_logb_commonMmse h_k P hδ, Real.logb]
  linarith

/-- Global variational lower bound for the $(\ln 2)$-normalized private-stream augmented WMSE:
for all $w > 0$ and $g \in \mathbb{C}$,
$1 - R_k(\mathbf{P},\delta_{\mathrm{c}}) \le
\xi_k^{\mathrm{norm},\delta_{\mathrm{c}}}(w, g)$, with equality at
$(w_k^{\mathrm{MMSE},\delta_{\mathrm{c}}}, g_k^{\mathrm{MMSE},\delta_{\mathrm{c}}})$. -/
theorem normalizedPrivateWmse_ge_one_sub_privateRate (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K)
    {w : ℝ} (hw : 0 < w) (g : ℂ) :
    1 - privateRate h_k P δ_c k ≤ normalizedPrivateWmse h_k P δ_c k w g := by
  have heps_pos : 0 < privateMmse h_k P δ_c k := privateMmse_pos h_k P hδ k
  have hmse_ge : privateMmse h_k P δ_c k ≤ privateMse h_k P δ_c k g :=
    privateMmse_le_privateMse h_k P hδ k g
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ineq : Real.log (w * privateMmse h_k P δ_c k) ≤ w * privateMmse h_k P δ_c k - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos hw heps_pos)
  have hmul_le : w * privateMmse h_k P δ_c k - 1 ≤ w * privateMse h_k P δ_c k g - 1 := by
    nlinarith
  have hdiv :
      Real.log w / Real.log 2 + Real.log (privateMmse h_k P δ_c k) / Real.log 2 ≤
        (w * privateMse h_k P δ_c k g - 1) / Real.log 2 := by
    rw [← add_div, ← Real.log_mul hw.ne' heps_pos.ne']
    exact (div_le_div_iff_of_pos_right hlog2).mpr (hlog_ineq.trans hmul_le)
  unfold normalizedPrivateWmse Real.logb
  rw [privateRate_eq_neg_logb_privateMmse h_k P hδ k, Real.logb]
  linarith

/-- For the unnormalized base-$2$ augmented WMSE $\xi_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(w, g) =
w \varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(g) - \log_2(w)$, evaluating at the scaled weight
$w = (\varepsilon_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}} \ln 2)^{-1}$ and
$g = g_{\mathrm{c},k}^{\mathrm{MMSE},\delta_{\mathrm{c}}}$ yields a value strictly less than
$1 - R_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}})$ (demonstrating the $\ln 2$ derivative factor
between $\log_2 w$ and $\ln w$). -/
theorem commonWmse_lt_one_sub_commonRate_at_scaled_weight (h_k : Fin N_t → ℂ)
    (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) :
    commonWmse h_k P δ_c ((commonMmse h_k P δ_c * Real.log 2)⁻¹)
        (commonMmseEqualizer h_k P δ_c) <
      1 - commonRate h_k P δ_c := by
  have heps : 0 < commonMmse h_k P δ_c := commonMmse_pos h_k P hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ne_one : Real.log 2 ≠ 1 := by
    have hlt := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)
    linarith
  have hstrict : 1 - Real.log 2 < -Real.log (Real.log 2) := by
    have h := Real.log_lt_sub_one_of_pos hlog2 hlog2_ne_one
    linarith
  have hdiv : (1 - Real.log 2) / Real.log 2 < -Real.log (Real.log 2) / Real.log 2 :=
    (div_lt_div_iff_of_pos_right hlog2).mpr hstrict
  rw [← commonWmse_at_mmse h_k P hδ]
  unfold commonWmse commonMmseWeight
  rw [commonMse_at_mmseEqualizer h_k P hδ,
    inv_mul_cancel₀ heps.ne']
  have hprod : (commonMmse h_k P δ_c * Real.log 2)⁻¹ * commonMmse h_k P δ_c =
      (Real.log 2)⁻¹ := by
    field_simp [heps.ne', hlog2.ne']
  rw [hprod]
  unfold Real.logb
  rw [Real.log_inv, Real.log_inv, Real.log_mul heps.ne' hlog2.ne']
  have halg :
      (Real.log 2)⁻¹ - -(Real.log (commonMmse h_k P δ_c) + Real.log (Real.log 2)) / Real.log 2 -
        (1 - -Real.log (commonMmse h_k P δ_c) / Real.log 2) =
      (1 - Real.log 2) / Real.log 2 - (-Real.log (Real.log 2) / Real.log 2) := by
    field_simp [hlog2.ne']
    ring
  linarith

/-- Objective function of the ADMM $\mathbf{v}$-update problem expressed in terms of
$(\mathbf{c}, \mathbf{P})$:
$$-(1 - \lambda)\sum_{k \in \mathcal{K}} \mu_k\left(C_k +
R_k(\mathbf{P},\delta_{\mathrm{c}})\right) +
\frac{\rho}{2}\lVert \mathrm{vec}(\mathbf{P}) - \mathbf{D}_{\mathrm{p}}\mathbf{u}^t +
\mathbf{d}^t \rVert_2^2.$$ -/
noncomputable def vUpdateObjective (lam ρ : ℝ) (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    (δ_c : ℝ) (u_t : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ)
    (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  -(1 - lam) * weightedSumRate h μ c P δ_c +
    (ρ / 2) * vecNormSq (P.vec - selectPVec u_t + d_t)

/-- Repaired WMMSE QCQP objective function for the $\mathbf{v}$-update step:
$$(1 - \lambda)\sum_{k \in \mathcal{K}} \mu_k\left(-C_k +
\xi_k^{\delta_{\mathrm{c}}}(w_k, g_k)\right) +
\frac{\rho}{2}\lVert \mathrm{vec}(\mathbf{P}) - \mathbf{D}_{\mathrm{p}}\mathbf{u}^t +
\mathbf{d}^t \rVert_2^2.$$ -/
noncomputable def wmmseVUpdateObjective (lam ρ : ℝ) (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    (δ_c : ℝ) (u_t : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ)
    (w : Fin K → ℝ) (g : Fin K → ℂ)
    (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  (1 - lam) * (∑ k : Fin K, μ k * (-c k + privateWmse (h k) P δ_c k (w k) (g k))) +
    (ρ / 2) * vecNormSq (P.vec - selectPVec u_t + d_t)

/-- At the MMSE weights $w_k^{\mathrm{MMSE},\delta_{\mathrm{c}}}$ and equalizers
$g_k^{\mathrm{MMSE},\delta_{\mathrm{c}}}$, the WMMSE common-rate constraint
$\sum_{k' \in \mathcal{K}} C_{k'} + \xi_{\mathrm{c},k}^{\delta_{\mathrm{c}}} \le 1$ is equivalent
to the original common-stream decodability constraint
$\sum_{k' \in \mathcal{K}} C_{k'} \le R_{\mathrm{c},k}(\mathbf{P},\delta_{\mathrm{c}})$. -/
theorem wmmseCommonConstraint_iff_isCommonRateFeasible (h : Fin K → Fin N_t → ℂ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    (∀ k : Fin K,
      (∑ k' : Fin K, c k') +
        commonWmse (h k) P δ_c (commonMmseWeight (h k) P δ_c)
          (commonMmseEqualizer (h k) P δ_c) ≤ 1) ↔
      IsCommonRateFeasible h δ_c c P := by
  rw [isCommonRateFeasible_iff]
  refine forall_congr' fun k ↦ ?_
  rw [commonWmse_at_mmse (h k) P hδ]
  constructor <;> intro hk <;> linarith

/-- At the MMSE weights and equalizers, the WMMSE objective `wmmseVUpdateObjective` differs from
the ADMM $\mathbf{v}$-update objective `vUpdateObjective` only by the constant offset
$(1 - \lambda)\sum_{k \in \mathcal{K}} \mu_k$. -/
theorem wmmseVUpdateObjective_at_mmse_eq (lam ρ : ℝ) (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (u_t : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ)
    (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    wmmseVUpdateObjective lam ρ h μ δ_c u_t d_t
        (fun k ↦ privateMmseWeight (h k) P δ_c k)
        (fun k ↦ privateMmseEqualizer (h k) P δ_c k) c P =
      vUpdateObjective lam ρ h μ δ_c u_t d_t c P + (1 - lam) * ∑ k : Fin K, μ k := by
  unfold wmmseVUpdateObjective vUpdateObjective
  rw [weightedSumRate_def]
  simp_rw [privateWmse_at_mmse _ P hδ]
  have hsum :
      (∑ k : Fin K, μ k * (-c k + (1 - privateRate (h k) P δ_c k))) =
        -(∑ k : Fin K, μ k * (c k + privateRate (h k) P δ_c k)) + ∑ k : Fin K, μ k := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

/-- Sum-of-squares expansion of the common-stream MSE showing that Eq. (16) equals
$\mathbb{E}\{\lvert g_{\mathrm{c},k} \tilde{y}_k^{\delta_{\mathrm{c}}} - s_{\mathrm{c}} \rvert^2\}$
under uncorrelated unit-power streams $\mathbb{E}\{\mathbf{s}\mathbf{s}^H\} = \mathbf{I}_{K+2}$
and unit-variance noise $\sigma_{n,k}^2 = 1$ (for $\delta_{\mathrm{c}} \in \{0, 1\}$). -/
theorem commonMse_eq_sum_normSq (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (g : ℂ) :
    commonMse h_k P δ_c g =
      Complex.normSq (g * hermitianInner h_k (commonPrecoder P) - 1) +
        (∑ j : Fin K, Complex.normSq (g * hermitianInner h_k (privatePrecoder P j))) +
        δ_c * Complex.normSq (g * hermitianInner h_k (radarPrecoder P)) +
        Complex.normSq g := by
  have hsub1 :
      Complex.normSq (g * hermitianInner h_k (commonPrecoder P) - 1) =
        Complex.normSq g * Complex.normSq (hermitianInner h_k (commonPrecoder P)) -
          2 * (g * hermitianInner h_k (commonPrecoder P)).re + 1 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im]
    ring
  unfold commonMse commonRxPower
  rw [commonSinrDenom_def]
  simp only [map_mul, ← Finset.mul_sum, hsub1]
  ring

/-- Sum-of-squares expansion of the private-stream MSE showing that Eq. (17) equals
$\mathbb{E}\{\lvert g_k (\tilde{y}_k^{\delta_{\mathrm{c}}} - \mathbf{h}_k^H
\mathbf{p}_{\mathrm{c}} s_{\mathrm{c}}) - s_k \rvert^2\}$ under
$\mathbb{E}\{\mathbf{s}\mathbf{s}^H\} = \mathbf{I}_{K+2}$ and $\sigma_{n,k}^2 = 1$
(for $\delta_{\mathrm{c}} \in \{0, 1\}$). -/
theorem privateMse_eq_sum_normSq (h_k : Fin N_t → ℂ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ)
    (δ_c : ℝ) (k : Fin K) (g : ℂ) :
    privateMse h_k P δ_c k g =
      Complex.normSq (g * hermitianInner h_k (privatePrecoder P k) - 1) +
        (∑ j ∈ Finset.univ.erase k,
          Complex.normSq (g * hermitianInner h_k (privatePrecoder P j))) +
        δ_c * Complex.normSq (g * hermitianInner h_k (radarPrecoder P)) +
        Complex.normSq g := by
  have hsub1 :
      Complex.normSq (g * hermitianInner h_k (privatePrecoder P k) - 1) =
        Complex.normSq g * Complex.normSq (hermitianInner h_k (privatePrecoder P k)) -
          2 * (g * hermitianInner h_k (privatePrecoder P k)).re + 1 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im]
    ring
  unfold privateMse
  rw [privateRxPower_eq_privateSinrDenom_add h_k P δ_c k, privateSinrDenom_def]
  simp only [map_mul, ← Finset.mul_sum, hsub1]
  ring

private lemma normSq_convex_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : ℂ) :
    Complex.normSq ((a : ℂ) * x + (b : ℂ) * y) ≤
      a * Complex.normSq x + b * Complex.normSq y := by
  have hdiff :
      a * Complex.normSq x + b * Complex.normSq y -
          Complex.normSq ((a : ℂ) * x + (b : ℂ) * y) =
        a * b * Complex.normSq (x - y) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination
      -(a * (x.re ^ 2 + x.im ^ 2) + b * (y.re ^ 2 + y.im ^ 2)) * hab
  have hnonneg : 0 ≤ a * b * Complex.normSq (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (Complex.normSq_nonneg _)
  linarith

private lemma hermitianInner_convex_comb {n : Type*} [Fintype n] (h : n → ℂ) (a b : ℝ)
    (u v : n → ℂ) :
    hermitianInner h (a • u + b • v) =
      (a : ℂ) * hermitianInner h u + (b : ℂ) * hermitianInner h v := by
  have hsmul (r : ℝ) (w : n → ℂ) : r • w = (r : ℂ) • w := by
    ext i
    simp [Complex.real_smul]
  rw [hsmul, hsmul, hermitianInner_add_right, hermitianInner_smul_right,
    hermitianInner_smul_right]

/-- For a fixed scalar equalizer $g$, the common-stream MSE
$\varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}}(g)$ is a convex quadratic function of the
precoder matrix $\mathbf{P}$ (for $\delta_{\mathrm{c}} \ge 0$). -/
theorem convexOn_commonMse (h_k : Fin N_t → ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) (g : ℂ) :
    ConvexOn ℝ Set.univ (fun P : Matrix (Fin N_t) (Fin (K + 2)) ℂ ↦ commonMse h_k P δ_c g) := by
  refine ⟨convex_univ, fun P₁ _ P₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [commonMse_eq_sum_normSq, commonMse_eq_sum_normSq, commonMse_eq_sum_normSq]
  have hc_lin :
      g * hermitianInner h_k (commonPrecoder (a • P₁ + b • P₂)) - 1 =
        (a : ℂ) * (g * hermitianInner h_k (commonPrecoder P₁) - 1) +
          (b : ℂ) * (g * hermitianInner h_k (commonPrecoder P₂) - 1) := by
    have hpc : commonPrecoder (a • P₁ + b • P₂) =
        a • commonPrecoder P₁ + b • commonPrecoder P₂ := rfl
    rw [hpc, hermitianInner_convex_comb]
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination habc
  have hp_lin (j : Fin K) :
      g * hermitianInner h_k (privatePrecoder (a • P₁ + b • P₂) j) =
        (a : ℂ) * (g * hermitianInner h_k (privatePrecoder P₁ j)) +
          (b : ℂ) * (g * hermitianInner h_k (privatePrecoder P₂ j)) := by
    have hpj : privatePrecoder (a • P₁ + b • P₂) j =
        a • privatePrecoder P₁ j + b • privatePrecoder P₂ j := rfl
    rw [hpj, hermitianInner_convex_comb]
    ring
  have hr_lin :
      g * hermitianInner h_k (radarPrecoder (a • P₁ + b • P₂)) =
        (a : ℂ) * (g * hermitianInner h_k (radarPrecoder P₁)) +
          (b : ℂ) * (g * hermitianInner h_k (radarPrecoder P₂)) := by
    have hpr : radarPrecoder (a • P₁ + b • P₂) =
        a • radarPrecoder P₁ + b • radarPrecoder P₂ := rfl
    rw [hpr, hermitianInner_convex_comb]
    ring
  have h1 := normSq_convex_comb_le ha hb hab
    (g * hermitianInner h_k (commonPrecoder P₁) - 1)
    (g * hermitianInner h_k (commonPrecoder P₂) - 1)
  rw [← hc_lin] at h1
  have h2 :
      (∑ j : Fin K, Complex.normSq (g * hermitianInner h_k (privatePrecoder (a • P₁ + b • P₂) j))) ≤
        a * (∑ j : Fin K, Complex.normSq (g * hermitianInner h_k (privatePrecoder P₁ j))) +
          b * (∑ j : Fin K, Complex.normSq (g * hermitianInner h_k (privatePrecoder P₂ j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hp_lin j]
    exact normSq_convex_comb_le ha hb hab _ _
  have h3 := normSq_convex_comb_le ha hb hab
    (g * hermitianInner h_k (radarPrecoder P₁))
    (g * hermitianInner h_k (radarPrecoder P₂))
  rw [← hr_lin] at h3
  have h3' := mul_le_mul_of_nonneg_left h3 hδ
  have h4 : Complex.normSq g = a * Complex.normSq g + b * Complex.normSq g := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- For a fixed scalar equalizer $g$, the private-stream MSE
$\varepsilon_k^{\delta_{\mathrm{c}}}(g)$ is a convex quadratic function of the precoder matrix
$\mathbf{P}$ (for $\delta_{\mathrm{c}} \ge 0$). -/
theorem convexOn_privateMse (h_k : Fin N_t → ℂ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) (k : Fin K) (g : ℂ) :
    ConvexOn ℝ Set.univ (fun P : Matrix (Fin N_t) (Fin (K + 2)) ℂ ↦
      privateMse h_k P δ_c k g) := by
  refine ⟨convex_univ, fun P₁ _ P₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [privateMse_eq_sum_normSq, privateMse_eq_sum_normSq, privateMse_eq_sum_normSq]
  have hk_lin :
      g * hermitianInner h_k (privatePrecoder (a • P₁ + b • P₂) k) - 1 =
        (a : ℂ) * (g * hermitianInner h_k (privatePrecoder P₁ k) - 1) +
          (b : ℂ) * (g * hermitianInner h_k (privatePrecoder P₂ k) - 1) := by
    have hpk : privatePrecoder (a • P₁ + b • P₂) k =
        a • privatePrecoder P₁ k + b • privatePrecoder P₂ k := rfl
    rw [hpk, hermitianInner_convex_comb]
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination habc
  have hp_lin (j : Fin K) :
      g * hermitianInner h_k (privatePrecoder (a • P₁ + b • P₂) j) =
        (a : ℂ) * (g * hermitianInner h_k (privatePrecoder P₁ j)) +
          (b : ℂ) * (g * hermitianInner h_k (privatePrecoder P₂ j)) := by
    have hpj : privatePrecoder (a • P₁ + b • P₂) j =
        a • privatePrecoder P₁ j + b • privatePrecoder P₂ j := rfl
    rw [hpj, hermitianInner_convex_comb]
    ring
  have hr_lin :
      g * hermitianInner h_k (radarPrecoder (a • P₁ + b • P₂)) =
        (a : ℂ) * (g * hermitianInner h_k (radarPrecoder P₁)) +
          (b : ℂ) * (g * hermitianInner h_k (radarPrecoder P₂)) := by
    have hpr : radarPrecoder (a • P₁ + b • P₂) =
        a • radarPrecoder P₁ + b • radarPrecoder P₂ := rfl
    rw [hpr, hermitianInner_convex_comb]
    ring
  have h1 := normSq_convex_comb_le ha hb hab
    (g * hermitianInner h_k (privatePrecoder P₁ k) - 1)
    (g * hermitianInner h_k (privatePrecoder P₂ k) - 1)
  rw [← hk_lin] at h1
  have h2 :
      (∑ j ∈ Finset.univ.erase k,
          Complex.normSq (g * hermitianInner h_k (privatePrecoder (a • P₁ + b • P₂) j))) ≤
        a * (∑ j ∈ Finset.univ.erase k,
            Complex.normSq (g * hermitianInner h_k (privatePrecoder P₁ j))) +
          b * (∑ j ∈ Finset.univ.erase k,
            Complex.normSq (g * hermitianInner h_k (privatePrecoder P₂ j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hp_lin j]
    exact normSq_convex_comb_le ha hb hab _ _
  have h3 := normSq_convex_comb_le ha hb hab
    (g * hermitianInner h_k (radarPrecoder P₁))
    (g * hermitianInner h_k (radarPrecoder P₂))
  rw [← hr_lin] at h3
  have h3' := mul_le_mul_of_nonneg_left h3 hδ
  have h4 : Complex.normSq g = a * Complex.normSq g + b * Complex.normSq g := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Convexity of the repaired WMMSE QCQP objective (`RS_Radcom.tex:797`): for fixed nonnegative
weights $\mathbf{w} \ge 0$ and equalizers $\mathbf{g}$ (with $\lambda \le 1$, $\mu_k \ge 0$,
$\rho \ge 0$, $\delta_{\mathrm{c}} \ge 0$), `wmmseVUpdateObjective` is jointly convex in
$(\mathbf{c}, \mathbf{P})$. -/
theorem convexOn_wmmseVUpdateObjective {lam ρ : ℝ} (hlam : lam ≤ 1) (hρ : 0 ≤ ρ)
    (h : Fin K → Fin N_t → ℂ) {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (u_t : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ)
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) (g : Fin K → ℂ) :
    ConvexOn ℝ Set.univ (fun cP : (Fin K → ℝ) × Matrix (Fin N_t) (Fin (K + 2)) ℂ ↦
      wmmseVUpdateObjective lam ρ h μ δ_c u_t d_t w g cP.1 cP.2) := by
  refine ⟨convex_univ, fun ⟨c₁, P₁⟩ _ ⟨c₂, P₂⟩ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, wmmseVUpdateObjective]
  have hcomm :
      (∑ k : Fin K, μ k * (-(a • c₁ + b • c₂) k +
          privateWmse (h k) (a • P₁ + b • P₂) δ_c k (w k) (g k))) ≤
        a * (∑ k : Fin K, μ k * (-c₁ k + privateWmse (h k) P₁ δ_c k (w k) (g k))) +
          b * (∑ k : Fin K, μ k * (-c₂ k + privateWmse (h k) P₂ δ_c k (w k) (g k))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmse := (convexOn_privateMse (h k) hδ k (g k)).2
      (Set.mem_univ P₁) (Set.mem_univ P₂) ha hb hab
    simp only [smul_eq_mul] at hmse
    have hwmse :
        privateWmse (h k) (a • P₁ + b • P₂) δ_c k (w k) (g k) ≤
          a * privateWmse (h k) P₁ δ_c k (w k) (g k) +
            b * privateWmse (h k) P₂ δ_c k (w k) (g k) := by
      unfold privateWmse
      have hlog : Real.logb 2 (w k) = a * Real.logb 2 (w k) + b * Real.logb 2 (w k) := by
        rw [← add_mul, hab, one_mul]
      nlinarith [hw k, hmse]
    have hc_eq : (a • c₁ + b • c₂) k = a * c₁ k + b * c₂ k := rfl
    rw [hc_eq]
    nlinarith [hμ k, hwmse]
  have hpen :
      vecNormSq ((a • P₁ + b • P₂).vec - selectPVec u_t + d_t) ≤
        a * vecNormSq (P₁.vec - selectPVec u_t + d_t) +
          b * vecNormSq (P₂.vec - selectPVec u_t + d_t) := by
    simp only [vecNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    have hpt :
        ((a • P₁ + b • P₂).vec - selectPVec u_t + d_t) ij =
          (a : ℂ) * ((P₁.vec - selectPVec u_t + d_t) ij) +
            (b : ℂ) * ((P₂.vec - selectPVec u_t + d_t) ij) := by
      have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Pi.add_apply, Pi.sub_apply, Matrix.vec, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul]
      linear_combination (selectPVec u_t ij - d_t ij) * habc
    rw [hpt]
    exact normSq_convex_comb_le ha hb hab _ _
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam
  have h2 : 0 ≤ ρ / 2 := div_nonneg hρ zero_le_two
  nlinarith [mul_le_mul_of_nonneg_left hcomm h1, mul_le_mul_of_nonneg_left hpen h2]

/-- $(\ln 2)$-normalized WMMSE QCQP objective for the $\mathbf{v}$-update step, whose global
minimization over all $w_k > 0$ and $g_k \in \mathbb{C}$ recovers `vUpdateObjective` up to the
constant shift $(1 - \lambda)\sum_{k \in \mathcal{K}} \mu_k$. -/
noncomputable def normalizedWmmseVUpdateObjective (lam ρ : ℝ) (h : Fin K → Fin N_t → ℂ)
    (μ : Fin K → ℝ) (δ_c : ℝ) (u_t : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ)
    (w : Fin K → ℝ) (g : Fin K → ℂ)
    (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  (1 - lam) * (∑ k : Fin K, μ k * (-c k + normalizedPrivateWmse (h k) P δ_c k (w k) (g k))) +
    (ρ / 2) * vecNormSq (P.vec - selectPVec u_t + d_t)

/-- Variational equivalence of the $(\ln 2)$-normalized WMMSE subproblem (Eq. (22)) with the ADMM
$\mathbf{v}$-update objective (Eq. (14)): for all $w_k > 0$ and $g_k \in \mathbb{C}$, the
normalized WMMSE objective majorizes `vUpdateObjective` $+ (1 - \lambda)\sum_k \mu_k$, attaining
exact equality at the MMSE weights and equalizers. -/
theorem vUpdateObjective_add_const_le_normalizedWmmseVUpdateObjective {lam : ℝ} (hlam : lam ≤ 1)
    (ρ : ℝ) (h : Fin K → Fin N_t → ℂ) {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    {δ_c : ℝ} (hδ : 0 ≤ δ_c) (u_t : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (g : Fin K → ℂ)
    (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    vUpdateObjective lam ρ h μ δ_c u_t d_t c P + (1 - lam) * ∑ k : Fin K, μ k ≤
      normalizedWmmseVUpdateObjective lam ρ h μ δ_c u_t d_t w g c P := by
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam
  unfold normalizedWmmseVUpdateObjective vUpdateObjective
  rw [weightedSumRate_def]
  have hsum :
      (∑ k : Fin K, μ k * (-c k + (1 - privateRate (h k) P δ_c k))) ≤
        ∑ k : Fin K, μ k * (-c k + normalizedPrivateWmse (h k) P δ_c k (w k) (g k)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hμ k)
    linarith [normalizedPrivateWmse_ge_one_sub_privateRate (h k) P hδ k (hw k) (g k)]
  have hrew :
      (∑ k : Fin K, μ k * (-c k + (1 - privateRate (h k) P δ_c k))) =
        -(∑ k : Fin K, μ k * (c k + privateRate (h k) P δ_c k)) + ∑ k : Fin K, μ k := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hsum h1]

/-- At the MMSE weights and equalizers, `normalizedWmmseVUpdateObjective` equals
`vUpdateObjective` plus the constant offset $(1 - \lambda)\sum_{k \in \mathcal{K}} \mu_k$. -/
theorem normalizedWmmseVUpdateObjective_at_mmse_eq (lam ρ : ℝ) (h : Fin K → Fin N_t → ℂ)
    (μ : Fin K → ℝ) {δ_c : ℝ} (hδ : 0 ≤ δ_c) (u_t : AdmmVar N_t K)
    (d_t : Fin (K + 2) × Fin N_t → ℂ) (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) :
    normalizedWmmseVUpdateObjective lam ρ h μ δ_c u_t d_t
        (fun k ↦ privateMmseWeight (h k) P δ_c k)
        (fun k ↦ privateMmseEqualizer (h k) P δ_c k) c P =
      vUpdateObjective lam ρ h μ δ_c u_t d_t c P + (1 - lam) * ∑ k : Fin K, μ k := by
  unfold normalizedWmmseVUpdateObjective vUpdateObjective
  rw [weightedSumRate_def]
  simp_rw [normalizedPrivateWmse_at_mmse _ P hδ]
  have hsum :
      (∑ k : Fin K, μ k * (-c k + (1 - privateRate (h k) P δ_c k))) =
        -(∑ k : Fin K, μ k * (c k + privateRate (h k) P δ_c k)) + ∑ k : Fin K, μ k := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

/-- The literal doubly negated expression
$-(1 - \lambda)\sum_{k \in \mathcal{K}} \mu_k(-C_k + \xi_k^{\delta_{\mathrm{c}}})$ printed in
Eq. (22) (``, `RS_Radcom.tex:789`). -/
noncomputable def literalWmmseCommTerm (lam : ℝ) (h : Fin K → Fin N_t → ℂ) (μ : Fin K → ℝ)
    (δ_c : ℝ) (w : Fin K → ℝ) (g : Fin K → ℂ)
    (c : Fin K → ℝ) (P : Matrix (Fin N_t) (Fin (K + 2)) ℂ) : ℝ :=
  -(1 - lam) * (∑ k : Fin K, μ k * (-c k + privateWmse (h k) P δ_c k (w k) (g k)))

/-- Counterexample showing on a non-degenerate multi-antenna multi-user system
($N_{\mathrm{t}} = 2, K = 2, P_{\mathrm{t}} = 2, \lambda = 1/2 \in (0, 1)$) that the literal doubly
negated communication term in Eq. (22) strictly increases with $C_k$, so minimizing it prefers
smaller common rates $C_k$, opposite to the ADMM $\mathbf{v}$-update objective. -/
theorem literalWmmseObjective_double_negation_counterexample :
    ∃ (h : Fin 2 → Fin 2 → ℂ) (μ c₁ c₂ : Fin 2 → ℝ) (P : Matrix (Fin 2) (Fin (2 + 2)) ℂ),
      (∀ k, 0 < μ k) ∧
      IsDfrcFeasible h 2 0 c₁ P ∧
      IsDfrcFeasible h 2 0 c₂ P ∧
      weightedSumRate h μ c₁ P 0 < weightedSumRate h μ c₂ P 0 ∧
      literalWmmseCommTerm (1 / 2) h μ 0
        (fun k ↦ privateMmseWeight (h k) P 0 k)
        (fun k ↦ privateMmseEqualizer (h k) P 0 k) c₁ P <
      literalWmmseCommTerm (1 / 2) h μ 0
        (fun k ↦ privateMmseWeight (h k) P 0 k)
        (fun k ↦ privateMmseEqualizer (h k) P 0 k) c₂ P := by
  let h : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1
  let μ : Fin 2 → ℝ := fun _ ↦ 1
  let P : Matrix (Fin 2) (Fin (2 + 2)) ℂ := mkPrecoder (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0)
  let c₁ : Fin 2 → ℝ := fun _ ↦ 0
  let c₂ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hrate (k : Fin 2) : commonRate (h k) P 0 = Real.logb 2 5 := by
    have hinner : hermitianInner (h k) (commonPrecoder P) = 2 := by
      rw [hermitianInner_apply, Fin.sum_univ_two]
      simp [P, h]
      norm_num
    have hdenom : commonSinrDenom (h k) P 0 = 1 := by
      simp [commonSinrDenom_def, P, hermitianInner_apply]
    rw [commonRate_def, commonSinr_def, hinner, hdenom]
    have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    rw [h2]
    norm_num
  have hlog5 : (1 : ℝ) ≤ Real.logb 2 5 := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by norm_num)]
    norm_num
  refine ⟨h, μ, c₁, c₂, P, fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun k ↦ ?_, fun _ ↦ le_rfl, fun n ↦ ?_⟩
    · rw [hrate k]
      simp [c₁]
      linarith
    · rw [antennaTransmitPower_eq_streams, Fin.sum_univ_two]
      simp [P]
  · refine ⟨fun k ↦ ?_, fun _ ↦ by norm_num [c₂], fun n ↦ ?_⟩
    · rw [hrate k, Fin.sum_univ_two]
      simp [c₂]
      linarith
    · rw [antennaTransmitPower_eq_streams, Fin.sum_univ_two]
      simp [P]
  · rw [weightedSumRate_def, weightedSumRate_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [μ, c₁, c₂]
    linarith
  · unfold literalWmmseCommTerm
    simp_rw [privateWmse_at_mmse _ P le_rfl]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [μ, c₁, c₂]
    linarith

end WmmseAlgorithm

end Papers.arxiv_2103_07914
