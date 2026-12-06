module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Songtao Lu,
   Naofal Al-Dhahir, Sha Zhang, Shiyin Li, "Robust Beamforming Design for Covert
   Communications", arXiv:2103.16786 (v1), https://arxiv.org/abs/2103.16786. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_2103_16786.SystemModel

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Zero-Forcing Beamformers Design and Multiplexing Gain Analysis

Formalization of Section III-B ("Proposed Zero-Forcing Beamformers Design",
`Robust_covert.tex`, lines 664--785) of Ma et al. (`arXiv:2103.16786v1`) under standard Lean
axioms:

- Joint zero-forcing (ZF) feasibility problem (`Robust_covert.tex:686-696`): nulling interference
  at Willie, Carol, and Bob while satisfying Carol's QoS equality $R_{c,1} = R_{c,0}$, perfect
  covertness $D(p_0 \| p_1) = 0$, and interference-free Bob rate $R_b$.
- Decoupled cover-beamformer subproblem (`Robust_covert.tex:704-707`) and its semidefinite
  relaxation (`Robust_covert.tex:725-733`), including the SDR power lower bound and rank-one
  exact recovery.
- Decoupled Bob ZF subproblem (`Robust_covert.tex:746-752`) and its phase-aligned second-order
  cone program (SOCP) reformulation (`Robust_covert.tex:754-760`).
- Exact orthogonal projection $\mathbf{P}_{w,c}^\perp$ onto
  $(\mathrm{span}\{\mathbf{h}_w, \mathbf{h}_c\})^\perp$, Cauchy-Schwarz optimality of the
  closed-form ZF beamformer $\mathbf{w}_b^{\mathrm{ZF}}(P_{\mathrm{total}})$, and asymptotic
  multiplexing gain equal to $1$ (`Robust_covert.tex:777-783`).
- Compiling counterexample (`paper_zf_projector_counterexample`) showing that the paper's
  unnormalized projector formula $\mathbf{I} - \mathbf{H}_{w,c}\mathbf{H}_{w,c}^H /
  \|\mathbf{H}_{w,c}\|_F^2$ fails the ZF orthogonality constraints on $N = 3$ antennas.

## Main declarations

- `IsZeroForcingFeasible`: feasibility predicate for the joint ZF problem
  (`Robust_covert.tex:686-696`).
- `IsZFCoverCarrierFeasible`, `IsZFCoverCarrierSdrFeasible`: feasibility predicates for
  the cover subproblem (`Robust_covert.tex:704-707`) and its SDR (`Robust_covert.tex:725-733`).
- `IsZFBobFeasible`, `IsZFBobSocpFeasible`: feasibility predicates for Bob's ZF subproblem
  (`Robust_covert.tex:746-752`) and its SOCP reformulation (`Robust_covert.tex:754-760`).
- `zfOrthProj`, `zfOptBeamformer`, `zfOrthProj_ne_zero_of_not_mem_span`,
  `zfOrthSubmodule_eq_bot_of_card_le_two`: exact orthogonal projector onto
  $(\mathrm{span}\{\mathbf{h}_w, \mathbf{h}_c\})^\perp$, $N \ge 3$ antenna necessity/sufficiency,
  and optimal ZF beamformer for Bob.
- `zf_multiplexing_gain`: high-SNR multiplexing gain limit $\lim_{P_{\mathrm{total}} \to \infty}
  R_b / \log_2 \mathrm{SNR} = 1$.
- `paperRawProj`, `paper_zf_projector_counterexample`,
  `paper_zf_projector_scalar_norm_counterexample`: counterexamples to the paper's unnormalized
  projector expression.
- `exists_zeroForcing_witness`: intended-domain $N = 3$ joint non-vacuity witness.

## Source correspondence

- `Robust_covert.tex`, Section III-B (`Robust_covert.tex:664-785`).

## Formalization Notes

See `README.md#formalization-notes` for the unnormalized projector denominator in Section III-B.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_16786

open Filter InformationTheory MeasureTheory Real Topology

section JointZeroForcing

variable {N : ℕ}

/-- Joint zero-forcing feasibility predicate (`Robust_covert.tex:686-696`):
$\mathbf{h}_w^H \mathbf{w}_b = 0$, $\mathbf{h}_c^H \mathbf{w}_b = 0$,
$\mathbf{h}_b^H \mathbf{w}_{c,1} = 0$, $|\mathbf{h}_c^H \mathbf{w}_{c,1}|^2 = \tau_1$,
$|\mathbf{h}_w^H \mathbf{w}_{c,1}|^2 = \tau_2$, and
$\|\mathbf{w}_b\|^2 + \|\mathbf{w}_{c,1}\|^2 \le P_{\mathrm{total}}$. -/
@[expose]
def IsZeroForcingFeasible (hb hc hw : Fin N → ℂ) (τ₁ τ₂ Ptotal : ℝ)
    (wb wc1 : Fin N → ℂ) : Prop :=
  channelInner hw wb = 0 ∧
  channelInner hc wb = 0 ∧
  channelInner hb wc1 = 0 ∧
  channelGain hc wc1 = τ₁ ∧
  channelGain hw wc1 = τ₂ ∧
  vecNormSq wb + vecNormSq wc1 ≤ Ptotal

/-- Definitional expansion of `IsZeroForcingFeasible`. -/
lemma isZeroForcingFeasible_def (hb hc hw : Fin N → ℂ) (τ₁ τ₂ Ptotal : ℝ)
    (wb wc1 : Fin N → ℂ) :
    IsZeroForcingFeasible hb hc hw τ₁ τ₂ Ptotal wb wc1 =
      (channelInner hw wb = 0 ∧ channelInner hc wb = 0 ∧ channelInner hb wc1 = 0 ∧
        channelGain hc wc1 = τ₁ ∧ channelGain hw wc1 = τ₂ ∧
        vecNormSq wb + vecNormSq wc1 ≤ Ptotal) :=
  rfl

/-- Every zero-forcing feasible pair achieves Carol's exact QoS equality
$R_{c,1}(\mathbf{w}_{c,1}, \mathbf{w}_b) = R_{c,0}(\mathbf{w}_{c,0})$ when
$\tau_1 = |\mathbf{h}_c^H \mathbf{w}_{c,0}|^2$ and $\sigma_c^2 > 0$. -/
theorem IsZeroForcingFeasible.rateCarolH1_eq_rateCarolH0
    {hb hc hw wc0 wb wc1 : Fin N → ℂ} {τ₂ Ptotal σcSq : ℝ} (hσ : 0 < σcSq)
    (h : IsZeroForcingFeasible hb hc hw (channelGain hc wc0) τ₂ Ptotal wb wc1) :
    rateCarolH1 hc wc1 wb σcSq = rateCarolH0 hc wc0 σcSq := by
  obtain ⟨_, hcb, _, hcc1, _, _⟩ := h
  have hgain_wb : channelGain hc wb = 0 := by rw [channelGain_def, hcb, Complex.normSq_zero]
  rw [rateCarolH1_eq_rateCarolH0_iff hc wc0 wc1 wb hσ, hgain_wb, zero_add, hcc1]

/-- Every zero-forcing feasible pair matches Willie's received signal variance
$\lambda_1 = \lambda_0$ when $\tau_2 = |\mathbf{h}_w^H \mathbf{w}_{c,0}|^2$. -/
theorem IsZeroForcingFeasible.willieVarH1_eq_willieVarH0
    {hb hc hw wc0 wb wc1 : Fin N → ℂ} {τ₁ Ptotal σwSq : ℝ}
    (h : IsZeroForcingFeasible hb hc hw τ₁ (channelGain hw wc0) Ptotal wb wc1) :
    willieVarH1 hw wc1 wb σwSq = willieVarH0 hw wc0 σwSq := by
  obtain ⟨hwb, _, _, _, hwc1, _⟩ := h
  have hgain_wb : channelGain hw wb = 0 := by rw [channelGain_def, hwb, Complex.normSq_zero]
  rw [willieVarH1_def, willieVarH0_def, hgain_wb, hwc1, add_zero]

/-- Every zero-forcing feasible pair achieves perfect covertness $D(p_0 \| p_1) = 0$
in closed form when $\tau_2 = |\mathbf{h}_w^H \mathbf{w}_{c,0}|^2$ and $\sigma_w^2 > 0$. -/
theorem IsZeroForcingFeasible.klDivReal_eq_zero
    {hb hc hw wc0 wb wc1 : Fin N → ℂ} {τ₁ Ptotal σwSq : ℝ} (hσ : 0 < σwSq)
    (h : IsZeroForcingFeasible hb hc hw τ₁ (channelGain hw wc0) Ptotal wb wc1) :
    klDivReal (willieVarH0 hw wc0 σwSq) (willieVarH1 hw wc1 wb σwSq) = 0 := by
  rw [h.willieVarH1_eq_willieVarH0,
    klDivReal_eq_zero_iff (willieVarH0_pos hw wc0 hσ) (willieVarH0_pos hw wc0 hσ)]

/-- Every zero-forcing feasible pair achieves zero measure-theoretic KL divergence
$(D_{\mathrm{KL}}(\mathcal{CN}(0,\lambda_0) \| \mathcal{CN}(0,\lambda_1))).\mathrm{toReal} = 0$. -/
theorem IsZeroForcingFeasible.toReal_klDiv_willieMeasure_eq_zero
    {hb hc hw wc0 wb wc1 : Fin N → ℂ} {τ₁ Ptotal σwSq : ℝ} (hσ : 0 < σwSq)
    (h : IsZeroForcingFeasible hb hc hw τ₁ (channelGain hw wc0) Ptotal wb wc1) :
    (klDiv (willieMeasure (willieVarH0 hw wc0 σwSq))
      (willieMeasure (willieVarH1 hw wc1 wb σwSq))).toReal = 0 := by
  rw [toReal_klDiv_willieMeasure_eq (willieVarH0_pos hw wc0 hσ) (willieVarH1_pos hw wc1 wb hσ),
    h.klDivReal_eq_zero hσ]

/-- Every zero-forcing feasible pair eliminates cover interference at Bob, yielding
$R_b(\mathbf{w}_{c,1}, \mathbf{w}_b) = \log_2(1 + |\mathbf{h}_b^H \mathbf{w}_b|^2 /
\sigma_b^2)$. -/
theorem IsZeroForcingFeasible.rateBob_eq
    {hb hc hw wb wc1 : Fin N → ℂ} {τ₁ τ₂ Ptotal σbSq : ℝ}
    (h : IsZeroForcingFeasible hb hc hw τ₁ τ₂ Ptotal wb wc1) :
    rateBob hb wc1 wb σbSq = Real.logb 2 (1 + channelGain hb wb / σbSq) := by
  obtain ⟨_, _, hbc1, _, _, _⟩ := h
  have hgain_wc1 : channelGain hb wc1 = 0 := by rw [channelGain_def, hbc1, Complex.normSq_zero]
  rw [rateBob_def, hgain_wc1, zero_add]

end JointZeroForcing

section CoverSubproblemAndSDR

variable {N : ℕ}

/-- Feasibility predicate for the decoupled cover-beamformer subproblem
(`Robust_covert.tex:704-707`): $\mathbf{h}_b^H \mathbf{w}_{c,1} = 0$,
$|\mathbf{h}_c^H \mathbf{w}_{c,1}|^2 = \tau_1$, and
$|\mathbf{h}_w^H \mathbf{w}_{c,1}|^2 = \tau_2$. -/
@[expose]
def IsZFCoverCarrierFeasible (hb hc hw : Fin N → ℂ) (τ₁ τ₂ : ℝ) (wc1 : Fin N → ℂ) : Prop :=
  channelInner hb wc1 = 0 ∧
  channelGain hc wc1 = τ₁ ∧
  channelGain hw wc1 = τ₂

/-- Definitional expansion of `IsZFCoverCarrierFeasible`. -/
lemma isZFCoverCarrierFeasible_def (hb hc hw : Fin N → ℂ) (τ₁ τ₂ : ℝ) (wc1 : Fin N → ℂ) :
    IsZFCoverCarrierFeasible hb hc hw τ₁ τ₂ wc1 =
      (channelInner hb wc1 = 0 ∧ channelGain hc wc1 = τ₁ ∧ channelGain hw wc1 = τ₂) :=
  rfl

/-- Feasibility predicate for the SDR relaxation (`Robust_covert.tex:725-733`) of the cover
subproblem (`Robust_covert.tex:704-707`):
$\mathrm{Tr}(\mathbf{W}_{c,1}\mathbf{h}_b\mathbf{h}_b^H) = 0$,
$\mathrm{Tr}(\mathbf{W}_{c,1}\mathbf{h}_c\mathbf{h}_c^H) = \tau_1$,
$\mathrm{Tr}(\mathbf{W}_{c,1}\mathbf{h}_w\mathbf{h}_w^H) = \tau_2$, and
$\mathbf{W}_{c,1} \succeq \mathbf{0}$. -/
@[expose]
def IsZFCoverCarrierSdrFeasible (hb hc hw : Fin N → ℂ) (τ₁ τ₂ : ℝ)
    (Wc1 : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  quadFormTrace hb Wc1 = 0 ∧
  quadFormTrace hc Wc1 = τ₁ ∧
  quadFormTrace hw Wc1 = τ₂ ∧
  Wc1.PosSemidef

/-- Definitional expansion of `IsZFCoverCarrierSdrFeasible`. -/
lemma isZFCoverCarrierSdrFeasible_def (hb hc hw : Fin N → ℂ) (τ₁ τ₂ : ℝ)
    (Wc1 : Matrix (Fin N) (Fin N) ℂ) :
    IsZFCoverCarrierSdrFeasible hb hc hw τ₁ τ₂ Wc1 =
      (quadFormTrace hb Wc1 = 0 ∧ quadFormTrace hc Wc1 = τ₁ ∧
        quadFormTrace hw Wc1 = τ₂ ∧ Wc1.PosSemidef) :=
  rfl

/-- Any rank-one cover beamformer $\mathbf{w}_{c,1}$ feasible for the cover subproblem
(`Robust_covert.tex:704-707`) lifts to a feasible matrix
$\mathbf{W}_{c,1} = \mathbf{w}_{c,1}\mathbf{w}_{c,1}^H$ for its SDR relaxation
(`Robust_covert.tex:725-733`). -/
theorem IsZFCoverCarrierFeasible.outerSelf_sdrFeasible
    {hb hc hw wc1 : Fin N → ℂ} {τ₁ τ₂ : ℝ}
    (h : IsZFCoverCarrierFeasible hb hc hw τ₁ τ₂ wc1) :
    IsZFCoverCarrierSdrFeasible hb hc hw τ₁ τ₂ (Matrix.vecMulVec wc1 (star wc1)) := by
  obtain ⟨hbc1, hcc1, hwc1⟩ := h
  refine ⟨?_, ?_, ?_, Matrix.posSemidef_vecMulVec_self_star wc1⟩
  · rw [quadFormTrace_vecMulVec, channelGain_def, hbc1, Complex.normSq_zero]
  · rw [quadFormTrace_vecMulVec, hcc1]
  · rw [quadFormTrace_vecMulVec, hwc1]

/-- SDR relaxation lower bound (`Robust_covert.tex:704-733`): if $\mathbf{W}_{c,1}$ minimizes
$\mathrm{Re}\,\mathrm{Tr}(\mathbf{W})$ over all SDR-feasible matrices, then
$\mathrm{Re}\,\mathrm{Tr}(\mathbf{W}_{c,1}) \le \|\mathbf{w}_{c,1}\|^2$ for every
rank-one feasible vector $\mathbf{w}_{c,1}$. -/
theorem IsZFCoverCarrierSdrFeasible.trace_le_vecNormSq_of_min
    {hb hc hw : Fin N → ℂ} {τ₁ τ₂ : ℝ} {Wc1 : Matrix (Fin N) (Fin N) ℂ}
    (hmin : ∀ W : Matrix (Fin N) (Fin N) ℂ,
      IsZFCoverCarrierSdrFeasible hb hc hw τ₁ τ₂ W → Wc1.trace.re ≤ W.trace.re)
    {wc1 : Fin N → ℂ} (hwc1 : IsZFCoverCarrierFeasible hb hc hw τ₁ τ₂ wc1) :
    Wc1.trace.re ≤ vecNormSq wc1 := by
  have hle := hmin (Matrix.vecMulVec wc1 (star wc1)) hwc1.outerSelf_sdrFeasible
  rwa [trace_vecMulVec_self_star] at hle

/-- Exact rank-one recovery for the cover SDR (`Robust_covert.tex:725-739`): if an SDR-feasible
matrix $\mathbf{W}_{c,1}$ satisfies $\mathrm{rank}(\mathbf{W}_{c,1}) = 1$, then
$\mathbf{W}_{c,1} = \mathbf{w}_{c,1}\mathbf{w}_{c,1}^H$ for a feasible cover vector
$\mathbf{w}_{c,1}$ with $\|\mathbf{w}_{c,1}\|^2 = \mathrm{Re}\,\mathrm{Tr}(\mathbf{W}_{c,1})$. -/
theorem IsZFCoverCarrierSdrFeasible.exists_vec_coverFeasible_of_rank_one
    {hb hc hw : Fin N → ℂ} {τ₁ τ₂ : ℝ} {Wc1 : Matrix (Fin N) (Fin N) ℂ}
    (h : IsZFCoverCarrierSdrFeasible hb hc hw τ₁ τ₂ Wc1) (hrank : Wc1.rank = 1) :
    ∃ wc1 : Fin N → ℂ,
      Wc1 = Matrix.vecMulVec wc1 (star wc1) ∧
      IsZFCoverCarrierFeasible hb hc hw τ₁ τ₂ wc1 ∧
      vecNormSq wc1 = Wc1.trace.re := by
  obtain ⟨hb0, hc1, hw2, hpsd⟩ := h
  obtain ⟨wc1, rfl⟩ := exists_vec_outerSelf_of_posSemidef_rank_one hpsd hrank
  rw [quadFormTrace_vecMulVec, channelGain_def, Complex.normSq_eq_zero] at hb0
  rw [quadFormTrace_vecMulVec] at hc1 hw2
  exact ⟨wc1, rfl, ⟨hb0, hc1, hw2⟩, (trace_vecMulVec_self_star wc1).symm⟩

end CoverSubproblemAndSDR

section BobSubproblemAndSOCP

variable {N : ℕ}

/-- Feasibility predicate for Bob's decoupled ZF beamforming subproblem
(`Robust_covert.tex:746-752`): $\mathbf{h}_w^H \mathbf{w}_b = 0$,
$\mathbf{h}_c^H \mathbf{w}_b = 0$, and $\|\mathbf{w}_b\|^2 + P_c \le P_{\mathrm{total}}$. -/
@[expose]
def IsZFBobFeasible (hc hw : Fin N → ℂ) (Pc Ptotal : ℝ) (wb : Fin N → ℂ) : Prop :=
  channelInner hw wb = 0 ∧
  channelInner hc wb = 0 ∧
  vecNormSq wb + Pc ≤ Ptotal

/-- Definitional expansion of `IsZFBobFeasible`. -/
lemma isZFBobFeasible_def (hc hw : Fin N → ℂ) (Pc Ptotal : ℝ) (wb : Fin N → ℂ) :
    IsZFBobFeasible hc hw Pc Ptotal wb =
      (channelInner hw wb = 0 ∧ channelInner hc wb = 0 ∧ vecNormSq wb + Pc ≤ Ptotal) :=
  rfl

/-- Feasibility predicate for the phase-aligned SOCP reformulation
(`Robust_covert.tex:754-760`) of Bob's ZF subproblem (`Robust_covert.tex:746-752`):
$\mathrm{Im}(\mathbf{h}_b^H \mathbf{w}_b) = 0$ together with `IsZFBobFeasible`. -/
@[expose]
def IsZFBobSocpFeasible (hb hc hw : Fin N → ℂ) (Pc Ptotal : ℝ) (wb : Fin N → ℂ) : Prop :=
  (channelInner hb wb).im = 0 ∧
  IsZFBobFeasible hc hw Pc Ptotal wb

/-- Definitional expansion of `IsZFBobSocpFeasible`. -/
lemma isZFBobSocpFeasible_def (hb hc hw : Fin N → ℂ) (Pc Ptotal : ℝ) (wb : Fin N → ℂ) :
    IsZFBobSocpFeasible hb hc hw Pc Ptotal wb =
      ((channelInner hb wb).im = 0 ∧ IsZFBobFeasible hc hw Pc Ptotal wb) :=
  rfl

/-- Gluing a feasible cover beamformer $\mathbf{w}_{c,1}$ (`Robust_covert.tex:704-707`) with a
feasible Bob beamformer $\mathbf{w}_b$ (`Robust_covert.tex:746-752`, at
$P_c = \|\mathbf{w}_{c,1}\|^2$) produces a jointly feasible ZF pair
(`Robust_covert.tex:686-696`). -/
theorem IsZFCoverCarrierFeasible.jointFeasible_of_bobFeasible
    {hb hc hw wb wc1 : Fin N → ℂ} {τ₁ τ₂ Ptotal : ℝ}
    (hc1 : IsZFCoverCarrierFeasible hb hc hw τ₁ τ₂ wc1)
    (hb1 : IsZFBobFeasible hc hw (vecNormSq wc1) Ptotal wb) :
    IsZeroForcingFeasible hb hc hw τ₁ τ₂ Ptotal wb wc1 := by
  obtain ⟨hbc1, hcc1, hwc1⟩ := hc1
  obtain ⟨hwb, hcb, hpow⟩ := hb1
  exact ⟨hwb, hcb, hbc1, hcc1, hwc1, hpow⟩

private lemma channelInner_smul_right (c : ℂ) (h w : Fin N → ℂ) :
    channelInner h (c • w) = c * channelInner h w := by
  simp only [channelInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma vecNormSq_smul (c : ℂ) (w : Fin N → ℂ) :
    vecNormSq (c • w) = Complex.normSq c * vecNormSq w := by
  simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

private lemma exists_unit_phase_align (z : ℂ) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧ (u * z).im = 0 ∧ 0 ≤ (u * z).re ∧
      ((u * z).re) ^ 2 = Complex.normSq z := by
  by_cases hz : z = 0
  · subst hz
    exact ⟨1, by simp, by simp, by simp, by simp⟩
  · have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hprod : star z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_ne)]
    refine ⟨star z / (‖z‖ : ℂ), ?_, ?_, ?_, ?_⟩
    · rw [map_div₀, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, sq, div_self (mul_ne_zero hnorm_ne hnorm_ne)]
    · rw [hprod, Complex.ofReal_im]
    · rw [hprod, Complex.ofReal_re]
      exact norm_nonneg z
    · rw [hprod, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Phase-rotation invariance (`Robust_covert.tex:746-760`): every beamformer $\mathbf{w}_b$
feasible for Bob's ZF subproblem (`Robust_covert.tex:746-752`) can be rotated by a unit-modulus
scalar $u$ ($|u|^2 = 1$) to obtain $\tilde{\mathbf{w}}_b = u \mathbf{w}_b$ feasible for the
phase-aligned SOCP reformulation (`Robust_covert.tex:754-760`) with
$\mathrm{Re}(\mathbf{h}_b^H \tilde{\mathbf{w}}_b) \ge 0$ and
$(\mathrm{Re}(\mathbf{h}_b^H \tilde{\mathbf{w}}_b))^2 = |\mathbf{h}_b^H \mathbf{w}_b|^2$. -/
theorem IsZFBobFeasible.exists_socpFeasible_phaseRotated
    {hb hc hw wb : Fin N → ℂ} {Pc Ptotal : ℝ}
    (h : IsZFBobFeasible hc hw Pc Ptotal wb) :
    ∃ wb' : Fin N → ℂ,
      IsZFBobSocpFeasible hb hc hw Pc Ptotal wb' ∧
      0 ≤ (channelInner hb wb').re ∧
      ((channelInner hb wb').re) ^ 2 = channelGain hb wb := by
  obtain ⟨hwb, hcb, hpow⟩ := h
  obtain ⟨u, hu_norm, hu_im, hu_re, hu_sq⟩ := exists_unit_phase_align (channelInner hb wb)
  refine ⟨u • wb, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [channelInner_smul_right]; exact hu_im
  · rw [channelInner_smul_right, hwb, mul_zero]
  · rw [channelInner_smul_right, hcb, mul_zero]
  · rw [vecNormSq_smul, hu_norm, one_mul]; exact hpow
  · rw [channelInner_smul_right]; exact hu_re
  · rw [channelInner_smul_right, channelGain_def]; exact hu_sq

/-- Exact equivalence between Bob's ZF subproblem (`Robust_covert.tex:746-752`) and its SOCP
reformulation (`Robust_covert.tex:754-760`): a phase-aligned feasible beamformer $\mathbf{w}_b^*$
with $\mathrm{Re}(\mathbf{h}_b^H \mathbf{w}_b^*) \ge 0$ maximizes
$\mathrm{Re}(\mathbf{h}_b^H \mathbf{w}_b)$ over the SOCP constraints if and only if it maximizes
$|\mathbf{h}_b^H \mathbf{w}_b|^2$ over the ZF subproblem. -/
theorem isZFBobSocpFeasible_optimality_iff
    {hb hc hw wbStar : Fin N → ℂ} {Pc Ptotal : ℝ}
    (hStar : IsZFBobSocpFeasible hb hc hw Pc Ptotal wbStar)
    (hre : 0 ≤ (channelInner hb wbStar).re) :
    (∀ wb : Fin N → ℂ, IsZFBobSocpFeasible hb hc hw Pc Ptotal wb →
      (channelInner hb wb).re ≤ (channelInner hb wbStar).re) ↔
    (∀ wb : Fin N → ℂ, IsZFBobFeasible hc hw Pc Ptotal wb →
      channelGain hb wb ≤ channelGain hb wbStar) := by
  have hgainStar : channelGain hb wbStar = ((channelInner hb wbStar).re) ^ 2 := by
    rw [channelGain_def, Complex.normSq_apply, hStar.1, mul_zero, add_zero, sq]
  constructor
  · intro hopt wb hwb
    obtain ⟨wb', hwb', hre', hsq'⟩ := hwb.exists_socpFeasible_phaseRotated
    have hle := hopt wb' hwb'
    rw [← hsq', hgainStar]
    exact (sq_le_sq₀ hre' hre).mpr hle
  · intro hopt wb hwb
    have hle := hopt wb hwb.2
    have hgain : channelGain hb wb = ((channelInner hb wb).re) ^ 2 := by
      rw [channelGain_def, Complex.normSq_apply, hwb.1, mul_zero, add_zero, sq]
    rw [hgain, hgainStar] at hle
    nlinarith [sq_nonneg ((channelInner hb wbStar).re - (channelInner hb wb).re)]

end BobSubproblemAndSOCP

section OrthogonalProjectorAndMultiplexing

variable {N : ℕ}

/-- Orthogonal complement subspace $(\mathrm{span}\{\mathbf{h}_w, \mathbf{h}_c\})^\perp$ in
`EuclideanSpace ℂ (Fin N)`. -/
noncomputable def zfOrthSubmodule (hw hc : Fin N → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  (Submodule.span ℂ
    ({WithLp.toLp 2 hw, WithLp.toLp 2 hc} : Set (EuclideanSpace ℂ (Fin N))))ᗮ

/-- Exact orthogonal projector $\mathbf{P}_{w,c}^\perp$ onto
$(\mathrm{span}\{\mathbf{h}_w, \mathbf{h}_c\})^\perp$. -/
@[expose]
noncomputable def zfOrthProj (hw hc v : Fin N → ℂ) : Fin N → ℂ :=
  WithLp.ofLp ((zfOrthSubmodule hw hc).starProjection (WithLp.toLp 2 v))

/-- Definitional expansion of `zfOrthProj`. -/
lemma zfOrthProj_def (hw hc v : Fin N → ℂ) :
    zfOrthProj hw hc v =
      WithLp.ofLp ((zfOrthSubmodule hw hc).starProjection (WithLp.toLp 2 v)) :=
  rfl

private lemma inner_toLp_eq_channelInner (h w : Fin N → ℂ) :
    inner ℂ (WithLp.toLp 2 h) (WithLp.toLp 2 w) = channelInner h w := by
  simp [PiLp.inner_apply, channelInner_apply, mul_comm]

private lemma norm_toLp_sq_eq_vecNormSq (w : Fin N → ℂ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = vecNormSq w := by
  rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]
  simp [Complex.normSq_eq_norm_sq]

private lemma toLp_mem_zfOrthSubmodule_iff (hw hc w : Fin N → ℂ) :
    WithLp.toLp 2 w ∈ zfOrthSubmodule hw hc ↔
      channelInner hw w = 0 ∧ channelInner hc w = 0 := by
  rw [zfOrthSubmodule, Submodule.mem_orthogonal]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← inner_toLp_eq_channelInner]
      exact h _ (Submodule.subset_span (Set.mem_insert _ _))
    · rw [← inner_toLp_eq_channelInner]
      exact h _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · rintro ⟨hhw, hhc⟩ u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rwa [inner_toLp_eq_channelInner]
      · rwa [inner_toLp_eq_channelInner]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- `zfOrthProj hw hc v` lies in $(\mathrm{span}\{\mathbf{h}_w, \mathbf{h}_c\})^\perp$. -/
lemma toLp_zfOrthProj_mem (hw hc v : Fin N → ℂ) :
    WithLp.toLp 2 (zfOrthProj hw hc v) ∈ zfOrthSubmodule hw hc := by
  rw [zfOrthProj_def, WithLp.toLp_ofLp]
  exact Submodule.starProjection_apply_mem _ _

/-- `zfOrthProj hw hc v` is orthogonal to Willie's channel $\mathbf{h}_w$. -/
theorem channelInner_left_zfOrthProj (hw hc v : Fin N → ℂ) :
    channelInner hw (zfOrthProj hw hc v) = 0 :=
  ((toLp_mem_zfOrthSubmodule_iff hw hc (zfOrthProj hw hc v)).mp
    (toLp_zfOrthProj_mem hw hc v)).1

/-- `zfOrthProj hw hc v` is orthogonal to Carol's channel $\mathbf{h}_c$. -/
theorem channelInner_right_zfOrthProj (hw hc v : Fin N → ℂ) :
    channelInner hc (zfOrthProj hw hc v) = 0 :=
  ((toLp_mem_zfOrthSubmodule_iff hw hc (zfOrthProj hw hc v)).mp
    (toLp_zfOrthProj_mem hw hc v)).2

/-- Idempotence of the orthogonal projector $\mathbf{P}_{w,c}^\perp$. -/
@[simp]
theorem zfOrthProj_idem (hw hc v : Fin N → ℂ) :
    zfOrthProj hw hc (zfOrthProj hw hc v) = zfOrthProj hw hc v := by
  have hmem := toLp_zfOrthProj_mem hw hc v
  have hfix :
      (zfOrthSubmodule hw hc).starProjection (WithLp.toLp 2 (zfOrthProj hw hc v)) =
        WithLp.toLp 2 (zfOrthProj hw hc v) :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem (fun _ _ ↦ by simp)
  rw [zfOrthProj_def, hfix]

/-- Symmetry (self-adjointness) of $\mathbf{P}_{w,c}^\perp$ with respect to `channelInner`. -/
theorem channelInner_zfOrthProj_comm (hw hc u v : Fin N → ℂ) :
    channelInner u (zfOrthProj hw hc v) = channelInner (zfOrthProj hw hc u) v := by
  let K := zfOrthSubmodule hw hc
  have hu : WithLp.toLp 2 u - K.starProjection (WithLp.toLp 2 u) ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have hv : WithLp.toLp 2 v - K.starProjection (WithLp.toLp 2 v) ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have h1 : inner ℂ (WithLp.toLp 2 u) (K.starProjection (WithLp.toLp 2 v)) =
      inner ℂ (K.starProjection (WithLp.toLp 2 u)) (K.starProjection (WithLp.toLp 2 v)) := by
    have h0 := (Submodule.mem_orthogonal' _ _).mp hu
      (K.starProjection (WithLp.toLp 2 v)) (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0
  have h2 : inner ℂ (K.starProjection (WithLp.toLp 2 u)) (WithLp.toLp 2 v) =
      inner ℂ (K.starProjection (WithLp.toLp 2 u)) (K.starProjection (WithLp.toLp 2 v)) := by
    have h0 := (Submodule.mem_orthogonal _ _).mp hv
      (K.starProjection (WithLp.toLp 2 u)) (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0
  rw [zfOrthProj_def, zfOrthProj_def, ← inner_toLp_eq_channelInner,
    ← inner_toLp_eq_channelInner, WithLp.toLp_ofLp, WithLp.toLp_ofLp, h1, h2]

/-- If $\mathbf{w}_b$ satisfies the ZF orthogonality constraints $\mathbf{h}_w^H \mathbf{w}_b = 0$
and $\mathbf{h}_c^H \mathbf{w}_b = 0$, then $\mathbf{P}_{w,c}^\perp \mathbf{w}_b = \mathbf{w}_b$
and $\mathbf{h}_b^H \mathbf{w}_b = (\mathbf{P}_{w,c}^\perp \mathbf{h}_b)^H \mathbf{w}_b$. -/
theorem channelInner_eq_channelInner_zfOrthProj
    {hb hc hw wb : Fin N → ℂ}
    (hwb : channelInner hw wb = 0) (hcb : channelInner hc wb = 0) :
    channelInner hb wb = channelInner (zfOrthProj hw hc hb) wb := by
  have hmem : WithLp.toLp 2 wb ∈ zfOrthSubmodule hw hc :=
    (toLp_mem_zfOrthSubmodule_iff hw hc wb).mpr ⟨hwb, hcb⟩
  have hfix : zfOrthProj hw hc wb = wb := by
    have hproj : (zfOrthSubmodule hw hc).starProjection (WithLp.toLp 2 wb) =
        WithLp.toLp 2 wb :=
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem (fun _ _ ↦ by simp)
    rw [zfOrthProj_def, hproj]
  conv_lhs => rw [← hfix]
  exact channelInner_zfOrthProj_comm hw hc hb wb

/-- Self-inner product identity
$\mathbf{h}_b^H (\mathbf{P}_{w,c}^\perp \mathbf{h}_b) =
\|\mathbf{P}_{w,c}^\perp \mathbf{h}_b\|^2$. -/
theorem channelInner_self_zfOrthProj (hb hc hw : Fin N → ℂ) :
    channelInner hb (zfOrthProj hw hc hb) = (vecNormSq (zfOrthProj hw hc hb) : ℂ) := by
  conv_lhs => rw [← zfOrthProj_idem hw hc hb]
  rw [channelInner_zfOrthProj_comm]
  simp [channelInner_apply, vecNormSq_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]

/-- Whenever $\mathbf{h}_b \notin \mathrm{span}\{\mathbf{h}_w, \mathbf{h}_c\}$, the orthogonal
projection $\mathbf{P}_{w,c}^\perp \mathbf{h}_b$ is nonzero (`Robust_covert.tex:676-682`). -/
theorem zfOrthProj_ne_zero_of_not_mem_span {hb hc hw : Fin N → ℂ}
    (hnot : WithLp.toLp 2 hb ∉ Submodule.span ℂ
      ({WithLp.toLp 2 hw, WithLp.toLp 2 hc} : Set (EuclideanSpace ℂ (Fin N)))) :
    zfOrthProj hw hc hb ≠ 0 := by
  intro h0
  have hproj : (zfOrthSubmodule hw hc).starProjection (WithLp.toLp 2 hb) = 0 := by
    have h1 := congrArg (WithLp.toLp 2) h0
    rwa [zfOrthProj_def, WithLp.toLp_ofLp] at h1
  have hmem : WithLp.toLp 2 hb ∈ (zfOrthSubmodule hw hc)ᗮ := by
    have hsub := Submodule.sub_starProjection_mem_orthogonal (K := zfOrthSubmodule hw hc)
      (WithLp.toLp 2 hb)
    rwa [hproj, sub_zero] at hsub
  rw [zfOrthSubmodule, Submodule.orthogonal_orthogonal] at hmem
  exact hnot hmem

/-- Necessity of $N \ge 3$ antennas (`Robust_covert.tex:676-682`): when $N \le 2$ and
$\mathbf{h}_w, \mathbf{h}_c$ are linearly independent, $(\mathrm{span}\{\mathbf{h}_w,
\mathbf{h}_c\})^\perp = \{\mathbf{0}\}$, so no nonzero $\mathbf{w}_b$ can satisfy both
zero-forcing constraints (`Robust_covert.tex:689-690`). -/
theorem zfOrthSubmodule_eq_bot_of_card_le_two {hw hc : Fin N → ℂ} (hN : N ≤ 2)
    (hli : LinearIndependent ℂ ![hw, hc]) :
    zfOrthSubmodule hw hc = ⊥ := by
  have hli_lp : LinearIndependent ℂ ![WithLp.toLp 2 hw, WithLp.toLp 2 hc] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc_sum i
    have hsum : ∑ j : Fin 2, c j • ![hw, hc] j = 0 := by
      ext k
      have hk := congrFun (congrArg WithLp.ofLp hc_sum) k
      simpa [Fin.sum_univ_two] using hk
    exact (Fintype.linearIndependent_iff.mp hli) c hsum i
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
    Submodule.span ℂ (Set.range ![WithLp.toLp 2 hw, WithLp.toLp 2 hc])
  have hrange : Set.range ![WithLp.toLp 2 hw, WithLp.toLp 2 hc] =
      {WithLp.toLp 2 hw, WithLp.toLp 2 hc} := by
    ext x
    simp [or_comm]
  have hS_orth : zfOrthSubmodule hw hc = Sᗮ := by
    dsimp [S]
    rw [zfOrthSubmodule, hrange]
  have hfin_span : Module.finrank ℂ S = 2 := by
    dsimp [S]
    rw [finrank_span_eq_card hli_lp, Fintype.card_fin]
  have hadd := Submodule.finrank_add_finrank_orthogonal S
  have hfin_tot : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := by
    simp
  have hfin_orth : Module.finrank ℂ Sᗮ = 0 := by omega
  rw [hS_orth]
  exact Submodule.finrank_eq_zero.mp hfin_orth

/-- When $N \le 2$ and $\mathbf{h}_w, \mathbf{h}_c$ are linearly independent, any vector
satisfying both zero-forcing constraints (`Robust_covert.tex:689-690`) is zero. -/
theorem eq_zero_of_zf_orth_of_card_le_two {hw hc wb : Fin N → ℂ} (hN : N ≤ 2)
    (hli : LinearIndependent ℂ ![hw, hc])
    (hwb : channelInner hw wb = 0) (hcb : channelInner hc wb = 0) :
    wb = 0 := by
  have hmem : WithLp.toLp 2 wb ∈ zfOrthSubmodule hw hc :=
    (toLp_mem_zfOrthSubmodule_iff hw hc wb).mpr ⟨hwb, hcb⟩
  rw [zfOrthSubmodule_eq_bot_of_card_le_two hN hli, Submodule.mem_bot] at hmem
  exact congrArg WithLp.ofLp hmem

/-- Closed-form optimal zero-forcing beamformer for Bob (repaired form of
`Robust_covert.tex:767-774`): $\mathbf{w}_b^{\mathrm{ZF}}(P_{\mathrm{total}}) =
\sqrt{P_{\mathrm{total}} - P_c}\,\frac{\mathbf{P}_{w,c}^\perp \mathbf{h}_b}{
\|\mathbf{P}_{w,c}^\perp \mathbf{h}_b\|}$. -/
@[expose]
noncomputable def zfOptBeamformer (hb hc hw : Fin N → ℂ) (Pc Ptotal : ℝ) : Fin N → ℂ :=
  let p := zfOrthProj hw hc hb
  ((Real.sqrt (Ptotal - Pc) / Real.sqrt (vecNormSq p) : ℝ) : ℂ) • p

/-- Definitional expansion of `zfOptBeamformer`. -/
lemma zfOptBeamformer_def (hb hc hw : Fin N → ℂ) (Pc Ptotal : ℝ) :
    zfOptBeamformer hb hc hw Pc Ptotal =
      ((Real.sqrt (Ptotal - Pc) / Real.sqrt (vecNormSq (zfOrthProj hw hc hb)) : ℝ) : ℂ) •
        zfOrthProj hw hc hb :=
  rfl

/-- `zfOptBeamformer` satisfies the ZF orthogonality constraints at Willie and Carol. -/
theorem zfOptBeamformer_orth (hb hc hw : Fin N → ℂ) (Pc Ptotal : ℝ) :
    channelInner hw (zfOptBeamformer hb hc hw Pc Ptotal) = 0 ∧
    channelInner hc (zfOptBeamformer hb hc hw Pc Ptotal) = 0 := by
  simp only [zfOptBeamformer_def, channelInner_smul_right, channelInner_left_zfOrthProj,
    channelInner_right_zfOrthProj, mul_zero, and_self]

/-- Transmit power
$\|\mathbf{w}_b^{\mathrm{ZF}}(P_{\mathrm{total}})\|^2 = P_{\mathrm{total}} - P_c$
whenever $P_c \le P_{\mathrm{total}}$ and $\mathbf{P}_{w,c}^\perp \mathbf{h}_b \ne 0$. -/
theorem vecNormSq_zfOptBeamformer
    {hb hc hw : Fin N → ℂ} {Pc Ptotal : ℝ}
    (hpow : Pc ≤ Ptotal) (hproj : zfOrthProj hw hc hb ≠ 0) :
    vecNormSq (zfOptBeamformer hb hc hw Pc Ptotal) = Ptotal - Pc := by
  have hp_pos : 0 < vecNormSq (zfOrthProj hw hc hb) :=
    lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm (mt vecNormSq_eq_zero_iff.mp hproj))
  rw [zfOptBeamformer_def, vecNormSq_smul, Complex.normSq_ofReal, div_mul_div_comm,
    Real.mul_self_sqrt (sub_nonneg.mpr hpow), Real.mul_self_sqrt hp_pos.le,
    div_mul_cancel₀ _ hp_pos.ne']

/-- Feasibility of `zfOptBeamformer` for Bob's ZF subproblem (`Robust_covert.tex:746-752`) when
$P_c \le P_{\mathrm{total}}$ and $\mathbf{P}_{w,c}^\perp \mathbf{h}_b \ne 0$. -/
theorem zfOptBeamformer_bobFeasible
    {hb hc hw : Fin N → ℂ} {Pc Ptotal : ℝ}
    (hpow : Pc ≤ Ptotal) (hproj : zfOrthProj hw hc hb ≠ 0) :
    IsZFBobFeasible hc hw Pc Ptotal (zfOptBeamformer hb hc hw Pc Ptotal) := by
  refine ⟨(zfOptBeamformer_orth hb hc hw Pc Ptotal).1,
    (zfOptBeamformer_orth hb hc hw Pc Ptotal).2, ?_⟩
  rw [vecNormSq_zfOptBeamformer hpow hproj, sub_add_cancel]

/-- Effective Bob channel gain of `zfOptBeamformer`:
$|\mathbf{h}_b^H \mathbf{w}_b^{\mathrm{ZF}}(P_{\mathrm{total}})|^2 =
(P_{\mathrm{total}} - P_c)\,\|\mathbf{P}_{w,c}^\perp \mathbf{h}_b\|^2$. -/
theorem channelGain_zfOptBeamformer
    {hb hc hw : Fin N → ℂ} {Pc Ptotal : ℝ}
    (hpow : Pc ≤ Ptotal) (hproj : zfOrthProj hw hc hb ≠ 0) :
    channelGain hb (zfOptBeamformer hb hc hw Pc Ptotal) =
      (Ptotal - Pc) * vecNormSq (zfOrthProj hw hc hb) := by
  have hp_pos : 0 < vecNormSq (zfOrthProj hw hc hb) :=
    lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm (mt vecNormSq_eq_zero_iff.mp hproj))
  rw [zfOptBeamformer_def, channelGain_def, channelInner_smul_right, map_mul,
    Complex.normSq_ofReal, div_mul_div_comm, Real.mul_self_sqrt (sub_nonneg.mpr hpow),
    Real.mul_self_sqrt hp_pos.le, channelInner_self_zfOrthProj, Complex.normSq_ofReal]
  field_simp [hp_pos.ne']

/-- Global optimality of `zfOptBeamformer` for Bob's ZF subproblem (`Robust_covert.tex:746-752`)
by Cauchy-Schwarz: for every feasible $\mathbf{w}_b$, $|\mathbf{h}_b^H \mathbf{w}_b|^2 \le
|\mathbf{h}_b^H \mathbf{w}_b^{\mathrm{ZF}}(P_{\mathrm{total}})|^2$. -/
theorem channelGain_le_zfOptBeamformer
    {hb hc hw wb : Fin N → ℂ} {Pc Ptotal : ℝ}
    (hproj : zfOrthProj hw hc hb ≠ 0)
    (hwb : IsZFBobFeasible hc hw Pc Ptotal wb) :
    channelGain hb wb ≤ channelGain hb (zfOptBeamformer hb hc hw Pc Ptotal) := by
  obtain ⟨hwb_w, hwb_c, hpow_wb⟩ := hwb
  have hpow : Pc ≤ Ptotal := by linarith [vecNormSq_nonneg wb]
  rw [channelGain_zfOptBeamformer hpow hproj, channelGain_def,
    channelInner_eq_channelInner_zfOrthProj hwb_w hwb_c, ← inner_toLp_eq_channelInner,
    Complex.normSq_eq_norm_sq]
  have hcs : ‖inner ℂ (WithLp.toLp 2 (zfOrthProj hw hc hb)) (WithLp.toLp 2 wb)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (zfOrthProj hw hc hb)‖ ^ 2 * ‖WithLp.toLp 2 wb‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_inner_le_norm _ _)
  rw [norm_toLp_sq_eq_vecNormSq, norm_toLp_sq_eq_vecNormSq] at hcs
  calc ‖inner ℂ (WithLp.toLp 2 (zfOrthProj hw hc hb)) (WithLp.toLp 2 wb)‖ ^ 2
      ≤ vecNormSq (zfOrthProj hw hc hb) * vecNormSq wb := hcs
    _ ≤ vecNormSq (zfOrthProj hw hc hb) * (Ptotal - Pc) :=
      mul_le_mul_of_nonneg_left (by linarith) (vecNormSq_nonneg _)
    _ = (Ptotal - Pc) * vecNormSq (zfOrthProj hw hc hb) := mul_comm _ _

/-- Multiplexing gain of the zero-forcing covert communication system (`Robust_covert.tex:777-784`):
when $\mathbf{P}_{w,c}^\perp \mathbf{h}_b \ne 0$ and $\sigma_b^2 > 0$,
$$\lim_{P_{\mathrm{total}} \to \infty} \frac{R_b}{\log_2 \mathrm{SNR}} = 1,$$
where $\mathrm{SNR} = \|\mathbf{w}_b^{\mathrm{ZF}}(P_{\mathrm{total}})\|^2 / \sigma_b^2$. -/
theorem zf_multiplexing_gain
    (hb hc hw wc1 : Fin N → ℂ) (Pc σbSq : ℝ)
    (hproj : zfOrthProj hw hc hb ≠ 0) (hσ : 0 < σbSq) :
    Tendsto
      (fun Ptotal ↦
        rateBob hb wc1 (zfOptBeamformer hb hc hw Pc Ptotal) σbSq /
          Real.logb 2 (vecNormSq (zfOptBeamformer hb hc hw Pc Ptotal) / σbSq))
      atTop (nhds 1) := by
  let g : ℝ := vecNormSq (zfOrthProj hw hc hb)
  let D : ℝ := channelGain hb wc1 + σbSq
  let c : ℝ := g * σbSq / D
  have hg : 0 < g :=
    lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm (mt vecNormSq_eq_zero_iff.mp hproj))
  have hD : 0 < D := add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1) hσ
  have hc : 0 < c := div_pos (mul_pos hg hσ) hD
  have hsnr : Tendsto (fun Ptotal ↦ (Ptotal - Pc) / σbSq) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hσ
  have hlog_snr : Tendsto (fun Ptotal ↦ Real.logb 2 ((Ptotal - Pc) / σbSq)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hsnr).atTop_div_const (Real.log_pos (by norm_num))
  have hinv_snr : Tendsto (fun Ptotal ↦ ((Ptotal - Pc) / σbSq)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsnr
  have hcorr : Tendsto
      (fun Ptotal ↦ Real.logb 2 (((Ptotal - Pc) / σbSq)⁻¹ + c) /
        Real.logb 2 ((Ptotal - Pc) / σbSq))
      atTop (nhds 0) := by
    have hnum : Tendsto (fun Ptotal ↦ Real.logb 2 (((Ptotal - Pc) / σbSq)⁻¹ + c))
        atTop (nhds (Real.logb 2 c)) := by
      have hcont : ContinuousAt (Real.logb 2) c :=
        (Real.continuousAt_log hc.ne').div_const _
      have hsum : Tendsto (fun Ptotal ↦ ((Ptotal - Pc) / σbSq)⁻¹ + c) atTop (nhds c) := by
        simpa only [zero_add] using hinv_snr.add (tendsto_const_nhds (x := c))
      exact hcont.tendsto.comp hsum
    exact hnum.div_atTop hlog_snr
  have hlim : Tendsto
      (fun Ptotal ↦ 1 + Real.logb 2 (((Ptotal - Pc) / σbSq)⁻¹ + c) /
        Real.logb 2 ((Ptotal - Pc) / σbSq))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hcorr
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (Pc + σbSq)] with Ptotal hP
  symm
  have hpow : Pc ≤ Ptotal := by linarith
  have hsnr_pos : 0 < (Ptotal - Pc) / σbSq := div_pos (by linarith) hσ
  have hsnr_gt_one : 1 < (Ptotal - Pc) / σbSq := (one_lt_div hσ).mpr (by linarith)
  have hlog_ne : Real.logb 2 ((Ptotal - Pc) / σbSq) ≠ 0 :=
    (Real.logb_pos (by norm_num) hsnr_gt_one).ne'
  have harg : 1 + (Ptotal - Pc) * g / D =
      ((Ptotal - Pc) / σbSq) * (((Ptotal - Pc) / σbSq)⁻¹ + c) := by
    dsimp [c]
    field_simp [hσ.ne', hD.ne', (show Ptotal - Pc ≠ 0 by linarith)]
  rw [rateBob_def, vecNormSq_zfOptBeamformer hpow hproj,
    channelGain_zfOptBeamformer hpow hproj]
  change Real.logb 2 (1 + (Ptotal - Pc) * g / D) / Real.logb 2 ((Ptotal - Pc) / σbSq) = _
  rw [harg, Real.logb_mul hsnr_pos.ne' (add_pos (inv_pos.mpr hsnr_pos) hc).ne', add_div,
    div_self hlog_ne]

/-- Intended-domain joint non-vacuity witness on $N = 3$ antennas for the joint, cover,
Bob, SOCP, and multiplexing formulations (`Robust_covert.tex:686-784`). -/
theorem exists_zeroForcing_witness :
    ∃ (hb hc hw wc0 wb wc1 : Fin 3 → ℂ) (τ₁ τ₂ Pc Ptotal σbSq σcSq σwSq : ℝ),
      0 < τ₁ ∧ 0 < τ₂ ∧ 0 < Pc ∧ 0 < Ptotal ∧ 0 < σbSq ∧ 0 < σcSq ∧ 0 < σwSq ∧
      τ₁ = channelGain hc wc0 ∧ τ₂ = channelGain hw wc0 ∧
      zfOrthProj hw hc hb ≠ 0 ∧
      IsZeroForcingFeasible hb hc hw τ₁ τ₂ Ptotal wb wc1 ∧
      IsZFCoverCarrierFeasible hb hc hw τ₁ τ₂ wc1 ∧
      IsZFBobSocpFeasible hb hc hw Pc Ptotal wb ∧
      0 ≤ (channelInner hb wb).re ∧ 0 < rateBob hb wc1 wb σbSq := by
  let hb : Fin 3 → ℂ := Pi.single 0 1
  let hc : Fin 3 → ℂ := Pi.single 1 1
  let hw : Fin 3 → ℂ := Pi.single 2 1
  let wc0 : Fin 3 → ℂ := Pi.single 1 1 + Pi.single 2 1
  let wb : Fin 3 → ℂ := Pi.single 0 1
  let wc1 : Fin 3 → ℂ := Pi.single 1 1 + Pi.single 2 1
  have hnot : WithLp.toLp 2 hb ∉ Submodule.span ℂ
      ({WithLp.toLp 2 hw, WithLp.toLp 2 hc} : Set (EuclideanSpace ℂ (Fin 3))) := by
    intro hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    have hzero := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) hab
    simp [hw, hc, hb] at hzero
  have hproj : zfOrthProj hw hc hb ≠ 0 := zfOrthProj_ne_zero_of_not_mem_span hnot
  have hzf : IsZeroForcingFeasible hb hc hw 1 1 4 wb wc1 := by
    simp [IsZeroForcingFeasible, channelInner_apply, channelGain_def, vecNormSq_def,
      Fin.sum_univ_three, hb, hc, hw, wb, wc1, Pi.single_apply]
    norm_num
  have hcov : IsZFCoverCarrierFeasible hb hc hw 1 1 wc1 := ⟨hzf.2.2.1, hzf.2.2.2.1, hzf.2.2.2.2.1⟩
  have hsocp : IsZFBobSocpFeasible hb hc hw 2 4 wb := by
    refine ⟨?_, hzf.1, hzf.2.1, ?_⟩
    · simp [channelInner_apply, hb, wb, Pi.single_apply]
    · simp [vecNormSq_def, wb, Pi.single_apply]
      norm_num
  refine ⟨hb, hc, hw, wc0, wb, wc1, 1, 1, 2, 4, 1, 1, 1,
    zero_lt_one, zero_lt_one, by norm_num, by norm_num, zero_lt_one, zero_lt_one, zero_lt_one,
    ?_, ?_, hproj, hzf, hcov, hsocp, ?_, ?_⟩
  · simp [channelGain_def, channelInner_apply, hc, wc0, Pi.single_apply]
  · simp [channelGain_def, channelInner_apply, hw, wc0, Pi.single_apply]
  · simp [channelInner_apply, hb, wb, Pi.single_apply]
  · rw [rateBob_def]
    apply Real.logb_pos (by norm_num)
    simp [channelGain_def, channelInner_apply, hb, wc1, wb, Pi.single_apply]

end OrthogonalProjectorAndMultiplexing

section ProjectorErratumCounterexample

/-- Paper's two-column channel matrix $\mathbf{H}_{w,c} = [\mathbf{h}_w, \mathbf{h}_c]$
(Section III-B, `Robust_covert.tex`, line 767). -/
def channelPairMatrix {N : ℕ} (hw hc : Fin N → ℂ) : Matrix (Fin N) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then hw i else hc i

/-- Paper's unnormalized zero-forcing projector expression
$\Pi_{w,c}^{\mathrm{paper}} = \mathbf{I} - \frac{\mathbf{H}_{w,c}\mathbf{H}_{w,c}^H}{
\|\mathbf{H}_{w,c}\|_F^2}$ (`Robust_covert.tex`, line 767). -/
noncomputable def paperRawProj {N : ℕ} (hw hc : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let Hwc := channelPairMatrix hw hc
  1 - (((Hwcᴴ * Hwc).trace.re : ℝ) : ℂ)⁻¹ • (Hwc * Hwcᴴ)

/-- Compiling counterexample for `README.md#formalization-notes`:
on $N = 3$ antennas with orthonormal channels $\mathbf{h}_w = (1, 0, 0)^T$,
$\mathbf{h}_c = (0, 1, 0)^T$, and $\mathbf{h}_b = (1, 1, 1)^T$, the paper's unnormalized
matrix $\Pi_{w,c}^{\mathrm{paper}}$ yields $\Pi_{w,c}^{\mathrm{paper}}\mathbf{h}_b =
(\frac{1}{2}, \frac{1}{2}, 1)^T$, violating both zero-forcing constraints
$\mathbf{h}_w^H \mathbf{w}_b = 0$ and $\mathbf{h}_c^H \mathbf{w}_b = 0$
(`Robust_covert.tex:689-690`), whereas the true orthogonal projector `zfOrthProj` satisfies
both. -/
theorem paper_zf_projector_counterexample :
    let hw : Fin 3 → ℂ := Pi.single 0 1
    let hc : Fin 3 → ℂ := Pi.single 1 1
    let hb : Fin 3 → ℂ := fun _ ↦ 1
    channelInner hw (paperRawProj hw hc *ᵥ hb) ≠ 0 ∧
    channelInner hc (paperRawProj hw hc *ᵥ hb) ≠ 0 ∧
    channelInner hw (zfOrthProj hw hc hb) = 0 ∧
    channelInner hc (zfOrthProj hw hc hb) = 0 := by
  intro hw hc hb
  have htr : ((channelPairMatrix hw hc)ᴴ * channelPairMatrix hw hc).trace.re = 2 := by
    simp [channelPairMatrix, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, hw, hc]
    norm_num
  have hw_inner : channelInner hw (paperRawProj hw hc *ᵥ hb) = (2 : ℂ)⁻¹ := by
    simp only [paperRawProj, htr, channelInner_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    simp [channelPairMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Pi.single_apply, hw, hc, hb]
    norm_num
  have hc_inner : channelInner hc (paperRawProj hw hc *ᵥ hb) = (2 : ℂ)⁻¹ := by
    simp only [paperRawProj, htr, channelInner_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    simp [channelPairMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Pi.single_apply, hw, hc, hb]
    norm_num
  refine ⟨?_, ?_, channelInner_left_zfOrthProj hw hc hb, channelInner_right_zfOrthProj hw hc hb⟩
  · rw [hw_inner]; norm_num
  · rw [hc_inner]; norm_num

/-- Norm-independent counterexample for `README.md#formalization-notes`:
on $N = 3$ antennas with $\mathbf{h}_w = (1, 0, 0)^T$, $\mathbf{h}_c = (0, 2, 0)^T$, and
$\mathbf{h}_b = (1, 1, 1)^T$, **no** scalar normalization $c \in \mathbb{R}$ (covering Frobenius
norm squared, spectral norm squared, or any other positive matrix norm) allows
$(\mathbf{I} - c\,\mathbf{H}_{w,c}\mathbf{H}_{w,c}^H)\mathbf{h}_b$ to satisfy both
zero-forcing constraints (`Robust_covert.tex:689-690`), whereas `zfOrthProj` satisfies both. -/
theorem paper_zf_projector_scalar_norm_counterexample :
    let hw : Fin 3 → ℂ := Pi.single 0 1
    let hc : Fin 3 → ℂ := Pi.single 1 2
    let hb : Fin 3 → ℂ := fun _ ↦ 1
    let Hwc := channelPairMatrix hw hc
    (∀ c : ℝ,
      channelInner hw ((1 - (c : ℂ) • (Hwc * Hwcᴴ)) *ᵥ hb) ≠ 0 ∨
      channelInner hc ((1 - (c : ℂ) • (Hwc * Hwcᴴ)) *ᵥ hb) ≠ 0) ∧
    channelInner hw (zfOrthProj hw hc hb) = 0 ∧
    channelInner hc (zfOrthProj hw hc hb) = 0 := by
  intro hw hc hb Hwc
  refine ⟨fun c ↦ ?_, channelInner_left_zfOrthProj hw hc hb,
    channelInner_right_zfOrthProj hw hc hb⟩
  have hw_inner : channelInner hw ((1 - (c : ℂ) • (Hwc * Hwcᴴ)) *ᵥ hb) = 1 - (c : ℂ) := by
    simp only [channelInner_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    simp [Hwc, channelPairMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Pi.single_apply, hw, hc, hb]
  have hc_inner :
      channelInner hc ((1 - (c : ℂ) • (Hwc * Hwcᴴ)) *ᵥ hb) = 2 - 8 * (c : ℂ) := by
    have hsum : channelInner hc ((1 - (c : ℂ) • (Hwc * Hwcᴴ)) *ᵥ hb) =
        2 * (1 - (c : ℂ) * (2 * 2)) := by
      simp [channelInner_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Hwc, channelPairMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_three, Pi.single_apply,
        hw, hc, hb, map_ofNat]
    rw [hsum]
    ring
  by_cases hc1 : (c : ℂ) = 1
  · right
    rw [hc_inner, hc1]
    norm_num
  · left
    rw [hw_inner]
    exact sub_ne_zero.mpr (Ne.symm hc1)

end ProjectorErratumCounterexample

end Papers.arxiv_2103_16786
