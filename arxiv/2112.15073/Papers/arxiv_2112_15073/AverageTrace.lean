module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Group.AddCircle
public import Papers.arxiv_2112_15073.Defs
public import Papers.arxiv_2112_15073.DiagonalType
public import Papers.arxiv_2112_15073.DiagonalTypeFormula
public import Papers.arxiv_2112_15073.MetricTheta
public import Papers.arxiv_2112_15073.Technical

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Average Trace and Unitary Invariance for Diagonal-Type Operators
Section 8 ("$\mu$-norm and average trace") and Section 2 conjugation invariance of Dmitry
Treschev's paper "$\mu$-norm of an operator", formalized under standard Lean axioms.
## Source correspondence
* Section 8.1: `(\ref{|W|=T(W)})`, Proposition `prop:dimDT>` (`\label{bL}`), Corollary `cor:.<.<.`.
* Section 8.2: Proposition `prop:T(UWU)` (`\label{WU=W=UW}`), and Section 2 conjugation invariance.
## Implementation notes
* Proposition `prop:dimDT>` (`‖W‖_μ² ≥ 𝕋(W)`) holds as stated; in `main.tex:2001–2004`, the
  pointwise bound `limsup_{#I → ∞} ρ_I(L_a) ≥ ρ_J(L_a)` for fixed `J` need not hold, so we apply
  Fatou's lemma along a sequence `I_n` with `#I_n → ∞` realizing `𝕋(W)`.
-/
public section
noncomputable section
namespace Papers.arxiv_2112_15073
open MeasureTheory Set Filter ContinuousLinearMap AddCircle
open scoped ENNReal ComplexInnerProductSpace Topology
local instance instFactTwoPiPosAT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private abbrev T2pi : ℝ := 2 * Real.pi
private abbrev haarT : Measure (AddCircle T2pi) := haarAddCircle (T := T2pi)
private abbrev eLp (l : ℤ) : L2T := fourierLp (T := T2pi) 2 l
private lemma tsum_norm_sq_matElem_row_eq (W : L2T →L[ℂ] L2T) (l : ℤ) :
    ∑' j : ℤ, ‖matElem W l j‖ ^ 2 = ‖adjoint W (eLp l)‖ ^ 2 := by
  rw [norm_sq_eq_tsum_sq_fourierCoeff]
  exact tsum_congr fun j ↦ by rw [← matElem_def, matElem_adjoint, RingHomIsometric.norm_map]
private lemma norm_adjoint_fourierLp_le (W : L2T →L[ℂ] L2T) (l : ℤ) :
    ‖adjoint W (eLp l)‖ ≤ ‖W‖ := ((adjoint W).le_opNorm _).trans_eq (by
  rw [adjoint.norm_map, eLp, ← coe_fourierBasis (T := T2pi),
    (fourierBasis (T := T2pi)).orthonormal.1 l, mul_one])
/-- Finite-interval average trace `𝕋(I, W) = (#I)⁻¹ ∑_{l ∈ I} ∑_{j ∈ ℤ} |W_{l, j}|²`. -/
def avgTraceInterval (W : L2T →L[ℂ] L2T) (I : IntInterval) : ℝ :=
  (I.card : ℝ)⁻¹ * ∑ l ∈ I.toFinset, ∑' j : ℤ, ‖matElem W l j‖ ^ 2
theorem avgTraceInterval_def (W : L2T →L[ℂ] L2T) (I : IntInterval) :
    avgTraceInterval W I = (I.card : ℝ)⁻¹ * ∑ l ∈ I.toFinset, ∑' j : ℤ, ‖matElem W l j‖ ^ 2 := by
  rw [avgTraceInterval]
theorem avgTraceInterval_nonneg (W : L2T →L[ℂ] L2T) (I : IntInterval) : 0 ≤ avgTraceInterval W I :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
theorem avgTraceInterval_le_opNorm_sq (W : L2T →L[ℂ] L2T) (I : IntInterval) :
    avgTraceInterval W I ≤ ‖W‖ ^ 2 := by
  have hs : ∑ l ∈ I.toFinset, ∑' j : ℤ, ‖matElem W l j‖ ^ 2 ≤ (I.card : ℝ) * ‖W‖ ^ 2 :=
    (Finset.sum_le_sum (g := fun _ ↦ ‖W‖ ^ 2) fun l _ ↦ tsum_norm_sq_matElem_row_eq W l ▸
      pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_fourierLp_le W l) 2).trans_eq (by simp)
  have hp : (0 : ℝ) < I.card := Nat.cast_pos.mpr I.card_pos
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hp.le)).trans_eq (by field_simp)
theorem bddAbove_avgTraceInterval (W : L2T →L[ℂ] L2T) :
    IsBoundedUnder (· ≤ ·) IntInterval.atCardTop (avgTraceInterval W) :=
  ⟨‖W‖ ^ 2, eventually_map.2 (Eventually.of_forall (avgTraceInterval_le_opNorm_sq W))⟩
theorem bddBelow_avgTraceInterval (W : L2T →L[ℂ] L2T) :
    IsCoboundedUnder (· ≤ ·) IntInterval.atCardTop (avgTraceInterval W) := ⟨0, fun _ h ↦ by
  obtain ⟨I, hI⟩ := (eventually_map.1 h).exists; exact (avgTraceInterval_nonneg W I).trans hI⟩
/-- Asymptotic average trace `𝕋(W) = limsup_{#I → ∞} 𝕋(I, W)`. -/
def avgTrace (W : L2T →L[ℂ] L2T) : ℝ := Filter.limsup (avgTraceInterval W) IntInterval.atCardTop
theorem avgTrace_def (W : L2T →L[ℂ] L2T) :
    avgTrace W = Filter.limsup (avgTraceInterval W) IntInterval.atCardTop := by rw [avgTrace]
theorem avgTrace_nonneg (W : L2T →L[ℂ] L2T) : 0 ≤ avgTrace W := le_limsup_of_frequently_le
  (Eventually.frequently (Eventually.of_forall (avgTraceInterval_nonneg W)))
  (bddAbove_avgTraceInterval W)
theorem avgTrace_le_opNorm_sq (W : L2T →L[ℂ] L2T) : avgTrace W ≤ ‖W‖ ^ 2 :=
  limsup_le_of_le (bddBelow_avgTraceInterval W)
    (Eventually.of_forall (avgTraceInterval_le_opNorm_sq W))
private lemma integral_norm_sq_symbolCoeff {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (l : ℤ) :
    ∫ a, ‖symbolCoeff W l a‖ ^ 2 ∂haarT = ∑' j : ℤ, ‖matElem W l j‖ ^ 2 := by
  let gC : C(AddCircle T2pi, ℂ) := ⟨symbolCoeff W l, continuous_symbolCoeff hW l⟩
  let gLp : L2T := ContinuousMap.toLp (E := ℂ) 2 haarT ℂ gC
  have hint : ∫ a, ‖symbolCoeff W l a‖ ^ 2 ∂haarT = ‖gLp‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq gLp]; refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := haarT) (𝕜 := ℂ) gC] with a ha
    rw [ha]; rfl
  have hcoeff : ∀ k : ℤ, fourierCoeff gLp k = matElem W l (l - k) := fun k ↦ by
    rw [fourierCoeff_toLp]; let term : ℤ → AddCircle T2pi → ℂ :=
      fun m a ↦ matElem W l (l - m) * (fourier (-k) a * fourier m a)
    have hm : ∀ m : ℤ, AEStronglyMeasurable (term m) haarT := fun m ↦ (continuous_const.mul
      ((fourier (-k)).continuous.mul (fourier m).continuous)).aestronglyMeasurable
    have hne : (∑' m : ℤ, ENNReal.ofReal (diagBound W m)) ≠ ⊤ :=
      ENNReal.ofReal_tsum_of_nonneg (diagBound_nonneg W) ((isDiagonalType_def W).1 hW) ▸
        ENNReal.ofReal_ne_top
    have hfin : (∑' m : ℤ, ∫⁻ a, ‖term m a‖ₑ ∂haarT) ≠ ⊤ := ne_top_of_le_ne_top hne (tsum_le_tsum
      (f := fun m ↦ ∫⁻ a, ‖term m a‖ₑ ∂haarT) (g := fun m ↦ ENNReal.ofReal (diagBound W m))
      fun m ↦ (lintegral_mono (μ := haarT) fun a ↦ by
        have h1 : ‖term m a‖ ≤ diagBound W m := by
          change ‖matElem W l (l - m) * (fourier (-k) a * fourier m a)‖ ≤ diagBound W m
          rw [norm_mul, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe,
            Circle.norm_coe, mul_one, mul_one]
          have h := norm_matElem_le_diagBound W l (l - m); rwa [sub_sub_cancel] at h
        exact ofReal_norm (term m a) ▸ ENNReal.ofReal_le_ofReal h1).trans_eq (by simp))
    have hpt : ∀ a, fourier (-k) a • (⇑gC) a = ∑' m : ℤ, term m a := fun a ↦ by
      change fourier (-k) a * symbolCoeff W l a = _
      rw [symbolCoeff_eq_tsum_diag W l a, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by change _ = matElem W l (l - m) * _; ring
    rw [fourierCoeff, integral_congr_ae (Eventually.of_forall hpt), integral_tsum hm hfin]
    have ht : ∀ m : ℤ, (∫ a, term m a ∂haarT) =
        if m = k then matElem W l (l - k) else 0 := fun m ↦ by
      change ∫ a, matElem W l (l - m) * (fourier (-k) a * fourier m a) ∂haarT = _
      rw [integral_const_mul, show (∫ a, fourier (-k) a * fourier m a ∂haarT) =
        fourierCoeff (⇑(fourier (T := T2pi) m)) k by simp [fourierCoeff, smul_eq_mul],
        fourierCoeff_fourier, Pi.single_apply]; by_cases hmk : m = k <;> simp [hmk, Ne.symm]
    simp_rw [ht]; exact tsum_ite_eq k _
  rw [hint, norm_sq_eq_tsum_sq_fourierCoeff]; simp_rw [hcoeff]
  exact (Equiv.subLeft l).tsum_eq (fun j ↦ ‖matElem W l j‖ ^ 2)
/-- Haar integral identity `∫ a, ρ_I(L_a) ∂haarAddCircle = 𝕋(I, W)` for `W ∈ 𝒟𝒯`. -/
theorem integral_symbolRhoInterval {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (I : IntInterval) :
    ∫ a, symbolRhoInterval W a I ∂haarAddCircle = avgTraceInterval W I := by
  have hl : ∀ l : ℤ, Integrable (fun a : AddCircle T2pi ↦ ‖symbolCoeff W l a‖ ^ 2) haarT :=
    fun l ↦ ((continuous_symbolCoeff hW l).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : ∀ s : Finset ℤ, Integrable (fun a : AddCircle T2pi ↦ ∑ k ∈ s, ‖symbolCoeff W k a‖ ^ 2)
      haarT := fun s ↦ Finset.induction_on s (integrable_zero _ _ _) fun b t hbt iht ↦
        (funext fun _ ↦ Finset.sum_insert hbt :
          (fun a : AddCircle T2pi ↦ ∑ k ∈ insert b t, ‖symbolCoeff W k a‖ ^ 2) = _) ▸ (hl b).add iht
  simp only [symbolRhoInterval_def, rhoInterval_def, avgTraceInterval_def]; rw [integral_const_mul]
  refine congrArg _ (Finset.induction_on I.toFinset (by simp) fun a s has ih ↦ ?_)
  simp only [Finset.sum_insert has]
  rw [integral_add (hl a) (hs s), ih, integral_norm_sq_symbolCoeff hW a]
private lemma symbolRhoInterval_le_dtNorm_sq {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (a : AddCircle T2pi) (I : IntInterval) : symbolRhoInterval W a I ≤ dtNorm W ^ 2 :=
  symbolRhoInterval_def W a I ▸
    rhoInterval_le_of_norm_le (fun l ↦ norm_symbolCoeff_le_dtNorm hW l a) (dtNorm_nonneg W) I
private lemma continuous_symbolRhoInterval {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (I : IntInterval) : Continuous fun a : AddCircle T2pi ↦ symbolRhoInterval W a I := by
  simp only [symbolRhoInterval_def, rhoInterval_def]
  refine continuous_const.mul (Finset.induction_on I.toFinset continuous_const fun l s hls ih ↦ ?_)
  exact (funext fun _ ↦ Finset.sum_insert hls :
    (fun a : AddCircle T2pi ↦ ∑ k ∈ insert l s, ‖symbolCoeff W k a‖ ^ 2) = _) ▸
    ((continuous_symbolCoeff hW l).norm.pow 2).add ih
/-- For any diagonal-type operator `W ∈ 𝒟𝒯`, `𝕋(W) ≤ ‖W‖_μ²`. -/
theorem avgTrace_le_muNormSq {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    avgTrace W ≤ muNormSq (haarAddCircle (T := 2 * Real.pi)) W := by
  have hex : ∀ n : ℕ, ∃ I : IntInterval,
      n ≤ I.card ∧ avgTrace W - 1 / ((n : ℝ) + 1) < avgTraceInterval W I := fun n ↦ by
    have hlt : avgTrace W - 1 / ((n : ℝ) + 1) <
        Filter.limsup (avgTraceInterval W) IntInterval.atCardTop := by
      rw [← avgTrace_def]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact ((frequently_lt_of_lt_limsup (bddBelow_avgTraceInterval W) hlt).and_eventually
      (IntInterval.eventually_atCardTop_iff.2 ⟨n, fun _ h ↦ h⟩)).exists.imp fun _ ⟨h1, h2⟩ ↦
      ⟨h2, h1⟩
  choose I hI_card hI_gt using hex; have hI_top : Tendsto I atTop IntInterval.atCardTop := by
    rw [IntInterval.atCardTop_def, tendsto_comap_iff]; exact tendsto_atTop_mono hI_card tendsto_id
  let f : ℕ → AddCircle T2pi → ℝ := fun n a ↦ symbolRhoInterval W a (I n)
  let F : ℕ → AddCircle T2pi → ℝ≥0∞ := fun n a ↦ ENNReal.ofReal (f n a)
  have hfatou := limsup_lintegral_le (μ := haarT) (fun _ ↦ ENNReal.ofReal (dtNorm W ^ 2))
    (fun n ↦ ENNReal.measurable_ofReal.comp (continuous_symbolRhoInterval hW (I n)).measurable)
    (fun n ↦ Eventually.of_forall fun a ↦
      ENNReal.ofReal_le_ofReal (symbolRhoInterval_le_dtNorm_sq hW a (I n))) (by simp)
  have hpt : ∀ a, Filter.limsup (fun n ↦ F n a) atTop ≤ ENNReal.ofReal (symbolRho W a) := fun a ↦ by
    have hcomp : Filter.limsup (fun n ↦ f n a) atTop ≤ symbolRho W a := by
      rw [symbolRho_def, rho_def, show (fun n ↦ f n a) =
        (fun J : IntInterval ↦ rhoInterval (fun l ↦ symbolCoeff W l a) J) ∘ I from
        funext fun n ↦ symbolRhoInterval_def W a (I n)]
      refine hI_top.limsup_comp_le_limsup ⟨0, fun _ h ↦ ?_⟩
        (rho_bddAbove_of_norm_le fun l ↦ norm_symbolCoeff_le_dtNorm hW l a)
      obtain ⟨J, hJ⟩ := (eventually_map.1 h).exists; exact (rhoInterval_nonneg _ J).trans hJ
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hε : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.2 hδ
    have hev := eventually_lt_of_limsup_lt (lt_of_le_of_lt hcomp (lt_add_of_pos_right _ hε))
      ⟨dtNorm W ^ 2, eventually_map.2 (Eventually.of_forall fun n ↦
        symbolRhoInterval_le_dtNorm_sq hW a (I n))⟩
    have hlim := Filter.limsup_le_of_le (by isBoundedDefault)
      (hev.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn.le)
    rwa [ENNReal.ofReal_add (symbolRho_nonneg hW a) hε.le, ENNReal.ofReal_coe_nnreal] at hlim
  have hlhs : ENNReal.ofReal (avgTrace W) ≤ Filter.limsup (fun n ↦ ∫⁻ a, F n a ∂haarT) atTop := by
    have hsub : Tendsto (fun n : ℕ ↦ avgTrace W - 1 / ((n : ℝ) + 1)) atTop (𝓝 (avgTrace W)) := by
      simpa using (tendsto_const_nhds (x := avgTrace W)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub).limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    have hint : Integrable (f n) haarT :=
      (continuous_symbolRhoInterval hW (I n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun a ↦ by
      dsimp [f]; rw [symbolRhoInterval_def]; exact rhoInterval_nonneg _ (I n))]
    dsimp [f]; rw [integral_symbolRhoInterval hW (I n)]; exact ENNReal.ofReal_le_ofReal (hI_gt n).le
  have hint_rho : Integrable (symbolRho W) haarT :=
    (continuous_symbolRho hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrhs := (lintegral_mono hpt).trans_eq (ofReal_integral_eq_lintegral_ofReal hint_rho
    (Eventually.of_forall (symbolRho_nonneg hW))).symm; rw [muNormSq_of_isDiagonalType hW]
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (symbolRho_nonneg hW))).1
    (hlhs.trans (hfatou.trans hrhs))
/-- For any diagonal-type operator `W ∈ 𝒟𝒯`, `𝕋(W) ≤ ‖W‖_μ² ≤ ∫ a, θ(a) ∂haarAddCircle`. -/
theorem avgTrace_le_muNormSq_le_integral_thetaFn {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    avgTrace W ≤ muNormSq (haarAddCircle (T := 2 * Real.pi)) W ∧
      muNormSq (haarAddCircle (T := 2 * Real.pi)) W ≤
        ∫ a, thetaFn (haarAddCircle (T := 2 * Real.pi)) W a ∂haarAddCircle :=
  ⟨avgTrace_le_muNormSq hW, muNormSq_le_integral_thetaFn _ W⟩
/-- Right multiplication by a unitary operator `U` preserves `𝕋`: `𝕋(W ∘L U) = 𝕋(W)`. -/
theorem avgTrace_comp_unitary (W U : L2T →L[ℂ] L2T)
    (hU_adj' : U ∘L adjoint U = ContinuousLinearMap.id ℂ L2T) : avgTrace (W ∘L U) = avgTrace W := by
  have hrow : ∀ l : ℤ, ∑' j : ℤ, ‖matElem (W ∘L U) l j‖ ^ 2 = ∑' j : ℤ, ‖matElem W l j‖ ^ 2 :=
    fun l ↦ by
      rw [tsum_norm_sq_matElem_row_eq, tsum_norm_sq_matElem_row_eq, adjoint_comp, comp_apply]
      set v : L2T := adjoint W (eLp l); have hi : ⟪adjoint U v, adjoint U v⟫ = ⟪v, v⟫ := by
        rw [adjoint_inner_left, ← comp_apply, hU_adj', id_apply]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi; exact_mod_cast hi
  rw [avgTrace_def, avgTrace_def]; congr 1; ext I; simp only [avgTraceInterval_def]
  exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ hrow l)
private lemma summable_indicator_of_nonneg {α : Type*} {f : α → ℝ} (hf : Summable f)
    (hf0 : ∀ x, 0 ≤ f x) (S : Set α) : Summable (S.indicator f) :=
  .of_nonneg_of_le (fun _ ↦ indicator_nonneg (fun _ _ ↦ hf0 _) _)
    (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hf0 x]) hf
private lemma summable_snd_fiber {g : ℤ × ℤ → ℝ} (hg : Summable g) (hg0 : ∀ p, 0 ≤ g p) (n : ℤ) :
    Summable fun m : ℤ ↦ g (m, n) :=
  ((summable_prod_of_nonneg fun q ↦ hg0 ((Equiv.prodComm ℤ ℤ) q)).1
    ((Equiv.prodComm ℤ ℤ).summable_iff.2 hg)).1 n
private lemma norm_matElem_prod_le (U : L2T →L[ℂ] L2T) (l m n : ℤ) :
    ‖matElem U l m * starRingEnd ℂ (matElem U l n)‖ ≤
      diagBound U (l - m) * diagBound U (l - n) := by
  rw [norm_mul, RingHomIsometric.norm_map]; exact mul_le_mul (norm_matElem_le_diagBound U l m)
    (norm_matElem_le_diagBound U l n) (norm_nonneg _) (diagBound_nonneg U _)
private lemma summable_and_tsum_shift_mul {a b : ℤ → ℝ} (ha0 : ∀ s, 0 ≤ a s) (hb0 : ∀ s, 0 ≤ b s)
    (ha : Summable a) (hb : Summable b) : (∀ s : ℤ, Summable fun j : ℤ ↦ a (s + j) * b j) ∧
      Summable (fun s : ℤ ↦ ∑' j : ℤ, a (s + j) * b j) ∧
      (∑' s : ℤ, ∑' j : ℤ, a (s + j) * b j) = (∑' s : ℤ, a s) * (∑' s : ℤ, b s) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (p.1 + p.2, p.2), fun q ↦ (q.1 - q.2, q.2),
    fun p ↦ by ext <;> simp, fun q ↦ by ext <;> simp⟩
  have hprod := Summable.mul_of_nonneg ha hb ha0 hb0
  have hsh : Summable fun p : ℤ × ℤ ↦ a (p.1 + p.2) * b p.2 := e.summable_iff.2 hprod
  have hp := (summable_prod_of_nonneg fun _ ↦ mul_nonneg (ha0 _) (hb0 _)).1 hsh
  exact ⟨hp.1, hp.2, ((hsh.tsum_prod' hp.1).symm.trans
    (e.tsum_eq fun q : ℤ × ℤ ↦ a q.1 * b q.2)).trans (ha.tsum_mul_tsum hb hprod).symm⟩
private def diagAutoCorr (c : ℤ → ℝ) (s : ℤ) : ℝ := ∑' j : ℤ, c (s + j) * c j
private lemma diagAutoCorr_nonneg {c : ℤ → ℝ} (hc0 : ∀ s, 0 ≤ c s) (s : ℤ) : 0 ≤ diagAutoCorr c s :=
  tsum_nonneg fun _ ↦ mul_nonneg (hc0 _) (hc0 _)
private lemma diagAutoCorr_le {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (s : ℤ) :
    diagAutoCorr (diagBound W) s ≤ dtNorm W ^ 2 := by
  have hp := summable_and_tsum_shift_mul (diagBound_nonneg W) (diagBound_nonneg W)
    ((isDiagonalType_def W).1 hW) ((isDiagonalType_def W).1 hW)
  exact (hp.2.1.le_tsum s fun _ _ ↦ diagAutoCorr_nonneg (diagBound_nonneg W) _).trans_eq
    (by rw [hp.2.2, dtNorm_def, sq])
private def diagConv (d ctilde : ℤ → ℝ) (s : ℤ) : ℝ := ∑' r : ℤ, d r * ctilde (s - r)
private lemma diagConv_le {W U : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (hU : IsDiagonalType U)
    (s : ℤ) : diagConv (diagBound U) (diagAutoCorr (diagBound W)) s ≤ dtNorm U * dtNorm W ^ 2 := by
  have hct := summable_and_tsum_shift_mul (diagBound_nonneg W) (diagBound_nonneg W)
    ((isDiagonalType_def W).1 hW) ((isDiagonalType_def W).1 hW)
  have hp := summable_and_tsum_shift_mul (diagAutoCorr_nonneg (diagBound_nonneg W))
    (fun r ↦ diagBound_nonneg U (-r)) hct.2.1
    ((Equiv.neg ℤ).summable_iff.2 ((isDiagonalType_def U).1 hU))
  rw [show diagConv (diagBound U) (diagAutoCorr (diagBound W)) s =
      ∑' r : ℤ, diagAutoCorr (diagBound W) (s + r) * diagBound U (-r) from
    ((Equiv.neg ℤ).tsum_eq fun r ↦ diagBound U r * diagAutoCorr (diagBound W) (s - r)).symm.trans
      (tsum_congr fun r ↦ by simp [sub_neg_eq_add, mul_comm])]
  refine (hp.2.1.le_tsum s fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (diagAutoCorr_nonneg (diagBound_nonneg W) _) (diagBound_nonneg U _)).trans_eq ?_
  rw [hp.2.2, show (∑' r : ℤ, diagBound U (-r)) = ∑' r : ℤ, diagBound U r from
    (Equiv.neg ℤ).tsum_eq (diagBound U), show (∑' t : ℤ, diagAutoCorr (diagBound W) t) =
      (∑' t : ℤ, diagBound W t) * ∑' t : ℤ, diagBound W t from hct.2.2,
    sq, dtNorm_def, dtNorm_def, mul_comm]
private lemma tsum_diag_mul_diagAutoCorr {d ctilde : ℤ → ℝ} (l n : ℤ) :
    ∑' m : ℤ, d (l - m) * ctilde (m - n) = diagConv d ctilde (l - n) :=
  ((Equiv.subLeft l).tsum_eq (fun m ↦ d (l - m) * ctilde (m - n))).symm.trans
    (tsum_congr fun r ↦ by
      simp only [Equiv.subLeft_apply, show l - (l - r) = r by ring,
        show l - r - n = l - n - r by ring])
private lemma norm_inner_adjoint_row_le {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (m n : ℤ) :
    ‖⟪adjoint W (eLp m), adjoint W (eLp n)⟫‖ ≤ diagAutoCorr (diagBound W) (m - n) := by
  have hsh := (summable_and_tsum_shift_mul (diagBound_nonneg W) (diagBound_nonneg W)
    ((isDiagonalType_def W).1 hW) ((isDiagonalType_def W).1 hW)).1 (m - n)
  have hmaj : Summable fun j : ℤ ↦ diagBound W (m - j) * diagBound W (n - j) :=
    ((Equiv.subLeft n).summable_iff.2 hsh).congr fun j ↦ by
      simp [Equiv.subLeft_apply, show m - n + (n - j) = m - j by ring]
  have ht : ∀ j : ℤ, ‖matElem W m j * starRingEnd ℂ (matElem W n j)‖ ≤
      diagBound W (m - j) * diagBound W (n - j) := fun j ↦ by
    rw [norm_mul, RingHomIsometric.norm_map]; exact mul_le_mul (norm_matElem_le_diagBound W m j)
      (norm_matElem_le_diagBound W n j) (norm_nonneg _) (diagBound_nonneg W _)
  have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ht hmaj
  rw [inner_eq_tsum_fourierCoeff, show (∑' j : ℤ,
      starRingEnd ℂ (fourierCoeff (adjoint W (eLp m)) j) * fourierCoeff (adjoint W (eLp n)) j) =
      ∑' j : ℤ, matElem W m j * starRingEnd ℂ (matElem W n j) from
    tsum_congr fun j ↦ by simp [eLp, ← matElem_def, matElem_adjoint]]
  exact (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum ht hmaj).trans_eq
    (((Equiv.subLeft n).tsum_eq (fun j ↦ diagBound W (m - j) * diagBound W (n - j))).symm.trans
      (tsum_congr fun k ↦ by simp [Equiv.subLeft_apply, show m - (n - k) = m - n + k by ring])))
private lemma summable_prod_matElemU_inner {W U : L2T →L[ℂ] L2T} (hU : IsDiagonalType U) (l : ℤ) :
    Summable fun p : ℤ × ℤ ↦ matElem U l p.1 * starRingEnd ℂ (matElem U l p.2) *
      ⟪adjoint W (eLp p.1), adjoint W (eLp p.2)⟫ := by
  have hd_sh := (Equiv.subLeft l).summable_iff.2 ((isDiagonalType_def U).1 hU)
  refine .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((Summable.mul_of_nonneg hd_sh hd_sh (fun _ ↦ diagBound_nonneg U _)
      (fun _ ↦ diagBound_nonneg U _)).mul_right (‖W‖ ^ 2)))
  rw [norm_mul]; exact mul_le_mul (norm_matElem_prod_le U l p.1 p.2)
    ((norm_inner_le_norm _ _).trans ((mul_le_mul (norm_adjoint_fourierLp_le W p.1)
      (norm_adjoint_fourierLp_le W p.2) (norm_nonneg _) (norm_nonneg W)).trans_eq (sq _).symm))
    (norm_nonneg _) (mul_nonneg (diagBound_nonneg U _) (diagBound_nonneg U _))
private lemma tsum_norm_sq_matElem_comp_row {W U : L2T →L[ℂ] L2T} (hU : IsDiagonalType U) (l : ℤ) :
    ((∑' j : ℤ, ‖matElem (U ∘L W) l j‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℤ × ℤ,
      matElem U l p.1 * starRingEnd ℂ (matElem U l p.2) *
        ⟪adjoint W (eLp p.1), adjoint W (eLp p.2)⟫ := by
  let ul := adjoint U (eLp l); let y := adjoint W ul; let v : ℤ → L2T := fun m ↦ adjoint W (eLp m)
  have hlhs : ((∑' j : ℤ, ‖matElem (U ∘L W) l j‖ ^ 2 : ℝ) : ℂ) = ⟪y, y⟫ := by
    rw [tsum_norm_sq_matElem_row_eq, adjoint_comp, comp_apply, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow]; rfl
  have hy : HasSum (fun m : ℤ ↦ starRingEnd ℂ (matElem U l m) • v m) y :=
    ((adjoint W).hasSum (hasSum_fourier_series_L2 (T := T2pi) ul)).congr_fun fun m ↦ by
      rw [map_smul]; congr 1; dsimp [ul]; rw [← matElem_def, matElem_adjoint]
  have hout : HasSum (fun m : ℤ ↦ ⟪starRingEnd ℂ (matElem U l m) • v m, y⟫) ⟪y, y⟫ := by
    have h2 := (continuous_star.tendsto (innerSL ℂ y y)).comp ((innerSL ℂ y).hasSum hy)
    rw [innerSL_apply_apply, Complex.star_def, inner_conj_symm] at h2
    exact h2.congr fun s ↦ by simp [map_sum, inner_conj_symm, inner_smul_left]
  have hin : ∀ m : ℤ,
      HasSum (fun n : ℤ ↦ matElem U l m * starRingEnd ℂ (matElem U l n) * ⟪v m, v n⟫)
        ⟪starRingEnd ℂ (matElem U l m) • v m, y⟫ := fun m ↦
    ((innerSL ℂ (starRingEnd ℂ (matElem U l m) • v m)).hasSum hy).congr_fun fun n ↦ by
      simp only [innerSL_apply_apply, inner_smul_left, inner_smul_right,
        starRingEnd_self_apply]; ring
  rw [hlhs, ← hout.tsum_eq]; simp_rw [fun m ↦ (hin m).tsum_eq.symm]
  exact ((summable_prod_matElemU_inner (W := W) hU l).tsum_prod).symm
private def unitGramErr (U : L2T →L[ℂ] L2T) (I : IntInterval) (m n : ℤ) : ℝ :=
  ‖(I.card : ℝ)⁻¹ * ∑ l ∈ I.toFinset,
    (matElem U l m * starRingEnd ℂ (matElem U l n) - if m = l ∧ n = l then (1 : ℂ) else 0)‖
private lemma summable_pair_diag_eq {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (l : ℤ) (a : α) : Summable fun p : ℤ × ℤ ↦ if p.1 = l ∧ p.2 = l then a else 0 :=
  summable_of_ne_finset_zero (s := {(l, l)}) fun p hp ↦ by
    have hne : p ≠ (l, l) := by simpa using hp
    simp [show ¬ (p.1 = l ∧ p.2 = l) from fun h ↦ hne (Prod.ext h.1 h.2)]
private lemma summable_unitGramErr_mul_diagAutoCorr {W U : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (hU : IsDiagonalType U) (I : IntInterval) :
    Summable fun p : ℤ × ℤ ↦ unitGramErr U I p.1 p.2 * diagAutoCorr (diagBound W) (p.1 - p.2) := by
  have hd0 := diagBound_nonneg U; have hct0 := diagAutoCorr_nonneg (diagBound_nonneg W)
  have hmaj_l : ∀ l : ℤ, Summable fun p : ℤ × ℤ ↦
      (diagBound U (l - p.1) * diagBound U (l - p.2) + if p.1 = l ∧ p.2 = l then (1 : ℝ) else 0) *
        diagAutoCorr (diagBound W) (p.1 - p.2) := fun l ↦ by
    have hd_sh := (Equiv.subLeft l).summable_iff.2 ((isDiagonalType_def U).1 hU)
    exact ((Summable.of_nonneg_of_le
      (fun p : ℤ × ℤ ↦ mul_nonneg (mul_nonneg (hd0 (l - p.1)) (hd0 (l - p.2))) (hct0 (p.1 - p.2)))
      (fun p ↦ mul_le_mul_of_nonneg_left (diagAutoCorr_le hW (p.1 - p.2))
        (mul_nonneg (hd0 _) (hd0 _)))
      ((Summable.mul_of_nonneg hd_sh hd_sh (fun _ ↦ hd0 _) (fun _ ↦ hd0 _)).mul_right
        (dtNorm W ^ 2))).add
      (summable_pair_diag_eq l (diagAutoCorr (diagBound W) 0))).congr fun p ↦ by
        by_cases hpl : p.1 = l ∧ p.2 = l <;> simp [hpl, add_mul]
  refine .of_nonneg_of_le
    (fun p ↦ show 0 ≤ unitGramErr U I p.1 p.2 * diagAutoCorr (diagBound W) (p.1 - p.2) from
      mul_nonneg (norm_nonneg _) (hct0 (p.1 - p.2)))
    (fun p ↦ ?_) ((summable_sum (s := I.toFinset) fun l _ ↦ hmaj_l l).mul_left (I.card : ℝ)⁻¹)
  rw [unitGramErr, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((norm_sum_le I.toFinset _).trans (Finset.sum_le_sum fun l _ ↦ (norm_sub_le _ _).trans
      (add_le_add (norm_matElem_prod_le U l p.1 p.2)
        (by by_cases hpl : p.1 = l ∧ p.2 = l <;> simp [hpl])))) (hct0 _))
    (inv_nonneg.2 (Nat.cast_nonneg _))
private lemma abs_avgTraceInterval_comp_sub_le {W U : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (hU : IsDiagonalType U) (I : IntInterval) :
    |avgTraceInterval (U ∘L W) I - avgTraceInterval W I| ≤
      ∑' p : ℤ × ℤ, unitGramErr U I p.1 p.2 * diagAutoCorr (diagBound W) (p.1 - p.2) := by
  let v : ℤ → L2T := fun m ↦ adjoint W (eLp m); let cU : ℤ → ℤ × ℤ → ℂ := fun l p ↦
    matElem U l p.1 * starRingEnd ℂ (matElem U l p.2) - if p.1 = l ∧ p.2 = l then 1 else 0
  have hc : ∀ l p, matElem U l p.1 * starRingEnd ℂ (matElem U l p.2) * ⟪v p.1, v p.2⟫ -
      (if p.1 = l ∧ p.2 = l then ⟪v l, v l⟫ else 0) = cU l p * ⟪v p.1, v p.2⟫ := fun l p ↦ by
    rcases eq_or_ne p (l, l) with rfl | hne
    · simp [cU, v, sub_mul]
    · simp [cU, v, show ¬ (p.1 = l ∧ p.2 = l) from fun h ↦ hne (Prod.ext h.1 h.2)]
  have hs : ∀ l : ℤ, Summable fun p : ℤ × ℤ ↦ cU l p * ⟪v p.1, v p.2⟫ := fun l ↦
    ((summable_prod_matElemU_inner (W := W) hU l).sub
      (summable_pair_diag_eq l ⟪v l, v l⟫)).congr (hc l)
  have ht_l : ∀ l : ℤ, ((∑' j : ℤ, ‖matElem (U ∘L W) l j‖ ^ 2 -
      ∑' j : ℤ, ‖matElem W l j‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℤ × ℤ, cU l p * ⟪v p.1, v p.2⟫ := fun l ↦ by
    have h1 : ((∑' j : ℤ, ‖matElem W l j‖ ^ 2 : ℝ) : ℂ) = ⟪v l, v l⟫ := by
      rw [tsum_norm_sq_matElem_row_eq, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; dsimp [v]
    have hsg : (∑' p : ℤ × ℤ, if p.1 = l ∧ p.2 = l then ⟪v l, v l⟫ else 0) = ⟪v l, v l⟫ :=
      (tsum_eq_single (l, l) fun p hp ↦ by
        simp [show ¬ (p.1 = l ∧ p.2 = l) from fun h ↦ hp (Prod.ext h.1 h.2)]).trans (by simp)
    rw [Complex.ofReal_sub, tsum_norm_sq_matElem_comp_row hU l, h1, ← hsg,
      ← (summable_prod_matElemU_inner (W := W) hU l).tsum_sub (summable_pair_diag_eq l ⟪v l, v l⟫)]
    exact tsum_congr (hc l)
  have hdiff : ((avgTraceInterval (U ∘L W) I - avgTraceInterval W I : ℝ) : ℂ) =
      ∑' p : ℤ × ℤ, ((I.card : ℝ)⁻¹ * ∑ l ∈ I.toFinset, cU l p) * ⟪v p.1, v p.2⟫ := by
    simp only [avgTraceInterval_def]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [ht_l]; rw [← (Summable.tsum_finsetSum fun l _ ↦ hs l), ← tsum_mul_left]
    exact tsum_congr fun p ↦ by rw [← Finset.sum_mul, mul_assoc]
  have hgs := summable_unitGramErr_mul_diagAutoCorr hW hU I
  have htle : ∀ p : ℤ × ℤ, ‖((I.card : ℝ)⁻¹ * ∑ l ∈ I.toFinset, cU l p) * ⟪v p.1, v p.2⟫‖ ≤
      unitGramErr U I p.1 p.2 * diagAutoCorr (diagBound W) (p.1 - p.2) := fun p ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_inner_adjoint_row_le hW p.1 p.2) (norm_nonneg _)
  have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htle hgs
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum htle hgs)
private def inPlus (I : IntInterval) (M : ℕ) (n : ℤ) : Prop :=
  I.lo - (M : ℤ) ≤ n ∧ n ≤ I.hi + (M : ℤ)
private def inMinus (I : IntInterval) (M : ℕ) (n : ℤ) : Prop :=
  I.lo + (M : ℤ) ≤ n ∧ n ≤ I.hi - (M : ℤ)
private def tailSet (M : ℕ) : Set ℤ := {s : ℤ | (M : ℤ) < |s|}
private lemma tsum_prod_indicator_snd_le {g : ℤ × ℤ → ℝ} (hg : Summable g) (hg0 : ∀ p, 0 ≤ g p)
    (P : ℤ → Prop) (b : ℤ → ℝ) (hb0 : ∀ n, 0 ≤ b n)
    (hrow : ∀ n, P n → (∑' m : ℤ, g (m, n)) ≤ b n) (hb : Summable b) :
    (∑' p : ℤ × ℤ, {p : ℤ × ℤ | P p.2}.indicator g p) ≤ ∑' n : ℤ, b n := by
  let sw : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodComm ℤ ℤ; let S : Set (ℤ × ℤ) := {p | P p.2}
  have hsw := sw.summable_iff.2 (summable_indicator_of_nonneg hg hg0 S)
  have hp := (summable_prod_of_nonneg fun q ↦ indicator_nonneg (fun _ _ ↦ hg0 _) (sw q)).1 hsw
  rw [(sw.tsum_eq fun p ↦ S.indicator g p).symm.trans (hsw.tsum_prod' hp.1)]
  refine hp.2.tsum_le_tsum (fun n ↦ ?_) hb; by_cases hn : P n
  · have hmem : ∀ m : ℤ, (m, n) ∈ S := fun _ ↦ hn; simpa [sw, hmem] using hrow n hn
  · have hnot : ∀ m : ℤ, (m, n) ∉ S := fun _ h ↦ hn h; simpa [sw, hnot] using hb0 n
private lemma summable_compl_diagBound_prod {W U : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (hU : IsDiagonalType U) (S : Set ℤ) (n : ℤ) :
    Summable fun q : ℤ × ℤ ↦ S.indicator (fun l ↦ diagBound U (l - n) *
      (diagBound U (l - q.1) * diagAutoCorr (diagBound W) (q.1 - n))) q.2 := by
  have hd_sum := (isDiagonalType_def U).1 hU; have hd0 := diagBound_nonneg U
  have hct0 := diagAutoCorr_nonneg (diagBound_nonneg W)
  have hct := summable_and_tsum_shift_mul (diagBound_nonneg W) (diagBound_nonneg W)
    ((isDiagonalType_def W).1 hW) ((isDiagonalType_def W).1 hW)
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun r ↦ (r.2 + n, r.1 + n), fun q ↦ (q.2 - n, q.1 - n),
    fun r ↦ by ext <;> simp, fun q ↦ by ext <;> simp⟩
  refine e.summable_iff.1 (.of_nonneg_of_le
    (fun _ ↦ indicator_nonneg (fun _ _ ↦ mul_nonneg (hd0 _) (mul_nonneg (hd0 _) (hct0 _))) _)
    (fun r : ℤ × ℤ ↦ ?_) (.mul_of_nonneg hd_sum (hct.2.1.mul_left (dtNorm U)) hd0
      (fun _ ↦ mul_nonneg (dtNorm_nonneg U) (hct0 _))))
  dsimp [Function.comp_def, e]; by_cases hr : r.1 + n ∈ S
  · rw [indicator_of_mem hr]; simp only [add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((hd_sum.le_tsum (r.1 + n - (r.2 + n)) fun _ _ ↦ hd0 _).trans_eq (dtNorm_def U).symm)
      (hct0 _)) (hd0 _)
  · rw [indicator_of_notMem hr]; exact mul_nonneg (hd0 _) (mul_nonneg (dtNorm_nonneg U) (hct0 _))
private lemma tsum_compl_diagBound_prod_eq {W U : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (hU : IsDiagonalType U) (S : Set ℤ) (n : ℤ) :
    (∑' m : ℤ, ∑' l : ℤ, S.indicator (fun l ↦ diagBound U (l - n) *
      (diagBound U (l - m) * diagAutoCorr (diagBound W) (m - n))) l) =
      ∑' l : ℤ, S.indicator (fun l ↦ diagBound U (l - n) *
        diagConv (diagBound U) (diagAutoCorr (diagBound W)) (l - n)) l := by
  have hd0 := diagBound_nonneg U; have hct0 := diagAutoCorr_nonneg (diagBound_nonneg W)
  have h2d := summable_compl_diagBound_prod hW hU S n
  have hp2 := (summable_prod_of_nonneg fun q ↦ indicator_nonneg
    (fun _ _ ↦ mul_nonneg (hd0 _) (mul_nonneg (hd0 _) (hct0 _))) q.2).1 h2d
  have hsw := (Equiv.prodComm ℤ ℤ).summable_iff.2 h2d
  have hp1 := (summable_prod_of_nonneg fun q ↦ indicator_nonneg
    (fun _ _ ↦ mul_nonneg (hd0 _) (mul_nonneg (hd0 _) (hct0 _))) q.1).1 hsw
  exact (((h2d.tsum_prod' hp2.1).symm.trans
    ((Equiv.prodComm ℤ ℤ).tsum_eq fun p : ℤ × ℤ ↦ S.indicator (fun l ↦ diagBound U (l - n) *
      (diagBound U (l - p.1) * diagAutoCorr (diagBound W) (p.1 - n))) p.2).symm).trans
    (hsw.tsum_prod' hp1.1)).trans (tsum_congr fun l ↦ by
      by_cases hl : l ∈ S <;> simp [hl, tsum_mul_left, tsum_diag_mul_diagAutoCorr])
private lemma tsum_unitGramErr_row_le {W U : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (hU : IsDiagonalType U) (I : IntInterval) (n : ℤ) :
    (∑' m : ℤ, unitGramErr U I m n * diagAutoCorr (diagBound W) (m - n)) ≤
      (I.card : ℝ)⁻¹ * ∑ l ∈ I.toFinset,
        (diagBound U (l - n) * diagConv (diagBound U) (diagAutoCorr (diagBound W)) (l - n) +
          if n = l then diagAutoCorr (diagBound W) 0 else 0) := by
  have hd0 := diagBound_nonneg U; have hct0 := diagAutoCorr_nonneg (diagBound_nonneg W)
  have hinv0 : (0 : ℝ) ≤ (I.card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hs1 : ∀ l : ℤ, Summable fun m : ℤ ↦
      diagBound U (l - n) * (diagBound U (l - m) * diagAutoCorr (diagBound W) (m - n)) := fun l ↦
    (summable_snd_fiber (summable_compl_diagBound_prod hW hU ({l} : Set ℤ) n)
      (fun q ↦ indicator_nonneg (fun _ _ ↦ mul_nonneg (hd0 _) (mul_nonneg (hd0 _) (hct0 _))) q.2)
      l).congr fun m ↦ by simp
  have hs2 : ∀ l : ℤ, Summable fun m : ℤ ↦
      if m = l ∧ n = l then diagAutoCorr (diagBound W) 0 else 0 := fun l ↦
    summable_of_ne_finset_zero (s := {l}) fun m hm ↦ by simp [show m ≠ l by simpa using hm]
  have hg_n := summable_snd_fiber (summable_unitGramErr_mul_diagAutoCorr hW hU I)
    (fun _ ↦ mul_nonneg (norm_nonneg _) (hct0 _)) n
  refine (hg_n.tsum_le_tsum
    (f := fun m : ℤ ↦ unitGramErr U I m n * diagAutoCorr (diagBound W) (m - n))
    (g := fun m : ℤ ↦ (I.card : ℝ)⁻¹ * ∑ l ∈ I.toFinset,
      (diagBound U (l - n) * (diagBound U (l - m) * diagAutoCorr (diagBound W) (m - n)) +
        if m = l ∧ n = l then diagAutoCorr (diagBound W) 0 else 0)) (fun m ↦ ?_)
    ((summable_sum (s := I.toFinset) fun l _ ↦ (hs1 l).add (hs2 l)).mul_left _)).trans_eq ?_
  · rw [unitGramErr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (norm_sum_le I.toFinset _)
      (hct0 _)).trans ?_) hinv0
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun l _ ↦ ((mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (norm_matElem_prod_le U l m n)
        (show ‖if m = l ∧ n = l then (1 : ℂ) else 0‖ ≤ if m = l ∧ n = l then (1 : ℝ) else 0 by
          by_cases hml : m = l ∧ n = l <;> simp [hml]))) (hct0 _))).trans_eq ?_
    by_cases hml : m = l ∧ n = l <;> simp [hml, add_mul, mul_assoc, mul_left_comm]
  · rw [tsum_mul_left, Summable.tsum_finsetSum fun l _ ↦ (hs1 l).add (hs2 l)]
    refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [(hs1 l).tsum_add (hs2 l), tsum_mul_left, tsum_diag_mul_diagAutoCorr]
    congr 1; by_cases hnl : n = l <;> simp [hnl]
private lemma unitGramErr_le_of_inMinus {U : L2T →L[ℂ] L2T} (hU : IsDiagonalType U)
    (hU_adj : adjoint U ∘L U = ContinuousLinearMap.id ℂ L2T)
    (I : IntInterval) (M : ℕ) {m n : ℤ} (hn : inMinus I M n) :
    unitGramErr U I m n ≤ (I.card : ℝ)⁻¹ * ∑' l : ℤ,
      ((I.toFinset : Set ℤ)ᶜ).indicator (fun l ↦ diagBound U (l - m) * diagBound U (l - n)) l := by
  have hn_mem : n ∈ I.toFinset := by rw [IntInterval.mem_toFinset_iff]; dsimp [inMinus] at hn; omega
  let f : ℤ → ℂ := fun l ↦ matElem U l m * starRingEnd ℂ (matElem U l n)
  let g : ℤ → ℝ := fun l ↦ diagBound U (l - m) * diagBound U (l - n)
  let Ic : Set ℤ := (I.toFinset : Set ℤ)ᶜ; have hg_sum : Summable g := .of_nonneg_of_le
    (fun _ ↦ mul_nonneg (diagBound_nonneg U _) (diagBound_nonneg U _))
    (fun l ↦ mul_le_mul_of_nonneg_left (diagBound_le_opNorm U (l - n)) (diagBound_nonneg U _))
    (((Equiv.subRight m).summable_iff.2 ((isDiagonalType_def U).1 hU)).mul_right ‖U‖)
  have hf_sum : Summable f := .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun l ↦ norm_matElem_prod_le U l m n) hg_sum)
  have htsum_f : ∑' l : ℤ, f l = if n = m then (1 : ℂ) else 0 := by
    rw [show f = fun l : ℤ ↦ matElem (adjoint U) n l * matElem U l m from
      funext fun l ↦ by dsimp [f]; rw [matElem_adjoint, mul_comm],
      ← matElem_comp, hU_adj, matElem_id]
  have hfin : HasSum ((I.toFinset : Set ℤ).indicator f) (∑ l ∈ I.toFinset, f l) :=
    (Finset.sum_congr rfl fun l hl ↦ indicator_of_mem hl f) ▸
      hasSum_sum_of_ne_finset_zero fun l hl ↦ indicator_of_notMem hl f
  have hcomp := (hf_sum.hasSum.sub hfin).congr_fun (g := Ic.indicator f) fun l ↦ by
    by_cases hl : l ∈ (I.toFinset : Set ℤ) <;> simp [Ic, hl]
  have hdelta : ∑ l ∈ I.toFinset, (if m = l ∧ n = l then (1 : ℂ) else 0) =
      if n = m then 1 else 0 := by
    rw [Finset.sum_eq_single n (fun _ _ hln ↦ by simp [hln.symm]) (fun h ↦ False.elim (h hn_mem))]
    by_cases hnm : n = m <;> simp [hnm, Ne.symm]
  have hind := summable_indicator_of_nonneg hg_sum
    (fun _ ↦ mul_nonneg (diagBound_nonneg U _) (diagBound_nonneg U _)) Ic
  have hpt : ∀ l : ℤ, ‖Ic.indicator f l‖ ≤ Ic.indicator g l := fun l ↦ by
    by_cases hl : l ∈ Ic
    · rw [indicator_of_mem hl, indicator_of_mem hl]; exact norm_matElem_prod_le U l m n
    · simp [hl]
  have hn_ind := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hind
  rw [unitGramErr]; change ‖(I.card : ℝ)⁻¹ * ∑ l ∈ I.toFinset, (f l - _)‖ ≤ _
  rw [show ∑ l ∈ I.toFinset, (f l - if m = l ∧ n = l then (1 : ℂ) else 0) =
      - ∑' l : ℤ, Ic.indicator f l by
    rw [Finset.sum_sub_distrib, hdelta, ← htsum_f, hcomp.tsum_eq]; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), norm_neg]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hn_ind).trans
    (hn_ind.tsum_le_tsum hpt hind)) (inv_nonneg.2 (Nat.cast_nonneg _))
private lemma avgTrace_delta_total_bound {W U : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (hU : IsDiagonalType U) (hU_adj : adjoint U ∘L U = ContinuousLinearMap.id ℂ L2T)
    (I : IntInterval) (M : ℕ) :
    (∑' p : ℤ × ℤ, unitGramErr U I p.1 p.2 * diagAutoCorr (diagBound W) (p.1 - p.2)) ≤
      2 * ((dtNorm U * dtNorm W ^ 2) * ∑' s : ℤ, (tailSet M).indicator (diagBound U) s) +
        (4 * (M : ℝ) / (I.card : ℝ)) * ((dtNorm U ^ 2 + 1) * dtNorm W ^ 2) := by
  classical
  have hd_sum := (isDiagonalType_def U).1 hU; have hd0 := diagBound_nonneg U
  have hct0 := diagAutoCorr_nonneg (diagBound_nonneg W)
  have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.2 I.card_pos
  have hinv0 : (0 : ℝ) ≤ (I.card : ℝ)⁻¹ := inv_nonneg.2 hI_pos.le
  have hc0 : 0 ≤ dtNorm U * dtNorm W ^ 2 := mul_nonneg (dtNorm_nonneg U) (sq_nonneg (dtNorm W))
  have htail := summable_indicator_of_nonneg hd_sum hd0 (tailSet M)
  let g : ℤ × ℤ → ℝ := fun p ↦ unitGramErr U I p.1 p.2 * diagAutoCorr (diagBound W) (p.1 - p.2)
  have hg_sum := summable_unitGramErr_mul_diagAutoCorr hW hU I
  have hg0 : ∀ p, 0 ≤ g p := fun _ ↦ mul_nonneg (norm_nonneg _) (hct0 _)
  let T : ℝ := (dtNorm U * dtNorm W ^ 2) * ∑' s : ℤ, (tailSet M).indicator (diagBound U) s
  have hT0 : 0 ≤ T := mul_nonneg hc0 (tsum_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ hd0 _) _)
  have hd1 : ∑' p : ℤ × ℤ, {p : ℤ × ℤ | ¬ inPlus I M p.2}.indicator g p ≤ T := by
    refine (tsum_prod_indicator_snd_le hg_sum hg0 (fun n ↦ ¬ inPlus I M n)
      (fun n ↦ (I.card : ℝ)⁻¹ * ∑ l ∈ I.toFinset,
        (dtNorm U * dtNorm W ^ 2) * (tailSet M).indicator (diagBound U) (l - n))
      (fun _ ↦ mul_nonneg hinv0 (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg hc0 (indicator_nonneg (fun _ _ ↦ hd0 _) _)))
      (fun n hn ↦ (tsum_unitGramErr_row_le hW hU I n).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun l hl ↦ by
          have hl' := (IntInterval.mem_toFinset_iff I l).1 hl
          have hnl : n ≠ l := fun h ↦ by subst h; dsimp [inPlus] at hn; omega
          have ht : l - n ∈ tailSet M := by
            dsimp [tailSet, inPlus] at hn ⊢; rcases abs_cases (l - n) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          rw [ite_eq_right_iff.2 fun h ↦ absurd h hnl, add_zero, indicator_of_mem ht,
            mul_comm (dtNorm U * dtNorm W ^ 2)]
          exact mul_le_mul_of_nonneg_left (diagConv_le hW hU _) (hd0 _)) hinv0))
      ((summable_sum (s := I.toFinset) fun l _ ↦
        ((Equiv.subLeft l).summable_iff.2 htail).mul_left _).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum (s := I.toFinset)
      (f := fun l n ↦ (dtNorm U * dtNorm W ^ 2) * (tailSet M).indicator (diagBound U) (l - n))
      fun l _ ↦ ((Equiv.subLeft l).summable_iff.2 htail).mul_left _]
    have h1 : ∀ l ∈ I.toFinset, (∑' n : ℤ, (dtNorm U * dtNorm W ^ 2) *
        (tailSet M).indicator (diagBound U) (l - n)) = T := fun l _ ↦ by
      rw [tsum_mul_left]
      exact congrArg _ ((Equiv.subLeft l).tsum_eq ((tailSet M).indicator (diagBound U)))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, IntInterval.toFinset_card, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hI_pos.ne', one_mul]
  have hd2 : ∑' p : ℤ × ℤ, {p : ℤ × ℤ | inMinus I M p.2}.indicator g p ≤ T := by
    refine (tsum_prod_indicator_snd_le hg_sum hg0 (fun n ↦ inMinus I M n)
      (fun n ↦ if n ∈ I.toFinset then (I.card : ℝ)⁻¹ * T else 0)
      (fun n ↦ by by_cases h : n ∈ I.toFinset <;> simp [h, mul_nonneg hinv0 hT0]) (fun n hn ↦ ?_)
      (summable_of_ne_finset_zero (s := I.toFinset) fun n hn ↦ by simp [hn])).trans_eq ?_
    · rw [ite_eq_left_iff.2 fun h ↦ absurd
        ((IntInterval.mem_toFinset_iff I n).2 (by dsimp [inMinus] at hn; omega)) h]
      let Ic : Set ℤ := (I.toFinset : Set ℤ)ᶜ
      have hp2 := (summable_prod_of_nonneg fun q ↦ indicator_nonneg
        (fun _ _ ↦ mul_nonneg (hd0 _) (mul_nonneg (hd0 _) (hct0 _))) q.2).1
        (summable_compl_diagBound_prod hW hU Ic n)
      let fL : ℤ → ℝ := fun l ↦ Ic.indicator (fun l ↦
        diagBound U (l - n) * diagConv (diagBound U) (diagAutoCorr (diagBound W)) (l - n)) l
      have hs1 : (∑' m : ℤ, g (m, n)) ≤ (I.card : ℝ)⁻¹ * ∑' l : ℤ, fL l := by
        refine ((summable_snd_fiber hg_sum hg0 n).tsum_le_tsum
          (g := fun m : ℤ ↦ (I.card : ℝ)⁻¹ * ∑' l : ℤ, Ic.indicator (fun l ↦ diagBound U (l - n) *
            (diagBound U (l - m) * diagAutoCorr (diagBound W) (m - n))) l)
          (fun m ↦ ?_) (hp2.2.mul_left (I.card : ℝ)⁻¹)).trans_eq
            (by rw [tsum_mul_left, tsum_compl_diagBound_prod_eq hW hU])
        have h := mul_le_mul_of_nonneg_right
          (unitGramErr_le_of_inMinus hU hU_adj I M (m := m) hn) (hct0 (m - n))
        rw [mul_assoc, ← tsum_mul_right] at h
        exact h.trans_eq (congrArg _ (tsum_congr fun l ↦ by
          by_cases hl : l ∈ Ic <;> simp [Ic, hl, mul_assoc, mul_left_comm]))
      have hfL : Summable fL := summable_indicator_of_nonneg (.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (hd0 _) (tsum_nonneg fun _ ↦ mul_nonneg (hd0 _) (hct0 _)))
        (fun _ ↦ mul_le_mul_of_nonneg_left (diagConv_le hW hU _) (hd0 _))
        (((Equiv.subRight n).summable_iff.2 hd_sum).mul_right (dtNorm U * dtNorm W ^ 2)))
        (fun _ ↦ mul_nonneg (hd0 _) (tsum_nonneg fun _ ↦ mul_nonneg (hd0 _) (hct0 _))) _
      have hs2 : (∑' l : ℤ, fL l) ≤ T := (hfL.tsum_le_tsum
        (g := fun l ↦ (dtNorm U * dtNorm W ^ 2) * (tailSet M).indicator (diagBound U) (l - n))
        (fun l ↦ by
          by_cases hl : l ∈ Ic
          · have hl' : ¬ (I.lo ≤ l ∧ l ≤ I.hi) :=
              fun h ↦ hl ((IntInterval.mem_toFinset_iff I l).2 h)
            have ht : l - n ∈ tailSet M := by
              dsimp [tailSet, inMinus] at hn ⊢
              rcases abs_cases (l - n) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            rw [show fL l = _ from indicator_of_mem hl _, indicator_of_mem ht,
              mul_comm (diagBound U (l - n))]
            exact mul_le_mul_of_nonneg_right (diagConv_le hW hU (l - n)) (hd0 (l - n))
          · rw [show fL l = 0 from indicator_of_notMem hl _]
            exact mul_nonneg hc0 (indicator_nonneg (fun _ _ ↦ hd0 _) _))
        (((Equiv.subRight n).summable_iff.2 htail).mul_left (dtNorm U * dtNorm W ^ 2))).trans_eq
          (by rw [tsum_mul_left]; exact congrArg _ ((Equiv.subRight n).tsum_eq _))
      exact hs1.trans (mul_le_mul_of_nonneg_left hs2 hinv0)
    · rw [tsum_eq_sum (s := I.toFinset) fun n hn ↦ by simp [hn],
        Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.2 fun h ↦ absurd hn h, Finset.sum_const,
        IntInterval.toFinset_card, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hI_pos.ne', one_mul]
  let B : Finset ℤ := (Finset.Icc (I.lo - (M : ℤ)) (I.hi + (M : ℤ))).filter (¬ inMinus I M ·)
  have hmemB : ∀ n, n ∈ B ↔ inPlus I M n ∧ ¬ inMinus I M n := fun n ↦ by simp [B, inPlus]
  have hcardB : (B.card : ℝ) ≤ 4 * (M : ℝ) := by
    have hsub : B ⊆ Finset.Icc (I.lo - (M : ℤ)) (I.lo + (M : ℤ) - 1) ∪
        Finset.Icc (I.hi - (M : ℤ) + 1) (I.hi + (M : ℤ)) := fun n hn ↦ by
      rw [hmemB] at hn; simp only [Finset.mem_union, Finset.mem_Icc]
      dsimp [inPlus, inMinus] at hn; omega
    have h1 : (Finset.Icc (I.lo - (M : ℤ)) (I.lo + (M : ℤ) - 1)).card ≤ 2 * M := by
      rw [Int.card_Icc]; omega
    have h2 : (Finset.Icc (I.hi - (M : ℤ) + 1) (I.hi + (M : ℤ))).card ≤ 2 * M := by
      rw [Int.card_Icc]; omega
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  let K : ℝ := (I.card : ℝ)⁻¹ * ((dtNorm U ^ 2 + 1) * dtNorm W ^ 2)
  have hK0 : 0 ≤ K := mul_nonneg hinv0
    (mul_nonneg (add_nonneg (sq_nonneg (dtNorm U)) zero_le_one) (sq_nonneg (dtNorm W)))
  have hd3 : ∑' p : ℤ × ℤ, {p : ℤ × ℤ | inPlus I M p.2 ∧ ¬ inMinus I M p.2}.indicator g p ≤
      (4 * (M : ℝ) / (I.card : ℝ)) * ((dtNorm U ^ 2 + 1) * dtNorm W ^ 2) := by
    refine (tsum_prod_indicator_snd_le hg_sum hg0 (fun n ↦ inPlus I M n ∧ ¬ inMinus I M n)
      (fun n ↦ if n ∈ B then K else 0) (fun n ↦ by by_cases h : n ∈ B <;> simp [h, hK0])
      (fun n hn ↦ ?_) (summable_of_ne_finset_zero (s := B) fun n hn ↦ by simp [hn])).trans ?_
    · rw [ite_eq_left_iff.2 fun h ↦ absurd ((hmemB n).2 hn) h]; dsimp only [K]
      refine (tsum_unitGramErr_row_le hW hU I n).trans (mul_le_mul_of_nonneg_left ?_ hinv0)
      have hs1 := (Finset.sum_le_sum (s := I.toFinset)
        (f := fun l ↦ diagBound U (l - n) *
            diagConv (diagBound U) (diagAutoCorr (diagBound W)) (l - n) +
          if n = l then diagAutoCorr (diagBound W) 0 else 0)
        (g := fun l ↦ diagBound U (l - n) * (dtNorm U * dtNorm W ^ 2) +
          if n = l then dtNorm W ^ 2 else 0) fun l _ ↦ add_le_add
            (mul_le_mul_of_nonneg_left (diagConv_le hW hU _) (hd0 _))
            (by by_cases hnl : n = l <;> simp [hnl, diagAutoCorr_le hW 0])).trans_eq
          (by rw [Finset.sum_add_distrib, ← Finset.sum_mul])
      have hs2 : ∑ l ∈ I.toFinset, (if n = l then dtNorm W ^ 2 else 0) ≤ dtNorm W ^ 2 := by
        by_cases hnin : n ∈ I.toFinset
        · rw [Finset.sum_eq_single n (fun _ _ hln ↦ by simp [hln.symm])
            (fun h ↦ False.elim (h hnin))]; simp
        · rw [Finset.sum_eq_zero fun l hl ↦ by simp [show n ≠ l from fun h ↦ hnin (h ▸ hl)]]
          exact sq_nonneg (dtNorm W)
      have hd_le : ∑ l ∈ I.toFinset, diagBound U (l - n) ≤ dtNorm U :=
        (((Equiv.subRight n).summable_iff.2 hd_sum).sum_le_tsum I.toFinset fun _ _ ↦ hd0 _).trans_eq
          (((Equiv.subRight n).tsum_eq (diagBound U)).trans (dtNorm_def U).symm)
      exact hs1.trans ((add_le_add (mul_le_mul_of_nonneg_right hd_le hc0) hs2).trans_eq (by ring))
    · rw [tsum_eq_sum (s := B) fun n hn ↦ by simp [hn],
        Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.2 fun h ↦ absurd hn h, Finset.sum_const,
        nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hcardB hK0).trans_eq (by dsimp [K]; ring)
  let S₁ : Set (ℤ × ℤ) := {p | ¬ inPlus I M p.2}; let S₂ : Set (ℤ × ℤ) := {p | inMinus I M p.2}
  let S₃ : Set (ℤ × ℤ) := {p | inPlus I M p.2 ∧ ¬ inMinus I M p.2}
  have hSi : ∀ S : Set (ℤ × ℤ), Summable (S.indicator g) := summable_indicator_of_nonneg hg_sum hg0
  rw [show (∑' p : ℤ × ℤ, g p) = (∑' p : ℤ × ℤ, S₁.indicator g p) +
      (∑' p : ℤ × ℤ, S₂.indicator g p) + (∑' p : ℤ × ℤ, S₃.indicator g p) by
    rw [← (hSi S₁).tsum_add (hSi S₂), ← ((hSi S₁).add (hSi S₂)).tsum_add (hSi S₃)]
    refine tsum_congr fun p ↦ ?_; by_cases hp1 : inPlus I M p.2
    · by_cases hp2 : inMinus I M p.2 <;> simp [S₁, S₂, S₃, hp1, hp2]
    · simp [S₁, S₂, S₃, hp1, show ¬ inMinus I M p.2 from
        fun h ↦ hp1 (by dsimp [inMinus, inPlus] at h ⊢; omega)]]; linarith [hd1, hd2, hd3]
private lemma avgTrace_le_of_eventually_le {A B : L2T →L[ℂ] L2T}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ I : IntInterval, N ≤ I.card →
      avgTraceInterval A I - avgTraceInterval B I ≤ ε) : avgTrace A ≤ avgTrace B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε); rw [avgTrace_def, avgTrace_def]
  refine limsup_le_of_le (bddBelow_avgTraceInterval A)
    (((eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε))
      (bddAbove_avgTraceInterval B)).and
      (IntInterval.eventually_atCardTop_iff.2 ⟨N, fun _ h ↦ h⟩)).mono fun I ⟨h1, h2⟩ ↦ ?_)
  linarith [hN I h2]
/-- Left multiplication by a diagonal-type unitary operator `U` preserves `𝕋`:
`𝕋(U ∘L W) = 𝕋(W)`. -/
theorem avgTrace_unitary_comp {W U : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (hU : IsDiagonalType U) (hU_adj : adjoint U ∘L U = ContinuousLinearMap.id ℂ L2T) :
    avgTrace (U ∘L W) = avgTrace W := by
  classical
  let d := diagBound U; let bc := dtNorm W; let bd := dtNorm U
  have hd_sum := (isDiagonalType_def U).1 hU; have hd0 := diagBound_nonneg U
  have hprod0 : 0 ≤ bd * bc ^ 2 := mul_nonneg (dtNorm_nonneg U) (sq_nonneg bc)
  suffices hdiff : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ I : IntInterval, N ≤ I.card →
      |avgTraceInterval (U ∘L W) I - avgTraceInterval W I| ≤ ε from le_antisymm
    (avgTrace_le_of_eventually_le fun ε hε ↦
      (hdiff ε hε).imp fun _ hN I hI ↦ (abs_le.1 (hN I hI)).2)
    (avgTrace_le_of_eventually_le fun ε hε ↦ (hdiff ε hε).imp fun _ hN I hI ↦ by
      linarith [(abs_le.1 (hN I hI)).1])
  intro ε hε; have hdenom_pos : 0 < 4 * (bd * bc ^ 2 + 1) := by linarith
  let σ : ℝ := ε / (4 * (bd * bc ^ 2 + 1)); obtain ⟨S, hS⟩ := (hd_sum.hasSum.eventually
    (Ioi_mem_nhds (sub_lt_self (∑' s, d s) (div_pos hε hdenom_pos)))).exists
  let M : ℕ := S.sup Int.natAbs
  have htail_sum := summable_indicator_of_nonneg hd_sum hd0 (tailSet M)
  have htail_lt : ∑' s : ℤ, (tailSet M).indicator d s < σ := by
    let IM : Finset ℤ := (IntInterval.symm M).toFinset; have hS_sub : S ⊆ IM := fun s hs ↦ by
      rw [IntInterval.mem_toFinset_iff, IntInterval.symm_lo, IntInterval.symm_hi]
      have hle : s.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hs
      rcases le_total 0 s with hs0 | hs0
      · have := Int.natAbs_of_nonneg hs0; omega
      · have h1 := Int.natAbs_of_nonneg (neg_nonneg.2 hs0); rw [Int.natAbs_neg] at h1; omega
    have hcomp_eq : (tailSet M).indicator d = ((IM : Set ℤ)ᶜ).indicator d := funext fun s ↦ by
      have hmem : s ∈ (IM : Set ℤ)ᶜ ↔ s ∈ tailSet M := by
        simp only [IM, tailSet, Finset.mem_coe, IntInterval.mem_toFinset_iff,
          IntInterval.symm_lo, IntInterval.symm_hi, mem_compl_iff, mem_ofPred_eq]
        rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      by_cases hs : s ∈ tailSet M <;> simp [hs, hmem]
    have hind := summable_indicator_of_nonneg hd_sum hd0 (IM : Set ℤ)
    have hfin : ∑ s ∈ IM, d s = ∑' s : ℤ, (IM : Set ℤ).indicator d s :=
      (Finset.sum_congr rfl fun s hs ↦ (indicator_of_mem hs d).symm).trans
        (tsum_eq_sum fun s hs ↦ indicator_of_notMem hs d).symm
    have hsplit : (∑' s : ℤ, d s) = (∑ s ∈ IM, d s) + ∑' s : ℤ, (tailSet M).indicator d s := by
      rw [hfin, hcomp_eq, ← hind.tsum_add (hcomp_eq ▸ htail_sum)]
      exact tsum_congr fun s ↦ by by_cases hs : s ∈ (IM : Set ℤ) <;> simp [d, hs]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := diagBound U) hS_sub fun _ _ _ ↦ hd0 _]
  let N : ℕ := Nat.ceil (8 * (M : ℝ) * ((bd ^ 2 + 1) * bc ^ 2) / ε) + 1
  refine ⟨N, fun I hIN ↦ (abs_avgTraceInterval_comp_sub_le hW hU I).trans ?_⟩
  have h12_lt : 2 * ((bd * bc ^ 2) * ∑' s : ℤ, (tailSet M).indicator d s) ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left htail_lt.le hprod0
    have hσ_bd : 2 * ((bd * bc ^ 2) * σ) ≤ ε / 2 := by
      dsimp [σ]; rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hdenom_pos zero_lt_two]
      nlinarith
    linarith
  have h3_lt : (4 * (M : ℝ) / (I.card : ℝ)) * ((bd ^ 2 + 1) * bc ^ 2) ≤ ε / 2 := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos _)
    have hN_gt : 8 * (M : ℝ) * ((bd ^ 2 + 1) * bc ^ 2) / ε < (N : ℝ) := by
      have hceil := Nat.le_ceil (8 * (M : ℝ) * ((bd ^ 2 + 1) * bc ^ 2) / ε); push_cast [N]; linarith
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) hN_pos (Nat.cast_le.2 hIN))
      (mul_nonneg (add_nonneg (sq_nonneg bd) zero_le_one) (sq_nonneg bc))).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hN_pos zero_lt_two]
    have hmul_ε := (div_lt_iff₀ hε).1 hN_gt; nlinarith
  linarith [avgTrace_delta_total_bound hW hU hU_adj I M]
/-- For `W, U ∈ 𝒟𝒯` with `U` unitary, `𝕋(U^* ∘L W ∘L U) = 𝕋(W)`. -/
theorem avgTrace_conj_unitary {W U : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (hU : IsDiagonalType U) (hU_adj' : U ∘L adjoint U = ContinuousLinearMap.id ℂ L2T) :
    avgTrace (adjoint U ∘L W ∘L U) = avgTrace W := by
  rw [avgTrace_unitary_comp (isDiagonalType_comp hW hU) (isDiagonalType_adjoint hU)
    ((adjoint_adjoint U).symm ▸ hU_adj'), avgTrace_comp_unitary W U hU_adj']
private lemma unitary_equiv_adjoint_laws (U : L2T ≃ₗᵢ[ℂ] L2T) :
    adjoint U.toLinearIsometry.toContinuousLinearMap ∘L
        U.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ L2T ∧
      U.toLinearIsometry.toContinuousLinearMap ∘L
        adjoint U.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ L2T := by
  let Uop : L2T →L[ℂ] L2T := U.toLinearIsometry.toContinuousLinearMap
  refine ⟨ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_,
    ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_⟩
  · rw [comp_apply, id_apply, adjoint_inner_right]; exact U.inner_map_map g f
  · rw [comp_apply, id_apply, ← U.apply_symm_apply g]
    exact (U.inner_map_map (U.symm g) (adjoint Uop f)).trans (adjoint_inner_right Uop (U.symm g) f)
/-- Right multiplication by a unitary equivalence `U : L²(𝕋) ≃ₗᵢ[ℂ] L²(𝕋)` preserves `𝕋(W)`. -/
theorem avgTrace_comp_unitary_equiv (W : L2T →L[ℂ] L2T) (U : L2T ≃ₗᵢ[ℂ] L2T) :
    avgTrace (W ∘L U.toLinearIsometry.toContinuousLinearMap) = avgTrace W :=
  avgTrace_comp_unitary W U.toLinearIsometry.toContinuousLinearMap (unitary_equiv_adjoint_laws U).2
/-- Left multiplication by a diagonal-type unitary equivalence `U` preserves `𝕋(W)`. -/
theorem avgTrace_unitary_equiv_comp {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (U : L2T ≃ₗᵢ[ℂ] L2T) (hU : IsDiagonalType U.toLinearIsometry.toContinuousLinearMap) :
    avgTrace (U.toLinearIsometry.toContinuousLinearMap ∘L W) = avgTrace W :=
  avgTrace_unitary_comp hW hU (unitary_equiv_adjoint_laws U).1
/-- Conjugation by a diagonal-type unitary equivalence `U` preserves `𝕋(W)`. -/
theorem avgTrace_conj_unitary_equiv {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (U : L2T ≃ₗᵢ[ℂ] L2T) (hU : IsDiagonalType U.toLinearIsometry.toContinuousLinearMap) :
    avgTrace (adjoint U.toLinearIsometry.toContinuousLinearMap ∘L W ∘L
      U.toLinearIsometry.toContinuousLinearMap) = avgTrace W :=
  avgTrace_conj_unitary hW hU (unitary_equiv_adjoint_laws U).2
end Papers.arxiv_2112_15073
