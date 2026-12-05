module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodai Kubota, "Subdifferential
   decomposition of 1D-regularized total variation with nonhomogeneous coefficients",
   arXiv:2104.10417, https://arxiv.org/abs/2104.10417. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoscoConvergence
public import Papers.arxiv_2104_10417.Compactness
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Mosco Convergence, Attouch Graph Closure, and Weak `Sgn` Closure

This module establishes the Mosco-convergence tools from Section 2 (`Remark \ref{Rem.MG}`,
`Example \ref{Rem.ExMG}`) and Section 4 (`\eqref{claim4-11}`) of Shodai Kubota,
*Subdifferential decomposition of 1D-regularized total variation with nonhomogeneous coefficients*
(`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.tendsto_subdifferential_of_tendstoMosco`: Attouch's graph-closure and
  energy-convergence theorem for subdifferentials along a Mosco-convergent sequence
  (`Remark \ref{Rem.MG}`, Fact 1).
* `Papers.arxiv_2104_10417.tendstoMosco_fEps`: scalar Mosco convergence `f^{ε_n} → f^{ε₀}` on `ℝ`
  (`Example \ref{Rem.ExMG}`).
* `Papers.arxiv_2104_10417.integralFEpsFunctional`,
  `Papers.arxiv_2104_10417.integralAbsFunctional`,
  `Papers.arxiv_2104_10417.tendstoMosco_integralFEpsFunctional`: Mosco convergence of the integral
  functional `g ↦ ∫_{-L}^L f^{ε_n}(g) dx` to `g ↦ ∫_{-L}^L |g| dx` on `HSpace L = L²(-L, L)`
  (`Remark \ref{Rem.MG}`, Fact 2).
* `Papers.arxiv_2104_10417.ae_mem_sgnSet_of_tendsto_fEpsDeriv`: weak `L²` closure of
  `(f^{ε_n})'(g_n)` into `Sgn(g₀)` almost everywhere on `(-L, L)` (`\eqref{claim4-11}`).

## Source correspondence

* `main.tex`:
  * `Remark \ref{Rem.MG}` (Fact 1): `tendsto_subdifferential_of_tendstoMosco`.
  * `Example \ref{Rem.ExMG}`: `tendstoMosco_fEps`.
  * `Remark \ref{Rem.MG}` (Fact 2): `integralFEpsFunctional`, `integralAbsFunctional`,
    `tendstoMosco_integralFEpsFunctional`.
  * Section 4 (`\eqref{claim4-11}`): `ae_mem_sgnSet_of_tendsto_fEpsDeriv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

/-! ### Mosco Subdifferential Graph Closure and `Sgn` Weak Closure (`Remark \ref{Rem.MG}`) -/

section MoscoClosure

/-- **Attouch's subdifferential graph-closure theorem (`Remark \ref{Rem.MG}`, Fact 1)**:
if `Ψ_n → Ψ` in the sense of Mosco on a real Hilbert space `X` with `Ψ : X → (-∞, ∞]` proper,
`[w_n, w_n^*] ∈ ∂Ψ_n`, `w_n → w` strongly in `X`, and `w_n^* ⇀ w^*` weakly in `X`, then
`[w, w^*] ∈ ∂Ψ` and `Ψ_n(w_n) → Ψ(w)`. -/
theorem tendsto_subdifferential_of_tendstoMosco {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {Ψ : ℕ → X → EReal} {Ψ₀ : X → EReal}
    (hbot₀ : ∀ x : X, Ψ₀ x ≠ ⊥) (hprop₀ : ∃ z₀ : X, Ψ₀ z₀ ≠ ⊤)
    (hMosco : TauCeti.TendstoMosco Ψ Ψ₀)
    {w wStar : ℕ → X} {w₀ wStar₀ : X}
    (hw_sub : ∀ n : ℕ, wStar n ∈ TauCeti.subdifferential (innerₗ X) (Ψ n) (w n))
    (hw_lim : Tendsto w atTop (𝓝 w₀))
    (hwStar_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (wStar n)) atTop
      (𝓝 (toWeakSpace ℝ X wStar₀))) :
    wStar₀ ∈ TauCeti.subdifferential (innerₗ X) Ψ₀ w₀ ∧
      Tendsto (fun n ↦ Ψ n (w n)) atTop (𝓝 (Ψ₀ w₀)) := by
  have hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (w n)) atTop (𝓝 (toWeakSpace ℝ X w₀)) :=
    ((toWeakSpaceCLM ℝ X).continuous.tendsto w₀).comp hw_lim
  have hliminf_w₀ : Ψ₀ w₀ ≤ liminf (fun n ↦ Ψ n (w n)) atTop := hMosco.le_liminf hw_weak
  have hinner_tendsto : ∀ z : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 z) →
      Tendsto (fun n ↦ ((⟪u n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop
        (𝓝 ((⟪z - w₀, wStar₀⟫_ℝ : ℝ) : EReal)) := by
    intro z u hu
    refine EReal.tendsto_coe.2 ?_
    have hdiff : Tendsto (fun n ↦ u n - w n) atTop (𝓝 (z - w₀)) := hu.sub hw_lim
    have hbnd : Bornology.IsBounded (range wStar) :=
      hwStar_weak.isBounded_range_of_toWeakSpace
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbnd
    have hterm1 : Tendsto (fun n ↦ ⟪(u n - w n) - (z - w₀), wStar n⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 hdiff).mul_const M)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hM (wStar n) (mem_range_self n)) (norm_nonneg _))
    have hterm2 : Tendsto (fun n ↦ ⟪z - w₀, wStar n⟫_ℝ) atTop (𝓝 ⟪z - w₀, wStar₀⟫_ℝ) := by
      have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hwStar_weak
        (InnerProductSpace.toDual ℝ X (z - w₀))
      simpa only [InnerProductSpace.toDual_apply_apply] using h1
    have hsum := hterm1.add hterm2
    have heq : ∀ n : ℕ, ⟪(u n - w n) - (z - w₀), wStar n⟫_ℝ + ⟪z - w₀, wStar n⟫_ℝ =
        ⟪u n - w n, wStar n⟫_ℝ := fun n ↦ by
      rw [← inner_add_left, sub_add_cancel]
    simp_rw [heq, zero_add] at hsum
    exact hsum
  have hineq_seq : ∀ (z : X) (u : ℕ → X), Tendsto u atTop (𝓝 z) →
      limsup (fun n ↦ Ψ n (w n) + ((⟪u n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop ≤
        limsup (fun n ↦ Ψ n (u n)) atTop := by
    intro z u _
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ X) (hw_sub n) (u n)
    simpa only [innerₗ_apply_apply] using hsub
  have hpointwise : ∀ z : X, Ψ₀ w₀ + ((⟪z - w₀, wStar₀⟫_ℝ : ℝ) : EReal) ≤ Ψ₀ z := by
    intro z
    obtain ⟨u, hu_lim, hu_sup⟩ := hMosco.exists_tendsto_limsup_le z
    have h1 := hinner_tendsto z u hu_lim
    calc Ψ₀ w₀ + ((⟪z - w₀, wStar₀⟫_ℝ : ℝ) : EReal)
        ≤ liminf (fun n ↦ Ψ n (w n)) atTop +
            liminf (fun n ↦ ((⟪u n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop := by
          rw [h1.liminf_eq]
          exact add_le_add hliminf_w₀ le_rfl
      _ ≤ liminf (fun n ↦ Ψ n (w n) + ((⟪u n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop :=
          EReal.le_liminf_add
      _ ≤ limsup (fun n ↦ Ψ n (w n) + ((⟪u n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop :=
          liminf_le_limsup
      _ ≤ limsup (fun n ↦ Ψ n (u n)) atTop := hineq_seq z u hu_lim
      _ ≤ Ψ₀ z := hu_sup
  have htop_w₀ : Ψ₀ w₀ ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := hprop₀
    intro htop
    have h1 := hpointwise z₀
    rw [htop, EReal.top_add_coe] at h1
    exact hz₀ (top_le_iff.1 h1)
  have hsub_w₀ : wStar₀ ∈ TauCeti.subdifferential (innerₗ X) Ψ₀ w₀ := by
    refine (TauCeti.mem_subdifferential_iff (innerₗ X)).2 ⟨hbot₀ w₀, htop_w₀, fun z ↦ ?_⟩
    simpa only [innerₗ_apply_apply] using hpointwise z
  refine ⟨hsub_w₀, ?_⟩
  obtain ⟨u₀, hu₀_lim, hu₀_sup⟩ := hMosco.exists_tendsto_limsup_le w₀
  have hinner₀ : Tendsto (fun n ↦ ((⟪u₀ n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop (𝓝 0) := by
    simpa only [sub_self, inner_zero_left, EReal.coe_zero] using hinner_tendsto w₀ u₀ hu₀_lim
  have hlimsup_w₀ : limsup (fun n ↦ Ψ n (w n)) atTop ≤ Ψ₀ w₀ := by
    have hsplit : ∀ n : ℕ, Ψ n (w n) =
        (Ψ n (w n) + ((⟪u₀ n - w n, wStar n⟫_ℝ : ℝ) : EReal)) +
          ((-⟪u₀ n - w n, wStar n⟫_ℝ : ℝ) : EReal) := fun n ↦ by
      rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
    have hneg_lim : Tendsto (fun n ↦ ((-⟪u₀ n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop (𝓝 0) := by
      have hreal := EReal.tendsto_coe.1 hinner₀
      simpa only [EReal.coe_zero, neg_zero] using EReal.tendsto_coe.2 hreal.neg
    calc limsup (fun n ↦ Ψ n (w n)) atTop
        = limsup (fun n ↦ (Ψ n (w n) + ((⟪u₀ n - w n, wStar n⟫_ℝ : ℝ) : EReal)) +
            ((-⟪u₀ n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop := by
          simp_rw [← hsplit]
      _ ≤ limsup (fun n ↦ Ψ n (w n) + ((⟪u₀ n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop +
            limsup (fun n ↦ ((-⟪u₀ n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop :=
          EReal.limsup_add_le (.inr (by rw [hneg_lim.limsup_eq]; exact EReal.coe_ne_top _))
            (.inr (by rw [hneg_lim.limsup_eq]; exact EReal.coe_ne_bot _))
      _ = limsup (fun n ↦ Ψ n (w n) + ((⟪u₀ n - w n, wStar n⟫_ℝ : ℝ) : EReal)) atTop := by
          rw [hneg_lim.limsup_eq, add_zero]
      _ ≤ limsup (fun n ↦ Ψ n (u₀ n)) atTop := hineq_seq w₀ u₀ hu₀_lim
      _ ≤ Ψ₀ w₀ := hu₀_sup
  exact tendsto_of_le_liminf_of_limsup_le hliminf_w₀ hlimsup_w₀

private lemma abs_fEps_sub_fEps_le (a b y : ℝ) :
    |fEps a y - fEps b y| ≤ |a - b| := by
  by_cases hsum : fEps a y + fEps b y = 0
  · have ha0 : fEps a y = 0 :=
      le_antisymm (by linarith [fEps_nonneg b y]) (fEps_nonneg a y)
    have hb0 : fEps b y = 0 :=
      le_antisymm (by linarith [fEps_nonneg a y]) (fEps_nonneg b y)
    rw [ha0, hb0, sub_self, abs_zero]
    exact abs_nonneg _
  · have hpos : 0 < fEps a y + fEps b y :=
      lt_of_le_of_ne (add_nonneg (fEps_nonneg a y) (fEps_nonneg b y)) (Ne.symm hsum)
    have hdiff_sq : (fEps a y - fEps b y) * (fEps a y + fEps b y) = (a - b) * (a + b) := by
      have ha_sq : fEps a y ^ 2 = a ^ 2 + y ^ 2 := by
        rw [fEps_def, Real.sq_sqrt (by positivity)]
      have hb_sq : fEps b y ^ 2 = b ^ 2 + y ^ 2 := by
        rw [fEps_def, Real.sq_sqrt (by positivity)]
      nlinarith
    have hprod : |fEps a y - fEps b y| * (fEps a y + fEps b y) = |a - b| * |a + b| := by
      calc |fEps a y - fEps b y| * (fEps a y + fEps b y)
          = |fEps a y - fEps b y| * |fEps a y + fEps b y| := by
            rw [abs_of_pos hpos]
        _ = |(fEps a y - fEps b y) * (fEps a y + fEps b y)| := (abs_mul _ _).symm
        _ = |(a - b) * (a + b)| := by rw [hdiff_sq]
        _ = |a - b| * |a + b| := abs_mul _ _
    have hab_le : |a + b| ≤ fEps a y + fEps b y := by
      calc |a + b| ≤ |a| + |b| := abs_add_le a b
        _ = fEps a 0 + fEps b 0 := by
            simp [fEps_def, Real.sqrt_sq_eq_abs]
        _ ≤ fEps a y + fEps b y := by
            refine add_le_add ?_ ?_
            · rw [fEps_def, fEps_def]
              exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
            · rw [fEps_def, fEps_def]
              exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
    have hle : |fEps a y - fEps b y| * (fEps a y + fEps b y) ≤
        |a - b| * (fEps a y + fEps b y) := by
      rw [hprod]
      exact mul_le_mul_of_nonneg_left hab_le (abs_nonneg _)
    exact le_of_mul_le_mul_right hle hpos

/-- **Scalar Mosco convergence (`Example \ref{Rem.ExMG}`)**: if `ε_n → ε₀`, then
`f^{ε_n} → f^{ε₀}` uniformly on `ℝ` and hence on `ℝ` in the sense of Mosco. -/
theorem tendstoMosco_fEps {ε : ℕ → ℝ} {ε₀ : ℝ}
    (hε_lim : Tendsto ε atTop (𝓝 ε₀)) :
    TauCeti.TendstoMosco (fun n ↦ fun y : ℝ ↦ (fEps (ε n) y : EReal))
      (fun y : ℝ ↦ (fEps ε₀ y : EReal)) := by
  have hcont₀ : Continuous (fEps ε₀) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  refine TauCeti.tendstoMosco_iff.2 ⟨fun y u hu ↦ ?_, fun y ↦ ?_⟩
  · have hu_real : Tendsto u atTop (𝓝 y) := by
      have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu
        (InnerProductSpace.toDual ℝ ℝ (1 : ℝ))
      simpa only [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply,
        conj_trivial, mul_one] using h1
    have hlim_real : Tendsto (fun n ↦ fEps (ε n) (u n)) atTop (𝓝 (fEps ε₀ y)) := by
      have h0 : Tendsto (fun n ↦ (fEps (ε n) (u n) - fEps ε₀ (u n)) + fEps ε₀ (u n))
          atTop (𝓝 (0 + fEps ε₀ y)) := by
        refine Tendsto.add ?_ (hcont₀.continuousAt.tendsto.comp hu_real)
        refine squeeze_zero_norm (fun n ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.1 hε_lim)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_fEps_sub_fEps_le (ε n) ε₀ (u n)
      simpa only [sub_add_cancel, zero_add] using h0
    exact (EReal.tendsto_coe.2 hlim_real).liminf_eq.ge
  · refine ⟨fun _ ↦ y, tendsto_const_nhds, ?_⟩
    have hlim_real : Tendsto (fun n ↦ fEps (ε n) y) atTop (𝓝 (fEps ε₀ y)) := by
      have h0 : Tendsto (fun n ↦ (fEps (ε n) y - fEps ε₀ y) + fEps ε₀ y)
          atTop (𝓝 (0 + fEps ε₀ y)) := by
        refine Tendsto.add ?_ tendsto_const_nhds
        refine squeeze_zero_norm (fun n ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.1 hε_lim)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_fEps_sub_fEps_le (ε n) ε₀ y
      simpa only [sub_add_cancel, zero_add] using h0
    exact (EReal.tendsto_coe.2 hlim_real).limsup_eq.le

/-- The integral functional `g ↦ ∫_{-L}^L f^ε(g(x)) dx` on `HSpace L = L²(-L, L)`. -/
def integralFEpsFunctional (L : ℝ) (ε : ℝ) (g : HSpace L) : EReal :=
  ((∫ x in Ioo (-L) L, fEps ε (g x) : ℝ) : EReal)

/-- The `L¹(-L, L)` norm functional `g ↦ ∫_{-L}^L |g(x)| dx` on `HSpace L = L²(-L, L)`. -/
def integralAbsFunctional (L : ℝ) (g : HSpace L) : EReal :=
  ((∫ x in Ioo (-L) L, |g x| : ℝ) : EReal)

private lemma integrable_fEps_hSpace {L : ℝ} (ε : ℝ) (g : HSpace L) :
    Integrable (fun x ↦ fEps ε (g x)) (volume.restrict (Ioo (-L) L)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
  have hmeas : AEStronglyMeasurable (fun x ↦ fEps ε (g x)) (volume.restrict (Ioo (-L) L)) :=
    (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_id.pow 2))).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable g)
  have hg1 : Integrable g (volume.restrict (Ioo (-L) L)) :=
    (Lp.memLp g).integrable (by norm_num)
  refine Integrable.mono' ((integrableOn_const (C := |ε|) (by simp : volume (Ioo (-L) L) ≠ ⊤)).add
    hg1.norm) hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (fEps_nonneg ε (g x)), Pi.add_apply, Real.norm_eq_abs]
  exact fEps_le_abs_add_abs ε (g x)

/-- **Mosco convergence of integral `f^ε` functionals on `L²(-L, L)` (`Remark \ref{Rem.MG}`,
Fact 2)**: for `ε_n → 0`, `g ↦ ∫_{-L}^L f^{ε_n}(g) dx` Mosco-converges to `g ↦ ∫_{-L}^L |g| dx`. -/
theorem tendstoMosco_integralFEpsFunctional {L : ℝ} (hL : 0 < L)
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoMosco (fun n ↦ integralFEpsFunctional L (ε n)) (integralAbsFunctional L) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
  have hvol : (volume.restrict (Ioo (-L) L)).real univ = 2 * L := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hunif : ∀ n : ℕ, ∀ g : HSpace L,
      |(∫ x in Ioo (-L) L, fEps (ε n) (g x)) - (∫ x in Ioo (-L) L, |g x|)| ≤
        2 * L * |ε n| := by
    intro n g
    have hint1 := integrable_fEps_hSpace (ε n) g
    have hint2 : Integrable (fun x ↦ |g x|) (volume.restrict (Ioo (-L) L)) :=
      ((Lp.memLp g).integrable (by norm_num)).norm
    rw [← integral_sub hint1 hint2]
    calc |∫ x in Ioo (-L) L, (fEps (ε n) (g x) - (|g x|))|
        ≤ ∫ x in Ioo (-L) L, |fEps (ε n) (g x) - (|g x|)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioo (-L) L, |ε n| := by
          refine integral_mono_ae (hint1.sub hint2).abs
            (integrableOn_const (C := |ε n|) (by simp : volume (Ioo (-L) L) ≠ ⊤)) ?_
          filter_upwards with x
          have h1 : 0 ≤ fEps (ε n) (g x) - |g x| := sub_nonneg.2 (abs_le_fEps (ε n) (g x))
          rw [abs_of_nonneg h1]
          have h2 := fEps_sub_abs_le (abs_nonneg (ε n)) (g x)
          have heq : fEps |ε n| (g x) = fEps (ε n) (g x) := by simp [fEps_def, sq_abs]
          rwa [heq] at h2
      _ = 2 * L * |ε n| := by
          rw [MeasureTheory.integral_const, smul_eq_mul, hvol]
  have hlsc₀ : LowerSemicontinuous (integralAbsFunctional L) := by
    refine EReal.continuous_coe_iff.2 ?_ |>.lowerSemicontinuous
    refine Metric.continuous_iff.2 fun g δ hδ ↦ ?_
    let C : ℝ := Real.sqrt (2 * L) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨δ / C, div_pos hδ hC_pos, fun g' hg' ↦ ?_⟩
    have hint_g : Integrable (fun x ↦ |g x|) (volume.restrict (Ioo (-L) L)) :=
      ((Lp.memLp g).integrable (by norm_num)).norm
    have hint_g' : Integrable (fun x ↦ |g' x|) (volume.restrict (Ioo (-L) L)) :=
      ((Lp.memLp g').integrable (by norm_num)).norm
    rw [Real.dist_eq, ← integral_sub hint_g' hint_g]
    have h1 : |∫ x in Ioo (-L) L, (|g' x| - (|g x|))| ≤
        ∫ x in Ioo (-L) L, ‖(g' - g) x‖ := by
      refine (abs_integral_le_integral_abs).trans (integral_mono_ae
        (hint_g'.sub hint_g).abs ((Lp.memLp (g' - g)).integrable (by norm_num)).norm ?_)
      filter_upwards [Lp.coeFn_sub g' g] with x hx
      rw [hx, Pi.sub_apply, Real.norm_eq_abs]
      exact abs_abs_sub_abs_le_abs_sub (g' x) (g x)
    have h2 : ∫ x in Ioo (-L) L, ‖(g' - g) x‖ ≤ Real.sqrt (2 * L) * ‖g' - g‖ := by
      have hcs : eLpNorm (g' - g) 1 (volume.restrict (Ioo (-L) L)) ≤
          eLpNorm (g' - g) 2 (volume.restrict (Ioo (-L) L)) *
            (volume.restrict (Ioo (-L) L)) univ ^
              (1 / ENNReal.toReal 1 - 1 / ENNReal.toReal 2) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable (g' - g))
      have h1_eq : (eLpNorm (g' - g) 1 (volume.restrict (Ioo (-L) L))).toReal =
          ∫ x in Ioo (-L) L, ‖(g' - g) x‖ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g' - g)),
          integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g' - g))]
      rw [← h1_eq]
      have hconv := ENNReal.toReal_mono (by
        refine ENNReal.mul_ne_top ?_ ?_
        · exact (Lp.memLp (g' - g)).eLpNorm_ne_top
        · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)) hcs
      have hmeas_real : ((volume.restrict (Ioo (-L) L)) univ).toReal = 2 * L := hvol
      have hexp : (1 : ℝ) / ENNReal.toReal 1 - 1 / ENNReal.toReal 2 = 1 / 2 := by
        simp; norm_num
      rw [ENNReal.toReal_mul, ← Lp.norm_def, hexp, ← ENNReal.toReal_rpow, hmeas_real,
        ← Real.sqrt_eq_rpow, mul_comm] at hconv
      exact hconv
    have h3 : Real.sqrt (2 * L) * ‖g' - g‖ < δ := by
      rw [dist_eq_norm] at hg'
      have hlt : C * ‖g' - g‖ < δ := (lt_div_iff₀' hC_pos).1 hg'
      nlinarith [norm_nonneg (g' - g)]
    exact lt_of_le_of_lt (h1.trans h2) h3
  have hconv₀ : Convex ℝ {p : HSpace L × ℝ | integralAbsFunctional L p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, integralAbsFunctional, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have hpt : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        |(a • p₁ + b • p₂).1 x| ≤ a * |p₁.1 x| + b * |p₂.1 x| := by
      filter_upwards [Lp.coeFn_add (a • p₁.1) (b • p₂.1), Lp.coeFn_smul a p₁.1,
        Lp.coeFn_smul b p₂.1] with x hadd hsm1 hsm2
      change |(a • p₁.1 + b • p₂.1) x| ≤ _
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      calc |a * p₁.1 x + b * p₂.1 x| ≤ |a * p₁.1 x| + |b * p₂.1 x| := abs_add_le _ _
        _ = a * |p₁.1 x| + b * |p₂.1 x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hint_lhs : Integrable (fun x ↦ |(a • p₁ + b • p₂).1 x|)
        (volume.restrict (Ioo (-L) L)) :=
      ((Lp.memLp (a • p₁.1 + b • p₂.1)).integrable (by norm_num)).norm
    have hint1 : Integrable (fun x ↦ |p₁.1 x|) (volume.restrict (Ioo (-L) L)) :=
      ((Lp.memLp p₁.1).integrable (by norm_num)).norm
    have hint2 : Integrable (fun x ↦ |p₂.1 x|) (volume.restrict (Ioo (-L) L)) :=
      ((Lp.memLp p₂.1).integrable (by norm_num)).norm
    have hint_rhs : Integrable (fun x ↦ a * |p₁.1 x| + b * |p₂.1 x|)
        (volume.restrict (Ioo (-L) L)) :=
      (hint1.const_mul a).add (hint2.const_mul b)
    calc ∫ x in Ioo (-L) L, |(a • p₁ + b • p₂).1 x|
        ≤ ∫ x in Ioo (-L) L, (a * |p₁.1 x| + b * |p₂.1 x|) :=
          integral_mono_ae hint_lhs hint_rhs hpt
      _ = a * (∫ x in Ioo (-L) L, |p₁.1 x|) + b * (∫ x in Ioo (-L) L, |p₂.1 x|) := by
          rw [integral_add (hint1.const_mul a) (hint2.const_mul b),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ a * p₁.2 + b * p₂.2 := by nlinarith
  have hwlsc₀ : TauCeti.IsWeakSeqLowerSemicontinuous (integralAbsFunctional L) :=
    hlsc₀.isWeakSeqLowerSemicontinuous_of_convex_epigraph hconv₀
  have hdiff_zero : ∀ g : ℕ → HSpace L,
      Tendsto (fun n ↦ (∫ x in Ioo (-L) L, fEps (ε n) (g n x)) - (∫ x in Ioo (-L) L, |g n x|))
        atTop (𝓝 0) := by
    intro g
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 hε_lim).const_mul (2 * L))
    rw [Real.norm_eq_abs]
    exact hunif n (g n)
  refine TauCeti.tendstoMosco_iff.2 ⟨fun g u hu ↦ ?_, fun g ↦ ?_⟩
  · have hlim1 := TauCeti.isWeakSeqLowerSemicontinuous_iff.1 hwlsc₀ hu
    have hdiff_ereal : Tendsto
        (fun n ↦ (((∫ x in Ioo (-L) L, fEps (ε n) (u n x)) - (∫ x in Ioo (-L) L, |u n x|) : ℝ) :
          EReal)) atTop (𝓝 0) :=
      EReal.tendsto_coe.2 (hdiff_zero u)
    have heq : ∀ n : ℕ, integralFEpsFunctional L (ε n) (u n) =
        integralAbsFunctional L (u n) +
          (((∫ x in Ioo (-L) L, fEps (ε n) (u n x)) - (∫ x in Ioo (-L) L, |u n x|) : ℝ) :
            EReal) := fun n ↦ by
      simp only [integralFEpsFunctional, integralAbsFunctional, ← EReal.coe_add,
        add_sub_cancel]
    calc integralAbsFunctional L g
        ≤ liminf (fun n ↦ integralAbsFunctional L (u n)) atTop := hlim1
      _ = liminf (fun n ↦ integralAbsFunctional L (u n)) atTop +
            liminf (fun n ↦ (((∫ x in Ioo (-L) L, fEps (ε n) (u n x)) -
              (∫ x in Ioo (-L) L, |u n x|) : ℝ) : EReal)) atTop := by
          rw [hdiff_ereal.liminf_eq, add_zero]
      _ ≤ liminf (fun n ↦ integralAbsFunctional L (u n) +
            (((∫ x in Ioo (-L) L, fEps (ε n) (u n x)) -
              (∫ x in Ioo (-L) L, |u n x|) : ℝ) : EReal)) atTop :=
          EReal.le_liminf_add
      _ = liminf (fun n ↦ integralFEpsFunctional L (ε n) (u n)) atTop := by
          simp_rw [← heq]
  · refine ⟨fun _ ↦ g, tendsto_const_nhds, ?_⟩
    have hlim_g : Tendsto (fun n ↦ integralFEpsFunctional L (ε n) g) atTop
        (𝓝 (integralAbsFunctional L g)) := by
      simp only [integralFEpsFunctional, integralAbsFunctional]
      refine EReal.tendsto_coe.2 ?_
      have h0 : Tendsto
          (fun n ↦ (∫ x in Ioo (-L) L, |g x|) +
            ((∫ x in Ioo (-L) L, fEps (ε n) (g x)) - (∫ x in Ioo (-L) L, |g x|)))
          atTop (𝓝 ((∫ x in Ioo (-L) L, |g x|) + 0)) :=
        tendsto_const_nhds.add (hdiff_zero fun _ ↦ g)
      simpa only [add_sub_cancel, add_zero] using h0
    exact hlim_g.limsup_eq.le

private lemma ae_le_one_of_forall_setIntegral_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable f μ)
    (hset : ∀ s : Set ℝ, MeasurableSet s → ∫ x in s, f x ∂μ ≤ ∫ _ in s, (1 : ℝ) ∂μ) :
    ∀ᵐ x ∂μ, f x ≤ 1 := by
  let g : ℝ → ℝ := hf.aemeasurable.mk f
  have hg_meas : Measurable g := hf.aemeasurable.measurable_mk
  have hg_ae : f =ᵐ[μ] g := hf.aemeasurable.ae_eq_mk
  have hsub_null : ∀ n : ℕ, μ {x | 1 + 1 / ((n : ℝ) + 1) ≤ g x} = 0 := by
    intro n
    set s := {x | 1 + 1 / ((n : ℝ) + 1) ≤ g x}
    have hs_meas : MeasurableSet s := measurableSet_le measurable_const hg_meas
    by_contra hne
    have hpos : 0 < μ.real s := ENNReal.toReal_pos hne (measure_ne_top μ s)
    have hint_f : IntegrableOn f s μ := hf.integrableOn
    have hlow : ∫ _ in s, (1 + 1 / ((n : ℝ) + 1)) ∂μ ≤ ∫ x in s, f x ∂μ := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top μ s)) hint_f ?_
      filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem hs_meas] with x hfg hx
      rw [hfg]
      exact hx
    have hup := hset s hs_meas
    have hl_eval : ∫ _ in s, (1 + 1 / ((n : ℝ) + 1)) ∂μ = (1 + 1 / ((n : ℝ) + 1)) * μ.real s := by
      rw [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
        ← Measure.real_def, smul_eq_mul, mul_comm]
    have hu_eval : ∫ _ in s, (1 : ℝ) ∂μ = μ.real s := by
      rw [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
        ← Measure.real_def, smul_eq_mul, mul_one]
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 1) := div_pos one_pos (by positivity)
    nlinarith
  have hg_lt : ∀ n : ℕ, ∀ᵐ x ∂μ, g x < 1 + 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [ae_iff]
    simpa only [not_lt] using hsub_null n
  filter_upwards [hg_ae, ae_all_iff.2 hg_lt] with x hfg hxn
  rw [hfg]
  by_contra hgt
  push Not at hgt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
  have h1 := hxn n
  linarith

/-- **Weak `L²` closure of `(f^{ε_n})'(g_n)` into `Sgn(g₀)` (`\eqref{claim4-11}`)**:
if `ε_n > 0`, `ε_n → 0`, `g_n → g₀` strongly in `HSpace L`, and `(f^{ε_n})'(g_n) ⇀ ϖ^*` weakly in
`HSpace L`, then `ϖ^*(x) ∈ Sgn(g₀(x))` almost everywhere on `(-L, L)`. -/
theorem ae_mem_sgnSet_of_tendsto_fEpsDeriv {L : ℝ} (hL : 0 < L)
    {ε : ℕ → ℝ} (hε_pos : ∀ n : ℕ, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {g : ℕ → HSpace L} {g₀ : HSpace L} (hg_lim : Tendsto g atTop (𝓝 g₀))
    {wStar : ℕ → HSpace L} {varpi : HSpace L}
    (hw_ae : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ioo (-L) L), wStar n x = fEpsDeriv (ε n) (g n x))
    (hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ (HSpace L) (wStar n)) atTop
      (𝓝 (toWeakSpace ℝ (HSpace L) varpi))) :
    ∀ᵐ x ∂volume.restrict (Ioo (-L) L), varpi x ∈ sgnSet (g₀ x) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
  have hw_sub : ∀ n : ℕ,
      wStar n ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (integralFEpsFunctional L (ε n))
        (g n) := by
    intro n
    refine (TauCeti.mem_subdifferential_coe_iff (innerₗ (HSpace L))
      (fun z : HSpace L ↦ ∫ x in Ioo (-L) L, fEps (ε n) (z x))).2 fun z ↦ ?_
    simp only [innerₗ_apply_apply, inner_hSpace_eq_integral]
    have hint1 := integrable_fEps_hSpace (ε n) (g n)
    have hint2 : Integrable (fun x ↦ (z - g n) x * wStar n x)
        (volume.restrict (Ioo (-L) L)) :=
      ((Lp.memLp (z - g n)).integrable_mul (Lp.memLp (wStar n)))
    have hint3 := integrable_fEps_hSpace (ε n) z
    rw [← integral_add hint1 hint2]
    refine integral_mono_ae (hint1.add hint2) hint3 ?_
    filter_upwards [hw_ae n, Lp.coeFn_sub z (g n)] with x hx1 hx2
    rw [hx1, hx2, Pi.sub_apply, mul_comm]
    exact fEps_add_deriv_mul_sub_le (hε_pos n) (g n x) (z x)
  obtain ⟨hvarpi_sub, _⟩ := tendsto_subdifferential_of_tendstoMosco
    (fun z ↦ EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩
    (tendstoMosco_integralFEpsFunctional hL hε_lim)
    hw_sub hg_lim hw_weak
  have hsub_ineq : ∀ z : HSpace L,
      (∫ x in Ioo (-L) L, |g₀ x|) + (∫ x in Ioo (-L) L, (z - g₀) x * varpi x) ≤
        ∫ x in Ioo (-L) L, |z x| := by
    intro z
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ (HSpace L))
      (fun u : HSpace L ↦ ∫ x in Ioo (-L) L, |u x|)).1 hvarpi_sub z
    simpa only [innerₗ_apply_apply, inner_hSpace_eq_integral] using h1
  have habs_le_one : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |varpi x| ≤ 1 := by
    have hle_one : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), varpi x ≤ 1 := by
      refine ae_le_one_of_forall_setIntegral_le ((Lp.memLp varpi).integrable (by norm_num))
        fun s hs ↦ ?_
      have hind_mem : MemLp (s.indicator (fun _ : ℝ ↦ (1 : ℝ))) 2
          (volume.restrict (Ioo (-L) L)) :=
        memLp_two_of_ae_abs_le (aestronglyMeasurable_const.indicator hs) 1
          (ae_of_all _ fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
      let ind : HSpace L := toHSpace hind_mem
      have h1 := hsub_ineq (g₀ + ind)
      have hdiff : ∫ x in Ioo (-L) L, ((g₀ + ind) - g₀) x * varpi x =
          ∫ x in s, varpi x ∂volume.restrict (Ioo (-L) L) := by
        rw [add_sub_cancel_left, ← integral_indicator hs]
        refine integral_congr_ae ?_
        filter_upwards [toHSpace_ae_eq hind_mem] with x hx
        by_cases hx' : x ∈ s <;> simp [ind, hx, hx']
      have hnorm_le : ∫ x in Ioo (-L) L, |(g₀ + ind) x| ≤
          (∫ x in Ioo (-L) L, |g₀ x|) + ∫ x in s, (1 : ℝ) ∂volume.restrict (Ioo (-L) L) := by
        have hint_g : Integrable (fun x ↦ |g₀ x|) (volume.restrict (Ioo (-L) L)) :=
          ((Lp.memLp g₀).integrable (by norm_num)).norm
        have hint_i : Integrable (fun x ↦ s.indicator (fun _ : ℝ ↦ (1 : ℝ)) x)
            (volume.restrict (Ioo (-L) L)) :=
          (integrableOn_const (C := (1 : ℝ)) (by simp)).indicator hs
        rw [← integral_indicator hs, ← integral_add hint_g hint_i]
        refine integral_mono_ae ((Lp.memLp (g₀ + ind)).integrable (by norm_num)).norm
          (hint_g.add hint_i) ?_
        filter_upwards [Lp.coeFn_add g₀ ind, toHSpace_ae_eq hind_mem] with x hadd hind
        rw [hadd, Pi.add_apply, hind]
        calc |g₀ x + s.indicator (fun _ ↦ (1 : ℝ)) x|
            ≤ |g₀ x| + |s.indicator (fun _ ↦ (1 : ℝ)) x| := abs_add_le _ _
          _ = |g₀ x| + s.indicator (fun _ ↦ (1 : ℝ)) x := by
              by_cases hx' : x ∈ s <;> simp [hx']
      linarith
    have hge_neg_one : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), -1 ≤ varpi x := by
      have hneg_le : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), -varpi x ≤ 1 := by
        refine ae_le_one_of_forall_setIntegral_le ((Lp.memLp varpi).integrable (by norm_num)).neg
          fun s hs ↦ ?_
        have hind_mem : MemLp (s.indicator (fun _ : ℝ ↦ (1 : ℝ))) 2
            (volume.restrict (Ioo (-L) L)) :=
          memLp_two_of_ae_abs_le (aestronglyMeasurable_const.indicator hs) 1
            (ae_of_all _ fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
        let ind : HSpace L := toHSpace hind_mem
        have h1 := hsub_ineq (g₀ - ind)
        have hdiff : ∫ x in Ioo (-L) L, ((g₀ - ind) - g₀) x * varpi x =
            ∫ x in s, -varpi x ∂volume.restrict (Ioo (-L) L) := by
          rw [sub_sub_cancel_left, ← integral_indicator hs]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_neg ind, toHSpace_ae_eq hind_mem] with x hneg hind
          rw [hneg, Pi.neg_apply, hind]
          by_cases hx' : x ∈ s <;> simp [hx']
        have hnorm_le : ∫ x in Ioo (-L) L, |(g₀ - ind) x| ≤
            (∫ x in Ioo (-L) L, |g₀ x|) + ∫ x in s, (1 : ℝ) ∂volume.restrict (Ioo (-L) L) := by
          have hint_g : Integrable (fun x ↦ |g₀ x|) (volume.restrict (Ioo (-L) L)) :=
            ((Lp.memLp g₀).integrable (by norm_num)).norm
          have hint_i : Integrable (fun x ↦ s.indicator (fun _ : ℝ ↦ (1 : ℝ)) x)
              (volume.restrict (Ioo (-L) L)) :=
            (integrableOn_const (C := (1 : ℝ)) (by simp)).indicator hs
          rw [← integral_indicator hs, ← integral_add hint_g hint_i]
          refine integral_mono_ae ((Lp.memLp (g₀ - ind)).integrable (by norm_num)).norm
            (hint_g.add hint_i) ?_
          filter_upwards [Lp.coeFn_sub g₀ ind, toHSpace_ae_eq hind_mem] with x hsub hind
          rw [hsub, Pi.sub_apply, hind]
          calc |g₀ x - s.indicator (fun _ ↦ (1 : ℝ)) x|
              ≤ |g₀ x| + |s.indicator (fun _ ↦ (1 : ℝ)) x| := abs_sub _ _
            _ = |g₀ x| + s.indicator (fun _ ↦ (1 : ℝ)) x := by
                by_cases hx' : x ∈ s <;> simp [hx']
        linarith
      filter_upwards [hneg_le] with x hx
      linarith
    filter_upwards [hle_one, hge_neg_one] with x h1 h2
    exact abs_le.2 ⟨h2, h1⟩
  have hint_eq : ∫ x in Ioo (-L) L, (|g₀ x| - varpi x * g₀ x) = 0 := by
    have h2g := hsub_ineq ((2 : ℝ) • g₀)
    have h0g := hsub_ineq 0
    have heq2 : ∫ x in Ioo (-L) L, (((2 : ℝ) • g₀) - g₀) x * varpi x =
        ∫ x in Ioo (-L) L, varpi x * g₀ x := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((2 : ℝ) • g₀) g₀, Lp.coeFn_smul (2 : ℝ) g₀] with x h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
      ring
    have heq2_abs : ∫ x in Ioo (-L) L, |((2 : ℝ) • g₀) x| =
        2 * ∫ x in Ioo (-L) L, |g₀ x| := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (2 : ℝ) g₀] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_ofNat]
    have heq0 : ∫ x in Ioo (-L) L, ((0 : HSpace L) - g₀) x * varpi x =
        -∫ x in Ioo (-L) L, varpi x * g₀ x := by
      rw [← MeasureTheory.integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (0 : HSpace L) g₀, Lp.coeFn_zero ℝ 2
        (volume.restrict (Ioo (-L) L))] with x h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.zero_apply]
      ring
    have heq0_abs : ∫ x in Ioo (-L) L, |(0 : HSpace L) x| = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (-L) L))] with x hx
      rw [hx, Pi.zero_apply, abs_zero]
    rw [heq2, heq2_abs] at h2g
    rw [heq0, heq0_abs] at h0g
    have hint_g : Integrable (fun x ↦ |g₀ x|) (volume.restrict (Ioo (-L) L)) :=
      ((Lp.memLp g₀).integrable (by norm_num)).norm
    have hint_vg : Integrable (fun x ↦ varpi x * g₀ x) (volume.restrict (Ioo (-L) L)) :=
      (Lp.memLp varpi).integrable_mul (Lp.memLp g₀)
    rw [integral_sub hint_g hint_vg]
    linarith
  have hae_eq : (fun x ↦ |g₀ x| - varpi x * g₀ x) =ᵐ[volume.restrict (Ioo (-L) L)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).1 hint_eq
    · filter_upwards [habs_le_one] with x hx
      rw [Pi.zero_apply]
      have h1 : varpi x * g₀ x ≤ |g₀ x| := by
        calc varpi x * g₀ x ≤ |varpi x * g₀ x| := le_abs_self _
          _ = |varpi x| * |g₀ x| := abs_mul _ _
          _ ≤ 1 * |g₀ x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
          _ = |g₀ x| := one_mul _
      linarith
    · exact ((Lp.memLp g₀).integrable (by norm_num)).norm.sub
        ((Lp.memLp varpi).integrable_mul (Lp.memLp g₀))
  filter_upwards [habs_le_one, hae_eq] with x h1 h2
  rw [Pi.zero_apply, sub_eq_zero] at h2
  exact mem_sgnSet_iff.2 ⟨h1, h2.symm⟩

end MoscoClosure

end Papers.arxiv_2104_10417

end
