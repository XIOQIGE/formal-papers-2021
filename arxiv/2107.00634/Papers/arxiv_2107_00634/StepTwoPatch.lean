module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giesl, Sigurdur Hafstein, Stefan
   Suhr, "Existence of complete Lyapunov functions with prescribed orbital derivative",
   arXiv:2107.00634 (v1), https://arxiv.org/abs/2107.00634. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Dynamics.Flow.CompleteLyapunov.Basic
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2107_00634.FlowBox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth Monotone Cutoffs and Step 2 Implicit-Function Flow-Box Patches

This module constructs the smooth one-dimensional monotone transition functions and the local
implicit-function level-set patches in flow-box coordinates used in the single-flow-box
modification argument on open subsets $U \subseteq \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`),
proved under standard Lean axioms:

1. **Smooth one-dimensional monotone transition functions (`smoothCutoffIcc`)**:
   $C^\infty$ monotone interpolation from $0$ on $(-\infty, a]$ to $1$ on $[b, \infty)$ built from
   `Real.smoothTransition`, with nonnegativity, monotonicity, and derivative bounds.
2. **Ambient smooth bump cutoffs and Step 2 local level-set graph construction
   (`exists_contDiff_ambient_cutoff`, `exists_step2_local_patch_coords`)**:
   given $(t_0, q_0) \in [-3/2, -5/4] \times \overline{W_s}$ with $\Phi_{t_0}(q_0) \in U_M$ where
   $\dot{\tau}_X \equiv -1$, applies the one-dimensional $C^l$ implicit function theorem to solve
   $\tau(\Phi_{\phi_p(q)}(q)) = \tau(\Phi_{t_0}(q_0))$ on an open neighborhood $B_p$ of $q_0$ and
   glues $\tau$ for $t \le \phi_p(q)$ to affine unit-rate decrease for $t \ge \phi_p(q)$ while
   maintaining $C^l$ regularity across $t = \phi_p(q)$.

## Main declarations

* `Papers.arxiv_2107_00634.smoothCutoffIcc`
* `Papers.arxiv_2107_00634.exists_contDiff_ambient_cutoff`
* `Papers.arxiv_2107_00634.exists_step2_local_patch_coords`

## Source correspondence

* Source preprint: `arXiv:2107.00634v1`, Section 3 (``), Step 2 of the proof of
  Lemma `\ref{L1}` (lines 486–626): `exists_step2_local_patch_coords`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Metric Real Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2107_00634

/-! ### 1. Smooth 1D monotone cutoffs -/

section CutoffHelpers

/-- Smooth monotone cutoff equal to $0$ on $(-\infty, a]$ and $1$ on $[b, \infty)$ for $a < b$. -/
def smoothCutoffIcc (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

/-- Pointwise unfolding formula for `smoothCutoffIcc`. -/
@[simp]
lemma smoothCutoffIcc_apply (a b t : ℝ) :
    smoothCutoffIcc a b t = Real.smoothTransition ((t - a) / (b - a)) := by rfl

/-- Unapplied unfolding formula for `smoothCutoffIcc`. -/
lemma smoothCutoffIcc_def (a b : ℝ) :
    smoothCutoffIcc a b = fun t ↦ Real.smoothTransition ((t - a) / (b - a)) := by rfl

/-- Smoothness ($C^\infty$) of `smoothCutoffIcc a b`. -/
lemma smoothCutoffIcc_contDiff (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothCutoffIcc a b) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (b - a))

/-- `smoothCutoffIcc a b t = 0` for $t \le a$ when $a < b$. -/
lemma smoothCutoffIcc_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    smoothCutoffIcc a b t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le

/-- `smoothCutoffIcc a b t = 1` for $b \le t$ when $a < b$. -/
lemma smoothCutoffIcc_one_of_le {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    smoothCutoffIcc a b t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (sub_pos.mpr hab)]
  linarith

/-- Nonnegativity of `smoothCutoffIcc a b`. -/
lemma smoothCutoffIcc_nonneg (a b t : ℝ) : 0 ≤ smoothCutoffIcc a b t :=
  Real.smoothTransition.nonneg _

/-- Upper bound `smoothCutoffIcc a b t ≤ 1`. -/
lemma smoothCutoffIcc_le_one (a b t : ℝ) : smoothCutoffIcc a b t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Monotonicity of `smoothCutoffIcc a b` when $a < b$. -/
lemma smoothCutoffIcc_monotone {a b : ℝ} (hab : a < b) :
    Monotone (smoothCutoffIcc a b) := by
  intro t₁ t₂ ht
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (sub_le_sub_right ht a) (sub_pos.mpr hab).le

/-- Nonnegativity of the derivative of `smoothCutoffIcc a b` when $a < b$. -/
lemma smoothCutoffIcc_deriv_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) :
    0 ≤ deriv (smoothCutoffIcc a b) t :=
  (smoothCutoffIcc_monotone hab).deriv_nonneg

/-- Vanishing of `deriv (smoothCutoffIcc a b)` strictly below $a$. -/
lemma smoothCutoffIcc_deriv_eq_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t < a) :
    deriv (smoothCutoffIcc a b) t = 0 := by
  have hev : smoothCutoffIcc a b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
      smoothCutoffIcc_zero_of_le hab (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

/-- Vanishing of `deriv (smoothCutoffIcc a b)` strictly above $b$. -/
lemma smoothCutoffIcc_deriv_eq_zero_of_ge {a b t : ℝ} (hab : a < b) (ht : b < t) :
    deriv (smoothCutoffIcc a b) t = 0 := by
  have hev : smoothCutoffIcc a b =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      smoothCutoffIcc_one_of_le hab (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

/-- Differentiability of `smoothCutoffIcc a b`. -/
lemma differentiable_smoothCutoffIcc (a b : ℝ) : Differentiable ℝ (smoothCutoffIcc a b) :=
  (smoothCutoffIcc_contDiff a b).differentiable (by simp)

end CutoffHelpers

/-! ### 2. Flow-box coordinates and Step 2 local level-set graph construction -/

section FlowBoxModHelpers

variable {n : ℕ}

/-- Smooth ambient cutoff equal to $1$ on a closed set $C$ and supported in an open set $O$. -/
theorem exists_contDiff_ambient_cutoff
    {C O : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ ν : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ν ∧ (∀ x, 0 ≤ ν x ∧ ν x ≤ 1) ∧ support ν = O ∧
      (∀ x, x ∈ C ↔ ν x = 1) := by
  obtain ⟨ν, hν_cd, hν_range, hν_supp, hν_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hO hC hCO
  exact ⟨ν, hν_cd, fun x ↦ hν_range (mem_range_self x), hν_supp, hν_one⟩

/-- Local implicit-function level-set patch around a point $(t_0, q_0)$ in flow-box coordinates
belonging to the collar $[-3/2, -5/4] \times \overline{W_s}$ where $\dot{\tau}_X \equiv -1$ on a
neighborhood $U_M$: produces an open ball $B_p$ around $q_0$ in $\mathbb{R}^n$, a $C^l$ graph
$\phi_p : \mathbb{R}^n \to \mathbb{R}$ taking values in $(-7/4, -1)$ on $B_p$, and a $C^l$
function $\sigma_p$ on `flowTube` that agrees with $\tau$ for $t \le \phi_p(q)$, equals
$\tau(\Phi_{\phi_p(q)}(q)) - (t - \phi_p(q))$ for $t \ge \phi_p(q)$, and satisfies
$\partial_t (\sigma_p \circ \Phi)(t, q) < 0$ everywhere and $\equiv -1$ on $t \ge \phi_p(q)$ as
well as on $U_M$. -/
theorem exists_step2_local_patch_coords {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ₀ τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ₀_cd : ContDiffOn ℝ l τ₀ U)
    (hneg₀ : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ₀ p < 0)
    (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsLevelSection U X τ₀ s W)
    {U_M : Set (EuclideanSpace ℝ (Fin n))} (hU_M_open : IsOpen U_M)
    (hU_M_orb : ∀ p ∈ U_M, Dynamics.orbitalDeriv X τ p = -1)
    {t₀ : ℝ} {q₀ : EuclideanSpace ℝ (Fin n)}
    (ht₀ : t₀ ∈ Icc (-3 / 2 : ℝ) (-5 / 4)) (hq₀ : q₀ ∈ closure W)
    (htq₀_U_M : ODE.localFlow U X t₀ q₀ ∈ U_M) :
    ∃ (B_p : Set (EuclideanSpace ℝ (Fin n))) (φ_p : EuclideanSpace ℝ (Fin n) → ℝ)
      (σ_p : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen B_p ∧ q₀ ∈ B_p ∧
      ContDiffOn ℝ l φ_p B_p ∧
      (∀ q ∈ B_p, φ_p q ∈ Ioo (-7 / 4 : ℝ) (-1)) ∧
      (∀ q ∈ B_p, q ∈ levelHyperSurface U X τ₀ s →
        ODE.localFlow U X (φ_p q) q ∈ U_M) ∧
      ContDiffOn ℝ l σ_p (flowTube U X τ₀ s ∩ flowBoxProj U X τ₀ s ⁻¹' B_p) ∧
      (∀ x ∈ flowTube U X τ₀ s, flowBoxProj U X τ₀ s x ∈ B_p →
        (flowBoxTime U X τ₀ s x ≤ φ_p (flowBoxProj U X τ₀ s x) → σ_p x = τ x) ∧
        (φ_p (flowBoxProj U X τ₀ s x) ≤ flowBoxTime U X τ₀ s x →
          σ_p x =
            τ (ODE.localFlow U X (φ_p (flowBoxProj U X τ₀ s x)) (flowBoxProj U X τ₀ s x)) -
              flowBoxTime U X τ₀ s x + φ_p (flowBoxProj U X τ₀ s x)) ∧
        Dynamics.orbitalDeriv X σ_p x < 0 ∧
        (φ_p (flowBoxProj U X τ₀ s x) ≤ flowBoxTime U X τ₀ s x →
          Dynamics.orbitalDeriv X σ_p x = -1) ∧
        (x ∈ U_M → Dynamics.orbitalDeriv X σ_p x = -1)) := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hτ₀_1 : ContDiffOn ℝ 1 τ₀ U := hτ₀_cd.of_le (by exact_mod_cast hl)
  have hτ1 : ContDiffOn ℝ 1 τ U := hτ.of_le (by exact_mod_cast hl)
  have hτ_diff : DifferentiableOn ℝ τ U := hτ1.differentiableOn one_ne_zero
  have hl_ne : (l : ℕ∞ω) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hl).ne'
  have hq₀_lvl : q₀ ∈ levelHyperSurface U X τ₀ s :=
    hW.closure_subset_levelHyperSurface hτ₀_1 hq₀
  obtain ⟨hq₀U, _, hq₀R⟩ := mem_levelHyperSurface_iff.mp hq₀_lvl
  let x₀ : EuclideanSpace ℝ (Fin n) := ODE.localFlow U X t₀ q₀
  let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ τ (ODE.localFlow U X p.2 p.1)
  have hΦ_swap : ContDiffOn ℝ l
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ODE.localFlow U X p.2 p.1) (U ×ˢ Set.univ) :=
    (hc.contDiffOn_localFlow hl hU hX).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun _ hp ↦ ⟨trivial, hp.1⟩
  have hF_cd : ContDiffOn ℝ l F (U ×ˢ Set.univ) :=
    hτ.comp hΦ_swap fun p hp ↦ hc.localFlow_mem p.2 hp.1
  have hF_at : ContDiffAt ℝ l F (q₀, t₀) :=
    hF_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hq₀U, trivial⟩)
  let L : ℝ →L[ℝ] ℝ :=
    fderiv ℝ F (q₀, t₀) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hinr : HasFDerivAt (fun u : ℝ ↦ (q₀, u))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ) t₀ := by
    have hadd := (hasFDerivAt_const (q₀, (0 : ℝ)) t₀).add
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
    have hzero : (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) +
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ =
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ := zero_add _
    rw [hzero] at hadd
    exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  have hd₁ : HasDerivAt (fun u : ℝ ↦ F (q₀, u)) (L 1) t₀ :=
    ((hF_at.differentiableAt hl_ne).hasFDerivAt.comp t₀ hinr).hasDerivAt
  have hd₂ : HasDerivAt (fun u : ℝ ↦ F (q₀, u)) (Dynamics.orbitalDeriv X τ x₀) t₀ := by
    simpa [F, x₀] using ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
      ((ODE.isCompleteOn_iff.mp hc) q₀ hq₀U t₀)
  have hx₀_diff : x₀ ∈ U \ ODE.chainRecurrentSetOn U X := by
    refine ⟨hc.localFlow_mem t₀ hq₀U, fun hR ↦ hq₀R ?_⟩
    exact (ODE.localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn hU hX1 hc t₀ hq₀U).mp hR
  have hL1_ne : L 1 ≠ 0 := by
    rw [hd₁.unique hd₂]
    exact (hneg x₀ hx₀_diff).ne
  have hinv : L.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_ <;> (ext; simp [inv_mul_cancel₀ hL1_ne])
  let hStrictF : HasStrictFDerivAt F (fderiv ℝ F (q₀, t₀)) (q₀, t₀) :=
    hF_at.hasStrictFDerivAt_fderiv hl_ne
  let Φ_imp := hStrictF.implicitFunctionDataOfProdDomain (by simpa [L] using hinv)
  let G_imp := Φ_imp.toOpenPartialHomeomorph
  let φ_p : EuclideanSpace ℝ (Fin n) → ℝ := hF_at.implicitFunction hl_ne hinv
  have hφ_cd : ContDiffAt ℝ l φ_p q₀ := hF_at.contDiffAt_implicitFunction hl_ne hinv
  have hφ_q₀ : φ_p q₀ = t₀ := hF_at.implicitFunction_apply_self hl_ne hinv
  have hφ_eq : ∀ᶠ q in 𝓝 q₀, F (q, φ_p q) = F (q₀, t₀) :=
    hF_at.eventually_apply_implicitFunction hl_ne hinv
  have hφ_mem : ∀ᶠ q in 𝓝 q₀, φ_p q ∈ Ioo (-7 / 4 : ℝ) (-1) := by
    have ht₀_mem : t₀ ∈ Ioo (-7 / 4 : ℝ) (-1) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have htend : Tendsto φ_p (𝓝 q₀) (𝓝 t₀) := by
      rw [← hφ_q₀]
      exact hφ_cd.continuousAt.tendsto
    exact htend.eventually (isOpen_Ioo.mem_nhds ht₀_mem)
  have hφ_UM : ∀ᶠ q in 𝓝 q₀, ODE.localFlow U X (φ_p q) q ∈ U_M := by
    have hcont_flow : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ODE.localFlow U X p.1 p.2) (t₀, q₀) :=
      ((hc.contDiffOn_localFlow hl hU hX).continuousOn.continuousAt
        ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hq₀U⟩))
    have hpair : ContinuousAt (fun q ↦ (φ_p q, q)) q₀ := hφ_cd.continuousAt.prodMk continuousAt_id
    have hcont_comp : ContinuousAt (fun q ↦ ODE.localFlow U X (φ_p q) q) q₀ :=
      ContinuousAt.comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ODE.localFlow U X p.1 p.2) (f := fun q ↦ (φ_p q, q))
        (by simpa [hφ_q₀] using hcont_flow) hpair
    have hval : ODE.localFlow U X (φ_p q₀) q₀ = x₀ := by rw [hφ_q₀]
    exact hcont_comp.tendsto.eventually (hU_M_open.mem_nhds (by rwa [hval]))
  have hG_pt_eq : Φ_imp.pt = (q₀, t₀) :=
    HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain _ _
  have hq₀_in_target : (F (q₀, t₀), q₀) ∈ G_imp.target := by
    simpa [G_imp, Φ_imp] using Φ_imp.map_pt_mem_toOpenPartialHomeomorph_target
  have hG_source_open : IsOpen G_imp.source := G_imp.open_source
  have hG_target_open : IsOpen G_imp.target := G_imp.open_target
  have hG_coe : (G_imp : EuclideanSpace ℝ (Fin n) × ℝ → ℝ × EuclideanSpace ℝ (Fin n)) =
      fun p ↦ (F p, p.1) := by
    funext p
    change Φ_imp.toOpenPartialHomeomorph p = (F p, p.1)
    rw [ImplicitFunctionData.toOpenPartialHomeomorph_apply]
    simp [Φ_imp]
  have hG_cd : ContDiffOn ℝ l G_imp (U ×ˢ Set.univ) := by
    rw [hG_coe]
    exact hF_cd.prodMk contDiff_fst.contDiffOn
  have hG_at_inv : (fderiv ℝ G_imp (q₀, t₀)).IsInvertible := by
    simpa [G_imp, hG_pt_eq] using Φ_imp.isInvertible_fderiv_prodFun
  have hG_cont_deriv : ContinuousAt (fderiv ℝ G_imp) (q₀, t₀) :=
    (hG_cd.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ)
      (by exact_mod_cast hl)).continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hq₀U, trivial⟩)
  have hG_inv_nhds : ∀ᶠ z in 𝓝 (q₀, t₀),
      z ∈ (U ×ˢ Set.univ) ∩ G_imp.source ∧ (fderiv ℝ G_imp z).IsInvertible := by
    have hinv_open : {L' : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) |
        L'.IsInvertible} ∈ 𝓝 (fderiv ℝ G_imp (q₀, t₀)) := by
      rcases hG_at_inv with ⟨e, he⟩
      rw [← he]
      exact e.nhds
    have hpt_src : (q₀, t₀) ∈ G_imp.source := by
      rw [← hG_pt_eq]
      exact Φ_imp.pt_mem_toOpenPartialHomeomorph_source
    have hdom_nhds : ∀ᶠ z in 𝓝 (q₀, t₀), z ∈ (U ×ˢ Set.univ) ∩ G_imp.source :=
      Filter.eventually_of_mem
        (inter_mem ((hU.prod isOpen_univ).mem_nhds ⟨hq₀U, trivial⟩)
          (hG_source_open.mem_nhds hpt_src))
        fun _ h ↦ h
    exact hdom_nhds.and (hG_cont_deriv.tendsto.eventually hinv_open)
  have hsymm_q₀ : G_imp.symm (F (q₀, t₀), q₀) = (q₀, t₀) := by
    have hpt_src : (q₀, t₀) ∈ G_imp.source := by
      rw [← hG_pt_eq]
      exact Φ_imp.pt_mem_toOpenPartialHomeomorph_source
    have hval : G_imp (q₀, t₀) = (F (q₀, t₀), q₀) := by simp [hG_coe]
    rw [← hval]
    exact G_imp.left_inv hpt_src
  have hsymm_nhds : ∀ᶠ y in 𝓝 (F (q₀, t₀), q₀),
      y ∈ G_imp.target ∧ ContDiffAt ℝ l G_imp.symm y := by
    have htend_symm : Tendsto G_imp.symm (𝓝 (F (q₀, t₀), q₀)) (𝓝 (q₀, t₀)) := by
      have hc_symm := (G_imp.continuousAt_symm hq₀_in_target).tendsto
      rwa [hsymm_q₀] at hc_symm
    filter_upwards [hG_target_open.mem_nhds hq₀_in_target,
      htend_symm.eventually hG_inv_nhds] with y hy_t hy_z
    rcases hy_z with ⟨⟨hz_U, -⟩, ⟨e, he⟩⟩
    have hz_cd : ContDiffAt ℝ l G_imp (G_imp.symm y) :=
      hG_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz_U)
    have hz_diff : HasFDerivAt G_imp (e : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin n)) (G_imp.symm y) := by
      rw [he]
      exact (hz_cd.differentiableAt hl_ne).hasFDerivAt
    exact ⟨hy_t, G_imp.contDiffAt_symm hy_t hz_diff hz_cd⟩
  obtain ⟨W_y, hW_y_mem, hW_y_open, hW_y_pt⟩ := _root_.mem_nhds_iff.mp hsymm_nhds
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := {q | (F (q₀, t₀), q) ∈ W_y}
  have hB₁_open : IsOpen B₁ :=
    (continuous_const.prodMk continuous_id).isOpen_preimage W_y hW_y_open
  have hq₀B₁ : q₀ ∈ B₁ := hW_y_pt
  have hφ_eq_symm : ∀ q : EuclideanSpace ℝ (Fin n),
      φ_p q = (G_imp.symm (F (q₀, t₀), q)).2 := by
    intro q
    simp [φ_p, ContDiffAt.implicitFunction_def,
      HasStrictFDerivAt.implicitFunctionOfProdDomain_def,
      Φ_imp, G_imp, ImplicitFunctionData.implicitFunction_apply]
  have hB₁_cd' : ContDiffOn ℝ l φ_p B₁ := by
    have hfun : φ_p = fun q' : EuclideanSpace ℝ (Fin n) ↦
        (G_imp.symm (F (q₀, t₀), q')).2 := funext hφ_eq_symm
    rw [hfun]
    intro q hq
    have hsymm_at : ContDiffAt ℝ l G_imp.symm (F (q₀, t₀), q) := (hW_y_mem hq).2
    have hcomp : ContDiffAt ℝ l (fun q' : EuclideanSpace ℝ (Fin n) ↦
        (G_imp.symm (F (q₀, t₀), q')).2) q :=
      contDiffAt_snd.comp _ (hsymm_at.comp q (contDiffAt_const.prodMk contDiffAt_id))
    exact hcomp.contDiffWithinAt
  have hnhds_all : (B₁ ∩ U) ∩ {q | F (q, φ_p q) = F (q₀, t₀) ∧ φ_p q ∈ Ioo (-7 / 4 : ℝ) (-1) ∧
      ODE.localFlow U X (φ_p q) q ∈ U_M} ∈ 𝓝 q₀ :=
    inter_mem (inter_mem (hB₁_open.mem_nhds hq₀B₁) (hU.mem_nhds hq₀U))
      (hφ_eq.and (hφ_mem.and hφ_UM))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds_all
  let B_p : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball q₀ r
  have hB_open : IsOpen B_p := Metric.isOpen_ball
  have hq₀_Bp : q₀ ∈ B_p := Metric.mem_ball_self hr_pos
  have hBp_B₁ : B_p ⊆ B₁ := fun q hq ↦ (hr_sub hq).1.1
  have hBp_U : B_p ⊆ U := fun q hq ↦ (hr_sub hq).1.2
  have hBp_Ioo : ∀ q ∈ B_p, φ_p q ∈ Ioo (-7 / 4 : ℝ) (-1) := fun q hq ↦ (hr_sub hq).2.2.1
  have hBp_UM : ∀ q ∈ B_p, ODE.localFlow U X (φ_p q) q ∈ U_M := fun q hq ↦ (hr_sub hq).2.2.2
  let tCoord := flowBoxTime U X τ₀ s
  let qCoord := flowBoxProj U X τ₀ s
  let σ_p : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if tCoord x ≤ φ_p (qCoord x) then τ x
    else τ (ODE.localFlow U X (φ_p (qCoord x)) (qCoord x)) - tCoord x + φ_p (qCoord x)
  have hagree_near : ∀ q ∈ B_p, ∃ ε > 0, ∃ r_q > 0,
      Metric.ball q r_q ⊆ B_p ∧
      ∀ q' ∈ Metric.ball q r_q, ∀ u ∈ Ioo (φ_p q' - ε) (φ_p q' + ε),
        ODE.localFlow U X u q' ∈ U_M ∧
        τ (ODE.localFlow U X u q') =
          τ (ODE.localFlow U X (φ_p q') q') - u + φ_p q' := by
    intro q hq
    have hq_UM : ODE.localFlow U X (φ_p q) q ∈ U_M := hBp_UM q hq
    have hcont_fl : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ODE.localFlow U X p.1 p.2) (φ_p q, q) :=
      ((hc.contDiffOn_localFlow hl hU hX).continuousOn.continuousAt
        ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hBp_U hq⟩))
    have hpre_UM : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ODE.localFlow U X p.1 p.2) ⁻¹' U_M ∈ 𝓝 (φ_p q, q) :=
      hcont_fl.tendsto.eventually (hU_M_open.mem_nhds hq_UM)
    rw [nhds_prod_eq] at hpre_UM
    obtain ⟨I₁, hI₁_mem, V₁, hV₁_mem, hIV_sub⟩ := Filter.mem_prod_iff.mp hpre_UM
    obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hI₁_mem
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (inter_mem hV₁_mem (hB_open.mem_nhds hq))
    have hφ_cont : ContinuousAt φ_p q :=
      (hB₁_cd'.contDiffAt (hB₁_open.mem_nhds (hBp_B₁ hq))).continuousAt
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hφ_cont.tendsto.eventually (Metric.ball_mem_nhds (φ_p q) (half_pos hε₁_pos)))
    refine ⟨ε₁ / 2, half_pos hε₁_pos, min r₁ r₂, lt_min hr₁_pos hr₂_pos,
      fun q' hq' ↦ (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hq')).2,
      fun q' hq' u hu ↦ ?_⟩
    have hq'₁ : q' ∈ V₁ := (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hq')).1
    have hq'U : q' ∈ U := hBp_U (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hq')).2
    have hφ_dist : dist (φ_p q') (φ_p q) < ε₁ / 2 :=
      hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hq')
    have hseg_UM : ∀ v ∈ Icc (min (φ_p q') u) (max (φ_p q') u),
        ODE.localFlow U X v q' ∈ U_M := by
      intro v hv
      have hmem_pre : (v, q') ∈ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          ODE.localFlow U X p.1 p.2) ⁻¹' U_M := by
        apply hIV_sub
        refine ⟨hε₁_sub ?_, hq'₁⟩
        rw [Metric.mem_ball]
        have hu_dist : |u - φ_p q'| < ε₁ / 2 :=
          abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hv_dist : |v - φ_p q'| ≤ |u - φ_p q'| := by
          rcases le_total (φ_p q') u with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hv
            rw [abs_of_nonneg (sub_nonneg.mpr hv.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hv.2]
          · rw [min_eq_right hle, max_eq_left hle] at hv
            rw [abs_sub_comm v (φ_p q'), abs_sub_comm u (φ_p q'),
              abs_of_nonneg (sub_nonneg.mpr hv.2), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hv.1]
        calc dist v (φ_p q) ≤ dist v (φ_p q') + dist (φ_p q') (φ_p q) := dist_triangle _ _ _
          _ = |v - φ_p q'| + dist (φ_p q') (φ_p q) := by rw [Real.dist_eq]
          _ < ε₁ / 2 + ε₁ / 2 := add_lt_add (hv_dist.trans_lt hu_dist) hφ_dist
          _ = ε₁ := add_halves ε₁
      exact hmem_pre
    have hmem_UM : ODE.localFlow U X u q' ∈ U_M :=
      hseg_UM u ⟨min_le_right _ _, le_max_right _ _⟩
    refine ⟨hmem_UM, ?_⟩
    let ψ : ℝ → ℝ := fun v ↦ τ (ODE.localFlow U X v q') + v
    let a : ℝ := min (φ_p q') u
    let b : ℝ := max (φ_p q') u
    have hderiv_ψ : ∀ v ∈ Icc a b, HasDerivAt ψ 0 v := by
      intro v hv
      have hd := ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
        ((ODE.isCompleteOn_iff.mp hc) q' hq'U v)
      rw [hU_M_orb _ (hseg_UM v hv)] at hd
      exact (hd.add (hasDerivAt_id v)).congr_deriv (by ring)
    have hconst_ψ : ∀ v ∈ Icc a b, ψ v = ψ (φ_p q') := by
      have hmono1 : MonotoneOn ψ (Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun v hv ↦ (hderiv_ψ v hv).continuousAt.continuousWithinAt)
          (fun v hv ↦ (hderiv_ψ v (interior_subset hv)).differentiableAt.differentiableWithinAt)
          (fun v hv ↦ by rw [(hderiv_ψ v (interior_subset hv)).deriv])
      have hmono2 : AntitoneOn ψ (Icc a b) :=
        antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (fun v hv ↦ (hderiv_ψ v hv).continuousAt.continuousWithinAt)
          (fun v hv ↦ (hderiv_ψ v (interior_subset hv)).differentiableAt.differentiableWithinAt)
          (fun v hv ↦ by rw [(hderiv_ψ v (interior_subset hv)).deriv])
      intro v hv
      rcases le_total v (φ_p q') with hle | hle
      · exact le_antisymm
          (hmono1 hv ⟨min_le_left _ _, le_max_left _ _⟩ hle)
          (hmono2 hv ⟨min_le_left _ _, le_max_left _ _⟩ hle)
      · exact le_antisymm
          (hmono2 ⟨min_le_left _ _, le_max_left _ _⟩ hv hle)
          (hmono1 ⟨min_le_left _ _, le_max_left _ _⟩ hv hle)
    have hval := hconst_ψ u ⟨min_le_right _ _, le_max_right _ _⟩
    dsimp only [ψ] at hval
    linarith
  have hflow_q_cd : ContDiffOn ℝ l (fun q : EuclideanSpace ℝ (Fin n) ↦
      τ (ODE.localFlow U X (φ_p q) q)) B_p := by
    have hpair : ContDiffOn ℝ l (fun q ↦ (φ_p q, q)) B_p :=
      (hB₁_cd'.mono hBp_B₁).prodMk contDiffOn_id
    have hfl : ContDiffOn ℝ l (fun q ↦ ODE.localFlow U X (φ_p q) q) B_p :=
      (hc.contDiffOn_localFlow hl hU hX).comp hpair fun q hq ↦ ⟨trivial, hBp_U hq⟩
    exact hτ.comp hfl fun q hq ↦ hc.localFlow_mem (φ_p q) (hBp_U hq)
  let tailFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    τ (ODE.localFlow U X (φ_p (qCoord x)) (qCoord x)) - tCoord x + φ_p (qCoord x)
  have hopen_tube : IsOpen (flowTube U X τ₀ s) := isOpen_flowTube hl hU hX hc hτ₀_cd hneg₀ s
  have ht_cd : ContDiffOn ℝ l tCoord (flowTube U X τ₀ s) :=
    contDiffOn_flowBoxTime hl hU hX hc hτ₀_cd hneg₀ s
  have hq_cd : ContDiffOn ℝ l qCoord (flowTube U X τ₀ s) :=
    contDiffOn_flowBoxProj hl hU hX hc hτ₀_cd hneg₀ s
  let D : Set (EuclideanSpace ℝ (Fin n)) := flowTube U X τ₀ s ∩ qCoord ⁻¹' B_p
  have hD_open : IsOpen D :=
    hq_cd.continuousOn.isOpen_inter_preimage hopen_tube hB_open
  have htail_cd : ContDiffOn ℝ l tailFn D := by
    have h1 : ContDiffOn ℝ l
        (fun x ↦ τ (ODE.localFlow U X (φ_p (qCoord x)) (qCoord x))) D :=
      hflow_q_cd.comp (hq_cd.mono inter_subset_left) fun _ hx ↦ hx.2
    have h2 : ContDiffOn ℝ l tCoord D := ht_cd.mono inter_subset_left
    have h3 : ContDiffOn ℝ l (fun x ↦ φ_p (qCoord x)) D :=
      (hB₁_cd'.mono hBp_B₁).comp (hq_cd.mono inter_subset_left) fun _ hx ↦ hx.2
    exact (h1.sub h2).add h3
  have hσ_cd : ContDiffOn ℝ l σ_p D := by
    intro x hx
    rcases hx with ⟨hx_tube, hx_Bp⟩
    have hxU : x ∈ U := (flowTube_subset hl hU hX hc τ₀ s hx_tube).1
    rcases lt_trichotomy (tCoord x) (φ_p (qCoord x)) with hlt | heq | hgt
    · have hcont_diff : ContinuousAt (fun y ↦ tCoord y - φ_p (qCoord y)) x := by
        have ht_at := (ht_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
        have hq_at := (hq_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
        have hφ_at := (hB₁_cd'.contDiffAt (hB₁_open.mem_nhds (hBp_B₁ hx_Bp))).continuousAt
        exact ht_at.sub (hφ_at.comp hq_at)
      have hev_lt : ∀ᶠ y in 𝓝 x, tCoord y ≤ φ_p (qCoord y) := by
        have hneg0 : tCoord x - φ_p (qCoord x) < 0 := sub_neg.mpr hlt
        exact (hcont_diff.tendsto.eventually (Iio_mem_nhds hneg0)).mono fun y hy ↦
          sub_nonpos.mp (le_of_lt hy)
      have hev_eq : σ_p =ᶠ[𝓝 x] τ :=
        hev_lt.mono fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)
      exact ((hτ.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq hev_eq).contDiffWithinAt
    · obtain ⟨ε, hε, r_q, hr_q, _, hagree⟩ := hagree_near (qCoord x) hx_Bp
      have hq_at := (hq_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
      have ht_at := (ht_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
      have hφ_at : ContinuousAt (fun y ↦ φ_p (qCoord y)) x :=
        (hB₁_cd'.contDiffAt (hB₁_open.mem_nhds (hBp_B₁ hx_Bp))).continuousAt.comp hq_at
      have hball_q : ∀ᶠ y in 𝓝 x, qCoord y ∈ Metric.ball (qCoord x) r_q :=
        hq_at.tendsto.eventually (Metric.ball_mem_nhds (qCoord x) hr_q)
      have hclose_t : ∀ᶠ y in 𝓝 x,
          tCoord y ∈ Ioo (φ_p (qCoord y) - ε) (φ_p (qCoord y) + ε) := by
        have hdiff_at : ContinuousAt (fun y ↦ tCoord y - φ_p (qCoord y)) x := ht_at.sub hφ_at
        have hval0 : tCoord x - φ_p (qCoord x) = 0 := sub_eq_zero.mpr heq
        have hev0 := hdiff_at.tendsto.eventually
          (by rw [hval0]; exact Metric.ball_mem_nhds 0 hε)
        refine hev0.mono fun y hy ↦ ?_
        change dist (tCoord y - φ_p (qCoord y)) 0 < ε at hy
        rw [Real.dist_eq, sub_zero] at hy
        exact ⟨by linarith [(abs_lt.mp hy).1], by linarith [(abs_lt.mp hy).2]⟩
      have hev_eq : σ_p =ᶠ[𝓝 x] tailFn := by
        filter_upwards [hD_open.mem_nhds ⟨hx_tube, hx_Bp⟩, hball_q, hclose_t]
          with y hyD hy_ball hy_Ioo
        rcases le_or_gt (tCoord y) (φ_p (qCoord y)) with hy_le | hy_gt
        · dsimp only [σ_p, tailFn]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy_le)]
          have hy_rec : y = ODE.localFlow U X (tCoord y) (qCoord y) :=
            (localFlow_flowBoxTime_flowBoxProj hyD.1).symm
          conv_lhs => rw [hy_rec]
          exact (hagree (qCoord y) hy_ball (tCoord y) hy_Ioo).2
        · dsimp only [σ_p, tailFn]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hy_gt.not_ge h)
      exact ((htail_cd.contDiffAt (hD_open.mem_nhds ⟨hx_tube, hx_Bp⟩)).congr_of_eventuallyEq
        hev_eq).contDiffWithinAt
    · have hcont_diff : ContinuousAt (fun y ↦ tCoord y - φ_p (qCoord y)) x := by
        have ht_at := (ht_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
        have hq_at := (hq_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
        have hφ_at := (hB₁_cd'.contDiffAt (hB₁_open.mem_nhds (hBp_B₁ hx_Bp))).continuousAt
        exact ht_at.sub (hφ_at.comp hq_at)
      have hev_gt : ∀ᶠ y in 𝓝 x, φ_p (qCoord y) < tCoord y := by
        have hpos0 : 0 < tCoord x - φ_p (qCoord x) := sub_pos.mpr hgt
        exact (hcont_diff.tendsto.eventually (Ioi_mem_nhds hpos0)).mono fun y hy ↦
          sub_pos.mp hy
      have hev_eq : σ_p =ᶠ[𝓝 x] tailFn :=
        hev_gt.mono fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hy.not_ge h)
      exact ((htail_cd.contDiffAt (hD_open.mem_nhds ⟨hx_tube, hx_Bp⟩)).congr_of_eventuallyEq
        hev_eq).contDiffWithinAt
  have hσ_diff : DifferentiableOn ℝ σ_p D :=
    (hσ_cd.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  refine ⟨B_p, φ_p, σ_p, hB_open, hq₀_Bp, hB₁_cd'.mono hBp_B₁, hBp_Ioo,
    fun q hq _ ↦ hBp_UM q hq, hσ_cd, fun x hx_tube hx_Bp ↦ ?_⟩
  have hxD : x ∈ D := ⟨hx_tube, hx_Bp⟩
  have hx_diff_R : x ∈ U \ ODE.chainRecurrentSetOn U X :=
    flowTube_subset hl hU hX hc τ₀ s hx_tube
  have hσ_at : DifferentiableAt ℝ σ_p x := hσ_diff.differentiableAt (hD_open.mem_nhds hxD)
  have hlt_eq : tCoord x ≤ φ_p (qCoord x) → σ_p x = τ x :=
    fun hle ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)
  have hge_eq : φ_p (qCoord x) ≤ tCoord x → σ_p x = tailFn x := fun hle ↦ by
    rcases eq_or_lt_of_le hle with heq | hlt
    · dsimp only [σ_p, tailFn]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h heq.symm.le)]
      have hrec : ODE.localFlow U X (tCoord x) (qCoord x) = x :=
        localFlow_flowBoxTime_flowBoxProj hx_tube
      rw [← heq] at hrec
      rw [hrec, ← heq]
      ring
    · dsimp only [σ_p, tailFn]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hlt.not_ge h)
  let G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun pr ↦
    τ (ODE.localFlow U X (φ_p pr.2) pr.2) - pr.1 + φ_p pr.2
  have hG_deriv : HasDerivAt (fun u ↦ G (u, qCoord x)) (-1) (tCoord x) := by
    let c₀ : ℝ := τ (ODE.localFlow U X (φ_p (qCoord x)) (qCoord x))
    let c₁ : ℝ := φ_p (qCoord x)
    have hfn : (fun u ↦ G (u, qCoord x)) = fun u ↦ c₀ - u + c₁ := rfl
    rw [hfn]
    exact (((hasDerivAt_id (tCoord x)).const_sub c₀).add_const c₁).congr_deriv (by ring)
  have horb_ge : φ_p (qCoord x) ≤ tCoord x → Dynamics.orbitalDeriv X σ_p x = -1 := by
    intro hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · obtain ⟨ε, hε, r_q, hr_q, _, hagree⟩ := hagree_near (qCoord x) hx_Bp
      have hq_at := (hq_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
      have ht_at := (ht_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
      have hφ_at : ContinuousAt (fun y ↦ φ_p (qCoord y)) x :=
        (hB₁_cd'.contDiffAt (hB₁_open.mem_nhds (hBp_B₁ hx_Bp))).continuousAt.comp hq_at
      have hclose_t : ∀ᶠ y in 𝓝 x,
          tCoord y ∈ Ioo (φ_p (qCoord y) - ε) (φ_p (qCoord y) + ε) := by
        have hdiff_at : ContinuousAt (fun y ↦ tCoord y - φ_p (qCoord y)) x := ht_at.sub hφ_at
        have hval0 : tCoord x - φ_p (qCoord x) = 0 := sub_eq_zero.mpr heq.symm
        have hev0 := hdiff_at.tendsto.eventually
          (by rw [hval0]; exact Metric.ball_mem_nhds 0 hε)
        refine hev0.mono fun y hy ↦ ?_
        change dist (tCoord y - φ_p (qCoord y)) 0 < ε at hy
        rw [Real.dist_eq, sub_zero] at hy
        exact ⟨by linarith [(abs_lt.mp hy).1], by linarith [(abs_lt.mp hy).2]⟩
      have hev_eq : σ_p =ᶠ[𝓝 x] tailFn := by
        filter_upwards [hD_open.mem_nhds hxD,
          hq_at.tendsto.eventually (Metric.ball_mem_nhds (qCoord x) hr_q), hclose_t]
          with y hyD hy_ball hy_Ioo
        rcases le_or_gt (tCoord y) (φ_p (qCoord y)) with hy_le | hy_gt
        · dsimp only [σ_p, tailFn]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy_le)]
          conv_lhs => rw [(localFlow_flowBoxTime_flowBoxProj hyD.1).symm]
          exact (hagree (qCoord y) hy_ball (tCoord y) hy_Ioo).2
        · dsimp only [σ_p, tailFn]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hy_gt.not_ge h)
      exact orbitalDeriv_eq_of_flowBox_eventuallyEq hl hU hX hc hτ₀_cd hneg₀ hx_tube
        hev_eq hσ_at hG_deriv
    · have hev_gt : ∀ᶠ y in 𝓝 x, φ_p (qCoord y) < tCoord y := by
        have hcont_diff : ContinuousAt (fun y ↦ tCoord y - φ_p (qCoord y)) x := by
          have ht_at := (ht_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
          have hq_at := (hq_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
          have hφ_at := (hB₁_cd'.contDiffAt (hB₁_open.mem_nhds (hBp_B₁ hx_Bp))).continuousAt
          exact ht_at.sub (hφ_at.comp hq_at)
        exact (hcont_diff.tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono fun y hy ↦
          sub_pos.mp hy
      have hev_eq : σ_p =ᶠ[𝓝 x] tailFn :=
        hev_gt.mono fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hy.not_ge h)
      exact orbitalDeriv_eq_of_flowBox_eventuallyEq hl hU hX hc hτ₀_cd hneg₀ hx_tube
        hev_eq hσ_at hG_deriv
  have horb_lt : tCoord x < φ_p (qCoord x) →
      Dynamics.orbitalDeriv X σ_p x = Dynamics.orbitalDeriv X τ x := by
    intro hlt
    have hev_lt : ∀ᶠ y in 𝓝 x, tCoord y ≤ φ_p (qCoord y) := by
      have hcont_diff : ContinuousAt (fun y ↦ tCoord y - φ_p (qCoord y)) x := by
        have ht_at := (ht_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
        have hq_at := (hq_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).continuousAt
        have hφ_at := (hB₁_cd'.contDiffAt (hB₁_open.mem_nhds (hBp_B₁ hx_Bp))).continuousAt
        exact ht_at.sub (hφ_at.comp hq_at)
      exact (hcont_diff.tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hlt))).mono fun y hy ↦
        sub_nonpos.mp (le_of_lt hy)
    have hev_eq : σ_p =ᶠ[𝓝 x] τ :=
      hev_lt.mono fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)
    exact Dynamics.orbitalDeriv_congr_nhds rfl hev_eq
  have horb_neg : Dynamics.orbitalDeriv X σ_p x < 0 := by
    rcases lt_or_ge (tCoord x) (φ_p (qCoord x)) with hlt | hge
    · rw [horb_lt hlt]
      exact hneg x hx_diff_R
    · rw [horb_ge hge]
      norm_num
  have horb_UM : x ∈ U_M → Dynamics.orbitalDeriv X σ_p x = -1 := by
    intro hx_UM
    rcases lt_or_ge (tCoord x) (φ_p (qCoord x)) with hlt | hge
    · rw [horb_lt hlt]
      exact hU_M_orb x hx_UM
    · exact horb_ge hge
  exact ⟨hlt_eq, hge_eq, horb_neg, horb_ge, horb_UM⟩

end FlowBoxModHelpers

end Papers.arxiv_2107_00634
