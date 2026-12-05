module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, "Convergence of a spectral
   regularization of a time-reversed reaction-diffusion problem with high-order Sobolev-Gevrey
   smoothness", arXiv:2109.02870, https://arxiv.org/abs/2109.02870, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126666. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.VariationalSource
public import PaperLib.Analysis.Sobolev.PeriodicBox.BackwardHeat

import PaperLib.Analysis.Sobolev.PeriodicBox.Parabolic

/-!
# Spectral Cut-Off Preliminaries, Linear Variational Source, and Case 1 Rates

This module develops the cut-off nonlinearity `cutoffNonlinear`, the forward time-evolution map
`forwardTimeMap` / `forwardHeatMap`, the linear variational source condition (`thm3_linear_vsc`),
endpoint Gevrey regularity extension (`memGevrey_endpoint_of_continuousOn`), and the Case 1
(globally Lipschitz) spectral cut-off convergence and stability theorems (`thm3_repaired_rate`,
`norm_backwardHeatCutMild_sub_le`, `cor1_repaired`, `thm4_repaired`), together with shared rate
and time-balancing estimates used in Case 2 (`SpectralRegularization`).

## Main declarations

* Cut-off nonlinearity (`cutoffNonlinear`): `Papers.arxiv_2109_02870.cutoffNonlinear`,
  `Papers.arxiv_2109_02870.cutoffNonlinear_def`,
  `Papers.arxiv_2109_02870.cutoffNonlinear_of_le_neg`,
  `Papers.arxiv_2109_02870.cutoffNonlinear_of_abs_le`,
  `Papers.arxiv_2109_02870.cutoffNonlinear_of_ge`,
  `Papers.arxiv_2109_02870.continuous_cutoffNonlinear`,
  `Papers.arxiv_2109_02870.abs_cutoffNonlinear_sub_le`.
* Forward time map and linear variational source condition:
  `Papers.arxiv_2109_02870.forwardTimeDomain`, `Papers.arxiv_2109_02870.forwardTimeMap`,
  `Papers.arxiv_2109_02870.forwardTimeMap_eq_of_isForwardHeatMild`,
  `Papers.arxiv_2109_02870.forwardHeatMap`, `Papers.arxiv_2109_02870.linearVscIndexFn`,
  `Papers.arxiv_2109_02870.thm3_linear_vsc`.
* Endpoint Gevrey extension, shared rate/balance estimates, and Case 1 (`thm:3`, Corollary 1,
  `thm:4`):
  `Papers.arxiv_2109_02870.memGevrey_endpoint_of_continuousOn`,
  `Papers.arxiv_2109_02870.cutoff_exp_tail_le`, `Papers.arxiv_2109_02870.cutoff_amp_le`,
  `Papers.arxiv_2109_02870.rpow_neg_theta_mul_le`,
  `Papers.arxiv_2109_02870.rate_combine_bound`,
  `Papers.arxiv_2109_02870.exists_time_balance_le`,
  `Papers.arxiv_2109_02870.initial_time_combine`,
  `Papers.arxiv_2109_02870.cutoffParamCase1`, `Papers.arxiv_2109_02870.thm3_repaired_rate`,
  `Papers.arxiv_2109_02870.norm_backwardHeatCutMild_sub_le`,
  `Papers.arxiv_2109_02870.cor1_repaired`, `Papers.arxiv_2109_02870.thm4_repaired`.

## Source correspondence

* `prob4.tex` (Section 2):
  - Eq. `\eqref{eq:2.11-1}`: `Papers.arxiv_2109_02870.cutoffNonlinear` and API.
  - Eq. `\eqref{eq:operator}`: `Papers.arxiv_2109_02870.forwardTimeMap`,
    `Papers.arxiv_2109_02870.forwardHeatMap`.
  - Theorem `\label{thm:3}`: `Papers.arxiv_2109_02870.thm3_linear_vsc`,
    `Papers.arxiv_2109_02870.thm3_repaired_rate`.
  - Corollary 1: `Papers.arxiv_2109_02870.cor1_repaired`.
  - Theorem `\label{thm:4}`: `Papers.arxiv_2109_02870.thm4_repaired`.

## Formalization Notes

* In `prob4.tex` (`thm:3`), the verification of condition `(C₂)` on line 548 assumes
  `P_r (F(u) - F(\bar{u})) = P_r (F(P_r u) - F(P_r \bar{u}))`, which fails for nonlinear `F`,
  uses `L^2` rather than `L` in the Grönwall exponent, and omits `C_ε^{p/2}` inside `(C₂)` before
  balancing; the linear case `F = 0` holds via `thm3_linear_vsc`, while the nonlinear convergence
  rates (`thm3_repaired_rate`, `cor1_repaired`, `thm4_repaired`) are proved directly via
  `PeriodicBox.norm_sub_backwardHeatCut_le`.
* In `prob4.tex` (`thm:4`), the positive root `t_ε` of the balanced quadratic approaches `1` as
  `ε → 1⁻` and can exceed `T` when `T ≤ 1` or `ε` is near `1`; taking `min (T / 2) t_*` keeps
  `t_ε ∈ (0, T)` unconditionally.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_02870

/-! ### 1. Cut-off Nonlinearity `cutoffNonlinear` -/

section CutoffNonlinear

/-- Symmetric threshold truncation `F (max (-ℓ) (min ℓ w))` of a nonlinearity `F : ℝ → ℝ` at
level `ℓ : ℝ`. -/
def cutoffNonlinear (F : ℝ → ℝ) (ℓ w : ℝ) : ℝ :=
  F (max (-ℓ) (min ℓ w))

/-- Definitional formula for `Papers.arxiv_2109_02870.cutoffNonlinear`. -/
theorem cutoffNonlinear_def (F : ℝ → ℝ) (ℓ w : ℝ) :
    cutoffNonlinear F ℓ w = F (max (-ℓ) (min ℓ w)) := rfl

@[simp] theorem cutoffNonlinear_of_le_neg {F : ℝ → ℝ} {ℓ w : ℝ} (hw : w ≤ -ℓ) :
    cutoffNonlinear F ℓ w = F (-ℓ) := by
  rw [cutoffNonlinear_def, max_eq_left ((min_le_right ℓ w).trans hw)]

@[simp] theorem cutoffNonlinear_of_abs_le {F : ℝ → ℝ} {ℓ w : ℝ} (hw : |w| ≤ ℓ) :
    cutoffNonlinear F ℓ w = F w := by
  rcases abs_le.1 hw with ⟨hl, hr⟩
  rw [cutoffNonlinear_def, min_eq_right hr, max_eq_right hl]

@[simp] theorem cutoffNonlinear_of_ge {F : ℝ → ℝ} {ℓ w : ℝ} (hℓ : 0 ≤ ℓ) (hw : ℓ ≤ w) :
    cutoffNonlinear F ℓ w = F ℓ := by
  rw [cutoffNonlinear_def, min_eq_left hw, max_eq_right (by linarith)]

/-- Continuity of `cutoffNonlinear F ℓ` for continuous `F`. -/
theorem continuous_cutoffNonlinear {F : ℝ → ℝ} (hFc : Continuous F) (ℓ : ℝ) :
    Continuous (cutoffNonlinear F ℓ) :=
  hFc.comp (continuous_const.max (continuous_const.min continuous_id))

/-- Global Lipschitz bound for `cutoffNonlinear F ℓ` inherited from a local Lipschitz bound of `F`
on `[-ℓ, ℓ]`. -/
theorem abs_cutoffNonlinear_sub_le {F : ℝ → ℝ} {ℓ L_F : ℝ} (hℓ : 0 ≤ ℓ) (hLF : 0 ≤ L_F)
    (hF : ∀ ξ₁ ξ₂, |ξ₁| ≤ ℓ → |ξ₂| ≤ ℓ → |F ξ₁ - F ξ₂| ≤ L_F * |ξ₁ - ξ₂|)
    (ξ₁ ξ₂ : ℝ) :
    |cutoffNonlinear F ℓ ξ₁ - cutoffNonlinear F ℓ ξ₂| ≤ L_F * |ξ₁ - ξ₂| := by
  let clamp (w : ℝ) : ℝ := max (-ℓ) (min ℓ w)
  have hclamp_bd (w : ℝ) : |clamp w| ≤ ℓ :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmax (a x y : ℝ) : |max a x - max a y| ≤ |x - y| :=
    abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (max_le
      (le_add_of_nonneg_of_le (abs_nonneg _) (le_max_left _ _))
      (by linarith [le_abs_self (x - y), le_max_right a y])),
      sub_le_iff_le_add.2 (max_le (le_add_of_nonneg_of_le (abs_nonneg _) (le_max_left _ _))
      (by linarith [neg_le_abs (x - y), le_max_right a x]))⟩
  have hmin (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
    have h := hmax (-a) (-x) (-y)
    rw [max_neg_neg, max_neg_neg, show -min a x - -min a y = -(min a x - min a y) by ring,
      abs_neg, show -x - -y = -(x - y) by ring, abs_neg] at h
    exact h
  have hlip : |clamp ξ₁ - clamp ξ₂| ≤ |ξ₁ - ξ₂| :=
    (hmax (-ℓ) (min ℓ ξ₁) (min ℓ ξ₂)).trans (hmin ℓ ξ₁ ξ₂)
  exact (hF (clamp ξ₁) (clamp ξ₂) (hclamp_bd ξ₁) (hclamp_bd ξ₂)).trans
    (mul_le_mul_of_nonneg_left hlip hLF)

end CutoffNonlinear

/-! ### 2. Forward Time Map and Linear Variational Source Condition -/

section ForwardMapAndLinearVSC

open PeriodicBox hiding mul_assoc mul_comm mul_zero mul_add mul_sub add_mul sub_mul

variable {d : ℕ}

/-- Domain of initial states `g` at time `t` admitting a forward mild reaction-diffusion solution
on `[t, T]` in `realSubmodule (b - a) s`. -/
def forwardTimeDomain (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (t T : ℝ) :
    Set (realSubmodule (fun j ↦ b j - a j) s) :=
  {g | ∃ u, IsForwardHeatMild a b hab hs F hFc t T u ∧ u t = g}

/-- Definitional characterization of `Papers.arxiv_2109_02870.forwardTimeDomain`. -/
theorem mem_forwardTimeDomain_iff (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (t T : ℝ)
    (g : realSubmodule (fun j ↦ b j - a j) s) :
    g ∈ forwardTimeDomain a b hab hs F hFc t T ↔
      ∃ u, IsForwardHeatMild a b hab hs F hFc t T u ∧ u t = g := Iff.rfl

/-- Nonlinear forward time-evolution operator mapping `g ∈ forwardTimeDomain` at time `t` to its
`L²` terminal state `inclusionReal _ _ (u T)` at time `T` (and `0` outside `forwardTimeDomain`). -/
def forwardTimeMap (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (t T : ℝ)
    (g : realSubmodule (fun j ↦ b j - a j) s) :
    realSubmodule (fun j ↦ b j - a j) 0 := by
  classical
  exact if hg : g ∈ forwardTimeDomain a b hab hs F hFc t T then
    inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (Classical.choose hg T)
  else 0

/-- Definitional formula for `Papers.arxiv_2109_02870.forwardTimeMap`. -/
theorem forwardTimeMap_def (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (t T : ℝ)
    (g : realSubmodule (fun j ↦ b j - a j) s) :
    forwardTimeMap a b hab hs F hFc t T g =
      by classical
         exact if hg : g ∈ forwardTimeDomain a b hab hs F hFc t T then
           inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (Classical.choose hg T)
         else 0 := rfl

/-- When `F` is locally Lipschitz and `u` solves `IsForwardHeatMild` on `[t, T]` (`t ≤ T`),
`forwardTimeMap` evaluates on `u t` to `inclusionReal _ _ (u T)`. -/
theorem forwardTimeMap_eq_of_isForwardHeatMild {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {F : ℝ → ℝ} {hFc : Continuous F} {t T : ℝ} (htT : t ≤ T)
    (hF_loc : ∀ R ≥ 0, ∃ L_R ≥ 0, ∀ ξ₁ ξ₂, |ξ₁| ≤ R → |ξ₂| ≤ R →
      |F ξ₁ - F ξ₂| ≤ L_R * |ξ₁ - ξ₂|)
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc t T u) :
    u t ∈ forwardTimeDomain a b hab hs F hFc t T ∧
      forwardTimeMap a b hab hs F hFc t T (u t) =
        inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) := by
  classical
  have hg : u t ∈ forwardTimeDomain a b hab hs F hFc t T := ⟨u, hu, rfl⟩
  refine ⟨hg, ?_⟩
  rw [forwardTimeMap_def]; simp only [hg, ↓reduceDIte]
  have hspec := Classical.choose_spec hg
  have heq := eqOn_of_isForwardHeatMild hF_loc hspec.1 hu hspec.2 ⟨htT, le_rfl⟩
  rw [heq]

/-- Linear forward heat map `inclusionReal ∘ heatSemigroupReal (T - t) : Hˢ →L[ℝ] H⁰`. -/
def forwardHeatMap (a b : Fin d → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (t T : ℝ) :
    realSubmodule (fun j ↦ b j - a j) s →L[ℝ] realSubmodule (fun j ↦ b j - a j) 0 :=
  (inclusionReal (fun j ↦ b j - a j) hs0).comp
    (heatSemigroupReal (fun j ↦ b j - a j) s (T - t))

/-- Definitional formula for `Papers.arxiv_2109_02870.forwardHeatMap`. -/
theorem forwardHeatMap_def (a b : Fin d → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (t T : ℝ) :
    forwardHeatMap a b hs0 t T =
      (inclusionReal (fun j ↦ b j - a j) hs0).comp
        (heatSemigroupReal (fun j ↦ b j - a j) s (T - t)) := rfl

@[simp] theorem forwardHeatMap_apply (a b : Fin d → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (t T : ℝ)
    (u : realSubmodule (fun j ↦ b j - a j) s) :
    forwardHeatMap a b hs0 t T u =
      inclusionReal (fun j ↦ b j - a j) hs0
        (heatSemigroupReal (fun j ↦ b j - a j) s (T - t) u) := rfl

private lemma realComposeReal_zero (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u : realSubmodule (fun j ↦ b j - a j) s) :
    realComposeReal a b hab hs (fun _ ↦ 0) continuous_const u = 0 := by
  apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
  filter_upwards [toL2_realCompose_ae_eq a b hab hs (fun _ ↦ 0) continuous_const u.1,
    Lp.coeFn_zero (ℂ) 2 (volume.restrict (boxDomain a b))] with x hx hz
  rw [coe_realComposeReal, Submodule.coe_zero, map_zero, hx, hz, Pi.zero_apply,
    Complex.ofReal_zero]

/-- When `F = 0` and `t ≤ T`, every `g ∈ Hˢ` lies in `forwardTimeDomain` and `forwardTimeMap`
coincides with `forwardHeatMap`. -/
theorem forwardTimeMap_zero_eq_forwardHeatMap (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {t T : ℝ} (htT : t ≤ T)
    (g : realSubmodule (fun j ↦ b j - a j) s) :
    g ∈ forwardTimeDomain a b hab hs (fun _ ↦ 0) continuous_const t T ∧
      forwardTimeMap a b hab hs (fun _ ↦ 0) continuous_const t T g =
        forwardHeatMap a b (nonneg_of_div_two_lt hs) t T g := by
  let L := fun j ↦ b j - a j
  let u : ℝ → realSubmodule L s := fun τ ↦ heatSemigroupReal L s (τ - t) g
  have hu_mild : IsForwardHeatMild a b hab hs (fun _ ↦ 0) continuous_const t T u := by
    rw [isForwardHeatMild_def]
    refine ⟨?_, fun t₁ t₂ ht₁ _ ht₁₂ ↦ ?_⟩
    · exact (continuous_heatSemigroupReal_apply L s g).comp
        (continuous_id.sub continuous_const) |>.continuousOn
    · have hint : (∫ τ in t₁..t₂, heatSemigroupReal L 0 (t₂ - τ)
          (realComposeReal a b hab hs (fun _ ↦ 0) continuous_const (u τ))) = 0 := by
        rw [intervalIntegral.integral_congr fun τ _ ↦ by
          rw [realComposeReal_zero a b hab hs (u τ), map_zero]]
        exact intervalIntegral.integral_zero
      rw [hint, add_zero, ← heatSemigroupReal_comm_inclusionReal]
      congr 1; dsimp only [u]
      rw [← heatSemigroupReal_add (sub_nonneg.2 ht₁₂) (sub_nonneg.2 ht₁.1),
        show t₂ - t₁ + (t₁ - t) = t₂ - t by ring]
  have hut : u t = g := by dsimp only [u]; rw [sub_self, heatSemigroupReal_zero]
  have hres := forwardTimeMap_eq_of_isForwardHeatMild htT (fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by
    simp⟩) hu_mild
  rw [hut] at hres
  exact ⟨hres.1, hres.2.trans rfl⟩

/-- Concave variational-source index function constructed from the Gevrey tail `exp (-t r) ‖u_t‖_G`
and backward heat amplification `‖u_t‖ r^{s/2} exp ((T - t) r)` over `r ≥ 1`. -/
def linearVscIndexFn (L : Fin d → ℝ) (s t T : ℝ) (u_t : realSubmodule L s) : ℝ → ℝ :=
  InnerProductSpace.variationalSourceFn (Set.Ici 1) 0
    (fun r ↦ Real.exp (-t * r) * gevreyNorm L s t 1 u_t.1)
    (fun r ↦ ‖u_t‖ * (r ^ (s / 2) * Real.exp ((T - t) * r)))

/-- Definitional formula for `Papers.arxiv_2109_02870.linearVscIndexFn`. -/
theorem linearVscIndexFn_def (L : Fin d → ℝ) (s t T : ℝ) (u_t : realSubmodule L s) :
    linearVscIndexFn L s t T u_t =
      InnerProductSpace.variationalSourceFn (Set.Ici 1) 0
        (fun r ↦ Real.exp (-t * r) * gevreyNorm L s t 1 u_t.1)
        (fun r ↦ ‖u_t‖ * (r ^ (s / 2) * Real.exp ((T - t) * r))) := rfl

/-- Exponential tail bound `exp (-t * C_cut) ≤ max 1 B_lo⁻¹ * exp (T + s / 4) * ε ^ (t / A)` for
`C_cut = max 1 ((2 / A) * log (B / √ε))` with `A = T + t + s / 2`. -/
theorem cutoff_exp_tail_le {T t s B_lo B ε : ℝ} (ht : t ∈ Ioo 0 T) (hs0 : 0 ≤ s)
    (hB_lo : 0 < B_lo) (hBloB : B_lo ≤ B) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let A : ℝ := T + t + s / 2
    let C_cut : ℝ := max 1 ((2 / A) * Real.log (B / Real.sqrt ε))
    Real.exp (-t * C_cut) ≤ max 1 (B_lo⁻¹) * Real.exp (T + s / 4) * ε ^ (t / A) := by
  intro A C_cut
  have hA : 0 < A := by dsimp only [A]; linarith [ht.1, ht.2]
  have h1exp : 1 ≤ Real.exp (T + s / 4) := Real.one_le_exp (by linarith [ht.1, ht.2])
  have h2tA : 2 * t / A ≤ 1 := by rw [div_le_one hA]; dsimp only [A]; linarith [ht.2]
  have hεt : 0 < ε ^ (t / A) := Real.rpow_pos_of_pos hε0 _
  have hB_pos : 0 < B := hB_lo.trans_le hBloB
  by_cases hbr : 1 ≤ (2 / A) * Real.log (B / Real.sqrt ε)
  · have hC : C_cut = (2 / A) * Real.log (B / Real.sqrt ε) := max_eq_right hbr
    have hBs_pos : 0 < B / Real.sqrt ε := div_pos hB_pos (Real.sqrt_pos.2 hε0)
    have hexp : Real.exp (-t * C_cut) = B ^ (-(2 * t / A)) * ε ^ (t / A) := by
      rw [hC, show -t * ((2 / A) * Real.log (B / Real.sqrt ε)) =
          Real.log (B / Real.sqrt ε) * -(2 * t / A) by ring,
        Real.exp_mul, Real.exp_log hBs_pos, Real.div_rpow hB_pos.le (Real.sqrt_nonneg ε),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hε0.le,
        show (1 / 2 : ℝ) * -(2 * t / A) = -(t / A) by ring,
        Real.rpow_neg hB_pos.le, Real.rpow_neg hε0.le, div_inv_eq_mul]
    have h1 : B ^ (-(2 * t / A)) ≤ B_lo ^ (-(2 * t / A)) := by
      rw [Real.rpow_neg hB_pos.le, Real.rpow_neg hB_lo.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hB_lo _)
        (Real.rpow_le_rpow hB_lo.le hBloB (div_nonneg (by linarith [ht.1]) hA.le))
    have h2 : B_lo ^ (-(2 * t / A)) ≤ max 1 (B_lo⁻¹) := by
      rw [Real.rpow_neg hB_lo.le, ← Real.inv_rpow hB_lo.le]
      rcases le_or_gt 1 (B_lo⁻¹) with hinv | hinv
      · exact (Real.rpow_le_rpow_of_exponent_le hinv h2tA).trans (by
          rw [Real.rpow_one]; exact le_max_right _ _)
      · exact (Real.rpow_le_one (inv_nonneg.2 hB_lo.le) hinv.le
          (div_nonneg (by linarith [ht.1]) hA.le)).trans (le_max_left _ _)
    rw [hexp]
    exact mul_le_mul_of_nonneg_right ((h1.trans h2).trans (le_mul_of_one_le_right (by positivity)
      h1exp)) hεt.le
  · have hbr' : (2 / A) * Real.log (B / Real.sqrt ε) < 1 := lt_of_not_ge hbr
    have hlog_lt : Real.log (B / Real.sqrt ε) < A / 2 := by
      rw [← mul_lt_mul_iff_right₀ (show (0 : ℝ) < 2 / A by positivity)]
      exact hbr'.trans_eq (by field_simp [hA.ne'])
    have hBs_lt : B / Real.sqrt ε < Real.exp (A / 2) :=
      (Real.log_lt_iff_lt_exp (div_pos hB_pos (Real.sqrt_pos.2 hε0))).1 hlog_lt
    have hsqrt_inv : (Real.sqrt ε)⁻¹ < B⁻¹ * Real.exp (A / 2) := by
      rw [div_eq_mul_inv, mul_comm B] at hBs_lt
      have hmul := mul_lt_mul_of_pos_right hBs_lt (inv_pos.2 hB_pos)
      rwa [_root_.mul_assoc, mul_inv_cancel₀ hB_pos.ne', mul_one, mul_comm _ B⁻¹] at hmul
    have hpow : ε ^ (-(t / A)) ≤ (Real.sqrt ε)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by
        have : t / A ≤ 1 / 2 := by rw [div_le_div_iff₀ hA two_pos]; dsimp only [A]; linarith [ht.2]
        linarith)
    have hinv_le : B⁻¹ * Real.exp (A / 2) ≤ max 1 (B_lo⁻¹) * Real.exp (T + s / 4) :=
      mul_le_mul ((inv_anti₀ hB_lo hBloB).trans (le_max_right _ _))
        (Real.exp_le_exp.2 (by dsimp only [A]; linarith [ht.2])) (Real.exp_pos _).le (by positivity)
    have h1_le : 1 ≤ max 1 (B_lo⁻¹) * Real.exp (T + s / 4) * ε ^ (t / A) := by
      have hmul := mul_le_mul_of_nonneg_right (hpow.trans (hsqrt_inv.le.trans hinv_le)) hεt.le
      rwa [← Real.rpow_add hε0, neg_add_cancel, Real.rpow_zero] at hmul
    exact (by dsimp only [C_cut]; rw [max_eq_left hbr'.le, mul_one, Real.exp_le_one_iff]
              linarith [ht.1] : Real.exp (-t * C_cut) ≤ 1).trans h1_le

/-- Backward heat amplification bound for `C_cut = max 1 ((2 / A) * log (B / √ε))` with
`A = T + t + s / 2`. -/
theorem cutoff_amp_le {T t s B B_hi ε : ℝ} (ht : t ∈ Ioo 0 T) (hs0 : 0 ≤ s)
    (hB_pos : 0 < B) (hBhi : 1 ≤ B_hi) (hBBhi : B ≤ B_hi) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let A : ℝ := T + t + s / 2
    let C_cut : ℝ := max 1 ((2 / A) * Real.log (B / Real.sqrt ε))
    C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) ≤
      B_hi ^ 2 * Real.exp (T + s / 2) * ε ^ (-((T - t + s / 2) / A)) := by
  intro A C_cut
  have hA : 0 < A := by dsimp only [A]; linarith [ht.1, ht.2]
  have hC_pos : 0 < C_cut := zero_lt_one.trans_le (le_max_left _ _)
  have hrpow_exp : C_cut ^ (s / 2) ≤ Real.exp ((s / 2) * C_cut) := by
    rw [Real.rpow_def_of_pos hC_pos, mul_comm (Real.log C_cut)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hC_pos).trans (sub_le_self C_cut zero_le_one)) (by linarith))
  have hcomb : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) ≤
      Real.exp ((T - t + s / 2) * C_cut) :=
    (mul_le_mul_of_nonneg_right hrpow_exp (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  let θ : ℝ := (T - t + s / 2) / A
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [ht.2]) hA.le
  have hθ1 : θ ≤ 1 := by rw [div_le_one hA]; dsimp only [A]; linarith [ht.1]
  refine hcomb.trans ?_
  by_cases hbr : 1 ≤ (2 / A) * Real.log (B / Real.sqrt ε)
  · have hC : C_cut = (2 / A) * Real.log (B / Real.sqrt ε) := max_eq_right hbr
    have hexp : Real.exp ((T - t + s / 2) * C_cut) = B ^ (2 * θ) * ε ^ (-θ) := by
      rw [hC, show (T - t + s / 2) * ((2 / A) * Real.log (B / Real.sqrt ε)) =
          Real.log (B / Real.sqrt ε) * (2 * θ) by dsimp only [θ]; ring,
        Real.exp_mul, Real.exp_log (div_pos hB_pos (Real.sqrt_pos.2 hε0)),
        Real.div_rpow hB_pos.le (Real.sqrt_nonneg ε), Real.sqrt_eq_rpow, ← Real.rpow_mul hε0.le,
        show (1 / 2 : ℝ) * (2 * θ) = θ by ring, div_eq_mul_inv, ← Real.rpow_neg hε0.le]
    have hB_bd : B ^ (2 * θ) ≤ B_hi ^ 2 := by
      have h1 := Real.rpow_le_rpow hB_pos.le hBBhi (by linarith : 0 ≤ 2 * θ)
      have h2 := Real.rpow_le_rpow_of_exponent_le hBhi (by linarith : 2 * θ ≤ 2)
      simpa only [Real.rpow_two] using h1.trans h2
    rw [hexp]
    calc
      B ^ (2 * θ) * ε ^ (-θ) ≤ B_hi ^ 2 * ε ^ (-θ) :=
        mul_le_mul_of_nonneg_right hB_bd (Real.rpow_nonneg hε0.le _)
      _ ≤ B_hi ^ 2 * Real.exp (T + s / 2) * ε ^ (-θ) := by
        gcongr
        exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by linarith [ht.1, ht.2]))
  · dsimp only [C_cut]; rw [max_eq_left (lt_of_not_ge hbr).le, mul_one]
    have h3 : 1 ≤ ε ^ (-θ) := by
      rw [Real.rpow_neg hε0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 θ)).2 (Real.rpow_le_one hε0.le hε1.le hθ0)
    calc
      Real.exp (T - t + s / 2) ≤ Real.exp (T + s / 2) := Real.exp_le_exp.2 (by linarith [ht.1])
      _ ≤ B_hi ^ 2 * Real.exp (T + s / 2) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)
      _ ≤ B_hi ^ 2 * Real.exp (T + s / 2) * ε ^ (-θ) := le_mul_of_one_le_right (by positivity) h3

/-- Exponent balancing bound `ε ^ (-((T - t + s / 2) / A)) * δ ≤ δ ^ (t / A)` for `0 ≤ δ ≤ ε < 1`
and `A = T + t + s / 2`. -/
theorem rpow_neg_theta_mul_le {T t s δ ε : ℝ} (ht : t ∈ Ioo 0 T) (hs0 : 0 ≤ s)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (hε1 : ε < 1) :
    let A : ℝ := T + t + s / 2
    ε ^ (-((T - t + s / 2) / A)) * δ ≤ δ ^ (t / A) := by
  intro A
  have hA : 0 < A := by dsimp only [A]; linarith [ht.1, ht.2]
  have htA_pos : 0 < t / A := div_pos ht.1 hA
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · rw [MulZeroClass.mul_zero, Real.zero_rpow htA_pos.ne']
  · have hε0 : 0 < ε := hδ_pos.trans_le hδε
    have hε_le : ε ^ (-((T - t + s / 2) / A)) ≤ δ ^ (-((T - t + s / 2) / A)) := by
      rw [Real.rpow_neg hε0.le, Real.rpow_neg hδ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hδ_pos _)
        (Real.rpow_le_rpow hδ_pos.le hδε (div_nonneg (by linarith [ht.2]) hA.le))
    have hmul : ε ^ (-((T - t + s / 2) / A)) * δ ≤ δ ^ (2 * t / A) := by
      refine (mul_le_mul_of_nonneg_right hε_le hδ_pos.le).trans_eq ?_
      conv_lhs => rhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ_pos, show -((T - t + s / 2) / A) + 1 = 2 * t / A by
        rw [add_comm, ← sub_eq_add_neg, eq_div_iff hA.ne', sub_mul, one_mul,
          div_mul_cancel₀ _ hA.ne']; dsimp only [A]; ring]
    exact hmul.trans (Real.rpow_le_rpow_of_exponent_ge hδ_pos (hδε.trans hε1.le)
      (by rw [div_le_div_iff₀ hA hA]; nlinarith [ht.1, hA]))

/-- Linear variational source condition (`thm:3`, `F = 0`): for a forward mild heat solution `u`
with `F = 0` on `[0, T]` and `t ∈ (0, T)`, the terminal map `forwardHeatMap a b _ t T` satisfies
`IsVariationalSourceCond` at `u t` with concave index function `linearVscIndexFn` bounded by
`C * δ ^ (t / (T + t + s / 2))` on every bounded interval `[0, Δ]`. -/
theorem thm3_linear_vsc {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs (fun _ ↦ 0) continuous_const 0 T u) :
    let L := fun j ↦ b j - a j
    let ψ := linearVscIndexFn L s t T (u t)
    InnerProductSpace.IsVariationalSourceCond
        (forwardHeatMap a b (nonneg_of_div_two_lt hs) t T) Set.univ (u t) ψ ∧
      InnerProductSpace.IsConcaveIndexFunction ψ ∧
      ∀ Δ > 0, ∃ C > 0, ∀ δ ∈ Icc 0 Δ, ψ δ ≤ C * δ ^ (t / (T + t + s / 2)) := by
  intro L ψ
  have hs0 := nonneg_of_div_two_lt hs
  have hut_eq : u t = heatSemigroupReal L s t (u 0) := by
    have hduh := ((isForwardHeatMild_def a b hab hs (fun _ ↦ 0) continuous_const 0 T u).1 hu).2
      0 t ⟨le_rfl, hT.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
    have hint : (∫ τ in (0 : ℝ)..t, heatSemigroupReal L 0 (t - τ)
        (realComposeReal a b hab hs (fun _ ↦ 0) continuous_const (u τ))) = 0 := by
      rw [intervalIntegral.integral_congr fun τ _ ↦ by
        rw [realComposeReal_zero a b hab hs (u τ), map_zero]]
      exact intervalIntegral.integral_zero
    rw [sub_zero, hint, add_zero, ← heatSemigroupReal_comm_inclusionReal] at hduh
    exact inclusionReal_injective hs0 hduh
  have hmem_gev : MemGevrey L s t 1 (u t).1 := by
    rw [hut_eq, coe_heatSemigroupReal]; exact memGevrey_heatSemigroup ht.1.le le_rfl (u 0).1
  let M_t : ℝ := gevreyNorm L s t 1 (u t).1
  have hMt_nn : 0 ≤ M_t := gevreyNorm_nonneg _ _ _ _ _
  let κ : ℝ → ℝ := fun r ↦ Real.exp (-t * r) * M_t
  let σ₀ : ℝ → ℝ := fun r ↦ r ^ (s / 2) * Real.exp ((T - t) * r)
  have hκ_nn : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ κ r := fun _ _ ↦ mul_nonneg (Real.exp_pos _).le hMt_nn
  have hσ₀_nn : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ σ₀ r := fun _ hr ↦
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _) (Real.exp_pos _).le
  have hσ_nn : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ‖u t‖ * σ₀ r := fun r hr ↦
    mul_nonneg (norm_nonneg _) (hσ₀_nn r hr)
  have hvsc : InnerProductSpace.IsVariationalSourceCond
      (forwardHeatMap a b hs0 t T) Set.univ (u t) ψ := by
    refine InnerProductSpace.isVariationalSourceCond_of_proj_norm
      (forwardHeatMap a b hs0 t T) Set.univ (u t) (Set.Ici (1 : ℝ)) ⟨1, Set.self_mem_Ici⟩
      (spectralCutProjReal L s) (fun r _ x y ↦ inner_spectralCutProjReal_left L s r x y)
      (fun r _ x ↦ spectralCutProjReal_idem s r x) κ σ₀ hκ_nn hσ₀_nn
      (fun r hr ↦ by simpa only [κ, Real.rpow_one] using
        norm_sub_spectralCutProjReal_le_of_memGevrey hmem_gev ht.1.le one_pos hr)
      (fun r hr f _ _ ↦ ?_)
    have hid : spectralCutProjReal L s r (u t - f) = backwardHeatCutLiftReal L 0 s (T - t) r
        (forwardHeatMap a b hs0 t T (u t) - forwardHeatMap a b hs0 t T f) := by
      rw [← map_sub, forwardHeatMap_apply]; dsimp only [L]
      rw [heatSemigroupReal_comm_inclusionReal]
      exact (backwardHeatCutLiftReal_comp_heatSemigroupReal hs0 (sub_nonneg.2 ht.2.le) r
        (u t - f)).symm
    rw [hid]
    simpa only [sub_zero, σ₀] using norm_backwardHeatCutLiftReal_le (sub_nonneg.2 ht.2.le) hr hs0
      (forwardHeatMap a b hs0 t T (u t) - forwardHeatMap a b hs0 t T f)
  have hκ_inf : sInf (κ '' Set.Ici (1 : ℝ)) = 0 := by
    refine le_antisymm ?_ (le_csInf ⟨κ 1, 1, Set.self_mem_Ici, rfl⟩ fun _ ⟨r, hr, h⟩ ↦
      h ▸ hκ_nn r hr)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hbdd : BddBelow (κ '' Set.Ici (1 : ℝ)) := ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact hκ_nn r hr⟩
    rcases eq_or_lt_of_le hMt_nn with hMt0 | hMt_pos
    · exact (csInf_le hbdd ⟨1, Set.self_mem_Ici, rfl⟩).trans (by simp [κ, ← hMt0, hε.le])
    · let r₀ : ℝ := max 1 (-(Real.log (ε / M_t) / t))
      refine (csInf_le hbdd ⟨r₀, le_max_left _ _, rfl⟩).trans ?_
      have hle : -t * r₀ ≤ Real.log (ε / M_t) := by
        have h2 : -Real.log (ε / M_t) ≤ t * r₀ := by
          have hmr : -(Real.log (ε / M_t) / t) ≤ r₀ := le_max_right _ _
          have := mul_le_mul_of_nonneg_left hmr ht.1.le
          rwa [mul_neg, mul_div_cancel₀ _ ht.1.ne'] at this
        linarith
      calc
        κ r₀ = Real.exp (-t * r₀) * M_t := rfl
        _ ≤ (ε / M_t) * M_t := mul_le_mul_of_nonneg_right (by
            have := Real.exp_le_exp.2 hle
            rwa [Real.exp_log (div_pos hε hMt_pos)] at this) hMt_nn
        _ = ε := div_mul_cancel₀ ε hMt_pos.ne'
  have hconc : InnerProductSpace.IsConcaveIndexFunction ψ :=
    InnerProductSpace.isConcaveIndexFunction_variationalSourceFn ⟨1, Set.self_mem_Ici⟩
      hκ_nn hσ_nn hκ_inf
  refine ⟨hvsc, hconc, fun Δ hΔ ↦ ?_⟩
  have hA : 0 < T + t + s / 2 := by linarith [ht.1, ht.2, hs0]
  have htA_pos : 0 < t / (T + t + s / 2) := div_pos ht.1 hA
  have hu_le_Mt : ‖u t‖ ≤ M_t := norm_le_gevreyNorm ht.1.le hmem_gev
  let C_unit : ℝ := Real.exp (T + s / 4) + Real.exp (T + s / 2)
  let C : ℝ := 2 * (M_t ^ 2 * C_unit ^ 2 + M_t * C_unit) +
    2 * (M_t ^ 2 * Real.exp (-2 * t) + M_t * Real.exp (T - t + s / 2) * Real.sqrt Δ) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun δ hδ ↦ ?_⟩
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
  · rw [hconc.isIndexFunction.zero, Real.zero_rpow htA_pos.ne', MulZeroClass.mul_zero]
  · by_cases hδ1 : δ < 1
    · let ε' : ℝ := Real.sqrt δ
      have hε'0 : 0 < ε' := Real.sqrt_pos.2 hδ_pos
      have hε'1 : ε' < 1 := Real.sqrt_lt' one_pos |>.2 (by norm_num; exact hδ1)
      let r := max 1 ((2 / (T + t + s / 2)) * Real.log (1 / Real.sqrt ε'))
      have hψ_le := InnerProductSpace.variationalSourceFn_le (c := 0) (κ := κ)
        hσ_nn (r := r) (le_max_left _ _) δ
      have htail1 : Real.exp (-t * r) ≤ Real.exp (T + s / 4) * ε' ^ (t / (T + t + s / 2)) := by
        have h := cutoff_exp_tail_le ht hs0 zero_lt_one le_rfl hε'0 hε'1
        dsimp only at h; simpa only [neg_mul, inv_one, max_self, one_mul] using h
      have htail2 : Real.exp (-2 * t * r) ≤ C_unit ^ 2 * δ ^ (t / (T + t + s / 2)) := by
        rw [show -2 * t * r = (-t * r) * 2 by ring, Real.exp_mul, Real.rpow_two]
        have hpow_eq : (Real.exp (T + s / 4) * ε' ^ (t / (T + t + s / 2))) ^ 2 =
            Real.exp (T + s / 4) ^ 2 * δ ^ (t / (T + t + s / 2)) := by
          rw [mul_pow, ← Real.rpow_natCast (ε' ^ _) 2, ← Real.rpow_mul hε'0.le,
            show ε' = δ ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow δ, ← Real.rpow_mul hδ_pos.le]
          congr 2; ring
        exact (pow_le_pow_left₀ (Real.exp_pos _).le htail1 2).trans
          (hpow_eq.le.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le) 2)
            (Real.rpow_nonneg hδ_pos.le _)))
      have hamp : r ^ (s / 2) * Real.exp ((T - t) * r) ≤
          Real.exp (T + s / 2) * ε' ^ (-((T - t + s / 2) / (T + t + s / 2))) := by
        have h := cutoff_amp_le ht hs0 zero_lt_one le_rfl le_rfl hε'0 hε'1
        dsimp only at h; simpa only [one_pow, one_mul] using h
      have hamp_sqrt : r ^ (s / 2) * Real.exp ((T - t) * r) * Real.sqrt δ ≤
          C_unit * δ ^ (t / (T + t + s / 2)) := by
        have h1 : r ^ (s / 2) * Real.exp ((T - t) * r) * ε' ≤
            Real.exp (T + s / 2) * (ε' ^ (-((T - t + s / 2) / (T + t + s / 2))) * ε') :=
          (mul_le_mul_of_nonneg_right hamp hε'0.le).trans_eq (_root_.mul_assoc _ _ _)
        have h2 : ε' ^ (-((T - t + s / 2) / (T + t + s / 2))) * ε' = δ ^ (t / (T + t + s / 2)) := by
          conv_lhs => rhs; rw [← Real.rpow_one ε']
          rw [← Real.rpow_add hε'0, show -((T - t + s / 2) / (T + t + s / 2)) + 1 =
              2 * t / (T + t + s / 2) by
            rw [add_comm, ← sub_eq_add_neg, eq_div_iff hA.ne', sub_mul, one_mul,
              div_mul_cancel₀ _ hA.ne']; ring,
            show ε' = δ ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow δ, ← Real.rpow_mul hδ_pos.le]
          congr 1; ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le)
          (Real.rpow_nonneg hδ_pos.le _))
      calc
        ψ δ ≤ 2 * ((0 + 1) ^ 2 * (Real.exp (-t * r) * M_t) ^ 2 +
            ‖u t‖ * (r ^ (s / 2) * Real.exp ((T - t) * r)) * Real.sqrt δ) := hψ_le
        _ = 2 * (M_t ^ 2 * Real.exp (-2 * t * r) +
            ‖u t‖ * (r ^ (s / 2) * Real.exp ((T - t) * r) * Real.sqrt δ)) := by
          have hexp2 : Real.exp (-t * r) ^ 2 = Real.exp (-2 * t * r) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [zero_add, one_pow, one_mul, mul_pow, hexp2]; ring
        _ ≤ 2 * (M_t ^ 2 * (C_unit ^ 2 * δ ^ (t / (T + t + s / 2))) +
            M_t * (C_unit * δ ^ (t / (T + t + s / 2)))) := by gcongr
        _ ≤ C * δ ^ (t / (T + t + s / 2)) := by
          have hC_ge : 2 * (M_t ^ 2 * C_unit ^ 2 + M_t * C_unit) ≤ C := by
            dsimp only [C]; linarith [show 0 ≤ 2 * (M_t ^ 2 * Real.exp (-2 * t) +
              M_t * Real.exp (T - t + s / 2) * Real.sqrt Δ) + 1 by positivity]
          exact ((by ring : 2 * (M_t ^ 2 * (C_unit ^ 2 * δ ^ (t / (T + t + s / 2))) +
              M_t * (C_unit * δ ^ (t / (T + t + s / 2)))) =
              2 * (M_t ^ 2 * C_unit ^ 2 + M_t * C_unit) * δ ^ (t / (T + t + s / 2))) ▸
            mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hδ_pos.le _))
    · have hψ_le := InnerProductSpace.variationalSourceFn_le (c := 0) (κ := κ)
        hσ_nn (r := (1 : ℝ)) Set.self_mem_Ici δ
      have hsq1 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hle1 : Real.exp (T - t) ≤ Real.exp (T - t + s / 2) := Real.exp_le_exp.2 (by linarith)
      have hsqrt_le : Real.sqrt δ ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hδ.2
      calc
        ψ δ ≤ 2 * ((0 + 1) ^ 2 * (Real.exp (-t * 1) * M_t) ^ 2 +
            ‖u t‖ * (1 ^ (s / 2) * Real.exp ((T - t) * 1)) * Real.sqrt δ) := hψ_le
        _ ≤ 2 * (M_t ^ 2 * Real.exp (-2 * t) + M_t * Real.exp (T - t + s / 2) * Real.sqrt Δ) := by
          rw [mul_one, Real.one_rpow, one_mul, mul_one, mul_pow, hsq1, zero_add, one_pow,
            one_mul, mul_comm (Real.exp (-2 * t)) (M_t ^ 2)]; gcongr
        _ ≤ C * 1 := by
          dsimp only [C]
          linarith [show 0 ≤ 2 * (M_t ^ 2 * C_unit ^ 2 + M_t * C_unit) by positivity]
        _ ≤ C * δ ^ (t / (T + t + s / 2)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow (le_of_not_gt hδ1) htA_pos.le) hC_pos.le

end ForwardMapAndLinearVSC

/-! ### 3. Endpoint Gevrey Extension and Case 1 (`thm:3`, Corollary 1, `thm:4`) -/

section Case1GloballyLipschitz

open PeriodicBox hiding mul_assoc mul_comm mul_zero mul_add mul_sub add_mul sub_mul

variable {d : ℕ}

/-- Restriction of `IsForwardHeatMild` from `[t₀, T]` to `[t₁, T]` (`t₀ ≤ t₁`). -/
theorem isForwardHeatMild_mono {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {F : ℝ → ℝ} {hFc : Continuous F} {t₀ t₁ T : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc t₀ T u) :
    IsForwardHeatMild a b hab hs F hFc t₁ T u := by
  rw [isForwardHeatMild_def] at hu ⊢
  exact ⟨hu.1.mono (Icc_subset_Icc_left ht₀₁), fun τ₁ τ₂ h1 h2 h12 ↦
    hu.2 τ₁ τ₂ (Icc_subset_Icc_left ht₀₁ h1) (Icc_subset_Icc_left ht₀₁ h2) h12⟩

/-- Extending Gevrey regularity and norm bound from the open interval `(t₀, T)` to the right
endpoint `T` along a continuous `Hˢ`-valued curve `u` (`t₀ < T`). -/
theorem memGevrey_endpoint_of_continuousOn {L : Fin d → ℝ} {s t₀ T M_G : ℝ} (ht₀T : t₀ < T)
    {u : ℝ → realSubmodule L s} (hu_cont : ContinuousOn u (Icc t₀ T))
    (hu_gev : ∀ τ ∈ Ioo t₀ T,
      MemGevrey L s τ 1 (u τ).1 ∧ gevreyNorm L s τ 1 (u τ).1 ≤ M_G) :
    MemGevrey L s T 1 (u T).1 ∧ gevreyNorm L s T 1 (u T).1 ≤ M_G := by
  have hMG : 0 ≤ M_G :=
    (gevreyNorm_nonneg _ _ _ _ _).trans (hu_gev ((t₀ + T) / 2) ⟨by linarith, by linarith⟩).2
  have hle_filter : 𝓝[<] T ≤ 𝓝[Icc t₀ T] T :=
    le_inf nhdsWithin_le_nhds
      (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT ht₀T) Ioo_subset_Icc_self))
  have hterm_nn (τ : ℝ) (k : Fin d → ℤ) :
      0 ≤ boxVol L * gevreyWeight L s τ 1 k ^ 2 * ‖(u τ).1.coeff k‖ ^ 2 :=
    mul_nonneg (mul_nonneg (boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _)
  have hF_le (F : Finset (Fin d → ℤ)) :
      ∑ k ∈ F, boxVol L * gevreyWeight L s T 1 k ^ 2 * ‖(u T).1.coeff k‖ ^ 2 ≤ M_G ^ 2 := by
    have hterm_tend (k : Fin d → ℤ) : Tendsto
        (fun τ ↦ boxVol L * gevreyWeight L s τ 1 k ^ 2 * ‖(u τ).1.coeff k‖ ^ 2) (𝓝[<] T)
        (𝓝 (boxVol L * gevreyWeight L s T 1 k ^ 2 * ‖(u T).1.coeff k‖ ^ 2)) := by
      have hgw : Continuous fun τ : ℝ ↦ gevreyWeight L s τ 1 k := by
        simp_rw [gevreyWeight_def, Real.rpow_one]
        exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
      have hcoeff : Tendsto (fun τ ↦ (u τ).1.coeff k) (𝓝[<] T) (𝓝 ((u T).1.coeff k)) := by
        have hcomp := (((coeffCLM L s k).continuous.comp continuous_subtype_val).tendsto
          (u T)).comp ((hu_cont T ⟨ht₀T.le, le_rfl⟩).tendsto.mono_left hle_filter)
        simpa only [Function.comp_def, coeffCLM_apply] using hcomp
      exact (tendsto_const_nhds.mul ((hgw.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).pow 2)).mul (hcoeff.norm.pow 2)
    have hF_tend : Tendsto
        (fun τ ↦ ∑ k ∈ F, boxVol L * gevreyWeight L s τ 1 k ^ 2 * ‖(u τ).1.coeff k‖ ^ 2)
        (𝓝[<] T)
        (𝓝 (∑ k ∈ F, boxVol L * gevreyWeight L s T 1 k ^ 2 * ‖(u T).1.coeff k‖ ^ 2)) := by
      classical
      induction F using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hterm_tend a).add ih
    exact le_of_tendsto hF_tend (mem_of_superset (Ioo_mem_nhdsLT ht₀T) fun τ hτ ↦
      (sum_le_hasSum F (fun k _ ↦ hterm_nn τ k) (hasSum_gevreyNormSq (hu_gev τ hτ).1)).trans
        (pow_le_pow_left₀ (gevreyNorm_nonneg _ _ _ _ _) (hu_gev τ hτ).2 2))
  have hmem : MemGevrey L s T 1 (u T).1 :=
    (memGevrey_iff_summable L s T 1 (u T).1).2 (summable_of_sum_le (hterm_nn T) hF_le)
  exact ⟨hmem, (pow_le_pow_iff_left₀ (gevreyNorm_nonneg _ _ _ _ _) hMG two_ne_zero).1
    (le_of_tendsto (hasSum_gevreyNormSq hmem) (Eventually.of_forall hF_le))⟩

/-- Algebraic rate combination for `PeriodicBox.norm_sub_backwardHeatCut_le` when the nonlinear
discrepancy vanishes. -/
theorem rate_combine_bound {T t s C_cut L_eff M_G δ C_tail C_amp η_pow u_err : ℝ}
    (hT : 0 < T) (ht : t ∈ Ioo 0 T) (hL : 0 ≤ L_eff) (hMG : 0 ≤ M_G)
    (hCtail : 0 ≤ C_tail) (hCamp : 0 ≤ C_amp) (hη : 0 ≤ η_pow)
    (hbd : u_err ≤ Real.exp (-t * C_cut) * M_G +
      (C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * δ +
        (T - t) * (C_cut ^ (s / 2) * Real.exp (T * C_cut) * 0 + L_eff * M_G) *
          Real.exp (-t * C_cut)) * Real.exp (L_eff * (T - t)))
    (htail : Real.exp (-t * C_cut) ≤ C_tail * η_pow)
    (hamp : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * δ ≤ C_amp * η_pow) :
    u_err ≤ (C_tail * M_G + (C_amp + T * L_eff * M_G * C_tail) * Real.exp (L_eff * T)) *
      η_pow := by
  have hTt : T - t ≤ T := by linarith [ht.1]
  have hL_exp : Real.exp (L_eff * (T - t)) ≤ Real.exp (L_eff * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hTt hL)
  refine hbd.trans ?_
  calc
    Real.exp (-t * C_cut) * M_G +
        (C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * δ +
          (T - t) * (C_cut ^ (s / 2) * Real.exp (T * C_cut) * 0 + L_eff * M_G) *
            Real.exp (-t * C_cut)) * Real.exp (L_eff * (T - t))
      = Real.exp (-t * C_cut) * M_G + (C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * δ +
          (T - t) * L_eff * M_G * Real.exp (-t * C_cut)) * Real.exp (L_eff * (T - t)) := by ring
    _ ≤ C_tail * η_pow * M_G + (C_amp * η_pow + T * L_eff * M_G * (C_tail * η_pow)) *
          Real.exp (L_eff * T) := by
        have h1 := mul_le_mul_of_nonneg_right htail hMG
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTt hL) hMG)
          htail (Real.exp_pos _).le (by positivity)
        exact add_le_add h1 (mul_le_mul (add_le_add hamp h2) hL_exp (Real.exp_pos _).le
          (add_nonneg (mul_nonneg hCamp hη)
            (mul_nonneg (mul_nonneg (mul_nonneg hT.le hL) hMG) (mul_nonneg hCtail hη))))
    _ = (C_tail * M_G + (C_amp + T * L_eff * M_G * C_tail) * Real.exp (L_eff * T)) * η_pow := by
        ring

/-- Spectral cut-off parameter `C_ε ≥ 1` for globally `L_F`-Lipschitz nonlinearities (`thm:3`). -/
def cutoffParamCase1 (T t s M_G L_F ε : ℝ) : ℝ :=
  max 1 ((2 / (T + t + s / 2)) *
    Real.log (max M_G 1 * Real.exp (s / 2 + (t - T) * L_F ^ 2) / Real.sqrt ε))

/-- Definitional formula for `Papers.arxiv_2109_02870.cutoffParamCase1`. -/
theorem cutoffParamCase1_def (T t s M_G L_F ε : ℝ) :
    cutoffParamCase1 T t s M_G L_F ε =
      max 1 ((2 / (T + t + s / 2)) *
        Real.log (max M_G 1 * Real.exp (s / 2 + (t - T) * L_F ^ 2) / Real.sqrt ε)) := rfl

/-- `cutoffParamCase1` is always at least `1`. -/
theorem one_le_cutoffParamCase1 (T t s M_G L_F ε : ℝ) :
    1 ≤ cutoffParamCase1 T t s M_G L_F ε := le_max_left _ _

/-- **Uniform Hölder convergence rate on `(0, T)` for globally Lipschitz `F`** (`thm:3`):
under Gevrey smoothness on `(0, T)` bounded by `M_G` and noisy terminal `L²` data `gTε` within
`ε ∈ (0, 1)`, the regularized backward solution `uε` at cutoff `cutoffParamCase1 T t s M_G L_F ε`
converges to `u t` in `Hˢ` at rate `O(ε ^ (t / (T + t + s / 2)))` uniformly in `t ∈ (0, T)`. -/
theorem thm3_repaired_rate {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hFc : Continuous F)
    {L_F : ℝ} (hLF : 0 ≤ L_F) (hF_lip : ∀ ξ₁ ξ₂, |F ξ₁ - F ξ₂| ≤ L_F * |ξ₁ - ξ₂|)
    {M_G : ℝ} {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc 0 T u)
    (hu_gev : ∀ τ ∈ Ioo 0 T,
      MemGevrey (fun j ↦ b j - a j) s τ 1 (u τ).1 ∧
        gevreyNorm (fun j ↦ b j - a j) s τ 1 (u τ).1 ≤ M_G) :
    ∃ C > 0, ∀ ε ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T,
      ∀ gTε : realSubmodule (fun j ↦ b j - a j) 0,
        ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ ε →
        ∀ uε : ℝ → realSubmodule (fun j ↦ b j - a j) s,
          IsBackwardHeatCutMild a b hab hs F hFc t T
            (cutoffParamCase1 T t s M_G L_F ε) gTε uε →
          ‖uε t - u t‖ ≤ C * ε ^ (t / (T + t + s / 2)) := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  have hMG : 0 ≤ M_G :=
    (gevreyNorm_nonneg _ _ _ _ _).trans (hu_gev (T / 2) ⟨by linarith, by linarith⟩).2
  let B_lo : ℝ := Real.exp (-T * L_F ^ 2)
  let B_hi : ℝ := max M_G 1 * Real.exp (s / 2)
  have hBlo_pos : 0 < B_lo := Real.exp_pos _
  have hBhi1 : 1 ≤ B_hi :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by linarith))
  let C_tail : ℝ := max 1 B_lo⁻¹ * Real.exp (T + s / 4)
  let C_amp : ℝ := B_hi ^ 2 * Real.exp (T + s / 2)
  let C : ℝ := C_tail * M_G + (C_amp + T * L_F * M_G * C_tail) * Real.exp (L_F * T) + 1
  refine ⟨C, by positivity, fun ε hε t ht gTε hgT uε huε ↦ ?_⟩
  let C_cut : ℝ := cutoffParamCase1 T t s M_G L_F ε
  have hC1 : 1 ≤ C_cut := one_le_cutoffParamCase1 T t s M_G L_F ε
  have hu_gev_end := memGevrey_endpoint_of_continuousOn hT
    ((isForwardHeatMild_def a b hab hs F hFc 0 T u).1 hu).1 hu_gev
  have hu_gev_Icc : ∀ τ ∈ Icc t T,
      MemGevrey L s τ 1 (u τ).1 ∧ gevreyNorm L s τ 1 (u τ).1 ≤ M_G := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.2 with rfl | hτT
    · exact hu_gev_end
    · exact hu_gev τ ⟨ht.1.trans_le hτ.1, hτT⟩
  have hbd := norm_sub_backwardHeatCut_le ht.1.le hC1 (isForwardHeatMild_mono ht.1.le hu) huε hLF
    le_rfl hF_lip hgT (fun _ _ ↦ by rw [sub_self, norm_zero]) hu_gev_Icc ⟨le_rfl, ht.2.le⟩
  let B : ℝ := max M_G 1 * Real.exp (s / 2 + (t - T) * L_F ^ 2)
  have hBloB : B_lo ≤ B := (Real.exp_le_exp.2 (by
    have := mul_nonneg ht.1.le (sq_nonneg L_F); linarith)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right _ _))
  have hBBhi : B ≤ B_hi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    have := mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2] : t - T ≤ 0) (sq_nonneg L_F)
    linarith)) (by positivity)
  have hamp_ε : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε ≤
      C_amp * ε ^ (t / (T + t + s / 2)) :=
    ((mul_le_mul_of_nonneg_right (cutoff_amp_le ht hs0 (hBlo_pos.trans_le hBloB) hBhi1 hBBhi
      hε.1 hε.2) hε.1.le).trans_eq (_root_.mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left (rpow_neg_theta_mul_le ht hs0 hε.1.le le_rfl hε.2) (by positivity))
  rw [norm_sub_rev] at hbd
  refine (rate_combine_bound hT ht hLF hMG (by positivity) (by positivity)
    (Real.rpow_nonneg hε.1.le _) hbd (cutoff_exp_tail_le ht hs0 hBlo_pos hBloB hε.1 hε.2)
    hamp_ε).trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
    (Real.rpow_nonneg hε.1.le _))

/-- **Fixed-cutoff conditional `Hˢ` backward stability** for two solutions `u₁, u₂` of
`IsBackwardHeatCutMild` with terminal data `gT₁, gT₂` (`C_cut ≥ 1`):
`‖u₁ t - u₂ t‖ ≤ C_cut ^ (s / 2) * exp ((T - t) * (C_cut + L_F)) * ‖gT₁ - gT₂‖`. -/
theorem norm_backwardHeatCutMild_sub_le {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {Fε : ℝ → ℝ} {hFεc : Continuous Fε} {t₀ T C_cut : ℝ}
    (hC : 1 ≤ C_cut) {L_F : ℝ} (hLF : 0 ≤ L_F)
    (hFε_lip : ∀ ξ₁ ξ₂, |Fε ξ₁ - Fε ξ₂| ≤ L_F * |ξ₁ - ξ₂|)
    {gT₁ gT₂ : realSubmodule (fun j ↦ b j - a j) 0}
    {u₁ u₂ : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu₁ : IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C_cut gT₁ u₁)
    (hu₂ : IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C_cut gT₂ u₂)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ‖u₁ t - u₂ t‖ ≤
      C_cut ^ (s / 2) * Real.exp ((T - t) * (C_cut + L_F)) * ‖gT₁ - gT₂‖ := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  let ι := inclusionReal L hs0
  have hu₁_d := (isBackwardHeatCutMild_def a b hab hs Fε hFεc t₀ T C_cut gT₁ u₁).1 hu₁
  have hu₂_d := (isBackwardHeatCutMild_def a b hab hs Fε hFεc t₀ T C_cut gT₂ u₂).1 hu₂
  let φ : ℝ → ℝ := fun r ↦ Real.exp (r * C_cut) * ‖ι (u₁ r - u₂ r)‖
  have hφ_cont : ContinuousOn φ (Icc t₀ T) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (r * C_cut)).continuousOn).mul
      (ι.continuous.comp_continuousOn (hu₁_d.1.sub hu₂_d.1)).norm
  have hineq : ∀ r ∈ Icc t₀ T,
      φ r ≤ Real.exp (T * C_cut) * ‖gT₁ - gT₂‖ + L_F * ∫ τ in r..T, φ τ := by
    intro r hr
    have hi1 := intervalIntegrable_backwardHeatCutLiftReal_realCompose (hab := hab) (C := C_cut)
      hs hFεc hr hu₁_d.1
    have hi2 := intervalIntegrable_backwardHeatCutLiftReal_realCompose (hab := hab) (C := C_cut)
      hs hFεc hr hu₂_d.1
    have hi' (w : ℝ → realSubmodule L s) (hw : IntervalIntegrable (fun τ ↦
        backwardHeatCutLiftReal L 0 s (τ - r) C_cut (realComposeReal a b hab hs Fε hFεc (w τ)))
        volume r T) : IntervalIntegrable (fun τ ↦ backwardHeatCutReal L 0 (τ - r) C_cut
        (realComposeReal a b hab hs Fε hFεc (w τ))) volume r T := by
      have heq := funext fun τ ↦ inclusionReal_backwardHeatCutLiftReal hs0 (τ - r) C_cut
        (realComposeReal a b hab hs Fε hFεc (w τ))
      exact ⟨heq ▸ ι.integrable_comp hw.1, heq ▸ ι.integrable_comp hw.2⟩
    have hi1' := hi' u₁ hi1; have hi2' := hi' u₂ hi2
    have hdiff : ι (u₁ r - u₂ r) = backwardHeatCutReal L 0 (T - r) C_cut (gT₁ - gT₂) -
        ∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C_cut
          (realComposeReal a b hab hs Fε hFεc (u₁ τ) -
            realComposeReal a b hab hs Fε hFεc (u₂ τ)) := by
      rw [map_sub, hu₁_d.2 r hr, hu₂_d.2 r hr, map_sub, map_sub,
        ← ContinuousLinearMap.intervalIntegral_comp_comm ι hi1,
        ← ContinuousLinearMap.intervalIntegral_comp_comm ι hi2,
        inclusionReal_backwardHeatCutLiftReal, inclusionReal_backwardHeatCutLiftReal]
      have hc (w : ℝ → realSubmodule L s) : (∫ τ in r..T, ι (backwardHeatCutLiftReal L 0 s
          (τ - r) C_cut (realComposeReal a b hab hs Fε hFεc (w τ)))) = ∫ τ in r..T,
          backwardHeatCutReal L 0 (τ - r) C_cut (realComposeReal a b hab hs Fε hFεc (w τ)) :=
        intervalIntegral.integral_congr fun τ _ ↦ inclusionReal_backwardHeatCutLiftReal _ _ _ _
      rw [hc u₁, hc u₂, sub_sub_sub_comm, ← map_sub, ← intervalIntegral.integral_sub hi1' hi2']
      congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ (map_sub _ _ _).symm
    have h1 : Real.exp (r * C_cut) * ‖backwardHeatCutReal L 0 (T - r) C_cut (gT₁ - gT₂)‖ ≤
        Real.exp (T * C_cut) * ‖gT₁ - gT₂‖ :=
      (mul_le_mul_of_nonneg_left (norm_backwardHeatCutReal_le (sub_nonneg.2 hr.2) C_cut
        (gT₁ - gT₂)) (Real.exp_pos _).le).trans_eq (by
          rw [← _root_.mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hint_norm : Real.exp (r * C_cut) * ‖∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C_cut
        (realComposeReal a b hab hs Fε hFεc (u₁ τ) -
          realComposeReal a b hab hs Fε hFεc (u₂ τ))‖ ≤ L_F * ∫ τ in r..T, φ τ := by
      have hi12 : IntervalIntegrable (fun τ ↦ backwardHeatCutReal L 0 (τ - r) C_cut
          (realComposeReal a b hab hs Fε hFεc (u₁ τ) -
            realComposeReal a b hab hs Fε hFεc (u₂ τ))) volume r T := by
        simpa only [map_sub] using hi1'.sub hi2'
      have hi_rhs : IntervalIntegrable (fun τ ↦ L_F * φ τ) volume r T :=
        ((hφ_cont.mono (by rw [uIcc_of_le hr.2]; exact Icc_subset_Icc_left hr.1)).const_mul
          L_F).intervalIntegrable
      have hle_int : Real.exp (r * C_cut) * ‖∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C_cut
            (realComposeReal a b hab hs Fε hFεc (u₁ τ) -
              realComposeReal a b hab hs Fε hFεc (u₂ τ))‖ ≤
          ∫ τ in r..T, Real.exp (r * C_cut) * ‖backwardHeatCutReal L 0 (τ - r) C_cut
            (realComposeReal a b hab hs Fε hFεc (u₁ τ) -
              realComposeReal a b hab hs Fε hFεc (u₂ τ))‖ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hr.2)
          (Real.exp_pos _).le
      refine hle_int.trans ((intervalIntegral.integral_mono_on hr.2 (hi12.norm.const_mul _)
        hi_rhs fun τ hτ ↦ ?_).trans_eq (intervalIntegral.integral_const_mul L_F φ))
      have hb := norm_backwardHeatCutReal_le (sub_nonneg.2 hτ.1) C_cut
        (realComposeReal a b hab hs Fε hFεc (u₁ τ) - realComposeReal a b hab hs Fε hFεc (u₂ τ))
      have hlip := norm_realComposeReal_sub_le a b hab hs Fε hFεc (u₁ τ) (u₂ τ) hLF hFε_lip
      have hexp : Real.exp (r * C_cut) * Real.exp ((τ - r) * C_cut) = Real.exp (τ * C_cut) := by
        rw [← Real.exp_add]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hlip
        (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq (by
          dsimp only [φ]; rw [← _root_.mul_assoc, ← _root_.mul_assoc, hexp]; ring)
    dsimp only [φ]; rw [hdiff]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le).trans
      ((mul_add (Real.exp (r * C_cut)) _ _) ▸ add_le_add h1 hint_norm)
  have hL2 : ‖ι (u₁ t - u₂ t)‖ ≤ Real.exp ((T - t) * (C_cut + L_F)) * ‖gT₁ - gT₂‖ := by
    have hdiv := mul_le_mul_of_nonneg_left
      (norm_le_exp_of_backward_volterra_ineq hLF hφ_cont hineq ht) (Real.exp_pos (-t * C_cut)).le
    rw [← _root_.mul_assoc, ← Real.exp_add, show -t * C_cut + t * C_cut = 0 by ring,
      Real.exp_zero, one_mul] at hdiv
    refine hdiv.trans_eq ?_
    have hexp : Real.exp (-t * C_cut) * Real.exp (T * C_cut) * Real.exp (L_F * (T - t)) =
        Real.exp ((T - t) * (C_cut + L_F)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  have hproj : spectralCutProjReal L s C_cut (u₁ t - u₂ t) = u₁ t - u₂ t := by
    rw [map_sub, spectralCutProjReal_eq_self_of_isBackwardHeatCutMild hu₁ ht,
      spectralCutProjReal_eq_self_of_isBackwardHeatCutMild hu₂ ht]
  have hlift := norm_le_rpow_mul_inclusionReal_of_spectralCutProjReal (hrs := hs0) hC hproj
  rw [sub_zero] at hlift
  exact hlift.trans ((mul_le_mul_of_nonneg_left hL2
    (Real.rpow_nonneg (zero_le_one.trans hC) _)).trans_eq (by ring))

/-- **Conditional stability for regularized backward solutions** (`cor1_repaired`, Corollary 1):
combines the fixed-cutoff Lipschitz stability bound with the
`O(‖gT₁ - gT₂‖ ^ (t / (T + t + s / 2)))` Hölder stability estimate at
`cutoffParamCase1 T t s M_G L_F ε` whenever `‖gT₁ - gT₂‖ ≤ ε`. -/
theorem cor1_repaired {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {T : ℝ} {F : ℝ → ℝ} (hFc : Continuous F)
    {L_F : ℝ} (hLF : 0 ≤ L_F) (hF_lip : ∀ ξ₁ ξ₂, |F ξ₁ - F ξ₂| ≤ L_F * |ξ₁ - ξ₂|)
    (M_G : ℝ) :
    (∀ C_cut ≥ 1, ∀ t₀ ≤ T,
      ∀ gT₁ gT₂ : realSubmodule (fun j ↦ b j - a j) 0,
      ∀ u₁ u₂ : ℝ → realSubmodule (fun j ↦ b j - a j) s,
        IsBackwardHeatCutMild a b hab hs F hFc t₀ T C_cut gT₁ u₁ →
        IsBackwardHeatCutMild a b hab hs F hFc t₀ T C_cut gT₂ u₂ →
        ∀ t ∈ Icc t₀ T,
          ‖u₁ t - u₂ t‖ ≤
            C_cut ^ (s / 2) * Real.exp ((T - t) * (C_cut + L_F)) * ‖gT₁ - gT₂‖) ∧
    (∃ C > 0, ∀ ε ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T,
      ∀ gT₁ gT₂ : realSubmodule (fun j ↦ b j - a j) 0, ‖gT₁ - gT₂‖ ≤ ε →
        ∀ u₁ u₂ : ℝ → realSubmodule (fun j ↦ b j - a j) s,
          IsBackwardHeatCutMild a b hab hs F hFc t T
            (cutoffParamCase1 T t s M_G L_F ε) gT₁ u₁ →
          IsBackwardHeatCutMild a b hab hs F hFc t T
            (cutoffParamCase1 T t s M_G L_F ε) gT₂ u₂ →
          ‖u₁ t - u₂ t‖ ≤ ‖gT₁ - gT₂‖ ^ (t / (T + t + s / 2)) * C) := by
  refine ⟨fun C_cut hC t₀ _ gT₁ gT₂ u₁ u₂ hu₁ hu₂ t ht ↦
    norm_backwardHeatCutMild_sub_le hC hLF hF_lip hu₁ hu₂ ht, ?_⟩
  have hs0 := nonneg_of_div_two_lt hs
  let B_hi : ℝ := max M_G 1 * Real.exp (s / 2)
  have hBhi1 : 1 ≤ B_hi :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by linarith))
  let C : ℝ := B_hi ^ 2 * Real.exp (T + s / 2) * Real.exp (T * L_F) + 1
  refine ⟨C, by positivity, fun ε hε t ht gT₁ gT₂ hdiff u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  let C_cut : ℝ := cutoffParamCase1 T t s M_G L_F ε
  have hC1 : 1 ≤ C_cut := one_le_cutoffParamCase1 T t s M_G L_F ε
  have hbd := norm_backwardHeatCutMild_sub_le hC1 hLF hF_lip hu₁ hu₂ ⟨le_rfl, ht.2.le⟩
  let B : ℝ := max M_G 1 * Real.exp (s / 2 + (t - T) * L_F ^ 2)
  have hB_pos : 0 < B := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _)
  have hBBhi : B ≤ B_hi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    have := mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2] : t - T ≤ 0) (sq_nonneg L_F)
    linarith)) (by positivity)
  have hamp := cutoff_amp_le ht hs0 hB_pos hBhi1 hBBhi hε.1 hε.2
  have hrpow := rpow_neg_theta_mul_le ht hs0 (norm_nonneg (gT₁ - gT₂)) hdiff hε.2
  dsimp only at hamp hrpow
  have hLF_bd : Real.exp ((T - t) * L_F) ≤ Real.exp (T * L_F) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hLF)
  refine hbd.trans ?_
  rw [show Real.exp ((T - t) * (C_cut + L_F)) = Real.exp ((T - t) * C_cut) *
    Real.exp ((T - t) * L_F) by rw [← Real.exp_add]; congr 1; ring]
  calc
    C_cut ^ (s / 2) * (Real.exp ((T - t) * C_cut) * Real.exp ((T - t) * L_F)) * ‖gT₁ - gT₂‖
      = (C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut)) * ‖gT₁ - gT₂‖ *
          Real.exp ((T - t) * L_F) := by ring
    _ ≤ (B_hi ^ 2 * Real.exp (T + s / 2) * ε ^ (-((T - t + s / 2) / (T + t + s / 2)))) *
          ‖gT₁ - gT₂‖ * Real.exp (T * L_F) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hamp (norm_nonneg _)) hLF_bd
          (Real.exp_pos _).le (mul_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg hε.1.le _)) (norm_nonneg _))
    _ = (B_hi ^ 2 * Real.exp (T + s / 2) * Real.exp (T * L_F)) *
          (ε ^ (-((T - t + s / 2) / (T + t + s / 2))) * ‖gT₁ - gT₂‖) := by ring
    _ ≤ ‖gT₁ - gT₂‖ ^ (t / (T + t + s / 2)) * C := by
        calc
          _ ≤ (B_hi ^ 2 * Real.exp (T + s / 2) * Real.exp (T * L_F)) *
              ‖gT₁ - gT₂‖ ^ (t / (T + t + s / 2)) := mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ ≤ ‖gT₁ - gT₂‖ ^ (t / (T + t + s / 2)) * C := by
              rw [mul_comm _ C]
              exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
                (Real.rpow_nonneg (norm_nonneg _) _)

/-- Balanced time selection `t ∈ (0, T)` bounding `η ^ (t / (A₀ + t)) + t` by
`O(A₀ / (√((A₀ + 1)^2 + 4 A₀ log(η⁻¹)) + A₀ - 1))`. -/
theorem exists_time_balance_le {T A₀ η : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ t ∈ Ioo 0 T,
      η ^ (t / (A₀ + t)) + t ≤
        max 2 (2 / T + 1) * 2 * A₀ /
          (Real.sqrt ((A₀ + 1) ^ 2 + 4 * A₀ * Real.log η⁻¹) + A₀ - 1) := by
  let L : ℝ := Real.log η⁻¹
  have hL : 0 < L := Real.log_pos ((one_lt_inv₀ hη0).2 hη1)
  let R : ℝ := Real.sqrt ((A₀ + 1) ^ 2 + 4 * A₀ * L)
  have hR_gt : A₀ + 1 < R := (Real.sqrt_sq (by linarith)).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos hA₀ hL]))
  have hR_sq : R ^ 2 = (A₀ + 1) ^ 2 + 4 * A₀ * L := Real.sq_sqrt (by positivity)
  let t_star : ℝ := 2 * A₀ / (R + A₀ - 1)
  have ht_star_pos : 0 < t_star := div_pos (by positivity) (by linarith)
  have ht_alt : t_star = (R - (A₀ - 1)) / (2 * (L + 1)) := by
    dsimp only [t_star]; rw [div_eq_div_iff (by linarith) (by positivity)]
    have hprod : (R + (A₀ - 1)) * (R - (A₀ - 1)) = 4 * A₀ * (L + 1) := by
      calc (R + (A₀ - 1)) * (R - (A₀ - 1)) = R ^ 2 - (A₀ - 1) ^ 2 := by ring
        _ = 4 * A₀ * (L + 1) := by rw [hR_sq]; ring
    linarith [hprod]
  have hquad : (L + 1) * t_star ^ 2 + (A₀ - 1) * t_star - A₀ = 0 := by
    rw [ht_alt]
    have h1 : (L + 1) * ((R - (A₀ - 1)) / (2 * (L + 1))) ^ 2 +
        (A₀ - 1) * ((R - (A₀ - 1)) / (2 * (L + 1))) - A₀ =
        (R ^ 2 - (A₀ - 1) ^ 2 - 4 * A₀ * (L + 1)) / (4 * (L + 1)) := by
      field_simp [show L + 1 ≠ 0 by linarith]; ring
    rw [h1, hR_sq, show (A₀ + 1) ^ 2 + 4 * A₀ * L - (A₀ - 1) ^ 2 - 4 * A₀ * (L + 1) = 0 by ring,
      zero_div]
  have hpow_le : η ^ (t_star / (A₀ + t_star)) ≤ t_star := by
    have hlog_eq : -(t_star / (A₀ + t_star)) * L = 1 - t_star⁻¹ := by
      rw [eq_sub_iff_add_eq, neg_mul, neg_add_eq_sub, sub_eq_iff_eq_add]
      field_simp [ht_star_pos.ne', show A₀ + t_star ≠ 0 by positivity]; linarith [hquad]
    have hlog_le : 1 - t_star⁻¹ ≤ Real.log t_star := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 ht_star_pos); rw [Real.log_inv] at h1
      linarith
    have hη_log : Real.log (η ^ (t_star / (A₀ + t_star))) ≤ Real.log t_star := by
      rw [Real.log_rpow hη0, show Real.log η = -L by dsimp only [L]; rw [Real.log_inv]; ring]
      exact (show t_star / (A₀ + t_star) * -L = 1 - t_star⁻¹ by
        rw [← hlog_eq]; ring).le.trans hlog_le
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hη0 _) ht_star_pos).1 hη_log
  let t : ℝ := min (T / 2) t_star
  refine ⟨t, ⟨lt_min (half_pos hT) ht_star_pos, (min_le_left _ _).trans_lt (half_lt_self hT)⟩, ?_⟩
  rw [show max 2 (2 / T + 1) * 2 * A₀ / (R + A₀ - 1) = max 2 (2 / T + 1) * t_star by
    dsimp only [t_star]; ring]
  rcases le_or_gt t_star (T / 2) with ht_le | ht_gt
  · dsimp only [t]; rw [min_eq_right ht_le]
    exact (add_le_add hpow_le le_rfl).trans
      ((by ring : t_star + t_star = 2 * t_star) ▸
        mul_le_mul_of_nonneg_right (le_max_left _ _) ht_star_pos.le)
  · have h1_le : 1 ≤ (2 / T) * t_star := by
      have hmul := mul_le_mul_of_nonneg_left ht_gt.le (show (0 : ℝ) ≤ 2 / T by positivity)
      rwa [show 2 / T * (T / 2) = 1 by field_simp [hT.ne']] at hmul
    have hpow1 : η ^ (t / (A₀ + t)) ≤ 1 :=
      Real.rpow_le_one hη0.le hη1.le (div_nonneg (lt_min (half_pos hT) ht_star_pos).le
        (by positivity))
    exact (add_le_add hpow1 (min_le_right _ _)).trans
      ((add_le_add h1_le le_rfl).trans ((by ring : (2 / T) * t_star + t_star =
        (2 / T + 1) * t_star) ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) ht_star_pos.le))

/-- Algebraic combination of the Hölder error `C_r * η_err` and initial-time drift `M₁ * t_ε`
with `exists_time_balance_le`. -/
theorem initial_time_combine {C_r M₁ T s u_err t_ε η_err η : ℝ}
    (hCr : 0 < C_r) (ht_ε : 0 < t_ε) (hη0 : 0 ≤ η)
    (h1 : u_err ≤ C_r * η_err + M₁ * t_ε) (hpow : η_err = η ^ (t_ε / (T + s / 2 + t_ε)))
    (hbal : η ^ (t_ε / (T + s / 2 + t_ε)) + t_ε ≤
      max 2 (2 / T + 1) * 2 * (T + s / 2) /
        (Real.sqrt ((T + s / 2 + 1) ^ 2 + 4 * (T + s / 2) * Real.log η⁻¹) + (T + s / 2) - 1)) :
    u_err ≤ (max C_r M₁ * max 2 (2 / T + 1) * 2) * (T + s / 2) /
      (Real.sqrt ((T + s / 2 + 1) ^ 2 + 4 * (T + s / 2) * Real.log η⁻¹) + T + s / 2 - 1) := by
  calc
    u_err ≤ max C_r M₁ * (η ^ (t_ε / (T + s / 2 + t_ε)) + t_ε) :=
      h1.trans (by
        rw [hpow, mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left C_r M₁) (Real.rpow_nonneg hη0 _))
          (mul_le_mul_of_nonneg_right (le_max_right C_r M₁) ht_ε.le))
    _ ≤ (max C_r M₁ * max 2 (2 / T + 1) * 2) * (T + s / 2) /
        (Real.sqrt ((T + s / 2 + 1) ^ 2 + 4 * (T + s / 2) * Real.log η⁻¹) + T + s / 2 - 1) :=
      (mul_le_mul_of_nonneg_left hbal (le_trans hCr.le (le_max_left _ _))).trans_eq (by ring)

/-- **Initial-time logarithmic convergence rate (`thm:4`, Case 1)**: under the assumptions of
`thm3_repaired_rate` plus a time-Lipschitz bound `‖u t - u 0‖ ≤ M₁ * t` at `t = 0`, for every
`ε ∈ (0, 1)` there exists `t_ε ∈ (0, T)` such that the backward regularized solution `uε` at
`cutoffParamCase1 T t_ε s M_G L_F ε` recovers `u 0` at rate
`O((T + s / 2) / (√((T + s / 2 + 1)² + 4 (T + s / 2) log(ε⁻¹)) + T + s / 2 - 1))`. -/
theorem thm4_repaired {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hFc : Continuous F)
    {L_F : ℝ} (hLF : 0 ≤ L_F) (hF_lip : ∀ ξ₁ ξ₂, |F ξ₁ - F ξ₂| ≤ L_F * |ξ₁ - ξ₂|)
    {M_G M₁ : ℝ} {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc 0 T u)
    (hu_gev : ∀ τ ∈ Ioo 0 T,
      MemGevrey (fun j ↦ b j - a j) s τ 1 (u τ).1 ∧
        gevreyNorm (fun j ↦ b j - a j) s τ 1 (u τ).1 ≤ M_G)
    (hu_lip0 : ∀ t ∈ Ioo 0 T, ‖u t - u 0‖ ≤ M₁ * t) :
    ∃ C > 0, ∀ ε ∈ Ioo 0 1, ∃ t_ε ∈ Ioo 0 T,
      ∀ gTε : realSubmodule (fun j ↦ b j - a j) 0,
        ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ ε →
        ∀ uε : ℝ → realSubmodule (fun j ↦ b j - a j) s,
          IsBackwardHeatCutMild a b hab hs F hFc t_ε T
            (cutoffParamCase1 T t_ε s M_G L_F ε) gTε uε →
          ‖uε t_ε - u 0‖ ≤
            C * (T + s / 2) /
              (Real.sqrt ((T + s / 2 + 1) ^ 2 + 4 * (T + s / 2) * Real.log ε⁻¹) +
                T + s / 2 - 1) := by
  obtain ⟨C₃, hC₃, hrate⟩ := thm3_repaired_rate hab hs hT hFc hLF hF_lip hu hu_gev
  refine ⟨max C₃ M₁ * max 2 (2 / T + 1) * 2, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨t_ε, ht_ε, hbal⟩ := exists_time_balance_le (A₀ := T + s / 2) hT
    (by linarith [nonneg_of_div_two_lt hs]) hε.1 hε.2
  refine ⟨t_ε, ht_ε, fun gTε hgT uε huε ↦ ?_⟩
  have htri : ‖uε t_ε - u 0‖ ≤ C₃ * ε ^ (t_ε / (T + t_ε + s / 2)) + M₁ * t_ε :=
    (norm_sub_le_norm_sub_add_norm_sub (uε t_ε) (u t_ε) (u 0)).trans
      (add_le_add (hrate ε hε t_ε ht_ε gTε hgT uε huε) (hu_lip0 t_ε ht_ε))
  exact initial_time_combine hC₃ ht_ε.1 hε.1.le htri (by congr 1; ring) hbal

end Case1GloballyLipschitz

end Papers.arxiv_2109_02870
