module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2108_00585.NullCurveWeierstrass
public import Papers.arxiv_2108_00585.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Second-Order Linear ODEs, Local Liouville PDE Solver, and Cross-Ratio Rigidity

This module establishes three self-contained analytic pillars under standard Lean axioms supporting
the local solvability and uniqueness of the natural PDE system for minimal Lorentz surfaces in
$\mathbb{R}^4_2$:

1. **Second-order linear ODE** $y'' + q(t) y = 0$ on open intervals: local smooth existence via
   Picard–Lindelöf (`exists_smooth_secondOrderLinearODE`), uniqueness via Grönwall's inequality
   (`eq_zero_of_secondOrderLinearODE`), and local fundamental pairs with unit Wronskian
   (`exists_fundamental_pair_secondOrderLinearODE`).
2. **Local Liouville PDE solver**: given a smooth nonvanishing $G(t_1, t_2)$ solving
   $\partial_{t_1}\partial_{t_2} \log |G| = -2 G$, constructs smooth local one-variable functions
   $g_1(t_1)$ and $g_2(t_2)$ with $g_1' > 0$, $g_2' \neq 0$, $g_1 \neq g_2$, and
   $g_1'(t_1) g_2'(t_2) / (g_1(t_1) - g_2(t_2))^2 = G(t_1, t_2)$
   (`exists_local_liouville_solution`).
3. **Cross-ratio rigidity**: characterizes equality of the Liouville rational expression
   `liouvilleFrac` for two pairs $(g_1, g_2)$ and $(\hat{g}_1, \hat{g}_2)$ on open intervals as
   equivalence under a common nondegenerate real Möbius transformation (`liouvilleFrac_mobius`,
   `liouvilleFrac_eq_iff_mobius`).

## Main declarations

- `Papers.arxiv_2108_00585.exists_smooth_secondOrderLinearODE`
- `Papers.arxiv_2108_00585.eq_zero_of_secondOrderLinearODE`
- `Papers.arxiv_2108_00585.exists_fundamental_pair_secondOrderLinearODE`
- `Papers.arxiv_2108_00585.liouvilleFrac`, `liouvilleFrac_def`,
  `Papers.arxiv_2108_00585.exists_local_liouville_solution`
- `Papers.arxiv_2108_00585.mobius_sub_mobius`, `mobius_ne_of_ne`,
  `Papers.arxiv_2108_00585.liouvilleFrac_mobius`,
  `Papers.arxiv_2108_00585.liouvilleFrac_eq_iff_mobius`

## Source correspondence

- Analytic engine supporting `main.tex` (`arXiv:2108.00585v1`):
  - §4 (``): converse local existence and uniqueness of surfaces
    from solutions of the natural PDE system.
  - §7 (``, ``): explicit
    local representation of natural-equation solutions via one-variable functions and Möbius
    rigidity of generating quadruples.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2108_00585

/-! ### 1. Second-Order Linear ODE `y'' + q(t) y = 0` -/

section SecondOrderLinearODE

/-- Local smooth existence for the initial value problem `y'' + q(t) y = 0`, `y(t₀) = y₀`,
`y'(t₀) = v₀` around any point `t₀` of an open set `I` where `q` is `C^∞`. -/
theorem exists_smooth_secondOrderLinearODE {I : Set ℝ} {t₀ : ℝ} {q : ℝ → ℝ}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hq : ContDiffOn ℝ ∞ q I) (y₀ v₀ : ℝ) :
    ∃ r > 0, Set.Ioo (t₀ - r) (t₀ + r) ⊆ I ∧
      ∃ y : ℝ → ℝ, ContDiffOn ℝ ∞ y (Set.Ioo (t₀ - r) (t₀ + r)) ∧
        y t₀ = y₀ ∧ deriv y t₀ = v₀ ∧
        ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), deriv (deriv y) t + q t * y t = 0 := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  let δ₀ : ℝ := ε / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hε_pos
  let J₀ : Set ℝ := Set.Icc (t₀ - δ₀) (t₀ + δ₀)
  have ht₀_J₀ : t₀ ∈ J₀ := ⟨by linarith, by linarith⟩
  have hJ₀_sub : J₀ ⊆ I := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [J₀, δ₀] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hq_cont₀ : ContinuousOn q J₀ := hq.continuousOn.mono hJ₀_sub
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀_J₀⟩
    (continuous_abs.comp_continuousOn hq_cont₀)
  let M : ℝ := |q t_max|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hq_bound : ∀ t ∈ J₀, |q t| ≤ M := fun t ht ↦ ht_max ht
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p ↦ (p.2, -q t * p.1)
  let x₀ : ℝ × ℝ := (y₀, v₀)
  let K_real : ℝ := max 1 M
  have hK_ge_one : 1 ≤ K_real := le_max_left 1 M
  have hK_ge_M : M ≤ K_real := le_max_right 1 M
  let K : ℝ≥0 := ⟨K_real, by linarith⟩
  let L_real : ℝ := K_real * (‖x₀‖ + 1)
  have hL_nonneg : 0 ≤ L_real := by positivity
  let L : ℝ≥0 := ⟨L_real, hL_nonneg⟩
  let r : ℝ := min δ₀ (1 / (L_real + 1))
  have hr_pos : 0 < r := lt_min hδ₀_pos (by positivity)
  have hr_le_δ₀ : r ≤ δ₀ := min_le_left _ _
  have hr_le_inv : r ≤ 1 / (L_real + 1) := min_le_right _ _
  let Jc : Set ℝ := Set.Icc (t₀ - r) (t₀ + r)
  let Jo : Set ℝ := Set.Ioo (t₀ - r) (t₀ + r)
  have hJc_sub_J₀ : Jc ⊆ J₀ := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJo_sub_Jc : Jo ⊆ Jc := Set.Ioo_subset_Icc_self
  have hJo_sub_I : Jo ⊆ I := fun t ht ↦ hJ₀_sub (hJc_sub_J₀ (hJo_sub_Jc ht))
  let t₀' : Jc := ⟨t₀, by constructor <;> linarith⟩
  have hf_pl : IsPicardLindelof f t₀' x₀ 1 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have hqt : |q t| ≤ K_real := (hq_bound t (hJc_sub_J₀ ht)).trans hK_ge_M
      refine (LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_).lipschitzOnWith
      rw [Prod.dist_eq, Prod.dist_eq]
      change max (dist (f t p₁).1 (f t p₂).1) (dist (f t p₁).2 (f t p₂).2) ≤
        K_real * max (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)
      simp only [f, Real.dist_eq]
      have h1 : |p₁.2 - p₂.2| ≤ K_real * max |p₁.1 - p₂.1| |p₁.2 - p₂.2| :=
        calc |p₁.2 - p₂.2| ≤ max |p₁.1 - p₂.1| |p₁.2 - p₂.2| := le_max_right _ _
          _ ≤ K_real * max |p₁.1 - p₂.1| |p₁.2 - p₂.2| :=
            le_mul_of_one_le_left (le_max_of_le_left (abs_nonneg _)) hK_ge_one
      have h2 : |-q t * p₁.1 - -q t * p₂.1| ≤ K_real * max |p₁.1 - p₂.1| |p₁.2 - p₂.2| := by
        have heq : -q t * p₁.1 - -q t * p₂.1 = -(q t * (p₁.1 - p₂.1)) := by ring
        rw [heq, abs_neg, abs_mul]
        calc |q t| * |p₁.1 - p₂.1| ≤ K_real * |p₁.1 - p₂.1| :=
              mul_le_mul_of_nonneg_right hqt (abs_nonneg _)
          _ ≤ K_real * max |p₁.1 - p₂.1| |p₁.2 - p₂.2| :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      exact max_le h1 h2
    · intro x _
      exact continuousOn_const.prodMk ((hq_cont₀.mono hJc_sub_J₀).neg.mul continuousOn_const)
    · intro t ht x hx
      have hqt : |q t| ≤ K_real := (hq_bound t (hJc_sub_J₀ ht)).trans hK_ge_M
      have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have hsub : ‖x - x₀‖ ≤ (1 : ℝ) := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
        calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + 1 := by linarith
      rw [Prod.norm_def]
      change max ‖(f t x).1‖ ‖(f t x).2‖ ≤ L_real
      simp only [f, Real.norm_eq_abs]
      have h1 : |x.2| ≤ L_real :=
        calc |x.2| = ‖x.2‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖x‖ := norm_snd_le x
          _ ≤ ‖x₀‖ + 1 := hx_norm
          _ ≤ K_real * (‖x₀‖ + 1) := le_mul_of_one_le_left (by positivity) hK_ge_one
      have h2 : |-q t * x.1| ≤ L_real := by
        rw [abs_mul, abs_neg]
        calc |q t| * |x.1| ≤ K_real * ‖x‖ :=
              mul_le_mul hqt (norm_fst_le x) (abs_nonneg _) (by linarith)
          _ ≤ K_real * (‖x₀‖ + 1) := mul_le_mul_of_nonneg_left hx_norm (by linarith)
      exact max_le h1 h2
    · simp only [t₀', add_sub_cancel_left, sub_sub_cancel, max_self,
        NNReal.coe_one, NNReal.coe_zero, sub_zero]
      change L_real * r ≤ 1
      calc L_real * r ≤ L_real * (1 / (L_real + 1)) :=
            mul_le_mul_of_nonneg_left hr_le_inv hL_nonneg
        _ = L_real / (L_real + 1) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨αF, hfixed⟩ :=
    ODE.FunSpace.exists_isFixedPt_next hf_pl (Metric.mem_closedBall_self le_rfl)
  let α : ℝ → ℝ × ℝ := αF.compProj
  have hα_cont : ContinuousOn α Jc := αF.continuous_compProj.continuousOn
  have hα_picard : ∀ t ∈ Jc, α t = ODE.picard f t₀ x₀ α t := fun t ht ↦ by
    have hpt := (ODE.FunSpace.isFixedPt_next_iff hf_pl _).mp hfixed ⟨t, ht⟩
    dsimp only [α, t₀', ODE.picard_apply] at hpt ⊢
    rwa [ODE.FunSpace.compProj_of_mem ht]
  have hα_t₀ : α t₀ = x₀ := by
    rw [hα_picard t₀ t₀'.2, ODE.picard_apply₀]
  have hf_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (Function.uncurry f) (Jc ×ˢ Set.univ) := by
    have hq_cd :
        ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun z : ℝ × (ℝ × ℝ) ↦ q z.1) (Jc ×ˢ Set.univ) :=
      (hq.mono (hJc_sub_J₀.trans hJ₀_sub)).comp contDiff_fst.contDiffOn fun z hz ↦ hz.1
    have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun z : ℝ × (ℝ × ℝ) ↦ z.2.2) (Jc ×ˢ Set.univ) :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    have h2 : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun z : ℝ × (ℝ × ℝ) ↦ -q z.1 * z.2.1)
        (Jc ×ˢ Set.univ) :=
      hq_cd.neg.mul (contDiff_fst.comp contDiff_snd).contDiffOn
    exact h1.prodMk h2
  have hα_cd_Jc : ContDiffOn ℝ ∞ α Jc := by
    have hpic := ODE.contDiffOn_enat_picard_Icc (n := ⊤) t₀'.2 hf_cd hα_cont
      (fun _ _ ↦ Set.mem_univ _) x₀ hα_picard
    exact hpic.congr hα_picard
  have hα_deriv : ∀ t ∈ Jo, HasDerivAt α (f t (α t)) t := fun t ht ↦ by
    have hdw := ODE.hasDerivWithinAt_picard_Icc t₀'.2 hf_cd.continuousOn hα_cont
      (fun _ _ ↦ Set.mem_univ _) x₀ (hJo_sub_Jc ht)
    have hda : HasDerivAt (ODE.picard f t₀ x₀ α) (f t (α t)) t :=
      hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have heq : α =ᶠ[𝓝 t] ODE.picard f t₀ x₀ α :=
      Filter.Eventually.mono (Icc_mem_nhds ht.1 ht.2) hα_picard
    exact hda.congr_of_eventuallyEq heq
  let y : ℝ → ℝ := fun t ↦ (α t).1
  let v : ℝ → ℝ := fun t ↦ (α t).2
  have hy_cd : ContDiffOn ℝ ∞ y Jo := contDiff_fst.comp_contDiffOn (hα_cd_Jc.mono hJo_sub_Jc)
  have hy_deriv : ∀ t ∈ Jo, deriv y t = v t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα_deriv t ht)).deriv
  have ht₀_Jo : t₀ ∈ Jo := ⟨by linarith, by linarith⟩
  refine ⟨r, hr_pos, hJo_sub_I, y, hy_cd, ?_, ?_, fun t ht ↦ ?_⟩
  · simp [y, hα_t₀, x₀]
  · rw [hy_deriv t₀ ht₀_Jo]; simp [v, hα_t₀, x₀]
  · have hev : deriv y =ᶠ[𝓝 t] v := Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) hy_deriv
    have hv_der : deriv v t = -q t * y t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα_deriv t ht)).deriv
    rw [hev.deriv_eq, hv_der]
    ring

private lemma eq_zero_of_secondOrderLinearODE_right {I : Set ℝ} {t₀ t : ℝ} {q y : ℝ → ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hle : t₀ ≤ t)
    (hq : ContinuousOn q I) (hy : ContDiffOn ℝ 2 y I) (hy0 : y t₀ = 0) (hy'0 : deriv y t₀ = 0)
    (hode : ∀ s ∈ I, deriv (deriv y) s + q s * y s = 0) : y t = 0 := by
  have hsub : Set.Icc t₀ t ⊆ I := hIc.ordConnected.out ht₀ ht
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, Set.left_mem_Icc.mpr hle⟩
    (continuous_abs.comp_continuousOn (hq.mono hsub))
  let M : ℝ := |q s_max|
  let K : ℝ := max 1 M
  have hK1 : 1 ≤ K := le_max_left 1 M
  have hKM : M ≤ K := le_max_right 1 M
  let z : ℝ → ℝ × ℝ := fun s ↦ (y s, deriv y s)
  let z' : ℝ → ℝ × ℝ := fun s ↦ (deriv y s, -q s * y s)
  have hy' : ContDiffOn ℝ 1 (deriv y) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
      (by rwa [show (1 : ℕ∞ω) + 1 = 2 by norm_num]) |>.2.2
  have hz_cont : ContinuousOn z (Set.Icc t₀ t) :=
    (hy.continuousOn.mono hsub).prodMk (hy'.continuousOn.mono hsub)
  have hz_deriv : ∀ s ∈ Set.Ico t₀ t, HasDerivWithinAt z (z' s) (Set.Ici s) s := fun s hs ↦ by
    have hsI : s ∈ I := hsub (Set.Ico_subset_Icc_self hs)
    have h1 : HasDerivAt y (deriv y s) s :=
      ((hy.contDiffAt (hI.mem_nhds hsI)).differentiableAt two_ne_zero).hasDerivAt
    have h2 : HasDerivAt (deriv y) (-q s * y s) s := by
      have hd := ((hy'.contDiffAt (hI.mem_nhds hsI)).differentiableAt one_ne_zero).hasDerivAt
      rwa [show deriv (deriv y) s = -q s * y s by linarith [hode s hsI]] at hd
    exact (h1.prodMk h2).hasDerivWithinAt
  have hz_bound : ∀ s ∈ Set.Ico t₀ t, ‖z' s‖ ≤ K * ‖z s‖ := fun s hs ↦ by
    have hqs : |q s| ≤ K := (hs_max (Set.Ico_subset_Icc_self hs)).trans hKM
    rw [Prod.norm_def]
    simp only [z', Real.norm_eq_abs]
    have h1 : |deriv y s| ≤ K * ‖z s‖ :=
      calc |deriv y s| = ‖(z s).2‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z s‖ := norm_snd_le (z s)
        _ ≤ K * ‖z s‖ := le_mul_of_one_le_left (norm_nonneg _) hK1
    have h2 : |-q s * y s| ≤ K * ‖z s‖ := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul hqs (norm_fst_le (z s)) (abs_nonneg _) (by linarith)
    exact max_le h1 h2
  have hz0 : z t₀ = 0 := Prod.ext hy0 hy'0
  have hzt := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hz_cont hz_deriv hz0 hz_bound
    t (Set.right_mem_Icc.mpr hle)
  exact congrArg Prod.fst hzt

/-- Uniqueness for the second-order linear ODE `y'' + q(t) y = 0` on an open preconnected set `I`:
any `C²` solution with `y(t₀) = 0` and `y'(t₀) = 0` vanishes identically on `I`. -/
theorem eq_zero_of_secondOrderLinearODE {I : Set ℝ} {t₀ : ℝ} {q y : ℝ → ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hq : ContinuousOn q I) (hy : ContDiffOn ℝ 2 y I)
    (hy0 : y t₀ = 0) (hy'0 : deriv y t₀ = 0)
    (hode : ∀ t ∈ I, deriv (deriv y) t + q t * y t = 0) :
    ∀ t ∈ I, y t = 0 := fun t ht ↦ by
  rcases le_total t₀ t with hle | hge
  · exact eq_zero_of_secondOrderLinearODE_right hI hIc ht₀ ht hle hq hy hy0 hy'0 hode
  · let Ineg : Set ℝ := Neg.neg ⁻¹' I
    have hIneg_open : IsOpen Ineg := hI.preimage continuous_neg
    have hIneg_eq : Ineg = Neg.neg '' I := by
      ext s
      exact ⟨fun hs ↦ ⟨-s, hs, neg_neg s⟩, fun ⟨r, hr, hrs⟩ ↦ by simpa [Ineg, ← hrs] using hr⟩
    have hIneg_conn : IsPreconnected Ineg := by
      rw [hIneg_eq]
      exact hIc.image Neg.neg continuous_neg.continuousOn
    have ht₀_neg : -t₀ ∈ Ineg := by simpa [Ineg] using ht₀
    have ht_neg : -t ∈ Ineg := by simpa [Ineg] using ht
    let qneg : ℝ → ℝ := fun s ↦ q (-s)
    let yneg : ℝ → ℝ := fun s ↦ y (-s)
    have hqneg : ContinuousOn qneg Ineg := hq.comp continuous_neg.continuousOn fun _ hs ↦ hs
    have hyneg : ContDiffOn ℝ 2 yneg Ineg := hy.comp contDiff_neg.contDiffOn fun _ hs ↦ hs
    have hy' : ContDiffOn ℝ 1 (deriv y) I :=
      (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
        (by rwa [show (1 : ℕ∞ω) + 1 = 2 by norm_num]) |>.2.2
    have hderiv_yneg : ∀ s ∈ Ineg, deriv yneg s = -deriv y (-s) := fun s hs ↦ by
      have hd : HasDerivAt y (deriv y (-s)) (-s) :=
        ((hy.contDiffAt (hI.mem_nhds hs)).differentiableAt two_ne_zero).hasDerivAt
      have hc : HasDerivAt yneg (deriv y (-s) * -1) s := hd.comp s (hasDerivAt_neg s)
      exact (hc.congr_deriv (by ring)).deriv
    have hode_neg : ∀ s ∈ Ineg, deriv (deriv yneg) s + qneg s * yneg s = 0 := fun s hs ↦ by
      have hev : deriv yneg =ᶠ[𝓝 s] fun r ↦ -deriv y (-r) :=
        Filter.Eventually.mono (hIneg_open.mem_nhds hs) hderiv_yneg
      have hd2 : HasDerivAt (deriv y) (deriv (deriv y) (-s)) (-s) :=
        ((hy'.contDiffAt (hI.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
      have hc2 : HasDerivAt (fun r ↦ deriv y (-r)) (deriv (deriv y) (-s) * -1) s :=
        hd2.comp s (hasDerivAt_neg s)
      have hcomp : HasDerivAt (fun r ↦ -deriv y (-r)) (deriv (deriv y) (-s)) s :=
        hc2.neg.congr_deriv (by ring)
      rw [hev.deriv_eq, hcomp.deriv]
      exact hode (-s) hs
    have h0 : yneg (-t) = 0 :=
      eq_zero_of_secondOrderLinearODE_right hIneg_open hIneg_conn ht₀_neg ht_neg
        (neg_le_neg hge) hqneg hyneg (by simpa [yneg] using hy0)
        (by rw [hderiv_yneg (-t₀) ht₀_neg, neg_neg, hy'0, neg_zero]) hode_neg
    simpa [yneg] using h0

/-- Existence of a local fundamental pair `(ψ, φ)` of smooth solutions to `y'' + q(t) y = 0`
around `t₀ ∈ I` with initial values `(1, 0)` and `(0, 1)`, constant Wronskian `1`, and spanning
all `C²` solutions on the interval `(t₀ - r, t₀ + r)`. -/
theorem exists_fundamental_pair_secondOrderLinearODE {I : Set ℝ} {t₀ : ℝ} {q : ℝ → ℝ}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hq : ContDiffOn ℝ ∞ q I) :
    ∃ r > 0, Set.Ioo (t₀ - r) (t₀ + r) ⊆ I ∧
      ∃ ψ φ : ℝ → ℝ,
        ContDiffOn ℝ ∞ ψ (Set.Ioo (t₀ - r) (t₀ + r)) ∧
        ContDiffOn ℝ ∞ φ (Set.Ioo (t₀ - r) (t₀ + r)) ∧
        ψ t₀ = 1 ∧ deriv ψ t₀ = 0 ∧ φ t₀ = 0 ∧ deriv φ t₀ = 1 ∧
        (∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), deriv (deriv ψ) t + q t * ψ t = 0) ∧
        (∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), deriv (deriv φ) t + q t * φ t = 0) ∧
        (∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), ψ t * deriv φ t - deriv ψ t * φ t = 1) ∧
        (∀ y : ℝ → ℝ, ContDiffOn ℝ 2 y (Set.Ioo (t₀ - r) (t₀ + r)) →
          (∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), deriv (deriv y) t + q t * y t = 0) →
          ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), y t = y t₀ * ψ t + deriv y t₀ * φ t) := by
  obtain ⟨r₁, hr₁, hsub₁, ψ, hψ_cd, hψ0, hψ'0, hψ_ode⟩ :=
    exists_smooth_secondOrderLinearODE hI ht₀ hq 1 0
  obtain ⟨r₂, hr₂, _, φ, hφ_cd, hφ0, hφ'0, hφ_ode⟩ :=
    exists_smooth_secondOrderLinearODE hI ht₀ hq 0 1
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let J : Set ℝ := Set.Ioo (t₀ - r) (t₀ + r)
  have hJ_sub₁ : J ⊆ Set.Ioo (t₀ - r₁) (t₀ + r₁) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left r₁ r₂], by linarith [ht.2, min_le_left r₁ r₂]⟩
  have hJ_sub₂ : J ⊆ Set.Ioo (t₀ - r₂) (t₀ + r₂) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_right r₁ r₂], by linarith [ht.2, min_le_right r₁ r₂]⟩
  have hJ_sub : J ⊆ I := hJ_sub₁.trans hsub₁
  have hψJ : ContDiffOn ℝ ∞ ψ J := hψ_cd.mono hJ_sub₁
  have hφJ : ContDiffOn ℝ ∞ φ J := hφ_cd.mono hJ_sub₂
  have hψ'J : ContDiffOn ℝ ∞ (deriv ψ) J := hψJ.deriv_of_isOpen isOpen_Ioo (le_refl ∞)
  have hφ'J : ContDiffOn ℝ ∞ (deriv φ) J := hφJ.deriv_of_isOpen isOpen_Ioo (le_refl ∞)
  have ht₀_J : t₀ ∈ J := ⟨by linarith, by linarith⟩
  have hW : ∀ t ∈ J, ψ t * deriv φ t - deriv ψ t * φ t = 1 := fun t ht ↦ by
    let W : ℝ → ℝ := fun s ↦ ψ s * deriv φ s - deriv ψ s * φ s
    have hW_hd : ∀ s ∈ J, HasDerivAt W 0 s := fun s hs ↦ by
      have hdψ :=
        ((hψJ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      have hdφ :=
        ((hφJ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      have hdψ' :=
        ((hψ'J.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      have hdφ' :=
        ((hφ'J.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      have hd := (hdψ.mul hdφ').sub (hdψ'.mul hdφ)
      refine hd.congr_deriv ?_
      have h1 := hψ_ode s (hJ_sub₁ hs)
      have h2 := hφ_ode s (hJ_sub₂ hs)
      linear_combination ψ s * h2 - φ s * h1
    have hW_diff : DifferentiableOn ℝ W J := fun s hs ↦
      (hW_hd s hs).differentiableAt.differentiableWithinAt
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hW_diff
      (fun s hs ↦ (hW_hd s hs).deriv) ht ht₀_J
    simpa [W, hψ0, hψ'0, hφ0, hφ'0] using hconst
  refine ⟨r, hr, hJ_sub, ψ, φ, hψJ, hφJ, hψ0, hψ'0, hφ0, hφ'0,
    fun t ht ↦ hψ_ode t (hJ_sub₁ ht), fun t ht ↦ hφ_ode t (hJ_sub₂ ht), hW, ?_⟩
  intro y hy hy_ode t ht
  let z : ℝ → ℝ := fun s ↦ y s - y t₀ * ψ s - deriv y t₀ * φ s
  have hz_cd : ContDiffOn ℝ 2 z J :=
    (hy.sub (contDiffOn_const.mul (hψJ.of_le (by simp)))).sub
      (contDiffOn_const.mul (hφJ.of_le (by simp)))
  have hy'J : ContDiffOn ℝ 1 (deriv y) J :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
      (by rwa [show (1 : ℕ∞ω) + 1 = 2 by norm_num]) |>.2.2
  have hz_deriv : ∀ s ∈ J, deriv z s = deriv y s - y t₀ * deriv ψ s - deriv y t₀ * deriv φ s :=
    fun s hs ↦ by
      have hdy :=
        ((hy.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt two_ne_zero).hasDerivAt
      have hdψ :=
        ((hψJ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      have hdφ :=
        ((hφJ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      exact ((hdy.sub (hdψ.const_mul (y t₀))).sub (hdφ.const_mul (deriv y t₀))).deriv
  have hz_ode : ∀ s ∈ J, deriv (deriv z) s + q s * z s = 0 := fun s hs ↦ by
    have hev : deriv z =ᶠ[𝓝 s] fun r ↦ deriv y r - y t₀ * deriv ψ r - deriv y t₀ * deriv φ r :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) hz_deriv
    have hdy' :=
      ((hy'J.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
    have hdψ' :=
      ((hψ'J.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hdφ' :=
      ((hφ'J.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun r ↦ deriv y r - y t₀ * deriv ψ r - deriv y t₀ * deriv φ r)
        (deriv (deriv y) s - y t₀ * deriv (deriv ψ) s - deriv y t₀ * deriv (deriv φ) s) s :=
      (hdy'.sub (hdψ'.const_mul (y t₀))).sub (hdφ'.const_mul (deriv y t₀))
    rw [hev.deriv_eq, hd2.deriv]
    dsimp only [z]
    linear_combination hy_ode s hs - y t₀ * hψ_ode s (hJ_sub₁ hs) -
      deriv y t₀ * hφ_ode s (hJ_sub₂ hs)
  have hz0 : z t₀ = 0 := by simp [z, hψ0, hφ0]
  have hz'0 : deriv z t₀ = 0 := by rw [hz_deriv t₀ ht₀_J, hψ'0, hφ'0]; ring
  have hzt := eq_zero_of_secondOrderLinearODE isOpen_Ioo isPreconnected_Ioo ht₀_J
    (hq.continuousOn.mono hJ_sub) hz_cd hz0 hz'0 hz_ode t ht
  dsimp only [z] at hzt
  linarith

end SecondOrderLinearODE

/-! ### 2. Local Liouville PDE Solver (`∂_{t₁} ∂_{t₂} log |G| = -2 G`) -/

section LocalLiouvillePDE

/-- Liouville rational expression `g₁'(t₁) g₂'(t₂) / (g₁(t₁) - g₂(t₂))²`. -/
noncomputable def liouvilleFrac (g₁ g₂ : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  deriv g₁ t₁ * deriv g₂ t₂ / (g₁ t₁ - g₂ t₂) ^ 2

/-- Definitional unfolding of `liouvilleFrac`. -/
theorem liouvilleFrac_def (g₁ g₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    liouvilleFrac g₁ g₂ t₁ t₂ = deriv g₁ t₁ * deriv g₂ t₂ / (g₁ t₁ - g₂ t₂) ^ 2 := rfl

private lemma hasDerivAt_slice_u_of_contDiffOn {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    HasDerivAt (fun s ↦ f (s, p.2)) (partialU f p) p.1 := by
  have hd : DifferentiableAt ℝ (fun s ↦ f (s, p.2)) p.1 :=
    ((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  simpa [partialU_def] using hd.hasDerivAt

private lemma hasDerivAt_slice_v_of_contDiffOn {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    HasDerivAt (fun s ↦ f (p.1, s)) (partialV f p) p.2 := by
  have hd : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 :=
    ((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  simpa [partialV_def] using hd.hasDerivAt

private lemma liouville_const_sign {B₁ B₂ : Set ℝ} {t₁₀ t₂₀ : ℝ} {G : ℝ × ℝ → ℝ}
    (hB₁c : IsPreconnected B₁) (hB₂c : IsPreconnected B₂)
    (ht₁₀ : t₁₀ ∈ B₁) (ht₂₀ : t₂₀ ∈ B₂)
    (hG_cont : ContinuousOn G (B₁ ×ˢ B₂))
    (hG_ne : ∀ p ∈ B₁ ×ˢ B₂, G p ≠ 0) :
    let σ : ℝ := if 0 < G (t₁₀, t₂₀) then 1 else -1
    (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ B₁ ×ˢ B₂, 0 < σ * G p := by
  intro σ
  have hσ_pm : σ = 1 ∨ σ = -1 := by
    dsimp only [σ]; split_ifs <;> simp
  have hσ_ne : σ ≠ 0 := by rcases hσ_pm with h | h <;> norm_num [h]
  have h0_pos : 0 < σ * G (t₁₀, t₂₀) := by
    dsimp only [σ]
    split_ifs with h
    · simpa using h
    · have hne := hG_ne (t₁₀, t₂₀) ⟨ht₁₀, ht₂₀⟩
      have hlt : G (t₁₀, t₂₀) < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      linarith
  refine ⟨hσ_pm, fun p hp ↦ ?_⟩
  by_contra hle
  have hne : σ * G p ≠ 0 := mul_ne_zero hσ_ne (hG_ne p hp)
  have hlt : σ * G p < 0 := lt_of_le_of_ne (not_lt.mp hle) hne
  have himg : IsPreconnected ((fun q ↦ σ * G q) '' (B₁ ×ˢ B₂)) :=
    (hB₁c.prod hB₂c).image _ (continuousOn_const.mul hG_cont)
  have h0_mem : (0 : ℝ) ∈ (fun q ↦ σ * G q) '' (B₁ ×ˢ B₂) :=
    himg.ordConnected.out ⟨p, hp, rfl⟩ ⟨(t₁₀, t₂₀), ⟨ht₁₀, ht₂₀⟩, rfl⟩ ⟨hlt.le, h0_pos.le⟩
  rcases h0_mem with ⟨q, hq, hq0⟩
  exact mul_ne_zero hσ_ne (hG_ne q hq) hq0

private lemma liouville_schwarzian_indep_snd {B₁ B₂ : Set ℝ} {t₂₀ : ℝ} {σ : ℝ} {u : ℝ × ℝ → ℝ}
    (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂) (hB₂c : IsPreconnected B₂) (ht₂₀ : t₂₀ ∈ B₂)
    (hu : ContDiffOn ℝ ∞ u (B₁ ×ˢ B₂))
    (hliouv : ∀ p ∈ B₁ ×ˢ B₂, partialUV u p = -2 * σ * Real.exp (u p)) :
    let Q : ℝ × ℝ → ℝ := fun p ↦ partialUU u p - partialU u p ^ 2 / 2
    ContDiffOn ℝ ∞ Q (B₁ ×ˢ B₂) ∧ ∀ t₁ ∈ B₁, ∀ t₂ ∈ B₂, Q (t₁, t₂) = Q (t₁, t₂₀) := by
  intro Q
  have hB : IsOpen (B₁ ×ˢ B₂) := hB₁.prod hB₂
  have hu_u : ContDiffOn ℝ ∞ (partialU u) (B₁ ×ˢ B₂) := contDiffOn_partialU hB hu (by simp)
  have hu_uu : ContDiffOn ℝ ∞ (partialUU u) (B₁ ×ˢ B₂) := contDiffOn_partialU hB hu_u (by simp)
  have hQ_cd : ContDiffOn ℝ ∞ Q (B₁ ×ˢ B₂) := hu_uu.sub ((hu_u.pow 2).div_const 2)
  have hQ_v_zero : ∀ p ∈ B₁ ×ˢ B₂, partialV Q p = 0 := fun p hp ↦ by
    have h1 : HasDerivAt (fun s ↦ partialUU u (p.1, s)) (partialV (partialUU u) p) p.2 :=
      hasDerivAt_slice_v_of_contDiffOn hB hu_uu hp
    have h2 : HasDerivAt (fun s ↦ partialU u (p.1, s)) (partialVU u p) p.2 := by
      simpa [partialVU_def] using hasDerivAt_slice_v_of_contDiffOn hB hu_u hp
    have h2sq : HasDerivAt (fun s ↦ partialU u (p.1, s) ^ 2 / 2)
        (partialU u p * partialVU u p) p.2 := by
      convert (h2.pow 2).div_const 2 using 1
      ring
    have hQ_hd : HasDerivAt (fun s ↦ Q (p.1, s))
        (partialV (partialUU u) p - partialU u p * partialVU u p) p.2 := h1.sub h2sq
    have hmix1 : partialV (partialUU u) p = partialU (partialVU u) p := by
      change partialVU (partialU u) p = partialU (partialVU u) p
      rw [← partialUV_eq_partialVU hB (hu_u.of_le (by simp)) hp, partialUV_def]
      rfl
    have hmix2 : partialU (partialVU u) p = partialU (fun q ↦ -2 * σ * Real.exp (u q)) p :=
      partialU_congr hB (fun q hq ↦ by
        rw [← partialUV_eq_partialVU hB (hu.of_le (by simp)) hq, hliouv q hq]) hp
    have hexp_u : partialU (fun q ↦ -2 * σ * Real.exp (u q)) p =
        -2 * σ * Real.exp (u p) * partialU u p := by
      have hd := (((hasDerivAt_slice_u_of_contDiffOn hB hu hp).exp).const_mul (-2 * σ)).deriv
      rw [partialU_def, hd]; ring
    have hsym : partialVU u p = -2 * σ * Real.exp (u p) := by
      rw [← partialUV_eq_partialVU hB (hu.of_le (by simp)) hp, hliouv p hp]
    rw [partialV_def, hQ_hd.deriv, hmix1, hmix2, hexp_u, hsym]
    ring
  refine ⟨hQ_cd, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hdiff : DifferentiableOn ℝ (fun s ↦ Q (t₁, s)) B₂ := fun s hs ↦
    (hasDerivAt_slice_v_of_contDiffOn hB hQ_cd (p := (t₁, s))
      ⟨ht₁, hs⟩).differentiableAt.differentiableWithinAt
  exact hB₂.is_const_of_deriv_eq_zero hB₂c hdiff (fun s hs ↦ by
    simpa [partialV_def] using hQ_v_zero (t₁, s) ⟨ht₁, hs⟩) ht₂ ht₂₀

private lemma liouville_W_ode_and_wronskian {B₁ B₂ : Set ℝ} {σ : ℝ} {u : ℝ × ℝ → ℝ}
    (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂) (hu : ContDiffOn ℝ ∞ u (B₁ ×ˢ B₂))
    (hliouv : ∀ p ∈ B₁ ×ˢ B₂, partialUV u p = -2 * σ * Real.exp (u p)) :
    let W : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-u p / 2)
    let Q : ℝ × ℝ → ℝ := fun p ↦ partialUU u p - partialU u p ^ 2 / 2
    ContDiffOn ℝ ∞ W (B₁ ×ˢ B₂) ∧
    (∀ p ∈ B₁ ×ˢ B₂, 0 < W p) ∧
    (∀ t₁ ∈ B₁, ∀ t₂ ∈ B₂,
      deriv (deriv (fun s ↦ W (s, t₂))) t₁ + (Q (t₁, t₂) / 2) * W (t₁, t₂) = 0) ∧
    (∀ p ∈ B₁ ×ˢ B₂, partialUV W p * W p - partialU W p * partialV W p = σ) := by
  intro W Q
  have hB : IsOpen (B₁ ×ˢ B₂) := hB₁.prod hB₂
  have hW_cd : ContDiffOn ℝ ∞ W (B₁ ×ˢ B₂) := (hu.neg.div_const 2).exp
  have hW_pos : ∀ p ∈ B₁ ×ˢ B₂, 0 < W p := fun _ _ ↦ Real.exp_pos _
  have hu_u : ContDiffOn ℝ ∞ (partialU u) (B₁ ×ˢ B₂) := contDiffOn_partialU hB hu (by simp)
  have hW_v : ContDiffOn ℝ ∞ (partialV W) (B₁ ×ˢ B₂) := contDiffOn_partialV hB hW_cd (by simp)
  have hW_u_eq : ∀ p ∈ B₁ ×ˢ B₂, partialU W p = -(partialU u p / 2) * W p := fun p hp ↦ by
    have hd : HasDerivAt (fun s ↦ W (s, p.2))
        (Real.exp (-u p / 2) * (-partialU u p / 2)) p.1 :=
      (((hasDerivAt_slice_u_of_contDiffOn hB hu hp).neg).div_const 2).exp
    rw [partialU_def, hd.deriv]; dsimp only [W]; ring
  refine ⟨hW_cd, hW_pos, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂
    have hev : deriv (fun s ↦ W (s, t₂)) =ᶠ[𝓝 t₁]
        fun s ↦ -(partialU u (s, t₂) / 2) * W (s, t₂) :=
      Filter.Eventually.mono (hB₁.mem_nhds ht₁) fun s hs ↦ by
        simpa [partialU_def] using hW_u_eq (s, t₂) ⟨hs, ht₂⟩
    have hd_u : HasDerivAt (fun s ↦ -(partialU u (s, t₂) / 2))
        (-(partialUU u (t₁, t₂) / 2)) t₁ := by
      have h := hasDerivAt_slice_u_of_contDiffOn hB hu_u (p := (t₁, t₂)) ⟨ht₁, ht₂⟩
      exact ((h.div_const 2).neg : HasDerivAt (fun s ↦ -(partialU u (s, t₂) / 2)) _ t₁)
    have hd_W : HasDerivAt (fun s ↦ W (s, t₂)) (-(partialU u (t₁, t₂) / 2) * W (t₁, t₂)) t₁ := by
      have h := hasDerivAt_slice_u_of_contDiffOn hB hW_cd (p := (t₁, t₂)) ⟨ht₁, ht₂⟩
      rwa [hW_u_eq (t₁, t₂) ⟨ht₁, ht₂⟩] at h
    have hd_prod : HasDerivAt (fun s ↦ -(partialU u (s, t₂) / 2) * W (s, t₂))
        (-(partialUU u (t₁, t₂) / 2) * W (t₁, t₂) +
          -(partialU u (t₁, t₂) / 2) * (-(partialU u (t₁, t₂) / 2) * W (t₁, t₂))) t₁ :=
      hd_u.mul hd_W
    rw [hev.deriv_eq, hd_prod.deriv]
    dsimp only [Q]
    ring
  · intro p hp
    have hu_eq_W : ∀ q ∈ B₁ ×ˢ B₂, u q = -2 * Real.log (W q) := fun q _ ↦ by
      dsimp only [W]; rw [Real.log_exp]; ring
    have hu_v_eq : ∀ q ∈ B₁ ×ˢ B₂, partialV u q = -2 * (partialV W q / W q) := fun q hq ↦ by
      rw [partialV_congr hB hu_eq_W hq, partialV_def]
      have hd := ((hasDerivAt_slice_v_of_contDiffOn hB hW_cd hq).log (hW_pos q hq).ne').const_mul
        (-2)
      exact hd.deriv
    have huv_eq : partialUV u p =
        -2 * ((partialUV W p * W p - partialV W p * partialU W p) / W p ^ 2) := by
      rw [partialUV_def, partialU_congr hB hu_v_eq hp, partialU_def]
      have hd1 : HasDerivAt (fun s ↦ partialV W (s, p.2)) (partialUV W p) p.1 := by
        simpa [partialUV_def] using hasDerivAt_slice_u_of_contDiffOn hB hW_v hp
      have hd2 : HasDerivAt (fun s ↦ W (s, p.2)) (partialU W p) p.1 :=
        hasDerivAt_slice_u_of_contDiffOn hB hW_cd hp
      exact ((hd1.div hd2 (hW_pos p hp).ne').const_mul (-2)).deriv
    have hW_sq : W p ^ 2 * Real.exp (u p) = 1 := by
      dsimp only [W]
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      have h0 : -u p / 2 + -u p / 2 + u p = 0 := by ring
      rw [h0, Real.exp_zero]
    have hli := hliouv p hp
    rw [huv_eq] at hli
    have hWp_ne : W p ≠ 0 := (hW_pos p hp).ne'
    have hmul : -2 * (partialUV W p * W p - partialV W p * partialU W p) =
        -2 * σ * (W p ^ 2 * Real.exp (u p)) := by
      have h1 := congrArg (· * W p ^ 2) hli
      have hdiv : -2 * ((partialUV W p * W p - partialV W p * partialU W p) / W p ^ 2) *
          W p ^ 2 = -2 * (partialUV W p * W p - partialV W p * partialU W p) := by
        field_simp [hWp_ne]
      rw [hdiv] at h1
      linarith
    rw [hW_sq, mul_one] at hmul
    linarith

private lemma liouville_AB_wronskian {J₁' B₂ : Set ℝ} {t₁₀ σ : ℝ} {W : ℝ × ℝ → ℝ}
    {ψt φt At Bt : ℝ → ℝ} (hJ₁' : IsOpen J₁') (hB₂ : IsOpen B₂) (ht₁₀ : t₁₀ ∈ J₁')
    (hψt : ContDiffOn ℝ ∞ ψt J₁') (hφt : ContDiffOn ℝ ∞ φt J₁')
    (hAt : ContDiffOn ℝ ∞ At B₂) (hBt : ContDiffOn ℝ ∞ Bt B₂)
    (hW_eq : ∀ t₁ ∈ J₁', ∀ t₂ ∈ B₂, W (t₁, t₂) = At t₂ * ψt t₁ + Bt t₂ * φt t₁)
    (hwr_ψ : ∀ t₁ ∈ J₁', ψt t₁ * deriv φt t₁ - deriv ψt t₁ * φt t₁ = 1)
    (hwr_W : ∀ t₁ ∈ J₁', ∀ t₂ ∈ B₂,
      partialUV W (t₁, t₂) * W (t₁, t₂) - partialU W (t₁, t₂) * partialV W (t₁, t₂) = σ) :
    ∀ t₂ ∈ B₂, At t₂ * deriv Bt t₂ - deriv At t₂ * Bt t₂ = σ := fun t₂ ht₂ ↦ by
  have hdψ : HasDerivAt ψt (deriv ψt t₁₀) t₁₀ :=
    ((hψt.contDiffAt (hJ₁'.mem_nhds ht₁₀)).differentiableAt (by simp)).hasDerivAt
  have hdφ : HasDerivAt φt (deriv φt t₁₀) t₁₀ :=
    ((hφt.contDiffAt (hJ₁'.mem_nhds ht₁₀)).differentiableAt (by simp)).hasDerivAt
  have hdA : HasDerivAt At (deriv At t₂) t₂ :=
    ((hAt.contDiffAt (hB₂.mem_nhds ht₂)).differentiableAt (by simp)).hasDerivAt
  have hdB : HasDerivAt Bt (deriv Bt t₂) t₂ :=
    ((hBt.contDiffAt (hB₂.mem_nhds ht₂)).differentiableAt (by simp)).hasDerivAt
  have hWu : partialU W (t₁₀, t₂) = At t₂ * deriv ψt t₁₀ + Bt t₂ * deriv φt t₁₀ := by
    have hev : (fun s ↦ W (s, t₂)) =ᶠ[𝓝 t₁₀] fun s ↦ At t₂ * ψt s + Bt t₂ * φt s :=
      Filter.Eventually.mono (hJ₁'.mem_nhds ht₁₀) fun s hs ↦ hW_eq s hs t₂ ht₂
    rw [partialU_def, hev.deriv_eq]
    exact ((hdψ.const_mul (At t₂)).add (hdφ.const_mul (Bt t₂))).deriv
  have hWv_all : ∀ t₁ ∈ J₁',
      partialV W (t₁, t₂) = deriv At t₂ * ψt t₁ + deriv Bt t₂ * φt t₁ := fun t₁ ht₁ ↦ by
    have hev : (fun s ↦ W (t₁, s)) =ᶠ[𝓝 t₂] fun s ↦ At s * ψt t₁ + Bt s * φt t₁ :=
      Filter.Eventually.mono (hB₂.mem_nhds ht₂) fun s hs ↦ hW_eq t₁ ht₁ s hs
    rw [partialV_def, hev.deriv_eq]
    exact ((hdA.mul_const (ψt t₁)).add (hdB.mul_const (φt t₁))).deriv
  have hWuv : partialUV W (t₁₀, t₂) =
      deriv At t₂ * deriv ψt t₁₀ + deriv Bt t₂ * deriv φt t₁₀ := by
    have hev : (fun s ↦ partialV W (s, t₂)) =ᶠ[𝓝 t₁₀]
        fun s ↦ deriv At t₂ * ψt s + deriv Bt t₂ * φt s :=
      Filter.Eventually.mono (hJ₁'.mem_nhds ht₁₀) hWv_all
    rw [partialUV_def, partialU_def, hev.deriv_eq]
    exact ((hdψ.const_mul (deriv At t₂)).add (hdφ.const_mul (deriv Bt t₂))).deriv
  have hkey := hwr_W t₁₀ ht₁₀ t₂ ht₂
  rw [hW_eq t₁₀ ht₁₀ t₂ ht₂, hWu, hWv_all t₁₀ ht₁₀, hWuv] at hkey
  have hident :
      (deriv At t₂ * deriv ψt t₁₀ + deriv Bt t₂ * deriv φt t₁₀) *
          (At t₂ * ψt t₁₀ + Bt t₂ * φt t₁₀) -
        (At t₂ * deriv ψt t₁₀ + Bt t₂ * deriv φt t₁₀) *
          (deriv At t₂ * ψt t₁₀ + deriv Bt t₂ * φt t₁₀) =
      (At t₂ * deriv Bt t₂ - deriv At t₂ * Bt t₂) *
        (ψt t₁₀ * deriv φt t₁₀ - deriv ψt t₁₀ * φt t₁₀) := by ring
  rw [hident, hwr_ψ t₁₀ ht₁₀, mul_one] at hkey
  exact hkey

/-- Local solvability of the real Liouville PDE `∂_{t₁} ∂_{t₂} log |G| = -2 G`: around any point
`(t₁₀, t₂₀)` of an open rectangle `I₁ ×ˢ I₂` where `G` is smooth and nonvanishing, there exist
local smooth one-variable functions `g₁, g₂` with `g₁' > 0`, `g₂' ≠ 0`, `g₁ ≠ g₂`, and
`liouvilleFrac g₁ g₂ t₁ t₂ = G (t₁, t₂)`. -/
theorem exists_local_liouville_solution {I₁ I₂ : Set ℝ} {t₁₀ t₂₀ : ℝ} {G : ℝ × ℝ → ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (ht₁₀ : t₁₀ ∈ I₁) (ht₂₀ : t₂₀ ∈ I₂)
    (hG : ContDiffOn ℝ ∞ G (I₁ ×ˢ I₂))
    (hG_ne : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, G (t₁, t₂) ≠ 0)
    (hliouv : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      partialUV (fun t ↦ Real.log |G t|) (t₁, t₂) = -2 * G (t₁, t₂)) :
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      Set.Ioo (t₁₀ - δ₁) (t₁₀ + δ₁) ⊆ I₁ ∧ Set.Ioo (t₂₀ - δ₂) (t₂₀ + δ₂) ⊆ I₂ ∧
      ∃ g₁ g₂ : ℝ → ℝ,
        ContDiffOn ℝ ∞ g₁ (Set.Ioo (t₁₀ - δ₁) (t₁₀ + δ₁)) ∧
        ContDiffOn ℝ ∞ g₂ (Set.Ioo (t₂₀ - δ₂) (t₂₀ + δ₂)) ∧
        (∀ t₁ ∈ Set.Ioo (t₁₀ - δ₁) (t₁₀ + δ₁), 0 < deriv g₁ t₁) ∧
        (∀ t₂ ∈ Set.Ioo (t₂₀ - δ₂) (t₂₀ + δ₂), deriv g₂ t₂ ≠ 0) ∧
        (∀ t₁ ∈ Set.Ioo (t₁₀ - δ₁) (t₁₀ + δ₁), ∀ t₂ ∈ Set.Ioo (t₂₀ - δ₂) (t₂₀ + δ₂),
          g₁ t₁ ≠ g₂ t₂ ∧ liouvilleFrac g₁ g₂ t₁ t₂ = G (t₁, t₂)) := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hI₁ t₁₀ ht₁₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hI₂ t₂₀ ht₂₀
  let B₁ : Set ℝ := Set.Ioo (t₁₀ - r₁) (t₁₀ + r₁)
  let B₂ : Set ℝ := Set.Ioo (t₂₀ - r₂) (t₂₀ + r₂)
  have hB₁_sub : B₁ ⊆ I₁ := fun t ht ↦ hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hB₂_sub : B₂ ⊆ I₂ := fun t ht ↦ hball₂ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have ht₁₀_B₁ : t₁₀ ∈ B₁ := ⟨by linarith, by linarith⟩
  have ht₂₀_B₂ : t₂₀ ∈ B₂ := ⟨by linarith, by linarith⟩
  have hB_sub : B₁ ×ˢ B₂ ⊆ I₁ ×ˢ I₂ := Set.prod_mono hB₁_sub hB₂_sub
  let σ : ℝ := if 0 < G (t₁₀, t₂₀) then 1 else -1
  obtain ⟨hσ_pm, hσG_pos⟩ := liouville_const_sign isPreconnected_Ioo isPreconnected_Ioo
    ht₁₀_B₁ ht₂₀_B₂ (hG.continuousOn.mono hB_sub) (fun p hp ↦ hG_ne p.1 (hB₁_sub hp.1)
      p.2 (hB₂_sub hp.2))
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; rcases hσ_pm with h | h <;> norm_num [h]
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; rcases hσ_pm with h | h <;> norm_num [h]
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; rcases hσ_pm with h | h <;> norm_num [h]
  let u : ℝ × ℝ → ℝ := fun p ↦ Real.log |G p|
  have habs_G : ∀ p ∈ B₁ ×ˢ B₂, |G p| = σ * G p := fun p hp ↦ by
    have hpos := hσG_pos p hp
    calc |G p| = 1 * |G p| := (one_mul _).symm
      _ = |σ| * |G p| := by rw [hσ_abs]
      _ = |σ * G p| := (abs_mul σ (G p)).symm
      _ = σ * G p := abs_of_pos hpos
  have hG_eq_exp : ∀ p ∈ B₁ ×ˢ B₂, G p = σ * Real.exp (u p) := fun p hp ↦ by
    dsimp only [u]
    rw [Real.exp_log (abs_pos.mpr (hG_ne p.1 (hB₁_sub hp.1) p.2 (hB₂_sub hp.2))), habs_G p hp]
    calc G p = 1 * G p := (one_mul _).symm
      _ = σ ^ 2 * G p := by rw [hσ_sq]
      _ = σ * (σ * G p) := by ring
  have hu_cd : ContDiffOn ℝ ∞ u (B₁ ×ˢ B₂) := by
    have hlog : ContDiffOn ℝ ∞ (fun p ↦ Real.log (σ * G p)) (B₁ ×ˢ B₂) :=
      (contDiffOn_const.mul (hG.mono hB_sub)).log fun p hp ↦ (hσG_pos p hp).ne'
    exact hlog.congr fun p hp ↦ by dsimp only [u]; rw [habs_G p hp]
  have hliouv_exp : ∀ p ∈ B₁ ×ˢ B₂, partialUV u p = -2 * σ * Real.exp (u p) := fun p hp ↦ by
    rw [hliouv p.1 (hB₁_sub hp.1) p.2 (hB₂_sub hp.2), hG_eq_exp p hp]; ring
  let Q : ℝ × ℝ → ℝ := fun p ↦ partialUU u p - partialU u p ^ 2 / 2
  obtain ⟨hQ_cd, hQ_const⟩ := liouville_schwarzian_indep_snd isOpen_Ioo isOpen_Ioo
    isPreconnected_Ioo ht₂₀_B₂ hu_cd hliouv_exp
  let W : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-u p / 2)
  obtain ⟨hW_cd, hW_pos, hW_ode, hW_wr⟩ :=
    liouville_W_ode_and_wronskian isOpen_Ioo isOpen_Ioo hu_cd hliouv_exp
  let q₁ : ℝ → ℝ := fun t₁ ↦ Q (t₁, t₂₀)
  have hq₁_cd : ContDiffOn ℝ ∞ q₁ B₁ :=
    hQ_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t₁ ht₁ ↦ ⟨ht₁, ht₂₀_B₂⟩
  obtain ⟨r₁', hr₁', hJ₁'_sub, ψ, φ, hψ_cd, hφ_cd, hψ0, _, hφ0, _, _, _, hwr_ψ, hspan⟩ :=
    exists_fundamental_pair_secondOrderLinearODE isOpen_Ioo ht₁₀_B₁ (hq₁_cd.div_const 2)
  let J₁' : Set ℝ := Set.Ioo (t₁₀ - r₁') (t₁₀ + r₁')
  have ht₁₀_J₁' : t₁₀ ∈ J₁' := ⟨by linarith, by linarith⟩
  let A : ℝ → ℝ := fun t₂ ↦ W (t₁₀, t₂)
  let Bfun : ℝ → ℝ := fun t₂ ↦ partialU W (t₁₀, t₂)
  have hA_cd : ContDiffOn ℝ ∞ A B₂ :=
    hW_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t₂ ht₂ ↦ ⟨ht₁₀_B₁, ht₂⟩
  have hBfun_cd : ContDiffOn ℝ ∞ Bfun B₂ :=
    (contDiffOn_partialU (isOpen_Ioo.prod isOpen_Ioo) hW_cd (by simp)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun t₂ ht₂ ↦ ⟨ht₁₀_B₁, ht₂⟩
  have hW_span : ∀ t₁ ∈ J₁', ∀ t₂ ∈ B₂, W (t₁, t₂) = A t₂ * ψ t₁ + Bfun t₂ * φ t₁ :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      have hslice : ContDiffOn ℝ 2 (fun s ↦ W (s, t₂)) J₁' :=
        (hW_cd.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
          fun s hs ↦ ⟨hJ₁'_sub hs, ht₂⟩
      have hode_slice : ∀ s ∈ J₁',
          deriv (deriv (fun r ↦ W (r, t₂))) s + (q₁ s / 2) * W (s, t₂) = 0 := fun s hs ↦ by
        have h := hW_ode s (hJ₁'_sub hs) t₂ ht₂
        rwa [hQ_const s (hJ₁'_sub hs) t₂ ht₂] at h
      simpa [A, Bfun, partialU_def] using hspan (fun s ↦ W (s, t₂)) hslice hode_slice t₁ ht₁
  let c : ℝ := if Bfun t₂₀ = 0 then 1 else 0
  let ψt : ℝ → ℝ := fun t₁ ↦ ψ t₁ - c * φ t₁
  let Bt : ℝ → ℝ := fun t₂ ↦ Bfun t₂ + c * A t₂
  have hψt_cd : ContDiffOn ℝ ∞ ψt J₁' := hψ_cd.sub (contDiffOn_const.mul hφ_cd)
  have hBt_cd : ContDiffOn ℝ ∞ Bt B₂ := hBfun_cd.add (contDiffOn_const.mul hA_cd)
  have hψt0 : ψt t₁₀ = 1 := by simp [ψt, hψ0, hφ0]
  have hBt0_ne : Bt t₂₀ ≠ 0 := by
    dsimp only [Bt, c]
    split_ifs with h0
    · rw [h0, zero_add, one_mul]; exact (hW_pos (t₁₀, t₂₀) ⟨ht₁₀_B₁, ht₂₀_B₂⟩).ne'
    · rw [zero_mul, add_zero]; exact h0
  have hW_span_t : ∀ t₁ ∈ J₁', ∀ t₂ ∈ B₂, W (t₁, t₂) = A t₂ * ψt t₁ + Bt t₂ * φ t₁ :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [hW_span t₁ ht₁ t₂ ht₂]; dsimp only [ψt, Bt]; ring
  have hwr_ψt : ∀ t₁ ∈ J₁', ψt t₁ * deriv φ t₁ - deriv ψt t₁ * φ t₁ = 1 := fun t₁ ht₁ ↦ by
    have hdψ := ((hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht₁)).differentiableAt (by simp)).hasDerivAt
    have hdφ := ((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht₁)).differentiableAt (by simp)).hasDerivAt
    have hdψt : deriv ψt t₁ = deriv ψ t₁ - c * deriv φ t₁ := (hdψ.sub (hdφ.const_mul c)).deriv
    rw [hdψt]; dsimp only [ψt]
    linear_combination hwr_ψ t₁ ht₁
  have hwr_AB : ∀ t₂ ∈ B₂, A t₂ * deriv Bt t₂ - deriv A t₂ * Bt t₂ = σ :=
    liouville_AB_wronskian isOpen_Ioo isOpen_Ioo ht₁₀_J₁' hψt_cd hφ_cd hA_cd hBt_cd
      hW_span_t hwr_ψt (fun t₁ ht₁ t₂ ht₂ ↦ hW_wr (t₁, t₂) ⟨hJ₁'_sub ht₁, ht₂⟩)
  have hψt_ev : ∀ᶠ t₁ in 𝓝 t₁₀, ψt t₁ ≠ 0 :=
    (hψt_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht₁₀_J₁')).eventually_ne
      (by rw [hψt0]; exact one_ne_zero)
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.mem_nhds_iff.mp (hψt_ev.and (isOpen_Ioo.mem_nhds ht₁₀_J₁'))
  have hBt_ev : ∀ᶠ t₂ in 𝓝 t₂₀, Bt t₂ ≠ 0 :=
    (hBt_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht₂₀_B₂)).eventually_ne hBt0_ne
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.mem_nhds_iff.mp (hBt_ev.and (isOpen_Ioo.mem_nhds ht₂₀_B₂))
  let J₁ : Set ℝ := Set.Ioo (t₁₀ - δ₁) (t₁₀ + δ₁)
  let J₂ : Set ℝ := Set.Ioo (t₂₀ - δ₂) (t₂₀ + δ₂)
  have hJ₁_ball : ∀ t₁ ∈ J₁, t₁ ∈ Metric.ball t₁₀ δ₁ := fun t₁ ht₁ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2]
  have hJ₂_ball : ∀ t₂ ∈ J₂, t₂ ∈ Metric.ball t₂₀ δ₂ := fun t₂ ht₂ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht₂.1, ht₂.2]
  have hJ₁_sub' : J₁ ⊆ J₁' := fun t₁ ht₁ ↦ (hδ₁_prop (hJ₁_ball t₁ ht₁)).2
  have hJ₂_sub' : J₂ ⊆ B₂ := fun t₂ ht₂ ↦ (hδ₂_prop (hJ₂_ball t₂ ht₂)).2
  have hψt_ne : ∀ t₁ ∈ J₁, ψt t₁ ≠ 0 := fun t₁ ht₁ ↦ (hδ₁_prop (hJ₁_ball t₁ ht₁)).1
  have hBt_ne : ∀ t₂ ∈ J₂, Bt t₂ ≠ 0 := fun t₂ ht₂ ↦ (hδ₂_prop (hJ₂_ball t₂ ht₂)).1
  let g₁ : ℝ → ℝ := fun t₁ ↦ φ t₁ / ψt t₁
  let g₂ : ℝ → ℝ := fun t₂ ↦ -A t₂ / Bt t₂
  have hg₁_deriv : ∀ t₁ ∈ J₁, deriv g₁ t₁ = 1 / ψt t₁ ^ 2 := fun t₁ ht₁ ↦ by
    have hdφ := ((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds (hJ₁_sub' ht₁))).differentiableAt
      (by simp)).hasDerivAt
    have hdψt := ((hψt_cd.contDiffAt (isOpen_Ioo.mem_nhds (hJ₁_sub' ht₁))).differentiableAt
      (by simp)).hasDerivAt
    have hwr := hwr_ψt t₁ (hJ₁_sub' ht₁)
    have hnum : deriv φ t₁ * ψt t₁ - φ t₁ * deriv ψt t₁ = 1 := by linarith
    exact ((hdφ.div hdψt (hψt_ne t₁ ht₁)).congr_deriv (by rw [hnum])).deriv
  have hg₂_deriv : ∀ t₂ ∈ J₂, deriv g₂ t₂ = σ / Bt t₂ ^ 2 := fun t₂ ht₂ ↦ by
    have hdA := ((hA_cd.contDiffAt (isOpen_Ioo.mem_nhds (hJ₂_sub' ht₂))).differentiableAt
      (by simp)).hasDerivAt
    have hdBt := ((hBt_cd.contDiffAt (isOpen_Ioo.mem_nhds (hJ₂_sub' ht₂))).differentiableAt
      (by simp)).hasDerivAt
    have hwr := hwr_AB t₂ (hJ₂_sub' ht₂)
    have hdneg : HasDerivAt (fun s ↦ -A s) (-deriv A t₂) t₂ := hdA.neg
    exact ((hdneg.div hdBt (hBt_ne t₂ ht₂)).congr_deriv (by
      have hnum : -deriv A t₂ * Bt t₂ - -A t₂ * deriv Bt t₂ = σ := by linarith
      rw [hnum])).deriv
  refine ⟨δ₁, hδ₁, δ₂, hδ₂, hJ₁_sub'.trans (hJ₁'_sub.trans hB₁_sub), hJ₂_sub'.trans hB₂_sub,
    g₁, g₂, (hφ_cd.mono hJ₁_sub').div (hψt_cd.mono hJ₁_sub') hψt_ne,
    (hA_cd.mono hJ₂_sub').neg.div (hBt_cd.mono hJ₂_sub') hBt_ne,
    fun t₁ ht₁ ↦ by
      rw [hg₁_deriv t₁ ht₁]; exact div_pos one_pos (sq_pos_of_ne_zero (hψt_ne t₁ ht₁)),
    fun t₂ ht₂ ↦ by
      rw [hg₂_deriv t₂ ht₂]; exact div_ne_zero hσ_ne (pow_ne_zero 2 (hBt_ne t₂ ht₂)),
    fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hmemB : (t₁, t₂) ∈ B₁ ×ˢ B₂ := ⟨hJ₁'_sub (hJ₁_sub' ht₁), hJ₂_sub' ht₂⟩
  have hW_pos_pt : 0 < W (t₁, t₂) := hW_pos (t₁, t₂) hmemB
  have hψ_pt : ψt t₁ ≠ 0 := hψt_ne t₁ ht₁
  have hB_pt : Bt t₂ ≠ 0 := hBt_ne t₂ ht₂
  have hdiff : g₁ t₁ - g₂ t₂ = W (t₁, t₂) / (ψt t₁ * Bt t₂) := by
    dsimp only [g₁, g₂]
    rw [hW_span_t t₁ (hJ₁_sub' ht₁) t₂ (hJ₂_sub' ht₂)]
    field_simp [hψ_pt, hB_pt]
    ring
  have hG_W : G (t₁, t₂) = σ / W (t₁, t₂) ^ 2 := by
    rw [hG_eq_exp (t₁, t₂) hmemB]
    have hW_sq : W (t₁, t₂) ^ 2 * Real.exp (u (t₁, t₂)) = 1 := by
      dsimp only [W]
      rw [sq, ← Real.exp_add, ← Real.exp_add,
        show -u (t₁, t₂) / 2 + -u (t₁, t₂) / 2 + u (t₁, t₂) = 0 by ring, Real.exp_zero]
    rw [eq_div_iff (pow_ne_zero 2 hW_pos_pt.ne')]
    calc σ * Real.exp (u (t₁, t₂)) * W (t₁, t₂) ^ 2
        = σ * (W (t₁, t₂) ^ 2 * Real.exp (u (t₁, t₂))) := by ring
      _ = σ := by rw [hW_sq, mul_one]
  refine ⟨sub_ne_zero.mp (by rw [hdiff]; exact div_ne_zero hW_pos_pt.ne' (mul_ne_zero hψ_pt hB_pt)),
    ?_⟩
  rw [liouvilleFrac_def, hg₁_deriv t₁ ht₁, hg₂_deriv t₂ ht₂, hdiff, hG_W]
  field_simp [hψ_pt, hB_pt, hW_pos_pt.ne']

end LocalLiouvillePDE

/-! ### 3. Cross-Ratio Rigidity Lemma -/

section CrossRatioRigidity

/-- Difference formula for a real Möbius transformation at two points with nonzero denominators. -/
theorem mobius_sub_mobius {a b c d x y : ℝ} (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) :
    mobius a b c d x - mobius a b c d y =
      (a * d - b * c) * (x - y) / ((c * x + d) * (c * y + d)) := by
  rw [mobius_def, mobius_def, div_sub_div _ _ hx hy]
  congr 1
  ring

/-- A nondegenerate real Möbius transformation preserves distinctness of points where its
denominator does not vanish. -/
theorem mobius_ne_of_ne {a b c d x y : ℝ} (hdet : a * d - b * c ≠ 0)
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) (hne : x ≠ y) :
    mobius a b c d x ≠ mobius a b c d y := by
  intro heq
  have hsub := sub_eq_zero.mpr heq
  rw [mobius_sub_mobius hx hy] at hsub
  exact div_ne_zero (mul_ne_zero hdet (sub_ne_zero.mpr hne)) (mul_ne_zero hx hy) hsub

/-- Invariance of `liouvilleFrac` under simultaneous action of a nondegenerate real Möbius
transformation on `g₁` and `g₂`. -/
theorem liouvilleFrac_mobius {a b c d : ℝ} (hdet : a * d - b * c ≠ 0)
    {g₁ g₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ t₁) (hg₂ : DifferentiableAt ℝ g₂ t₂)
    (hd₁ : c * g₁ t₁ + d ≠ 0) (hd₂ : c * g₂ t₂ + d ≠ 0) (hne : g₁ t₁ ≠ g₂ t₂) :
    liouvilleFrac (fun t ↦ mobius a b c d (g₁ t)) (fun t ↦ mobius a b c d (g₂ t)) t₁ t₂ =
      liouvilleFrac g₁ g₂ t₁ t₂ := by
  rw [liouvilleFrac_def, liouvilleFrac_def, deriv_mobius hg₁ hd₁, deriv_mobius hg₂ hd₂,
    mobius_sub_mobius hd₁ hd₂]
  have hsub : g₁ t₁ - g₂ t₂ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hdet, hd₁, hd₂, hsub]

private lemma injOn_of_deriv_ne_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hIc : IsPreconnected I) (hf : DifferentiableOn ℝ f I) (hf' : ∀ t ∈ I, deriv f t ≠ 0) :
    Set.InjOn f I := fun a ha b hb hab ↦ by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Set.Icc a b ⊆ I := hIc.ordConnected.out ha hb
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt (hf.continuousOn.mono hsub) hab
    exact hf' c (hsub (Set.Ioo_subset_Icc_self hc)) hc0
  · have hsub : Set.Icc b a ⊆ I := hIc.ordConnected.out hb ha
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hgt (hf.continuousOn.mono hsub) hab.symm
    exact hf' c (hsub (Set.Ioo_subset_Icc_self hc)) hc0

private lemma hasDerivAt_const_div_sub {h : ℝ → ℝ} {C A t : ℝ}
    (hh : DifferentiableAt ℝ h t) (hne : A - h t ≠ 0) :
    HasDerivAt (fun s ↦ C / (A - h s)) (C * deriv h t / (A - h t) ^ 2) t := by
  have hd : HasDerivAt (fun s ↦ A - h s) (0 - deriv h t) t :=
    (hasDerivAt_const t A).sub hh.hasDerivAt
  refine ((hasDerivAt_const t C).div hd hne).congr_deriv ?_
  ring

private lemma liouville_cross_ratio_of_eq {I₁ I₂ : Set ℝ} {r₀ s₀ : ℝ}
    (hI₁_open : IsOpen I₁) (hI₁_conn : IsPreconnected I₁) (hr₀ : r₀ ∈ I₁)
    (hI₂_open : IsOpen I₂) (hI₂_conn : IsPreconnected I₂) (hs₀ : s₀ ∈ I₂)
    {g₁ ghat₁ g₂ ghat₂ : ℝ → ℝ}
    (hg₁ : DifferentiableOn ℝ g₁ I₁) (hghat₁ : DifferentiableOn ℝ ghat₁ I₁)
    (hg₂ : DifferentiableOn ℝ g₂ I₂) (hghat₂ : DifferentiableOn ℝ ghat₂ I₂)
    (hsep : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂)
    (hsep_hat : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, ghat₁ t₁ ≠ ghat₂ t₂)
    (heq : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      liouvilleFrac ghat₁ ghat₂ t₁ t₂ = liouvilleFrac g₁ g₂ t₁ t₂) :
    ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      (ghat₁ t₁ - ghat₂ t₂) * (ghat₁ r₀ - ghat₂ s₀) * (g₁ t₁ - g₂ s₀) * (g₁ r₀ - g₂ t₂) =
        (ghat₁ t₁ - ghat₂ s₀) * (ghat₁ r₀ - ghat₂ t₂) * (g₁ t₁ - g₂ t₂) * (g₁ r₀ - g₂ s₀) := by
  have hstep1 : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      deriv ghat₁ t₁ / (ghat₁ t₁ - ghat₂ t₂) - deriv g₁ t₁ / (g₁ t₁ - g₂ t₂) =
        deriv ghat₁ t₁ / (ghat₁ t₁ - ghat₂ s₀) - deriv g₁ t₁ / (g₁ t₁ - g₂ s₀) :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      let φ : ℝ → ℝ := fun s ↦
        deriv ghat₁ t₁ / (ghat₁ t₁ - ghat₂ s) - deriv g₁ t₁ / (g₁ t₁ - g₂ s)
      have hφ_hd : ∀ s ∈ I₂, HasDerivAt φ 0 s := fun s hs ↦ by
        have hd1 := hasDerivAt_const_div_sub (C := deriv ghat₁ t₁) (A := ghat₁ t₁)
          (hghat₂.differentiableAt (hI₂_open.mem_nhds hs)) (sub_ne_zero.mpr (hsep_hat t₁ ht₁ s hs))
        have hd2 := hasDerivAt_const_div_sub (C := deriv g₁ t₁) (A := g₁ t₁)
          (hg₂.differentiableAt (hI₂_open.mem_nhds hs)) (sub_ne_zero.mpr (hsep t₁ ht₁ s hs))
        refine (hd1.sub hd2).congr_deriv ?_
        have h := heq t₁ ht₁ s hs
        rw [liouvilleFrac_def, liouvilleFrac_def] at h
        linarith
      exact hI₂_open.is_const_of_deriv_eq_zero hI₂_conn
        (fun s hs ↦ (hφ_hd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hφ_hd s hs).deriv) ht₂ hs₀
  intro t₁ ht₁ t₂ ht₂
  let ψ : ℝ → ℝ := fun r ↦
    (Real.log (ghat₁ r - ghat₂ t₂) - Real.log (ghat₁ r - ghat₂ s₀)) -
      (Real.log (g₁ r - g₂ t₂) - Real.log (g₁ r - g₂ s₀))
  have hψ_hd : ∀ r ∈ I₁, HasDerivAt ψ 0 r := fun r hr ↦ by
    have hd1 := (hghat₁.differentiableAt (hI₁_open.mem_nhds hr)).hasDerivAt
    have hd2 := (hg₁.differentiableAt (hI₁_open.mem_nhds hr)).hasDerivAt
    have hl1 := (hd1.sub_const (ghat₂ t₂)).log (sub_ne_zero.mpr (hsep_hat r hr t₂ ht₂))
    have hl2 := (hd1.sub_const (ghat₂ s₀)).log (sub_ne_zero.mpr (hsep_hat r hr s₀ hs₀))
    have hl3 := (hd2.sub_const (g₂ t₂)).log (sub_ne_zero.mpr (hsep r hr t₂ ht₂))
    have hl4 := (hd2.sub_const (g₂ s₀)).log (sub_ne_zero.mpr (hsep r hr s₀ hs₀))
    refine ((hl1.sub hl2).sub (hl3.sub hl4)).congr_deriv ?_
    linarith [hstep1 r hr t₂ ht₂]
  have hψ_const : ∀ r ∈ I₁, ψ r = ψ r₀ := fun r hr ↦
    hI₁_open.is_const_of_deriv_eq_zero hI₁_conn
      (fun s hs ↦ (hψ_hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hψ_hd s hs).deriv) hr hr₀
  let R : ℝ → ℝ := fun r ↦
    ((ghat₁ r - ghat₂ t₂) * (ghat₁ r₀ - ghat₂ s₀) * (g₁ r - g₂ s₀) * (g₁ r₀ - g₂ t₂)) /
      ((ghat₁ r - ghat₂ s₀) * (ghat₁ r₀ - ghat₂ t₂) * (g₁ r - g₂ t₂) * (g₁ r₀ - g₂ s₀))
  have hR_den : ∀ r ∈ I₁,
      (ghat₁ r - ghat₂ s₀) * (ghat₁ r₀ - ghat₂ t₂) * (g₁ r - g₂ t₂) * (g₁ r₀ - g₂ s₀) ≠ 0 :=
    fun r hr ↦
      mul_ne_zero (mul_ne_zero (mul_ne_zero
        (sub_ne_zero.mpr (hsep_hat r hr s₀ hs₀)) (sub_ne_zero.mpr (hsep_hat r₀ hr₀ t₂ ht₂)))
        (sub_ne_zero.mpr (hsep r hr t₂ ht₂))) (sub_ne_zero.mpr (hsep r₀ hr₀ s₀ hs₀))
  have hexp_log : ∀ {x : ℝ}, x ≠ 0 → Real.exp (Real.log x) = |x| := fun {x} hx ↦ by
    rw [← Real.log_abs]; exact Real.exp_log (abs_pos.mpr hx)
  have hR_abs : ∀ r ∈ I₁, |R r| = 1 := fun r hr ↦ by
    have hexp := congrArg Real.exp (hψ_const r hr)
    dsimp only [ψ] at hexp
    simp only [Real.exp_sub] at hexp
    rw [hexp_log (sub_ne_zero.mpr (hsep_hat r hr t₂ ht₂)),
      hexp_log (sub_ne_zero.mpr (hsep_hat r hr s₀ hs₀)),
      hexp_log (sub_ne_zero.mpr (hsep r hr t₂ ht₂)),
      hexp_log (sub_ne_zero.mpr (hsep r hr s₀ hs₀)),
      hexp_log (sub_ne_zero.mpr (hsep_hat r₀ hr₀ t₂ ht₂)),
      hexp_log (sub_ne_zero.mpr (hsep_hat r₀ hr₀ s₀ hs₀)),
      hexp_log (sub_ne_zero.mpr (hsep r₀ hr₀ t₂ ht₂)),
      hexp_log (sub_ne_zero.mpr (hsep r₀ hr₀ s₀ hs₀))] at hexp
    have h1 := abs_ne_zero.mpr (sub_ne_zero.mpr (hsep_hat r hr s₀ hs₀))
    have h2 := abs_ne_zero.mpr (sub_ne_zero.mpr (hsep_hat r₀ hr₀ t₂ ht₂))
    have h3 := abs_ne_zero.mpr (sub_ne_zero.mpr (hsep r hr t₂ ht₂))
    have h4 := abs_ne_zero.mpr (sub_ne_zero.mpr (hsep r₀ hr₀ s₀ hs₀))
    have h5 := abs_ne_zero.mpr (sub_ne_zero.mpr (hsep r hr s₀ hs₀))
    have h6 := abs_ne_zero.mpr (sub_ne_zero.mpr (hsep r₀ hr₀ t₂ ht₂))
    have h7 := abs_ne_zero.mpr (sub_ne_zero.mpr (hsep_hat r₀ hr₀ s₀ hs₀))
    dsimp only [R]
    simp only [abs_div, abs_mul]
    rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)]
    field_simp [h1, h2, h3, h4, h5, h6, h7] at hexp
    linarith
  have hR_r₀ : R r₀ = 1 := by
    dsimp only [R]
    rw [div_eq_one_iff_eq (hR_den r₀ hr₀)]
    ring
  have hR_cont : ContinuousOn R I₁ := by
    have hnum : ContinuousOn (fun r ↦
        (ghat₁ r - ghat₂ t₂) * (ghat₁ r₀ - ghat₂ s₀) * (g₁ r - g₂ s₀) * (g₁ r₀ - g₂ t₂)) I₁ :=
      (((hghat₁.continuousOn.sub continuousOn_const).mul continuousOn_const).mul
        (hg₁.continuousOn.sub continuousOn_const)).mul continuousOn_const
    have hden : ContinuousOn (fun r ↦
        (ghat₁ r - ghat₂ s₀) * (ghat₁ r₀ - ghat₂ t₂) * (g₁ r - g₂ t₂) * (g₁ r₀ - g₂ s₀)) I₁ :=
      (((hghat₁.continuousOn.sub continuousOn_const).mul continuousOn_const).mul
        (hg₁.continuousOn.sub continuousOn_const)).mul continuousOn_const
    exact hnum.div hden hR_den
  have hR_t₁ : R t₁ = 1 := by
    refine ((abs_eq zero_le_one).mp (hR_abs t₁ ht₁)).resolve_right fun hneg ↦ ?_
    have hsub : Set.uIcc r₀ t₁ ⊆ I₁ := hI₁_conn.ordConnected.uIcc_subset hr₀ ht₁
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_uIcc (hR_cont.mono hsub)
      (by rw [hR_r₀, hneg]; exact Set.mem_uIcc.mpr (Or.inr ⟨by norm_num, by norm_num⟩) :
        (0 : ℝ) ∈ Set.uIcc (R r₀) (R t₁))
    have habs := hR_abs z (hsub hz_mem)
    rw [hz0, abs_zero] at habs
    exact zero_ne_one habs
  exact (div_eq_one_iff_eq (hR_den t₁ ht₁)).mp hR_t₁

private lemma mobius_eq_of_linear_eq {a b c d x y : ℝ} (hdet : a * d - b * c ≠ 0)
    (heq : (c * x + d) * y = a * x + b) :
    c * x + d ≠ 0 ∧ y = mobius a b c d x := by
  have hden : c * x + d ≠ 0 := fun h0 ↦ hdet <| by
    have hnum : a * x + b = 0 := by rw [← heq, h0, zero_mul]
    linear_combination a * h0 - c * hnum
  refine ⟨hden, ?_⟩
  rw [mobius_def, eq_div_iff hden, mul_comm]
  exact heq

/-- Cross-ratio rigidity: two differentiable pairs `(g₁, g₂)` and `(ghat₁, ghat₂)` with
nonvanishing derivatives and disjoint ranges on nonempty open preconnected intervals `I₁, I₂`
produce the same `liouvilleFrac` on `I₁ ×ˢ I₂` if and only if they are related by a single
nondegenerate real Möbius transformation. -/
theorem liouvilleFrac_eq_iff_mobius {I₁ I₂ : Set ℝ}
    (hI₁_open : IsOpen I₁) (hI₁_conn : IsPreconnected I₁) (hI₁_ne : I₁.Nonempty)
    (hI₂_open : IsOpen I₂) (hI₂_conn : IsPreconnected I₂) (hI₂_ne : I₂.Nonempty)
    {g₁ ghat₁ g₂ ghat₂ : ℝ → ℝ}
    (hg₁ : DifferentiableOn ℝ g₁ I₁) (hghat₁ : DifferentiableOn ℝ ghat₁ I₁)
    (hg₂ : DifferentiableOn ℝ g₂ I₂) (hghat₂ : DifferentiableOn ℝ ghat₂ I₂)
    (hg₁' : ∀ t₁ ∈ I₁, deriv g₁ t₁ ≠ 0)
    (hg₂' : ∀ t₂ ∈ I₂, deriv g₂ t₂ ≠ 0) (hghat₂' : ∀ t₂ ∈ I₂, deriv ghat₂ t₂ ≠ 0)
    (hsep : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂)
    (hsep_hat : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, ghat₁ t₁ ≠ ghat₂ t₂) :
    (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, liouvilleFrac ghat₁ ghat₂ t₁ t₂ = liouvilleFrac g₁ g₂ t₁ t₂) ↔
      ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        (∀ t₁ ∈ I₁, c * g₁ t₁ + d ≠ 0 ∧ ghat₁ t₁ = mobius a b c d (g₁ t₁)) ∧
        (∀ t₂ ∈ I₂, c * g₂ t₂ + d ≠ 0 ∧ ghat₂ t₂ = mobius a b c d (g₂ t₂)) := by
  constructor
  · intro heq
    obtain ⟨r₀, hr₀⟩ := hI₁_ne
    obtain ⟨s₀, hs₀⟩ := hI₂_ne
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hI₁_open r₀ hr₀
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hI₂_open s₀ hs₀
    let r₁ : ℝ := r₀ + ε₁ / 2
    let s₁ : ℝ := s₀ + ε₂ / 2
    have hr₁ : r₁ ∈ I₁ := hball₁ <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [r₁]; constructor <;> linarith
    have hs₁ : s₁ ∈ I₂ := hball₂ <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [s₁]; constructor <;> linarith
    have hr_ne : r₁ ≠ r₀ := by dsimp only [r₁]; linarith
    have hs_ne : s₁ ≠ s₀ := by dsimp only [s₁]; linarith
    have hg₁_inj := injOn_of_deriv_ne_zero hI₁_conn hg₁ hg₁'
    have hg₂_inj := injOn_of_deriv_ne_zero hI₂_conn hg₂ hg₂'
    have hghat₂_inj := injOn_of_deriv_ne_zero hI₂_conn hghat₂ hghat₂'
    have hx_ne : g₁ r₁ ≠ g₁ r₀ := fun h ↦ hr_ne (hg₁_inj hr₁ hr₀ h)
    have hy_ne : g₂ s₁ ≠ g₂ s₀ := fun h ↦ hs_ne (hg₂_inj hs₁ hs₀ h)
    have hyhat_ne : ghat₂ s₁ ≠ ghat₂ s₀ := fun h ↦ hs_ne (hghat₂_inj hs₁ hs₀ h)
    have hcr := liouville_cross_ratio_of_eq hI₁_open hI₁_conn hr₀ hI₂_open hI₂_conn hs₀
      hg₁ hghat₁ hg₂ hghat₂ hsep hsep_hat heq
    have h1 : ghat₁ r₀ - ghat₂ s₁ ≠ 0 := sub_ne_zero.mpr (hsep_hat r₀ hr₀ s₁ hs₁)
    have h2 : g₁ r₀ - g₂ s₁ ≠ 0 := sub_ne_zero.mpr (hsep r₀ hr₀ s₁ hs₁)
    obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = (g₁ r₀ - g₂ s₀) / (g₁ r₀ - g₂ s₁) := ⟨_, rfl⟩
    obtain ⟨αhat, hαhat_def⟩ : ∃ αhat : ℝ, αhat = (ghat₁ r₀ - ghat₂ s₀) / (ghat₁ r₀ - ghat₂ s₁) :=
      ⟨_, rfl⟩
    have hα_mul : α * (g₁ r₀ - g₂ s₁) = g₁ r₀ - g₂ s₀ := by rw [hα_def]; exact div_mul_cancel₀ _ h2
    have hαhat_mul : αhat * (ghat₁ r₀ - ghat₂ s₁) = ghat₁ r₀ - ghat₂ s₀ := by
      rw [hαhat_def]; exact div_mul_cancel₀ _ h1
    have hα_ne : α ≠ 0 := by
      rw [hα_def]; exact div_ne_zero (sub_ne_zero.mpr (hsep r₀ hr₀ s₀ hs₀)) h2
    have hαhat_ne : αhat ≠ 0 := by
      rw [hαhat_def]; exact div_ne_zero (sub_ne_zero.mpr (hsep_hat r₀ hr₀ s₀ hs₀)) h1
    obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = αhat * ghat₂ s₁ - α * ghat₂ s₀ := ⟨_, rfl⟩
    obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = α * ghat₂ s₀ * g₂ s₁ - αhat * ghat₂ s₁ * g₂ s₀ := ⟨_, rfl⟩
    obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = αhat - α := ⟨_, rfl⟩
    obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = α * g₂ s₁ - αhat * g₂ s₀ := ⟨_, rfl⟩
    have hdet : a * d - b * c ≠ 0 := by
      have hfac : a * d - b * c = α * αhat * (g₂ s₁ - g₂ s₀) * (ghat₂ s₁ - ghat₂ s₀) := by
        rw [ha_def, hb_def, hc_def, hd_def]; ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα_ne hαhat_ne) (sub_ne_zero.mpr hy_ne))
        (sub_ne_zero.mpr hyhat_ne)
    have hg₁_mob : ∀ t₁ ∈ I₁, c * g₁ t₁ + d ≠ 0 ∧ ghat₁ t₁ = mobius a b c d (g₁ t₁) :=
      fun t₁ ht₁ ↦ by
        apply mobius_eq_of_linear_eq hdet
        have h := hcr t₁ ht₁ s₁ hs₁
        have hdiv : (ghat₁ t₁ - ghat₂ s₁) * αhat * (g₁ t₁ - g₂ s₀) =
            (ghat₁ t₁ - ghat₂ s₀) * α * (g₁ t₁ - g₂ s₁) := by
          apply mul_right_cancel₀ (mul_ne_zero h1 h2)
          linear_combination
            (ghat₁ t₁ - ghat₂ s₁) * (g₁ t₁ - g₂ s₀) * (g₁ r₀ - g₂ s₁) * hαhat_mul -
              (ghat₁ t₁ - ghat₂ s₀) * (g₁ t₁ - g₂ s₁) * (ghat₁ r₀ - ghat₂ s₁) * hα_mul + h
        rw [ha_def, hb_def, hc_def, hd_def]
        linear_combination hdiv
    have hy₀_den : c * g₂ s₀ + d ≠ 0 := by
      have hval : c * g₂ s₀ + d = α * (g₂ s₁ - g₂ s₀) := by rw [hc_def, hd_def]; ring
      rw [hval]
      exact mul_ne_zero hα_ne (sub_ne_zero.mpr hy_ne)
    have hy₀_mob : ghat₂ s₀ = mobius a b c d (g₂ s₀) := by
      rw [mobius_def, eq_div_iff hy₀_den, ha_def, hb_def, hc_def, hd_def]; ring
    refine ⟨a, b, c, d, hdet, hg₁_mob, fun t₂ ht₂ ↦ ?_⟩
    apply mobius_eq_of_linear_eq hdet
    have h := hcr r₁ hr₁ t₂ ht₂
    have hD₁ : c * g₁ r₁ + d ≠ 0 := (hg₁_mob r₁ hr₁).1
    have hD₀ : c * g₁ r₀ + d ≠ 0 := (hg₁_mob r₀ hr₀).1
    have hdiff₀ : (ghat₁ r₀ - ghat₂ s₀) * ((c * g₁ r₀ + d) * (c * g₂ s₀ + d)) =
        (a * d - b * c) * (g₁ r₀ - g₂ s₀) := by
      rw [(hg₁_mob r₀ hr₀).2, hy₀_mob, mobius_sub_mobius hD₀ hy₀_den]
      exact div_mul_cancel₀ _ (mul_ne_zero hD₀ hy₀_den)
    have hdiff₁ : (ghat₁ r₁ - ghat₂ s₀) * ((c * g₁ r₁ + d) * (c * g₂ s₀ + d)) =
        (a * d - b * c) * (g₁ r₁ - g₂ s₀) := by
      rw [(hg₁_mob r₁ hr₁).2, hy₀_mob, mobius_sub_mobius hD₁ hy₀_den]
      exact div_mul_cancel₀ _ (mul_ne_zero hD₁ hy₀_den)
    have hmul₁ : (c * g₁ r₁ + d) * ghat₁ r₁ = a * g₁ r₁ + b := by
      have hm := (hg₁_mob r₁ hr₁).2
      rw [mobius_def, eq_div_iff hD₁] at hm
      linarith
    have hmul₀ : (c * g₁ r₀ + d) * ghat₁ r₀ = a * g₁ r₀ + b := by
      have hm := (hg₁_mob r₀ hr₀).2
      rw [mobius_def, eq_div_iff hD₀] at hm
      linarith
    have hx₀y₀ : g₁ r₀ - g₂ s₀ ≠ 0 := sub_ne_zero.mpr (hsep r₀ hr₀ s₀ hs₀)
    have hx₁y₀ : g₁ r₁ - g₂ s₀ ≠ 0 := sub_ne_zero.mpr (hsep r₁ hr₁ s₀ hs₀)
    have hcancel :
        (ghat₁ r₁ - ghat₂ t₂) * (c * g₁ r₁ + d) * (g₁ r₀ - g₂ t₂) =
          (ghat₁ r₀ - ghat₂ t₂) * (c * g₁ r₀ + d) * (g₁ r₁ - g₂ t₂) := by
      have hfac_ne : (a * d - b * c) * (g₁ r₀ - g₂ s₀) * (g₁ r₁ - g₂ s₀) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hdet hx₀y₀) hx₁y₀
      apply mul_left_cancel₀ hfac_ne
      linear_combination
        (c * g₁ r₀ + d) * (c * g₁ r₁ + d) * (c * g₂ s₀ + d) * h -
          (ghat₁ r₁ - ghat₂ t₂) * (c * g₁ r₁ + d) * (g₁ r₁ - g₂ s₀) * (g₁ r₀ - g₂ t₂) * hdiff₀ +
          (ghat₁ r₀ - ghat₂ t₂) * (c * g₁ r₀ + d) * (g₁ r₁ - g₂ t₂) * (g₁ r₀ - g₂ s₀) * hdiff₁
    have hprod : (g₁ r₁ - g₁ r₀) * ((c * g₂ t₂ + d) * ghat₂ t₂ - (a * g₂ t₂ + b)) = 0 := by
      linear_combination -((g₁ r₀ - g₂ t₂) * hmul₁) + (g₁ r₁ - g₂ t₂) * hmul₀ + hcancel
    have h0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hx_ne)
    linarith
  · rintro ⟨a, b, c, d, hdet, h1, h2⟩ t₁ ht₁ t₂ ht₂
    have hev₁ : ghat₁ =ᶠ[𝓝 t₁] fun s ↦ mobius a b c d (g₁ s) :=
      Filter.Eventually.mono (hI₁_open.mem_nhds ht₁) fun s hs ↦ (h1 s hs).2
    have hev₂ : ghat₂ =ᶠ[𝓝 t₂] fun s ↦ mobius a b c d (g₂ s) :=
      Filter.Eventually.mono (hI₂_open.mem_nhds ht₂) fun s hs ↦ (h2 s hs).2
    have h_eq : liouvilleFrac ghat₁ ghat₂ t₁ t₂ =
        liouvilleFrac (fun s ↦ mobius a b c d (g₁ s)) (fun s ↦ mobius a b c d (g₂ s)) t₁ t₂ := by
      rw [liouvilleFrac_def, liouvilleFrac_def, hev₁.deriv_eq, hev₂.deriv_eq,
        (h1 t₁ ht₁).2, (h2 t₂ ht₂).2]
    rw [h_eq]
    exact liouvilleFrac_mobius hdet (hg₁.differentiableAt (hI₁_open.mem_nhds ht₁))
      (hg₂.differentiableAt (hI₂_open.mem_nhds ht₂)) (h1 t₁ ht₁).1 (h2 t₂ ht₂).1
      (hsep t₁ ht₁ t₂ ht₂)

end CrossRatioRigidity

end Papers.arxiv_2108_00585
