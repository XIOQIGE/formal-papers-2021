module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faouzi Haddouchi, "Existence results for a
   generalized fractional boundary value problem in $b$-metric space", arXiv:2106.00045 (v1),
   https://arxiv.org/abs/2106.00045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.BMetricSpace.Contraction
public import PaperLib.Topology.BMetricSpace.Geraghty
public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace
public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.HigherOrder

import PaperLib.Analysis.FractionalCalculus.CaputoInversion
import PaperLib.Analysis.FractionalEvolution.RightCaputo
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic

/-!
# Fractional Calculus and Fixed-Point Preliminaries

Formalizes Sections 2.1 and 2.2 of Faouzi Haddouchi, *Existence results for a generalized
fractional boundary value problem in $b$-metric space* (`arXiv:2106.00045v1`):

- **$\varphi$-Riemann–Liouville calculus**: left-inversion and semigroup properties of
  `MeasureTheory.psiRiemannLiouvilleIntegral` and `MeasureTheory.psiRiemannLiouvilleDeriv` (for
  both continuous and Lebesgue-integrable functions); a compiling counterexample at integer order
  $\alpha = 3$ showing why the $n = [\alpha] + 1$ kernel formula requires $n = \lceil \alpha \rceil$
  (and regularity of $I_{a^+}^{n - \alpha, \varphi} u$); and the repaired homogeneous and
  nonhomogeneous inversion characterizations.
- **Fixed-point principles in $b$-metric spaces**: Banach contraction principle and generalized
  $\gamma$-$\psi$-Geraghty fixed-point theorem via `PaperLib.Topology.BMetricSpace.Contraction`
  and `PaperLib.Topology.BMetricSpace.Geraghty`.

## Main declarations

- `Papers.arxiv_2106_00045.lemp1_1_leftInv`, `Papers.arxiv_2106_00045.lemp1_1_leftInv_ae`,
  `Papers.arxiv_2106_00045.lemp1_1_semigroup`,
  `Papers.arxiv_2106_00045.lemp1_1_semigroup_of_integrableOn`,
  `Papers.arxiv_2106_00045.lemp1_1_semigroup_ae`.
- `Papers.arxiv_2106_00045.lemp1_2_counterexample`,
  `Papers.arxiv_2106_00045.lemp1_2_homogeneous`,
  `Papers.arxiv_2106_00045.lemp1_2_inversion`,
  `Papers.arxiv_2106_00045.lemp1_2_witness`.
- `Papers.arxiv_2106_00045.thmp1_banach`, `Papers.arxiv_2106_00045.thmp2_geraghty`.

## Source correspondence

- `main.tex`, Section 2 (`arXiv:2106.00045v1`):
  - ``: `MeasureTheory.psiRiemannLiouvilleIntegral`,
    `MeasureTheory.psiRiemannLiouvilleDeriv`.
  - ``: `Papers.arxiv_2106_00045.lemp1_1_leftInv`,
    `Papers.arxiv_2106_00045.lemp1_1_leftInv_ae`,
    `Papers.arxiv_2106_00045.lemp1_1_semigroup`,
    `Papers.arxiv_2106_00045.lemp1_1_semigroup_of_integrableOn`,
    `Papers.arxiv_2106_00045.lemp1_1_semigroup_ae`.
  - ``: `Papers.arxiv_2106_00045.lemp1_2_counterexample`,
    `Papers.arxiv_2106_00045.lemp1_2_homogeneous`,
    `Papers.arxiv_2106_00045.lemp1_2_inversion`,
    `Papers.arxiv_2106_00045.lemp1_2_witness`.
  - ``, ``: `BMetric.IsBMetric`,
    `Papers.arxiv_2106_00045.thmp1_banach`.
  - ``, ``, ``: `BMetric.IsGeraghtyPsi`,
    `BMetric.IsGeraghtyTheta`, `BMetric.IsGenGammaPsiGeraghty`, `BMetric.IsGammaAdmissible`,
    `Papers.arxiv_2106_00045.thmp2_geraghty`.

## Formalization notes

- Lemma ``: under Definition `` ($n = \lfloor \alpha \rfloor + 1$),
  at integer orders $\alpha \in \mathbb{N}_+$ (in particular $\alpha = 3 \in (2, 3]$), $n = 4$
  yields the non-integrable kernel term $(\varphi(t) - \varphi(a))^{-1} \notin L^1(a, b)$; the
  repaired statements `lemp1_2_homogeneous` and `lemp1_2_inversion` use $n = \lceil \alpha \rceil$
  (so $n - 1 < \alpha \le n$, matching $n = 3$ in `\eqref{eq4}`) and regularity of a continuous
  extension $g$ of $\widetilde{I}_{a^+}^{n - \alpha, \varphi} u \circ \varphi^{-1}$ from
  $(\varphi(a), \varphi(b)]$ to $[\varphi(a), \varphi(b)]$ (witnessed on the singular kernel mode
  by `lemp1_2_witness`).
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2106_00045

/-! ### 1. Fractional Calculus Properties -/

section FractionalPreliminaries

/-- Left-inversion of the $\varphi$-Riemann–Liouville fractional derivative on continuous functions:
for $\alpha > 0$, `IsPsiScale φ a b`, $\varphi \in C^{\lfloor \alpha \rfloor + 1}([a, b])$,
$u \in C([a, b])$, and $t \in (a, b)$,
$D_{a^+}^{\alpha, \varphi}(I_{a^+}^{\alpha, \varphi} u)(t) = u(t)$. -/
theorem lemp1_1_leftInv {φ : ℝ → ℝ} {α a b t : ℝ} {u : ℝ → ℝ}
    (hφ : IsPsiScale φ a b) (hφcd : ContDiffOn ℝ (Nat.floor α + 1) φ (Icc a b))
    (hα : 0 < α) (hu : ContinuousOn u (Icc a b)) (ht : t ∈ Ioo a b) :
    psiRiemannLiouvilleDeriv φ α a (psiRiemannLiouvilleIntegral φ α a u) t = u t :=
  psiRiemannLiouvilleDeriv_psiRiemannLiouvilleIntegral hφ hφcd hα hu ht

/-- Semigroup law for the $\varphi$-Riemann–Liouville fractional integral on continuous functions:
for $\alpha, \beta > 0$, `IsPsiScale φ a b`, $u \in C([a, b])$, and $t \in [a, b]$,
$I_{a^+}^{\alpha, \varphi}(I_{a^+}^{\beta, \varphi} u)(t) = I_{a^+}^{\alpha + \beta, \varphi} u(t)$.
-/
theorem lemp1_1_semigroup {φ : ℝ → ℝ} {α β a b t : ℝ} {u : ℝ → ℝ}
    (hφ : IsPsiScale φ a b) (hα : 0 < α) (hβ : 0 < β)
    (hu : ContinuousOn u (Icc a b)) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral φ α a (psiRiemannLiouvilleIntegral φ β a u) t =
      psiRiemannLiouvilleIntegral φ (α + β) a u t :=
  psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn hφ hα hβ zero_lt_one
    (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hφ.continuousOn hu) ht

private lemma integrableOn_comp_invFun_Ioo {φ : ℝ → ℝ} {a b : ℝ} {u : ℝ → ℝ}
    (hφ : IsPsiScale φ a b) (hu : IntegrableOn u (Icc a b)) :
    IntegrableOn (u ∘ IsPsiScale.invFun φ a b) (Ioo (φ a) (φ b)) := by
  rw [← hφ.image_Ioo ⟨hφ.lt.le, le_rfl⟩,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun s hs ↦ (hφ.hasDerivWithinAt s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self)
      (hφ.injOn.mono Ioo_subset_Icc_self)]
  obtain ⟨m, M, hm, hbounds⟩ := hφ.exists_deriv_bounds
  have hprod : IntegrableOn (fun s ↦ deriv φ s * u s) (Ioo a b) := by
    refine (hu.mono_set Ioo_subset_Icc_self).bdd_mul (c := M)
      ((hφ.continuousOn_deriv.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    rw [Real.norm_of_nonneg (hm.trans_le (hbounds s hs_cc).1).le]
    exact (hbounds s hs_cc).2
  refine hprod.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
  rw [abs_of_pos (hφ.deriv_pos s hs_cc), Function.comp_apply, hφ.invFun_apply hs_cc, smul_eq_mul]

/-- Semigroup law for the $\varphi$-Riemann–Liouville fractional integral on integrable functions
when $\alpha + \beta \ge 1$: for $\alpha, \beta > 0$ with $\alpha + \beta \ge 1$,
`IsPsiScale φ a b`, $u \in L^1([a, b])$, and $t \in [a, b]$,
$I_{a^+}^{\alpha, \varphi}(I_{a^+}^{\beta, \varphi} u)(t) =
I_{a^+}^{\alpha + \beta, \varphi} u(t)$. -/
theorem lemp1_1_semigroup_of_integrableOn {φ : ℝ → ℝ} {α β a b t : ℝ} {u : ℝ → ℝ}
    (hφ : IsPsiScale φ a b) (hα : 0 < α) (hβ : 0 < β) (h1 : 1 ≤ α + β)
    (hu : IntegrableOn u (Icc a b)) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral φ α a (psiRiemannLiouvilleIntegral φ β a u) t =
      psiRiemannLiouvilleIntegral φ (α + β) a u t := by
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ ht,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ ht]
  have htb : φ t ≤ φ b := hφ.strictMonoOn.monotoneOn ht ⟨hφ.lt.le, le_rfl⟩ ht.2
  have hcongr : riemannLiouvilleIntegral α (φ a)
      (psiRiemannLiouvilleIntegral φ β a u ∘ IsPsiScale.invFun φ a b) (φ t) =
      riemannLiouvilleIntegral α (φ a)
        (riemannLiouvilleIntegral β (φ a) (u ∘ IsPsiScale.invFun φ a b)) (φ t) := by
    refine riemannLiouvilleIntegral_congr fun v hv ↦ ?_
    have hv_cc : v ∈ Icc (φ a) (φ b) := ⟨hv.1.le, hv.2.le.trans htb⟩
    simp only [Function.comp_apply,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ
        (hφ.invFun_mem_Icc hv_cc),
      hφ.apply_invFun hv_cc]
  rw [hcongr]
  exact riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα hβ h1
    (hφ.strictMonoOn.monotoneOn ⟨le_rfl, hφ.lt.le⟩ ht ht.1)
    ((integrableOn_comp_invFun_Ioo hφ hu).mono_set (Ioo_subset_Ioo_right htb))

private lemma continuousOn_riemannLiouvilleIntegral_nat_of_integrableOn
    {k : ℕ} (hk : 1 ≤ k) {c d : ℝ} (hcd : c ≤ d) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo c d)) :
    ContinuousOn (riemannLiouvilleIntegral (k : ℝ) c g) (Icc c d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hg1 : ContinuousOn (riemannLiouvilleIntegral 1 c g) (Icc c d) := by
    have hiv : IntervalIntegrable g volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr hg
    have hprim : ContinuousOn (fun w ↦ ∫ z in c..w, g z) (Icc c d) := by
      rw [← uIcc_of_le hcd]
      exact intervalIntegral.continuousOn_primitive_interval' hiv left_mem_uIcc
    refine hprim.congr fun w hw ↦ ?_
    dsimp only
    rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hw.1,
      integral_Ioc_eq_integral_Ioo]
  induction m with
  | zero =>
    simpa only [zero_add, Nat.cast_one] using hg1
  | succ m _ =>
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have heq : EqOn (riemannLiouvilleIntegral ((m + 1 + 1 : ℕ) : ℝ) c g)
        (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) c (riemannLiouvilleIntegral 1 c g))
        (Icc c d) := fun w hw ↦ by
      rw [show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      exact (riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hm1 one_pos
        (by linarith) hw.1 (hg.mono_set (Ioo_subset_Ioo_right hw.2))).symm
    exact (continuousOn_riemannLiouvilleIntegral hm1 hcd hg1).congr heq

private lemma psiDerivStep_psiRiemannLiouvilleIntegral_succ
    {φ : ℝ → ℝ} {a b s : ℝ} {u : ℝ → ℝ} (hφ : IsPsiScale φ a b)
    (hu : IntegrableOn u (Icc a b)) {k : ℕ} (hk : 1 ≤ k) (hs : s ∈ Ioo a b) :
    psiDerivStep φ (psiRiemannLiouvilleIntegral φ ((k + 1 : ℕ) : ℝ) a u) s =
      psiRiemannLiouvilleIntegral φ (k : ℝ) a u s := by
  let g : ℝ → ℝ := u ∘ IsPsiScale.invFun φ a b
  have hg : IntegrableOn g (Ioo (φ a) (φ b)) := integrableOn_comp_invFun_Ioo hφ hu
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let Ik : ℝ → ℝ := riemannLiouvilleIntegral (k : ℝ) (φ a) g
  have hIk_cont : ContinuousOn Ik (Icc (φ a) (φ b)) :=
    continuousOn_riemannLiouvilleIntegral_nat_of_integrableOn hk hφ.map_lt.le hg
  have hφs : φ s ∈ Ioo (φ a) (φ b) :=
    hφ.image_Ioo ⟨hφ.lt.le, le_rfl⟩ ▸ mem_image_of_mem φ hs
  have hIk_iv : IntervalIntegrable Ik volume (φ a) (φ s) :=
    (hIk_cont.mono
      (by rw [uIcc_of_le hφs.1.le]; exact Icc_subset_Icc_right hφs.2.le)).intervalIntegrable
  have hderiv_prim : HasDerivAt (fun w ↦ ∫ z in φ a..w, Ik z) (Ik (φ s)) (φ s) :=
    intervalIntegral.integral_hasDerivAt_right hIk_iv
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hIk_cont.mono Ioo_subset_Icc_self)
        (φ s) hφs)
      (hIk_cont.continuousAt (Icc_mem_nhds hφs.1 hφs.2))
  have hev : psiRiemannLiouvilleIntegral φ ((k + 1 : ℕ) : ℝ) a u =ᶠ[𝓝 s]
      (fun w ↦ ∫ z in φ a..w, Ik z) ∘ φ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hφt : φ t ∈ Ioo (φ a) (φ b) :=
      hφ.image_Ioo ⟨hφ.lt.le, le_rfl⟩ ▸ mem_image_of_mem φ ht
    rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ ht_cc,
      show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn one_pos hk_pos
        (by linarith) hφt.1.le (hg.mono_set (Ioo_subset_Ioo_right hφt.2.le)),
      riemannLiouvilleIntegral_one, Function.comp_apply,
      intervalIntegral.integral_of_le hφt.1.le, integral_Ioc_eq_integral_Ioo]
  have hderiv_comp : HasDerivAt ((fun w ↦ ∫ z in φ a..w, Ik z) ∘ φ)
      (Ik (φ s) * deriv φ s) s :=
    hderiv_prim.comp s (hφ.hasDerivAt_of_mem_Ioo hs)
  have hderiv : HasDerivAt (psiRiemannLiouvilleIntegral φ ((k + 1 : ℕ) : ℝ) a u)
      (Ik (φ s) * deriv φ s) s :=
    hderiv_comp.congr_of_eventuallyEq hev
  rw [psiDerivStep_def, hderiv.deriv, smul_eq_mul,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ
      (Ioo_subset_Icc_self hs)]
  have hne : deriv φ s ≠ 0 := (hφ.deriv_pos s (Ioo_subset_Icc_self hs)).ne'
  change (deriv φ s)⁻¹ * (Ik (φ s) * deriv φ s) = Ik (φ s)
  field_simp [hne]

private lemma iteratedPsiDerivStep_psiRiemannLiouvilleIntegral_succ
    {φ : ℝ → ℝ} {a b : ℝ} {u : ℝ → ℝ} (hφ : IsPsiScale φ a b)
    (hu : IntegrableOn u (Icc a b)) :
    ∀ (m : ℕ) {t : ℝ}, t ∈ Ioo a b →
      iteratedPsiDerivStep φ (m + 1) (psiRiemannLiouvilleIntegral φ ((m + 1 : ℕ) : ℝ) a u) t =
        psiDerivStep φ (psiRiemannLiouvilleIntegral φ 1 a u) t
  | 0, _, _ => by
    simp only [zero_add, Nat.cast_one, iteratedPsiDerivStep_one]
  | m + 1, t, ht => by
    have hev : psiDerivStep φ (psiRiemannLiouvilleIntegral φ ((m + 1 + 1 : ℕ) : ℝ) a u) =ᶠ[𝓝 t]
        psiRiemannLiouvilleIntegral φ ((m + 1 : ℕ) : ℝ) a u := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact psiDerivStep_psiRiemannLiouvilleIntegral_succ hφ hu (by omega) hs
    rw [iteratedPsiDerivStep_succ', iteratedPsiDerivStep_congr_of_eventuallyEq (m + 1) hev]
    exact iteratedPsiDerivStep_psiRiemannLiouvilleIntegral_succ hφ hu m ht

/-- Almost-everywhere left-inversion of the $\varphi$-Riemann–Liouville fractional derivative on
Lebesgue-integrable functions: for $\alpha > 0$, `IsPsiScale φ a b`, and $u \in L^1([a, b])$,
$D_{a^+}^{\alpha, \varphi}(I_{a^+}^{\alpha, \varphi} u)(t) = u(t)$ for Lebesgue-almost every
$t \in (a, b)$. -/
theorem lemp1_1_leftInv_ae {φ : ℝ → ℝ} {α a b : ℝ} {u : ℝ → ℝ}
    (hφ : IsPsiScale φ a b) (hα : 0 < α) (hu : IntegrableOn u (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      psiRiemannLiouvilleDeriv φ α a (psiRiemannLiouvilleIntegral φ α a u) t = u t := by
  let n : ℕ := Nat.floor α + 1
  have hn1 : 1 ≤ n := Nat.le_add_left 1 _
  have hna_pos : 0 < (n : ℝ) - α := sub_pos.mpr (by exact_mod_cast Nat.lt_floor_add_one α)
  let g : ℝ → ℝ := u ∘ IsPsiScale.invFun φ a b
  have hg : IntegrableOn g (Ioo (φ a) (φ b)) := integrableOn_comp_invFun_Ioo hφ hu
  have hiv : IntervalIntegrable g volume (φ a) (φ b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hφ.map_lt.le).mpr hg
  have hae_prim : ∀ᵐ w ∂volume.restrict (Ioo (φ a) (φ b)),
      HasDerivAt (fun x ↦ ∫ z in φ a..x, g z) (g w) w := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hae := IntervalIntegrable.ae_hasDerivAt_integral hiv
    filter_upwards [hae] with w hw hw_oo
    have hw_uicc : w ∈ uIcc (φ a) (φ b) := by
      rw [uIcc_of_le hφ.map_lt.le]
      exact Ioo_subset_Icc_self hw_oo
    have ha_uicc : φ a ∈ uIcc (φ a) (φ b) := by
      rw [uIcc_of_le hφ.map_lt.le]
      exact ⟨le_rfl, hφ.map_lt.le⟩
    exact hw hw_uicc (φ a) ha_uicc
  let N : Set ℝ := {w ∈ Ioo (φ a) (φ b) |
    ¬ HasDerivAt (fun x ↦ ∫ z in φ a..x, g z) (g w) w}
  have hN_zero : volume N = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae_prim
    convert hae_prim using 2
    ext w
    simp only [N, Set.mem_ofPred_eq, not_imp]
  have hdiff_inv : DifferentiableOn ℝ (IsPsiScale.invFun φ a b) N := fun w hw ↦
    (hφ.hasDerivAt_invFun hw.1).differentiableAt.differentiableWithinAt
  have himg_zero : volume (IsPsiScale.invFun φ a b '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff_inv hN_zero
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) himg_zero
  simp only [Set.mem_ofPred_eq, not_imp] at ht
  rcases ht with ⟨ht_oo, ht_ne⟩
  have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht_oo
  have hφt_oo : φ t ∈ Ioo (φ a) (φ b) :=
    hφ.image_Ioo ⟨hφ.lt.le, le_rfl⟩ ▸ mem_image_of_mem φ ht_oo
  refine ⟨φ t, ⟨hφt_oo, fun hd_prim ↦ ht_ne ?_⟩, hφ.invFun_apply ht_cc⟩
  have hev_semi : unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) a
      (psiRiemannLiouvilleIntegral φ α a u) =ᶠ[𝓝 t]
      psiRiemannLiouvilleIntegral φ (n : ℝ) a u := by
    filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
    have h1 : 1 ≤ ((n : ℝ) - α) + α := by
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    rw [unitalPsiRiemannLiouvilleIntegral_of_pos hna_pos,
      lemp1_1_semigroup_of_integrableOn hφ hna_pos hα h1 hu (Ioo_subset_Icc_self hs),
      sub_add_cancel]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1)
  have hev_one : psiRiemannLiouvilleIntegral φ 1 a u =ᶠ[𝓝 t]
      (fun x ↦ ∫ z in φ a..x, g z) ∘ φ := by
    filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
    have hφs : φ s ∈ Ioo (φ a) (φ b) :=
      hφ.image_Ioo ⟨hφ.lt.le, le_rfl⟩ ▸ mem_image_of_mem φ hs
    rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ
      (Ioo_subset_Icc_self hs), riemannLiouvilleIntegral_one, Function.comp_apply,
      intervalIntegral.integral_of_le hφs.1.le, integral_Ioc_eq_integral_Ioo]
  have hderiv_comp : HasDerivAt ((fun x ↦ ∫ z in φ a..x, g z) ∘ φ)
      (g (φ t) * deriv φ t) t :=
    hd_prim.comp t (hφ.hasDerivAt_of_mem_Ioo ht_oo)
  have hderiv_one : HasDerivAt (psiRiemannLiouvilleIntegral φ 1 a u)
      (g (φ t) * deriv φ t) t :=
    hderiv_comp.congr_of_eventuallyEq hev_one
  rw [psiRiemannLiouvilleDeriv_def]
  change psiRiemannLiouvilleDerivOrder φ n α a (psiRiemannLiouvilleIntegral φ α a u) t = u t
  rw [psiRiemannLiouvilleDerivOrder_def, iteratedPsiDerivStep_congr_of_eventuallyEq n hev_semi, hm,
    iteratedPsiDerivStep_psiRiemannLiouvilleIntegral_succ hφ hu m ht_oo,
    psiDerivStep_def, hderiv_one.deriv, smul_eq_mul]
  have hne : deriv φ t ≠ 0 := (hφ.deriv_pos t ht_cc).ne'
  have hgφ : g (φ t) = u t := congrArg u (hφ.invFun_apply ht_cc)
  rw [hgφ]
  field_simp [hne]

/-- Almost-everywhere semigroup law for the $\varphi$-Riemann–Liouville fractional integral on
integrable functions for arbitrary orders $\alpha, \beta > 0$: for `IsPsiScale φ a b` and
$u \in L^1([a, b])$,
$I_{a^+}^{\alpha, \varphi}(I_{a^+}^{\beta, \varphi} u)(t) =
I_{a^+}^{\alpha + \beta, \varphi} u(t)$ for Lebesgue-almost every $t \in (a, b)$. -/
theorem lemp1_1_semigroup_ae {φ : ℝ → ℝ} {α β a b : ℝ} {u : ℝ → ℝ}
    (hφ : IsPsiScale φ a b) (hα : 0 < α) (hβ : 0 < β)
    (hu : IntegrableOn u (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      psiRiemannLiouvilleIntegral φ α a (psiRiemannLiouvilleIntegral φ β a u) t =
        psiRiemannLiouvilleIntegral φ (α + β) a u t := by
  let g : ℝ → ℝ := u ∘ IsPsiScale.invFun φ a b
  have hg : IntegrableOn g (Ioo (φ a) (φ b)) := integrableOn_comp_invFun_Ioo hφ hu
  have hT : 0 < φ b - φ a := sub_pos.mpr hφ.map_lt
  let f : ℝ → ℝ := fun y ↦ g (y + φ a)
  have hf_iv : IntervalIntegrable g volume (0 + φ a) ((φ b - φ a) + φ a) := by
    rw [zero_add, sub_add_cancel]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hφ.map_lt.le).mpr hg
  have hf : IntegrableOn f (Ioo 0 (φ b - φ a)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (by simpa only [add_sub_cancel_right] using hf_iv.comp_add_right (φ a))
  have hae0 := riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae_of_integrableOn hα hβ hT hf
  have hshift : ∀ (μ : ℝ) (h : ℝ → ℝ) (x : ℝ),
      riemannLiouvilleIntegral μ (φ a) h x =
        riemannLiouvilleIntegral μ 0 (fun y ↦ h (y + φ a)) (x - φ a) := fun μ h x ↦ by
    rw [← riemannLiouvilleIntegral_comp_sub_right μ 0 (φ a) (fun y ↦ h (y + φ a)) (x - φ a)]
    simp only [zero_add, sub_add_cancel]
  have hae1 : ∀ᵐ x ∂volume.restrict (Ioo (φ a) (φ b)),
      riemannLiouvilleIntegral α (φ a) (riemannLiouvilleIntegral β (φ a) g) x =
        riemannLiouvilleIntegral (α + β) (φ a) g x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hae_vol := (measurePreserving_sub_right volume (φ a)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioo).mp hae0)
    filter_upwards [hae_vol] with x hx_imp hx
    have hx' := hx_imp ⟨sub_pos.mpr hx.1, sub_lt_sub_right hx.2 (φ a)⟩
    have hcomp : (fun y ↦ riemannLiouvilleIntegral β (φ a) g (y + φ a)) =
        riemannLiouvilleIntegral β 0 f := by
      ext y
      rw [hshift β g (y + φ a), add_sub_cancel_right]
    rw [hshift α (riemannLiouvilleIntegral β (φ a) g) x, hcomp, hshift (α + β) g x]
    exact hx'
  let N : Set ℝ := {x ∈ Ioo (φ a) (φ b) |
    riemannLiouvilleIntegral α (φ a) (riemannLiouvilleIntegral β (φ a) g) x ≠
      riemannLiouvilleIntegral (α + β) (φ a) g x}
  have hN_zero : volume N = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae1
    convert hae1 using 2
    ext x
    simp only [N, Set.mem_ofPred_eq, not_imp]
  have hdiff_inv : DifferentiableOn ℝ (IsPsiScale.invFun φ a b) N := fun x hx ↦
    (hφ.hasDerivAt_invFun hx.1).differentiableAt.differentiableWithinAt
  have himg_zero : volume (IsPsiScale.invFun φ a b '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff_inv hN_zero
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) himg_zero
  simp only [Set.mem_ofPred_eq, not_imp] at ht
  rcases ht with ⟨ht_oo, ht_ne⟩
  have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht_oo
  have hφt_oo : φ t ∈ Ioo (φ a) (φ b) :=
    hφ.image_Ioo ⟨hφ.lt.le, le_rfl⟩ ▸ mem_image_of_mem φ ht_oo
  refine ⟨φ t, ⟨hφt_oo, fun heq ↦ ht_ne ?_⟩, hφ.invFun_apply ht_cc⟩
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ ht_cc,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ ht_cc]
  have hcongr : riemannLiouvilleIntegral α (φ a)
      (psiRiemannLiouvilleIntegral φ β a u ∘ IsPsiScale.invFun φ a b) (φ t) =
      riemannLiouvilleIntegral α (φ a) (riemannLiouvilleIntegral β (φ a) g) (φ t) := by
    refine riemannLiouvilleIntegral_congr fun v hv ↦ ?_
    have hv_cc : v ∈ Icc (φ a) (φ b) := ⟨hv.1.le, hv.2.le.trans hφt_oo.2.le⟩
    simp only [Function.comp_apply, g,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ
        (hφ.invFun_mem_Icc hv_cc),
      hφ.apply_invFun hv_cc]
  exact hcongr.trans heq

/-- Integer-order counterexample for the $n = \lfloor \alpha \rfloor + 1$ kernel formula at
$\alpha = 3 \in (2, 3]$, $a = 0$, $b = 1$, and $\varphi = \mathrm{id}$: $n = 4$ produces the kernel
term $(\varphi(t) - \varphi(0))^{3 - 4} = t^{-1}$, which is continuous on $(0, 1)$ yet fails to be
Lebesgue integrable on $(0, 1)$, whereas $u \equiv 0$ satisfies $D_{0^+}^{3, \mathrm{id}} u = 0$.
-/
theorem lemp1_2_counterexample :
    let φ : ℝ → ℝ := id
    let α : ℝ := 3
    let n : ℕ := Nat.floor α + 1
    let bad : ℝ → ℝ := fun t ↦ (φ t - φ 0) ^ (α - (n : ℝ))
    n = 4 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, psiRiemannLiouvilleDeriv φ α 0 (0 : ℝ → ℝ) t = 0) ∧
      ContinuousOn bad (Ioo (0 : ℝ) 1) ∧
      ¬ IntegrableOn bad (Ioo (0 : ℝ) 1) := by
  intro φ α n bad
  have hn : n = 4 := by
    dsimp only [n, α]
    norm_num
  have hbad_eq : EqOn bad (fun t : ℝ ↦ t⁻¹) (Ioo 0 1) := fun t _ ↦ by
    dsimp only [bad, φ, id_eq]
    rw [sub_zero, hn]
    norm_num [α, Real.rpow_neg_one]
  refine ⟨hn, fun t _ ↦ psiRiemannLiouvilleDeriv_zero_fun φ α 0 t, ?_, ?_⟩
  · exact (continuousOn_inv₀.mono fun _ ht ↦ ne_of_gt (Set.mem_Ioo.mp ht).1).congr hbad_eq
  · intro hint
    have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo (0 : ℝ) 1) :=
      hint.congr_fun hbad_eq measurableSet_Ioo
    have hint_ioc : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc (0 : ℝ) 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun t : ℝ ↦ t⁻¹) (a := 0) (b := 1)).mpr
        hint_inv
    have hint_iv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_ioc
    rw [intervalIntegrable_inv_iff] at hint_iv
    rcases hint_iv with h01 | hmem
    · norm_num at h01
    · rw [uIcc_of_le zero_le_one] at hmem
      exact hmem ⟨le_rfl, zero_le_one⟩

/-- Homogeneous kernel characterization for the $\varphi$-Riemann–Liouville derivative: for
$n \ge 1$ with $n - 1 < \alpha \le n$ (so $n = \lceil \alpha \rceil$), `IsPsiScale φ a b`,
$\varphi \in C^n([a, b])$, $u \in C_{n - \alpha; \varphi}([a, b]; \mathbb{R})$ such that
$\widetilde{I}_{a^+}^{n - \alpha, \varphi} u \circ \varphi^{-1}$ agrees on
$(\varphi(a), \varphi(b)]$ with a function $g$ that is $C^{n - 1}$ on $[\varphi(a), \varphi(b)]$
and $C^n$ on $(\varphi(a), \varphi(b))$, we have $D_{a^+}^{n, \alpha, \varphi} u = 0$ on $(a, b)$
if and only if $u$ is a linear combination on $(a, b]$ of the kernel modes
$(\varphi(t) - \varphi(a))^{\alpha - (k + 1)}$ ($0 \le k < n$). -/
theorem lemp1_2_homogeneous {n : ℕ} {φ : ℝ → ℝ} {α a b : ℝ} {u : ℝ → ℝ}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α ≤ (n : ℝ))
    (hφ : IsPsiScale φ a b) (hφcd : ContDiffOn ℝ n φ (Icc a b))
    (hu_mem : MemPsiWeightedContinuousOn φ ((n : ℝ) - α) a b u)
    (hg_ext : ∃ g : ℝ → ℝ,
      EqOn g (unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) a u ∘ IsPsiScale.invFun φ a b)
        (Ioc (φ a) (φ b)) ∧
      ContDiffOn ℝ (n - 1 : ℕ) g (Icc (φ a) (φ b)) ∧
      ContDiffOn ℝ n g (Ioo (φ a) (φ b))) :
    (∀ t ∈ Ioo a b, psiRiemannLiouvilleDerivOrder φ n α a u t = 0) ↔
      ∃ c : Fin n → ℝ, ∀ t ∈ Ioc a b,
        u t = ∑ k : Fin n, c k * (φ t - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) := by
  constructor
  · intro hzero
    obtain ⟨g, hg_eq, hg_cd0, hg_cdn⟩ := hg_ext
    obtain ⟨c, hc⟩ := eq_sum_sub_rpow_of_psiRiemannLiouvilleDerivOrder_eq_zero_of_eqOn
      hn hα_lo hα_hi hφ hφcd hu_mem hg_eq hg_cd0 hg_cdn hzero
    refine ⟨c, fun t ht ↦ ?_⟩
    simpa [smul_eq_mul, mul_comm] using hc t ht
  · rintro ⟨c, hc⟩ t ht
    have hcongr : psiRiemannLiouvilleDerivOrder φ n α a u t =
        psiRiemannLiouvilleDerivOrder φ n α a
          (fun s ↦ ∑ k : Fin n, c k * (φ s - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ))) t :=
      psiRiemannLiouvilleDerivOrder_congr ht fun s hs ↦ hc s (Ioo_subset_Ioc_self hs)
    rw [hcongr]
    have hsum_eq : (fun s ↦ ∑ k : Fin n, c k * (φ s - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ))) =
        ∑ k : Fin n, fun s ↦ (φ s - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k := by
      ext s
      simp only [Finset.sum_apply, smul_eq_mul, mul_comm]
    rw [hsum_eq]
    clear hcongr hsum_eq hc
    have hΦ : ∀ k : Fin n,
        unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) a
          (fun s ↦ (φ s - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) =ᶠ[𝓝 t]
        fun s ↦ (Real.Gamma (α - ((k.1 + 1 : ℕ) : ℝ) + 1) /
          Real.Gamma ((n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1) *
          (φ s - φ a) ^ (n - (k.1 + 1)) * c k) := by
      intro k
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hβ : 0 < α - ((k.1 + 1 : ℕ) : ℝ) + 1 := by
        have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.isLt
        linarith
      rcases hα_hi.eq_or_lt with h_eq | h_lt
      · subst h_eq
        simp only [sub_self, unitalPsiRiemannLiouvilleIntegral_zero_order, smul_eq_mul]
        have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.isLt
        have hpos : 0 < (n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1 := by linarith
        have hG : Real.Gamma ((n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos hpos).ne'
        rw [div_self hG, one_mul]
        congr 1
        rw [← Real.rpow_natCast, Nat.cast_sub k.isLt]
      · have hna_pos : 0 < (n : ℝ) - α := sub_pos.mpr h_lt
        rw [unitalPsiRiemannLiouvilleIntegral_of_pos hna_pos,
          show (fun z ↦ (φ z - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) =
            fun z ↦ c k • (φ z - φ a) ^ ((α - ((k.1 + 1 : ℕ) : ℝ) + 1) - 1) by
              ext z; simp [smul_eq_mul, mul_comm],
          psiRiemannLiouvilleIntegral_const_smul,
          psiRiemannLiouvilleIntegral_sub_rpow hφ hna_pos hβ (Ioo_subset_Ioc_self hs)]
        have hexp1 : (n : ℝ) - α + (α - ((k.1 + 1 : ℕ) : ℝ) + 1) =
            (n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1 := by ring
        have hexp2 : (n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1 - 1 = ((n - (k.1 + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sub k.isLt]; ring
        rw [hexp1, hexp2, Real.rpow_natCast, smul_eq_mul]
        ring
    have hsum_int :
        unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) a
          (∑ k : Fin n, fun s ↦ (φ s - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) =ᶠ[𝓝 t]
        ∑ k : Fin n, fun s ↦ (Real.Gamma (α - ((k.1 + 1 : ℕ) : ℝ) + 1) /
          Real.Gamma ((n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1) *
          (φ s - φ a) ^ (n - (k.1 + 1)) * c k) := by
      have hΦ' : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          ∀ᶠ s in 𝓝 t, unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) a
            (fun z ↦ (φ z - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) s =
            Real.Gamma (α - ((k.1 + 1 : ℕ) : ℝ) + 1) /
              Real.Gamma ((n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1) *
              (φ s - φ a) ^ (n - (k.1 + 1)) * c k :=
        fun k _ ↦ hΦ k
      filter_upwards [Ioo_mem_nhds ht.1 ht.2, (Filter.eventually_all_finset Finset.univ).mpr hΦ']
        with s hs hΦs
      have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
      have hmem_term : ∀ k : Fin n,
          MemPsiWeightedContinuousOn φ ((n : ℝ) - α) a b
            (fun z ↦ (φ z - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) := by
        intro k
        have h0 : 0 ≤ ((n : ℝ) - α) + (α - ((k.1 + 1 : ℕ) : ℝ) + 1) - 1 := by
          have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.isLt
          linarith
        exact (memPsiWeightedContinuousOn_sub_rpow_smul (γ := (n : ℝ) - α)
          (δ := α - ((k.1 + 1 : ℕ) : ℝ) + 1) hφ h0 (c k)).congr fun z _ ↦ by
            simp only [add_sub_cancel_right]
      have hint_term : ∀ k : Fin n,
          (n : ℝ) - α = 0 ∨ PsiRiemannLiouvilleIntegrable φ ((n : ℝ) - α) a
            (fun z ↦ (φ z - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) s := by
        intro k
        rcases hα_hi.eq_or_lt with heq | hlt
        · exact Or.inl (sub_eq_zero.mpr heq.symm)
        · exact Or.inr (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn
            hφ (sub_pos.mpr hlt) (by linarith) (hmem_term k) hs_cc)
      have hadd_fin : ∀ (S : Finset (Fin n)),
          unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) a
            (∑ k ∈ S, fun z ↦ (φ z - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) s =
          ∑ k ∈ S, unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) a
            (fun z ↦ (φ z - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) s := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          have hS_int : (n : ℝ) - α = 0 ∨ PsiRiemannLiouvilleIntegrable φ ((n : ℝ) - α) a
              (∑ k ∈ S, fun z ↦ (φ z - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) s := by
            rcases hα_hi.eq_or_lt with heq | hlt
            · exact Or.inl (sub_eq_zero.mpr heq.symm)
            · have hS_mem : ∀ T : Finset (Fin n), MemPsiWeightedContinuousOn φ ((n : ℝ) - α) a b
                  (∑ k ∈ T, fun z ↦ (φ z - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) := by
                intro T
                induction T using Finset.induction_on with
                | empty =>
                  simp only [Finset.sum_empty]
                  exact MemPsiWeightedContinuousOn.zero_fun φ ((n : ℝ) - α) a b
                | @insert j T hj ihT =>
                  rw [Finset.sum_insert hj]
                  exact (hmem_term j).add ihT
              exact Or.inr (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn
                hφ (sub_pos.mpr hlt) (by linarith) (hS_mem S) hs_cc)
          rw [unitalPsiRiemannLiouvilleIntegral_add (hint_term i) hS_int, ih]
      rw [hadd_fin Finset.univ]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun k hk ↦ hΦs k hk
    rw [psiRiemannLiouvilleDerivOrder_def, iteratedPsiDerivStep_congr_of_eventuallyEq n hsum_int]
    have hpoly_cd : ContDiffAt ℝ n (fun w ↦ ∑ k : Fin n,
          (Real.Gamma (α - ((k.1 + 1 : ℕ) : ℝ) + 1) /
            Real.Gamma ((n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1) *
            (w - φ a) ^ (n - (k.1 + 1)) * c k)) (φ t) :=
      (ContDiff.sum fun k _ ↦
        ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _)).mul
          contDiff_const)).contDiffAt
    have hcomp_eq : ∀ s ∈ Ioo a b,
        (∑ k : Fin n, fun z ↦ Real.Gamma (α - ((k.1 + 1 : ℕ) : ℝ) + 1) /
          Real.Gamma ((n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1) *
          (φ z - φ a) ^ (n - (k.1 + 1)) * c k) s =
        ((fun w ↦ ∑ k : Fin n,
          Real.Gamma (α - ((k.1 + 1 : ℕ) : ℝ) + 1) /
            Real.Gamma ((n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1) *
            (w - φ a) ^ (n - (k.1 + 1)) * c k) ∘ φ) s := fun s _ ↦ by
      simp only [Finset.sum_apply, Function.comp_apply]
    rw [iteratedPsiDerivStep_comp hφ hφcd ht hpoly_cd hcomp_eq, iteratedDeriv_fun_sum]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hev_rpow : (fun w : ℝ ↦
            Real.Gamma (α - ((k.1 + 1 : ℕ) : ℝ) + 1) /
              Real.Gamma ((n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1) *
              (w - φ a) ^ (n - (k.1 + 1)) * c k) =ᶠ[𝓝 (φ t)]
          fun w : ℝ ↦ (Real.Gamma (α - ((k.1 + 1 : ℕ) : ℝ) + 1) /
              Real.Gamma ((n : ℝ) - ((k.1 + 1 : ℕ) : ℝ) + 1) * c k) *
              (w - φ a) ^ ((n - (k.1 + 1) : ℕ) : ℝ) := by
        filter_upwards with w
        rw [Real.rpow_natCast]
        ring
      have hΨt : φ a < φ t := hφ.strictMonoOn ⟨le_rfl, hφ.lt.le⟩ (Ioo_subset_Icc_self ht) ht.1
      rw [hev_rpow.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
        iteratedDeriv_sub_rpow n ((n - (k.1 + 1) : ℕ) : ℝ) hΨt]
      have hprod : ∏ j ∈ Finset.range n, (((n - (k.1 + 1) : ℕ) : ℝ) - (j : ℝ)) = 0 :=
        Finset.prod_eq_zero (i := n - (k.1 + 1)) (Finset.mem_range.mpr (by omega)) (sub_self _)
      rw [hprod, zero_mul, mul_zero]
    · intro k _
      exact ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _)).mul
        contDiff_const).contDiffAt

/-- Integral-derivative inversion for the $\varphi$-Riemann–Liouville derivative: under the
regularity hypotheses of `lemp1_2_homogeneous`, if $v \in C([a, b])$ agrees with
$D_{a^+}^{n, \alpha, \varphi} u$ on $(a, b)$, then there exists $c : \mathrm{Fin}\,n \to \mathbb{R}$
such that for all $t \in (a, b]$,
$I_{a^+}^{\alpha, \varphi}(D_{a^+}^{n, \alpha, \varphi} u)(t) =
u(t) + \sum_{k = 0}^{n - 1} c_k (\varphi(t) - \varphi(a))^{\alpha - (k + 1)}$. -/
theorem lemp1_2_inversion {n : ℕ} {φ : ℝ → ℝ} {α a b : ℝ} {u v : ℝ → ℝ}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α ≤ (n : ℝ))
    (hφ : IsPsiScale φ a b) (hφcd : ContDiffOn ℝ n φ (Icc a b))
    (hu_mem : MemPsiWeightedContinuousOn φ ((n : ℝ) - α) a b u)
    (hg_ext : ∃ g : ℝ → ℝ,
      EqOn g (unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) a u ∘ IsPsiScale.invFun φ a b)
        (Ioc (φ a) (φ b)) ∧
      ContDiffOn ℝ (n - 1 : ℕ) g (Icc (φ a) (φ b)) ∧
      ContDiffOn ℝ n g (Ioo (φ a) (φ b)))
    (hv_cont : ContinuousOn v (Icc a b))
    (hv_eq : ∀ t ∈ Ioo a b, psiRiemannLiouvilleDerivOrder φ n α a u t = v t) :
    ∃ c : Fin n → ℝ, ∀ t ∈ Ioc a b,
      psiRiemannLiouvilleIntegral φ α a (psiRiemannLiouvilleDerivOrder φ n α a u) t =
        u t + ∑ k : Fin n, c k * (φ t - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) := by
  obtain ⟨g, hg_eq, hg_cd0, hg_cdn⟩ := hg_ext
  have hv_neg : ContinuousOn (fun t ↦ -v t) (Icc a b) := hv_cont.neg
  obtain ⟨c, hc⟩ := eq_neg_integral_add_sum_of_psiRiemannLiouvilleDerivOrder_eq_of_eqOn
    hn hα_lo hα_hi hφ hφcd hu_mem hg_eq hg_cd0 hg_cdn hv_neg
    (fun t ht ↦ by simp [hv_eq t ht])
  refine ⟨fun k ↦ -(c k), fun t ht ↦ ?_⟩
  have hcongr : psiRiemannLiouvilleIntegral φ α a (psiRiemannLiouvilleDerivOrder φ n α a u) t =
      psiRiemannLiouvilleIntegral φ α a v t :=
    psiRiemannLiouvilleIntegral_congr fun s hs ↦ hv_eq s ⟨hs.1, hs.2.trans_le ht.2⟩
  have hneg : psiRiemannLiouvilleIntegral φ α a (fun s ↦ -v s) t =
      -psiRiemannLiouvilleIntegral φ α a v t := by
    have hsm := psiRiemannLiouvilleIntegral_const_smul φ α a (-1) v t
    simpa only [neg_one_smul] using hsm
  have ht_eq := hc t ht
  rw [hneg] at ht_eq
  rw [hcongr]
  have hsum : (∑ k : Fin n, -(c k) * (φ t - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ))) =
      -(∑ k : Fin n, (φ t - φ a) ^ (α - ((k.1 + 1 : ℕ) : ℝ)) • c k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul]
    ring
  rw [hsum]
  linarith

/-- Non-vacuity witness for `lemp1_2_homogeneous` at $n = 3$, $\alpha = 5 / 2$,
$\varphi = \mathrm{id}$, $a = 0$, $b = 1$, and the singular kernel mode $u(t) = t^{-1/2}$
($c_2 = 1 \neq 0$): $u$ satisfies all hypotheses of `lemp1_2_homogeneous` (with constant extension
$g \equiv \Gamma(1 / 2)$) and $(D_{0^+}^{3, 5/2, \mathrm{id}} u)(t) = 0$ for all $t \in (0, 1)$. -/
theorem lemp1_2_witness :
    let u : ℝ → ℝ := fun t ↦ t ^ ((5 / 2 : ℝ) - 3)
    let g : ℝ → ℝ := fun _ ↦ Real.Gamma (1 / 2)
    MemPsiWeightedContinuousOn id ((3 : ℕ) - (5 / 2 : ℝ)) 0 1 u ∧
      (EqOn g
        (unitalPsiRiemannLiouvilleIntegral id ((3 : ℕ) - (5 / 2 : ℝ)) 0 u ∘
          IsPsiScale.invFun id 0 1)
        (Ioc (id (0 : ℝ)) (id 1)) ∧
        ContDiffOn ℝ (3 - 1 : ℕ) g (Icc (id (0 : ℝ)) (id 1)) ∧
        ContDiffOn ℝ 3 g (Ioo (id (0 : ℝ)) (id 1))) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, psiRiemannLiouvilleDerivOrder id 3 (5 / 2) 0 u t = 0) := by
  intro u g
  have hφ : IsPsiScale (id : ℝ → ℝ) 0 1 := IsPsiScale.id zero_lt_one
  have hu_mem : MemPsiWeightedContinuousOn id ((3 : ℕ) - (5 / 2 : ℝ)) 0 1 u := by
    have hm := memPsiWeightedContinuousOn_sub_rpow_smul (E := ℝ)
      hφ (γ := (3 : ℕ) - (5 / 2 : ℝ)) (δ := (1 / 2 : ℝ)) (by norm_num) (1 : ℝ)
    refine hm.congr fun t _ ↦ ?_
    simp only [id_eq, sub_zero, smul_eq_mul, mul_one, u]
    norm_num
  have hg_eq : EqOn g
      (unitalPsiRiemannLiouvilleIntegral id ((3 : ℕ) - (5 / 2 : ℝ)) 0 u ∘
        IsPsiScale.invFun id 0 1)
      (Ioc (id (0 : ℝ)) (id 1)) := by
    intro w hw
    have hw_cc : w ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hw
    have hw_inv : IsPsiScale.invFun (id : ℝ → ℝ) 0 1 w = w := hφ.invFun_apply hw_cc
    have hna : (0 : ℝ) < (3 : ℕ) - (5 / 2 : ℝ) := by norm_num
    rw [Function.comp_apply, hw_inv, unitalPsiRiemannLiouvilleIntegral_of_pos hna]
    have hcongr : psiRiemannLiouvilleIntegral (id : ℝ → ℝ) ((3 : ℕ) - (5 / 2 : ℝ)) 0 u w =
        psiRiemannLiouvilleIntegral (id : ℝ → ℝ) (1 / 2) 0
          (fun η ↦ (id η - id (0 : ℝ)) ^ ((1 / 2 : ℝ) - 1)) w := by
      rw [show ((3 : ℕ) - (5 / 2 : ℝ)) = 1 / 2 by norm_num]
      refine psiRiemannLiouvilleIntegral_congr fun η _ ↦ ?_
      simp only [id_eq, sub_zero, u]
      norm_num
    rw [hcongr, psiRiemannLiouvilleIntegral_sub_rpow hφ (by norm_num) (by norm_num) hw]
    have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hhalf, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  refine ⟨hu_mem, ⟨hg_eq, contDiffOn_const, contDiffOn_const⟩, fun t ht ↦ ?_⟩
  have hz := psiRiemannLiouvilleDerivOrder_sub_rpow_eq_zero (E := ℝ) (v := (1 : ℝ))
    (k := 3) (n := 3) (α := 5 / 2) (t := t) (by omega) le_rfl (by norm_num) (by norm_num)
    hφ contDiff_id.contDiffOn ht
  have hcongr : psiRiemannLiouvilleDerivOrder (id : ℝ → ℝ) 3 (5 / 2) 0 u t =
      psiRiemannLiouvilleDerivOrder (id : ℝ → ℝ) 3 (5 / 2) 0
        (fun s ↦ (id s - id (0 : ℝ)) ^ ((5 / 2 : ℝ) - ((3 : ℕ) : ℝ)) • (1 : ℝ)) t := by
    refine psiRiemannLiouvilleDerivOrder_congr ht fun s _ ↦ ?_
    simp only [id_eq, sub_zero, smul_eq_mul, mul_one, u]
    norm_num
  exact hcongr.trans hz

end FractionalPreliminaries

/-! ### 2. Fixed-Point Theorems in $b$-Metric Spaces -/

section FixedPointPreliminaries

/-- Generalized Banach contraction principle in a complete $b$-metric space: if $(X, d)$ is a
nonempty complete $b$-metric space with constant $r \ge 1$ and $A : X \to X$ satisfies
$d(A x, A y) \le \lambda d(x, y)$ with $0 < \lambda < 1 / r$, then $A$ has a unique fixed point
$z \in X$ and every Picard sequence $\{A^n x_0\}$ converges to $z$. -/
theorem thmp1_banach {X : Type*} [Nonempty X] {r lam : ℝ} {d : X → X → ℝ} {A : X → X}
    (hd : BMetric.IsBMetric r d) (hc : BMetric.IsComplete d)
    (hlam0 : 0 < lam) (hlamr : lam < 1 / r) (hA : ∀ x y, d (A x) (A y) ≤ lam * d x y) :
    ∃ z : X, Function.IsFixedPt A z ∧ (∀ w, Function.IsFixedPt A w → w = z) ∧
      (∀ x₀ : X, BMetric.ConvergesTo d (fun n ↦ A^[n] x₀) z) := by
  have hlam1 : lam < 1 := hlamr.trans_le (div_le_one_of_le₀ hd.one_le hd.s_nonneg)
  have hcontr : BMetric.IsContraction d lam A := ⟨hlam0.le, hlam1, hA⟩
  refine ⟨hcontr.fixedPoint hd hc, hcontr.isFixedPt_fixedPoint hd hc,
    fun w hw ↦ hcontr.eq_fixedPoint_of_isFixedPt hd hc hw, hcontr.tendsto_iterate hd hc⟩

/-- Generalized $\gamma$-$\psi$-Geraghty fixed-point theorem in a complete $b$-metric space: if
$A : X \to X$ is $\gamma$-admissible, satisfies the $\gamma$-$\psi$-Geraghty contraction bound at
constant $r \ge 1$, admits $x_0$ with $\gamma(x_0, A x_0) \ge 1$, and preserves $\gamma \ge 1$ in
sequential limits, then $A$ has a fixed point. -/
theorem thmp2_geraghty {X : Type*} {r : ℝ} {d : X → X → ℝ} {γ : X → X → ℝ}
    {ψ θ : ℝ → ℝ} {A : X → X} (hd : BMetric.IsBMetric r d) (hc : BMetric.IsComplete d)
    (hA : BMetric.IsGenGammaPsiGeraghty r d γ ψ θ A)
    (hadm : BMetric.IsGammaAdmissible γ A)
    (hx₀ : ∃ x₀, 1 ≤ γ x₀ (A x₀))
    (hlim : ∀ (x : ℕ → X) (l : X), BMetric.ConvergesTo d x l →
      (∀ n, 1 ≤ γ (x n) (x (n + 1))) → ∀ n, 1 ≤ γ (x n) l) :
    ∃ x : X, Function.IsFixedPt A x :=
  BMetric.exists_fixedPt_of_isGenGammaPsiGeraghty hd hc hA hadm hx₀ hlim

end FixedPointPreliminaries

end Papers.arxiv_2106_00045
