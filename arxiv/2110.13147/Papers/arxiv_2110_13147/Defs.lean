module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Diethelm, Hoang The Tuan, "Upper and
   lower estimates for the separation of solutions to fractional differential equations",
   arXiv:2110.13147v1, https://arxiv.org/abs/2110.13147, DOI:
   https://doi.org/10.1007/s13540-021-00007-x. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Definitions, Volterra Equivalence, and Extremal Coefficient Bounds

Defines the Caputo fractional derivative of order $\alpha \in (0, 1]$, initial value problem
solutions on intervals $J = [0, T]$ ($T > 0$) or $J = [0, \infty)$, the Volterra integral
equivalence, and the extremal coefficient and quotient functions $L^*(t)$, $a_*(t)$, and
$a^*(t)$ from Sections 2–4 of Diethelm and Tuan (`arXiv:2110.13147v1`).

## Main declarations

- `Papers.arxiv_2110_13147.IsSolInterval`: admissible time intervals $J = [0, T]$ ($T > 0$) or
  $J = [0, \infty)$.
- `Papers.arxiv_2110_13147.caputoDerivPaper`: Caputo fractional derivative of order
  $\alpha \in (0, 1]$ anchored at $0$.
- `Papers.arxiv_2110_13147.IsCaputoIVPSol`,
  `Papers.arxiv_2110_13147.isCaputoIVPSol_iff_volterra`: Caputo initial value problem
  solution predicate and its equivalence to the Volterra integral equation.
- `Papers.arxiv_2110_13147.lStar`, `Papers.arxiv_2110_13147.linAInf`,
  `Papers.arxiv_2110_13147.linASup`: running maximum $L^*(t)$ of the Lipschitz bound and
  running extrema $a_*(t), a^*(t)$ for linear equations.
- `Papers.arxiv_2110_13147.nonlinAInf`, `Papers.arxiv_2110_13147.nonlinASup`,
  `Papers.arxiv_2110_13147.lemma_astar`: nonlinear quotient extrema and their boundedness
  between $-L^*(t)$ and $L^*(t)$.

## Source correspondence

- `arXiv:2110.13147v1`: Section 2 definitions of Riemann--Liouville and Caputo fractional
  operators, Lipschitz condition (2.1), Section 3 running Lipschitz bound $L^*(t)$ (eq. (3.1)),
  Section 4.1 running extrema $a_*(t), a^*(t)$ (Theorems 4.1–4.2), and Section 4.2 nonlinear
  quotient extrema (eq. (4.5)) and Lemma 4.1.

## Formalization notes

- For Lemma 4.1 (`lemma_astar`), on $J = [0, \infty)$ the continuous Lipschitz bound $L(t)$ need
  not be globally bounded, so `lemma_astar` formalizes the exact pointwise/local bound
  $-L^*(t) \le a_*(t) \le a^*(t) \le L^*(t)$ proved in the text (see `README.md`).
-/

public section

namespace Papers.arxiv_2110_13147

open Filter MeasureTheory Set
open scoped Topology

/-! ### Solution Intervals -/

/-- Admissible solution domain $J$: either a compact interval $[0, T]$ with $T > 0$ or the ray
$[0, \infty)$. -/
def IsSolInterval (J : Set ℝ) : Prop :=
  (∃ T : ℝ, 0 < T ∧ J = Icc 0 T) ∨ J = Ici 0

/-- Definitional unfolding for `IsSolInterval`. -/
lemma isSolInterval_def (J : Set ℝ) :
    IsSolInterval J ↔ (∃ T : ℝ, 0 < T ∧ J = Icc 0 T) ∨ J = Ici 0 := Iff.rfl

@[simp] theorem isSolInterval_iff (J : Set ℝ) :
    IsSolInterval J ↔ (∃ T : ℝ, 0 < T ∧ J = Icc 0 T) ∨ J = Ici 0 := Iff.rfl

theorem isSolInterval_Icc {T : ℝ} (hT : 0 < T) : IsSolInterval (Icc 0 T) :=
  Or.inl ⟨T, hT, rfl⟩

theorem isSolInterval_Ici : IsSolInterval (Ici 0) :=
  Or.inr rfl

theorem IsSolInterval.zero_mem {J : Set ℝ} (hJ : IsSolInterval J) : (0 : ℝ) ∈ J := by
  rcases hJ with ⟨T, hT, rfl⟩ | rfl
  · exact ⟨le_rfl, hT.le⟩
  · exact le_rfl

theorem IsSolInterval.nonneg_of_mem {J : Set ℝ} (hJ : IsSolInterval J) {t : ℝ} (ht : t ∈ J) :
    0 ≤ t := by
  rcases hJ with ⟨_, _, rfl⟩ | rfl
  · exact ht.1
  · exact ht

theorem IsSolInterval.Icc_subset_of_mem {J : Set ℝ} (hJ : IsSolInterval J) {t : ℝ} (ht : t ∈ J) :
    Icc 0 t ⊆ J := by
  rcases hJ with ⟨T, _, rfl⟩ | rfl
  · exact Icc_subset_Icc_right ht.2
  · exact fun _ hs ↦ hs.1

theorem IsSolInterval.Ioo_subset_of_mem {J : Set ℝ} (hJ : IsSolInterval J) {t : ℝ} (ht : t ∈ J) :
    Ioo 0 t ⊆ J :=
  Ioo_subset_Icc_self.trans (hJ.Icc_subset_of_mem ht)

theorem IsSolInterval.exists_pos_mem {J : Set ℝ} (hJ : IsSolInterval J) : ∃ b ∈ J, 0 < b := by
  rcases hJ with ⟨T, hT, rfl⟩ | rfl
  · exact ⟨T, ⟨hT.le, le_rfl⟩, hT⟩
  · exact ⟨1, zero_le_one, zero_lt_one⟩

theorem IsSolInterval.ae_restrict_of_forall_Ioo {J : Set ℝ} (hJ : IsSolInterval J) {P : ℝ → Prop}
    (hP : ∀ b ∈ J, 0 < b → ∀ t ∈ Ioo 0 b, P t) :
    ∀ᵐ t ∂volume.restrict J, P t := by
  rcases hJ with ⟨T, hT, rfl⟩ | rfl
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hP T ⟨hT.le, le_rfl⟩ hT t ht
  · rw [← restrict_Ioi_eq_restrict_Ici]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hP (t + 1) (mem_Ici.mpr (by linarith [mem_Ioi.mp ht])) (by linarith [mem_Ioi.mp ht]) t
      ⟨ht, by linarith⟩

/-! ### Caputo Derivative and Initial Value Problems -/

/-- Caputo fractional derivative of order $\alpha \in (0, 1]$ anchored at $0$: reduces to the
classical derivative `deriv x t` for $\alpha = 1$, and equals
$(D I_{0+}^{1 - \alpha} [x - x(0)])(t)$ for $\alpha \in (0, 1)$. -/
noncomputable def caputoDerivPaper (α : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α = 1 then deriv x t else riemannLiouvilleDeriv α 0 (fun s ↦ x s - x 0) t

/-- Definitional unfolding for `caputoDerivPaper`. -/
lemma caputoDerivPaper_def (α : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper α x t =
      if α = 1 then deriv x t else riemannLiouvilleDeriv α 0 (fun s ↦ x s - x 0) t := by rfl

@[simp] theorem caputoDerivPaper_one (x : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper 1 x t = deriv x t := by
  simp [caputoDerivPaper_def]

theorem caputoDerivPaper_of_ne_one {α : ℝ} (hα : α ≠ 1) (x : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper α x t = riemannLiouvilleDeriv α 0 (fun s ↦ x s - x 0) t := by
  simp [caputoDerivPaper_def, hα]

/-- Continuous solution predicate for the Caputo initial value problem
${}^C D_{0+}^\alpha x(t) = f(t, x(t))$, $x(0) = x_0$ on $J$, requiring $x$ continuous on $J$,
$x(0) = x_0$, absolute continuity of $I_{0+}^{1-\alpha}[x - x_0]$ (or $x$ when $\alpha = 1$) on
every $[0, b] \subseteq J$, and satisfaction of the differential equation a.e. on $J$. -/
def IsCaputoIVPSol (α : ℝ) (J : Set ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x J ∧ x 0 = x₀ ∧
    (∀ b ∈ J, 0 ≤ b →
      AbsolutelyContinuousOnInterval
        (if α = 1 then x else riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x₀)) 0 b) ∧
    (∀ᵐ t ∂volume.restrict J, caputoDerivPaper α x t = f t (x t))

/-- Definitional unfolding for `IsCaputoIVPSol`. -/
lemma isCaputoIVPSol_def (α : ℝ) (J : Set ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (x : ℝ → ℝ) :
    IsCaputoIVPSol α J f x₀ x ↔
      ContinuousOn x J ∧ x 0 = x₀ ∧
        (∀ b ∈ J, 0 ≤ b →
          AbsolutelyContinuousOnInterval
            (if α = 1 then x else riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x₀)) 0 b) ∧
        (∀ᵐ t ∂volume.restrict J, caputoDerivPaper α x t = f t (x t)) := Iff.rfl

@[simp] theorem isCaputoIVPSol_iff (α : ℝ) (J : Set ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (x : ℝ → ℝ) :
    IsCaputoIVPSol α J f x₀ x ↔
      ContinuousOn x J ∧ x 0 = x₀ ∧
        (∀ b ∈ J, 0 ≤ b →
          AbsolutelyContinuousOnInterval
            (if α = 1 then x else riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x₀)) 0 b) ∧
        (∀ᵐ t ∂volume.restrict J, caputoDerivPaper α x t = f t (x t)) := Iff.rfl

theorem IsCaputoIVPSol.continuousOn {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (h : IsCaputoIVPSol α J f x₀ x) : ContinuousOn x J := h.1

theorem IsCaputoIVPSol.eval_zero {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (h : IsCaputoIVPSol α J f x₀ x) : x 0 = x₀ := h.2.1

theorem IsCaputoIVPSol.absCont {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (h : IsCaputoIVPSol α J f x₀ x) :
    ∀ b ∈ J, 0 ≤ b →
      AbsolutelyContinuousOnInterval
        (if α = 1 then x else riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x₀)) 0 b :=
  h.2.2.1

theorem IsCaputoIVPSol.ae_eq {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (h : IsCaputoIVPSol α J f x₀ x) :
    ∀ᵐ t ∂volume.restrict J, caputoDerivPaper α x t = f t (x t) := h.2.2.2

theorem IsCaputoIVPSol.mono {α : ℝ} {J J' : Set ℝ} {f : ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (h : IsCaputoIVPSol α J f x₀ x) (hsub : J' ⊆ J) :
    IsCaputoIVPSol α J' f x₀ x :=
  ⟨h.continuousOn.mono hsub, h.eval_zero, fun b hb hb0 ↦ h.absCont b (hsub hb) hb0,
    ae_restrict_of_ae_restrict_of_subset hsub h.ae_eq⟩

/-! ### Volterra Integral Equivalence -/

private lemma riemannLiouvilleIntegral_one_eq_intervalIntegral (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    riemannLiouvilleIntegral 1 0 g t = ∫ s in (0 : ℝ)..t, g s := by
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_hasDerivAt_right_on_Icc {b t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t := by
  have hint : IntervalIntegrable g volume 0 t :=
    (hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hsm : StronglyMeasurableAtFilter g (𝓝 t) :=
    (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  exact intervalIntegral.integral_hasDerivAt_right hint hsm
    (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma eq_of_integral_eq_on_Icc {b : ℝ} {f g : ℝ → ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b))
    (hint : ∀ t ∈ Icc 0 b, ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s) :
    EqOn f g (Icc 0 b) := by
  have hIoo : EqOn f g (Ioo 0 b) := fun t ht ↦ by
    have hdf := intervalIntegral_hasDerivAt_right_on_Icc hf ht
    have hdg := intervalIntegral_hasDerivAt_right_on_Icc hg ht
    have hev : (fun u ↦ ∫ s in (0 : ℝ)..u, f s) =ᶠ[𝓝 t] fun u ↦ ∫ s in (0 : ℝ)..u, g s :=
      Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦ hint u (Ioo_subset_Icc_self hu)
    exact hdf.unique (hdg.congr_of_eventuallyEq hev)
  exact hIoo.of_subset_closure hf hg Ioo_subset_Icc_self (closure_Ioo hb.ne).symm.subset

/-- **Caputo–Volterra equivalence** for order $\alpha \in (0, 1]$ on $J$: a continuous function
$x : J \to \mathbb{R}$ solves the Caputo IVP ${}^C D_{0+}^\alpha x(t) = f(t, x(t))$, $x(0) = x_0$
if and only if it satisfies the Volterra integral equation
$x(t) = x_0 + (I_{0+}^\alpha [s \mapsto f(s, x(s))])(t)$ for all $t \in J$. -/
theorem isCaputoIVPSol_iff_volterra {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ)) :
    IsCaputoIVPSol α J f x₀ x ↔
      ContinuousOn x J ∧
        ∀ t ∈ J, x t = x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s)) t := by
  constructor
  · intro hsol
    refine ⟨hsol.continuousOn, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
    rcases ht0.eq_or_lt with rfl | ht_pos
    · simp [hsol.eval_zero]
    · have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
      have hg_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 t) :=
        (hf.comp (continuousOn_id.prodMk hsol.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub
      rcases eq_or_lt_of_le hα1 with rfl | hα_lt
      · have hac : AbsolutelyContinuousOnInterval x 0 t := by
          simpa using hsol.absCont t ht ht0
        have hint_deriv : ∫ s in (0 : ℝ)..t, deriv x s = x t - x 0 := hac.integral_deriv_eq_sub
        have hae_sub : ∀ᵐ s ∂volume.restrict (Ioc 0 t), deriv x s = f s (x s) := by
          have hae :=
            ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hsol.ae_eq
          filter_upwards [hae] with s hs
          simpa using hs
        have hint_congr : ∫ s in (0 : ℝ)..t, deriv x s = ∫ s in (0 : ℝ)..t, f s (x s) := by
          rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
          exact integral_congr_ae hae_sub
        rw [riemannLiouvilleIntegral_one_eq_intervalIntegral _ ht0, ← hint_congr, hint_deriv,
          hsol.eval_zero, add_sub_cancel]
      · let y : ℝ → ℝ := fun s ↦ x s - x₀
        let D : ℝ → ℝ := riemannLiouvilleIntegral (1 - α) 0 y
        have hac : AbsolutelyContinuousOnInterval D 0 t := by
          simpa [hα_lt.ne, D, y] using hsol.absCont t ht ht0
        have hD_eq : ∀ r ∈ Icc 0 t, D r = riemannLiouvilleIntegral 1 0 (fun s ↦ f s (x s)) r := by
          intro r hr
          have hac_r : AbsolutelyContinuousOnInterval D 0 r :=
            hac.mono (by rw [uIcc_of_le hr.1, uIcc_of_le ht0]; exact Icc_subset_Icc_right hr.2)
          have hint_deriv : ∫ s in (0 : ℝ)..r, deriv D s = D r - D 0 := hac_r.integral_deriv_eq_sub
          have hD0 : D 0 = 0 := riemannLiouvilleIntegral_same (1 - α) 0 y
          have hsub_r : Ioc 0 r ⊆ J :=
            Ioc_subset_Icc_self.trans ((Icc_subset_Icc_right hr.2).trans hsub)
          have hae_r : ∀ᵐ s ∂volume.restrict (Ioc 0 r), deriv D s = f s (x s) := by
            have hae := ae_restrict_of_ae_restrict_of_subset hsub_r hsol.ae_eq
            filter_upwards [hae] with s hs
            simpa [caputoDerivPaper_of_ne_one hα_lt.ne, riemannLiouvilleDeriv_def, hsol.eval_zero,
              D, y] using hs
          have hint_congr : ∫ s in (0 : ℝ)..r, deriv D s = ∫ s in (0 : ℝ)..r, f s (x s) := by
            rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
            exact integral_congr_ae hae_r
          rw [riemannLiouvilleIntegral_one_eq_intervalIntegral _ hr.1, ← hint_congr, hint_deriv,
            hD0, sub_zero]
        have hy_cont : ContinuousOn y (Icc 0 t) :=
          (hsol.continuousOn.mono hsub).sub continuousOn_const
        have hsem_lhs : riemannLiouvilleIntegral 1 0 y t = riemannLiouvilleIntegral α 0 D t := by
          rw [show (1 : ℝ) = α + (1 - α) by ring,
            ← riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 (sub_pos.mpr hα_lt) hy_cont
              ⟨ht_pos.le, le_rfl⟩]
        have hsem_rhs : riemannLiouvilleIntegral α 0 D t =
            riemannLiouvilleIntegral 1 0 (riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s))) t := by
          have hcongr : riemannLiouvilleIntegral α 0 D t =
              riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral 1 0 (fun s ↦ f s (x s))) t :=
            riemannLiouvilleIntegral_congr fun s hs ↦ hD_eq s (Ioo_subset_Icc_self hs)
          rw [hcongr,
            riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 one_pos hg_cont
              ⟨ht_pos.le, le_rfl⟩,
            add_comm α 1,
            ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hα0 hg_cont
              ⟨ht_pos.le, le_rfl⟩]
        have hint_fg : ∀ r ∈ Icc 0 t,
            ∫ s in (0 : ℝ)..r, y s =
              ∫ s in (0 : ℝ)..r, riemannLiouvilleIntegral α 0 (fun u ↦ f u (x u)) s := by
          intro r hr
          rcases hr.1.eq_or_lt with rfl | hr_pos
          · simp
          · have hsub_r : Icc 0 r ⊆ J := (Icc_subset_Icc_right hr.2).trans hsub
            have hy_r : ContinuousOn y (Icc 0 r) := hy_cont.mono (Icc_subset_Icc_right hr.2)
            have hg_r : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 r) :=
              hg_cont.mono (Icc_subset_Icc_right hr.2)
            have hD_r : ContinuousOn D (Icc 0 r) :=
              continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα_lt) hr.1 hy_r
            have hl : riemannLiouvilleIntegral 1 0 y r = riemannLiouvilleIntegral α 0 D r := by
              rw [show (1 : ℝ) = α + (1 - α) by ring,
                ← riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 (sub_pos.mpr hα_lt) hy_r
                  ⟨hr_pos.le, le_rfl⟩]
            have hr_eq : riemannLiouvilleIntegral α 0 D r =
                riemannLiouvilleIntegral 1 0
                  (riemannLiouvilleIntegral α 0 (fun u ↦ f u (x u))) r := by
              have hcongr : riemannLiouvilleIntegral α 0 D r =
                  riemannLiouvilleIntegral α 0
                    (riemannLiouvilleIntegral 1 0 (fun u ↦ f u (x u))) r :=
                riemannLiouvilleIntegral_congr fun s hs ↦
                  hD_eq s ⟨hs.1.le, hs.2.le.trans hr.2⟩
              rw [hcongr,
                riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 one_pos hg_r
                  ⟨hr_pos.le, le_rfl⟩,
                add_comm α 1,
                ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hα0 hg_r
                  ⟨hr_pos.le, le_rfl⟩]
            rw [← riemannLiouvilleIntegral_one_eq_intervalIntegral _ hr.1,
              ← riemannLiouvilleIntegral_one_eq_intervalIntegral _ hr.1, hl, hr_eq]
        have hI_cont : ContinuousOn (riemannLiouvilleIntegral α 0 (fun u ↦ f u (x u))) (Icc 0 t) :=
          continuousOn_riemannLiouvilleIntegral hα0 ht0 hg_cont
        have heq_on := eq_of_integral_eq_on_Icc ht_pos hy_cont hI_cont hint_fg
        have hyt := heq_on ⟨ht0, le_rfl⟩
        dsimp only [y] at hyt
        linarith
  · rintro ⟨hx_cont, hvolt⟩
    have hx0 : x 0 = x₀ := by
      have h0 := hvolt 0 hJ.zero_mem
      simpa using h0
    refine ⟨hx_cont, hx0, ?_, ?_⟩
    · intro b hb hb0
      have hsub : Icc 0 b ⊆ J := hJ.Icc_subset_of_mem hb
      have hg_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 b) :=
        (hf.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub
      have hint_g : IntervalIntegrable (fun s ↦ f s (x s)) volume 0 b :=
        hg_cont.intervalIntegrable_of_Icc hb0
      have hconst : AbsolutelyContinuousOnInterval (fun _ ↦ x₀) 0 b :=
        (absolutelyContinuousOnInterval_iff _ _ _).mpr fun ε hε ↦
          ⟨1, one_pos, fun _ _ _ ↦ by simpa⟩
      have hac_int :
          AbsolutelyContinuousOnInterval (fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, f s (x s)) 0 b :=
        hconst.add (hint_g.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
      rcases eq_or_lt_of_le hα1 with rfl | hα_lt
      · simp only [↓reduceIte]
        refine hac_int.congr fun t ht ↦ ?_
        rw [uIcc_of_le hb0] at ht
        rw [hvolt t (hsub ht), riemannLiouvilleIntegral_one_eq_intervalIntegral _ ht.1]
      · simp only [hα_lt.ne, ↓reduceIte]
        have hac0 : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in (0 : ℝ)..t, f s (x s)) 0 b :=
          hint_g.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
        refine hac0.congr fun t ht ↦ ?_
        rw [uIcc_of_le hb0] at ht
        have hcongr : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x₀) t =
            riemannLiouvilleIntegral (1 - α) 0
              (riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s))) t :=
          riemannLiouvilleIntegral_congr fun s hs ↦ by
            have hsJ : s ∈ J := hsub ⟨hs.1.le, hs.2.le.trans ht.2⟩
            rw [hvolt s hsJ, add_sub_cancel_left]
        rw [hcongr,
          riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hα_lt) hα0 hg_cont ht,
          sub_add_cancel, riemannLiouvilleIntegral_one_eq_intervalIntegral _ ht.1]
    · refine hJ.ae_restrict_of_forall_Ioo fun b hb hb_pos t ht ↦ ?_
      have hsub : Icc 0 b ⊆ J := hJ.Icc_subset_of_mem hb
      have hg_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 b) :=
        (hf.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub
      have hderiv := intervalIntegral_hasDerivAt_right_on_Icc hg_cont ht
      rcases eq_or_lt_of_le hα1 with rfl | hα_lt
      · rw [caputoDerivPaper_one]
        have hev : x =ᶠ[𝓝 t] fun u ↦ x₀ + ∫ s in (0 : ℝ)..u, f s (x s) := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
          have huJ : u ∈ J := hsub (Ioo_subset_Icc_self hu)
          rw [hvolt u huJ, riemannLiouvilleIntegral_one_eq_intervalIntegral _ hu.1.le]
        exact ((hderiv.const_add x₀).congr_of_eventuallyEq hev).deriv
      · rw [caputoDerivPaper_of_ne_one hα_lt.ne, riemannLiouvilleDeriv_def]
        have hev : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x 0) =ᶠ[𝓝 t]
            fun u ↦ ∫ s in (0 : ℝ)..u, f s (x s) := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
          have hu_cc : u ∈ Icc 0 b := Ioo_subset_Icc_self hu
          have hcongr : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x 0) u =
              riemannLiouvilleIntegral (1 - α) 0
                (riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s))) u :=
            riemannLiouvilleIntegral_congr fun s hs ↦ by
              have hsJ : s ∈ J := hsub ⟨hs.1.le, hs.2.le.trans hu.2.le⟩
              rw [hvolt s hsJ, hx0, add_sub_cancel_left]
          rw [hcongr,
            riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hα_lt) hα0 hg_cont hu_cc,
            sub_add_cancel, riemannLiouvilleIntegral_one_eq_intervalIntegral _ hu.1.le]
        exact (hderiv.congr_of_eventuallyEq hev).deriv

/-- Non-vacuity witness for `IsCaputoIVPSol`: every constant function $x \equiv x_0$ solves
${}^C D_{0+}^\alpha x = 0$, $x(0) = x_0$ on $J$ for all $\alpha \in (0, 1]$. -/
theorem isCaputoIVPSol_const_zero {α : ℝ} {J : Set ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hJ : IsSolInterval J) (x₀ : ℝ) :
    IsCaputoIVPSol α J (fun _ _ ↦ 0) x₀ (fun _ ↦ x₀) :=
  (isCaputoIVPSol_iff_volterra hα0 hα1 hJ continuousOn_const).mpr
    ⟨continuousOn_const, fun t _ ↦ by
      rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, riemannLiouvilleIntegral_zero, add_zero]⟩

/-! ### Running Extrema $L^*(t)$, $a_*(t)$, $a^*(t)$ and Lemma 4.1 -/

/-- Running maximum $L^*(t) := \max_{\tau \in [0, t]} L(\tau)$ of a Lipschitz coefficient $L$. -/
noncomputable def lStar (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (L '' Icc 0 t)

/-- Definitional unfolding for `lStar`. -/
lemma lStar_def (L : ℝ → ℝ) (t : ℝ) : lStar L t = sSup (L '' Icc 0 t) := by rfl

theorem lStar_bddAbove {L : ℝ → ℝ} {t : ℝ} (hL : ContinuousOn L (Icc 0 t)) :
    BddAbove (L '' Icc 0 t) :=
  (isCompact_Icc.image_of_continuousOn hL).bddAbove

theorem le_lStar {L : ℝ → ℝ} {t s : ℝ} (_ht : 0 ≤ t) (hL : ContinuousOn L (Icc 0 t))
    (hs : s ∈ Icc 0 t) :
    L s ≤ lStar L t :=
  le_csSup (lStar_bddAbove hL) ⟨s, hs, rfl⟩

theorem lStar_le {L : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ s ∈ Icc 0 t, L s ≤ M) :
    lStar L t ≤ M := by
  refine csSup_le ⟨L 0, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
  rintro y ⟨s, hs, rfl⟩
  exact hM s hs

theorem lStar_nonneg {L : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hL_nn : ∀ s ∈ Icc 0 t, 0 ≤ L s)
    (hL : ContinuousOn L (Icc 0 t)) :
    0 ≤ lStar L t :=
  (hL_nn 0 ⟨le_rfl, ht⟩).trans (le_lStar ht hL ⟨le_rfl, ht⟩)

theorem lStar_mem {L : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hL : ContinuousOn L (Icc 0 t)) :
    lStar L t ∈ L '' Icc 0 t :=
  (isCompact_Icc.image_of_continuousOn hL).sSup_mem ⟨L 0, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩

theorem monotoneOn_lStar {L : ℝ → ℝ} {J : Set ℝ} (hJ : IsSolInterval J)
    (hL : ContinuousOn L J) : MonotoneOn (lStar L) J := by
  intro s hs t ht hst
  have hs0 : 0 ≤ s := hJ.nonneg_of_mem hs
  have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
  exact lStar_le hs0 fun u hu ↦
    le_lStar ht0 (hL.mono (hJ.Icc_subset_of_mem ht)) ⟨hu.1, hu.2.trans hst⟩

/-- Running minimum $a_*(t) := \min_{\tau \in [0, t]} a(\tau)$ for linear coefficients. -/
noncomputable def linAInf (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf (a '' Icc 0 t)

/-- Definitional unfolding for `linAInf`. -/
lemma linAInf_def (a : ℝ → ℝ) (t : ℝ) : linAInf a t = sInf (a '' Icc 0 t) := by rfl

/-- Running maximum $a^*(t) := \max_{s \in [0, t]} a(s)$ for linear coefficients. -/
noncomputable def linASup (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (a '' Icc 0 t)

/-- Definitional unfolding for `linASup`. -/
lemma linASup_def (a : ℝ → ℝ) (t : ℝ) : linASup a t = sSup (a '' Icc 0 t) := by rfl

theorem linAInf_le {a : ℝ → ℝ} {t s : ℝ} (ha : ContinuousOn a (Icc 0 t))
    (hs : s ∈ Icc 0 t) :
    linAInf a t ≤ a s :=
  csInf_le (isCompact_Icc.image_of_continuousOn ha).bddBelow ⟨s, hs, rfl⟩

theorem le_linAInf {a : ℝ → ℝ} {t m : ℝ} (ht : 0 ≤ t) (hm : ∀ s ∈ Icc 0 t, m ≤ a s) :
    m ≤ linAInf a t := by
  refine le_csInf ⟨a 0, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
  rintro y ⟨s, hs, rfl⟩
  exact hm s hs

theorem linAInf_mem {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ContinuousOn a (Icc 0 t)) :
    linAInf a t ∈ a '' Icc 0 t :=
  (isCompact_Icc.image_of_continuousOn ha).sInf_mem ⟨a 0, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩

theorem le_linASup {a : ℝ → ℝ} {t s : ℝ} (ha : ContinuousOn a (Icc 0 t))
    (hs : s ∈ Icc 0 t) :
    a s ≤ linASup a t :=
  le_csSup (isCompact_Icc.image_of_continuousOn ha).bddAbove ⟨s, hs, rfl⟩

theorem linASup_le {a : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t) (hM : ∀ s ∈ Icc 0 t, a s ≤ M) :
    linASup a t ≤ M := by
  refine csSup_le ⟨a 0, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
  rintro y ⟨s, hs, rfl⟩
  exact hM s hs

theorem linASup_mem {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ContinuousOn a (Icc 0 t)) :
    linASup a t ∈ a '' Icc 0 t :=
  (isCompact_Icc.image_of_continuousOn ha).sSup_mem ⟨a 0, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩

theorem linAInf_le_linASup {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ContinuousOn a (Icc 0 t)) :
    linAInf a t ≤ linASup a t :=
  (linAInf_le ha ⟨le_rfl, ht⟩).trans (le_linASup ha ⟨le_rfl, ht⟩)

/-- Nonlinear quotient infimum
$a_*(t) := \inf_{s \in [0, t],\, x \in \mathbb{R} \setminus \{0\}} \frac{f(s, x)}{x}$. -/
noncomputable def nonlinAInf (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ f p.1 p.2 / p.2) '' (Icc 0 t ×ˢ ({0}ᶜ : Set ℝ)))

/-- Definitional unfolding for `nonlinAInf`. -/
lemma nonlinAInf_def (f : ℝ → ℝ → ℝ) (t : ℝ) :
    nonlinAInf f t = sInf ((fun p : ℝ × ℝ ↦ f p.1 p.2 / p.2) '' (Icc 0 t ×ˢ ({0}ᶜ : Set ℝ))) := by
  rfl

/-- Nonlinear quotient supremum
$a^*(t) := \sup_{s \in [0, t],\, x \in \mathbb{R} \setminus \{0\}} \frac{f(s, x)}{x}$. -/
noncomputable def nonlinASup (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ f p.1 p.2 / p.2) '' (Icc 0 t ×ˢ ({0}ᶜ : Set ℝ)))

/-- Definitional unfolding for `nonlinASup`. -/
lemma nonlinASup_def (f : ℝ → ℝ → ℝ) (t : ℝ) :
    nonlinASup f t = sSup ((fun p : ℝ × ℝ ↦ f p.1 p.2 / p.2) '' (Icc 0 t ×ˢ ({0}ᶜ : Set ℝ))) := by
  rfl

/-- In the linear case $f(t, x) = a(t)x$, the nonlinear quotient extrema `nonlinAInf` and
`nonlinASup` coincide with `linAInf` and `linASup`. -/
theorem nonlinAInf_linear_eq (a : ℝ → ℝ) (t : ℝ) :
    nonlinAInf (fun s x ↦ a s * x) t = linAInf a t := by
  have himg : (fun p : ℝ × ℝ ↦ a p.1 * p.2 / p.2) '' (Icc 0 t ×ˢ ({0}ᶜ : Set ℝ)) =
      a '' Icc 0 t := by
    ext y
    constructor
    · rintro ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
      rw [mem_compl_iff, mem_singleton_iff] at hx
      exact ⟨s, hs, by field_simp [hx]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(s, 1), ⟨hs, one_ne_zero⟩, by simp⟩
  rw [nonlinAInf_def, himg, linAInf_def]

theorem nonlinASup_linear_eq (a : ℝ → ℝ) (t : ℝ) :
    nonlinASup (fun s x ↦ a s * x) t = linASup a t := by
  have himg : (fun p : ℝ × ℝ ↦ a p.1 * p.2 / p.2) '' (Icc 0 t ×ˢ ({0}ᶜ : Set ℝ)) =
      a '' Icc 0 t := by
    ext y
    constructor
    · rintro ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
      rw [mem_compl_iff, mem_singleton_iff] at hx
      exact ⟨s, hs, by field_simp [hx]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(s, 1), ⟨hs, one_ne_zero⟩, by simp⟩
  rw [nonlinASup_def, himg, linASup_def]

/-- Under the Lipschitz condition with $f(t, 0) = 0$ on $J$, for every $t \in J$ the quotient set
$\{f(s, x)/x : s \in [0, t], x \neq 0\}$ is nonempty, bounded below and bounded above, satisfying
$-L^*(t) \le a_*(t) \le a^*(t) \le L^*(t)$. -/
theorem lemma_astar {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (hJ : IsSolInterval J) (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ x y : ℝ, |f t x - f t y| ≤ L t * |x - y|)
    (hf0 : ∀ t ∈ J, f t 0 = 0) :
    ∀ t ∈ J,
      let S := (fun p : ℝ × ℝ ↦ f p.1 p.2 / p.2) '' (Icc 0 t ×ˢ ({0}ᶜ : Set ℝ))
      S.Nonempty ∧ BddBelow S ∧ BddAbove S ∧
        -lStar L t ≤ nonlinAInf f t ∧ nonlinAInf f t ≤ nonlinASup f t ∧
        nonlinASup f t ≤ lStar L t := by
  intro t ht S
  have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
  have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  have hL_Icc : ContinuousOn L (Icc 0 t) := hL_cont.mono hsub
  have hq_bd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, x ≠ 0 → -lStar L t ≤ f s x / x ∧ f s x / x ≤ lStar L t := by
    intro s hs x hx
    have hsJ : s ∈ J := hsub hs
    have h1 := hLip s hsJ x 0
    rw [hf0 s hsJ, sub_zero, sub_zero] at h1
    have hdiv : |f s x / x| ≤ L s := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
      exact h1
    have hLs : L s ≤ lStar L t := le_lStar ht0 hL_Icc hs
    exact abs_le.mp (hdiv.trans hLs)
  have hne : S.Nonempty := ⟨f 0 1 / 1, (0, 1), ⟨⟨le_rfl, ht0⟩, one_ne_zero⟩, rfl⟩
  have hbb : BddBelow S := ⟨-lStar L t, by
    rintro y ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact (hq_bd s hs x (by simpa using hx)).1⟩
  have hba : BddAbove S := ⟨lStar L t, by
    rintro y ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact (hq_bd s hs x (by simpa using hx)).2⟩
  have hinf : -lStar L t ≤ nonlinAInf f t := le_csInf hne (by
    rintro y ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact (hq_bd s hs x (by simpa using hx)).1)
  have hsup : nonlinASup f t ≤ lStar L t := csSup_le hne (by
    rintro y ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact (hq_bd s hs x (by simpa using hx)).2)
  have hmid : nonlinAInf f t ≤ nonlinASup f t := by
    refine (csInf_le hbb ⟨(0, 1), ⟨⟨le_rfl, ht0⟩, one_ne_zero⟩, rfl⟩).trans ?_
    exact le_csSup hba ⟨(0, 1), ⟨⟨le_rfl, ht0⟩, one_ne_zero⟩, rfl⟩
  exact ⟨hne, hbb, hba, hinf, hmid, hsup⟩

/-- Quotient inequalities `nonlinAInf f t ≤ f s x / x ≤ nonlinASup f t` for
$s \in [0, t], x \neq 0$. -/
theorem nonlinAInf_le_div_and_div_le_nonlinASup {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (hJ : IsSolInterval J) (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ x y : ℝ, |f t x - f t y| ≤ L t * |x - y|)
    (hf0 : ∀ t ∈ J, f t 0 = 0) {t s x : ℝ} (ht : t ∈ J) (hs : s ∈ Icc 0 t) (hx : x ≠ 0) :
    nonlinAInf f t ≤ f s x / x ∧ f s x / x ≤ nonlinASup f t := by
  obtain ⟨_, hbb, hba, _⟩ := lemma_astar hJ hL_cont hLip hf0 t ht
  exact ⟨csInf_le hbb ⟨(s, x), ⟨hs, hx⟩, rfl⟩, le_csSup hba ⟨(s, x), ⟨hs, hx⟩, rfl⟩⟩

end Papers.arxiv_2110_13147
