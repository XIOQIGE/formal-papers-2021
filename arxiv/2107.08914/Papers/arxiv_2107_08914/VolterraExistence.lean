module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. D. Cong, "Semigroup property of
   fractional differential operators and its applications", arXiv:2107.08914,
   https://arxiv.org/abs/2107.08914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08914.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Volterra Equivalence and Existence–Uniqueness for Multi-Order Caputo Systems

Establishes the equivalence between Caputo fractional differential equations of orders
$\beta \in (0, 1]$ and Volterra integral equations on $[a, b]$, defines continuous multi-order
Caputo solutions `IsMultiOrderCaputoSol`, and proves global existence and uniqueness of solutions
to Lipschitz multi-order and single-order Caputo systems via a Bielecki exponentially weighted
Banach contraction on $C([a, b], \mathbb{R}^k)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_08914.isContCaputoDiffOn_eq_volterra_iff`: Volterra integral equivalence
  for scalar or Banach-valued Caputo differential equations of order $0 < \beta \le 1$.
- `Papers.arxiv_2107_08914.IsMultiOrderCaputoSol`: continuous multi-order Caputo solution
  predicate on $[a, b]$, with `isMultiOrderCaputoSol_def` and `isMultiOrderCaputoSol_iff`.
- `Papers.arxiv_2107_08914.isMultiOrderCaputoSol_iff_volterra`: Volterra integral equivalence
  for multi-order Caputo systems with orders in $(0, 1]$.
- `Papers.arxiv_2107_08914.existsUnique_isMultiOrderCaputoSol`: existence and uniqueness on
  $[a, b]$ for multi-order Caputo systems (Diethelm–Siegmund–Tuan Theorem 2.3).
- `Papers.arxiv_2107_08914.existsUnique_singleOrderCaputoSol`: specialization to constant
  order $\gamma \in (0, 1]$.
- `Papers.arxiv_2107_08914.exists_isMultiOrderCaputoSol_witness`,
  `Papers.arxiv_2107_08914.exists_isMultiOrderCaputoSol_explicit_witness`:
  non-vacuity witnesses.

## Source correspondence

* `main.tex` (`arXiv:2107.08914`):
  - Section 4 (`\label{sec.applications}`, `main.tex:645-646`): Volterra integral equivalence for
    Caputo fractional differential equations of order $\beta \in (0, 1]$
    (`isContCaputoDiffOn_eq_volterra_iff`, `isMultiOrderCaputoSol_iff_volterra`).
  - Proof of `\label{cor.1}` (`main.tex:709-716`) and `\label{thm.reduce2}` (`main.tex:799-804`),
    citing Diethelm, Siegmund, and Tuan (2017), Theorem 2.3:
    `existsUnique_isMultiOrderCaputoSol`, `existsUnique_singleOrderCaputoSol`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2107_08914

/-! ### 1. Volterra Equivalence for Order `0 < β ≤ 1` -/

section VolterraEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Volterra integral equivalence on $[a, b]$ ($a < b$) for Caputo fractional differential
equations of order $0 < \beta \le 1$ with continuous right-hand side $h \in C([a, b], E)$:
`x` is continuously Caputo $\beta$-differentiable with $x(a) = x_0$ and
${}^C D_a^\beta x = h$ on $[a, b]$ if and only if $x \in C([a, b], E)$ and
$x(t) = x_0 + J_a^\beta h(t)$ for all $t \in [a, b]$. -/
theorem isContCaputoDiffOn_eq_volterra_iff {β a b : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hab : a < b) {h : ℝ → E} (hh : ContinuousOn h (Icc a b)) (x₀ : E) (x : ℝ → E) :
    (IsContCaputoDiffOn β a b x ∧ x a = x₀ ∧
        ∀ t ∈ Icc a b, caputoDerivWithin β a b x t = h t) ↔
      (ContinuousOn x (Icc a b) ∧ ∀ t ∈ Icc a b, x t = x₀ + rlIntegral β a h t) := by
  rcases eq_or_lt_of_le hβ1 with rfl | hβlt
  · constructor
    · rintro ⟨hx_diff, hxa, hder⟩
      have hx_cd : ContDiffOn ℝ 1 x (Icc a b) := by
        simpa using (isContCaputoDiffOn_natCast_iff (n := 1)).mp (by simpa using hx_diff)
      refine ⟨hx_cd.continuousOn, fun t ht ↦ ?_⟩
      have hcongr : EqOn (derivWithin x (Icc a b)) h (Icc a t) := fun s hs ↦ by
        have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
        rw [← iteratedDerivWithin_one, ← caputoDerivWithin_natCast (n := 1) hab hs' x hx_cd]
        simpa using hder s hs'
      rw [eq_add_rlIntegral_one_derivWithin hx_cd ht, hxa, rlIntegral_congr hcongr ht.1]
    · rintro ⟨_, hx_eq⟩
      let y : ℝ → E := fun t ↦ x₀ + rlIntegral 1 a h t
      have hJ_cd : ContDiffOn ℝ 1 (rlIntegral 1 a h) (Icc a b) :=
        contDiffOn_rlIntegral_one hab hh
      have hy_cd : ContDiffOn ℝ 1 y (Icc a b) := contDiffOn_const.add hJ_cd
      have hx_cd : ContDiffOn ℝ 1 x (Icc a b) := hy_cd.congr hx_eq
      refine ⟨?_, ?_, fun t ht ↦ ?_⟩
      · simpa using (isContCaputoDiffOn_natCast_iff (n := 1)).mpr (by simpa using hx_cd)
      · rw [hx_eq a ⟨le_rfl, hab.le⟩, rlIntegral_same one_pos, add_zero]
      · have hd_y : derivWithin y (Icc a b) t = h t := by
          have hdJ : HasDerivWithinAt (rlIntegral 1 a h) (h t) (Icc a b) t := by
            rw [← derivWithin_rlIntegral_one hab hh ht]
            exact (hJ_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
          have hy_der : HasDerivWithinAt y (0 + h t) (Icc a b) t :=
            (hasDerivWithinAt_const t (Icc a b) x₀).fun_add hdJ
          simpa using hy_der.derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht)
        rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
          caputoDerivWithin_natCast (n := 1) hab ht x (by simpa using hx_cd),
          iteratedDerivWithin_one, derivWithin_congr hx_eq (hx_eq t ht), hd_y]
  · have hceil : Nat.ceil β = 1 :=
      (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using hβ0, by simpa using hβlt.le⟩
    have h1β : 0 < 1 - β := sub_pos.mpr hβlt
    constructor
    · rintro ⟨hx_diff, hxa, hder⟩
      have hx_cont : ContinuousOn x (Icc a b) := hx_diff.continuousOn
      refine ⟨hx_cont, fun t ht ↦ ?_⟩
      let g : ℝ → E := fun s ↦ x s - x a
      have hg_cont : ContinuousOn g (Icc a b) := hx_cont.sub continuousOn_const
      have hrl : IsContRLDiffOn β a b g :=
        (isContCaputoDiffOn_of_pos_lt_one_iff hβ0 hβlt).mp hx_diff
      let v : ℝ → E := rlIntegral (1 - β) a g
      have hv_cd : ContDiffOn ℝ 1 v (Icc a b) := by
        simpa [v, hceil] using hrl.contDiffOn_rlIntegral
      have hv_eq_rl : v = riemannLiouvilleIntegral (1 - β) a g :=
        funext fun s ↦ rlIntegral_of_pos h1β a g s
      have hdv : EqOn (derivWithin v (Icc a b)) h (Icc a b) := fun s hs ↦ by
        rw [hv_eq_rl, ← rlDerivWithin_of_pos_lt_one hβ0 hβlt a b g s,
          ← caputoDerivWithin_of_pos_lt_one hβ0 hβlt a b x s]
        exact hder s hs
      have hv_eq : EqOn v (rlIntegral 1 a h) (Icc a b) := fun s hs ↦ by
        have hva : v a = 0 := rlIntegral_same h1β a g
        rw [← sub_zero (v s), ← hva, ← rlIntegral_one_derivWithin hv_cd hs]
        exact rlIntegral_congr (hdv.mono (Icc_subset_Icc_right hs.2)) hs.1
      have hJ1 : EqOn (rlIntegral 1 a g) (rlIntegral 1 a (rlIntegral β a h)) (Icc a b) :=
        fun s hs ↦ by
          have h1 : (1 : ℝ) = β + (1 - β) := (add_sub_cancel β 1).symm
          have h2 : β + 1 = 1 + β := add_comm β 1
          calc rlIntegral 1 a g s
              = rlIntegral (β + (1 - β)) a g s := by rw [← h1]
            _ = rlIntegral β a v s := (rlIntegral_rlIntegral hβ0.le h1β.le hg_cont hs).symm
            _ = rlIntegral β a (rlIntegral 1 a h) s :=
                rlIntegral_congr (hv_eq.mono (Icc_subset_Icc_right hs.2)) hs.1
            _ = rlIntegral (β + 1) a h s := rlIntegral_rlIntegral hβ0.le zero_le_one hh hs
            _ = rlIntegral (1 + β) a h s := by rw [h2]
            _ = rlIntegral 1 a (rlIntegral β a h) s :=
                (rlIntegral_rlIntegral zero_le_one hβ0.le hh hs).symm
      have hJh_cont : ContinuousOn (rlIntegral β a h) (Icc a b) :=
        continuousOn_rlIntegral hβ0.le hab.le hh
      have hgt : g t = rlIntegral β a h t := by
        rw [← derivWithin_rlIntegral_one hab hg_cont ht, derivWithin_congr hJ1 (hJ1 ht),
          derivWithin_rlIntegral_one hab hJh_cont ht]
      exact eq_add_of_sub_eq' (by simpa [g, hxa] using hgt)
    · rintro ⟨hx_cont, hx_eq⟩
      have hxa : x a = x₀ := by
        rw [hx_eq a ⟨le_rfl, hab.le⟩, rlIntegral_same hβ0, add_zero]
      let g : ℝ → E := fun s ↦ x s - x a
      have hg_cont : ContinuousOn g (Icc a b) := hx_cont.sub continuousOn_const
      have hg_eq : EqOn g (rlIntegral β a h) (Icc a b) := fun s hs ↦ by
        dsimp only [g]
        rw [hx_eq s hs, hxa, add_sub_cancel_left]
      have hv_eq : EqOn (rlIntegral (1 - β) a g) (rlIntegral 1 a h) (Icc a b) := fun s hs ↦ by
        rw [rlIntegral_congr (hg_eq.mono (Icc_subset_Icc_right hs.2)) hs.1,
          rlIntegral_rlIntegral h1β.le hβ0.le hh hs, sub_add_cancel]
      have hv_cd : ContDiffOn ℝ 1 (rlIntegral (1 - β) a g) (Icc a b) :=
        (contDiffOn_rlIntegral_one hab hh).congr hv_eq
      have hrl : IsContRLDiffOn β a b g := by
        refine isContRLDiffOn_iff.mpr ⟨hβ0.le, hg_cont, ?_⟩
        simpa [hceil] using hv_cd
      refine ⟨(isContCaputoDiffOn_of_pos_lt_one_iff hβ0 hβlt).mpr hrl, hxa, fun t ht ↦ ?_⟩
      have hv_rl : riemannLiouvilleIntegral (1 - β) a g = rlIntegral (1 - β) a g :=
        funext fun s ↦ (rlIntegral_of_pos h1β a g s).symm
      rw [caputoDerivWithin_of_pos_lt_one hβ0 hβlt a b x t,
        rlDerivWithin_of_pos_lt_one hβ0 hβlt a b g t, hv_rl,
        derivWithin_congr hv_eq (hv_eq ht), derivWithin_rlIntegral_one hab hh ht]

end VolterraEquivalence

/-! ### 2. Multi-Order Caputo Solutions and Volterra Equivalence -/

section MultiOrderDef

/-- A function $x : \mathbb{R} \to \mathbb{R}^k$ is a continuous multi-order Caputo solution on
$[a, b]$ of the system ${}^C D_a^{\beta_i} x_i(t) = F(t, x(t))_i$ with initial datum
$x(a) = x_0$ if each component $x_i$ is continuously Caputo $\beta_i$-differentiable on $[a, b]$,
$x(a) = x_0$, and the system equation holds at every $t \in [a, b]$ and
$i \in \mathrm{Fin}\,k$. -/
def IsMultiOrderCaputoSol {k : ℕ} (β : Fin k → ℝ) (a b : ℝ)
    (F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)) (x₀ : Fin k → ℝ) (x : ℝ → Fin k → ℝ) : Prop :=
  (∀ i : Fin k, IsContCaputoDiffOn (β i) a b (fun t ↦ x t i)) ∧
    x a = x₀ ∧
    ∀ t ∈ Icc a b, ∀ i : Fin k,
      caputoDerivWithin (β i) a b (fun s ↦ x s i) t = F t (x t) i

/-- Definitional unfolding of `IsMultiOrderCaputoSol`. -/
lemma isMultiOrderCaputoSol_def {k : ℕ} (β : Fin k → ℝ) (a b : ℝ)
    (F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)) (x₀ : Fin k → ℝ) (x : ℝ → Fin k → ℝ) :
    IsMultiOrderCaputoSol β a b F x₀ x =
      ((∀ i : Fin k, IsContCaputoDiffOn (β i) a b (fun t ↦ x t i)) ∧
        x a = x₀ ∧
        ∀ t ∈ Icc a b, ∀ i : Fin k,
          caputoDerivWithin (β i) a b (fun s ↦ x s i) t = F t (x t) i) := by
  rfl

/-- Unfolding equivalence for `IsMultiOrderCaputoSol`. -/
@[simp, grind =] theorem isMultiOrderCaputoSol_iff {k : ℕ} {β : Fin k → ℝ} {a b : ℝ}
    {F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)} {x₀ : Fin k → ℝ} {x : ℝ → Fin k → ℝ} :
    IsMultiOrderCaputoSol β a b F x₀ x ↔
      (∀ i : Fin k, IsContCaputoDiffOn (β i) a b (fun t ↦ x t i)) ∧
        x a = x₀ ∧
        ∀ t ∈ Icc a b, ∀ i : Fin k,
          caputoDerivWithin (β i) a b (fun s ↦ x s i) t = F t (x t) i := by
  exact Iff.rfl

/-- Componentwise `IsContCaputoDiffOn` extraction from `IsMultiOrderCaputoSol`. -/
theorem IsMultiOrderCaputoSol.isContCaputoDiffOn {k : ℕ} {β : Fin k → ℝ} {a b : ℝ}
    {F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)} {x₀ : Fin k → ℝ} {x : ℝ → Fin k → ℝ}
    (hx : IsMultiOrderCaputoSol β a b F x₀ x) (i : Fin k) :
    IsContCaputoDiffOn (β i) a b (fun t ↦ x t i) :=
  hx.1 i

/-- Initial-value extraction $x(a) = x_0$ from `IsMultiOrderCaputoSol`. -/
theorem IsMultiOrderCaputoSol.at_left {k : ℕ} {β : Fin k → ℝ} {a b : ℝ}
    {F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)} {x₀ : Fin k → ℝ} {x : ℝ → Fin k → ℝ}
    (hx : IsMultiOrderCaputoSol β a b F x₀ x) : x a = x₀ :=
  hx.2.1

/-- Pointwise system equation extraction from `IsMultiOrderCaputoSol`. -/
theorem IsMultiOrderCaputoSol.caputoDerivWithin_eq {k : ℕ} {β : Fin k → ℝ} {a b : ℝ}
    {F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)} {x₀ : Fin k → ℝ} {x : ℝ → Fin k → ℝ}
    (hx : IsMultiOrderCaputoSol β a b F x₀ x) {t : ℝ} (ht : t ∈ Icc a b) (i : Fin k) :
    caputoDerivWithin (β i) a b (fun s ↦ x s i) t = F t (x t) i :=
  hx.2.2 t ht i

/-- Continuity on $[a, b]$ of any solution satisfying `IsMultiOrderCaputoSol`. -/
theorem IsMultiOrderCaputoSol.continuousOn {k : ℕ} {β : Fin k → ℝ} {a b : ℝ}
    {F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)} {x₀ : Fin k → ℝ} {x : ℝ → Fin k → ℝ}
    (hx : IsMultiOrderCaputoSol β a b F x₀ x) : ContinuousOn x (Icc a b) :=
  continuousOn_pi.mpr fun i ↦ (hx.1 i).continuousOn

private lemma continuousOn_comp_right_Icc {k : ℕ} {a b : ℝ}
    {F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)} {x : ℝ → Fin k → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hx_cont : ContinuousOn x (Icc a b)) :
    ContinuousOn (fun s ↦ F s (x s)) (Icc a b) :=
  hF_cont.comp (continuousOn_id.prodMk hx_cont) fun _ hs ↦ ⟨hs, mem_univ _⟩

/-- Multi-order Volterra integral equivalence on $[a, b]$ ($a < b$) for orders
$\beta_i \in (0, 1]$ and continuous vector field $F$ on $[a, b] \times \mathbb{R}^k$. -/
theorem isMultiOrderCaputoSol_iff_volterra {k : ℕ} {β : Fin k → ℝ} {a b : ℝ}
    {F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)} {x₀ : Fin k → ℝ} {x : ℝ → Fin k → ℝ}
    (hβ : ∀ i, 0 < β i ∧ β i ≤ 1) (hab : a < b)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ)) :
    IsMultiOrderCaputoSol β a b F x₀ x ↔
      ContinuousOn x (Icc a b) ∧
        ∀ t ∈ Icc a b, ∀ i : Fin k,
          x t i = x₀ i + rlIntegral (β i) a (fun s ↦ F s (x s) i) t := by
  constructor
  · intro hx
    have hx_cont : ContinuousOn x (Icc a b) := hx.continuousOn
    have hFx_cont : ContinuousOn (fun s ↦ F s (x s)) (Icc a b) :=
      continuousOn_comp_right_Icc hF_cont hx_cont
    refine ⟨hx_cont, fun t ht i ↦ ?_⟩
    have hh_i : ContinuousOn (fun s ↦ F s (x s) i) (Icc a b) :=
      (continuous_apply i).comp_continuousOn hFx_cont
    have hcomp := (isContCaputoDiffOn_eq_volterra_iff (hβ i).1 (hβ i).2 hab hh_i (x₀ i)
      (fun s ↦ x s i)).mp ⟨hx.1 i, congrFun hx.2.1 i, fun s hs ↦ hx.2.2 s hs i⟩
    exact hcomp.2 t ht
  · rintro ⟨hx_cont, hvol⟩
    have hFx_cont : ContinuousOn (fun s ↦ F s (x s)) (Icc a b) :=
      continuousOn_comp_right_Icc hF_cont hx_cont
    have hcomp : ∀ i : Fin k,
        IsContCaputoDiffOn (β i) a b (fun s ↦ x s i) ∧ x a i = x₀ i ∧
          ∀ t ∈ Icc a b, caputoDerivWithin (β i) a b (fun s ↦ x s i) t = F t (x t) i := by
      intro i
      have hh_i : ContinuousOn (fun s ↦ F s (x s) i) (Icc a b) :=
        (continuous_apply i).comp_continuousOn hFx_cont
      have hx_i : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
        (continuous_apply i).comp_continuousOn hx_cont
      exact (isContCaputoDiffOn_eq_volterra_iff (hβ i).1 (hβ i).2 hab hh_i (x₀ i)
        (fun s ↦ x s i)).mpr ⟨hx_i, fun t ht ↦ hvol t ht i⟩
    refine isMultiOrderCaputoSol_iff.mpr ⟨fun i ↦ (hcomp i).1, funext fun i ↦ (hcomp i).2.1,
      fun t ht i ↦ (hcomp i).2.2 t ht⟩

end MultiOrderDef

/-! ### 3. Bielecki Contraction and Existence–Uniqueness (Diethelm–Siegmund–Tuan Thm 2.3) -/

section ExistenceUniqueness

private def clampIcc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : Icc a b :=
  ⟨max a (min b t), le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma continuous_clampIcc {a b : ℝ} (hab : a ≤ b) : Continuous (clampIcc hab) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampIcc_of_mem {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b) :
    clampIcc hab t = ⟨t, ht⟩ := by
  ext
  simp [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

private noncomputable def bieleckiLinearMap (a b c : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun t ↦ Real.exp (-c * ((t : ℝ) - a)) • u t, by fun_prop⟩
      map_add' := fun u v ↦ by ext t; exact smul_add _ _ _
      map_smul' := fun r u ↦ by ext t; exact smul_comm _ _ _ }
    (max 1 (Real.exp (-c * (b - a))))
    fun u ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
      change ‖Real.exp (-c * ((t : ℝ) - a)) • u t‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine mul_le_mul ?_ (u.norm_coe_le_norm t) (norm_nonneg _) (by positivity)
      rcases le_or_gt 0 c with hc | hc
      · exact le_max_of_le_left (Real.exp_le_one_iff.mpr (by nlinarith [t.2.1]))
      · exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))

private noncomputable def bieleckiRescale (a b c : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(Icc a b, E) ≃L[ℝ] C(Icc a b, E) :=
  ContinuousLinearEquiv.equivOfInverse
    (bieleckiLinearMap a b c E) (bieleckiLinearMap a b (-c) E)
    (fun u ↦ by
      ext t
      change Real.exp (- -c * ((t : ℝ) - a)) • (Real.exp (-c * ((t : ℝ) - a)) • u t) = u t
      rw [smul_smul, ← Real.exp_add,
        show - -c * ((t : ℝ) - a) + -c * ((t : ℝ) - a) = 0 by ring, Real.exp_zero, one_smul])
    (fun u ↦ by
      ext t
      change Real.exp (-c * ((t : ℝ) - a)) • (Real.exp (- -c * ((t : ℝ) - a)) • u t) = u t
      rw [smul_smul, ← Real.exp_add,
        show -c * ((t : ℝ) - a) + - -c * ((t : ℝ) - a) = 0 by ring, Real.exp_zero, one_smul])

@[simp] private lemma bieleckiRescale_apply (a b c : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : C(Icc a b, E)) (t : Icc a b) :
    bieleckiRescale a b c E u t = Real.exp (-c * ((t : ℝ) - a)) • u t :=
  rfl

@[simp] private lemma bieleckiRescale_symm_apply (a b c : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (w : C(Icc a b, E)) (t : Icc a b) :
    (bieleckiRescale a b c E).symm w t = Real.exp (c * ((t : ℝ) - a)) • w t := by
  change Real.exp (- -c * ((t : ℝ) - a)) • w t = Real.exp (c * ((t : ℝ) - a)) • w t
  rw [neg_neg]

private lemma integrableOn_sub_rpow_mul_exp {γ a t c : ℝ} (hγ : 0 < γ) (hat : a ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (γ - 1) * Real.exp (c * (s - a))) (Ioo a t) := by
  have hrpow : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (γ - 1)) (Ioo a t) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 (t - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (γ - 1)) volume a t := by
      simpa [sub_self] using (h0.comp_sub_left t).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp h1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp (c * (s - a))) (Icc a t))
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (t - s) ^ (γ - 1) * Real.exp (c * (s - a))) (volume.restrict (Ioo a t)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact (ContinuousOn.rpow_const ((continuousOn_const (s := Ioo a t)).sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')).mul (by fun_prop)
  refine (hrpow.mul_const (max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hts _),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    ((Real.norm_of_nonneg (Real.exp_nonneg _) ▸ hM s (Ioo_subset_Icc_self hs)).trans
      (le_max_left M 0))
    (Real.rpow_nonneg hts.le _)

private lemma integral_sub_rpow_mul_exp_le {γ a t c : ℝ}
    (hγ : 0 < γ) (hat : a ≤ t) (hc : 0 < c) :
    ∫ s in Ioo a t, (t - s) ^ (γ - 1) * Real.exp (c * (s - a)) ≤
      Real.exp (c * (t - a)) * ((1 / c) ^ γ * Real.Gamma γ) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp only [Ioo_self, setIntegral_empty, sub_self, mul_zero, Real.exp_zero, one_mul]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos hγ).le
  · have hcov : ∫ s in Ioo a t, (t - s) ^ (γ - 1) * Real.exp (c * (s - a)) =
        Real.exp (c * (t - a)) * ∫ u in Ioo 0 (t - a), u ^ (γ - 1) * Real.exp (-(c * u)) := by
      have heq : (∫ s in a..t, (t - s) ^ (γ - 1) * Real.exp (c * (s - a))) =
          ∫ s in a..t, (t - s) ^ (γ - 1) * Real.exp (c * ((t - (t - s)) - a)) :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [sub_sub_cancel]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u ↦ u ^ (γ - 1) * Real.exp (c * ((t - u) - a))) t (a := a) (b := t)
      simp only [sub_self] at hcomp
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat, heq, hcomp,
        intervalIntegral.integral_of_le (sub_pos.mpr hlt).le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [show c * (t - u - a) = c * (t - a) + -(c * u) by ring, Real.exp_add]
      ring
    have hint_Ioi : IntegrableOn (fun u : ℝ ↦ u ^ (γ - 1) * Real.exp (-(c * u))) (Ioi 0) := by
      have hG := (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ (γ - 1)) 0 hc).mpr
        (by simpa [mul_zero] using Real.GammaIntegral_convergent hγ)
      have hG' : IntegrableOn
          (fun u : ℝ ↦ c ^ (-(γ - 1)) * (Real.exp (-(c * u)) * (c * u) ^ (γ - 1))) (Ioi 0) :=
        hG.const_mul (c ^ (-(γ - 1)))
      refine hG'.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [Real.mul_rpow hc.le (mem_Ioi.mp hu).le, Real.rpow_neg hc.le]
      have hne : c ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hc (γ - 1)).ne'
      field_simp [hne]
    have hle : ∫ u in Ioo 0 (t - a), u ^ (γ - 1) * Real.exp (-(c * u)) ≤
        (1 / c) ^ γ * Real.Gamma γ := by
      rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hγ hc]
      refine setIntegral_mono_set hint_Ioi ?_ (Eventually.of_forall fun _ hu ↦ hu.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)
    rw [hcov]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)

/-- **Diethelm–Siegmund–Tuan (2017), Theorem 2.3**: if $a < b$, $\beta_i \in (0, 1]$ for all
$i \in \mathrm{Fin}\,k$, $F : [a, b] \times \mathbb{R}^k \to \mathbb{R}^k$ is continuous on
$[a, b] \times \mathbb{R}^k$ and uniformly Lipschitz in the state variable on $[a, b]$, then for
every initial value $x_0 \in \mathbb{R}^k$ there exists a continuous multi-order Caputo solution
on $[a, b]$, and any two solutions agree on $[a, b]$. -/
theorem existsUnique_isMultiOrderCaputoSol {k : ℕ} {β : Fin k → ℝ} {a b : ℝ}
    {F : ℝ → (Fin k → ℝ) → (Fin k → ℝ)} {x₀ : Fin k → ℝ}
    (hab : a < b) (hβ : ∀ i, 0 < β i ∧ β i ≤ 1)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ u v : Fin k → ℝ, ‖F t u - F t v‖ ≤ L * ‖u - v‖) :
    (∃ x : ℝ → Fin k → ℝ, IsMultiOrderCaputoSol β a b F x₀ x) ∧
      (∀ x₁ x₂ : ℝ → Fin k → ℝ,
        IsMultiOrderCaputoSol β a b F x₀ x₁ →
        IsMultiOrderCaputoSol β a b F x₀ x₂ →
        EqOn x₁ x₂ (Icc a b)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨⟨fun _ ↦ x₀, ?_⟩, fun x₁ x₂ _ _ t _ ↦ funext fun i ↦ Fin.elim0 i⟩
    exact isMultiOrderCaputoSol_iff.mpr
      ⟨fun i ↦ Fin.elim0 i, rfl, fun _ _ i ↦ Fin.elim0 i⟩
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
    obtain ⟨L₀, hL₀⟩ := hF_lip
    let L : ℝ := max L₀ 0
    have hL_nn : 0 ≤ L := le_max_right L₀ 0
    have hL_lip : ∀ t ∈ Icc a b, ∀ u v : Fin k → ℝ, ‖F t u - F t v‖ ≤ L * ‖u - v‖ :=
      fun t ht u v ↦ (hL₀ t ht u v).trans
        (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (norm_nonneg _))
    let βmin : ℝ := Finset.univ.inf' Finset.univ_nonempty β
    have hβmin_pos : 0 < βmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ (hβ i).1
    have hβmin_le : ∀ i : Fin k, βmin ≤ β i := fun i ↦ Finset.inf'_le β (Finset.mem_univ i)
    let c : ℝ := (2 * L + 1) ^ (1 / βmin)
    have hc_ge_one : 1 ≤ c := Real.one_le_rpow (by linarith) (by positivity)
    have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge_one
    have hc_bound : ∀ i : Fin k, L / c ^ β i ≤ 1 / 2 := fun i ↦ by
      have hcβ_min : c ^ βmin = 2 * L + 1 := by
        dsimp only [c]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβmin_pos.ne', Real.rpow_one]
      have hcβ_ge : 2 * L + 1 ≤ c ^ β i :=
        hcβ_min.symm.le.trans (Real.rpow_le_rpow_of_exponent_le hc_ge_one (hβmin_le i))
      have hcβ_pos : 0 < c ^ β i := Real.rpow_pos_of_pos hc_pos (β i)
      rw [div_le_div_iff₀ hcβ_pos two_pos]
      linarith
    let uExt : C(Icc a b, Fin k → ℝ) → ℝ → Fin k → ℝ := fun u s ↦ u (clampIcc hab.le s)
    have huExt_cont : ∀ u, Continuous (uExt u) := fun u ↦
      u.continuous.comp (continuous_clampIcc hab.le)
    have hFu_cont : ∀ u, ContinuousOn (fun s ↦ F s (uExt u s)) (Icc a b) := fun u ↦
      continuousOn_comp_right_Icc hF_cont (huExt_cont u).continuousOn
    let T : C(Icc a b, Fin k → ℝ) → C(Icc a b, Fin k → ℝ) := fun u ↦
      ⟨fun t i ↦ x₀ i + rlIntegral (β i) a (fun s ↦ F s (uExt u s) i) (t : ℝ), by
        refine (continuousOn_pi.mpr fun i ↦ continuousOn_const.add ?_).comp_continuous
          continuous_subtype_val fun t ↦ t.2
        exact continuousOn_rlIntegral (hβ i).1.le hab.le
          ((continuous_apply i).comp_continuousOn (hFu_cont u))⟩
    let W := bieleckiRescale a b c (Fin k → ℝ)
    let Tc : C(Icc a b, Fin k → ℝ) → C(Icc a b, Fin k → ℝ) := fun w ↦ W (T (W.symm w))
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) Tc := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      let u₁ := W.symm w₁
      let u₂ := W.symm w₂
      change ‖(W (T u₁) - W (T u₂)) t‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖
      have hWsub : (W (T u₁) - W (T u₂)) t =
          Real.exp (-c * ((t : ℝ) - a)) • (T u₁ t - T u₂ t) := by
        rw [← map_sub W (T u₁) (T u₂), bieleckiRescale_apply, ContinuousMap.sub_apply]
      rw [hWsub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← le_div_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg, ← neg_mul, neg_neg]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      have hi_eq : (T u₁ t - T u₂ t) i =
          rlIntegral (β i) a
            (fun s ↦ F s (uExt u₁ s) i - F s (uExt u₂ s) i) (t : ℝ) := by
        have hF₁ : ContinuousOn (fun s ↦ F s (uExt u₁ s) i) (Icc a (t : ℝ)) :=
          ((continuous_apply i).comp_continuousOn (hFu_cont u₁)).mono
            (Icc_subset_Icc_right t.2.2)
        have hF₂ : ContinuousOn (fun s ↦ F s (uExt u₂ s) i) (Icc a (t : ℝ)) :=
          ((continuous_apply i).comp_continuousOn (hFu_cont u₂)).mono
            (Icc_subset_Icc_right t.2.2)
        dsimp only [Pi.sub_apply, T, ContinuousMap.coe_mk]
        rw [add_sub_add_left_eq_sub, ← rlIntegral_sub (hβ i).1.le hF₁ hF₂]
        rfl
      rw [hi_eq, rlIntegral_of_pos (hβ i).1, riemannLiouvilleIntegral_def]
      have hG : 0 < Real.Gamma (β i) := Real.Gamma_pos_of_pos (hβ i).1
      have hdom : IntegrableOn
          (fun s : ℝ ↦ (L * ‖w₁ - w₂‖ / Real.Gamma (β i)) *
            ((t - s) ^ (β i - 1) * Real.exp (c * (s - a)))) (Ioo a (t : ℝ)) :=
        (integrableOn_sub_rpow_mul_exp (hβ i).1 t.2.1).const_mul _
      have hnorm_le : ‖∫ s in Ioo a (t : ℝ),
            (((t : ℝ) - s) ^ (β i - 1) / Real.Gamma (β i)) •
              (F s (uExt u₁ s) i - F s (uExt u₂ s) i)‖ ≤
          (L * ‖w₁ - w₂‖ / Real.Gamma (β i)) *
            ∫ s in Ioo a (t : ℝ), ((t : ℝ) - s) ^ (β i - 1) * Real.exp (c * (s - a)) := by
        rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
        have hs_mem : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
        have hF_bound : ‖F s (uExt u₁ s) i - F s (uExt u₂ s) i‖ ≤
            L * Real.exp (c * (s - a)) * ‖w₁ - w₂‖ := by
          calc ‖F s (uExt u₁ s) i - F s (uExt u₂ s) i‖
              ≤ ‖F s (uExt u₁ s) - F s (uExt u₂ s)‖ :=
                norm_le_pi_norm (F s (uExt u₁ s) - F s (uExt u₂ s)) i
            _ ≤ L * ‖uExt u₁ s - uExt u₂ s‖ := hL_lip s hs_mem _ _
            _ = L * ‖Real.exp (c * (s - a)) • (w₁ ⟨s, hs_mem⟩ - w₂ ⟨s, hs_mem⟩)‖ := by
              dsimp only [uExt, u₁, u₂, W]
              rw [clampIcc_of_mem hab.le hs_mem, bieleckiRescale_symm_apply,
                bieleckiRescale_symm_apply, ← smul_sub]
            _ = L * (Real.exp (c * (s - a)) * ‖(w₁ - w₂) ⟨s, hs_mem⟩‖) := by
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ContinuousMap.sub_apply]
            _ ≤ L * (Real.exp (c * (s - a)) * ‖w₁ - w₂‖) := by
              gcongr; exact (w₁ - w₂).norm_coe_le_norm ⟨s, hs_mem⟩
            _ = L * Real.exp (c * (s - a)) * ‖w₁ - w₂‖ := by ring
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG]
        calc ((t : ℝ) - s) ^ (β i - 1) / Real.Gamma (β i) *
              ‖F s (uExt u₁ s) i - F s (uExt u₂ s) i‖
            ≤ ((t : ℝ) - s) ^ (β i - 1) / Real.Gamma (β i) *
                (L * Real.exp (c * (s - a)) * ‖w₁ - w₂‖) :=
              mul_le_mul_of_nonneg_left hF_bound (by positivity)
          _ = L * ‖w₁ - w₂‖ / Real.Gamma (β i) *
                (((t : ℝ) - s) ^ (β i - 1) * Real.exp (c * (s - a))) := by ring
      have hint_bound := integral_sub_rpow_mul_exp_le (hβ i).1 t.2.1 hc_pos
      have hcomb : (L * ‖w₁ - w₂‖ / Real.Gamma (β i)) *
            (Real.exp (c * ((t : ℝ) - a)) * ((1 / c) ^ β i * Real.Gamma (β i))) =
          Real.exp (c * ((t : ℝ) - a)) * ((L / c ^ β i) * ‖w₁ - w₂‖) := by
        rw [Real.div_rpow zero_le_one hc_pos.le, Real.one_rpow]
        field_simp [hG.ne', (Real.rpow_pos_of_pos hc_pos (β i)).ne']
      calc ‖∫ s in Ioo a (t : ℝ),
              (((t : ℝ) - s) ^ (β i - 1) / Real.Gamma (β i)) •
                (F s (uExt u₁ s) i - F s (uExt u₂ s) i)‖
          ≤ (L * ‖w₁ - w₂‖ / Real.Gamma (β i)) *
              ∫ s in Ioo a (t : ℝ), ((t : ℝ) - s) ^ (β i - 1) * Real.exp (c * (s - a)) :=
            hnorm_le
        _ ≤ (L * ‖w₁ - w₂‖ / Real.Gamma (β i)) *
              (Real.exp (c * ((t : ℝ) - a)) * ((1 / c) ^ β i * Real.Gamma (β i))) :=
            mul_le_mul_of_nonneg_left hint_bound (by positivity)
        _ = Real.exp (c * ((t : ℝ) - a)) * ((L / c ^ β i) * ‖w₁ - w₂‖) := hcomb
        _ ≤ Real.exp (c * ((t : ℝ) - a)) * (1 / 2 * ‖w₁ - w₂‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hc_bound i) (norm_nonneg _)) (Real.exp_nonneg _)
    let wStar := hcontr.fixedPoint Tc
    let uStar : C(Icc a b, Fin k → ℝ) := W.symm wStar
    have huStar_fp : T uStar = uStar := by
      have hfp : W (T (W.symm wStar)) = wStar := hcontr.fixedPoint_isFixedPt
      exact W.injective (by simpa [uStar] using hfp)
    constructor
    · refine ⟨uExt uStar, (isMultiOrderCaputoSol_iff_volterra hβ hab hF_cont).mpr
        ⟨(huExt_cont uStar).continuousOn, fun t ht i ↦ ?_⟩⟩
      have hval := congrFun (congrArg (fun f : C(Icc a b, Fin k → ℝ) ↦ f ⟨t, ht⟩) huStar_fp) i
      simpa [uExt, clampIcc_of_mem hab.le ht, T] using hval.symm
    · intro x₁ x₂ hx₁ hx₂ t ht
      obtain ⟨hx₁_cont, hx₁_vol⟩ := (isMultiOrderCaputoSol_iff_volterra hβ hab hF_cont).mp hx₁
      obtain ⟨hx₂_cont, hx₂_vol⟩ := (isMultiOrderCaputoSol_iff_volterra hβ hab hF_cont).mp hx₂
      let u₁ : C(Icc a b, Fin k → ℝ) :=
        ⟨fun s ↦ x₁ s.1, hx₁_cont.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
      let u₂ : C(Icc a b, Fin k → ℝ) :=
        ⟨fun s ↦ x₂ s.1, hx₂_cont.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
      have hu₁_fp : T u₁ = u₁ := by
        ext ⟨s, hs⟩ i
        have hcongr : rlIntegral (β i) a (fun r ↦ F r (uExt u₁ r) i) s =
            rlIntegral (β i) a (fun r ↦ F r (x₁ r) i) s :=
          rlIntegral_congr (fun r hr ↦ by
            dsimp only [uExt, u₁]
            rw [clampIcc_of_mem hab.le ⟨hr.1, hr.2.trans hs.2⟩]
            rfl) hs.1
        dsimp only [T, ContinuousMap.coe_mk, u₁]
        rw [hcongr, ← hx₁_vol s hs i]
      have hu₂_fp : T u₂ = u₂ := by
        ext ⟨s, hs⟩ i
        have hcongr : rlIntegral (β i) a (fun r ↦ F r (uExt u₂ r) i) s =
            rlIntegral (β i) a (fun r ↦ F r (x₂ r) i) s :=
          rlIntegral_congr (fun r hr ↦ by
            dsimp only [uExt, u₂]
            rw [clampIcc_of_mem hab.le ⟨hr.1, hr.2.trans hs.2⟩]
            rfl) hs.1
        dsimp only [T, ContinuousMap.coe_mk, u₂]
        rw [hcongr, ← hx₂_vol s hs i]
      have hw₁ : W u₁ = wStar := hcontr.fixedPoint_unique (by
        change Tc (W u₁) = W u₁
        dsimp only [Tc]
        rw [W.symm_apply_apply, hu₁_fp])
      have hw₂ : W u₂ = wStar := hcontr.fixedPoint_unique (by
        change Tc (W u₂) = W u₂
        dsimp only [Tc]
        rw [W.symm_apply_apply, hu₂_fp])
      have hu_eq : u₁ = u₂ := W.injective (hw₁.trans hw₂.symm)
      exact congrArg (fun f : C(Icc a b, Fin k → ℝ) ↦ f ⟨t, ht⟩) hu_eq

/-- Specialization of `existsUnique_isMultiOrderCaputoSol` to a single-order Caputo fractional
differential system with constant order $\gamma \in (0, 1]$ on `Fin N → ℝ`. -/
theorem existsUnique_singleOrderCaputoSol {N : ℕ} {γ a b : ℝ}
    {F : ℝ → (Fin N → ℝ) → (Fin N → ℝ)} {x₀ : Fin N → ℝ}
    (hab : a < b) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ u v : Fin N → ℝ, ‖F t u - F t v‖ ≤ L * ‖u - v‖) :
    (∃ x : ℝ → Fin N → ℝ, IsMultiOrderCaputoSol (fun _ ↦ γ) a b F x₀ x) ∧
      (∀ x₁ x₂ : ℝ → Fin N → ℝ,
        IsMultiOrderCaputoSol (fun _ ↦ γ) a b F x₀ x₁ →
        IsMultiOrderCaputoSol (fun _ ↦ γ) a b F x₀ x₂ →
        EqOn x₁ x₂ (Icc a b)) :=
  existsUnique_isMultiOrderCaputoSol hab (fun _ ↦ ⟨hγ0, hγ1⟩) hF_cont hF_lip

end ExistenceUniqueness

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Nontrivial coupled multi-order witness for `IsMultiOrderCaputoSol`: on $[0, 1]$ with orders
$(1 / 2, 1)$, initial datum $(1, 2)$, and coupled linear vector field $F(t, u) = (u_1, u_0)$, a
solution exists with nonzero initial components and nonzero Caputo derivatives at $t = 0$. -/
theorem exists_isMultiOrderCaputoSol_witness :
    let β : Fin 2 → ℝ := ![1 / 2, 1]
    let F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u ↦ ![u 1, u 0]
    let x₀ : Fin 2 → ℝ := ![1, 2]
    ∃ x : ℝ → Fin 2 → ℝ,
      IsMultiOrderCaputoSol β 0 1 F x₀ x ∧
        x 0 0 = 1 ∧ x 0 1 = 2 ∧
        caputoDerivWithin (β 0) 0 1 (fun s ↦ x s 0) 0 = 2 ∧
        caputoDerivWithin (β 1) 0 1 (fun s ↦ x s 1) 0 = 1 := by
  intro β F x₀
  have hβ : ∀ i : Fin 2, 0 < β i ∧ β i ≤ 1 := by
    intro i; fin_cases i <;> norm_num [β]
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    refine Continuous.continuousOn ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_apply 1).comp continuous_snd
    · exact (continuous_apply 0).comp continuous_snd
  have hF_lip : ∃ L : ℝ,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : Fin 2 → ℝ, ‖F t u - F t v‖ ≤ L * ‖u - v‖ := by
    refine ⟨1, fun _ _ u v ↦ ?_⟩
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    fin_cases i
    · simpa [F] using norm_le_pi_norm (u - v) 1
    · simpa [F] using norm_le_pi_norm (u - v) 0
  obtain ⟨⟨x, hx⟩, _⟩ :=
    existsUnique_isMultiOrderCaputoSol (x₀ := x₀) zero_lt_one hβ hF_cont hF_lip
  have hx0 : x 0 = x₀ := hx.2.1
  have hx00 : x 0 0 = 1 := by simp [hx0, x₀]
  have hx01 : x 0 1 = 2 := by simp [hx0, x₀]
  refine ⟨x, hx, hx00, hx01, ?_, ?_⟩
  · rw [hx.2.2 0 ⟨le_rfl, zero_le_one⟩ 0]; simp [F, hx01]
  · rw [hx.2.2 0 ⟨le_rfl, zero_le_one⟩ 1]; simp [F, hx00]

/-- Explicit closed-form witness for `IsMultiOrderCaputoSol` on $[0, 1]$ with orders $(1 / 2, 1)$
and linear-polynomial profile $x(t) = (1 + t, 2 + t)$. -/
theorem exists_isMultiOrderCaputoSol_explicit_witness :
    let β : Fin 2 → ℝ := ![1 / 2, 1]
    let F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun t _ ↦ ![t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2), 1]
    let x₀ : Fin 2 → ℝ := ![1, 2]
    ∃ x : ℝ → Fin 2 → ℝ, IsMultiOrderCaputoSol β 0 1 F x₀ x ∧ x 0 ≠ 0 := by
  intro β F x₀
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![1 + t, 2 + t]
  have hx_diff : ∀ i : Fin 2, IsContCaputoDiffOn (β i) 0 1 (fun t ↦ x t i) := by
    intro i
    fin_cases i
    · have hceil : Nat.ceil (1 / 2 : ℝ) = 1 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      have hcd : ContDiffOn ℝ (Nat.ceil (1 / 2 : ℝ)) (fun t : ℝ ↦ 1 + t) (Icc 0 1) := by
        rw [hceil]; fun_prop
      have h0 : IsContCaputoDiffOn (1 / 2 : ℝ) 0 1 (fun t : ℝ ↦ 1 + t) :=
        (isContCaputoDiffOn_of_contDiffOn_ceil (by norm_num) zero_lt_one hcd).1
      dsimp only [β, x]; exact h0
    · have hcd : ContDiffOn ℝ 1 (fun t : ℝ ↦ 2 + t) (Icc 0 1) := by fun_prop
      have h1 : IsContCaputoDiffOn (1 : ℝ) 0 1 (fun t : ℝ ↦ 2 + t) := by
        rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num]
        exact (isContCaputoDiffOn_natCast_iff (n := 1)).mpr (by simpa using hcd)
      dsimp only [β, x]; exact h1
  have hx_init : x 0 = x₀ := by ext i; fin_cases i <;> simp [x, x₀]
  have hx_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2,
      caputoDerivWithin (β i) 0 1 (fun s ↦ x s i) t = F t (x t) i := by
    intro t ht i
    fin_cases i
    · have hceil : Nat.ceil (1 / 2 : ℝ) = 1 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      have hcd : ContDiffOn ℝ (Nat.ceil (1 / 2 : ℝ)) (fun s : ℝ ↦ 1 + s) (Icc 0 1) := by
        rw [hceil]; fun_prop
      obtain ⟨_, hcap, _⟩ := isContCaputoDiffOn_of_contDiffOn_ceil (by norm_num) zero_lt_one hcd
      have hd : EqOn (iteratedDerivWithin 1 (fun s : ℝ ↦ 1 + s) (Icc 0 1))
          (fun _ ↦ 1) (Icc 0 1) := fun s hs ↦ by
        rw [iteratedDerivWithin_one]
        have h1 : HasDerivWithinAt (fun r : ℝ ↦ 1 + r) 1 (Icc 0 1) s := by
          simpa using
            (hasDerivWithinAt_const s (Icc 0 1) 1).fun_add (hasDerivWithinAt_id s (Icc 0 1))
        exact h1.derivWithin ((uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt hs)
      have hval := hcap t ht
      rw [hceil, Nat.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        rlIntegral_congr (hd.mono (Icc_subset_Icc_right ht.2)) ht.1,
        rlIntegral_const (by norm_num) ht.1 (1 : ℝ), smul_eq_mul, mul_one, sub_zero,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hval
      simpa [β, x, F] using hval
    · have hcd : ContDiffOn ℝ 1 (fun s : ℝ ↦ 2 + s) (Icc 0 1) := by fun_prop
      have hval := caputoDerivWithin_natCast (n := 1) zero_lt_one ht (fun s : ℝ ↦ 2 + s)
        (by simpa using hcd)
      have hd : derivWithin (fun s : ℝ ↦ 2 + s) (Icc 0 1) t = 1 := by
        have h1 : HasDerivWithinAt (fun r : ℝ ↦ 2 + r) 1 (Icc 0 1) t := by
          simpa using
            (hasDerivWithinAt_const t (Icc 0 1) 2).fun_add (hasDerivWithinAt_id t (Icc 0 1))
        exact h1.derivWithin ((uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt ht)
      rw [Nat.cast_one, iteratedDerivWithin_one, hd] at hval
      simpa [β, x, F] using hval
  refine ⟨x, isMultiOrderCaputoSol_iff.mpr ⟨hx_diff, hx_init, hx_eq⟩, ?_⟩
  intro h0
  have h00 : (1 : ℝ) = 0 := by simpa [x] using congrFun h0 0
  norm_num at h00

end Witnesses

end Papers.arxiv_2107_08914
