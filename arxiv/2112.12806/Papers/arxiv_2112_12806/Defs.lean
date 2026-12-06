module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Foundational Definitions for the Cucker–Smale Model with Finite Propagation Speed

Core definitions, norms, diameter/radius functionals, and solution predicates for the Cucker–Smale
particle system with finite speed of information propagation $\mathfrak{c} > 0$.

## Main declarations

* `IsInfluenceFn`: boundedness ($0 \le \psi \le 1$) and global Lipschitz
  continuity of the influence function $\psi$ on $[0, \infty)$, with API lemmas.
* `nonincreasingRearrangement`: the nonincreasing rearrangement
  $\Psi(u) = \inf_{s \in [0, u]} \psi(s)$ on $[0, \infty)$, preserving `IsInfluenceFn` and
  antitonicity on $[0, \infty)$.
* `stateDelayEq`: the implicit state-dependent delay relation
  $\mathfrak{c}\tau = \lVert z - x(t - \tau) \rVert$.
* `posDiam`, `velDiam`, `velRadius`: finite-agent
  spatial diameter $d_{\mathbf{x}}(t)$, velocity diameter $d_{\mathbf{v}}(t)$, and velocity radius
  $R_v(t)$, with attainment, continuity, Lipschitz, and integral comparison lemmas.
* `InVelSpace`, `IsCompatibleIC`,
  `IsDiscreteSolOn`, `IsDiscreteGlobalSol`,
  `cutoffHorizon`, `IsAsymptoticFlocking`: velocity space
  $\mathbb{V}_{\mathfrak{s}}^T$, integral compatibility of initial positions, local/global
  discrete solution predicates, the initial-data cutoff horizon $S(T)$, and asymptotic flocking.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 1: `\label{eq:tau}` (`stateDelayEq`), `\label{eq:CS1}`–
  `\label{eq:CS2}` and `\label{IC:0}`–`\label{IC:comp}` (`IsCompatibleIC`, `IsDiscreteSolOn`),
  `\label{def:flocking}` and `\label{dXdV}` (`IsAsymptoticFlocking`, `posDiam`, `velDiam`).
* Section 2: `\label{def:Vs}` (`InVelSpace`), `\label{ST}`
  (`cutoffHorizon`).
* Section 3: `\label{def:Rv}` (`velRadius`).
* Section 4: `\label{Psi}` (`nonincreasingRearrangement`).

## Formalization Notes

None in these foundational definitions (errata concerning missing monotonicity in the flocking
theorem, negative-time intervals in delay estimates, and the path-space norm are formalized
in the corresponding downstream modules).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2112_12806

section InfluenceFn

/-- An influence function `ψ : ℝ → ℝ` with Lipschitz constant `Lψ : ℝ` on `[0, ∞)`, satisfying
`0 ≤ ψ r ≤ 1` and `|ψ r₁ - ψ r₂| ≤ Lψ * |r₁ - r₂|` for all `r, r₁, r₂ ≥ 0`. -/
def IsInfluenceFn (ψ : ℝ → ℝ) (Lψ : ℝ) : Prop :=
  (∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r ∧ ψ r ≤ 1) ∧
    ∀ r₁ : ℝ, 0 ≤ r₁ → ∀ r₂ : ℝ, 0 ≤ r₂ → |ψ r₁ - ψ r₂| ≤ Lψ * |r₁ - r₂|

lemma isInfluenceFn_def (ψ : ℝ → ℝ) (Lψ : ℝ) :
    IsInfluenceFn ψ Lψ =
      ((∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r ∧ ψ r ≤ 1) ∧
        ∀ r₁ : ℝ, 0 ≤ r₁ → ∀ r₂ : ℝ, 0 ≤ r₂ → |ψ r₁ - ψ r₂| ≤ Lψ * |r₁ - r₂|) :=
  rfl

@[simp, grind =]
lemma isInfluenceFn_iff (ψ : ℝ → ℝ) (Lψ : ℝ) :
    IsInfluenceFn ψ Lψ ↔
      (∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r ∧ ψ r ≤ 1) ∧
        ∀ r₁ : ℝ, 0 ≤ r₁ → ∀ r₂ : ℝ, 0 ≤ r₂ → |ψ r₁ - ψ r₂| ≤ Lψ * |r₁ - r₂| :=
  Iff.rfl

variable {ψ : ℝ → ℝ} {Lψ Lψ' : ℝ}

lemma IsInfluenceFn.nonneg (hψ : IsInfluenceFn ψ Lψ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ψ r :=
  (hψ.1 r hr).1

lemma IsInfluenceFn.le_one (hψ : IsInfluenceFn ψ Lψ) {r : ℝ} (hr : 0 ≤ r) : ψ r ≤ 1 :=
  (hψ.1 r hr).2

lemma IsInfluenceFn.abs_sub_le (hψ : IsInfluenceFn ψ Lψ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) : |ψ r₁ - ψ r₂| ≤ Lψ * |r₁ - r₂| :=
  hψ.2 r₁ hr₁ r₂ hr₂

lemma IsInfluenceFn.nonneg_lip (hψ : IsInfluenceFn ψ Lψ) : 0 ≤ Lψ := by
  have h := hψ.abs_sub_le zero_le_one le_rfl
  rw [sub_zero, abs_one, mul_one] at h
  exact (abs_nonneg _).trans h

lemma IsInfluenceFn.lipschitzOnWith (hψ : IsInfluenceFn ψ Lψ) :
    LipschitzOnWith Lψ.toNNReal ψ (Ici 0) :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.coe_toNNReal _ hψ.nonneg_lip, Real.dist_eq, Real.dist_eq]
    exact hψ.abs_sub_le hx hy

lemma IsInfluenceFn.continuousOn (hψ : IsInfluenceFn ψ Lψ) : ContinuousOn ψ (Ici 0) :=
  hψ.lipschitzOnWith.continuousOn

lemma IsInfluenceFn.abs_sub_norm_le {E : Type*} [SeminormedAddCommGroup E]
    (hψ : IsInfluenceFn ψ Lψ) (x y : E) : |ψ ‖x‖ - ψ ‖y‖| ≤ Lψ * ‖x - y‖ := by
  refine (hψ.abs_sub_le (norm_nonneg x) (norm_nonneg y)).trans ?_
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hψ.nonneg_lip

lemma IsInfluenceFn.lipschitzWith_comp_norm {E : Type*} [SeminormedAddCommGroup E]
    (hψ : IsInfluenceFn ψ Lψ) :
    LipschitzWith Lψ.toNNReal (fun x : E ↦ ψ ‖x‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ hψ.nonneg_lip, Real.dist_eq, dist_eq_norm]
    exact hψ.abs_sub_norm_le x y

lemma IsInfluenceFn.continuous_comp_norm {E : Type*} [SeminormedAddCommGroup E]
    (hψ : IsInfluenceFn ψ Lψ) : Continuous (fun x : E ↦ ψ ‖x‖) :=
  hψ.lipschitzWith_comp_norm.continuous

lemma IsInfluenceFn.mono_lip (hψ : IsInfluenceFn ψ Lψ) (hL : Lψ ≤ Lψ') :
    IsInfluenceFn ψ Lψ' :=
  ⟨hψ.1, fun _ hr₁ _ hr₂ ↦ (hψ.abs_sub_le hr₁ hr₂).trans
    (mul_le_mul_of_nonneg_right hL (abs_nonneg _))⟩

end InfluenceFn

section Rearrangement

/-- Nonincreasing rearrangement `Ψ(u) = inf_{s ∈ [0, u]} ψ(s)` for `u ≥ 0`. -/
noncomputable def nonincreasingRearrangement (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf (ψ '' Icc 0 u)

lemma nonincreasingRearrangement_def (ψ : ℝ → ℝ) (u : ℝ) :
    nonincreasingRearrangement ψ u = sInf (ψ '' Icc 0 u) :=
  rfl

lemma nonincreasingRearrangement_le_of_mem {ψ : ℝ → ℝ} {Lψ u s : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hs : s ∈ Icc 0 u) :
    nonincreasingRearrangement ψ u ≤ ψ s := by
  rw [nonincreasingRearrangement_def]
  exact csInf_le ⟨0, fun _ ⟨_, hr, hr_eq⟩ ↦ hr_eq ▸ hψ.nonneg hr.1⟩ ⟨s, hs, rfl⟩

lemma nonincreasingRearrangement_le {ψ : ℝ → ℝ} {Lψ u : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hu : 0 ≤ u) :
    nonincreasingRearrangement ψ u ≤ ψ u :=
  nonincreasingRearrangement_le_of_mem hψ ⟨hu, le_rfl⟩

lemma le_nonincreasingRearrangement {ψ : ℝ → ℝ} {u a : ℝ} (hu : 0 ≤ u)
    (h : ∀ s ∈ Icc 0 u, a ≤ ψ s) :
    a ≤ nonincreasingRearrangement ψ u := by
  rw [nonincreasingRearrangement_def]
  exact le_csInf ⟨ψ 0, 0, ⟨le_rfl, hu⟩, rfl⟩ fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ h s hs

lemma exists_eq_nonincreasingRearrangement {ψ : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hcont : ContinuousOn ψ (Icc 0 u)) :
    ∃ s ∈ Icc 0 u, nonincreasingRearrangement ψ u = ψ s := by
  obtain ⟨s, hs, hsmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hu⟩ hcont
  refine ⟨s, hs, ?_⟩
  rw [nonincreasingRearrangement_def]
  exact le_antisymm
    (csInf_le ⟨ψ s, fun _ ⟨r, hr, hr_eq⟩ ↦ hr_eq ▸ hsmin hr⟩ ⟨s, hs, rfl⟩)
    (le_csInf ⟨ψ s, s, hs, rfl⟩ fun _ ⟨r, hr, hr_eq⟩ ↦ hr_eq ▸ hsmin hr)

lemma nonincreasingRearrangement_antitoneOn {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Ici 0)) :
    AntitoneOn (nonincreasingRearrangement ψ) (Ici 0) := by
  intro u hu v hv huv
  have hvcont : ContinuousOn ψ (Icc 0 v) := hcont.mono fun _ hx ↦ hx.1
  obtain ⟨s, _, hseq⟩ := exists_eq_nonincreasingRearrangement hv hvcont
  rw [nonincreasingRearrangement_def, nonincreasingRearrangement_def]
  refine csInf_le_csInf ⟨ψ s, fun _ ⟨r, hr, hr_eq⟩ ↦ hr_eq ▸ ?_⟩
    ⟨ψ 0, 0, ⟨le_rfl, hu⟩, rfl⟩ (Set.image_mono (Icc_subset_Icc_right huv))
  rw [← hseq, nonincreasingRearrangement_def]
  obtain ⟨t, ht, htmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hv⟩ hvcont
  have hmin_eq : sInf (ψ '' Icc 0 v) = ψ t :=
    le_antisymm (csInf_le ⟨ψ t, fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ htmin hw⟩ ⟨t, ht, rfl⟩)
      (le_csInf ⟨ψ t, t, ht, rfl⟩ fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ htmin hw)
  rw [hmin_eq]
  exact htmin hr

lemma IsInfluenceFn.rearrangement {ψ : ℝ → ℝ} {Lψ : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) :
    IsInfluenceFn (nonincreasingRearrangement ψ) Lψ := by
  refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  · refine ⟨le_nonincreasingRearrangement hr (fun s hs ↦ hψ.nonneg hs.1), ?_⟩
    exact (nonincreasingRearrangement_le hψ hr).trans (hψ.le_one hr)
  · wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
    · rw [abs_sub_comm, abs_sub_comm r₁ r₂]
      exact this r₂ hr₂ r₁ hr₁ (le_of_not_ge hle)
    have hanti : nonincreasingRearrangement ψ r₂ ≤ nonincreasingRearrangement ψ r₁ :=
      nonincreasingRearrangement_antitoneOn hψ.continuousOn hr₁ hr₂ hle
    rw [abs_of_nonneg (sub_nonneg.mpr hanti), abs_sub_comm r₁ r₂,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    obtain ⟨s, hs, hseq⟩ :=
      exists_eq_nonincreasingRearrangement hr₂ (hψ.continuousOn.mono fun _ hx ↦ hx.1)
    by_cases hsu : s ≤ r₁
    · have hle1 : nonincreasingRearrangement ψ r₁ ≤ ψ s :=
        nonincreasingRearrangement_le_of_mem hψ ⟨hs.1, hsu⟩
      have hle2 : nonincreasingRearrangement ψ r₁ = nonincreasingRearrangement ψ r₂ :=
        le_antisymm (hle1.trans_eq hseq.symm) hanti
      rw [hle2, sub_self]
      exact mul_nonneg hψ.nonneg_lip (sub_nonneg.mpr hle)
    · have hrs : r₁ ≤ s := le_of_not_ge hsu
      have h1 : nonincreasingRearrangement ψ r₁ ≤ ψ r₁ := nonincreasingRearrangement_le hψ hr₁
      have h2 : ψ r₁ - ψ s ≤ Lψ * (s - r₁) := by
        have hab := hψ.abs_sub_le hr₁ hs.1
        rw [abs_sub_comm r₁ s, abs_of_nonneg (sub_nonneg.mpr hrs)] at hab
        exact (le_abs_self _).trans hab
      calc
        nonincreasingRearrangement ψ r₁ - nonincreasingRearrangement ψ r₂
            ≤ ψ r₁ - ψ s := by linarith [h1, hseq]
        _ ≤ Lψ * (s - r₁) := h2
        _ ≤ Lψ * (r₂ - r₁) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 r₁) hψ.nonneg_lip

end Rearrangement

section DelayEquation

/-- Implicit state-dependent delay relation `c * τ = ‖z - x (t - τ)‖`. -/
def stateDelayEq {d : ℕ} (c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) : Prop :=
  c * τ = ‖z - x (t - τ)‖

lemma stateDelayEq_def {d : ℕ} (c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) :
    stateDelayEq c x z t τ = (c * τ = ‖z - x (t - τ)‖) :=
  rfl

@[simp, grind =]
lemma stateDelayEq_iff {d : ℕ} (c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) :
    stateDelayEq c x z t τ ↔ c * τ = ‖z - x (t - τ)‖ :=
  Iff.rfl

lemma stateDelayEq_self_zero {d : ℕ} (c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    stateDelayEq c x (x t) t 0 := by
  simp [stateDelayEq_iff]

end DelayEquation

section Diameters

/-- Spatial diameter `d_x(t) = max_{i, j} ‖x_i(t) - x_j(t)‖`. -/
noncomputable def posDiam {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ((Finset.univ.sup fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊ : ℝ≥0) : ℝ)

/-- Velocity diameter `d_v(t) = max_{i, j} ‖v_i(t) - v_j(t)‖`. -/
noncomputable def velDiam {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ((Finset.univ.sup fun p : Fin N × Fin N ↦ ‖v p.1 t - v p.2 t‖₊ : ℝ≥0) : ℝ)

/-- Velocity radius `R_v(t) = max_i ‖v_i(t)‖`. -/
noncomputable def velRadius {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin N ↦ ‖v i t‖₊ : ℝ≥0) : ℝ)

lemma posDiam_def {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    posDiam x t = ((Finset.univ.sup fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊ : ℝ≥0) : ℝ) :=
  rfl

lemma velDiam_def {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    velDiam v t = ((Finset.univ.sup fun p : Fin N × Fin N ↦ ‖v p.1 t - v p.2 t‖₊ : ℝ≥0) : ℝ) :=
  rfl

lemma velRadius_def {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    velRadius v t = ((Finset.univ.sup fun i : Fin N ↦ ‖v i t‖₊ : ℝ≥0) : ℝ) :=
  rfl

lemma posDiam_nonneg {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ posDiam x t :=
  NNReal.coe_nonneg _

lemma velDiam_nonneg {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ velDiam v t :=
  NNReal.coe_nonneg _

lemma velRadius_nonneg {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ velRadius v t :=
  NNReal.coe_nonneg _

lemma norm_sub_le_posDiam {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (i j : Fin N) : ‖x i t - x j t‖ ≤ posDiam x t := by
  rw [posDiam_def]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊) (Finset.mem_univ (i, j)))

lemma norm_sub_le_velDiam {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (i j : Fin N) : ‖v i t - v j t‖ ≤ velDiam v t := by
  rw [velDiam_def]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun p : Fin N × Fin N ↦ ‖v p.1 t - v p.2 t‖₊) (Finset.mem_univ (i, j)))

lemma norm_le_velRadius {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (i : Fin N) : ‖v i t‖ ≤ velRadius v t := by
  rw [velRadius_def]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun k : Fin N ↦ ‖v k t‖₊) (Finset.mem_univ i))

lemma posDiam_le_iff {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {t r : ℝ}
    (hr : 0 ≤ r) : posDiam x t ≤ r ↔ ∀ i j : Fin N, ‖x i t - x j t‖ ≤ r := by
  constructor
  · intro h i j
    exact (norm_sub_le_posDiam x t i j).trans h
  · intro h
    rw [posDiam_def]
    have hnn : (Finset.univ.sup fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊) ≤ r.toNNReal :=
      Finset.sup_le fun p _ ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr]
        exact h p.1 p.2
    exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal r hr)

lemma velDiam_le_iff {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {t r : ℝ}
    (hr : 0 ≤ r) : velDiam v t ≤ r ↔ ∀ i j : Fin N, ‖v i t - v j t‖ ≤ r := by
  constructor
  · intro h i j
    exact (norm_sub_le_velDiam v t i j).trans h
  · intro h
    rw [velDiam_def]
    have hnn : (Finset.univ.sup fun p : Fin N × Fin N ↦ ‖v p.1 t - v p.2 t‖₊) ≤ r.toNNReal :=
      Finset.sup_le fun p _ ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr]
        exact h p.1 p.2
    exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal r hr)

lemma velRadius_le_iff {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {t r : ℝ}
    (hr : 0 ≤ r) : velRadius v t ≤ r ↔ ∀ i : Fin N, ‖v i t‖ ≤ r := by
  constructor
  · intro h i
    exact (norm_le_velRadius v t i).trans h
  · intro h
    rw [velRadius_def]
    have hnn : (Finset.univ.sup fun i : Fin N ↦ ‖v i t‖₊) ≤ r.toNNReal :=
      Finset.sup_le fun i _ ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr]
        exact h i
    exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal r hr)

lemma exists_eq_posDiam {N d : ℕ} (hN : 0 < N) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ∃ i j : Fin N, posDiam x t = ‖x i t - x j t‖ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N × Fin N))
    Finset.univ_nonempty (fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊)
  exact ⟨p.1, p.2, by rw [posDiam_def, hp]; rfl⟩

lemma exists_eq_velDiam {N d : ℕ} (hN : 0 < N) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ∃ i j : Fin N, velDiam v t = ‖v i t - v j t‖ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N × Fin N))
    Finset.univ_nonempty (fun p : Fin N × Fin N ↦ ‖v p.1 t - v p.2 t‖₊)
  exact ⟨p.1, p.2, by rw [velDiam_def, hp]; rfl⟩

lemma exists_eq_velRadius {N d : ℕ} (hN : 0 < N) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ∃ i : Fin N, velRadius v t = ‖v i t‖ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N))
    Finset.univ_nonempty (fun i : Fin N ↦ ‖v i t‖₊)
  exact ⟨i, by rw [velRadius_def, hi]; rfl⟩

lemma velDiam_le_two_mul_velRadius {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : velDiam v t ≤ 2 * velRadius v t := by
  rw [velDiam_le_iff v (mul_nonneg zero_le_two (velRadius_nonneg v t))]
  intro i j
  calc
    ‖v i t - v j t‖ ≤ ‖v i t‖ + ‖v j t‖ := norm_sub_le (v i t) (v j t)
    _ ≤ velRadius v t + velRadius v t :=
        add_le_add (norm_le_velRadius v t i) (norm_le_velRadius v t j)
    _ = 2 * velRadius v t := by ring

private lemma abs_diam_sub_le {N d : ℕ} (f : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) :
    |velDiam f t₁ - velDiam f t₂| ≤
      2 * ((Finset.univ.sup fun i : Fin N ↦ ‖f i t₁ - f i t₂‖₊ : ℝ≥0) : ℝ) := by
  let Mnn : ℝ≥0 := Finset.univ.sup fun i : Fin N ↦ ‖f i t₁ - f i t₂‖₊
  set M : ℝ := (Mnn : ℝ)
  have hM : 0 ≤ M := Mnn.coe_nonneg
  have hle (a b : ℝ) (hab : ∀ i : Fin N, ‖f i a - f i b‖ ≤ M) :
      velDiam f a ≤ velDiam f b + 2 * M := by
    rw [velDiam_le_iff f (add_nonneg (velDiam_nonneg f b) (mul_nonneg zero_le_two hM))]
    intro i j
    have htri : ‖f i b - f j b + (f j b - f j a)‖ ≤ ‖f i b - f j b‖ + ‖f j b - f j a‖ :=
      norm_add_le _ _
    calc
      ‖f i a - f j a‖
          = ‖(f i a - f i b) + ((f i b - f j b) + (f j b - f j a))‖ := by
              congr 1; abel
      _ ≤ ‖f i a - f i b‖ + (‖f i b - f j b‖ + ‖f j b - f j a‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl htri)
      _ ≤ M + (velDiam f b + M) := by
          refine add_le_add (hab i) (add_le_add (norm_sub_le_velDiam f b i j) ?_)
          rw [norm_sub_rev]
          exact hab j
      _ = velDiam f b + 2 * M := by ring
  have h12 := hle t₁ t₂ fun i ↦ NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun k : Fin N ↦ ‖f k t₁ - f k t₂‖₊) (Finset.mem_univ i))
  have h21 := hle t₂ t₁ fun i ↦ by
    rw [norm_sub_rev]
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : Fin N ↦ ‖f k t₁ - f k t₂‖₊) (Finset.mem_univ i))
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma posDiam_continuousOn {N d : ℕ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} (hx : ∀ i : Fin N, ContinuousOn (x i) s) :
    ContinuousOn (posDiam x) s := by
  have hfn : ∀ p : Fin N × Fin N, ContinuousOn (fun t ↦ ‖x p.1 t - x p.2 t‖₊) s :=
    fun p ↦ ContinuousOn.nnNorm ((hx p.1).sub (hx p.2))
  have hsup : ContinuousOn (fun t ↦ Finset.univ.sup fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊)
      s := by
    refine Finset.induction_on (Finset.univ : Finset (Fin N × Fin N)) ?_ ?_
    · simpa using continuousOn_const
    · intro p S _ ih
      simpa only [Finset.sup_insert] using ContinuousOn.sup (hfn p) ih
  exact (NNReal.continuous_coe.comp_continuousOn hsup).congr fun t _ ↦ (posDiam_def x t).symm

lemma velDiam_continuousOn {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} (hv : ∀ i : Fin N, ContinuousOn (v i) s) :
    ContinuousOn (velDiam v) s :=
  posDiam_continuousOn hv

lemma velRadius_continuousOn {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} (hv : ∀ i : Fin N, ContinuousOn (v i) s) :
    ContinuousOn (velRadius v) s := by
  have hfn : ∀ i : Fin N, ContinuousOn (fun t ↦ ‖v i t‖₊) s :=
    fun i ↦ ContinuousOn.nnNorm (hv i)
  have hsup : ContinuousOn (fun t ↦ Finset.univ.sup fun i : Fin N ↦ ‖v i t‖₊) s := by
    refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
    · simpa using continuousOn_const
    · intro i S _ ih
      simpa only [Finset.sup_insert] using ContinuousOn.sup (hfn i) ih
  exact (NNReal.continuous_coe.comp_continuousOn hsup).congr fun t _ ↦ (velRadius_def v t).symm

lemma lipschitzOnWith_velDiam {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i : Fin N, LipschitzOnWith M.toNNReal (v i) s) :
    LipschitzOnWith (2 * M.toNNReal) (velDiam v) s := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [Real.dist_eq]
  refine (abs_diam_sub_le v t₁ t₂).trans ?_
  have hsup : ((Finset.univ.sup fun i : Fin N ↦ ‖v i t₁ - v i t₂‖₊ : ℝ≥0) : ℝ) ≤
      M * dist t₁ t₂ := by
    have hnn : (Finset.univ.sup fun i : Fin N ↦ ‖v i t₁ - v i t₂‖₊) ≤
        M.toNNReal * nndist t₁ t₂ :=
      Finset.sup_le fun i _ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nndist, ← dist_eq_norm,
          Real.coe_toNNReal M hM]
        simpa only [Real.coe_toNNReal M hM] using (hv i).dist_le_mul t₁ ht₁ t₂ ht₂
    calc
      ((Finset.univ.sup fun i : Fin N ↦ ‖v i t₁ - v i t₂‖₊ : ℝ≥0) : ℝ)
          ≤ ((M.toNNReal * nndist t₁ t₂ : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hnn
      _ = M * dist t₁ t₂ := by rw [NNReal.coe_mul, Real.coe_toNNReal M hM, coe_nndist]
  push_cast
  rw [Real.coe_toNNReal M hM]
  linarith

lemma posDiam_le_add_integral_velDiam {N d : ℕ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hv_cont : ∀ i : Fin N, ContinuousOn (v i) (Icc 0 T))
    (hderiv : ∀ i : Fin N, ∀ u ∈ Icc 0 T, HasDerivWithinAt (x i) (v i u) (Icc 0 T) u) :
    posDiam x t ≤ posDiam x 0 + ∫ u in (0 : ℝ)..t, velDiam v u := by
  have ht0 : 0 ≤ t := ht.1
  have hint_dv : IntervalIntegrable (velDiam v) volume 0 t :=
    ((velDiam_continuousOn hv_cont).mono (by
      rw [uIcc_of_le ht0]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  rw [posDiam_le_iff x (add_nonneg (posDiam_nonneg x 0)
    (intervalIntegral.integral_nonneg ht0 fun _ _ ↦ velDiam_nonneg v _))]
  intro i j
  have hint_diff : IntervalIntegrable (fun u ↦ v i u - v j u) volume 0 t :=
    (((hv_cont i).sub (hv_cont j)).mono (by
      rw [uIcc_of_le ht0]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hcont_diff : ContinuousOn (fun u ↦ x i u - x j u) (Icc 0 t) := fun u hu ↦
    (((hderiv i u (Icc_subset_Icc_right ht.2 hu)).continuousWithinAt.sub
      (hderiv j u (Icc_subset_Icc_right ht.2 hu)).continuousWithinAt)).mono
      (Icc_subset_Icc_right ht.2)
  have hftc : ∫ u in (0 : ℝ)..t, (v i u - v j u) = (x i t - x j t) - (x i 0 - x j 0) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0 hcont_diff
      (fun u hu ↦ by
        have huT : u ∈ Icc 0 T := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hu)
        have hmem : Icc 0 T ∈ 𝓝 u := Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)
        exact (((hderiv i u huT).sub (hderiv j u huT)).hasDerivAt hmem).hasDerivWithinAt)
      hint_diff
  have hnorm_eq : x i t - x j t = (x i 0 - x j 0) + ∫ u in (0 : ℝ)..t, (v i u - v j u) := by
    rw [hftc]; abel
  calc
    ‖x i t - x j t‖
        ≤ ‖x i 0 - x j 0‖ + ‖∫ u in (0 : ℝ)..t, (v i u - v j u)‖ := by
          rw [hnorm_eq]; exact norm_add_le _ _
    _ ≤ posDiam x 0 + ∫ u in (0 : ℝ)..t, ‖v i u - v j u‖ :=
        add_le_add (norm_sub_le_posDiam x 0 i j)
          (intervalIntegral.norm_integral_le_integral_norm ht0)
    _ ≤ posDiam x 0 + ∫ u in (0 : ℝ)..t, velDiam v u := by
        refine add_le_add_right ?_ _
        exact intervalIntegral.integral_mono_on ht0 hint_diff.norm hint_dv
          fun u _ ↦ norm_sub_le_velDiam v u i j

end Diameters

section VelocitySpace

/-- The bounded continuous velocity trajectory space `V_s^T`. -/
def InVelSpace {N d : ℕ} (s T : ℝ) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin N, ContinuousOn (v i) (Iic T)) ∧ ∀ i : Fin N, ∀ t ≤ T, ‖v i t‖ ≤ s

lemma inVelSpace_def {N d : ℕ} (s T : ℝ) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    InVelSpace s T v =
      ((∀ i : Fin N, ContinuousOn (v i) (Iic T)) ∧ ∀ i : Fin N, ∀ t ≤ T, ‖v i t‖ ≤ s) :=
  rfl

@[simp, grind =]
lemma inVelSpace_iff {N d : ℕ} (s T : ℝ) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    InVelSpace s T v ↔
      (∀ i : Fin N, ContinuousOn (v i) (Iic T)) ∧ ∀ i : Fin N, ∀ t ≤ T, ‖v i t‖ ≤ s :=
  Iff.rfl

variable {N d : ℕ} {s s' T T' : ℝ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}

lemma InVelSpace.continuousOn (hv : InVelSpace s T v) (i : Fin N) :
    ContinuousOn (v i) (Iic T) :=
  hv.1 i

lemma InVelSpace.norm_le (hv : InVelSpace s T v) (i : Fin N) {t : ℝ} (ht : t ≤ T) :
    ‖v i t‖ ≤ s :=
  hv.2 i t ht

lemma InVelSpace.velRadius_le (hv : InVelSpace s T v) (hs : 0 ≤ s) {t : ℝ} (ht : t ≤ T) :
    velRadius v t ≤ s :=
  (velRadius_le_iff v hs).mpr fun i ↦ hv.norm_le i ht

lemma InVelSpace.mono_time (hv : InVelSpace s T v) (hT : T' ≤ T) : InVelSpace s T' v :=
  ⟨fun i ↦ (hv.continuousOn i).mono (Iic_subset_Iic.mpr hT),
    fun i _ ht ↦ hv.norm_le i (ht.trans hT)⟩

lemma InVelSpace.mono_speed (hv : InVelSpace s T v) (hs : s ≤ s') : InVelSpace s' T v :=
  ⟨hv.1, fun i _ ht ↦ (hv.norm_le i ht).trans hs⟩

end VelocitySpace

section Compatibility

/-- Integral compatibility of the initial positions `x₀` with continuous initial velocities `v₀`
on `(-∞, 0]`: `x₀ i t = x₀ i 0 + ∫ u in 0..t, v₀ i u` for all `t ≤ 0`. -/
def IsCompatibleIC {N d : ℕ} (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin N, ContinuousOn (v₀ i) (Iic 0)) ∧
    ∀ i : Fin N, ∀ t ≤ (0 : ℝ), x₀ i t = x₀ i 0 + ∫ u in (0 : ℝ)..t, v₀ i u

lemma isCompatibleIC_def {N d : ℕ} (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsCompatibleIC x₀ v₀ =
      ((∀ i : Fin N, ContinuousOn (v₀ i) (Iic 0)) ∧
        ∀ i : Fin N, ∀ t ≤ (0 : ℝ), x₀ i t = x₀ i 0 + ∫ u in (0 : ℝ)..t, v₀ i u) :=
  rfl

@[simp, grind =]
lemma isCompatibleIC_iff {N d : ℕ} (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsCompatibleIC x₀ v₀ ↔
      (∀ i : Fin N, ContinuousOn (v₀ i) (Iic 0)) ∧
        ∀ i : Fin N, ∀ t ≤ (0 : ℝ), x₀ i t = x₀ i 0 + ∫ u in (0 : ℝ)..t, v₀ i u :=
  Iff.rfl

variable {N d : ℕ} {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}

lemma IsCompatibleIC.continuousOn_vel (hic : IsCompatibleIC x₀ v₀) (i : Fin N) :
    ContinuousOn (v₀ i) (Iic 0) :=
  hic.1 i

lemma IsCompatibleIC.pos_eq (hic : IsCompatibleIC x₀ v₀) (i : Fin N) {t : ℝ} (ht : t ≤ 0) :
    x₀ i t = x₀ i 0 + ∫ u in (0 : ℝ)..t, v₀ i u :=
  hic.2 i t ht

lemma IsCompatibleIC.pos_sub_eq_integral (hic : IsCompatibleIC x₀ v₀) (i : Fin N) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ≤ 0) (ht₂ : t₂ ≤ 0) :
    x₀ i t₂ - x₀ i t₁ = ∫ u in t₁..t₂, v₀ i u := by
  have ht1_int : IntervalIntegrable (v₀ i) volume 0 t₁ :=
    ((hic.continuousOn_vel i).mono (by
      rw [uIcc_of_ge ht₁]; exact Icc_subset_Iic_self)).intervalIntegrable
  have ht2_int : IntervalIntegrable (v₀ i) volume 0 t₂ :=
    ((hic.continuousOn_vel i).mono (by
      rw [uIcc_of_ge ht₂]; exact Icc_subset_Iic_self)).intervalIntegrable
  rw [hic.pos_eq i ht₂, hic.pos_eq i ht₁, add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left ht2_int ht1_int

lemma IsCompatibleIC.norm_pos_sub_le {s : ℝ} (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (i : Fin N) {t₁ t₂ : ℝ} (ht₁ : t₁ ≤ 0) (ht₂ : t₂ ≤ 0) :
    ‖x₀ i t₁ - x₀ i t₂‖ ≤ s * |t₁ - t₂| := by
  rw [hic.pos_sub_eq_integral i ht₂ ht₁]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
  have hu0 : u ≤ 0 := by
    rcases mem_uIoc.mp hu with ⟨_, hu1⟩ | ⟨_, hu2⟩
    · exact hu1.trans ht₁
    · exact hu2.trans ht₂
  exact hv₀.norm_le i hu0

lemma IsCompatibleIC.continuousOn_pos (hic : IsCompatibleIC x₀ v₀) (i : Fin N) :
    ContinuousOn (x₀ i) (Iic 0) := by
  have hcongr : EqOn (x₀ i) (fun t ↦ x₀ i 0 + ∫ u in (0 : ℝ)..t, v₀ i u) (Iic 0) :=
    fun t ht ↦ hic.pos_eq i ht
  refine ContinuousOn.congr ?_ hcongr
  intro t ht
  have ht0 : t - 1 ≤ 0 := by linarith [mem_Iic.mp ht]
  have hint : ContinuousOn (fun y ↦ ∫ u in (0 : ℝ)..y, v₀ i u) (Icc (t - 1) 0) := by
    have hpr : ContinuousOn (fun y ↦ ∫ u in (0 : ℝ)..y, v₀ i u) (uIcc (0 : ℝ) (t - 1)) :=
      intervalIntegral.continuousOn_primitive_interval'
        (((hic.continuousOn_vel i).mono (by
          rw [uIcc_of_ge ht0]; exact Icc_subset_Iic_self)).intervalIntegrable)
        left_mem_uIcc
    rw [uIcc_of_ge ht0] at hpr
    exact hpr
  have hwithin : ContinuousWithinAt (fun y ↦ ∫ u in (0 : ℝ)..y, v₀ i u) (Iic 0) t := by
    rw [ContinuousWithinAt]
    have hmem : Icc (t - 1) 0 ∈ 𝓝[Iic 0] t := by
      rw [mem_nhdsWithin]
      exact ⟨Ioo (t - 1) 1, isOpen_Ioo, ⟨by linarith, by linarith [mem_Iic.mp ht]⟩,
        fun y ⟨hy1, hy2⟩ ↦ ⟨hy1.1.le, hy2⟩⟩
    exact (hint t ⟨by linarith, mem_Iic.mp ht⟩).mono_of_mem_nhdsWithin hmem
  exact continuousWithinAt_const.add hwithin

lemma IsCompatibleIC.hasDerivWithinAt_pos (hic : IsCompatibleIC x₀ v₀) (i : Fin N) {t : ℝ}
    (ht : t ≤ 0) : HasDerivWithinAt (x₀ i) (v₀ i t) (Iic 0) t := by
  have hcongr : EqOn (x₀ i) (fun y ↦ x₀ i 0 + ∫ u in (0 : ℝ)..y, v₀ i u) (Iic 0) :=
    fun y hy ↦ hic.pos_eq i hy
  refine HasDerivWithinAt.congr_of_eventuallyEq ?_ (hcongr.eventuallyEq_of_mem self_mem_nhdsWithin)
    (hcongr ht)
  have hint : IntervalIntegrable (v₀ i) volume 0 t :=
    ((hic.continuousOn_vel i).mono (by
      rw [uIcc_of_ge ht]; exact Icc_subset_Iic_self)).intervalIntegrable
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hmeas : StronglyMeasurableAtFilter (v₀ i) (𝓝[≤] (0 : ℝ)) :=
      (hic.continuousOn_vel i).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Iic 0
    have hder := intervalIntegral.integral_hasDerivWithinAt_right (s := Iic (0 : ℝ)) hint hmeas
      ((hic.continuousOn_vel i) 0 le_rfl)
    exact hder.const_add (x₀ i 0)
  · have hmem : Iic (0 : ℝ) ∈ 𝓝 t := Iic_mem_nhds hlt
    have hcont_at : ContinuousAt (v₀ i) t := (hic.continuousOn_vel i t ht).continuousAt hmem
    have hmeas : StronglyMeasurableAtFilter (v₀ i) (𝓝 t) :=
      ((hic.continuousOn_vel i).mono Iio_subset_Iic_self).stronglyMeasurableAtFilter
        isOpen_Iio t hlt
    have hder := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    exact (hder.const_add (x₀ i 0)).hasDerivWithinAt

end Compatibility

section SolutionPredicates

/-- Local discrete solution on `(-∞, T]` satisfying initial datum `(x₀, v₀)` for `t ≤ 0` and
the delayed Cucker–Smale system on `[0, T]`. -/
def IsDiscreteSolOn {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin N, ∀ t ≤ (0 : ℝ), x i t = x₀ i t ∧ v i t = v₀ i t) ∧
    (∀ i : Fin N, ContinuousOn (x i) (Iic T)) ∧
    (∀ i : Fin N, ContinuousOn (v i) (Iic T)) ∧
    (∀ i : Fin N, ∀ t ∈ Icc 0 T, HasDerivWithinAt (x i) (v i t) (Icc 0 T) t) ∧
    ∃ τ : Fin N → Fin N → ℝ → ℝ,
      (∀ i j : Fin N, ∀ t ∈ Icc 0 T,
        0 ≤ τ i j t ∧ stateDelayEq c (x j) (x i t) t (τ i j t) ∧
          (∀ τ' : ℝ, 0 ≤ τ' → stateDelayEq c (x j) (x i t) t τ' → τ' = τ i j t)) ∧
      ∀ i : Fin N, ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (v i)
          ((1 / ((N : ℝ) - 1)) • ∑ j : Fin N,
            ψ ‖x j (t - τ i j t) - x i t‖ • (v j (t - τ i j t) - v i t))
          (Icc 0 T) t

lemma isDiscreteSolOn_def {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDiscreteSolOn ψ c x₀ v₀ T x v =
      ((∀ i : Fin N, ∀ t ≤ (0 : ℝ), x i t = x₀ i t ∧ v i t = v₀ i t) ∧
        (∀ i : Fin N, ContinuousOn (x i) (Iic T)) ∧
        (∀ i : Fin N, ContinuousOn (v i) (Iic T)) ∧
        (∀ i : Fin N, ∀ t ∈ Icc 0 T, HasDerivWithinAt (x i) (v i t) (Icc 0 T) t) ∧
        ∃ τ : Fin N → Fin N → ℝ → ℝ,
          (∀ i j : Fin N, ∀ t ∈ Icc 0 T,
            0 ≤ τ i j t ∧ stateDelayEq c (x j) (x i t) t (τ i j t) ∧
              (∀ τ' : ℝ, 0 ≤ τ' → stateDelayEq c (x j) (x i t) t τ' → τ' = τ i j t)) ∧
          ∀ i : Fin N, ∀ t ∈ Icc 0 T,
            HasDerivWithinAt (v i)
              ((1 / ((N : ℝ) - 1)) • ∑ j : Fin N,
                ψ ‖x j (t - τ i j t) - x i t‖ • (v j (t - τ i j t) - v i t))
              (Icc 0 T) t) :=
  rfl

/-- Global discrete solution on `ℝ`, solving the delayed Cucker–Smale system on `[0, T]` for every
`T > 0`. -/
def IsDiscreteGlobalSol {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ T : ℝ, 0 < T → IsDiscreteSolOn ψ c x₀ v₀ T x v

lemma isDiscreteGlobalSol_def {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDiscreteGlobalSol ψ c x₀ v₀ x v =
      (∀ T : ℝ, 0 < T → IsDiscreteSolOn ψ c x₀ v₀ T x v) :=
  rfl

@[simp, grind =]
lemma isDiscreteGlobalSol_iff {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDiscreteGlobalSol ψ c x₀ v₀ x v ↔
      ∀ T : ℝ, 0 < T → IsDiscreteSolOn ψ c x₀ v₀ T x v :=
  Iff.rfl

section SolAPI

variable {N d : ℕ} {ψ : ℝ → ℝ} {c T T' : ℝ}
  {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}

lemma IsDiscreteSolOn.pos_eq_ic (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v)
    (i : Fin N) {t : ℝ} (ht : t ≤ 0) : x i t = x₀ i t :=
  (hsol.1 i t ht).1

lemma IsDiscreteSolOn.vel_eq_ic (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v)
    (i : Fin N) {t : ℝ} (ht : t ≤ 0) : v i t = v₀ i t :=
  (hsol.1 i t ht).2

lemma IsDiscreteSolOn.continuousOn_pos (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) (i : Fin N) :
    ContinuousOn (x i) (Iic T) :=
  hsol.2.1 i

lemma IsDiscreteSolOn.continuousOn_vel (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) (i : Fin N) :
    ContinuousOn (v i) (Iic T) :=
  hsol.2.2.1 i

lemma IsDiscreteSolOn.hasDerivWithinAt_pos (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (x i) (v i t) (Icc 0 T) t :=
  hsol.2.2.2.1 i t ht

lemma IsDiscreteSolOn.exists_delay (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) :
    ∃ τ : Fin N → Fin N → ℝ → ℝ,
      (∀ i j : Fin N, ∀ t ∈ Icc 0 T,
        0 ≤ τ i j t ∧ stateDelayEq c (x j) (x i t) t (τ i j t) ∧
          (∀ τ' : ℝ, 0 ≤ τ' → stateDelayEq c (x j) (x i t) t τ' → τ' = τ i j t)) ∧
      ∀ i : Fin N, ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (v i)
          ((1 / ((N : ℝ) - 1)) • ∑ j : Fin N,
            ψ ‖x j (t - τ i j t) - x i t‖ • (v j (t - τ i j t) - v i t))
          (Icc 0 T) t :=
  hsol.2.2.2.2

lemma IsDiscreteSolOn.mono_time (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v)
    (hT : T' ≤ T) : IsDiscreteSolOn ψ c x₀ v₀ T' x v := by
  refine ⟨hsol.1, fun i ↦ (hsol.continuousOn_pos i).mono (Iic_subset_Iic.mpr hT),
    fun i ↦ (hsol.continuousOn_vel i).mono (Iic_subset_Iic.mpr hT),
    fun i t ht ↦ (hsol.hasDerivWithinAt_pos i (Icc_subset_Icc_right hT ht)).mono
      (Icc_subset_Icc_right hT), ?_⟩
  obtain ⟨τ, hτ, hv⟩ := hsol.exists_delay
  exact ⟨τ, fun i j t ht ↦ hτ i j t (Icc_subset_Icc_right hT ht),
    fun i t ht ↦ (hv i t (Icc_subset_Icc_right hT ht)).mono (Icc_subset_Icc_right hT)⟩

lemma IsDiscreteGlobalSol.solOn (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v)
    {T : ℝ} (hT : 0 < T) : IsDiscreteSolOn ψ c x₀ v₀ T x v :=
  hsol T hT

lemma IsDiscreteGlobalSol.pos_eq_ic (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v)
    (i : Fin N) {t : ℝ} (ht : t ≤ 0) : x i t = x₀ i t :=
  (hsol.solOn zero_lt_one).pos_eq_ic i ht

lemma IsDiscreteGlobalSol.vel_eq_ic (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v)
    (i : Fin N) {t : ℝ} (ht : t ≤ 0) : v i t = v₀ i t :=
  (hsol.solOn zero_lt_one).vel_eq_ic i ht

lemma IsDiscreteGlobalSol.continuousOn_pos (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v)
    (i : Fin N) {T : ℝ} : ContinuousOn (x i) (Iic T) :=
  ((hsol.solOn (show (0 : ℝ) < max T 1 by positivity)).continuousOn_pos i).mono
    (Iic_subset_Iic.mpr (le_max_left T 1))

lemma IsDiscreteGlobalSol.continuousOn_vel (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v)
    (i : Fin N) {T : ℝ} : ContinuousOn (v i) (Iic T) :=
  ((hsol.solOn (show (0 : ℝ) < max T 1 by positivity)).continuousOn_vel i).mono
    (Iic_subset_Iic.mpr (le_max_left T 1))

lemma IsDiscreteGlobalSol.hasDerivAt_pos (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v)
    (i : Fin N) {t : ℝ} (ht : 0 < t) : HasDerivAt (x i) (v i t) t :=
  ((hsol.solOn (show 0 < t + 1 by linarith)).hasDerivWithinAt_pos i
    ⟨ht.le, by linarith⟩).hasDerivAt (Icc_mem_nhds ht (by linarith))

end SolAPI

/-- Cutoff horizon `S(T) = (d_x(0) + [c - 3s]⁻ * T) / (c - s)` on which initial velocities are
referenced by trajectories over `[0, T]`. -/
noncomputable def cutoffHorizon (c s dx0 T : ℝ) : ℝ :=
  (dx0 + max (-(c - 3 * s)) 0 * T) / (c - s)

lemma cutoffHorizon_def (c s dx0 T : ℝ) :
    cutoffHorizon c s dx0 T = (dx0 + max (-(c - 3 * s)) 0 * T) / (c - s) :=
  rfl

lemma cutoffHorizon_nonneg {c s dx0 T : ℝ} (hcs : s < c) (hdx : 0 ≤ dx0) (hT : 0 ≤ T) :
    0 ≤ cutoffHorizon c s dx0 T := by
  rw [cutoffHorizon_def]
  exact div_nonneg (add_nonneg hdx (mul_nonneg (le_max_right _ _) hT)) (sub_pos.mpr hcs).le

lemma cutoffHorizon_mono_right {c s dx0 T₁ T₂ : ℝ} (hcs : s < c) (hT : T₁ ≤ T₂) :
    cutoffHorizon c s dx0 T₁ ≤ cutoffHorizon c s dx0 T₂ := by
  rw [cutoffHorizon_def, cutoffHorizon_def]
  exact div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hT (le_max_right _ _)) dx0) (sub_pos.mpr hcs).le

/-- Asymptotic flocking predicate (`def:flocking`): bounded spatial diameter on `[0, ∞)` and
velocity diameter tending to `0` as `t → ∞`. -/
def IsAsymptoticFlocking {N d : ℕ} (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  BddAbove ((posDiam x) '' Ici 0) ∧ Tendsto (velDiam v) atTop (𝓝 0)

lemma isAsymptoticFlocking_def {N d : ℕ} (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAsymptoticFlocking x v =
      (BddAbove ((posDiam x) '' Ici 0) ∧ Tendsto (velDiam v) atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
lemma isAsymptoticFlocking_iff {N d : ℕ} (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAsymptoticFlocking x v ↔
      BddAbove ((posDiam x) '' Ici 0) ∧ Tendsto (velDiam v) atTop (𝓝 0) :=
  Iff.rfl

lemma isAsymptoticFlocking_iff_exists_bound {N d : ℕ}
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAsymptoticFlocking x v ↔
      (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → posDiam x t ≤ M) ∧ Tendsto (velDiam v) atTop (𝓝 0) := by
  rw [isAsymptoticFlocking_iff, bddAbove_def]
  simp only [mem_image, mem_Ici, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end SolutionPredicates

end Papers.arxiv_2112_12806
