module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2104_12328.ControlFlow
public import Papers.arxiv_2104_12328.Observability

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Full Information Estimation, Moving Horizon Estimation, and Weak Persistence

Formalizes Sections 3 and 4.1 (through Proposition 4.3 and finite sensitivity) of E. Flayac and
I. Shames, *Non-uniform Observability for Moving Horizon Estimation and stability with respect to
additive perturbation* (`arXiv:2104.12328`, `ex_article.tex`),
building on `Papers.arxiv_2104_12328.ControlFlow` and `Papers.arxiv_2104_12328.Observability`:

1. **Optimization, Full Information Estimation, and Moving Horizon Estimation (Section 3)**:
   global, local, and strict local minimizers (`MHE.IsGlobalMinSol`, `MHE.IsLocalMinSol`,
   `MHE.IsStrictLocalMinSol`), FIE and MHE characterizations, and compiling `C²` counterexamples +
   sharp repairs for Errata 3a and 3b.
2. **Weak and weakly regular persistence and finite sensitivity (Section 4.1)**:
   `MHE.IsWeaklyPersistentAt`, `MHE.IsWeaklyPersistentlyObservable`,
   `MHE.IsWeaklyRegularlyPersistentAt`, `MHE.IsWeaklyRegularlyPersistentOn`,
   `MHE.IsWeaklyRegularlyObservable`, persistence hierarchy lemmas, the unconditional closed-ball
   uniqueness equivalence `MHE.isWeaklyPersistentAt_iff_unique_on_closedBall`, strict local MHE
   optimality `MHE.isStrictLocalMinSol_mhe_of_isWeaklyPersistentAt`, `MHE.HasFiniteSensitivity`,
   `MHE.hasFiniteSensitivity_iff_exists_quadratic_le`, and nontrivial positive/negative witnesses.

## Main declarations

* Optimization, FIE, & MHE: `MHE.IsGlobalMinSol`, `MHE.IsLocalMinSol`, `MHE.IsStrictLocalMinSol`,
  `MHE.isGlobalMinSol_iff_isMinOn_univ`, `MHE.isLocalMinSol_iff_isLocalMin`,
  `MHE.isStrictLocalMinSol_iff_eventually_nhdsNE`, `MHE.IsGlobalMinSol.isLocalMinSol`,
  `MHE.IsStrictLocalMinSol.isLocalMinSol`, `MHE.isGlobalMinSol_cumOutputError`,
  `MHE.isUniversalInputOn_of_unique_globalMinSol`, `MHE.isUniversalInputOn_iff_unique_globalMinSol`,
  `MHE.isUniversalInputOn_iff_unique_globalMinSol_of_continuousOn`,
  `MHE.global_solution_universal_input_zero_counterexample`,
  `MHE.global_solution_universal_input_right_jump_counterexample`,
  `MHE.IsPersistentInput.exists_unique_globalMinSol_mhe`,
  `MHE.isPersistentInput_iff_uniform_cumOutputError_sep`,
  `MHE.global_solution_pers_input_counterexample`.
* Weak persistence & finite sensitivity: `MHE.IsWeaklyPersistentAt`,
  `MHE.IsWeaklyPersistentlyObservable`, `MHE.IsWeaklyRegularlyPersistentAt`,
  `MHE.IsWeaklyRegularlyPersistentOn`, `MHE.IsWeaklyRegularlyObservable`,
  `MHE.IsPersistentInput.isWeaklyPersistentAt`,
  `MHE.IsRegularlyPersistentInput.isWeaklyRegularlyPersistentAt`,
  `MHE.IsRegularlyPersistentInput.isWeaklyRegularlyPersistentOn`,
  `MHE.IsWeaklyRegularlyPersistentOn.isWeaklyRegularlyPersistentAt`,
  `MHE.IsWeaklyRegularlyPersistentAt.isWeaklyPersistentAt`,
  `MHE.IsWeaklyRegularlyObservable.isWeaklyPersistentlyObservable`,
  `MHE.isWeaklyPersistentAt_iff_unique_on_closedBall`,
  `MHE.isStrictLocalMinSol_mhe_of_isWeaklyPersistentAt`, `MHE.HasFiniteSensitivity`,
  `MHE.hasFiniteSensitivity_iff_exists_quadratic_le`,
  `MHE.IsWeaklyPersistentWithFiniteSensitivityAt`,
  `MHE.IsWeaklyPersistentWithFiniteSensitivityAt.isWeaklyPersistentAt`,
  `MHE.observability_persistence_witnesses`.

## Source correspondence

- `ex_article.tex`:
  - Section 3 (`\label{sec:obs_opti}`, `\label{pb:gen_opt}`, `\label{lem:cost_MHE_state}`,
    `\label{pb:batch_gen_state}`, `\label{prop:global_solution_universal_input}`,
    `\label{pb:receding_horizon_gen_state}`, `\label{prop:global_solution_pers_input}`).
  - Section 4.1 (`\label{sec:weak_per}`, `\label{def:weakly_persistent_input}`,
    `\label{def:weakly_regularly_persistent_input}`, `\label{prop:local_solution_weak_per_input}`,
    `\label{def:finite_sens}`).

## Formalization notes

3. **Proposition 3.3 (`\label{prop:global_solution_universal_input}`, line 408)**: at `t = 0`,
universal inputs on
   `[0, 0]` exist when `h` is state-injective, yet `cumOutputError` vanishes identically so global
   FIE minimizers are non-unique (`MHE.global_solution_universal_input_zero_counterexample`); for
   `0 < t`, a right-continuous step input jumping at `s = t` can distinguish all states only at the
   null-measure endpoint `t` while `cumOutputError` still vanishes identically
   (`MHE.global_solution_universal_input_right_jump_counterexample`; repaired for `0 < t` with
   left-continuity at `t` in `MHE.isUniversalInputOn_iff_unique_globalMinSol`).
4. **`\label{prop:global_solution_pers_input}` (line 430)**: unique global MHE minimizers at all
   reference states do not imply persistence when output differences saturate at infinity
   (`MHE.global_solution_pers_input_counterexample` using `arctan`; repaired under uniform
   off-diagonal separation in `MHE.isPersistentInput_iff_uniform_cumOutputError_sep`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2104_12328.MHE

/-! ## 1. Optimization, Full Information Estimation, and Moving Horizon Estimation -/

section Optimization

variable {n_x n_u n_y : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}

/-- Unconstrained global minimizer `ξStar` of `F : ℝ^{n_x} → ℝ`. -/
def IsGlobalMinSol (F : EuclideanSpace ℝ (Fin n_x) → ℝ)
    (ξStar : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∀ ξ, F ξStar ≤ F ξ

theorem isGlobalMinSol_def (F : EuclideanSpace ℝ (Fin n_x) → ℝ)
    (ξStar : EuclideanSpace ℝ (Fin n_x)) :
    IsGlobalMinSol F ξStar = (∀ ξ, F ξStar ≤ F ξ) := rfl

@[simp, grind =] theorem isGlobalMinSol_iff {F : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {ξStar : EuclideanSpace ℝ (Fin n_x)} :
    IsGlobalMinSol F ξStar ↔ ∀ ξ, F ξStar ≤ F ξ := Iff.rfl

/-- Bridge between `IsGlobalMinSol` and Mathlib's `IsMinOn F univ`. -/
theorem isGlobalMinSol_iff_isMinOn_univ {F : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {ξStar : EuclideanSpace ℝ (Fin n_x)} :
    IsGlobalMinSol F ξStar ↔ IsMinOn F univ ξStar :=
  ⟨fun h ξ _ ↦ h ξ, fun h ξ ↦ h (mem_univ ξ)⟩

/-- Unconstrained local minimizer `ξStar` of `F : ℝ^{n_x} → ℝ`. -/
def IsLocalMinSol (F : EuclideanSpace ℝ (Fin n_x) → ℝ)
    (ξStar : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ V ∈ 𝓝 ξStar, ∀ ξ ∈ V, F ξStar ≤ F ξ

theorem isLocalMinSol_def (F : EuclideanSpace ℝ (Fin n_x) → ℝ)
    (ξStar : EuclideanSpace ℝ (Fin n_x)) :
    IsLocalMinSol F ξStar = (∃ V ∈ 𝓝 ξStar, ∀ ξ ∈ V, F ξStar ≤ F ξ) := rfl

@[simp, grind =] theorem isLocalMinSol_iff {F : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {ξStar : EuclideanSpace ℝ (Fin n_x)} :
    IsLocalMinSol F ξStar ↔ ∃ V ∈ 𝓝 ξStar, ∀ ξ ∈ V, F ξStar ≤ F ξ := Iff.rfl

/-- Bridge between `IsLocalMinSol` and Mathlib's `IsLocalMin`. -/
theorem isLocalMinSol_iff_isLocalMin {F : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {ξStar : EuclideanSpace ℝ (Fin n_x)} :
    IsLocalMinSol F ξStar ↔ IsLocalMin F ξStar :=
  Filter.eventually_iff_exists_mem.symm

/-- Every global minimizer is a local minimizer. -/
theorem IsGlobalMinSol.isLocalMinSol {F : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {ξStar : EuclideanSpace ℝ (Fin n_x)} (h : IsGlobalMinSol F ξStar) :
    IsLocalMinSol F ξStar :=
  ⟨univ, univ_mem, fun ξ _ ↦ h ξ⟩

/-- Strict unconstrained local minimizer `ξStar` of `F : ℝ^{n_x} → ℝ`. -/
def IsStrictLocalMinSol (F : EuclideanSpace ℝ (Fin n_x) → ℝ)
    (ξStar : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ V ∈ 𝓝 ξStar, ∀ ξ ∈ V, ξ ≠ ξStar → F ξStar < F ξ

theorem isStrictLocalMinSol_def (F : EuclideanSpace ℝ (Fin n_x) → ℝ)
    (ξStar : EuclideanSpace ℝ (Fin n_x)) :
    IsStrictLocalMinSol F ξStar = (∃ V ∈ 𝓝 ξStar, ∀ ξ ∈ V, ξ ≠ ξStar → F ξStar < F ξ) := rfl

@[simp, grind =] theorem isStrictLocalMinSol_iff {F : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {ξStar : EuclideanSpace ℝ (Fin n_x)} :
    IsStrictLocalMinSol F ξStar ↔ ∃ V ∈ 𝓝 ξStar, ∀ ξ ∈ V, ξ ≠ ξStar → F ξStar < F ξ := Iff.rfl

/-- Bridge between `IsStrictLocalMinSol` and punctured-neighborhood eventual strict inequality. -/
theorem isStrictLocalMinSol_iff_eventually_nhdsNE {F : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {ξStar : EuclideanSpace ℝ (Fin n_x)} :
    IsStrictLocalMinSol F ξStar ↔ ∀ᶠ ξ in 𝓝[≠] ξStar, F ξStar < F ξ := by
  rw [IsStrictLocalMinSol, eventually_nhdsWithin_iff, Filter.eventually_iff_exists_mem]
  rfl

/-- Every strict local minimizer is a local minimizer. -/
theorem IsStrictLocalMinSol.isLocalMinSol {F : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {ξStar : EuclideanSpace ℝ (Fin n_x)} (h : IsStrictLocalMinSol F ξStar) :
    IsLocalMinSol F ξStar := by
  obtain ⟨V, hV, hlt⟩ := h
  exact ⟨V, hV, fun ξ hξ ↦ if h_eq : ξ = ξStar then h_eq ▸ le_rfl else (hlt ξ hξ h_eq).le⟩

/-- For `t₁ ≤ t₂`, `ξ₁` is always a global minimizer of `ξ₂ ↦ cumOutputError f h u t₁ t₂ ξ₁ ξ₂`
with optimal value `0`. -/
theorem isGlobalMinSol_cumOutputError {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (ξ₁ : EuclideanSpace ℝ (Fin n_x)) :
    IsGlobalMinSol (fun ξ₂ ↦ cumOutputError f h u t₁ t₂ ξ₁ ξ₂) ξ₁ := fun ξ₂ ↦ by
  dsimp only
  rw [cumOutputError_self]
  exact cumOutputError_nonneg ht₁₂ ξ₁ ξ₂

/-! ### Full Information Estimation Uniqueness and Horizon-Zero Degeneracy -/

/-- Reverse direction of FIE uniqueness (`0 ≤ t`): if `x₀` is the unique global FIE minimizer for
every initial state `x₀`, then `u` is a universal input on `[0, t]`. -/
theorem isUniversalInputOn_of_unique_globalMinSol {t : ℝ} (ht : 0 ≤ t)
    (huniq : ∀ x₀ ξ, IsGlobalMinSol (fun ξ' ↦ cumOutputError f h u 0 t x₀ ξ') ξ → ξ = x₀) :
    IsUniversalInputOn f h u t := by
  intro ξ₁ ξ₂ hne
  have hpos : 0 < cumOutputError f h u 0 t ξ₁ ξ₂ := by
    refine lt_of_le_of_ne (cumOutputError_nonneg ht ξ₁ ξ₂) fun heq ↦ hne.symm (huniq ξ₁ ξ₂ ?_)
    intro ξ'
    dsimp only
    rw [← heq]
    exact cumOutputError_nonneg ht ξ₁ ξ'
  exact exists_ne_on_Icc_of_cumOutputError_pos ht hpos

/-- For `0 < t` under left-continuity of `u` at `t`, `u` is universal on `[0, t]` iff for every
`x₀`, `x₀` is the unique global minimizer of the FIE cost on `[0, t]`. -/
theorem isUniversalInputOn_iff_unique_globalMinSol (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {t : ℝ} (ht : 0 < t) (hu_left : ContinuousWithinAt u (Iic t) t) :
    IsUniversalInputOn f h u t ↔
      ∀ x₀, IsGlobalMinSol (fun ξ ↦ cumOutputError f h u 0 t x₀ ξ) x₀ ∧
        ∀ ξ, IsGlobalMinSol (fun ξ' ↦ cumOutputError f h u 0 t x₀ ξ') ξ → ξ = x₀ := by
  constructor
  · intro huniv x₀
    refine ⟨isGlobalMinSol_cumOutputError ht.le x₀, fun ξ hmin ↦ ?_⟩
    by_contra hne
    obtain ⟨s, hs, hneq⟩ := huniv x₀ ξ (Ne.symm hne)
    have hpos : 0 < cumOutputError f h u 0 t x₀ ξ := by
      refine cumOutputError_pos_of_ne_at hf hh hu hflow le_rfl hs hneq ?_
      rcases hs.2.eq_or_lt with rfl | hst
      · exact Or.inr ⟨ht, hu_left⟩
      · rcases hu.2.2 s hs.1 with hR | ⟨hs_pos, hL⟩
        · exact Or.inl ⟨hst, hR⟩
        · exact Or.inr ⟨hs_pos, hL⟩
    have hle : cumOutputError f h u 0 t x₀ ξ ≤ cumOutputError f h u 0 t x₀ x₀ := hmin x₀
    rw [cumOutputError_self] at hle
    linarith
  · intro huniq
    exact isUniversalInputOn_of_unique_globalMinSol ht.le fun x₀ ξ hmin ↦ (huniq x₀).2 ξ hmin

/-- Specialization of `isUniversalInputOn_iff_unique_globalMinSol` when `u` is continuous on
`[0, t]` (`0 < t`). -/
theorem isUniversalInputOn_iff_unique_globalMinSol_of_continuousOn (hf : ContDiff ℝ 1 f)
    (hh : Continuous h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {t : ℝ} (ht : 0 < t) (hu_cont : ContinuousOn u (Icc 0 t)) :
    IsUniversalInputOn f h u t ↔
      ∀ x₀, IsGlobalMinSol (fun ξ ↦ cumOutputError f h u 0 t x₀ ξ) x₀ ∧
        ∀ ξ, IsGlobalMinSol (fun ξ' ↦ cumOutputError f h u 0 t x₀ ξ') ξ → ξ = x₀ :=
  isUniversalInputOn_iff_unique_globalMinSol hf hh hu hflow ht <|
    (hu_cont t ⟨ht.le, le_rfl⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, ht, fun _ hτ ↦ ⟨hτ.1.le, hτ.2⟩⟩

/-- Counterexample at horizon `t = 0`: on `n_x = n_u = n_y = 1`, `f = 0`, `h(x, u) = x`, `u = 0`
is universal on `[0, 0]`, yet `0` is not the unique global FIE minimizer at `t = 0`. -/
theorem global_solution_universal_input_zero_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧ IsPiecewiseContinuousInput u univ ∧
      HasGlobalSystemFlow f univ ∧ IsUniversalInputOn f h u 0 ∧
      ¬ (∀ x₀, IsGlobalMinSol (fun ξ ↦ cumOutputError f h u 0 0 x₀ ξ) x₀ ∧
          ∀ ξ, IsGlobalMinSol (fun ξ' ↦ cumOutputError f h u 0 0 x₀ ξ') ξ → ξ = x₀) := by
  let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
  let h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    Prod.fst
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := 0
  refine ⟨f, h, u, contDiff_const, contDiff_fst, isPiecewiseContinuousInput_const (mem_univ _),
    fun _ _ _ _ _ _ ξ ↦ ⟨fun _ ↦ ξ, continuousOn_const, fun _ _ ↦ by simp [f]⟩, ?_, ?_⟩
  · intro ξ₁ ξ₂ hne
    exact ⟨0, ⟨le_rfl, le_rfl⟩, by simpa [h] using hne⟩
  · intro hall
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hmin : IsGlobalMinSol (fun ξ' ↦ cumOutputError f h u 0 0 0 ξ') e₀ := fun ξ' ↦ by
      simp [cumOutputError_def]
    have heq := (hall 0).2 e₀ hmin
    have h1 : e₀ 0 = 0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    simp [e₀] at h1

/-- Counterexample at positive horizon `t = 1` without left-continuity of `u` at `t`: on
`n_x = n_u = n_y = 1`, `f = 0`, `h(x, u) = (u 0) • x`, and right-continuous step input `u(s) = 0`
for `s < 1`, `u(s) = e₀` for `1 ≤ s`, `u` is piecewise continuous and universal on `[0, 1]`, yet
`0` is not the unique global FIE minimizer on `[0, 1]`. -/
theorem global_solution_universal_input_right_jump_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      0 < t ∧ ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧ IsPiecewiseContinuousInput u univ ∧
      HasGlobalSystemFlow f univ ∧ IsUniversalInputOn f h u t ∧
      ¬ (∀ x₀, IsGlobalMinSol (fun ξ ↦ cumOutputError f h u 0 t x₀ ξ) x₀ ∧
          ∀ ξ, IsGlobalMinSol (fun ξ' ↦ cumOutputError f h u 0 t x₀ ξ') ξ → ξ = x₀) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
  let h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ (p.2 0) • p.1
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ if s < 1 then 0 else e₀
  have hf : ContDiff ℝ 2 f := contDiff_const
  have hh : ContDiff ℝ 2 h :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd).smul contDiff_fst
  have hu : IsPiecewiseContinuousInput u univ := by
    refine isPiecewiseContinuousInput_iff.mpr ⟨fun _ _ ↦ mem_univ _, fun T hT ↦ ?_,
      fun s _ ↦ Or.inl ?_⟩
    · rcases le_or_gt T 1 with hT1 | hT1
      · refine ⟨1, ![0, T], fun _ ↦ 0, ?_, rfl, rfl, fun i ↦ ?_⟩
        · rw [Fin.strictMono_iff_lt_succ]
          intro i
          rw [Subsingleton.elim i 0]
          exact hT
        · rw [Subsingleton.elim i 0]
          exact ⟨continuousOn_const, fun s hs ↦ ite_eq_left (hs.2.trans_le hT1)⟩
      · refine ⟨2, ![0, 1, T], ![0, fun _ ↦ e₀], ?_, rfl, rfl, fun i ↦ ?_⟩
        · rw [Fin.strictMono_iff_lt_succ]
          intro i
          refine Fin.cases one_pos (fun j ↦ ?_) i
          rw [Subsingleton.elim j 0]
          exact hT1
        · refine Fin.cases ⟨continuousOn_const, fun s hs ↦ ite_eq_left hs.2⟩ (fun j ↦ ?_) i
          rw [Subsingleton.elim j 0]
          exact ⟨continuousOn_const, fun s hs ↦ ite_eq_right (not_lt_of_ge hs.1.le)⟩
    · rcases lt_or_ge s 1 with hs1 | hs1
      · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (ite_eq_left hs1)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs1)] with _ hτ
        exact ite_eq_left hτ
      · exact continuousWithinAt_const.congr
          (fun _ (hτ : s ≤ _) ↦ ite_eq_right (not_lt_of_ge (hs1.trans hτ)))
          (ite_eq_right (not_lt_of_ge hs1))
  have hsol : ∀ (v : ℝ → EuclideanSpace ℝ (Fin 1)) (s₁ s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 1)),
      IsControlSol f v s₁ s₂ ξ (fun _ ↦ ξ) :=
    fun _ _ _ ξ ↦ isControlSol_iff.mpr ⟨continuousOn_const, fun _ _ ↦ by simp [f]⟩
  have hsys : HasGlobalSystemFlow f univ :=
    hasGlobalSystemFlow_iff.mpr fun v _ ↦
      hasGlobalControlFlow_iff.mpr fun _ _ _ _ ξ ↦ ⟨fun _ ↦ ξ, hsol v _ _ ξ⟩
  refine ⟨f, h, u, 1, one_pos, hf, hh, hu, hsys, isUniversalInputOn_iff.mpr fun ξ₁ ξ₂ hne ↦ ?_,
    fun hall ↦ ?_⟩
  · have hc1 : ∀ ξ, controlFlow f u 1 0 ξ = ξ := fun ξ ↦
      controlFlow_eq_of_isControlSol (hf.of_le one_le_two) hu le_rfl (hsol u 0 1 ξ) 1
        ⟨zero_le_one, le_rfl⟩
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [hc1 ξ₁, hc1 ξ₂]
    simpa [h, u, e₀] using hne
  · have hcum0 : ∀ ξ', cumOutputError f h u 0 1 0 ξ' = 0 := fun ξ' ↦ by
      rw [cumOutputError_def, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [h, u, hs.2]
    have hmin : IsGlobalMinSol (fun ξ' ↦ cumOutputError f h u 0 1 0 ξ') e₀ :=
      isGlobalMinSol_iff.mpr fun ξ' ↦ by rw [hcum0 e₀, hcum0 ξ']
    have heq := (hall 0).2 e₀ hmin
    have h1 : e₀ 0 = 0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    simp [e₀] at h1

/-! ### Persistence, Unique Global MHE Solutions, and Off-Diagonal Separation -/

/-- Forward MHE uniqueness from persistence: if `u` is persistent, then there exists `T > 0` such
that for every `t ≥ T` and initial state `x₀`, `refTraj f u x₀ (t - T)` is the unique global
minimizer of the MHE objective on `[t - T, t]`. -/
theorem IsPersistentInput.exists_unique_globalMinSol_mhe (hpers : IsPersistentInput f h u) :
    ∃ T > 0, ∀ t ≥ T, ∀ x₀,
      IsGlobalMinSol (fun ξ ↦ cumOutputError f h u (t - T) t (refTraj f u x₀ (t - T)) ξ)
        (refTraj f u x₀ (t - T)) ∧
      ∀ ξ, IsGlobalMinSol (fun ξ' ↦ cumOutputError f h u (t - T) t (refTraj f u x₀ (t - T)) ξ')
        ξ → ξ = refTraj f u x₀ (t - T) := by
  obtain ⟨T, hT, hκ⟩ := hpers
  refine ⟨T, hT, fun t ht x₀ ↦ ⟨isGlobalMinSol_cumOutputError (by linarith) _, fun ξ hmin ↦ ?_⟩⟩
  obtain ⟨κ, hclass, hbound⟩ := hκ t ht
  by_contra hne
  have hpos : 0 < κ ‖refTraj f u x₀ (t - T) - ξ‖ :=
    hclass.pos (norm_sub_pos_iff.mpr (Ne.symm hne))
  have hle1 := hbound (refTraj f u x₀ (t - T)) ξ
  have hle2 : cumOutputError f h u (t - T) t (refTraj f u x₀ (t - T)) ξ ≤
      cumOutputError f h u (t - T) t (refTraj f u x₀ (t - T)) (refTraj f u x₀ (t - T)) :=
    hmin (refTraj f u x₀ (t - T))
  rw [cumOutputError_self] at hle2
  linarith

/-- Uniform off-diagonal separation characterization of persistence: `u` is a persistent input iff
there exists `T > 0` such that at every `t ≥ T`, `cumOutputError f h u (t - T) t` admits a uniform
positive lower bound on `{‖ξ₁ - ξ₂‖ ≥ r}` for every `r > 0`. -/
theorem isPersistentInput_iff_uniform_cumOutputError_sep :
    IsPersistentInput f h u ↔
      ∃ T > 0, ∀ t ≥ T, ∀ r > 0, ∃ δ > 0, ∀ ξ₁ ξ₂,
        r ≤ ‖ξ₁ - ξ₂‖ → δ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂ := by
  constructor
  · rintro ⟨T, hT, hκ⟩
    refine ⟨T, hT, fun t ht r hr ↦ ?_⟩
    obtain ⟨κ, hclass, hbound⟩ := hκ t ht
    exact ⟨κ r, hclass.pos hr, fun ξ₁ ξ₂ hle ↦
      (hclass.monotoneOn hr.le (norm_nonneg _) hle).trans (hbound ξ₁ ξ₂)⟩
  · rintro ⟨T, hT, hsep⟩
    refine ⟨T, hT, fun t ht ↦ ?_⟩
    obtain ⟨κ, hclass, hle⟩ := exists_isClassK_minorant
      (α := EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x))
      (d := fun p ↦ ‖p.1 - p.2‖) (G := fun p ↦ cumOutputError f h u (t - T) t p.1 p.2)
      (fun _ ↦ norm_nonneg _)
      (fun p hp ↦ by rw [sub_eq_zero.mp (norm_eq_zero.mp hp), cumOutputError_self])
      (fun r hr ↦ by
        obtain ⟨δ, hδ, h⟩ := hsep t ht r hr
        exact ⟨δ, hδ, fun p hp ↦ h p.1 p.2 hp⟩)
    exact ⟨κ, hclass, fun ξ₁ ξ₂ ↦ hle (ξ₁, ξ₂)⟩

/-- Counterexample showing unique global MHE minimizers do not imply persistence when output
differences saturate at infinity: on `n_x = n_u = n_y = 1`, `f = 0`, `h(x, u) = arctan (x 0) • e₀`,
`u = 0` (`C²`) has `refTraj f u x₀ (t - T)` as the unique global MHE minimizer for every `T > 0`,
`t ≥ T`, and `x₀`, yet `u` is not a persistent input. -/
theorem global_solution_pers_input_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧ IsPiecewiseContinuousInput u univ ∧
      HasGlobalSystemFlow f univ ∧
      (∃ T > 0, ∀ t ≥ T, ∀ x₀,
        IsGlobalMinSol (fun ξ ↦ cumOutputError f h u (t - T) t (refTraj f u x₀ (t - T)) ξ)
          (refTraj f u x₀ (t - T)) ∧
        ∀ ξ, IsGlobalMinSol (fun ξ' ↦ cumOutputError f h u (t - T) t (refTraj f u x₀ (t - T)) ξ')
          ξ → ξ = refTraj f u x₀ (t - T)) ∧
      ¬ IsPersistentInput f h u := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
  let h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ Real.arctan (p.1 0) • e₀
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := 0
  have hf : ContDiff ℝ 2 f := contDiff_const
  have hh : ContDiff ℝ 2 h :=
    (Real.contDiff_arctan.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_fst)).smul
      contDiff_const
  have hu : IsPiecewiseContinuousInput u univ := isPiecewiseContinuousInput_const (mem_univ _)
  have hsol : ∀ (v : ℝ → EuclideanSpace ℝ (Fin 1)) (s₁ s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 1)),
      IsControlSol f v s₁ s₂ ξ (fun _ ↦ ξ) :=
    fun _ _ _ ξ ↦ ⟨continuousOn_const, fun _ _ ↦ by simp [f]⟩
  have hsys : HasGlobalSystemFlow f univ := fun v _ s₁ s₂ _ _ ξ ↦ ⟨fun _ ↦ ξ, hsol v s₁ s₂ ξ⟩
  have hcum : ∀ {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 1)),
      cumOutputError f h u t₁ t₂ ξ₁ ξ₂ =
        (t₂ - t₁) * (Real.arctan (ξ₁ 0) - Real.arctan (ξ₂ 0)) ^ 2 := by
    intro t₁ t₂ ht₁ ht₁₂ ξ₁ ξ₂
    have heq₁ := controlFlow_eq_of_isControlSol (hf.of_le one_le_two) hu ht₁ (hsol u t₁ t₂ ξ₁)
    have heq₂ := controlFlow_eq_of_isControlSol (hf.of_le one_le_two) hu ht₁ (hsol u t₁ t₂ ξ₂)
    rw [cumOutputError_def]
    have hcongr : ∫ s in t₁..t₂,
        ‖h (controlFlow f u s t₁ ξ₁, u s) - h (controlFlow f u s t₁ ξ₂, u s)‖ ^ 2 =
        ∫ _ in t₁..t₂, (Real.arctan (ξ₁ 0) - Real.arctan (ξ₂ 0)) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht₁₂] at hs
      rw [heq₁ s hs, heq₂ s hs]
      simp only [h, e₀, ← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, sq_abs]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨f, h, u, hf, hh, hu, hsys, ⟨1, one_pos, fun t ht x₀ ↦ ?_⟩, ?_⟩
  · refine ⟨isGlobalMinSol_cumOutputError (by linarith) _, fun ξ hmin ↦ ?_⟩
    have hle : cumOutputError f h u (t - 1) t (refTraj f u x₀ (t - 1)) ξ ≤
        cumOutputError f h u (t - 1) t (refTraj f u x₀ (t - 1)) (refTraj f u x₀ (t - 1)) :=
      hmin (refTraj f u x₀ (t - 1))
    rw [cumOutputError_self, hcum (by linarith) (by linarith)] at hle
    have hsq0 : (Real.arctan (refTraj f u x₀ (t - 1) 0) - Real.arctan (ξ 0)) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    have heq0 := Real.arctan_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
    ext i; rw [Subsingleton.elim i 0]; exact heq0
  · rintro ⟨T, hT, hκ⟩
    obtain ⟨κ, hclass, hbound⟩ := hκ T le_rfl
    have hκ1 : 0 < κ 1 := hclass.pos one_pos
    have hlim : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1
    have hdiff_lim : Tendsto (fun r : ℝ ↦ T * (Real.arctan (r + 1) - Real.arctan r) ^ 2)
        atTop (𝓝 0) := by
      simpa using (((hlim.comp (tendsto_id.atTop_add tendsto_const_nhds)).sub hlim).pow
        2).const_mul T
    obtain ⟨r, hr⟩ := (hdiff_lim.eventually (gt_mem_nhds hκ1)).exists
    have hle := hbound ((r + 1) • e₀) (r • e₀)
    rw [sub_self, hcum le_rfl hT.le, sub_zero] at hle
    have hnorm1 : ‖(r + 1) • e₀ - r • e₀‖ = 1 := by
      rw [← sub_smul, add_sub_cancel_left, one_smul, PiLp.norm_single, norm_one]
    have hc1 : (((r + 1) • e₀ : EuclideanSpace ℝ (Fin 1)) 0) = r + 1 := by simp [e₀]
    have hc2 : ((r • e₀ : EuclideanSpace ℝ (Fin 1)) 0) = r := by simp [e₀]
    rw [hnorm1, hc1, hc2] at hle
    linarith

end Optimization

/-! ## 2. Weak and Weakly Regular Persistence, Proposition 4.3, and Finite Sensitivity -/

section WeakPersistence

variable {n_x n_u n_y : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}

/-- Weakly persistent input trajectory at initial state `x₀`: existence of `T > 0` such that at
every `t ≥ T`, some radius `R_t > 0` and class-`ODE.IsClassK` function `κ_t` lower-bound
`cumOutputError` on `closedBall (refTraj f u x₀ (t - T)) R_t`. -/
def IsWeaklyPersistentAt
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ T > 0, ∀ t ≥ T, ∃ R > 0, ∃ κ, ODE.IsClassK κ ∧
    ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
    ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
      κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂

theorem isWeaklyPersistentAt_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    IsWeaklyPersistentAt f h u x₀ =
      (∃ T > 0, ∀ t ≥ T, ∃ R > 0, ∃ κ, ODE.IsClassK κ ∧
        ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂) := rfl

@[simp, grind =] theorem isWeaklyPersistentAt_iff {x₀ : EuclideanSpace ℝ (Fin n_x)} :
    IsWeaklyPersistentAt f h u x₀ ↔
      ∃ T > 0, ∀ t ≥ T, ∃ R > 0, ∃ κ, ODE.IsClassK κ ∧
        ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂ := Iff.rfl

/-- Weakly persistently observable system: every initial state `x₀` admits an admissible weakly
persistent input trajectory. -/
def IsWeaklyPersistentlyObservable
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) : Prop :=
  ∀ x₀, ∃ u, IsPiecewiseContinuousInput u U ∧ IsWeaklyPersistentAt f h u x₀

theorem isWeaklyPersistentlyObservable_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) :
    IsWeaklyPersistentlyObservable f h U =
      (∀ x₀, ∃ u, IsPiecewiseContinuousInput u U ∧ IsWeaklyPersistentAt f h u x₀) := rfl

@[simp, grind =] theorem isWeaklyPersistentlyObservable_iff :
    IsWeaklyPersistentlyObservable f h U ↔
      ∀ x₀, ∃ u, IsPiecewiseContinuousInput u U ∧ IsWeaklyPersistentAt f h u x₀ := Iff.rfl

/-- Weakly regularly persistent input trajectory at `x₀`: time-uniform `(T, R, κ)` lower-bounding
`cumOutputError` on `closedBall (refTraj f u x₀ (t - T)) R` across all `t ≥ T`. -/
def IsWeaklyRegularlyPersistentAt
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ T > 0, ∃ R > 0, ∃ κ, ODE.IsClassK κ ∧ ∀ t ≥ T,
    ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
    ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
      κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂

theorem isWeaklyRegularlyPersistentAt_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    IsWeaklyRegularlyPersistentAt f h u x₀ =
      (∃ T > 0, ∃ R > 0, ∃ κ, ODE.IsClassK κ ∧ ∀ t ≥ T,
        ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂) := rfl

@[simp, grind =] theorem isWeaklyRegularlyPersistentAt_iff {x₀ : EuclideanSpace ℝ (Fin n_x)} :
    IsWeaklyRegularlyPersistentAt f h u x₀ ↔
      ∃ T > 0, ∃ R > 0, ∃ κ, ODE.IsClassK κ ∧ ∀ t ≥ T,
        ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂ := Iff.rfl

/-- Weakly regularly persistent input trajectory on a set `X ⊆ ℝ^{n_x}` with parameters `(T, R, κ)`
uniform across all `x₀ ∈ X` and `t ≥ T`. -/
def IsWeaklyRegularlyPersistentOn
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (X : Set (EuclideanSpace ℝ (Fin n_x))) : Prop :=
  ∃ T > 0, ∃ R > 0, ∃ κ, ODE.IsClassK κ ∧ ∀ x₀ ∈ X, ∀ t ≥ T,
    ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
    ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
      κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂

theorem isWeaklyRegularlyPersistentOn_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (X : Set (EuclideanSpace ℝ (Fin n_x))) :
    IsWeaklyRegularlyPersistentOn f h u X =
      (∃ T > 0, ∃ R > 0, ∃ κ, ODE.IsClassK κ ∧ ∀ x₀ ∈ X, ∀ t ≥ T,
        ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂) := rfl

@[simp, grind =] theorem isWeaklyRegularlyPersistentOn_iff
    {X : Set (EuclideanSpace ℝ (Fin n_x))} :
    IsWeaklyRegularlyPersistentOn f h u X ↔
      ∃ T > 0, ∃ R > 0, ∃ κ, ODE.IsClassK κ ∧ ∀ x₀ ∈ X, ∀ t ≥ T,
        ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂ := Iff.rfl

/-- Weakly regularly observable system: every initial state `x₀` admits an admissible weakly
regularly persistent input trajectory. -/
def IsWeaklyRegularlyObservable
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) : Prop :=
  ∀ x₀, ∃ u, IsPiecewiseContinuousInput u U ∧ IsWeaklyRegularlyPersistentAt f h u x₀

theorem isWeaklyRegularlyObservable_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) :
    IsWeaklyRegularlyObservable f h U =
      (∀ x₀, ∃ u, IsPiecewiseContinuousInput u U ∧ IsWeaklyRegularlyPersistentAt f h u x₀) := rfl

@[simp, grind =] theorem isWeaklyRegularlyObservable_iff :
    IsWeaklyRegularlyObservable f h U ↔
      ∀ x₀, ∃ u, IsPiecewiseContinuousInput u U ∧ IsWeaklyRegularlyPersistentAt f h u x₀ := Iff.rfl

/-- Every persistent input trajectory is weakly persistent at any initial state `x₀`. -/
theorem IsPersistentInput.isWeaklyPersistentAt (hpers : IsPersistentInput f h u)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) : IsWeaklyPersistentAt f h u x₀ := by
  obtain ⟨T, hT, hκ⟩ := hpers
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  obtain ⟨κ, hclass, hbound⟩ := hκ t ht
  exact ⟨1, one_pos, κ, hclass, fun ξ₁ _ ξ₂ _ ↦ hbound ξ₁ ξ₂⟩

/-- Every regularly persistent input trajectory is weakly regularly persistent at any `x₀`. -/
theorem IsRegularlyPersistentInput.isWeaklyRegularlyPersistentAt
    (hreg : IsRegularlyPersistentInput f h u) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    IsWeaklyRegularlyPersistentAt f h u x₀ := by
  obtain ⟨T, hT, κ, hclass, hbound⟩ := hreg
  exact ⟨T, hT, 1, one_pos, κ, hclass, fun t ht ξ₁ _ ξ₂ _ ↦ hbound t ht ξ₁ ξ₂⟩

/-- Every regularly persistent input trajectory is weakly regularly persistent on any set `X`. -/
theorem IsRegularlyPersistentInput.isWeaklyRegularlyPersistentOn
    (hreg : IsRegularlyPersistentInput f h u) (X : Set (EuclideanSpace ℝ (Fin n_x))) :
    IsWeaklyRegularlyPersistentOn f h u X := by
  obtain ⟨T, hT, κ, hclass, hbound⟩ := hreg
  exact ⟨T, hT, 1, one_pos, κ, hclass, fun _ _ t ht ξ₁ _ ξ₂ _ ↦ hbound t ht ξ₁ ξ₂⟩

/-- Weak regular persistence on `X` implies weak regular persistence at every `x₀ ∈ X`. -/
theorem IsWeaklyRegularlyPersistentOn.isWeaklyRegularlyPersistentAt
    {X : Set (EuclideanSpace ℝ (Fin n_x))} (hX : IsWeaklyRegularlyPersistentOn f h u X)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} (hx₀ : x₀ ∈ X) :
    IsWeaklyRegularlyPersistentAt f h u x₀ := by
  obtain ⟨T, hT, R, hR, κ, hclass, hbound⟩ := hX
  exact ⟨T, hT, R, hR, κ, hclass, hbound x₀ hx₀⟩

/-- Every weakly regularly persistent input at `x₀` is weakly persistent at `x₀`. -/
theorem IsWeaklyRegularlyPersistentAt.isWeaklyPersistentAt {x₀ : EuclideanSpace ℝ (Fin n_x)}
    (hwreg : IsWeaklyRegularlyPersistentAt f h u x₀) :
    IsWeaklyPersistentAt f h u x₀ := by
  obtain ⟨T, hT, R, hR, κ, hclass, hbound⟩ := hwreg
  exact ⟨T, hT, fun t ht ↦ ⟨R, hR, κ, hclass, hbound t ht⟩⟩

/-- Every weakly regularly observable system is weakly persistently observable. -/
theorem IsWeaklyRegularlyObservable.isWeaklyPersistentlyObservable
    (hwreg : IsWeaklyRegularlyObservable f h U) :
    IsWeaklyPersistentlyObservable f h U := fun x₀ ↦ by
  obtain ⟨u, hu, hpers⟩ := hwreg x₀
  exact ⟨u, hu, hpers.isWeaklyPersistentAt⟩

/-- Unconditional closed-ball uniqueness characterization of weak persistence: `u` is weakly
persistent at `x₀` iff there exists `T > 0` such that at every `t ≥ T`, some `R_t > 0` makes every
`ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R_t` the unique global minimizer on that closed ball of
`ξ₂ ↦ cumOutputError f h u (t - T) t ξ₁ ξ₂`. -/
theorem isWeaklyPersistentAt_iff_unique_on_closedBall (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    IsWeaklyPersistentAt f h u x₀ ↔
      ∃ T > 0, ∀ t ≥ T, ∃ R > 0,
        ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
          IsGlobalMinSol (fun ξ₂ ↦ cumOutputError f h u (t - T) t ξ₁ ξ₂) ξ₁ ∧
          ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
            IsGlobalMinSol (fun ξ ↦ cumOutputError f h u (t - T) t ξ₁ ξ) ξ₂ → ξ₂ = ξ₁ := by
  constructor
  · rintro ⟨T, hT, hκ⟩
    refine ⟨T, hT, fun t ht ↦ ?_⟩
    obtain ⟨R, hR, κ, hclass, hbound⟩ := hκ t ht
    refine ⟨R, hR, fun ξ₁ hξ₁ ↦ ⟨isGlobalMinSol_cumOutputError (by linarith) ξ₁,
      fun ξ₂ hξ₂ hmin ↦ ?_⟩⟩
    by_contra hne
    have hpos : 0 < κ ‖ξ₁ - ξ₂‖ := hclass.pos (norm_sub_pos_iff.mpr (Ne.symm hne))
    have hle1 := hbound ξ₁ hξ₁ ξ₂ hξ₂
    have hle2 : cumOutputError f h u (t - T) t ξ₁ ξ₂ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₁ :=
      hmin ξ₁
    rw [cumOutputError_self] at hle2
    linarith
  · rintro ⟨T, hT, huniq⟩
    refine ⟨T, hT, fun t ht ↦ ?_⟩
    obtain ⟨R, hR, hball⟩ := huniq t ht
    let B := closedBall (refTraj f u x₀ (t - T)) R
    have hcont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x) ↦
          cumOutputError f h u (t - T) t p.1 p.2) (B ×ˢ B) :=
      (continuous_cumOutputError hf hh hu hflow (sub_nonneg.mpr ht) (by linarith)).continuousOn
    obtain ⟨κ, hclass, hle⟩ := exists_isClassK_le_on_closedBall_pair hcont
      (fun ξ _ ↦ cumOutputError_self f h u (t - T) t ξ)
      (fun ξ₁ hξ₁ ξ₂ hξ₂ hne ↦ by
        refine lt_of_le_of_ne (cumOutputError_nonneg (by linarith) ξ₁ ξ₂) fun heq ↦
          hne.symm ((hball ξ₁ hξ₁).2 ξ₂ hξ₂ fun ξ ↦ ?_)
        dsimp only
        rw [← heq]
        exact cumOutputError_nonneg (by linarith) ξ₁ ξ)
    exact ⟨R, hR, κ, hclass, hle⟩

/-- Local MHE optimality under weak persistence: at `x₀`, `refTraj f u x₀ (t - T)` is both a
global minimizer and a strict local minimizer of the MHE objective for all `t ≥ T`. -/
theorem isStrictLocalMinSol_mhe_of_isWeaklyPersistentAt {x₀ : EuclideanSpace ℝ (Fin n_x)}
    (hw : IsWeaklyPersistentAt f h u x₀) :
    ∃ T > 0, ∀ t ≥ T,
      IsGlobalMinSol (fun ξ ↦ cumOutputError f h u (t - T) t (refTraj f u x₀ (t - T)) ξ)
        (refTraj f u x₀ (t - T)) ∧
      IsStrictLocalMinSol (fun ξ ↦ cumOutputError f h u (t - T) t (refTraj f u x₀ (t - T)) ξ)
        (refTraj f u x₀ (t - T)) := by
  obtain ⟨T, hT, hκ⟩ := hw
  refine ⟨T, hT, fun t ht ↦ ⟨isGlobalMinSol_cumOutputError (by linarith) _, ?_⟩⟩
  obtain ⟨R, hR, κ, hclass, hbound⟩ := hκ t ht
  let c := refTraj f u x₀ (t - T)
  refine ⟨closedBall c R, closedBall_mem_nhds c hR, fun ξ hξ hne ↦ ?_⟩
  dsimp only
  rw [cumOutputError_self]
  exact (hclass.pos (norm_sub_pos_iff.mpr hne.symm)).trans_le
    (hbound c (mem_closedBall_self hR.le) ξ hξ)

/-! ### Finite Sensitivity and Witnesses -/

/-- Finite sensitivity (`def:finite_sens`): a class-`ODE.IsClassK` function `κ` whose ratio
`κ ‖ξ‖ / ‖ξ‖²` has a strictly positive infimum over `{ξ ∈ ℝ^{n_x} | ξ ≠ 0 ∧ ‖ξ‖ ≤ r}` for some
`r > 0`. -/
def HasFiniteSensitivity (n_x : ℕ) (κ : ℝ → ℝ) : Prop :=
  ODE.IsClassK κ ∧ ∃ r > 0,
    0 < sInf ((fun ξ : EuclideanSpace ℝ (Fin n_x) ↦ κ ‖ξ‖ / ‖ξ‖ ^ 2) ''
      {ξ | ξ ≠ 0 ∧ ‖ξ‖ ≤ r})

theorem hasFiniteSensitivity_def (n_x : ℕ) (κ : ℝ → ℝ) :
    HasFiniteSensitivity n_x κ =
      (ODE.IsClassK κ ∧ ∃ r > 0,
        0 < sInf ((fun ξ : EuclideanSpace ℝ (Fin n_x) ↦ κ ‖ξ‖ / ‖ξ‖ ^ 2) ''
          {ξ | ξ ≠ 0 ∧ ‖ξ‖ ≤ r})) := rfl

@[simp, grind =] theorem hasFiniteSensitivity_iff {κ : ℝ → ℝ} :
    HasFiniteSensitivity n_x κ ↔
      ODE.IsClassK κ ∧ ∃ r > 0,
        0 < sInf ((fun ξ : EuclideanSpace ℝ (Fin n_x) ↦ κ ‖ξ‖ / ‖ξ‖ ^ 2) ''
          {ξ | ξ ≠ 0 ∧ ‖ξ‖ ≤ r}) := Iff.rfl

/-- For `[NeZero n_x]`, `HasFiniteSensitivity n_x κ` holds iff `κ` is in `ODE.IsClassK` and admits
a local quadratic lower bound `c * s² ≤ κ s` on `[0, r]` for some `r > 0` and `c > 0`. -/
theorem hasFiniteSensitivity_iff_exists_quadratic_le [NeZero n_x] {κ : ℝ → ℝ} :
    HasFiniteSensitivity n_x κ ↔
      ODE.IsClassK κ ∧ ∃ r > 0, ∃ c > 0, ∀ s ∈ Icc 0 r, c * s ^ 2 ≤ κ s := by
  constructor
  · rintro ⟨hclass, r, hr, hinf⟩
    let A := (fun ξ : EuclideanSpace ℝ (Fin n_x) ↦ κ ‖ξ‖ / ‖ξ‖ ^ 2) '' {ξ | ξ ≠ 0 ∧ ‖ξ‖ ≤ r}
    have hbdd : BddBelow A := by
      refine ⟨0, ?_⟩
      rintro _ ⟨ξ, _, rfl⟩
      exact div_nonneg (hclass.nonneg (norm_nonneg _)) (sq_nonneg _)
    refine ⟨hclass, r, hr, sInf A, hinf, fun s hs ↦ ?_⟩
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp [hclass.map_zero]
    · let ξ : EuclideanSpace ℝ (Fin n_x) := s • EuclideanSpace.single 0 1
      have hnorm : ‖ξ‖ = s := by
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hs_pos.le]
      have hnz : ξ ≠ 0 := by rw [← norm_pos_iff, hnorm]; exact hs_pos
      have hmem : κ s / s ^ 2 ∈ A := ⟨ξ, ⟨hnz, hnorm ▸ hs.2⟩, by dsimp only; rw [hnorm]⟩
      exact (le_div_iff₀ (sq_pos_of_pos hs_pos)).mp (csInf_le hbdd hmem)
  · rintro ⟨hclass, r, hr, c, hc, hquad⟩
    let ξ₀ : EuclideanSpace ℝ (Fin n_x) := r • EuclideanSpace.single 0 1
    have hnorm₀ : ‖ξ₀‖ = r := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hr.le]
    have hne : ((fun ξ : EuclideanSpace ℝ (Fin n_x) ↦ κ ‖ξ‖ / ‖ξ‖ ^ 2) ''
        {ξ | ξ ≠ 0 ∧ ‖ξ‖ ≤ r}).Nonempty :=
      ⟨κ ‖ξ₀‖ / ‖ξ₀‖ ^ 2, ξ₀, ⟨by rw [← norm_pos_iff, hnorm₀]; exact hr, hnorm₀.le⟩, rfl⟩
    refine ⟨hclass, r, hr, hc.trans_le (le_csInf hne ?_)⟩
    rintro _ ⟨ξ, ⟨hξ_nz, hξ_le⟩, rfl⟩
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hξ_nz))).mpr
      (hquad ‖ξ‖ ⟨norm_nonneg _, hξ_le⟩)

/-- Weak persistence at `x₀` with all associated class-`ODE.IsClassK` functions having finite
sensitivity (`prop:hessian_pos_definite_weak_per`, converse hypothesis). -/
def IsWeaklyPersistentWithFiniteSensitivityAt
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ T > 0, ∀ t ≥ T, ∃ R > 0, ∃ κ, HasFiniteSensitivity n_x κ ∧
    ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
    ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
      κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂

theorem isWeaklyPersistentWithFiniteSensitivityAt_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀ =
      (∃ T > 0, ∀ t ≥ T, ∃ R > 0, ∃ κ, HasFiniteSensitivity n_x κ ∧
        ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂) := rfl

@[simp, grind =] theorem isWeaklyPersistentWithFiniteSensitivityAt_iff
    {x₀ : EuclideanSpace ℝ (Fin n_x)} :
    IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀ ↔
      ∃ T > 0, ∀ t ≥ T, ∃ R > 0, ∃ κ, HasFiniteSensitivity n_x κ ∧
        ∀ ξ₁ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ∀ ξ₂ ∈ closedBall (refTraj f u x₀ (t - T)) R,
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂ := Iff.rfl

/-- Weak persistence with finite sensitivity implies weak persistence. -/
theorem IsWeaklyPersistentWithFiniteSensitivityAt.isWeaklyPersistentAt
    {x₀ : EuclideanSpace ℝ (Fin n_x)} (hfs : IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀) :
    IsWeaklyPersistentAt f h u x₀ := by
  obtain ⟨T, hT, hκ⟩ := hfs
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  obtain ⟨R, hR, κ, hsens, hbound⟩ := hκ t ht
  exact ⟨R, hR, κ, hsens.1, hbound⟩

/-- Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) for
`HasFiniteSensitivity`, `IsRegularlyPersistentInput`, `IsWeaklyRegularlyObservable`, and
`IsUniformlyObservable`. -/
theorem observability_persistence_witnesses (d : ℕ) [NeZero d] :
    (HasFiniteSensitivity d (fun r ↦ r ^ 2) ∧
      (ODE.IsClassK (fun r ↦ r ^ 3) ∧ ¬ HasFiniteSensitivity d (fun r ↦ r ^ 3))) ∧
    (∃ (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
       (h₁ h₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
       (u : ℝ → EuclideanSpace ℝ (Fin d)),
       ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h₁ ∧ ContDiff ℝ ∞ h₂ ∧
       IsPiecewiseContinuousInput u univ ∧ HasGlobalSystemFlow f univ ∧
       IsRegularlyPersistentInput f h₁ u ∧ IsWeaklyRegularlyObservable f h₁ univ ∧
       IsUniformlyObservable f h₁ univ ∧ IsLocallyWeaklyObservable f h₁ univ ∧
       ¬ IsObservable f h₂ univ ∧ ¬ IsWeaklyPersistentlyObservable f h₂ univ) := by
  refine ⟨⟨?_, ODE.isClassK_pow (by decide), ?_⟩, ?_⟩
  · rw [hasFiniteSensitivity_iff_exists_quadratic_le]
    exact ⟨ODE.isClassK_pow (by decide), 1, one_pos, 1, one_pos, fun s _ ↦ by linarith⟩
  · rw [hasFiniteSensitivity_iff_exists_quadratic_le]
    rintro ⟨_, r, hr, c, hc, hquad⟩
    let s := min r (c / 2)
    have hs_pos : 0 < s := lt_min hr (half_pos hc)
    have hle := hquad s ⟨hs_pos.le, min_le_left _ _⟩
    have hs_lt : s < c := (min_le_right r (c / 2)).trans_lt (half_lt_self hc)
    nlinarith [sq_pos_of_pos hs_pos]
  · let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := 0
    let h₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      Prod.fst
    let h₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := 0
    let u : ℝ → EuclideanSpace ℝ (Fin d) := 0
    have hsol : ∀ (v : ℝ → EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)),
        IsControlSol f v s₁ s₂ ξ (fun _ ↦ ξ) :=
      fun _ _ _ ξ ↦ ⟨continuousOn_const, fun _ _ ↦ by simp [f]⟩
    have hsys : HasGlobalSystemFlow f univ := fun v _ s₁ s₂ _ _ ξ ↦ ⟨fun _ ↦ ξ, hsol v s₁ s₂ ξ⟩
    have hu : IsPiecewiseContinuousInput u univ := isPiecewiseContinuousInput_const (mem_univ _)
    have hflow_id : ∀ (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv : IsPiecewiseContinuousInput v univ)
        {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ : EuclideanSpace ℝ (Fin d))
        {s : ℝ} (hs : s ∈ Icc s₁ s₂), controlFlow f v s s₁ ξ = ξ :=
      fun v hv {s₁ s₂} hs₁ _ ξ {s} hs ↦
        controlFlow_eq_of_isControlSol contDiff_const hv hs₁ (hsol v s₁ s₂ ξ) s hs
    have hreg : IsRegularlyPersistentInput f h₁ u := by
      refine ⟨1, one_pos, fun r ↦ r ^ 2, ODE.isClassK_pow (by decide), fun t ht ξ₁ ξ₂ ↦ ?_⟩
      rw [cumOutputError_def]
      have hcongr : ∫ s in (t - 1)..t,
          ‖h₁ (controlFlow f u s (t - 1) ξ₁, u s) -
            h₁ (controlFlow f u s (t - 1) ξ₂, u s)‖ ^ 2 =
          ∫ _ in (t - 1)..t, ‖ξ₁ - ξ₂‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith : t - 1 ≤ t)] at hs
        rw [hflow_id u hu (by linarith) (by linarith) ξ₁ hs,
          hflow_id u hu (by linarith) (by linarith) ξ₂ hs]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      simp
    have e₀_ne : (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) ≠ 0 := by
      rw [← norm_pos_iff, PiLp.norm_single, norm_one]; exact one_pos
    refine ⟨f, h₁, h₂, u, contDiff_const, contDiff_fst, contDiff_const, hu, hsys, hreg,
      fun x₀ ↦ ⟨u, hu, hreg.isWeaklyRegularlyPersistentAt x₀⟩,
      fun v _ ↦ ⟨0, le_rfl, fun ξ₁ ξ₂ hne ↦ ⟨0, ⟨le_rfl, le_rfl⟩, by simpa [h₁] using hne⟩⟩,
      fun x₀ ↦ ⟨u, hu, univ, univ_mem, fun W _ _ ξ hξ hne ↦
        ⟨0, le_rfl, by simpa [h₁] using hne.symm, by simpa using hξ⟩⟩,
      fun hobs ↦ ?_, fun hwobs ↦ ?_⟩
    · obtain ⟨_, _, _, _, hneq⟩ := hobs (EuclideanSpace.single 0 1) 0 e₀_ne
      exact hneq rfl
    · obtain ⟨v, _, T, hT, hκ⟩ := hwobs 0
      obtain ⟨R, hR, κ, hclass, hbound⟩ := hκ T le_rfl
      let c := refTraj f v 0 (T - T)
      let ξ := c + (R / 2) • EuclideanSpace.single 0 1
      have hmem : ξ ∈ closedBall c R := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
          norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      have hpos : 0 < κ ‖c - ξ‖ := by
        refine hclass.pos (norm_sub_pos_iff.mpr fun heq ↦ e₀_ne ?_)
        have : (R / 2) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) = 0 := by
          simpa [ξ] using heq.symm
        exact (smul_eq_zero.mp this).resolve_left (by positivity)
      have hle := hbound c (mem_closedBall_self hR.le) ξ hmem
      simp [cumOutputError_def, h₂] at hle
      linarith

end WeakPersistence

end Papers.arxiv_2104_12328.MHE
