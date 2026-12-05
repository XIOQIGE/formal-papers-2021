module

/- Source paper attribution (adapted work):
   Adapted from: Tobias Harz, "On smoothing of plurisubharmonic functions on
   unbounded domains", arXiv:2104.14448, https://arxiv.org/abs/2104.14448
   (DOI: https://doi.org/10.1090/proc/16237). Copyright (c) Tobias Harz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties (Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Core
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain

import Papers.arxiv_2104_14448.Theorem1
import Papers.arxiv_2104_14448.Theorem2

/-!
# Pointwise Non-Approximability of Bounded Plurisubharmonic Functions

This module formalizes Section 4 ("Remark") and the Abstract of Tobias Harz, "On smoothing of
plurisubharmonic functions on unbounded domains" (`arXiv:2104.14448`).

For every `n ≥ 2`:

1. **Bounded locally bounded vs. bounded-above continuous PSH functions**
   (`Papers.arxiv_2104_14448.exists_bounded_locBounded_psh_not_tendsto_continuous`): on the
   Section 2 pseudoconvex domain `Ω ⊆ EuclideanSpace ℂ (Fin n)`, there exists a two-sided
   bounded locally bounded plurisubharmonic function `φ : EuclideanSpace ℂ (Fin n) → EReal` (in
   fact `-7 ≤ φ ≤ -1` on `Ω`, strictly plurisubharmonic on a nonempty open subset `ω ⊆ Ω`) that is
   not the pointwise limit on `Ω` of any sequence of continuous bounded-above plurisubharmonic
   functions `φ_j : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` (nor even of arbitrary bounded-above
   `C⁰` plurisubharmonic functions `φ_j : EuclideanSpace ℂ (Fin n) → ℝ`).
2. **Bounded continuous vs. bounded-above `C¹` PSH functions and joint Abstract theorem**
   (`Papers.arxiv_2104_14448.exists_bounded_continuous_psh_not_tendsto_contDiffOn_one`,
   `Papers.arxiv_2104_14448.exists_bounded_continuous_psh_not_tendsto_bounded_contDiffOn_one`,
   and `Papers.arxiv_2104_14448.abstract_core_separation_and_nonapproximability`): on the
   Section 3 pseudoconvex domain `Ω ⊆ EuclideanSpace ℂ (Fin n)`, we simultaneously have
   `Complex.pshCoreSmooth 0 Ω ⊂ Complex.pshCoreSmooth 1 Ω` and a two-sided bounded continuous
   plurisubharmonic function `φ : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` (`m ≤ φ ≤ 0`, strictly
   plurisubharmonic on `ω ⊆ Ω`) that is not the pointwise limit on `Ω` of any sequence of
   `C¹`-smooth bounded-above (or two-sided bounded) plurisubharmonic functions on `Ω`.

Both arguments derive pointwise non-approximability cleanly from Theorem 1 and Theorem 2: shifting
each `φ_j` by a constant upper bound renders it negative on `Ω`, hence constant on `ω`, so any
pointwise limit on `Ω` is constant on the nonempty open set `ω` and cannot coincide with `φ` (which
is strictly plurisubharmonic on `ω`).

## Main declarations

* `Papers.arxiv_2104_14448.exists_bounded_locBounded_psh_not_tendsto_continuous`: pointwise
  non-approximability of a two-sided bounded locally bounded plurisubharmonic function on `Ω` by
  bounded-above continuous plurisubharmonic functions.
* `Papers.arxiv_2104_14448.exists_bounded_continuous_psh_not_tendsto_contDiffOn_one`: pointwise
  non-approximability of a two-sided bounded continuous plurisubharmonic function on `Ω` by
  bounded-above `C¹` plurisubharmonic functions.
* `Papers.arxiv_2104_14448.exists_bounded_continuous_psh_not_tendsto_bounded_contDiffOn_one`:
  Abstract specialization with two-sided bounded `C¹` plurisubharmonic approximants.
* `Papers.arxiv_2104_14448.abstract_core_separation_and_nonapproximability`: full joint Abstract
  theorem establishing both `Complex.pshCoreSmooth 0 Ω ⊂ Complex.pshCoreSmooth 1 Ω` and
  pointwise non-approximability by two-sided bounded `C¹` plurisubharmonic sequences on a single
  pseudoconvex domain `Ω`.

## Source correspondence

In `main.tex`:

* Section 4 (`\section{Remark}`, lines 432–433):
  `Papers.arxiv_2104_14448.exists_bounded_locBounded_psh_not_tendsto_continuous`,
  `Papers.arxiv_2104_14448.exists_bounded_continuous_psh_not_tendsto_contDiffOn_one`.
* Abstract (lines 182–184):
  `Papers.arxiv_2104_14448.abstract_core_separation_and_nonapproximability`,
  `Papers.arxiv_2104_14448.exists_bounded_continuous_psh_not_tendsto_bounded_contDiffOn_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14448

open Complex Filter Set
open scoped Topology

/-! ### Non-approximability via constancy on a nonempty open subset -/

section NonApproximability

private lemma not_tendsto_of_strictlyPsh_and_const_on_open
    {n : ℕ} {Ω ω₀ : Set (EuclideanSpace ℂ (Fin n))} [Nontrivial (EuclideanSpace ℂ (Fin n))]
    (hω_open : IsOpen ω₀) (hω_ne : ω₀.Nonempty) (hω_sub : ω₀ ⊆ Ω)
    {φ : EuclideanSpace ℂ (Fin n) → EReal}
    (hφ_strict : IsStrictlyPlurisubharmonicOn φ ω₀)
    (hne_bot : ∀ p ∈ ω₀, φ p ≠ ⊥)
    {ψ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ}
    (hconst : ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ ω₀, ψ j p = c) :
    ¬ ∀ p ∈ Ω, Tendsto (fun j ↦ (ψ j p : EReal)) atTop (𝓝 (φ p)) := by
  intro htend
  choose c hc using hconst
  obtain ⟨p₀, hp₀⟩ := hω_ne
  let L : EReal := φ p₀
  have hc_tend : Tendsto (fun j ↦ (c j : EReal)) atTop (𝓝 L) := by
    have h0 := htend p₀ (hω_sub hp₀)
    refine h0.congr fun j ↦ congrArg ((↑) : ℝ → EReal) (hc j p₀ hp₀)
  have hφ_const : ∀ p ∈ ω₀, φ p = L := fun p hp ↦ by
    have hp_tend : Tendsto (fun j ↦ (c j : EReal)) atTop (𝓝 (φ p)) :=
      (htend p (hω_sub hp)).congr fun j ↦ congrArg ((↑) : ℝ → EReal) (hc j p hp)
    exact tendsto_nhds_unique hp_tend hc_tend
  exact not_isStrictlyPlurisubharmonicNear_of_eqOn_const hω_open hφ_const hp₀
    ((hφ_strict.isStrictlyPlurisubharmonicNear_of_ne_bot hω_open hp₀ (hne_bot p₀ hp₀)).mono hω_sub)

private lemma nontrivial_euclideanSpace_sec4 {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (EuclideanSpace ℂ (Fin n)) := by
  refine ⟨⟨0, EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, fun h ↦ ?_⟩⟩
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) (⟨0, by omega⟩ : Fin n) =
      (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℂ)) (⟨0, by omega⟩ : Fin n) :=
    congrArg (fun p : EuclideanSpace ℂ (Fin n) ↦ p (⟨0, by omega⟩ : Fin n)) h
  simp at h0

/-- **Section 4 (first non-approximability statement).** For every `n ≥ 2`, there exist a
connected pseudoconvex open domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` and a bounded plurisubharmonic
function `φ : EuclideanSpace ℂ (Fin n) → EReal` on `Ω` (two-sided bounded between finite real
constants and locally bounded on `Ω`) that is not the pointwise limit on `Ω` of any sequence of
continuous bounded-above plurisubharmonic functions `φ_j : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω`. -/
theorem exists_bounded_locBounded_psh_not_tendsto_continuous {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Set (EuclideanSpace ℂ (Fin n))) (φ : EuclideanSpace ℂ (Fin n) → EReal),
      IsOpen Ω ∧ IsConnected Ω ∧ IsPseudoconvex Ω ∧
      IsPlurisubharmonicOn φ Ω ∧ IsLocallyBoundedOn φ Ω ∧
      (∃ m M : ℝ, ∀ p ∈ Ω, (m : EReal) ≤ φ p ∧ φ p ≤ (M : EReal)) ∧
      ∀ seq : ℕ → EuclideanSpace ℂ (Fin n) → ℝ,
        (∀ j, IsPlurisubharmonicOn (fun p ↦ (seq j p : EReal)) Ω) →
        (∀ j, ContinuousOn (seq j) Ω) →
        (∀ j, ∃ M : ℝ, ∀ p ∈ Ω, seq j p ≤ M) →
        ¬ ∀ p ∈ Ω, Tendsto (fun j ↦ (seq j p : EReal)) atTop (𝓝 (φ p)) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_sec4 hn
  obtain ⟨Ω, ω₀, hΩ_open, hΩ_conn, hΩ_pconv, hω_open, hω_ne, hω_sub,
    ⟨φ, hφ_psh, hφ_lb, hφ_neg, ⟨m, hm⟩, hφ_strict⟩, hpart2, _, _, _, _⟩ :=
    theorem_locboundedC0_bounded hn
  refine ⟨Ω, φ, hΩ_open, hΩ_conn, hΩ_pconv, hφ_psh, hφ_lb,
    ⟨m, 0, fun p hp ↦ ⟨hm p hp, (hφ_neg p hp).le⟩⟩,
    fun seq hpsh hcont hbdd ↦ ?_⟩
  refine not_tendsto_of_strictlyPsh_and_const_on_open hω_open hω_ne hω_sub hφ_strict
    (fun p hp ↦ hφ_lb.ne_bot (hω_sub hp)) (fun j ↦ ?_)
  obtain ⟨M, hM⟩ := hbdd j
  let shift : ℝ := M + 1
  have hpsh_shift : IsPlurisubharmonicOn (fun p ↦ ((seq j p - shift : ℝ) : EReal)) Ω :=
    ((hpsh j).add (isPlurisubharmonicOn_coe_const (-shift) Ω)).congr fun p _ ↦ by
      simp [sub_eq_add_neg, EReal.coe_add]
  have hcont_shift : ContinuousOn (fun p ↦ seq j p - shift) Ω :=
    (hcont j).sub continuousOn_const
  have hneg_shift : ∀ p ∈ Ω, seq j p - shift < 0 := fun p hp ↦ by
    dsimp only [shift]; linarith [hM p hp]
  obtain ⟨c, hc⟩ := hpart2 (fun p ↦ seq j p - shift) hpsh_shift hcont_shift hneg_shift
  exact ⟨c + shift, fun p hp ↦ by linarith [hc p hp]⟩

/-- **Section 4 (second non-approximability statement).** For every `n ≥ 2`, there exist a
connected pseudoconvex open domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` and a bounded continuous
plurisubharmonic function `φ : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` (bounded both above and below
on `Ω`) that is not the pointwise limit on `Ω` of any sequence of `C¹`-smooth bounded-above
plurisubharmonic functions on `Ω`. -/
theorem exists_bounded_continuous_psh_not_tendsto_contDiffOn_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Set (EuclideanSpace ℂ (Fin n))) (φ : EuclideanSpace ℂ (Fin n) → ℝ),
      IsOpen Ω ∧ IsConnected Ω ∧ IsPseudoconvex Ω ∧
      IsPlurisubharmonicOn (fun p ↦ (φ p : EReal)) Ω ∧ ContinuousOn φ Ω ∧
      (∃ m M : ℝ, ∀ p ∈ Ω, m ≤ φ p ∧ φ p ≤ M) ∧
      ∀ seq : ℕ → EuclideanSpace ℂ (Fin n) → ℝ,
        (∀ j, IsPlurisubharmonicOn (fun p ↦ (seq j p : EReal)) Ω) →
        (∀ j, ContDiffOn ℝ 1 (seq j) Ω) →
        (∀ j, ∃ M : ℝ, ∀ p ∈ Ω, seq j p ≤ M) →
        ¬ ∀ p ∈ Ω, Tendsto (fun j ↦ seq j p) atTop (𝓝 (φ p)) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_sec4 hn
  obtain ⟨Ω, ω₀, hΩ_open, hΩ_conn, hΩ_pconv, hω_open, hω_ne, hω_sub,
    ⟨φ, hφ_psh, hφ_cont, hφ_neg, ⟨m, hm⟩, hφ_strict⟩, hpart2, _, _, _, _⟩ :=
    theorem_C0C1_bounded hn
  refine ⟨Ω, φ, hΩ_open, hΩ_conn, hΩ_pconv, hφ_psh, hφ_cont,
    ⟨m, 0, fun p hp ↦ ⟨hm p hp, (hφ_neg p hp).le⟩⟩,
    fun seq hpsh hc1 hbdd htend ↦ ?_⟩
  refine not_tendsto_of_strictlyPsh_and_const_on_open hω_open hω_ne hω_sub hφ_strict
    (fun p _ ↦ EReal.coe_ne_bot _) (fun j ↦ ?_) (fun p hp ↦
      ((EReal.continuous_coe_iff.2 continuous_id).tendsto _).comp (htend p hp))
  obtain ⟨M, hM⟩ := hbdd j
  let shift : ℝ := M + 1
  have hpsh_shift : IsPlurisubharmonicOn (fun p ↦ ((seq j p - shift : ℝ) : EReal)) Ω :=
    ((hpsh j).add (isPlurisubharmonicOn_coe_const (-shift) Ω)).congr fun p _ ↦ by
      simp [sub_eq_add_neg, EReal.coe_add]
  have hc1_shift : ContDiffOn ℝ 1 (fun p ↦ seq j p - shift) Ω :=
    (hc1 j).sub contDiffOn_const
  have hneg_shift : ∀ p ∈ Ω, seq j p - shift < 0 := fun p hp ↦ by
    dsimp only [shift]; linarith [hM p hp]
  obtain ⟨c, hc⟩ := hpart2 (fun p ↦ seq j p - shift) hpsh_shift hc1_shift hneg_shift
  exact ⟨c + shift, fun p hp ↦ eq_add_of_sub_eq (hc p hp)⟩

/-- **Abstract (pointwise non-approximability by bounded `C¹` PSH functions).** For every
`n ≥ 2`, there exist a connected pseudoconvex open domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` and a
bounded continuous plurisubharmonic function `φ : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` that is
not the pointwise limit on `Ω` of any sequence of `C¹`-smooth two-sided bounded plurisubharmonic
functions on `Ω`. -/
theorem exists_bounded_continuous_psh_not_tendsto_bounded_contDiffOn_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Set (EuclideanSpace ℂ (Fin n))) (φ : EuclideanSpace ℂ (Fin n) → ℝ),
      IsOpen Ω ∧ IsConnected Ω ∧ IsPseudoconvex Ω ∧
      IsPlurisubharmonicOn (fun p ↦ (φ p : EReal)) Ω ∧ ContinuousOn φ Ω ∧
      (∃ m M : ℝ, ∀ p ∈ Ω, m ≤ φ p ∧ φ p ≤ M) ∧
      ∀ seq : ℕ → EuclideanSpace ℂ (Fin n) → ℝ,
        (∀ j, IsPlurisubharmonicOn (fun p ↦ (seq j p : EReal)) Ω) →
        (∀ j, ContDiffOn ℝ 1 (seq j) Ω) →
        (∀ j, ∃ m M : ℝ, ∀ p ∈ Ω, m ≤ seq j p ∧ seq j p ≤ M) →
        ¬ ∀ p ∈ Ω, Tendsto (fun j ↦ seq j p) atTop (𝓝 (φ p)) := by
  obtain ⟨Ω, φ, hΩ_open, hΩ_conn, hΩ_pconv, hφ_psh, hφ_cont, hφ_bdd, hno⟩ :=
    exists_bounded_continuous_psh_not_tendsto_contDiffOn_one hn
  refine ⟨Ω, φ, hΩ_open, hΩ_conn, hΩ_pconv, hφ_psh, hφ_cont, hφ_bdd,
    fun seq hpsh hc1 hbdd ↦ hno seq hpsh hc1 (fun j ↦ ?_)⟩
  obtain ⟨_, M, hM⟩ := hbdd j
  exact ⟨M, fun p hp ↦ (hM p hp).2⟩

/-- **Abstract (core separation and pointwise non-approximability on the same domain).**
For every `n ≥ 2`, there exists a connected pseudoconvex open domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)` such that:
1. `pshCoreSmooth 0 Ω ⊂ pshCoreSmooth 1 Ω`
   (in particular `pshCoreSmooth 0 Ω ≠ pshCoreSmooth 1 Ω`);
2. there exists a bounded continuous plurisubharmonic function `φ : EuclideanSpace ℂ (Fin n) → ℝ`
   on `Ω` that is not the pointwise limit on `Ω` of any sequence of `C¹`-smooth two-sided
   bounded plurisubharmonic functions on `Ω`. -/
theorem abstract_core_separation_and_nonapproximability {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Set (EuclideanSpace ℂ (Fin n))) (φ : EuclideanSpace ℂ (Fin n) → ℝ),
      IsOpen Ω ∧ IsConnected Ω ∧ IsPseudoconvex Ω ∧
      pshCoreSmooth 0 Ω ⊂ pshCoreSmooth 1 Ω ∧
      pshCoreSmooth 0 Ω ≠ pshCoreSmooth 1 Ω ∧
      IsPlurisubharmonicOn (fun p ↦ (φ p : EReal)) Ω ∧ ContinuousOn φ Ω ∧
      (∃ m M : ℝ, ∀ p ∈ Ω, m ≤ φ p ∧ φ p ≤ M) ∧
      ∀ seq : ℕ → EuclideanSpace ℂ (Fin n) → ℝ,
        (∀ j, IsPlurisubharmonicOn (fun p ↦ (seq j p : EReal)) Ω) →
        (∀ j, ContDiffOn ℝ 1 (seq j) Ω) →
        (∀ j, ∃ m M : ℝ, ∀ p ∈ Ω, m ≤ seq j p ∧ seq j p ≤ M) →
        ¬ ∀ p ∈ Ω, Tendsto (fun j ↦ seq j p) atTop (𝓝 (φ p)) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_sec4 hn
  obtain ⟨Ω, ω₀, hΩ_open, hΩ_conn, hΩ_pconv, hω_open, hω_ne, hω_sub,
    ⟨φ, hφ_psh, hφ_cont, hφ_neg, ⟨m, hm⟩, hφ_strict⟩, hpart2, _, _, hssub, hne⟩ :=
    theorem_C0C1_bounded hn
  refine ⟨Ω, φ, hΩ_open, hΩ_conn, hΩ_pconv, hssub, hne, hφ_psh, hφ_cont,
    ⟨m, 0, fun p hp ↦ ⟨hm p hp, (hφ_neg p hp).le⟩⟩,
    fun seq hpsh hc1 hbdd htend ↦ ?_⟩
  refine not_tendsto_of_strictlyPsh_and_const_on_open hω_open hω_ne hω_sub hφ_strict
    (fun p _ ↦ EReal.coe_ne_bot _) (fun j ↦ ?_) (fun p hp ↦
      ((EReal.continuous_coe_iff.2 continuous_id).tendsto _).comp (htend p hp))
  obtain ⟨_, M, hM⟩ := hbdd j
  let shift : ℝ := M + 1
  have hpsh_shift : IsPlurisubharmonicOn (fun p ↦ ((seq j p - shift : ℝ) : EReal)) Ω :=
    ((hpsh j).add (isPlurisubharmonicOn_coe_const (-shift) Ω)).congr fun p _ ↦ by
      simp [sub_eq_add_neg, EReal.coe_add]
  have hc1_shift : ContDiffOn ℝ 1 (fun p ↦ seq j p - shift) Ω :=
    (hc1 j).sub contDiffOn_const
  have hneg_shift : ∀ p ∈ Ω, seq j p - shift < 0 := fun p hp ↦ by
    dsimp only [shift]; linarith [(hM p hp).2]
  obtain ⟨c, hc⟩ := hpart2 (fun p ↦ seq j p - shift) hpsh_shift hc1_shift hneg_shift
  exact ⟨c + shift, fun p hp ↦ eq_add_of_sub_eq (hc p hp)⟩

end NonApproximability

end Papers.arxiv_2104_14448
