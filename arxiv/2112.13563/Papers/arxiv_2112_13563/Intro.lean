/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soon-Mo Jung, "Extension of isometries in
   real Hilbert spaces", arXiv:2112.13563 (v1), https://arxiv.org/abs/2112.13563. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.LocalMankiewicz
public import PaperLib.Analysis.Normed.Mankiewicz
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.TietzeExtension

/-!
# Background Extension Theorems and Tingley's Problem

This module formalizes the introductory background theorems and open problem from Section 1 of
Soon-Mo Jung, *"Extension of isometries in real Hilbert spaces"* (`arXiv:2112.13563v1`):

1. Tietze's extension theorem (`tietze_extension_Icc`) for continuous functions from a nonempty
   closed subset of a normal topological space into a closed real interval `[-L, L]`.
2. Unique extension of a continuous linear map (`continuousLinearMap_extend_closure`) from a
   subspace of a normed space to its topological closure into a Banach space.
3. Mankiewicz's affine isometric extension theorem (`mankiewicz_affine_extension`) for surjective
   isometries between convex bodies or open connected/open subsets of real normed spaces.
4. Equivalence (`tingleyProblem_statement_iff`) linking `NormedSpace.HasMazurUlamProperty` on
   real Banach spaces to Tingley's open unit-sphere extension problem for pairs of real Banach
   spaces, together with the one-dimensional base case (`tingleyProblem_real_case`) via
   `NormedSpace.hasMazurUlamProperty_real`.

## Main declarations

* `Papers.arxiv_2112_13563.tietze_extension_Icc`: Tietze extension theorem into `Set.Icc (-L) L`.
* `Papers.arxiv_2112_13563.continuousLinearMap_extend_closure`: unique continuous linear
  extension from a subspace `E` to `E.topologicalClosure` over any normed field `𝕜`.
* `Papers.arxiv_2112_13563.mankiewicz_affine_extension`: Mankiewicz's unique affine isometry
  extension theorem on convex bodies and open connected subsets.
* `Papers.arxiv_2112_13563.tingleyProblem_statement_iff`: equivalence between
  `NormedSpace.HasMazurUlamProperty` on real Banach spaces and Tingley's problem for pairs of real
  Banach spaces.
* `Papers.arxiv_2112_13563.tingleyProblem_real_case`: `NormedSpace.HasMazurUlamProperty` for `ℝ`
  onto any real normed space `Y`.

## Source correspondence

* `main.tex` (`arXiv:2112.13563v1`, Section 1):
  - `thm:tietze`: `tietze_extension_Icc`
  - `thm:clm`: `continuousLinearMap_extend_closure`
  - `thm:mankiewicz`: `mankiewicz_affine_extension`
  - `prob:tingley`: `tingleyProblem_statement_iff`, `tingleyProblem_real_case`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13563

/-- **Tietze extension theorem on a closed interval**: if `E` is a nonempty closed subset of a
normal space `X`, `L : ℝ`, and `f : C(E, Set.Icc (-L) L)` is continuous, then `f` extends to a
continuous function `F : C(X, Set.Icc (-L) L)`. -/
theorem tietze_extension_Icc {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {E : Set X} (hE_ne : E.Nonempty) (hE_closed : IsClosed E) (L : ℝ)
    (f : C(E, Set.Icc (-L) L)) :
    ∃ F : C(X, Set.Icc (-L) L), ∀ x : E, F x.1 = f x := by
  obtain ⟨x₀, hx₀⟩ := hE_ne
  have hIcc_ne : (Set.Icc (-L) L).Nonempty := ⟨(f ⟨x₀, hx₀⟩).1, (f ⟨x₀, hx₀⟩).2⟩
  let fReal : C(E, ℝ) := ⟨fun x ↦ (f x).1, continuous_subtype_val.comp f.continuous⟩
  obtain ⟨g, hg_mem, hg_eq⟩ := fReal.exists_restrict_eq_forall_mem_of_closed
    (t := Set.Icc (-L) L) (fun x ↦ (f x).2) hIcc_ne hE_closed
  refine ⟨⟨Set.codRestrict g (Set.Icc (-L) L) hg_mem, g.continuous.subtype_mk hg_mem⟩,
    fun x ↦ Subtype.ext ?_⟩
  exact ContinuousMap.ext_iff.mp hg_eq x

/-- **Extension of a continuous linear map to the closure**: if `X` is a normed space over a
normed field `𝕜`, `Y` is a Banach space over `𝕜`, `E : Submodule 𝕜 X`, and `f : E →L[𝕜] Y`, then
`f` extends uniquely to a continuous linear map `F : E.topologicalClosure →L[𝕜] Y`. -/
theorem continuousLinearMap_extend_closure {𝕜 X Y : Type*}
    [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (E : Submodule 𝕜 X) (f : E →L[𝕜] Y) :
    ∃! F : E.topologicalClosure →L[𝕜] Y,
      ∀ x : E, F ⟨x.1, subset_closure x.2⟩ = f x := by
  let e : E →L[𝕜] E.topologicalClosure :=
    E.subtypeL.codRestrict E.topologicalClosure fun x ↦ subset_closure x.2
  have he_dense : DenseRange e :=
    (denseRange_inclusion_iff E.le_topologicalClosure).mpr E.topologicalClosure_coe.le
  have he_ui : IsUniformInducing e :=
    (isUniformEmbedding_set_inclusion E.le_topologicalClosure).isUniformInducing
  refine ⟨f.extend e, fun x ↦ f.extend_eq he_dense he_ui x, fun G hG ↦ ?_⟩
  exact (f.extend_unique he_dense he_ui G (ContinuousLinearMap.ext hG)).symm

/-- **Mankiewicz's affine extension theorem**: a surjective isometry `f : E → K` from a nonempty
subset `E` of a real normed space `X` onto a subset `K` of a real normed space `Y` extends uniquely
to a surjective real-affine isometry `F : X ≃ᵃⁱ[ℝ] Y`, provided either both `E` and `K` are convex
bodies or `E` is open and connected and `K` is open. -/
theorem mankiewicz_affine_extension {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : Set X) (K : Set Y) (f : E → K) (hf : Isometry f)
    (hsurj : Function.Surjective f) (hE_ne : E.Nonempty)
    (hcase : (Convex ℝ E ∧ (interior E).Nonempty ∧ Convex ℝ K ∧ (interior K).Nonempty) ∨
      (IsOpen E ∧ IsConnected E ∧ IsOpen K)) :
    ∃! F : X ≃ᵃⁱ[ℝ] Y, ∀ x : E, F x.1 = (f x).1 :=
  NormedSpace.mankiewicz_extension_subtype E K f hf hsurj hE_ne
    (hcase.imp_right fun ⟨hEopen, hEconn, hKopen⟩ ↦ ⟨hEopen, hEconn.isPreconnected, hKopen⟩)

section TingleyProblem

universe u v

private lemma completeSpace_of_sphere_isometryEquiv {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Δ : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1) :
    CompleteSpace Y := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hnorm_cauchy : CauchySeq (fun n ↦ ‖f n‖) :=
    uniformContinuous_norm.comp_cauchySeq hf
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hnorm_cauchy
  by_cases hr0 : r = 0
  · refine ⟨0, ?_⟩
    subst hr0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hr
  · have hr_nonneg : 0 ≤ r :=
      ge_of_tendsto hr (Filter.Eventually.of_forall fun n ↦ norm_nonneg _)
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hev : ∀ᶠ n in Filter.atTop, r / 2 < ‖f n‖ :=
      hr.eventually (Ioi_mem_nhds (half_lt_self hr_pos))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hinv_tend : Filter.Tendsto (fun n ↦ ‖f n‖⁻¹) Filter.atTop (nhds r⁻¹) :=
      hr.inv₀ hr_pos.ne'
    have hinv_cauchy : CauchySeq (fun n ↦ ‖f n‖⁻¹) := hinv_tend.cauchySeq
    have hbdd : ∃ C > 0, ∀ n, ‖f n‖ ≤ C := by
      obtain ⟨C, hC⟩ := hf.isBounded_range.subset_closedBall 0
      refine ⟨max C 1, by positivity, fun n ↦ ?_⟩
      have hmem := hC (Set.mem_range_self n)
      rw [mem_closedBall_zero_iff] at hmem
      exact hmem.trans (le_max_left _ _)
    obtain ⟨C, hC_pos, hC⟩ := hbdd
    let u : ℕ → Y := fun n ↦ ‖f n‖⁻¹ • f n
    have hu_cauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hinv_c := Metric.cauchySeq_iff.mp hinv_cauchy (ε / (2 * C)) (by positivity)
      have hf_c := Metric.cauchySeq_iff.mp hf (r * ε / 4) (by positivity)
      obtain ⟨N₁, hN₁⟩ := hinv_c
      obtain ⟨N₂, hN₂⟩ := hf_c
      refine ⟨max N (max N₁ N₂), fun m hm n hn ↦ ?_⟩
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hm1 : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hm2 : N₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hfn_pos : r / 2 < ‖f n‖ := hN n hnN
      have hfn_gt0 : 0 < ‖f n‖ := lt_trans (half_pos hr_pos) hfn_pos
      have h1 : ‖‖f m‖⁻¹ - ‖f n‖⁻¹‖ < ε / (2 * C) := hN₁ m hm1 n hn1
      have h2 : ‖f m - f n‖ < r * ε / 4 := by
        simpa [dist_eq_norm] using hN₂ m hm2 n hn2
      have hsub : u m - u n = (‖f m‖⁻¹ - ‖f n‖⁻¹) • f m + ‖f n‖⁻¹ • (f m - f n) := by
        simp only [u, sub_smul, smul_sub]
        abel
      rw [dist_eq_norm, hsub]
      calc
        ‖(‖f m‖⁻¹ - ‖f n‖⁻¹) • f m + ‖f n‖⁻¹ • (f m - f n)‖
            ≤ ‖(‖f m‖⁻¹ - ‖f n‖⁻¹) • f m‖ + ‖‖f n‖⁻¹ • (f m - f n)‖ := norm_add_le _ _
        _ = ‖‖f m‖⁻¹ - ‖f n‖⁻¹‖ * ‖f m‖ + ‖f n‖⁻¹ * ‖f m - f n‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        _ < (ε / (2 * C)) * C + (2 / r) * (r * ε / 4) := by
            refine add_lt_add_of_le_of_lt ?_ ?_
            · exact (mul_le_mul_of_nonneg_left (hC m) (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_right h1.le hC_pos.le)
            · have hinv_lt : ‖f n‖⁻¹ < 2 / r := by
                rw [inv_eq_one_div, div_lt_div_iff₀ hfn_gt0 hr_pos]
                linarith
              exact mul_lt_mul' hinv_lt.le h2 (norm_nonneg _) (div_pos zero_lt_two hr_pos)
        _ = ε := by field_simp [hC_pos.ne', hr_pos.ne']; ring
    let g : ℕ → Metric.sphere (0 : Y) 1 := fun n ↦
      ⟨u (n + N), by
        have hpos : 0 < ‖f (n + N)‖ :=
          lt_trans (half_pos hr_pos) (hN (n + N) (Nat.le_add_left N n))
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
    have hg_cauchy : CauchySeq g := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu_cauchy ε hε
      exact ⟨M, fun m hm n hn ↦ hM (m + N) (by omega) (n + N) (by omega)⟩
    have : CompleteSpace (Metric.sphere (0 : X) 1) := Metric.isClosed_sphere.completeSpace_coe
    obtain ⟨x, hx⟩ :=
      cauchySeq_tendsto_of_complete (Δ.symm.isometry.uniformContinuous.comp_cauchySeq hg_cauchy)
    have hg_tend : Filter.Tendsto (fun n ↦ Δ (Δ.symm (g n))) Filter.atTop (nhds (Δ x)) :=
      (Δ.continuous.tendsto x).comp hx
    have hg_tend' : Filter.Tendsto g Filter.atTop (nhds (Δ x)) := by
      simpa only [IsometryEquiv.apply_symm_apply] using hg_tend
    have hu_shift : Filter.Tendsto (fun n ↦ u (n + N)) Filter.atTop (nhds (Δ x : Y)) :=
      (continuous_subtype_val.tendsto (Δ x)).comp hg_tend'
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds (Δ x : Y)) :=
      (Filter.tendsto_add_atTop_iff_nat N).mp hu_shift
    refine ⟨r • (Δ x : Y), ?_⟩
    have hf_eq : ∀ᶠ n in Filter.atTop, ‖f n‖ • u n = f n := by
      filter_upwards [hev] with n hn
      have hpos : 0 < ‖f n‖ := lt_trans (half_pos hr_pos) hn
      simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    exact (hr.smul hu_tend).congr' hf_eq

/-- **Tingley's unit-sphere extension problem**: explicit equivalence characterizing Tingley's open
problem for pairs of real Banach spaces via `NormedSpace.HasMazurUlamProperty`, using the fact that
any real normed space whose unit sphere is isometric to a Banach space unit sphere is complete. -/
theorem tingleyProblem_statement_iff :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      NormedSpace.HasMazurUlamProperty.{u, v} X) ↔
      ∀ (X : Type u) (Y : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (Δ : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1),
        ∃ L : X ≃ₗᵢ[ℝ] Y, ∀ u : Metric.sphere (0 : X) 1, L u.1 = (Δ u).1 := by
  constructor
  · intro h X Y _ _ _ _ _ _ Δ
    exact (NormedSpace.hasMazurUlamProperty_iff X).mp (h X) Y Δ
  · intro h X _ _ _
    rw [NormedSpace.hasMazurUlamProperty_iff]
    intro Y _ _ Δ
    have : CompleteSpace Y := completeSpace_of_sphere_isometryEquiv Δ
    exact h X Y Δ

/-- **One-dimensional case of Tingley's problem**: `ℝ` has the Mazur--Ulam property for every
real normed target space `Y : Type v` (via `NormedSpace.hasMazurUlamProperty_real`). -/
theorem tingleyProblem_real_case : NormedSpace.HasMazurUlamProperty.{0, v} ℝ :=
  NormedSpace.hasMazurUlamProperty_real.{v}

end TingleyProblem

end Papers.arxiv_2112_13563
