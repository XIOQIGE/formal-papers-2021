module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Concentration Inequalities for Independent Coordinates and Sup-Norm Observables

This module formalizes Appendix A (``) of Ivan Kryven and
Rik Versendaal, *Giant component in the configuration model under geometric constraints*
(`arXiv:2108.04112`), under standard Lean axioms:

1. **One-sided vs. two-sided bounded differences**: equivalence between the one-sided
   coordinatewise oscillation bound `f x - f (Function.update x i y) ≤ c i` and
   `ProbabilityTheory.HasBoundedDifferences f c`, together with automatic Bochner integrability
   under independent coordinates.
2. **Scalar McDiarmid concentration inequality**: tail bound
   `P.real {ω | ε ≤ |f (X · ω) - ∫ ω', f (X · ω') ∂P|} ≤ 2 * exp (-ε ^ 2 / (2 * ∑ i, c i ^ 2))`
   both in heterogeneous finite-product form (`mcdiarmid_inequality_fintype`) and in the exact
   real-coordinate form (`mcdiarmid_inequality`).
3. **Sup-norm vector-valued McDiarmid concentration inequality**: coordinatewise application of
   the scalar McDiarmid inequality combined with a finite union bound over coordinates yields
   `P.real {ω | ε ≤ ‖F (X · ω) - ∫ ω', F (X · ω') ∂P‖} ≤ 2 * d * exp (-ε ^ 2 / (2 * ∑ i, c i ^ 2))`
   both in general finite-codomain form (`mcdiarmid_vector_inequality_fintype`, directly consumed
   on finite lattice boxes in the branching-process spreading estimates) and in the exact
   Euclidean-tuple form (`mcdiarmid_vector_inequality`).

## Main declarations

- `Papers.arxiv_2108_04112.hasBoundedDifferences_iff_sub_update_le`
- `Papers.arxiv_2108_04112.integrable_comp_of_sub_update_le`
- `Papers.arxiv_2108_04112.mcdiarmid_inequality_fintype`
- `Papers.arxiv_2108_04112.mcdiarmid_inequality`
- `Papers.arxiv_2108_04112.integrable_pi_comp_of_norm_sub_update_le`
- `Papers.arxiv_2108_04112.mcdiarmid_vector_inequality_fintype`
- `Papers.arxiv_2108_04112.mcdiarmid_vector_inequality`
- `Papers.arxiv_2108_04112.exists_mcdiarmid_vector_witness`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Appendix A ``, L2002–2054):
- `` (L2006–2015): `mcdiarmid_inequality` (and heterogeneous
  generalization `mcdiarmid_inequality_fintype`).
- `` (L2023–2053): `mcdiarmid_vector_inequality` (and
  finite-index generalization `mcdiarmid_vector_inequality_fintype`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04112

open MeasureTheory ProbabilityTheory
open scoped Finset

/-! ### 1. One-sided bounded differences and scalar McDiarmid inequality -/

/-- Equivalence between `ProbabilityTheory.HasBoundedDifferences` and the one-sided
single-coordinate update inequality `f x - f (Function.update x i y) ≤ c i` for all `i`, `x`,
and `y`. -/
theorem hasBoundedDifferences_iff_sub_update_le {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {c : ι → ℝ} :
    HasBoundedDifferences f c ↔
      ∀ (i : ι) (x : ∀ j, α j) (y : α i), f x - f (Function.update x i y) ≤ c i := by
  rw [hasBoundedDifferences_iff_update]
  refine ⟨fun h i x y ↦ ?_, fun h i x y ↦ ?_⟩
  · exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h i x y)
  · rw [abs_sub_le_iff]
    refine ⟨?_, h i x y⟩
    have hrestore : Function.update (Function.update x i y) i (x i) = x := by
      rw [Function.update_idem, Function.update_eq_self]
    simpa only [hrestore] using h i (Function.update x i y) (x i)

private lemma neg_two_mul_sq_div_le_neg_sq_div_two_mul (ε S : ℝ) (hS : 0 ≤ S) :
    -2 * ε ^ 2 / S ≤ -ε ^ 2 / (2 * S) := by
  rcases hS.eq_or_lt with rfl | hS_pos
  · simp
  · have hrew : -2 * ε ^ 2 / S = (-4 * ε ^ 2) / (2 * S) := by
      field_simp [hS_pos.ne']
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε]) (by positivity)

/-- Under independent coordinates `X : ∀ i, Ω → α i` on a probability space and one-sided bounded
differences `f x - f (Function.update x i y) ≤ c i`, the composite observable
`ω ↦ f (fun i ↦ X i ω)` is `P`-integrable. -/
theorem integrable_comp_of_sub_update_le {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {c : ι → ℝ}
    (hc : ∀ (i : ι) (x : ∀ j, α j) (y : α i), f x - f (Function.update x i y) ≤ c i) :
    Integrable (fun ω ↦ f (fun i ↦ X i ω)) P := by
  cases nonempty_fintype ι
  have hbd : HasBoundedDifferences f c := hasBoundedDifferences_iff_sub_update_le.mpr hc
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (X i)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hX_meas i)).mpr inferInstance
  have hΦ : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX_meas
  have hmap : P.map (fun ω i ↦ X i ω) = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map hX_meas).mp hX_indep
  have hint_pi : Integrable f (P.map (fun ω i ↦ X i ω)) := by
    rw [hmap]
    exact hbd.integrable μ hf
  exact (integrable_map_measure hf.aestronglyMeasurable hΦ).mp hint_pi

/-- Scalar McDiarmid concentration inequality for a measurable function `f : (∀ i, α i) → ℝ` of
finitely many independent random variables `X : ∀ i, Ω → α i` satisfying one-sided bounded
differences `f x - f (Function.update x i y) ≤ c i`. -/
theorem mcdiarmid_inequality_fintype {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {c : ι → ℝ}
    (hc : ∀ (i : ι) (x : ∀ j, α j) (y : α i), f x - f (Function.update x i y) ≤ c i)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ i : ι, c i ^ 2)) := by
  have hbd : HasBoundedDifferences f c := hasBoundedDifferences_iff_sub_update_le.mpr hc
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (X i)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hX_meas i)).mpr inferInstance
  let Φ : Ω → ∀ i, α i := fun ω i ↦ X i ω
  have hΦ : AEMeasurable Φ P := AEMeasurable.of_eval hX_meas
  have hmap : P.map Φ = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map hX_meas).mp hX_indep
  have hint_eq : ∫ ω', f (Φ ω') ∂P = ∫ y, f y ∂Measure.pi μ := by
    rw [← hmap, integral_map hΦ hf.aestronglyMeasurable]
  let A : Set (∀ i, α i) := {y | ε ≤ |f y - ∫ z, f z ∂Measure.pi μ|}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ici.preimage ((hf.sub measurable_const).norm)
  have hmeas_eq :
      P.real {ω | ε ≤ |f (Φ ω) - ∫ ω', f (Φ ω') ∂P|} = (Measure.pi μ).real A := by
    have hpre : {ω | ε ≤ |f (Φ ω) - ∫ ω', f (Φ ω') ∂P|} = Φ ⁻¹' A := by
      ext ω
      simp [A, hint_eq]
    rw [hpre, ← hmap, Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hΦ hA_meas]
  rw [hmeas_eq]
  have hsharp := hbd.measureReal_abs_sub_integral_ge_le μ hf hε.le
  have hS : 0 ≤ ∑ i : ι, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  exact hsharp.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_two_mul_sq_div_le_neg_sq_div_two_mul ε _ hS)) zero_le_two)

/-- McDiarmid's concentration inequality for `n` independent real-valued random variables
`X : Fin n → Ω → ℝ` and a measurable observable `f : (Fin n → ℝ) → ℝ` with one-sided coordinate
oscillation bounds `f x - f (Function.update x i y) ≤ c i`. -/
theorem mcdiarmid_inequality {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    {c : Fin n → ℝ}
    (hc : ∀ (i : Fin n) (x : Fin n → ℝ) (y : ℝ), f x - f (Function.update x i y) ≤ c i)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ i : Fin n, c i ^ 2)) :=
  mcdiarmid_inequality_fintype P hX_indep hX_meas hf hc hε

/-! ### 2. Sup-norm vector-valued McDiarmid inequality -/

private lemma le_pi_norm_iff_exists_le_abs {κ : Type*} [Fintype κ] {v : κ → ℝ} {ε : ℝ}
    (hε : 0 < ε) :
    ε ≤ ‖v‖ ↔ ∃ j : κ, ε ≤ |v j| := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ hj.trans (Real.norm_eq_abs (v j) ▸ norm_le_pi_norm v j)⟩
  by_contra! hlt
  have hnorm_lt : ‖v‖ < ε := (pi_norm_lt_iff hε).mpr fun j ↦ by
    simpa only [Real.norm_eq_abs] using hlt j
  exact not_lt_of_ge h hnorm_lt

/-- Under independent coordinates `X : ∀ i, Ω → α i` and sup-norm bounded differences
`‖F x - F (Function.update x i y)‖ ≤ c i` for `F : (∀ i, α i) → (κ → ℝ)`, the vector-valued
observable `ω ↦ F (fun i ↦ X i ω)` is Bochner-integrable under `P`. -/
theorem integrable_pi_comp_of_norm_sub_update_le {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Finite ι] [DecidableEq ι] [Fintype κ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {F : (∀ i, α i) → (κ → ℝ)} (hF : Measurable F)
    {c : ι → ℝ}
    (hc : ∀ (i : ι) (x : ∀ j, α j) (y : α i), ‖F x - F (Function.update x i y)‖ ≤ c i) :
    Integrable (fun ω ↦ F (fun i ↦ X i ω)) P := by
  refine integrable_pi_iff.mpr fun j ↦ ?_
  refine integrable_comp_of_sub_update_le P hX_indep hX_meas ((measurable_pi_apply j).comp hF)
    (c := c) fun i x y ↦ ?_
  calc
    F x j - F (Function.update x i y) j
      ≤ |F x j - F (Function.update x i y) j| := le_abs_self _
    _ = ‖(F x - F (Function.update x i y)) j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖F x - F (Function.update x i y)‖ := norm_le_pi_norm (F x - F (Function.update x i y)) j
    _ ≤ c i := hc i x y

/-- Vector-valued McDiarmid concentration inequality in the sup-norm on `κ → ℝ` for finitely many
independent random variables `X : ∀ i, Ω → α i`: applying scalar McDiarmid coordinatewise and
taking a union bound over `j : κ` multiplies the scalar exponential bound by `Fintype.card κ`. -/
theorem mcdiarmid_vector_inequality_fintype {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {F : (∀ i, α i) → (κ → ℝ)} (hF : Measurable F)
    {c : ι → ℝ}
    (hc : ∀ (i : ι) (x : ∀ j, α j) (y : α i), ‖F x - F (Function.update x i y)‖ ≤ c i)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ ‖F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P‖} ≤
      2 * (Fintype.card κ : ℝ) * Real.exp (-ε ^ 2 / (2 * ∑ i : ι, c i ^ 2)) := by
  have hint_all : Integrable (fun ω ↦ F (fun i ↦ X i ω)) P :=
    integrable_pi_comp_of_norm_sub_update_le P hX_indep hX_meas hF hc
  have hint_coord : ∀ j : κ, Integrable (fun ω ↦ F (fun i ↦ X i ω) j) P :=
    integrable_pi_iff.mp hint_all
  have hcoord : ∀ j : κ,
      P.real {ω | ε ≤ |F (fun i ↦ X i ω) j - ∫ ω', F (fun i ↦ X i ω') j ∂P|} ≤
        2 * Real.exp (-ε ^ 2 / (2 * ∑ i : ι, c i ^ 2)) := fun j ↦ by
    refine mcdiarmid_inequality_fintype P hX_indep hX_meas ((measurable_pi_apply j).comp hF)
      (fun i x y ↦ ?_) hε
    calc
      F x j - F (Function.update x i y) j
        ≤ |F x j - F (Function.update x i y) j| := le_abs_self _
      _ = ‖(F x - F (Function.update x i y)) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖F x - F (Function.update x i y)‖ := norm_le_pi_norm _ j
      _ ≤ c i := hc i x y
  have hunion :
      {ω | ε ≤ ‖F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P‖} =
        ⋃ j : κ, {ω | ε ≤ |F (fun i ↦ X i ω) j - ∫ ω', F (fun i ↦ X i ω') j ∂P|} := by
    ext ω
    rw [Set.mem_ofPred_eq, le_pi_norm_iff_exists_le_abs hε, Set.mem_iUnion]
    refine exists_congr fun j ↦ ?_
    rw [Set.mem_ofPred_eq, Pi.sub_apply, eval_integral hint_coord j]
  calc
    P.real {ω | ε ≤ ‖F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P‖}
      = P.real (⋃ j : κ, {ω | ε ≤ |F (fun i ↦ X i ω) j - ∫ ω', F (fun i ↦ X i ω') j ∂P|}) := by
          rw [hunion]
    _ ≤ ∑ j : κ, P.real {ω | ε ≤ |F (fun i ↦ X i ω) j - ∫ ω', F (fun i ↦ X i ω') j ∂P|} :=
          measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : κ, 2 * Real.exp (-ε ^ 2 / (2 * ∑ i : ι, c i ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = 2 * (Fintype.card κ : ℝ) * Real.exp (-ε ^ 2 / (2 * ∑ i : ι, c i ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_assoc]

/-- Sup-norm vector-valued McDiarmid concentration inequality for `n` independent real-valued
random variables `X : Fin n → Ω → ℝ` and a measurable map `F : (Fin n → ℝ) → (Fin d → ℝ)`
satisfying `‖F x - F (Function.update x i y)‖ ≤ c i`: applying `mcdiarmid_inequality` to each of
the `d` coordinates and union-bounding over `j : Fin d` yields the upper bound
`2 * d * exp (-ε ^ 2 / (2 * ∑ i, c i ^ 2))`. -/
theorem mcdiarmid_vector_inequality {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {F : (Fin n → ℝ) → (Fin d → ℝ)} (hF : Measurable F)
    {c : Fin n → ℝ}
    (hc : ∀ (i : Fin n) (x : Fin n → ℝ) (y : ℝ), ‖F x - F (Function.update x i y)‖ ≤ c i)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ ‖F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P‖} ≤
      2 * (d : ℝ) * Real.exp (-ε ^ 2 / (2 * ∑ i : Fin n, c i ^ 2)) := by
  have hint_coord : ∀ j : Fin d, Integrable (fun ω ↦ F (fun i ↦ X i ω) j) P :=
    integrable_pi_iff.mp (integrable_pi_comp_of_norm_sub_update_le P hX_indep hX_meas hF hc)
  have hcoord : ∀ j : Fin d,
      P.real {ω | ε ≤ |F (fun i ↦ X i ω) j - ∫ ω', F (fun i ↦ X i ω') j ∂P|} ≤
        2 * Real.exp (-ε ^ 2 / (2 * ∑ i : Fin n, c i ^ 2)) := fun j ↦ by
    refine mcdiarmid_inequality P hX_indep hX_meas ((measurable_pi_apply j).comp hF)
      (fun i x y ↦ ?_) hε
    calc
      F x j - F (Function.update x i y) j
        ≤ |F x j - F (Function.update x i y) j| := le_abs_self _
      _ = ‖(F x - F (Function.update x i y)) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖F x - F (Function.update x i y)‖ := norm_le_pi_norm _ j
      _ ≤ c i := hc i x y
  have hunion :
      {ω | ε ≤ ‖F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P‖} =
        ⋃ j : Fin d, {ω | ε ≤ |F (fun i ↦ X i ω) j - ∫ ω', F (fun i ↦ X i ω') j ∂P|} := by
    ext ω
    rw [Set.mem_ofPred_eq, le_pi_norm_iff_exists_le_abs hε, Set.mem_iUnion]
    refine exists_congr fun j ↦ ?_
    rw [Set.mem_ofPred_eq, Pi.sub_apply, eval_integral hint_coord j]
  calc
    P.real {ω | ε ≤ ‖F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P‖}
      = P.real (⋃ j : Fin d, {ω | ε ≤ |F (fun i ↦ X i ω) j - ∫ ω', F (fun i ↦ X i ω') j ∂P|}) := by
          rw [hunion]
    _ ≤ ∑ j : Fin d, P.real {ω | ε ≤ |F (fun i ↦ X i ω) j - ∫ ω', F (fun i ↦ X i ω') j ∂P|} :=
          measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin d, 2 * Real.exp (-ε ^ 2 / (2 * ∑ i : Fin n, c i ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = 2 * (d : ℝ) * Real.exp (-ε ^ 2 / (2 * ∑ i : Fin n, c i ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_assoc]

/-! ### 3. Non-vacuity witness -/

/-- Joint satisfiability witness for `mcdiarmid_vector_inequality` on two independent standard
Gaussian coordinates in `ℝ²` with a nonconstant bounded-oscillation vector observable. -/
theorem exists_mcdiarmid_vector_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → (Fin 2 → ℝ) → ℝ) (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (c : Fin 2 → ℝ),
      iIndepFun X P ∧ (∀ i, AEMeasurable (X i) P) ∧ Measurable F ∧
      (∃ x y, F x ≠ F y) ∧
      (∀ (i : Fin 2) (x : Fin 2 → ℝ) (y : ℝ), ‖F x - F (Function.update x i y)‖ ≤ c i) ∧
      P.real {ω | (1 : ℝ) ≤ ‖F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P‖} ≤
        4 * Real.exp (-1 / 16) := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let P : Measure (Fin 2 → ℝ) := Measure.pi μ
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x j ↦ Real.sin (x j)
  let c : Fin 2 → ℝ := fun _ ↦ 2
  have hX_meas : ∀ i : Fin 2, AEMeasurable (X i) P :=
    fun i ↦ (measurable_pi_apply i).aemeasurable
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hX_meas]
    have hid : (fun ω i ↦ X i ω) = id := rfl
    rw [hid, Measure.map_id]
    change Measure.pi μ = Measure.pi fun i ↦ P.map (X i)
    congr 1
    funext i
    exact (measurePreserving_eval μ i).map_eq.symm
  have hF_meas : Measurable F :=
    Measurable.of_eval fun j ↦ Real.continuous_sin.measurable.comp (measurable_pi_apply j)
  have hc : ∀ (i : Fin 2) (x : Fin 2 → ℝ) (y : ℝ), ‖F x - F (Function.update x i y)‖ ≤ c i := by
    intro i x y
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    calc
      |Real.sin (x j) - Real.sin (Function.update x i y j)|
        ≤ |Real.sin (x j)| + |Real.sin (Function.update x i y j)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  refine ⟨P, inferInstance, X, F, c, hX_indep, hX_meas, hF_meas, ?_, hc, ?_⟩
  · refine ⟨0, fun _ ↦ Real.pi / 2, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp [F] at h0
  · have hbound := mcdiarmid_vector_inequality P hX_indep hX_meas hF_meas hc (ε := 1) zero_lt_one
    refine hbound.trans_eq ?_
    simp [c]
    norm_num

end Papers.arxiv_2108_04112
