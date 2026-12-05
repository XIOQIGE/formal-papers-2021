module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. R. W. Quispel, D. I. McLaren, C.
   Evripidou, "Deducing properties of ODEs from their discretization", arXiv:2104.05951 (v1),
   https://arxiv.org/abs/2104.05951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05951.DarbouxTheory
public import Papers.arxiv_2104_05951.ExampleKahanJacobian
public import Papers.arxiv_2104_05951.KahanDiscretization

/-!
# Affine Darboux Polynomials and Continuum Cofactor Limits for the 3D Benchmark ODE

Formalization under standard Lean axioms of the affine Darboux polynomials (`polyP1`–`polyP4`),
repaired discrete cofactors (`discreteCofactor1`–`discreteCofactor4`), ansatz realization, Table 1
permutation counterexample (`errataWitnessPoint`), continuum cofactor limits (`polyCbar1`–`4`,
`contCofactor1`–`4`), continuous Darboux identities, and cofactor differences (Eqs. 9 & 14, Note
(a), Table 1 of `main.tex`, `arXiv:2104.05951v1`).

## Formalization notes

See `Papers/arxiv_2104_05951/README.md` (`## Formalization Notes`) for the cyclic permutation
between Appendix factors `K₁, K₂, K₃` and rows `i = 1, 2, 3` of Table 1 (`main.tex` lines
154–157 and 219–221), witnessed at `errataWitnessPoint = ![0, 1, 0]` (`h = 1`) and `h → 0`.
-/

public section

open Set Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2104_05951

noncomputable section

/-! ### 1. Affine Darboux Polynomials, Repaired Discrete Cofactors, and Ansatz Realization -/

section DiscreteDarbouxExample

/-- First affine Darboux polynomial `z - y - 3` on `Fin 3` in coordinates `(x, y, z)`. -/
@[expose] def polyP1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 1 - 3
lemma polyP1_def : polyP1 = MvPolynomial.X 2 - MvPolynomial.X 1 - 3 := rfl
/-- Second affine Darboux polynomial `2z + y` on `Fin 3` in coordinates `(x, y, z)`. -/
@[expose] def polyP2 : MvPolynomial (Fin 3) ℝ := 2 * MvPolynomial.X 2 + MvPolynomial.X 1
lemma polyP2_def : polyP2 = 2 * MvPolynomial.X 2 + MvPolynomial.X 1 := rfl
/-- Third affine Darboux polynomial `y` on `Fin 3` in coordinates `(x, y, z)`. -/
@[expose] def polyP3 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
lemma polyP3_def : polyP3 = MvPolynomial.X 1 := rfl
/-- Fourth affine Darboux polynomial `x + y + z - 1` on `Fin 3` in coordinates `(x, y, z)`. -/
@[expose] def polyP4 : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 - 1
lemma polyP4_def : polyP4 = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 - 1 := rfl

/-- Coordinate function `u ↦ u 2 - u 1 - 3` (`z - y - 3`) of `polyP1`. -/
@[expose] def darbouxP1 (u : Fin 3 → ℝ) : ℝ := u 2 - u 1 - 3
lemma darbouxP1_def : darbouxP1 = fun u ↦ u 2 - u 1 - 3 := rfl
@[simp, grind =] lemma darbouxP1_apply (u : Fin 3 → ℝ) : darbouxP1 u = u 2 - u 1 - 3 := rfl
/-- Coordinate function `u ↦ 2 * u 2 + u 1` (`2z + y`) of `polyP2`. -/
@[expose] def darbouxP2 (u : Fin 3 → ℝ) : ℝ := 2 * u 2 + u 1
lemma darbouxP2_def : darbouxP2 = fun u ↦ 2 * u 2 + u 1 := rfl
@[simp, grind =] lemma darbouxP2_apply (u : Fin 3 → ℝ) : darbouxP2 u = 2 * u 2 + u 1 := rfl
/-- Coordinate function `u ↦ u 1` (`y`) of `polyP3`. -/
@[expose] def darbouxP3 (u : Fin 3 → ℝ) : ℝ := u 1
lemma darbouxP3_def : darbouxP3 = fun u ↦ u 1 := rfl
@[simp, grind =] lemma darbouxP3_apply (u : Fin 3 → ℝ) : darbouxP3 u = u 1 := rfl
/-- Coordinate function `u ↦ u 0 + u 1 + u 2 - 1` (`x + y + z - 1`) of `polyP4`. -/
@[expose] def darbouxP4 (u : Fin 3 → ℝ) : ℝ := u 0 + u 1 + u 2 - 1
lemma darbouxP4_def : darbouxP4 = fun u ↦ u 0 + u 1 + u 2 - 1 := rfl
@[simp, grind =] lemma darbouxP4_apply (u : Fin 3 → ℝ) : darbouxP4 u = u 0 + u 1 + u 2 - 1 := rfl

@[simp, grind =] theorem eval_polyP1 (u : Fin 3 → ℝ) :
    MvPolynomial.eval u polyP1 = darbouxP1 u := by simp [polyP1_def]
@[simp, grind =] theorem eval_polyP2 (u : Fin 3 → ℝ) :
    MvPolynomial.eval u polyP2 = darbouxP2 u := by simp [polyP2_def]
@[simp, grind =] theorem eval_polyP3 (u : Fin 3 → ℝ) :
    MvPolynomial.eval u polyP3 = darbouxP3 u := by simp [polyP3_def]
@[simp, grind =] theorem eval_polyP4 (u : Fin 3 → ℝ) :
    MvPolynomial.eval u polyP4 = darbouxP4 u := by simp [polyP4_def]

/-- Global differentiability of `darbouxP1`. -/
theorem differentiable_darbouxP1 : Differentiable ℝ darbouxP1 := by
  simpa only [eval_polyP1] using differentiable_mvPolynomial_eval polyP1
/-- Global differentiability of `darbouxP2`. -/
theorem differentiable_darbouxP2 : Differentiable ℝ darbouxP2 := by
  simpa only [eval_polyP2] using differentiable_mvPolynomial_eval polyP2
/-- Global differentiability of `darbouxP3`. -/
theorem differentiable_darbouxP3 : Differentiable ℝ darbouxP3 := by
  simpa only [eval_polyP3] using differentiable_mvPolynomial_eval polyP3
/-- Global differentiability of `darbouxP4`. -/
theorem differentiable_darbouxP4 : Differentiable ℝ darbouxP4 := by
  simpa only [eval_polyP4] using differentiable_mvPolynomial_eval polyP4
/-- Continuity of `darbouxP1`. -/
theorem continuous_darbouxP1 : Continuous darbouxP1 := differentiable_darbouxP1.continuous
/-- Continuity of `darbouxP2`. -/
theorem continuous_darbouxP2 : Continuous darbouxP2 := differentiable_darbouxP2.continuous
/-- Continuity of `darbouxP3`. -/
theorem continuous_darbouxP3 : Continuous darbouxP3 := differentiable_darbouxP3.continuous
/-- Continuity of `darbouxP4`. -/
theorem continuous_darbouxP4 : Continuous darbouxP4 := differentiable_darbouxP4.continuous

private lemma totalDegree_eq_one_of_le_of_eval_ne {p : MvPolynomial (Fin 3) ℝ}
    (hle : p.totalDegree ≤ 1) {u v : Fin 3 → ℝ}
    (huv : MvPolynomial.eval u p ≠ MvPolynomial.eval v p) : p.totalDegree = 1 := by
  have hne : p.totalDegree ≠ 0 := fun h0 ↦ by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0; rw [h0] at huv; simp at huv
  omega
private lemma totalDegree_sub_le' {p q : MvPolynomial (Fin 3) ℝ}
    (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) : (p - q).totalDegree ≤ 1 := by
  have hneg : (-q).totalDegree = q.totalDegree := by
    rw [MvPolynomial.totalDegree, MvPolynomial.support_neg, ← MvPolynomial.totalDegree]
  rw [sub_eq_add_neg]; exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le hp (by omega))
private lemma totalDegree_C_le_one (r : ℝ)
    : (MvPolynomial.C r : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
  simp

/-- The affine Darboux polynomial `polyP1` has total degree `1`. -/
theorem totalDegree_polyP1 : polyP1.totalDegree = 1 :=
  totalDegree_eq_one_of_le_of_eval_ne (by
    rw [polyP1_def]
    exact totalDegree_sub_le' (totalDegree_sub_le' (by simp) (by simp)) (totalDegree_C_le_one 3))
    (u := ![0, 0, 1]) (v := ![0, 0, 0]) (by norm_num)
/-- The affine Darboux polynomial `polyP2` has total degree `1`. -/
theorem totalDegree_polyP2 : polyP2.totalDegree = 1 :=
  totalDegree_eq_one_of_le_of_eval_ne (by
    rw [polyP2_def]; refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    have h2 : (2 : MvPolynomial (Fin 3) ℝ).totalDegree = 0 := by
      change (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin 3) ℝ).totalDegree = 0; simp
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [h2]))
    (u := ![0, 1, 0]) (v := ![0, 0, 0]) (by norm_num)
/-- The affine Darboux polynomial `polyP3` has total degree `1`. -/
theorem totalDegree_polyP3 : polyP3.totalDegree = 1 := by
  rw [polyP3_def, MvPolynomial.totalDegree_X]
/-- The affine Darboux polynomial `polyP4` has total degree `1`. -/
theorem totalDegree_polyP4 : polyP4.totalDegree = 1 :=
  totalDegree_eq_one_of_le_of_eval_ne (by
    rw [polyP4_def]; refine totalDegree_sub_le' ?_ (by simp)
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (by simp)) (by simp)))
    (u := ![1, 0, 0]) (v := ![0, 0, 0]) (by norm_num)

/-- Membership of `polyP1` in `MvPolynomial.restrictTotalDegree (Fin 3) ℝ 1`. -/
theorem polyP1_mem_restrictTotalDegree : polyP1 ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ 1 := by
  rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_polyP1]
/-- Membership of `polyP2` in `MvPolynomial.restrictTotalDegree (Fin 3) ℝ 1`. -/
theorem polyP2_mem_restrictTotalDegree : polyP2 ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ 1 := by
  rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_polyP2]
/-- Membership of `polyP3` in `MvPolynomial.restrictTotalDegree (Fin 3) ℝ 1`. -/
theorem polyP3_mem_restrictTotalDegree : polyP3 ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ 1 := by
  rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_polyP3]
/-- Membership of `polyP4` in `MvPolynomial.restrictTotalDegree (Fin 3) ℝ 1`. -/
theorem polyP4_mem_restrictTotalDegree : polyP4 ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ 1 := by
  rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_polyP4]

/-- First discrete cofactor `K₃(u, h) / D₂(u, h)` associated to `darbouxP1`. -/
@[expose] def discreteCofactor1 (u : Fin 3 → ℝ) (h : ℝ) : ℝ := factorK3 u h / factorD2 u h
lemma discreteCofactor1_def (u : Fin 3 → ℝ) (h : ℝ) :
    discreteCofactor1 u h = factorK3 u h / factorD2 u h := rfl
@[simp, grind =] lemma discreteCofactor1_apply (u : Fin 3 → ℝ) (h : ℝ) :
    discreteCofactor1 u h = factorK3 u h / factorD2 u h := rfl
/-- Second discrete cofactor `K₁(u, h) / D₂(u, h)` associated to `darbouxP2`. -/
@[expose] def discreteCofactor2 (u : Fin 3 → ℝ) (h : ℝ) : ℝ := factorK1 u h / factorD2 u h
lemma discreteCofactor2_def (u : Fin 3 → ℝ) (h : ℝ) :
    discreteCofactor2 u h = factorK1 u h / factorD2 u h := rfl
@[simp, grind =] lemma discreteCofactor2_apply (u : Fin 3 → ℝ) (h : ℝ) :
    discreteCofactor2 u h = factorK1 u h / factorD2 u h := rfl
/-- Third discrete cofactor `K₂(u, h) / D₂(u, h)` associated to `darbouxP3`. -/
@[expose] def discreteCofactor3 (u : Fin 3 → ℝ) (h : ℝ) : ℝ := factorK2 u h / factorD2 u h
lemma discreteCofactor3_def (u : Fin 3 → ℝ) (h : ℝ) :
    discreteCofactor3 u h = factorK2 u h / factorD2 u h := rfl
@[simp, grind =] lemma discreteCofactor3_apply (u : Fin 3 → ℝ) (h : ℝ) :
    discreteCofactor3 u h = factorK2 u h / factorD2 u h := rfl
/-- Fourth discrete cofactor `K₄(u, h) / (D₁(u, h) * D₂(u, h))` associated to `darbouxP4`. -/
@[expose] def discreteCofactor4 (u : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  factorK4 u h / (factorD1 u h * factorD2 u h)
lemma discreteCofactor4_def (u : Fin 3 → ℝ) (h : ℝ) :
    discreteCofactor4 u h = factorK4 u h / (factorD1 u h * factorD2 u h) := rfl
@[simp, grind =] lemma discreteCofactor4_apply (u : Fin 3 → ℝ) (h : ℝ) :
    discreteCofactor4 u h = factorK4 u h / (factorD1 u h * factorD2 u h) := rfl

/-- Four-tuple of numerator factor polynomials `![polyK1 h, polyK2 h, polyK3 h, polyK4 h]`. -/
@[expose] def exampleAnsatzNum (h : ℝ) : Fin 4 → MvPolynomial (Fin 3) ℝ :=
  ![polyK1 h, polyK2 h, polyK3 h, polyK4 h]
lemma exampleAnsatzNum_def (h : ℝ) :
    exampleAnsatzNum h = ![polyK1 h, polyK2 h, polyK3 h, polyK4 h] := rfl
@[simp, grind =] lemma exampleAnsatzNum_apply (h : ℝ) (i : Fin 4) :
    exampleAnsatzNum h i = (![polyK1 h, polyK2 h, polyK3 h, polyK4 h] : Fin 4 → _) i := rfl
/-- Two-tuple of denominator factor polynomials `![polyD1 h, polyD2 h]`. -/
@[expose] def exampleAnsatzDen (h : ℝ) : Fin 2 → MvPolynomial (Fin 3) ℝ := ![polyD1 h, polyD2 h]
lemma exampleAnsatzDen_def (h : ℝ) : exampleAnsatzDen h = ![polyD1 h, polyD2 h] := rfl
@[simp, grind =] lemma exampleAnsatzDen_apply (h : ℝ) (j : Fin 2) :
    exampleAnsatzDen h j = (![polyD1 h, polyD2 h] : Fin 2 → _) j := rfl

private lemma totalDegree_exampleAnsatzNum_ne_zero {h : ℝ} (hh : h ≠ 0) (i : Fin 4) :
    (exampleAnsatzNum h i).totalDegree ≠ 0 := by
  fin_cases i <;> simp [totalDegree_polyK1 hh, totalDegree_polyK2 hh,
    totalDegree_polyK3 hh, totalDegree_polyK4 hh]
private lemma totalDegree_exampleAnsatzDen_ne_zero {h : ℝ} (hh : h ≠ 0) (j : Fin 2) :
    (exampleAnsatzDen h j).totalDegree ≠ 0 := by
  fin_cases j <;> simp [totalDegree_polyD1 hh, totalDegree_polyD2 hh]

/-- For `h ≠ 0`, `ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) 3` is finite. -/
theorem finite_ansatzExponents_example {h : ℝ} (hh : h ≠ 0) :
    (ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) 3).Finite :=
  finite_ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) 3
    (totalDegree_exampleAnsatzNum_ne_zero hh) (totalDegree_exampleAnsatzDen_ne_zero hh)
/-- For `h ≠ 0`, the degree-`3` candidate cofactor family is finite. -/
theorem finite_image_ansatzCofactor_example {h : ℝ} (hh : h ≠ 0) :
    ((fun q : Bool × (Fin 4 → ℕ) × (Fin 2 → ℕ) ↦
      ansatzCofactor (exampleAnsatzNum h) (exampleAnsatzDen h) q.1 q.2.1 q.2.2) ''
        ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) 3).Finite :=
  finite_image_ansatzCofactor (exampleAnsatzNum h) (exampleAnsatzDen h) 3
    (totalDegree_exampleAnsatzNum_ne_zero hh) (totalDegree_exampleAnsatzDen_ne_zero hh)

private lemma totalDegree_example_factors_le (h : ℝ) :
    (polyK1 h).totalDegree ≤ 1 ∧ (polyK2 h).totalDegree ≤ 1 ∧ (polyK3 h).totalDegree ≤ 1 ∧
      (polyK4 h).totalDegree ≤ 2 ∧ (polyD1 h).totalDegree ≤ 1 ∧ (polyD2 h).totalDegree ≤ 2 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · simp [totalDegree_polyK1 hh, totalDegree_polyK2 hh, totalDegree_polyK3 hh,
      totalDegree_polyK4 hh, totalDegree_polyD1 hh, totalDegree_polyD2 hh]

private lemma mem_ansatz_example (h : ℝ) (d : ℕ) (α : Fin 4 → ℕ) (β : Fin 2 → ℕ)
    {C : (Fin 3 → ℝ) → ℝ}
    (hdeg : α 0 * 1 + α 1 * 1 + α 2 * 1 + α 3 * 2 ≤ d ∧ β 0 * 1 + β 1 * 2 ≤ d)
    (heval : ∀ u, (∏ i, MvPolynomial.eval u (exampleAnsatzNum h i) ^ α i) /
      (∏ j, MvPolynomial.eval u (exampleAnsatzDen h j) ^ β j) = C u) :
    C ∈ (fun q : Bool × (Fin 4 → ℕ) × (Fin 2 → ℕ) ↦
      ansatzCofactor (exampleAnsatzNum h) (exampleAnsatzDen h) q.1 q.2.1 q.2.2) ''
        ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) d := by
  refine ⟨(true, α, β), mem_ansatzExponents_iff.mpr ?_, funext fun u ↦ ?_⟩
  · have hf := totalDegree_example_factors_le h
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, exampleAnsatzNum_apply, exampleAnsatzDen_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    exact ⟨by nlinarith, by nlinarith⟩
  · dsimp only; rw [ansatzCofactor_apply]; simpa [one_mul] using heval u

/-- Realization of `u ↦ discreteCofactor1 u h` in the degree-`3` candidate cofactor family. -/
theorem mem_image_ansatzCofactor_discreteCofactor1 (h : ℝ) :
    (fun u ↦ discreteCofactor1 u h) ∈ (fun q : Bool × (Fin 4 → ℕ) × (Fin 2 → ℕ) ↦
      ansatzCofactor (exampleAnsatzNum h) (exampleAnsatzDen h) q.1 q.2.1 q.2.2) ''
        ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) 3 :=
  mem_ansatz_example h 3 ![0, 0, 1, 0] ![0, 1] (by norm_num) fun u ↦ by
    simp [Fin.prod_univ_four, Fin.prod_univ_two]
/-- Realization of `u ↦ discreteCofactor2 u h` in the degree-`3` candidate cofactor family. -/
theorem mem_image_ansatzCofactor_discreteCofactor2 (h : ℝ) :
    (fun u ↦ discreteCofactor2 u h) ∈ (fun q : Bool × (Fin 4 → ℕ) × (Fin 2 → ℕ) ↦
      ansatzCofactor (exampleAnsatzNum h) (exampleAnsatzDen h) q.1 q.2.1 q.2.2) ''
        ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) 3 :=
  mem_ansatz_example h 3 ![1, 0, 0, 0] ![0, 1] (by norm_num) fun u ↦ by
    simp [Fin.prod_univ_four, Fin.prod_univ_two]
/-- Realization of `u ↦ discreteCofactor3 u h` in the degree-`3` candidate cofactor family. -/
theorem mem_image_ansatzCofactor_discreteCofactor3 (h : ℝ) :
    (fun u ↦ discreteCofactor3 u h) ∈ (fun q : Bool × (Fin 4 → ℕ) × (Fin 2 → ℕ) ↦
      ansatzCofactor (exampleAnsatzNum h) (exampleAnsatzDen h) q.1 q.2.1 q.2.2) ''
        ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) 3 :=
  mem_ansatz_example h 3 ![0, 1, 0, 0] ![0, 1] (by norm_num) fun u ↦ by
    simp [Fin.prod_univ_four, Fin.prod_univ_two]
/-- Realization of `u ↦ discreteCofactor4 u h` in the degree-`3` candidate cofactor family. -/
theorem mem_image_ansatzCofactor_discreteCofactor4 (h : ℝ) :
    (fun u ↦ discreteCofactor4 u h) ∈ (fun q : Bool × (Fin 4 → ℕ) × (Fin 2 → ℕ) ↦
      ansatzCofactor (exampleAnsatzNum h) (exampleAnsatzDen h) q.1 q.2.1 q.2.2) ''
        ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) 3 :=
  mem_ansatz_example h 3 ![0, 0, 0, 1] ![1, 1] (by norm_num) fun u ↦ by
    simp [Fin.prod_univ_four, Fin.prod_univ_two]
/-- Realization of `(K₁ K₂ K₃ K₄) / (D₁ D₂⁴)` (Eq. 9) in the degree-`9` ansatz family. -/
theorem mem_image_ansatzCofactor_jacobian (h : ℝ) :
    (fun u ↦ (factorK1 u h * factorK2 u h * factorK3 u h * factorK4 u h) /
      (factorD1 u h * factorD2 u h ^ 4)) ∈
      (fun q : Bool × (Fin 4 → ℕ) × (Fin 2 → ℕ) ↦
        ansatzCofactor (exampleAnsatzNum h) (exampleAnsatzDen h) q.1 q.2.1 q.2.2) ''
          ansatzExponents (exampleAnsatzNum h) (exampleAnsatzDen h) 9 :=
  mem_ansatz_example h 9 ![1, 1, 1, 1] ![1, 4] (by norm_num) fun u ↦ by
    simp [Fin.prod_univ_four, Fin.prod_univ_two, mul_assoc]

/-- Nonsingular regular domain `{ u | factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 }` of Kahan's map for
`exampleQuadraticField` at step size `h`. -/
@[expose] def exampleRegularDomain (h : ℝ) : Set (Fin 3 → ℝ) :=
  { u | factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 }
lemma exampleRegularDomain_def (h : ℝ) :
    exampleRegularDomain h = { u | factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 } := rfl
@[simp, grind =] lemma mem_exampleRegularDomain_iff {h : ℝ} {u : Fin 3 → ℝ} :
    u ∈ exampleRegularDomain h ↔ factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 := Iff.rfl

/-- Openness of `exampleRegularDomain h` for every step size `h : ℝ`. -/
theorem isOpen_exampleRegularDomain (h : ℝ) : IsOpen (exampleRegularDomain h) :=
  isOpen_regularDomain_exampleOde h
/-- Nonemptiness of `exampleRegularDomain h` for every step size `h : ℝ`. -/
theorem nonempty_exampleRegularDomain (h : ℝ) : (exampleRegularDomain h).Nonempty :=
  nonempty_regularDomain_exampleOde h

/-- Pointwise discrete Darboux identity for `darbouxP1` under Kahan's map on `exampleOde`. -/
theorem darbouxP1_kahanMap_eq {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    darbouxP1 (exampleQuadraticField.kahanMap h u) = discreteCofactor1 u h * darbouxP1 u := by
  have h2D2 : 2 * factorD2 u h ≠ 0 := mul_ne_zero two_ne_zero hD2
  rw [darbouxP1_apply, kahanMap_exampleOde_one hD1 hD2, kahanMap_exampleOde_two hD1 hD2,
    discreteCofactor1_apply, darbouxP1_apply]; field_simp [hD2, h2D2]
  simp only [factorK1_def, factorK2_def, factorK3_def, factorD2_def]; ring
/-- Pointwise discrete Darboux identity for `darbouxP2` under Kahan's map on `exampleOde`. -/
theorem darbouxP2_kahanMap_eq {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    darbouxP2 (exampleQuadraticField.kahanMap h u) = discreteCofactor2 u h * darbouxP2 u := by
  have h2D2 : 2 * factorD2 u h ≠ 0 := mul_ne_zero two_ne_zero hD2
  rw [darbouxP2_apply, kahanMap_exampleOde_one hD1 hD2, kahanMap_exampleOde_two hD1 hD2,
    discreteCofactor2_apply, darbouxP2_apply]; field_simp [hD2, h2D2]; ring
/-- Pointwise discrete Darboux identity for `darbouxP3` under Kahan's map on `exampleOde`. -/
theorem darbouxP3_kahanMap_eq {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    darbouxP3 (exampleQuadraticField.kahanMap h u) = discreteCofactor3 u h * darbouxP3 u := by
  rw [darbouxP3_apply, kahanMap_exampleOde_one hD1 hD2, discreteCofactor3_apply, darbouxP3_apply]
  field_simp [hD2]
/-- Pointwise discrete Darboux identity for `darbouxP4` under Kahan's map on `exampleOde`. -/
theorem darbouxP4_kahanMap_eq {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    darbouxP4 (exampleQuadraticField.kahanMap h u) = discreteCofactor4 u h * darbouxP4 u := by
  have h2D2 : 2 * factorD2 u h ≠ 0 := mul_ne_zero two_ne_zero hD2
  have hD12 : factorD1 u h * factorD2 u h ≠ 0 := mul_ne_zero hD1 hD2
  rw [darbouxP4_apply, kahanMap_exampleOde_zero hD1 hD2, kahanMap_exampleOde_one hD1 hD2,
    kahanMap_exampleOde_two hD1 hD2, discreteCofactor4_apply, darbouxP4_apply]
  field_simp [hD1, hD2, h2D2, hD12]
  simp only [factorK1_def, factorK2_def, factorK4_def, factorD1_def, factorD2_def]; ring

/-- `polyP1` is a discrete Darboux polynomial of `exampleQuadraticField.kahanMap h`. -/
theorem isDiscreteDarbouxOn_polyP1 (h : ℝ) :
    IsDiscreteDarbouxOn (exampleQuadraticField.kahanMap h) (exampleRegularDomain h) polyP1
      (fun u ↦ discreteCofactor1 u h) :=
  isDiscreteDarbouxOn_iff.mpr fun _ hu ↦ by simpa using darbouxP1_kahanMap_eq hu.1 hu.2
/-- `polyP2` is a discrete Darboux polynomial of `exampleQuadraticField.kahanMap h`. -/
theorem isDiscreteDarbouxOn_polyP2 (h : ℝ) :
    IsDiscreteDarbouxOn (exampleQuadraticField.kahanMap h) (exampleRegularDomain h) polyP2
      (fun u ↦ discreteCofactor2 u h) :=
  isDiscreteDarbouxOn_iff.mpr fun _ hu ↦ by simpa using darbouxP2_kahanMap_eq hu.1 hu.2
/-- `polyP3` is a discrete Darboux polynomial of `exampleQuadraticField.kahanMap h`. -/
theorem isDiscreteDarbouxOn_polyP3 (h : ℝ) :
    IsDiscreteDarbouxOn (exampleQuadraticField.kahanMap h) (exampleRegularDomain h) polyP3
      (fun u ↦ discreteCofactor3 u h) :=
  isDiscreteDarbouxOn_iff.mpr fun _ hu ↦ by simpa using darbouxP3_kahanMap_eq hu.1 hu.2
/-- `polyP4` is a discrete Darboux polynomial of `exampleQuadraticField.kahanMap h`. -/
theorem isDiscreteDarbouxOn_polyP4 (h : ℝ) :
    IsDiscreteDarbouxOn (exampleQuadraticField.kahanMap h) (exampleRegularDomain h) polyP4
      (fun u ↦ discreteCofactor4 u h) :=
  isDiscreteDarbouxOn_iff.mpr fun _ hu ↦ by simpa using darbouxP4_kahanMap_eq hu.1 hu.2

/-- Membership of `⟨polyP1, polyP1_mem_restrictTotalDegree⟩` in `discreteDarbouxSubmodule`. -/
theorem mem_discreteDarbouxSubmodule_polyP1 (h : ℝ) :
    ⟨polyP1, polyP1_mem_restrictTotalDegree⟩ ∈ discreteDarbouxSubmodule
      (exampleQuadraticField.kahanMap h) (exampleRegularDomain h) (fun u ↦ discreteCofactor1 u h)
      1 :=
  mem_discreteDarbouxSubmodule_iff.mpr (isDiscreteDarbouxOn_iff.mp (isDiscreteDarbouxOn_polyP1 h))
/-- Membership of `⟨polyP2, polyP2_mem_restrictTotalDegree⟩` in `discreteDarbouxSubmodule`. -/
theorem mem_discreteDarbouxSubmodule_polyP2 (h : ℝ) :
    ⟨polyP2, polyP2_mem_restrictTotalDegree⟩ ∈ discreteDarbouxSubmodule
      (exampleQuadraticField.kahanMap h) (exampleRegularDomain h) (fun u ↦ discreteCofactor2 u h)
      1 :=
  mem_discreteDarbouxSubmodule_iff.mpr (isDiscreteDarbouxOn_iff.mp (isDiscreteDarbouxOn_polyP2 h))
/-- Membership of `⟨polyP3, polyP3_mem_restrictTotalDegree⟩` in `discreteDarbouxSubmodule`. -/
theorem mem_discreteDarbouxSubmodule_polyP3 (h : ℝ) :
    ⟨polyP3, polyP3_mem_restrictTotalDegree⟩ ∈ discreteDarbouxSubmodule
      (exampleQuadraticField.kahanMap h) (exampleRegularDomain h) (fun u ↦ discreteCofactor3 u h)
      1 :=
  mem_discreteDarbouxSubmodule_iff.mpr (isDiscreteDarbouxOn_iff.mp (isDiscreteDarbouxOn_polyP3 h))
/-- Membership of `⟨polyP4, polyP4_mem_restrictTotalDegree⟩` in `discreteDarbouxSubmodule`. -/
theorem mem_discreteDarbouxSubmodule_polyP4 (h : ℝ) :
    ⟨polyP4, polyP4_mem_restrictTotalDegree⟩ ∈ discreteDarbouxSubmodule
      (exampleQuadraticField.kahanMap h) (exampleRegularDomain h) (fun u ↦ discreteCofactor4 u h)
      1 :=
  mem_discreteDarbouxSubmodule_iff.mpr (isDiscreteDarbouxOn_iff.mp (isDiscreteDarbouxOn_polyP4 h))

end DiscreteDarbouxExample

/-! ### 2. Continuum Limits of Discrete Cofactors and Continuous Darboux Identities -/

section ContinuumLimitsAndCounterexample

/-- First continuous cofactor polynomial `z` on `Fin 3`. -/
@[expose] def polyCbar1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
lemma polyCbar1_def : polyCbar1 = MvPolynomial.X 2 := rfl
/-- Second continuous cofactor polynomial `z - 3` on `Fin 3`. -/
@[expose] def polyCbar2 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - 3
lemma polyCbar2_def : polyCbar2 = MvPolynomial.X 2 - 3 := rfl
/-- Third continuous cofactor polynomial `z - 1` on `Fin 3`. -/
@[expose] def polyCbar3 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - 1
lemma polyCbar3_def : polyCbar3 = MvPolynomial.X 2 - 1 := rfl
/-- Fourth continuous cofactor polynomial `z - 2` on `Fin 3`. -/
@[expose] def polyCbar4 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - 2
lemma polyCbar4_def : polyCbar4 = MvPolynomial.X 2 - 2 := rfl

/-- First continuous cofactor function `u ↦ u 2` (`z`) associated to `darbouxP1`. -/
@[expose] def contCofactor1 (u : Fin 3 → ℝ) : ℝ := u 2
lemma contCofactor1_def : contCofactor1 = fun u ↦ u 2 := rfl
@[simp, grind =] lemma contCofactor1_apply (u : Fin 3 → ℝ) : contCofactor1 u = u 2 := rfl
/-- Second continuous cofactor function `u ↦ u 2 - 3` (`z - 3`) associated to `darbouxP2`. -/
@[expose] def contCofactor2 (u : Fin 3 → ℝ) : ℝ := u 2 - 3
lemma contCofactor2_def : contCofactor2 = fun u ↦ u 2 - 3 := rfl
@[simp, grind =] lemma contCofactor2_apply (u : Fin 3 → ℝ) : contCofactor2 u = u 2 - 3 := rfl
/-- Third continuous cofactor function `u ↦ u 2 - 1` (`z - 1`) associated to `darbouxP3`. -/
@[expose] def contCofactor3 (u : Fin 3 → ℝ) : ℝ := u 2 - 1
lemma contCofactor3_def : contCofactor3 = fun u ↦ u 2 - 1 := rfl
@[simp, grind =] lemma contCofactor3_apply (u : Fin 3 → ℝ) : contCofactor3 u = u 2 - 1 := rfl
/-- Fourth continuous cofactor function `u ↦ u 2 - 2` (`z - 2`) associated to `darbouxP4`. -/
@[expose] def contCofactor4 (u : Fin 3 → ℝ) : ℝ := u 2 - 2
lemma contCofactor4_def : contCofactor4 = fun u ↦ u 2 - 2 := rfl
@[simp, grind =] lemma contCofactor4_apply (u : Fin 3 → ℝ) : contCofactor4 u = u 2 - 2 := rfl

@[simp, grind =] theorem eval_polyCbar1 (u : Fin 3 → ℝ) :
    MvPolynomial.eval u polyCbar1 = contCofactor1 u := by simp [polyCbar1_def]
@[simp, grind =] theorem eval_polyCbar2 (u : Fin 3 → ℝ) :
    MvPolynomial.eval u polyCbar2 = contCofactor2 u := by simp [polyCbar2_def]
@[simp, grind =] theorem eval_polyCbar3 (u : Fin 3 → ℝ) :
    MvPolynomial.eval u polyCbar3 = contCofactor3 u := by simp [polyCbar3_def]
@[simp, grind =] theorem eval_polyCbar4 (u : Fin 3 → ℝ) :
    MvPolynomial.eval u polyCbar4 = contCofactor4 u := by simp [polyCbar4_def]

/-- Continuity of `contCofactor1`. -/
theorem continuous_contCofactor1 : Continuous contCofactor1 := by rw [contCofactor1_def]; fun_prop
/-- Continuity of `contCofactor2`. -/
theorem continuous_contCofactor2 : Continuous contCofactor2 := by rw [contCofactor2_def]; fun_prop
/-- Continuity of `contCofactor3`. -/
theorem continuous_contCofactor3 : Continuous contCofactor3 := by rw [contCofactor3_def]; fun_prop
/-- Continuity of `contCofactor4`. -/
theorem continuous_contCofactor4 : Continuous contCofactor4 := by rw [contCofactor4_def]; fun_prop

private lemma continuous_factorD1_step (u : Fin 3 → ℝ) :
    Continuous (fun h : ℝ ↦ factorD1 u h) := by simp only [factorD1_def]; fun_prop
private lemma continuous_factorD2_step (u : Fin 3 → ℝ) :
    Continuous (fun h : ℝ ↦ factorD2 u h) := by simp only [factorD2_def]; fun_prop
private lemma eventually_mem_exampleRegularDomain (u : Fin 3 → ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, u ∈ exampleRegularDomain h := by
  filter_upwards [(continuous_factorD1_step u).continuousAt.eventually_ne
    (factorD1_zero u ▸ one_ne_zero), (continuous_factorD2_step u).continuousAt.eventually_ne
    (factorD2_zero u ▸ one_ne_zero)] with _ h1 h2 using ⟨h1, h2⟩

private lemma tendsto_slope_poly {N D : ℝ → ℝ} (Q : ℝ → ℝ) (q₀ : ℝ)
    (hD_cont : Continuous D) (hD0 : D 0 = 1) (hQ_cont : Continuous Q) (hQ0 : Q 0 = q₀)
    (hdiff : ∀ h : ℝ, N h - D h = h * Q h) :
    Tendsto (fun h : ℝ ↦ (N h / D h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 q₀) := by
  have hD_ne : ∀ᶠ h : ℝ in 𝓝 0, D h ≠ 0 :=
    hD_cont.continuousAt.eventually_ne (by rw [hD0]; exact one_ne_zero)
  have hlim : ContinuousAt (fun h : ℝ ↦ Q h / D h) 0 :=
    hQ_cont.continuousAt.div hD_cont.continuousAt (by rw [hD0]; exact one_ne_zero)
  have htend : Tendsto (fun h : ℝ ↦ Q h / D h) (𝓝[≠] (0 : ℝ)) (𝓝 q₀) :=
    ((by rw [hD0, hQ0, div_one] : Q 0 / D 0 = q₀) ▸ hlim.tendsto).mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hD_ne] with h (hh : h ≠ 0) hDh
  field_simp [hh, hDh]; linarith [hdiff h]

/-- Continuum limit `(discreteCofactor1 u h - 1) / h → contCofactor1 u` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_discreteCofactor1_slope (u : Fin 3 → ℝ) :
    Tendsto (fun h : ℝ ↦ (discreteCofactor1 u h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (contCofactor1 u)) :=
  tendsto_slope_poly (fun h ↦ u 2 + h * (-(1 / 2) * u 2 ^ 2 - (1 / 2) * u 1 + (1 / 2) * u 2)) _
    (continuous_factorD2_step u) (factorD2_zero u) (by fun_prop) (by simp) fun h ↦ by
      simp only [factorK3_def, factorD2_def]; ring
/-- Continuum limit `(discreteCofactor2 u h - 1) / h → contCofactor2 u` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_discreteCofactor2_slope (u : Fin 3 → ℝ) :
    Tendsto (fun h : ℝ ↦ (discreteCofactor2 u h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (contCofactor2 u)) :=
  tendsto_slope_poly
    (fun h ↦ (u 2 - 3) + h * (-(1 / 2) * u 2 ^ 2 - (1 / 2) * u 1 + 2 * u 2 - 3 / 2)) _
    (continuous_factorD2_step u) (factorD2_zero u) (by fun_prop) (by simp) fun h ↦ by
      simp only [factorK1_def, factorD2_def]; ring
/-- Continuum limit `(discreteCofactor3 u h - 1) / h → contCofactor3 u` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_discreteCofactor3_slope (u : Fin 3 → ℝ) :
    Tendsto (fun h : ℝ ↦ (discreteCofactor3 u h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (contCofactor3 u)) :=
  tendsto_slope_poly
    (fun h ↦ (u 2 - 1) + h * (-(1 / 2) * u 2 ^ 2 - (1 / 2) * u 1 + u 2 - 3 / 2)) _
    (continuous_factorD2_step u) (factorD2_zero u) (by fun_prop) (by simp) fun h ↦ by
      simp only [factorK2_def, factorD2_def]; ring
/-- Continuum limit `(discreteCofactor4 u h - 1) / h → contCofactor4 u` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_discreteCofactor4_slope (u : Fin 3 → ℝ) :
    Tendsto (fun h : ℝ ↦ (discreteCofactor4 u h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (contCofactor4 u)) :=
  tendsto_slope_poly (fun h ↦ (u 2 - 2) + h * (-u 2 ^ 2 - (1 / 2) * u 1 + (7 / 2) * u 2 - 4) +
      h ^ 2 * ((1 / 4) * u 2 ^ 3 + (1 / 4) * u 1 * u 2 - (5 / 4) * u 2 ^ 2 - (1 / 2) * u 1 +
        (5 / 2) * u 2 - 3 / 2)) _
    ((continuous_factorD1_step u).mul (continuous_factorD2_step u)) (by simp) (by fun_prop)
    (by simp) fun h ↦ by simp only [factorK4_def, factorD1_def, factorD2_def]; ring

/-- Concrete state `![0, 1, 0]` witnessing the cyclic cofactor label permutation at `h = 1`. -/
@[expose] def errataWitnessPoint : Fin 3 → ℝ := ![0, 1, 0]
lemma errataWitnessPoint_def : errataWitnessPoint = ![0, 1, 0] := rfl
@[simp, grind =] lemma errataWitnessPoint_apply (i : Fin 3) :
    errataWitnessPoint i = (![0, 1, 0] : Fin 3 → ℝ) i := rfl

/-- Verification that `(errataWitnessPoint, 1)` simultaneously satisfies all standing regularity,
birationality, Jacobian nonvanishing, and Darboux polynomial nonvanishing hypotheses. -/
theorem errataWitnessPoint_standing_assumptions :
    (1 : ℝ) ≠ 0 ∧
      errataWitnessPoint ∈ exampleRegularDomain 1 ∧
      IsUnit (exampleQuadraticField.kahanMatrix 1 errataWitnessPoint).det ∧
      IsUnit (exampleQuadraticField.kahanMatrix (-1)
        (exampleQuadraticField.kahanMap 1 errataWitnessPoint)).det ∧
      (NumericalAnalysis.jacobianMatrix
        (exampleQuadraticField.kahanMap 1) errataWitnessPoint).det ≠ 0 ∧
      darbouxP1 errataWitnessPoint ≠ 0 ∧
      darbouxP2 errataWitnessPoint ≠ 0 ∧
      darbouxP3 errataWitnessPoint ≠ 0 := by
  have hbirat := birational_regular_witness_exampleOde
  rw [← errataWitnessPoint_def] at hbirat
  have hreg := (isUnit_det_kahanMatrix_exampleOde_iff errataWitnessPoint 1).mp hbirat.1
  refine ⟨one_ne_zero, hreg, hbirat.1, hbirat.2.1, hbirat.2.2.2, ?_, ?_, ?_⟩ <;>
    norm_num [errataWitnessPoint_def]

private lemma kahanMap_errataWitnessPoint :
    exampleQuadraticField.kahanMap 1 errataWitnessPoint = ![1, 1 / 4, -(1 / 4)] := by
  have hD1 : factorD1 errataWitnessPoint 1 ≠ 0 := by norm_num [errataWitnessPoint_def, factorD1_def]
  have hD2 : factorD2 errataWitnessPoint 1 ≠ 0 := by norm_num [errataWitnessPoint_def, factorD2_def]
  rw [kahanMap_exampleOde_eq hD1 hD2]; ext i; fin_cases i <;> norm_num [errataWitnessPoint_def,
    factorK1_def, factorK2_def, factorK4_def, factorD1_def, factorD2_def]

/-- At `errataWitnessPoint` and `h = 1`, `darbouxP1` does not transform with ratio `K₁ / D₂`. -/
theorem darbouxP1_kahanMap_ne_unpermuted :
    darbouxP1 (exampleQuadraticField.kahanMap 1 errataWitnessPoint) ≠
      (factorK1 errataWitnessPoint 1 / factorD2 errataWitnessPoint 1) *
        darbouxP1 errataWitnessPoint := by
  rw [kahanMap_errataWitnessPoint]; norm_num [errataWitnessPoint_def, factorK1_def, factorD2_def]
/-- At `errataWitnessPoint` and `h = 1`, `darbouxP2` does not transform with ratio `K₂ / D₂`. -/
theorem darbouxP2_kahanMap_ne_unpermuted :
    darbouxP2 (exampleQuadraticField.kahanMap 1 errataWitnessPoint) ≠
      (factorK2 errataWitnessPoint 1 / factorD2 errataWitnessPoint 1) *
        darbouxP2 errataWitnessPoint := by
  rw [kahanMap_errataWitnessPoint]; norm_num [errataWitnessPoint_def, factorK2_def, factorD2_def]
/-- At `errataWitnessPoint` and `h = 1`, `darbouxP3` does not transform with ratio `K₃ / D₂`. -/
theorem darbouxP3_kahanMap_ne_unpermuted :
    darbouxP3 (exampleQuadraticField.kahanMap 1 errataWitnessPoint) ≠
      (factorK3 errataWitnessPoint 1 / factorD2 errataWitnessPoint 1) *
        darbouxP3 errataWitnessPoint := by
  rw [kahanMap_errataWitnessPoint]; norm_num [errataWitnessPoint_def, factorK3_def, factorD2_def]

/-- As `h → 0` (`h ≠ 0`), `((K₁ / D₂) - 1) / h` tends to `u 2 - 3 ≠ u 2`. -/
theorem tendsto_unpermuted_cofactor1_slope (u : Fin 3 → ℝ) :
    Tendsto (fun h : ℝ ↦ (factorK1 u h / factorD2 u h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (u 2 - 3)) ∧
      u 2 - 3 ≠ u 2 := ⟨tendsto_discreteCofactor2_slope u, by linarith⟩
/-- As `h → 0` (`h ≠ 0`), `((K₂ / D₂) - 1) / h` tends to `u 2 - 1 ≠ u 2 - 3`. -/
theorem tendsto_unpermuted_cofactor2_slope (u : Fin 3 → ℝ) :
    Tendsto (fun h : ℝ ↦ (factorK2 u h / factorD2 u h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (u 2 - 1)) ∧
      u 2 - 1 ≠ u 2 - 3 := ⟨tendsto_discreteCofactor3_slope u, by linarith⟩
/-- As `h → 0` (`h ≠ 0`), `((K₃ / D₂) - 1) / h` tends to `u 2 ≠ u 2 - 1`. -/
theorem tendsto_unpermuted_cofactor3_slope (u : Fin 3 → ℝ) :
    Tendsto (fun h : ℝ ↦ (factorK3 u h / factorD2 u h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (u 2)) ∧
      u 2 ≠ u 2 - 1 := ⟨tendsto_discreteCofactor1_slope u, by linarith⟩

private lemma lieDeriv_of_poly_discreteCofactor {p cbar : (Fin 3 → ℝ) → ℝ}
    {C : (Fin 3 → ℝ) → ℝ → ℝ} (P : MvPolynomial (Fin 3) ℝ)
    (heval : ∀ y, MvPolynomial.eval y P = p y) {u : Fin 3 → ℝ}
    (hdarb : ∀ h, factorD1 u h ≠ 0 → factorD2 u h ≠ 0 →
      p (exampleQuadraticField.kahanMap h u) = C u h * p u)
    (hC : Tendsto (fun h : ℝ ↦ (C u h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (cbar u))) :
    lieDeriv exampleOde p u = cbar u * p u := by
  have hp : ContDiff ℝ 1 p := by
    rw [show p = fun y ↦ MvPolynomial.eval y P from funext fun y ↦ (heval y).symm]
    exact (analyticOnNhd_mvPolynomial_eval P).contDiff.of_le le_top
  exact lieDeriv_eq_of_discreteDarboux_tendsto (C := fun h v ↦ C v h)
    (Filter.Eventually.of_forall fun y ↦ hp.differentiable one_ne_zero y)
    (hp.continuous_fderiv one_ne_zero).continuousAt
    (by simpa only [← exampleOde_def] using tendsto_kahanMap_slope_zero exampleQuadraticField u)
    (by filter_upwards [nhdsWithin_le_nhds (eventually_mem_exampleRegularDomain u)] with h hu
        exact hdarb h hu.1 hu.2) hC

/-- Orbital Lie derivative identity for `darbouxP1` deduced from Kahan's discretization. -/
theorem lieDeriv_darbouxP1 (u : Fin 3 → ℝ) :
    lieDeriv exampleOde darbouxP1 u = contCofactor1 u * darbouxP1 u :=
  lieDeriv_of_poly_discreteCofactor polyP1 eval_polyP1 (fun _ ↦ darbouxP1_kahanMap_eq)
    (tendsto_discreteCofactor1_slope u)
/-- Orbital Lie derivative identity for `darbouxP2` deduced from Kahan's discretization. -/
theorem lieDeriv_darbouxP2 (u : Fin 3 → ℝ) :
    lieDeriv exampleOde darbouxP2 u = contCofactor2 u * darbouxP2 u :=
  lieDeriv_of_poly_discreteCofactor polyP2 eval_polyP2 (fun _ ↦ darbouxP2_kahanMap_eq)
    (tendsto_discreteCofactor2_slope u)
/-- Orbital Lie derivative identity for `darbouxP3` deduced from Kahan's discretization. -/
theorem lieDeriv_darbouxP3 (u : Fin 3 → ℝ) :
    lieDeriv exampleOde darbouxP3 u = contCofactor3 u * darbouxP3 u :=
  lieDeriv_of_poly_discreteCofactor polyP3 eval_polyP3 (fun _ ↦ darbouxP3_kahanMap_eq)
    (tendsto_discreteCofactor3_slope u)
/-- Orbital Lie derivative identity for `darbouxP4` deduced from Kahan's discretization. -/
theorem lieDeriv_darbouxP4 (u : Fin 3 → ℝ) :
    lieDeriv exampleOde darbouxP4 u = contCofactor4 u * darbouxP4 u :=
  lieDeriv_of_poly_discreteCofactor polyP4 eval_polyP4 (fun _ ↦ darbouxP4_kahanMap_eq)
    (tendsto_discreteCofactor4_slope u)

/-- Global `IsContinuousDarbouxOn` property of `darbouxP1` for `exampleOde`. -/
theorem isContinuousDarbouxOn_darbouxP1 :
    IsContinuousDarbouxOn exampleOde Set.univ darbouxP1 contCofactor1 :=
  isContinuousDarbouxOn_iff.mpr fun u _ ↦ ⟨differentiable_darbouxP1 u, lieDeriv_darbouxP1 u⟩
/-- Global `IsContinuousDarbouxOn` property of `darbouxP2` for `exampleOde`. -/
theorem isContinuousDarbouxOn_darbouxP2 :
    IsContinuousDarbouxOn exampleOde Set.univ darbouxP2 contCofactor2 :=
  isContinuousDarbouxOn_iff.mpr fun u _ ↦ ⟨differentiable_darbouxP2 u, lieDeriv_darbouxP2 u⟩
/-- Global `IsContinuousDarbouxOn` property of `darbouxP3` for `exampleOde`. -/
theorem isContinuousDarbouxOn_darbouxP3 :
    IsContinuousDarbouxOn exampleOde Set.univ darbouxP3 contCofactor3 :=
  isContinuousDarbouxOn_iff.mpr fun u _ ↦ ⟨differentiable_darbouxP3 u, lieDeriv_darbouxP3 u⟩
/-- Global `IsContinuousDarbouxOn` property of `darbouxP4` for `exampleOde`. -/
theorem isContinuousDarbouxOn_darbouxP4 :
    IsContinuousDarbouxOn exampleOde Set.univ darbouxP4 contCofactor4 :=
  isContinuousDarbouxOn_iff.mpr fun u _ ↦ ⟨differentiable_darbouxP4 u, lieDeriv_darbouxP4 u⟩

private lemma pderiv_X_fin3 (i j : Fin 3) :
    MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) =
      if j = i then 1 else 0 := by fin_cases i <;> fin_cases j <;> simp

/-- Algebraic polynomial Darboux identity for `polyP1` along `examplePolyField`. -/
theorem isContinuousDarbouxPoly_polyP1 :
    IsContinuousDarbouxPoly examplePolyField polyP1 polyCbar1 := by
  have h3 : (3 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 3 := rfl
  rw [isContinuousDarbouxPoly_iff, polyLieDeriv_apply, Fin.sum_univ_three]
  simp only [examplePolyField_zero, examplePolyField_one, examplePolyField_two, polyP1_def,
    polyCbar1_def, h3, map_sub, MvPolynomial.pderiv_C, pderiv_X_fin3]; norm_num; ring
/-- Algebraic polynomial Darboux identity for `polyP2` along `examplePolyField`. -/
theorem isContinuousDarbouxPoly_polyP2 :
    IsContinuousDarbouxPoly examplePolyField polyP2 polyCbar2 := by
  have h2 : (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 := rfl
  rw [isContinuousDarbouxPoly_iff, polyLieDeriv_apply, Fin.sum_univ_three]
  simp only [examplePolyField_zero, examplePolyField_one, examplePolyField_two, polyP2_def,
    polyCbar2_def, h2, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, pderiv_X_fin3]
  simp only [← h2]; norm_num; ring
/-- Algebraic polynomial Darboux identity for `polyP3` along `examplePolyField`. -/
theorem isContinuousDarbouxPoly_polyP3 :
    IsContinuousDarbouxPoly examplePolyField polyP3 polyCbar3 := by
  rw [isContinuousDarbouxPoly_iff, polyLieDeriv_apply, Fin.sum_univ_three]
  simp only [examplePolyField_zero, examplePolyField_one, examplePolyField_two, polyP3_def,
    polyCbar3_def, pderiv_X_fin3]; norm_num; ring
/-- Algebraic polynomial Darboux identity for `polyP4` along `examplePolyField`. -/
theorem isContinuousDarbouxPoly_polyP4 :
    IsContinuousDarbouxPoly examplePolyField polyP4 polyCbar4 := by
  rw [isContinuousDarbouxPoly_iff, polyLieDeriv_apply, Fin.sum_univ_three]
  simp only [examplePolyField_zero, examplePolyField_one, examplePolyField_two, polyP4_def,
    polyCbar4_def, map_add, map_sub, MvPolynomial.pderiv_one, pderiv_X_fin3]; norm_num; ring

/-- First constant cofactor difference `contCofactor1 u - contCofactor2 u = 3`. -/
theorem contCofactor1_sub_contCofactor2 (u : Fin 3 →
    ℝ) : contCofactor1 u - contCofactor2 u = 3 := by
  simp only [contCofactor1_apply, contCofactor2_apply]; ring
/-- Second constant cofactor difference `contCofactor1 u - contCofactor3 u = 1`. -/
theorem contCofactor1_sub_contCofactor3 (u : Fin 3 →
    ℝ) : contCofactor1 u - contCofactor3 u = 1 := by
  simp only [contCofactor1_apply, contCofactor3_apply]; ring
/-- Third constant cofactor difference `contCofactor1 u - contCofactor4 u = 2`. -/
theorem contCofactor1_sub_contCofactor4 (u : Fin 3 →
    ℝ) : contCofactor1 u - contCofactor4 u = 2 := by
  simp only [contCofactor1_apply, contCofactor4_apply]; ring

end ContinuumLimitsAndCounterexample

end

end Papers.arxiv_2104_05951
