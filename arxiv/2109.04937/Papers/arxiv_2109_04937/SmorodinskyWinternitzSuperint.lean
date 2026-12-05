module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.SmorodinskyWinternitz

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Maximal Superintegrability of the Conformal 3D Smorodinsky–Winternitz System

Formalization under standard Lean axioms of Proposition 2 from Section 2.2 of Cariñena, Rañada,
and Santander (`arXiv:2109.04937v1`): the conformally Euclidean 3D Smorodinsky–Winternitz caged
oscillator `hamSWMuOn` is maximally superintegrable on `swDomain lam` with base involutive triple
$(K_{1\lambda}, K_{2\lambda}, K_{3\lambda})$ and any pair $(K_{Ja}, K_{Jb})$ ($a \neq b$) of
$\lambda$-independent angular-momentum integrals.

Functional independence on a dense open subset of `swDomain lam` is proved by restricting the
$5 \times 5$ Jacobian matrix along the momentum ray
$z(t) = ((\varepsilon,\varepsilon,\varepsilon), t(1, 2, 3))$ inside the positive octant,
evaluating the weighted leading-coefficient determinant near $\varepsilon = 0$, and propagating
regularity across all eight octants via coordinate sign reflections `signReflect` and
real-analyticity (`C^ω`).

## Main declarations

- **Angular-momentum integral pairs**: `swKJVec`, `swAngularPair`, `swAngularPair12`,
  `swAngularPair23`, `swAngularPair31`.
- **Proposition 2 (maximal superintegrability)**: `prop2_isMaximallySuperintegrable_pair`,
  `prop2_isMaximallySuperintegrable`, `prop2_isMaximallySuperintegrable_23`,
  `prop2_isMaximallySuperintegrable_31`.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### Angular-momentum integral pairs on `swDomain lam` -/

section AngularPairs

/-- Vector of the three `λ`-independent angular-momentum integrals `(K_{J1}, K_{J2}, K_{J3})`. -/
def swKJVec (k₂ k₃ k₄ : ℝ) : Fin 3 → Phase3 → ℝ :=
  ![swKJ1 k₃ k₄, swKJ2 k₂ k₄, swKJ3 k₂ k₃]

/-- Definitional formula for `swKJVec`. -/
theorem swKJVec_def (k₂ k₃ k₄ : ℝ) :
    swKJVec k₂ k₃ k₄ = ![swKJ1 k₃ k₄, swKJ2 k₂ k₄, swKJ3 k₂ k₃] := by rfl

/-- Zero-th entry of `swKJVec` is `swKJ1`. -/
@[simp, grind =]
theorem swKJVec_zero (k₂ k₃ k₄ : ℝ) : swKJVec k₂ k₃ k₄ 0 = swKJ1 k₃ k₄ := by rfl

/-- First entry of `swKJVec` is `swKJ2`. -/
@[simp, grind =]
theorem swKJVec_one (k₂ k₃ k₄ : ℝ) : swKJVec k₂ k₃ k₄ 1 = swKJ2 k₂ k₄ := by rfl

/-- Second entry of `swKJVec` is `swKJ3`. -/
@[simp, grind =]
theorem swKJVec_two (k₂ k₃ k₄ : ℝ) : swKJVec k₂ k₃ k₄ 2 = swKJ3 k₂ k₃ := by rfl

/-- Pair of angular-momentum integrals `(K_{Ja}, K_{Jb})` restricted to `swDomain lam`. -/
def swAngularPair (k₂ k₃ k₄ lam : ℝ) (a b : Fin 3) (z : swDomain lam) : Fin 2 → ℝ :=
  ![swKJVec k₂ k₃ k₄ a z.1, swKJVec k₂ k₃ k₄ b z.1]

/-- Definitional formula for `swAngularPair`. -/
theorem swAngularPair_def (k₂ k₃ k₄ lam : ℝ) (a b : Fin 3) (z : swDomain lam) :
    swAngularPair k₂ k₃ k₄ lam a b z = ![swKJVec k₂ k₃ k₄ a z.1, swKJVec k₂ k₃ k₄ b z.1] := by
  rfl

/-- Zero-th coordinate of `swAngularPair`. -/
@[simp, grind =]
theorem swAngularPair_zero (k₂ k₃ k₄ lam : ℝ) (a b : Fin 3) (z : swDomain lam) :
    swAngularPair k₂ k₃ k₄ lam a b z 0 = swKJVec k₂ k₃ k₄ a z.1 := by rfl

/-- First coordinate of `swAngularPair`. -/
@[simp, grind =]
theorem swAngularPair_one (k₂ k₃ k₄ lam : ℝ) (a b : Fin 3) (z : swDomain lam) :
    swAngularPair k₂ k₃ k₄ lam a b z 1 = swKJVec k₂ k₃ k₄ b z.1 := by rfl

/-- First pair `(K_{J1}, K_{J2})` of angular-momentum integrals on `swDomain lam`. -/
def swAngularPair12 (k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) : Fin 2 → ℝ :=
  swAngularPair k₂ k₃ k₄ lam 0 1 z

/-- Identification of `swAngularPair12` with `swAngularPair ... 0 1`. -/
theorem swAngularPair12_def (k₂ k₃ k₄ lam : ℝ) :
    swAngularPair12 k₂ k₃ k₄ lam = swAngularPair k₂ k₃ k₄ lam 0 1 := by rfl

/-- Zero-th coordinate of `swAngularPair12`. -/
@[simp, grind =]
theorem swAngularPair12_zero (k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) :
    swAngularPair12 k₂ k₃ k₄ lam z 0 = swKJ1 k₃ k₄ z.1 := by rfl

/-- First coordinate of `swAngularPair12`. -/
@[simp, grind =]
theorem swAngularPair12_one (k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) :
    swAngularPair12 k₂ k₃ k₄ lam z 1 = swKJ2 k₂ k₄ z.1 := by rfl

/-- Second pair `(K_{J2}, K_{J3})` of angular-momentum integrals on `swDomain lam`. -/
def swAngularPair23 (k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) : Fin 2 → ℝ :=
  swAngularPair k₂ k₃ k₄ lam 1 2 z

/-- Identification of `swAngularPair23` with `swAngularPair ... 1 2`. -/
theorem swAngularPair23_def (k₂ k₃ k₄ lam : ℝ) :
    swAngularPair23 k₂ k₃ k₄ lam = swAngularPair k₂ k₃ k₄ lam 1 2 := by rfl

/-- Zero-th coordinate of `swAngularPair23`. -/
@[simp, grind =]
theorem swAngularPair23_zero (k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) :
    swAngularPair23 k₂ k₃ k₄ lam z 0 = swKJ2 k₂ k₄ z.1 := by rfl

/-- First coordinate of `swAngularPair23`. -/
@[simp, grind =]
theorem swAngularPair23_one (k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) :
    swAngularPair23 k₂ k₃ k₄ lam z 1 = swKJ3 k₂ k₃ z.1 := by rfl

/-- Third pair `(K_{J3}, K_{J1})` of angular-momentum integrals on `swDomain lam`. -/
def swAngularPair31 (k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) : Fin 2 → ℝ :=
  swAngularPair k₂ k₃ k₄ lam 2 0 z

/-- Identification of `swAngularPair31` with `swAngularPair ... 2 0`. -/
theorem swAngularPair31_def (k₂ k₃ k₄ lam : ℝ) :
    swAngularPair31 k₂ k₃ k₄ lam = swAngularPair k₂ k₃ k₄ lam 2 0 := by rfl

/-- Zero-th coordinate of `swAngularPair31`. -/
@[simp, grind =]
theorem swAngularPair31_zero (k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) :
    swAngularPair31 k₂ k₃ k₄ lam z 0 = swKJ3 k₂ k₃ z.1 := by rfl

/-- First coordinate of `swAngularPair31`. -/
@[simp, grind =]
theorem swAngularPair31_one (k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) :
    swAngularPair31 k₂ k₃ k₄ lam z 1 = swKJ1 k₃ k₄ z.1 := by rfl

end AngularPairs

/-! ### Weighted-degree Jacobian determinant along a positive-octant momentum ray -/

section WeightedJacobian

private def swAngPairIdx : Fin 3 → Fin 3 × Fin 3 := ![(1, 2), (0, 2), (0, 1)]

private lemma swKJVec_eq_centrifugalAng (k₂ k₃ k₄ : ℝ) (c : Fin 3) :
    swKJVec k₂ k₃ k₄ c =
      centrifugalAng (swAngPairIdx c).1 (swAngPairIdx c).2
        (swCoupling k₂ k₃ k₄ (swAngPairIdx c).1)
        (swCoupling k₂ k₃ k₄ (swAngPairIdx c).2) := by
  fin_cases c
  · simpa [swAngPairIdx] using swKJ1_eq_centrifugalAng k₃ k₄
  · simpa [swAngPairIdx] using swKJ2_eq_centrifugalAng k₂ k₄
  · simpa [swAngPairIdx] using swKJ3_eq_centrifugalAng k₂ k₃

private lemma det_fin5_upper_diag (p q r₀ r₁ r₂ s t u₀ u₁ u₂ : ℝ) :
    (Matrix.of ![![0, 0, 2, 0, 0], ![0, 0, 0, 4, 0], ![0, 0, 0, 0, 6],
      ![p, q, r₀, r₁, r₂], ![s, t, u₀, u₁, u₂]]).det = 48 * (p * t - q * s) := by
  let M5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![![0, 0, 2, 0, 0], ![0, 0, 0, 4, 0],
    ![0, 0, 0, 0, 6], ![p, q, r₀, r₁, r₂], ![s, t, u₀, u₁, u₂]]
  let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 4, 0], ![0, 0, 0, 6], ![p, q, r₁, r₂], ![s, t, u₁, u₂]]
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 6], ![p, q, r₂], ![s, t, u₂]]
  have h54 : M5.submatrix Fin.succ (Fin.succAbove 2) = M4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h43 : M4.submatrix Fin.succ (Fin.succAbove 2) = M3 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hd5 : M5.det = 2 * M4.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]; simp [M5, h54]
  have hd4 : M4.det = 4 * M3.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp [M4, h43]
  have hd3 : M3.det = 6 * (p * t - q * s) := by
    rw [Matrix.det_fin_three]; dsimp [M3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  change M5.det = _
  rw [hd5, hd4, hd3]; ring

private def swStdQuadRow (u : ℝ) (i : Fin 3) : Fin 5 → ℝ :=
  ![28 * u * ((1 - 3 * u) * (if i = 0 then 1 else 0) + u) / (1 - 3 * u) ^ 2,
    28 * u * ((1 - 3 * u) * (if i = 1 then 1 else 0) + u) / (1 - 3 * u) ^ 2,
    2 * (1 * (if i = 0 then 1 else 0) + (u / (1 - 3 * u)) * 1),
    2 * (2 * (if i = 1 then 1 else 0) + (u / (1 - 3 * u)) * 2),
    2 * (3 * (if i = 2 then 1 else 0) + (u / (1 - 3 * u)) * 3)]

private def swStdAngRow : Fin 3 → Fin 5 → ℝ
  | 0 => ![0, 6, 0, -2, 2]
  | 1 => ![12, 0, -4, 0, 4]
  | 2 => ![4, -2, -2, 2, 0]

private def swStdLeadMatrix (a b : Fin 3) (u : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![swStdQuadRow u 0, swStdQuadRow u 1, swStdQuadRow u 2, swStdAngRow a, swStdAngRow b]

private lemma swStdLeadMatrix_det_zero_ne_zero (a b : Fin 3) (hab : a ≠ b) :
    (swStdLeadMatrix a b 0).det ≠ 0 := by
  have hmat : swStdLeadMatrix a b 0 =
      Matrix.of ![![0, 0, 2, 0, 0], ![0, 0, 0, 4, 0], ![0, 0, 0, 0, 6],
        ![swStdAngRow a 0, swStdAngRow a 1, swStdAngRow a 2, swStdAngRow a 3, swStdAngRow a 4],
        ![swStdAngRow b 0, swStdAngRow b 1, swStdAngRow b 2, swStdAngRow b 3,
          swStdAngRow b 4]] := by
    ext r col
    fin_cases r <;> fin_cases col <;> simp [swStdLeadMatrix, swStdQuadRow] <;> norm_num
  rw [hmat, det_fin5_upper_diag]
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · norm_num [swStdAngRow]
  · norm_num [swStdAngRow]
  · norm_num [swStdAngRow]
  · exact absurd rfl hab
  · norm_num [swStdAngRow]
  · norm_num [swStdAngRow]
  · norm_num [swStdAngRow]
  · exact absurd rfl hab

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun u ↦ ∑ i ∈ s, f i u) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun u ↦ ∏ i ∈ s, f i u) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_swStdLeadMatrix_entry (a b : Fin 3) (r col : Fin 5) :
    ContinuousAt (fun u ↦ swStdLeadMatrix a b u r col) 0 := by
  match r, col with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 =>
    dsimp [swStdLeadMatrix, swStdQuadRow]; fun_prop (disch := norm_num)
  | 3, _ | 4, _ =>
    dsimp [swStdLeadMatrix]; exact continuousAt_const

private lemma continuousAt_swStdLeadMatrix_det (a b : Fin 3) :
    ContinuousAt (fun u ↦ (swStdLeadMatrix a b u).det) 0 := by
  simp only [Matrix.det_apply']
  refine continuousAt_finset_sum' Finset.univ _ 0 fun σ _ ↦
    ContinuousAt.mul continuousAt_const ?_
  exact continuousAt_finset_prod' Finset.univ _ 0 fun r _ ↦
    continuousAt_swStdLeadMatrix_entry a b (σ r) r

private lemma exists_pos_eps_swStdLeadMatrix (lam : ℝ) (a b : Fin 3) (hab : a ≠ b) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - 3 * lam * ε ^ 2 ∧
      (swStdLeadMatrix a b (lam * ε ^ 2)).det ≠ 0 := by
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < 1 - 3 * u :=
    ContinuousAt.eventually_lt continuousAt_const
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt (by norm_num)
  have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), (swStdLeadMatrix a b u).det ≠ 0 :=
    (continuousAt_swStdLeadMatrix_det a b).eventually_ne
      (swStdLeadMatrix_det_zero_ne_zero a b hab)
  have hcomp : ∀ᶠ ε in 𝓝 (0 : ℝ),
      0 < 1 - 3 * lam * ε ^ 2 ∧ (swStdLeadMatrix a b (lam * ε ^ 2)).det ≠ 0 := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ lam * ε ^ 2) 0 :=
      continuousAt_const.mul (continuousAt_id.pow 2)
    have hlim : Filter.Tendsto (fun ε : ℝ ↦ lam * ε ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto
    filter_upwards [hlim (h1.and h2)] with ε hε
    simpa [mul_assoc] using hε
  have hmem : {ε : ℝ | 0 < 1 - 3 * lam * ε ^ 2 ∧
      (swStdLeadMatrix a b (lam * ε ^ 2)).det ≠ 0} ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds hcomp
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))).nonempty_of_mem (inter_mem hmem self_mem_nhdsWithin)
  exact ⟨ε, hε_pos, hε_mem.1, hε_mem.2⟩

private def swRayVel : Fin 3 → ℝ := ![1, 2, 3]

private def swRayQuadRow (k₁ k₂ k₃ k₄ lam ε : ℝ) (i : Fin 3) : Fin 5 → Polynomial ℝ :=
  let D : ℝ := 1 - 3 * lam * ε ^ 2
  let μ₀ : ℝ := D⁻¹
  let V₀ : ℝ := k₁ * (3 * ε ^ 2) + (k₂ + k₃ + k₄) / ε ^ 2
  let c : Fin 3 → ℝ := swCoupling k₂ k₃ k₄
  let qEntry : Fin 3 → Polynomial ℝ := fun j ↦
    Polynomial.C (28 * lam * ε * μ₀ * (if i = j then 1 else 0) +
        28 * lam ^ 2 * ε ^ 3 * μ₀ ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C ((if i = j then 4 * k₁ * ε - 4 * c i / ε ^ 3 else 0) +
        (if i = j then 4 * lam * ε else 0) * (μ₀ * V₀) +
        (2 * lam * ε ^ 2) * (μ₀ * (2 * k₁ * ε - 2 * c j / ε ^ 3) +
          V₀ * (2 * lam * ε * μ₀ ^ 2)))
  let pEntry : Fin 3 → Polynomial ℝ := fun m ↦
    Polynomial.C (2 * swRayVel m * (if i = m then 1 else 0) +
      2 * lam * ε ^ 2 * μ₀ * swRayVel m) * Polynomial.X
  ![qEntry 0, qEntry 1, pEntry 0, pEntry 1, pEntry 2]

private def swRayAngRow (k₂ k₃ k₄ ε : ℝ) : Fin 3 → Fin 5 → Polynomial ℝ
  | 0 => ![0,
      Polynomial.C (6 * ε) * Polynomial.X ^ 2 + Polynomial.C (4 * (k₄ - k₃) / ε),
      0, Polynomial.C (-2 * ε ^ 2) * Polynomial.X, Polynomial.C (2 * ε ^ 2) * Polynomial.X]
  | 1 => ![Polynomial.C (12 * ε) * Polynomial.X ^ 2 + Polynomial.C (4 * (k₄ - k₂) / ε),
      0, Polynomial.C (-4 * ε ^ 2) * Polynomial.X, 0, Polynomial.C (4 * ε ^ 2) * Polynomial.X]
  | 2 => ![Polynomial.C (4 * ε) * Polynomial.X ^ 2 + Polynomial.C (4 * (k₃ - k₂) / ε),
      Polynomial.C (-2 * ε) * Polynomial.X ^ 2 + Polynomial.C (4 * (k₂ - k₃) / ε),
      Polynomial.C (-2 * ε ^ 2) * Polynomial.X, Polynomial.C (2 * ε ^ 2) * Polynomial.X, 0]

private def swRayPolyMatrix (k₁ k₂ k₃ k₄ lam ε : ℝ) (a b : Fin 3) :
    Matrix (Fin 5) (Fin 5) (Polynomial ℝ) :=
  Matrix.of ![swRayQuadRow k₁ k₂ k₃ k₄ lam ε 0,
    swRayQuadRow k₁ k₂ k₃ k₄ lam ε 1,
    swRayQuadRow k₁ k₂ k₃ k₄ lam ε 2,
    swRayAngRow k₂ k₃ k₄ ε a,
    swRayAngRow k₂ k₃ k₄ ε b]

private lemma coeff_quad_two (A B : ℝ) :
    (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B).coeff 2 = A := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]; simp

private lemma coeff_lin_one (A : ℝ) :
    (Polynomial.C A * Polynomial.X).coeff 1 = A := by
  rw [Polynomial.coeff_C_mul_X]; simp

private lemma coeff_quad_gt_two (A B : ℝ) {k : ℕ} (hk : 2 < k) :
    (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B).coeff k = 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  simp [Nat.ne_of_gt hk, Nat.ne_of_gt (lt_trans (by omega : 0 < 2) hk)]

private lemma coeff_lin_gt_one (A : ℝ) {k : ℕ} (hk : 1 < k) :
    (Polynomial.C A * Polynomial.X).coeff k = 0 := by
  rw [Polynomial.coeff_C_mul_X]; simp [Nat.ne_of_gt hk]

private lemma swRayPolyMatrix_deg (k₁ k₂ k₃ k₄ lam ε : ℝ) (a b : Fin 3) :
    let cDeg : Fin 5 → ℕ := ![2, 2, 1, 1, 1]
    ∀ r col k, (0 : ℕ) + cDeg col < k →
      (swRayPolyMatrix k₁ k₂ k₃ k₄ lam ε a b r col).coeff k = 0 := by
  intro cDeg r col k hk
  rw [zero_add] at hk
  match r, col with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 =>
    dsimp only [swRayPolyMatrix, swRayQuadRow]; exact coeff_quad_gt_two _ _ hk
  | 0, 2 | 0, 3 | 0, 4 | 1, 2 | 1, 3 | 1, 4 | 2, 2 | 2, 3 | 2, 4 =>
    dsimp only [swRayPolyMatrix, swRayQuadRow]; exact coeff_lin_gt_one _ hk
  | 3, 0 | 3, 1 =>
    match a with
    | 0 | 1 | 2 =>
      dsimp only [swRayPolyMatrix, swRayAngRow]
      first | exact Polynomial.coeff_zero _ | exact coeff_quad_gt_two _ _ hk
  | 3, 2 | 3, 3 | 3, 4 =>
    match a with
    | 0 | 1 | 2 =>
      dsimp only [swRayPolyMatrix, swRayAngRow]
      first | exact Polynomial.coeff_zero _ | exact coeff_lin_gt_one _ hk
  | 4, 0 | 4, 1 =>
    match b with
    | 0 | 1 | 2 =>
      dsimp only [swRayPolyMatrix, swRayAngRow]
      first | exact Polynomial.coeff_zero _ | exact coeff_quad_gt_two _ _ hk
  | 4, 2 | 4, 3 | 4, 4 =>
    match b with
    | 0 | 1 | 2 =>
      dsimp only [swRayPolyMatrix, swRayAngRow]
      first | exact Polynomial.coeff_zero _ | exact coeff_lin_gt_one _ hk

private lemma swRayQuadRow_lead_coeff (k₁ k₂ k₃ k₄ lam ε : ℝ) (hε : 0 < ε)
    (hball : 0 < 1 - 3 * lam * ε ^ 2) (i : Fin 3) (col : Fin 5) :
    let cDeg : Fin 5 → ℕ := ![2, 2, 1, 1, 1]
    let colScale : Fin 5 → ℝ := ![1, 1, ε, ε, ε]
    (swRayQuadRow k₁ k₂ k₃ k₄ lam ε i col).coeff (cDeg col) =
      ε⁻¹ * colScale col * swStdQuadRow (lam * ε ^ 2) i col := by
  intro cDeg colScale
  have hden : 1 - 3 * lam * ε ^ 2 ≠ 0 := hball.ne'
  have hden' : 1 - 3 * (lam * ε ^ 2) ≠ 0 := by linarith
  match col with
  | 0 | 1 =>
    dsimp [swRayQuadRow, swStdQuadRow, cDeg, colScale]
    rw [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    simp only [↓reduceIte, Nat.reduceEqDiff, add_zero]
    field_simp [hε.ne', hden, hden']
  | 2 | 3 | 4 =>
    dsimp [swRayQuadRow, swStdQuadRow, swRayVel, cDeg, colScale]
    rw [coeff_lin_one]; field_simp [hε.ne', hden, hden']

private lemma swRayAngRow_lead_coeff (k₂ k₃ k₄ ε : ℝ) (c : Fin 3) (col : Fin 5) :
    let cDeg : Fin 5 → ℕ := ![2, 2, 1, 1, 1]
    let colScale : Fin 5 → ℝ := ![1, 1, ε, ε, ε]
    (swRayAngRow k₂ k₃ k₄ ε c col).coeff (cDeg col) =
      ε * colScale col * swStdAngRow c col := by
  intro cDeg colScale
  match c, col with
  | 0, 0 | 0, 2 | 1, 1 | 1, 3 | 2, 4 => simp [swRayAngRow, swStdAngRow]
  | 0, 1 | 1, 0 | 2, 0 | 2, 1 =>
    dsimp [swRayAngRow, swStdAngRow, cDeg, colScale]
    rw [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    simp only [↓reduceIte, Nat.reduceEqDiff, add_zero]
    ring
  | 0, 3 | 0, 4 | 1, 2 | 1, 4 | 2, 2 | 2, 3 =>
    dsimp [swRayAngRow, swStdAngRow, cDeg, colScale]; rw [coeff_lin_one]; ring

private lemma swRayPolyMatrix_lead_det_ne_zero (k₁ k₂ k₃ k₄ lam ε : ℝ) (a b : Fin 3)
    (hε : 0 < ε) (hball : 0 < 1 - 3 * lam * ε ^ 2)
    (hstd : (swStdLeadMatrix a b (lam * ε ^ 2)).det ≠ 0) :
    let cDeg : Fin 5 → ℕ := ![2, 2, 1, 1, 1]
    (Matrix.of fun r col ↦
      (swRayPolyMatrix k₁ k₂ k₃ k₄ lam ε a b r col).coeff (0 + cDeg col)).det ≠ 0 := by
  intro cDeg
  let rowScale : Fin 5 → ℝ := ![ε⁻¹, ε⁻¹, ε⁻¹, ε, ε]
  let colScale : Fin 5 → ℝ := ![1, 1, ε, ε, ε]
  have hentry : (Matrix.of fun r col ↦
      (swRayPolyMatrix k₁ k₂ k₃ k₄ lam ε a b r col).coeff (0 + cDeg col)) =
      Matrix.of fun r col ↦
        rowScale r * colScale col * swStdLeadMatrix a b (lam * ε ^ 2) r col := by
    ext r col
    simp only [Matrix.of_apply, zero_add]
    fin_cases r
    · exact swRayQuadRow_lead_coeff k₁ k₂ k₃ k₄ lam ε hε hball 0 col
    · exact swRayQuadRow_lead_coeff k₁ k₂ k₃ k₄ lam ε hε hball 1 col
    · exact swRayQuadRow_lead_coeff k₁ k₂ k₃ k₄ lam ε hε hball 2 col
    · exact swRayAngRow_lead_coeff k₂ k₃ k₄ ε a col
    · exact swRayAngRow_lead_coeff k₂ k₃ k₄ ε b col
  rw [hentry, det_mul_row_col rowScale colScale (swStdLeadMatrix a b (lam * ε ^ 2))]
  have hr_ne : (∏ i : Fin 5, rowScale i) ≠ 0 := by
    rw [Fin.prod_univ_five]; simp [rowScale, hε.ne']
  have hc_ne : (∏ j : Fin 5, colScale j) ≠ 0 := by
    rw [Fin.prod_univ_five]; simp [colScale, hε.ne']
  exact mul_ne_zero (mul_ne_zero hr_ne hc_ne) hstd

private lemma rayPoint_mem_swOctant (lam ε t : ℝ) (hε : 0 < ε)
    (hball : 0 < 1 - 3 * lam * ε ^ 2) :
    ((!₂[ε, ε, ε], t • !₂[1, 2, 3]) : Phase3) ∈ swOctant lam (fun _ ↦ true) := by
  rw [mem_swOctant_iff]
  refine ⟨fun i ↦ ?_, by rw [norm_sq_diag_e3]; linarith⟩
  fin_cases i <;> simpa using hε

private lemma rayPoint_coord_fst (ε t : ℝ) (i : Fin 3) :
    ((!₂[ε, ε, ε], t • !₂[1, 2, 3]) : Phase3).1 i = ε := by
  fin_cases i <;> rfl

private lemma rayPoint_coord_snd (ε t : ℝ) (i : Fin 3) :
    ((!₂[ε, ε, ε], t • !₂[1, 2, 3]) : Phase3).2 i = t * swRayVel i := by
  fin_cases i <;> simp [swRayVel]

private lemma rayPoint_norm_sq_snd (ε t : ℝ) :
    ‖((!₂[ε, ε, ε], t • !₂[1, 2, 3]) : Phase3).2‖ ^ 2 = 14 * t ^ 2 := by
  rw [norm_sq_eq_coords]; simp; ring

private lemma fderiv_swQuad_q_ray (k₁ k₂ k₃ k₄ lam ε t : ℝ) (hε : 0 < ε)
    (hball : 0 < 1 - 3 * lam * ε ^ 2) (i j : Fin 3) :
    let zt : Phase3 := (!₂[ε, ε, ε], t • !₂[1, 2, 3])
    let μ₀ : ℝ := (1 - 3 * lam * ε ^ 2)⁻¹
    let V₀ : ℝ := k₁ * (3 * ε ^ 2) + (k₂ + k₃ + k₄) / ε ^ 2
    let c : Fin 3 → ℝ := swCoupling k₂ k₃ k₄
    fderiv ℝ (swQuad i k₁ (c i) lam (hamSWMu k₁ k₂ k₃ k₄ lam)) zt (e3 j, 0) =
      (28 * lam * ε * μ₀ * (if i = j then 1 else 0) + 28 * lam ^ 2 * ε ^ 3 * μ₀ ^ 2) * t ^ 2 +
        ((if i = j then 4 * k₁ * ε - 4 * c i / ε ^ 3 else 0) +
          (if i = j then 4 * lam * ε else 0) * (μ₀ * V₀) +
          (2 * lam * ε ^ 2) * (μ₀ * (2 * k₁ * ε - 2 * c j / ε ^ 3) +
            V₀ * (2 * lam * ε * μ₀ ^ 2))) := by
  intro zt μ₀ V₀ c
  have hdom : zt ∈ swDomain lam :=
    swOctant_subset_swDomain lam _ (rayPoint_mem_swOctant lam ε t hε hball)
  have hHμ := hasFDerivAt_hamSWMu k₁ k₂ k₃ k₄ lam hdom
  rw [(hasFDerivAt_swQuad i k₁ (c i) lam (swDomain_coord_ne_zero hdom i) hHμ).fderiv]
  have hnorm1 : ‖zt.1‖ ^ 2 = 3 * ε ^ 2 := norm_sq_diag_e3 ε
  have hnorm2 : ‖zt.2‖ ^ 2 = 14 * t ^ 2 := rayPoint_norm_sq_snd ε t
  have hμ_val : swMu lam zt = μ₀ := by rw [swMu_apply, hnorm1]; dsimp only [μ₀]; ring_nf
  have hH_val : hamSW k₁ k₂ k₃ k₄ zt = 7 * t ^ 2 + V₀ := by
    rw [hamSW_apply, hnorm1, hnorm2, rayPoint_coord_fst ε t 0, rayPoint_coord_fst ε t 1,
      rayPoint_coord_fst ε t 2]
    dsimp only [V₀]; ring
  have hHμ_val : hamSWMu k₁ k₂ k₃ k₄ lam zt = μ₀ * (7 * t ^ 2 + V₀) := by
    rw [hamSWMu_apply, hμ_val, hH_val]
  have hqi : zt.1 i = ε := rayPoint_coord_fst ε t i
  have hqj : zt.1 j = ε := rayPoint_coord_fst ε t j
  have heij : ⟪e3 i, e3 j⟫ = if i = j then 1 else 0 := by rw [inner_e3_left, e3_apply]
  have hgrad : ⟪hamSWGradQ k₁ k₂ k₃ k₄ zt, e3 j⟫ = 2 * k₁ * ε - 2 * c j / ε ^ 3 := by
    rw [inner_e3_right, hamSWGradQ_apply, hqj]
  have hzq : ⟪zt.1, e3 j⟫ = ε := by rw [inner_e3_right, hqj]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, add_zero,
    inner_add_left, inner_smul_left, conj_trivial, heij, hgrad, hzq, hqi, hμ_val, hH_val, hHμ_val]
  by_cases hij : i = j <;> simp [hij] <;> ring

private lemma fderiv_swQuad_p_ray (k₁ k₂ k₃ k₄ lam ε t : ℝ) (hε : 0 < ε)
    (hball : 0 < 1 - 3 * lam * ε ^ 2) (i m : Fin 3) :
    let zt : Phase3 := (!₂[ε, ε, ε], t • !₂[1, 2, 3])
    let μ₀ : ℝ := (1 - 3 * lam * ε ^ 2)⁻¹
    let c : Fin 3 → ℝ := swCoupling k₂ k₃ k₄
    fderiv ℝ (swQuad i k₁ (c i) lam (hamSWMu k₁ k₂ k₃ k₄ lam)) zt (0, e3 m) =
      (2 * swRayVel m * (if i = m then 1 else 0) + 2 * lam * ε ^ 2 * μ₀ * swRayVel m) * t := by
  intro zt μ₀ c
  have hdom : zt ∈ swDomain lam :=
    swOctant_subset_swDomain lam _ (rayPoint_mem_swOctant lam ε t hε hball)
  have hHμ := hasFDerivAt_hamSWMu k₁ k₂ k₃ k₄ lam hdom
  rw [(hasFDerivAt_swQuad i k₁ (c i) lam (swDomain_coord_ne_zero hdom i) hHμ).fderiv]
  have hμ_val : swMu lam zt = μ₀ := by
    rw [swMu_apply, norm_sq_diag_e3]; dsimp only [μ₀]; ring_nf
  have hqi : zt.1 i = ε := rayPoint_coord_fst ε t i
  have hpi : zt.2 i = t * swRayVel i := rayPoint_coord_snd ε t i
  have hpm : zt.2 m = t * swRayVel m := rayPoint_coord_snd ε t m
  have heim : ⟪e3 i, e3 m⟫ = if i = m then 1 else 0 := by rw [inner_e3_left, e3_apply]
  have hzp : ⟪zt.2, e3 m⟫ = t * swRayVel m := by rw [inner_e3_right, hpm]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, zero_add,
    inner_add_left, inner_smul_left, conj_trivial, heim, hzp, hqi, hpi, hμ_val]
  by_cases him : i = m
  · subst him; simp; ring
  · simp [him]; ring

private lemma fderiv_centrifugalAng_q_ray (a b j : Fin 3) (c_a c_b ε t : ℝ) (hε : 0 < ε) :
    let zt : Phase3 := (!₂[ε, ε, ε], t • !₂[1, 2, 3])
    fderiv ℝ (centrifugalAng a b c_a c_b) zt (e3 j, 0) =
      (2 * (swRayVel b - swRayVel a) * swRayVel b * ε * t ^ 2 + 4 * (c_b - c_a) / ε) *
          (if a = j then 1 else 0) +
        (-2 * (swRayVel b - swRayVel a) * swRayVel a * ε * t ^ 2 + 4 * (c_a - c_b) / ε) *
          (if b = j then 1 else 0) := by
  intro zt
  have ha : zt.1 a ≠ 0 := by rw [rayPoint_coord_fst]; exact hε.ne'
  have hb : zt.1 b ≠ 0 := by rw [rayPoint_coord_fst]; exact hε.ne'
  rw [(hasFDerivAt_centrifugalAng a b c_a c_b ha hb).fderiv]
  have hqa : zt.1 a = ε := rayPoint_coord_fst ε t a
  have hqb : zt.1 b = ε := rayPoint_coord_fst ε t b
  have hpa : zt.2 a = t * swRayVel a := rayPoint_coord_snd ε t a
  have hpb : zt.2 b = t * swRayVel b := rayPoint_coord_snd ε t b
  have heaj : ⟪e3 a, e3 j⟫ = if a = j then 1 else 0 := by rw [inner_e3_left, e3_apply]
  have hebj : ⟪e3 b, e3 j⟫ = if b = j then 1 else 0 := by rw [inner_e3_left, e3_apply]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, add_zero,
    inner_add_left, inner_smul_left, conj_trivial, heaj, hebj, hqa, hqb, hpa, hpb]
  field_simp [hε.ne']; ring

private lemma fderiv_centrifugalAng_p_ray (a b m : Fin 3) (c_a c_b ε t : ℝ) (hε : 0 < ε) :
    let zt : Phase3 := (!₂[ε, ε, ε], t • !₂[1, 2, 3])
    fderiv ℝ (centrifugalAng a b c_a c_b) zt (0, e3 m) =
      (-2 * (swRayVel b - swRayVel a) * ε ^ 2 * t) * (if a = m then 1 else 0) +
        (2 * (swRayVel b - swRayVel a) * ε ^ 2 * t) * (if b = m then 1 else 0) := by
  intro zt
  have ha : zt.1 a ≠ 0 := by rw [rayPoint_coord_fst]; exact hε.ne'
  have hb : zt.1 b ≠ 0 := by rw [rayPoint_coord_fst]; exact hε.ne'
  rw [(hasFDerivAt_centrifugalAng a b c_a c_b ha hb).fderiv]
  have hqa : zt.1 a = ε := rayPoint_coord_fst ε t a
  have hqb : zt.1 b = ε := rayPoint_coord_fst ε t b
  have hpa : zt.2 a = t * swRayVel a := rayPoint_coord_snd ε t a
  have hpb : zt.2 b = t * swRayVel b := rayPoint_coord_snd ε t b
  have heam : ⟪e3 a, e3 m⟫ = if a = m then 1 else 0 := by rw [inner_e3_left, e3_apply]
  have hebm : ⟪e3 b, e3 m⟫ = if b = m then 1 else 0 := by rw [inner_e3_left, e3_apply]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, zero_add,
    inner_add_left, inner_smul_left, conj_trivial, heam, hebm, hqa, hqb, hpa, hpb]
  ring

private lemma swRayQuadRow_eval (k₁ k₂ k₃ k₄ lam ε t : ℝ) (hε : 0 < ε)
    (hball : 0 < 1 - 3 * lam * ε ^ 2) (i : Fin 3) (col : Fin 5) :
    let zt : Phase3 := (!₂[ε, ε, ε], t • !₂[1, 2, 3])
    let w : Fin 5 → Phase3 := ![(e3 0, 0), (e3 1, 0), (0, e3 0), (0, e3 1), (0, e3 2)]
    (swRayQuadRow k₁ k₂ k₃ k₄ lam ε i col).eval t =
      fderiv ℝ (swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam))
        zt (w col) := by
  intro zt w
  fin_cases col
  · simpa [swRayQuadRow, w] using (fderiv_swQuad_q_ray k₁ k₂ k₃ k₄ lam ε t hε hball i 0).symm
  · simpa [swRayQuadRow, w] using (fderiv_swQuad_q_ray k₁ k₂ k₃ k₄ lam ε t hε hball i 1).symm
  · simpa [swRayQuadRow, w] using (fderiv_swQuad_p_ray k₁ k₂ k₃ k₄ lam ε t hε hball i 0).symm
  · simpa [swRayQuadRow, w] using (fderiv_swQuad_p_ray k₁ k₂ k₃ k₄ lam ε t hε hball i 1).symm
  · simpa [swRayQuadRow, w] using (fderiv_swQuad_p_ray k₁ k₂ k₃ k₄ lam ε t hε hball i 2).symm

private lemma swRayAngRow_eval (k₂ k₃ k₄ ε t : ℝ) (hε : 0 < ε) (c : Fin 3) (col : Fin 5) :
    let zt : Phase3 := (!₂[ε, ε, ε], t • !₂[1, 2, 3])
    let w : Fin 5 → Phase3 := ![(e3 0, 0), (e3 1, 0), (0, e3 0), (0, e3 1), (0, e3 2)]
    (swRayAngRow k₂ k₃ k₄ ε c col).eval t = fderiv ℝ (swKJVec k₂ k₃ k₄ c) zt (w col) := by
  intro zt w
  rw [swKJVec_eq_centrifugalAng]
  match col with
  | 0 =>
    change _ = fderiv ℝ _ zt (e3 0, 0)
    rw [fderiv_centrifugalAng_q_ray _ _ 0 _ _ ε t hε]
    match c with
    | 0 | 1 | 2 =>
      dsimp [swRayAngRow, swAngPairIdx, swRayVel]
      simp only [swCoupling_zero, swCoupling_one, swCoupling_two, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_zero]
      ring
  | 1 =>
    change _ = fderiv ℝ _ zt (e3 1, 0)
    rw [fderiv_centrifugalAng_q_ray _ _ 1 _ _ ε t hε]
    match c with
    | 0 | 1 | 2 =>
      dsimp [swRayAngRow, swAngPairIdx, swRayVel]
      simp only [swCoupling_zero, swCoupling_one, swCoupling_two, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_zero]
      ring
  | 2 =>
    change _ = fderiv ℝ _ zt (0, e3 0)
    rw [fderiv_centrifugalAng_p_ray _ _ 0 _ _ ε t hε]
    match c with
    | 0 | 1 | 2 =>
      dsimp [swRayAngRow, swAngPairIdx, swRayVel]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
      ring
  | 3 =>
    change _ = fderiv ℝ _ zt (0, e3 1)
    rw [fderiv_centrifugalAng_p_ray _ _ 1 _ _ ε t hε]
    match c with
    | 0 | 1 | 2 =>
      dsimp [swRayAngRow, swAngPairIdx, swRayVel]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
      ring
  | 4 =>
    change _ = fderiv ℝ _ zt (0, e3 2)
    rw [fderiv_centrifugalAng_p_ray _ _ 2 _ _ ε t hε]
    match c with
    | 0 | 1 | 2 =>
      dsimp [swRayAngRow, swAngPairIdx, swRayVel]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
      ring

private lemma swRayPolyMatrix_eval (k₁ k₂ k₃ k₄ lam ε : ℝ) (a b : Fin 3)
    (hε : 0 < ε) (hball : 0 < 1 - 3 * lam * ε ^ 2) (t : ℝ) :
    let Hμ := hamSWMu k₁ k₂ k₃ k₄ lam
    let F₀ : Phase3 → Fin 5 → ℝ := fun z ↦ ![
      swK1Lam k₁ k₂ lam Hμ z,
      swK2Lam k₁ k₃ lam Hμ z,
      swK3Lam k₁ k₄ lam Hμ z,
      swKJVec k₂ k₃ k₄ a z,
      swKJVec k₂ k₃ k₄ b z]
    let zt : Phase3 := (!₂[ε, ε, ε], t • !₂[1, 2, 3])
    let w : Fin 5 → Phase3 := ![(e3 0, 0), (e3 1, 0), (0, e3 0), (0, e3 1), (0, e3 2)]
    zt ∈ swOctant lam (fun _ ↦ true) ∧
      ∀ r col : Fin 5,
        (swRayPolyMatrix k₁ k₂ k₃ k₄ lam ε a b r col).eval t = fderiv ℝ F₀ zt (w col) r := by
  intro Hμ F₀ zt w
  have hzt_oct : zt ∈ swOctant lam (fun _ ↦ true) := rayPoint_mem_swOctant lam ε t hε hball
  refine ⟨hzt_oct, fun r col ↦ ?_⟩
  have hzt_dom : zt ∈ swDomain lam := swOctant_subset_swDomain lam _ hzt_oct
  have hHμ := hasFDerivAt_hamSWMu k₁ k₂ k₃ k₄ lam hzt_dom
  have hF₀_diff : ∀ s : Fin 5, DifferentiableAt ℝ (fun z ↦ F₀ z s) zt := fun s ↦ by
    match s with
    | 0 =>
      change DifferentiableAt ℝ (swK1Lam k₁ k₂ lam Hμ) zt
      rw [swK1Lam_def]
      exact (hasFDerivAt_swQuad 0 k₁ k₂ lam
        (swDomain_coord_ne_zero hzt_dom 0) hHμ).differentiableAt
    | 1 =>
      change DifferentiableAt ℝ (swK2Lam k₁ k₃ lam Hμ) zt
      rw [swK2Lam_def]
      exact (hasFDerivAt_swQuad 1 k₁ k₃ lam
        (swDomain_coord_ne_zero hzt_dom 1) hHμ).differentiableAt
    | 2 =>
      change DifferentiableAt ℝ (swK3Lam k₁ k₄ lam Hμ) zt
      rw [swK3Lam_def]
      exact (hasFDerivAt_swQuad 2 k₁ k₄ lam
        (swDomain_coord_ne_zero hzt_dom 2) hHμ).differentiableAt
    | 3 =>
      change DifferentiableAt ℝ (swKJVec k₂ k₃ k₄ a) zt
      rw [swKJVec_eq_centrifugalAng]
      exact (hasFDerivAt_centrifugalAng _ _ _ _
        (swDomain_coord_ne_zero hzt_dom _) (swDomain_coord_ne_zero hzt_dom _)).differentiableAt
    | 4 =>
      change DifferentiableAt ℝ (swKJVec k₂ k₃ k₄ b) zt
      rw [swKJVec_eq_centrifugalAng]
      exact (hasFDerivAt_centrifugalAng _ _ _ _
        (swDomain_coord_ne_zero hzt_dom _) (swDomain_coord_ne_zero hzt_dom _)).differentiableAt
  rw [fderiv_pi hF₀_diff, ContinuousLinearMap.pi_apply]
  fin_cases r
  · simpa [swRayPolyMatrix, F₀, swK1Lam_def] using
      swRayQuadRow_eval k₁ k₂ k₃ k₄ lam ε t hε hball 0 col
  · simpa [swRayPolyMatrix, F₀, swK2Lam_def] using
      swRayQuadRow_eval k₁ k₂ k₃ k₄ lam ε t hε hball 1 col
  · simpa [swRayPolyMatrix, F₀, swK3Lam_def] using
      swRayQuadRow_eval k₁ k₂ k₃ k₄ lam ε t hε hball 2 col
  · simpa [swRayPolyMatrix, F₀] using swRayAngRow_eval k₂ k₃ k₄ ε t hε a col
  · simpa [swRayPolyMatrix, F₀] using swRayAngRow_eval k₂ k₃ k₄ ε t hε b col

end WeightedJacobian

/-! ### Proposition 2: maximal superintegrability of the conformal SW system -/

section Proposition2

/-- **Proposition 2 (general pair form).** On `swDomain lam`, the conformally Euclidean
Smorodinsky–Winternitz Hamiltonian `hamSWMuOn` is maximally superintegrable with base involutive
triple `(K_{1λ}, K_{2λ}, K_{3λ})` and any pair `(K_{Ja}, K_{Jb})` (`a ≠ b`) of angular-momentum
integrals. -/
theorem prop2_isMaximallySuperintegrable_pair (k₁ k₂ k₃ k₄ lam : ℝ) (a b : Fin 3) (hab : a ≠ b) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (swDomain lam))
      (hamSWMuOn k₁ k₂ k₃ k₄ lam)
      (swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam)
      (swAngularPair k₂ k₃ k₄ lam a b) := by
  let Hμ := hamSWMu k₁ k₂ k₃ k₄ lam
  let F := swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam
  let G := swAngularPair k₂ k₃ k₄ lam a b
  have hG_smooth : ContMDiff 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 2 → ℝ) ∞ G := by
    have hcd : ContDiffOn ℝ ω
        (fun z : Phase3 ↦ ![swKJVec k₂ k₃ k₄ a z, swKJVec k₂ k₃ k₄ b z]) (swDomain lam) := by
      rw [contDiffOn_pi]
      intro idx
      fin_cases idx
      · change ContDiffOn ℝ ω (swKJVec k₂ k₃ k₄ a) (swDomain lam)
        rw [swKJVec_eq_centrifugalAng]
        exact contDiffOn_centrifugalAng_swDomain _ _ _ _ lam
      · change ContDiffOn ℝ ω (swKJVec k₂ k₃ k₄ b) (swDomain lam)
        rw [swKJVec_eq_centrifugalAng]
        exact contDiffOn_centrifugalAng_swDomain _ _ _ _ lam
    exact contMDiff_on_open hcd
  have hG_int : ∀ idx : Fin 2,
      (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).IsFirstIntegral
        (hamSWMuOn k₁ k₂ k₃ k₄ lam) (G · idx) := by
    intro idx
    have hsub : ∀ c : Fin 3,
        (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).IsFirstIntegral
          (hamSWMuOn k₁ k₂ k₃ k₄ lam) (Set.domRestrict (swDomain lam) (swKJVec k₂ k₃ k₄ c)) :=
      fun c ↦ by
        fin_cases c
        · exact isFirstIntegral_swKJ1 k₁ k₂ k₃ k₄ lam
        · exact isFirstIntegral_swKJ2 k₁ k₂ k₃ k₄ lam
        · exact isFirstIntegral_swKJ3 k₁ k₂ k₃ k₄ lam
    fin_cases idx
    · exact hsub a
    · exact hsub b
  have hdense : Dense {z : swDomain lam |
      TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ)
        (Dynamics.joinIntegrals F G) z} := by
    let Φ₀ : Phase3 → Fin 5 → ℝ := fun z ↦ ![
      swK1Lam k₁ k₂ lam Hμ z,
      swK2Lam k₁ k₃ lam Hμ z,
      swK3Lam k₁ k₄ lam Hμ z,
      swKJVec k₂ k₃ k₄ a z,
      swKJVec k₂ k₃ k₄ b z]
    let Φ : swDomain lam → Fin 5 → ℝ := fun z ↦ Φ₀ z.1
    have hΦ₀_cd : ContDiffOn ℝ ω Φ₀ (swDomain lam) := by
      rw [contDiffOn_pi]
      intro r
      match r with
      | 0 =>
        change ContDiffOn ℝ ω (swK1Lam k₁ k₂ lam Hμ) (swDomain lam)
        rw [swK1Lam_def]
        exact contDiffOn_swQuad 0 k₁ k₂ lam (contDiffOn_hamSWMu k₁ k₂ k₃ k₄ lam)
      | 1 =>
        change ContDiffOn ℝ ω (swK2Lam k₁ k₃ lam Hμ) (swDomain lam)
        rw [swK2Lam_def]
        exact contDiffOn_swQuad 1 k₁ k₃ lam (contDiffOn_hamSWMu k₁ k₂ k₃ k₄ lam)
      | 2 =>
        change ContDiffOn ℝ ω (swK3Lam k₁ k₄ lam Hμ) (swDomain lam)
        rw [swK3Lam_def]
        exact contDiffOn_swQuad 2 k₁ k₄ lam (contDiffOn_hamSWMu k₁ k₂ k₃ k₄ lam)
      | 3 =>
        change ContDiffOn ℝ ω (swKJVec k₂ k₃ k₄ a) (swDomain lam)
        rw [swKJVec_eq_centrifugalAng]
        exact contDiffOn_centrifugalAng_swDomain _ _ _ _ lam
      | 4 =>
        change ContDiffOn ℝ ω (swKJVec k₂ k₃ k₄ b) (swDomain lam)
        rw [swKJVec_eq_centrifugalAng]
        exact contDiffOn_centrifugalAng_swDomain _ _ _ _ lam
    obtain ⟨ε, hε, hball, hstd⟩ := exists_pos_eps_swStdLeadMatrix lam a b hab
    let M := swRayPolyMatrix k₁ k₂ k₃ k₄ lam ε a b
    let cDeg : Fin 5 → ℕ := ![2, 2, 1, 1, 1]
    obtain ⟨t, ht⟩ := Dynamics.exists_eval_det_ne_zero_of_weighted_lead_det_ne_zero
      5 (fun _ ↦ 0) cDeg M (swRayPolyMatrix_deg k₁ k₂ k₃ k₄ lam ε a b)
      (swRayPolyMatrix_lead_det_ne_zero k₁ k₂ k₃ k₄ lam ε a b hε hball hstd)
    obtain ⟨hzt_oct, heval⟩ := swRayPolyMatrix_eval k₁ k₂ k₃ k₄ lam ε a b hε hball t
    let zt : Phase3 := (!₂[ε, ε, ε], t • !₂[1, 2, 3])
    let w : Fin 5 → Phase3 := ![(e3 0, 0), (e3 1, 0), (0, e3 0), (0, e3 1), (0, e3 2)]
    have hdet_pos : Matrix.det (fun r col ↦ fderiv ℝ Φ₀ zt (w col) r) ≠ 0 := by
      have hmat : (fun r col ↦ fderiv ℝ Φ₀ zt (w col) r) = M.map (Polynomial.evalRingHom t) := by
        ext r col; exact (heval r col).symm
      rw [hmat]; exact ht
    have hΦ_cov : ∀ (b₀ : Fin 3 → Bool) (z : Phase3) (r : Fin 5),
        Φ₀ (signReflect b₀ z) r = (1 : ℝ) * Φ₀ z r := by
      intro b₀ z r
      rw [one_mul]
      have hKJ_inv : ∀ c : Fin 3,
          swKJVec k₂ k₃ k₄ c (signReflect b₀ z) = swKJVec k₂ k₃ k₄ c z := fun c ↦ by
        rw [swKJVec_eq_centrifugalAng, centrifugalAng_signReflect]
      fin_cases r
      · simpa [Φ₀, swK1Lam_apply] using swQuad_signReflect k₁ k₂ k₃ k₄ lam b₀ z 0
      · simpa [Φ₀, swK2Lam_apply] using swQuad_signReflect k₁ k₂ k₃ k₄ lam b₀ z 1
      · simpa [Φ₀, swK3Lam_apply] using swQuad_signReflect k₁ k₂ k₃ k₄ lam b₀ z 2
      · exact hKJ_inv a
      · exact hKJ_inv b
    let wScale : (Fin 3 → Bool) → Fin 5 → ℝ := fun b₀ ↦
      ![signCoord b₀ 0, signCoord b₀ 1, signCoord b₀ 0, signCoord b₀ 1, signCoord b₀ 2]
    have hw_eq : ∀ (b₀ : Fin 3 → Bool) (col : Fin 5),
        w col = wScale b₀ col • signReflect b₀ (w col) := by
      intro b₀ col
      fin_cases col
      · exact signReflect_fst_e3 b₀ 0
      · exact signReflect_fst_e3 b₀ 1
      · exact signReflect_snd_e3 b₀ 0
      · exact signReflect_snd_e3 b₀ 1
      · exact signReflect_snd_e3 b₀ 2
    have hw_ne : ∀ (b₀ : Fin 3 → Bool) (col : Fin 5), wScale b₀ col ≠ 0 := by
      intro b₀ col; fin_cases col <;> simp [wScale, signCoord_ne_zero]
    have hΦ_dense : Dense {z : swDomain lam |
        TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) Φ z} := by
      refine Dynamics.dense_setOf_isRegularPoint_of_analytic (swDomain lam) Φ₀ hΦ₀_cd Φ
        (fun _ ↦ rfl) w (swOctant lam) (isOpen_swOctant lam) (isPreconnected_swOctant lam)
        (swOctant_subset_swDomain lam) (swDomain_subset_iUnion_swOctant lam) ?_
      intro b₀
      rw [swOctant_def]
      exact signReflect_fderiv_det_ne_zero (Ω := swDomain lam)
        (P := fun q : E3 ↦ 0 < 1 - lam * ‖q‖ ^ 2) Φ₀ hΦ₀_cd
        (fun b ↦ by rw [← swOctant_def]; exact swOctant_subset_swDomain lam b)
        (fun b z hz ↦ by rw [signReflect_norm_sq_fst]; exact (mem_octantPhaseSet_iff.mp hz).2)
        (fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero) hΦ_cov w wScale hw_eq hw_ne
        (by rwa [← swOctant_def]) hdet_pos b₀
    let eIdx : Fin 5 ≃ Fin 3 ⊕ Fin 2 :=
      { toFun := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1]
        invFun := Sum.elim ![0, 1, 2] ![3, 4]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with i | j <;> [fin_cases i; fin_cases j] <;> rfl }
    let L : (Fin 5 → ℝ) ≃L[ℝ] (Fin 3 ⊕ Fin 2 → ℝ) :=
      LinearEquiv.toContinuousLinearEquiv (LinearEquiv.funCongrLeft ℝ ℝ eIdx.symm)
    have hjoin : Dynamics.joinIntegrals F G = L ∘ Φ := by
      ext z s
      rcases s with i | j <;> [fin_cases i; fin_cases j] <;>
        simp [L, eIdx, Φ, Φ₀, F, G, Hμ, swInvolutiveIntegrals_apply]
    refine hΦ_dense.mono fun z hz ↦ ?_
    rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff] at hz ⊢
    have hΦ_md : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) Φ z :=
      (contMDiff_on_open hΦ₀_cd).mdifferentiableAt (by simp)
    have hL_md : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ) L (Φ z) :=
      L.differentiableAt.mdifferentiableAt
    rw [hjoin, mfderiv_comp z hL_md hΦ_md, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
    exact L.surjective.comp hz
  exact {
    integrable := isIntegrableSystem_swQuad k₁ k₂ k₃ k₄ lam
    contMDiff_hamiltonian := contMDiff_hamSWMuOn k₁ k₂ k₃ k₄ lam
    isFirstIntegral_involutive := fun i ↦ by
      have hi : (fun y : swDomain lam ↦ F y i) =
          Set.domRestrict (swDomain lam)
            (swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam)) :=
        funext fun y ↦ swInvolutiveIntegrals_apply k₁ k₂ k₃ k₄ lam y i
      rw [hi]; exact isFirstIntegral_swQuad k₁ k₂ k₃ k₄ lam i
    contMDiff_additional := hG_smooth
    isFirstIntegral_additional := hG_int
    dense_setOf_isRegularPoint := hdense
    card_additional_pos := by simp
    card_sum_eq := by simp
  }

/-- **Proposition 2 (canonical `(K_{J1}, K_{J2})` pair).** The conformally Euclidean
Smorodinsky–Winternitz system `hamSWMuOn` is maximally superintegrable on `swDomain lam` with
involutive triple `(K_{1λ}, K_{2λ}, K_{3λ})` and additional integrals `(K_{J1}, K_{J2})`. -/
theorem prop2_isMaximallySuperintegrable (k₁ k₂ k₃ k₄ lam : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (swDomain lam))
      (hamSWMuOn k₁ k₂ k₃ k₄ lam)
      (swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam)
      (swAngularPair12 k₂ k₃ k₄ lam) :=
  prop2_isMaximallySuperintegrable_pair k₁ k₂ k₃ k₄ lam 0 1 (by decide)

/-- **Proposition 2 (`(K_{J2}, K_{J3})` pair variant).** The conformally Euclidean
Smorodinsky–Winternitz system `hamSWMuOn` is maximally superintegrable on `swDomain lam` with
involutive triple `(K_{1λ}, K_{2λ}, K_{3λ})` and additional integrals `(K_{J2}, K_{J3})`. -/
theorem prop2_isMaximallySuperintegrable_23 (k₁ k₂ k₃ k₄ lam : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (swDomain lam))
      (hamSWMuOn k₁ k₂ k₃ k₄ lam)
      (swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam)
      (swAngularPair23 k₂ k₃ k₄ lam) :=
  prop2_isMaximallySuperintegrable_pair k₁ k₂ k₃ k₄ lam 1 2 (by decide)

/-- **Proposition 2 (`(K_{J3}, K_{J1})` pair variant).** The conformally Euclidean
Smorodinsky–Winternitz system `hamSWMuOn` is maximally superintegrable on `swDomain lam` with
involutive triple `(K_{1λ}, K_{2λ}, K_{3λ})` and additional integrals `(K_{J3}, K_{J1})`. -/
theorem prop2_isMaximallySuperintegrable_31 (k₁ k₂ k₃ k₄ lam : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (swDomain lam))
      (hamSWMuOn k₁ k₂ k₃ k₄ lam)
      (swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam)
      (swAngularPair31 k₂ k₃ k₄ lam) :=
  prop2_isMaximallySuperintegrable_pair k₁ k₂ k₃ k₄ lam 2 0 (by decide)

end Proposition2

end Papers.arxiv_2109_04937

end
