module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2101_12520.NeumannQ1Basis
public import Papers.arxiv_2101_12520.WestergaardElasticity
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 2D Vector Plane-Strain $Q_1$ Finite Elements and Westergaard Boundary Tractions

Shared unconstrained Neumann 2D vector plane-strain $Q_1$ finite-element infrastructure for
Sections 4.1 (`\ref{xKpcyU}`) and 4.2 (`\ref{Y3wM39}`) of Pandolfi, Weinberg, and Ortiz
(`arXiv:2101.12520v1`, `eigenphase.tex`, lines 483--492 and 593--605) under standard Lean axioms:

1. **2D vector plane-strain $Q_1$ elasticity (`PlaneStrainQ1Elasticity`)**:
   vector displacement interpolation `q1DispCellEval`, gradient `q1DispCellJacobian`, symmetric
   strain `q1DispCellStrain` (`TauCeti.PDE.symmStrainMat`), weighted elastic energy
   `q1PlaneStrainElasticEnergy` (`planeStrainEnergyDensity`), assembled stiffness matrix
   `q1PlaneStrainStiffness2D`, exact quadratic-form identity, rigid-motion kernel elimination via
   3-DOF isostatic pinning `IsoDispDOF`, and strict positive definiteness
   `posDef_q1PlaneStrainPinnedStiffness2D`.
2. **Westergaard Neumann boundary traction work (`WestergaardBoundaryTractions`)**:
   exact four-edge boundary integral `q1WestergaardTractionWork` against `westergaardStress` and
   nodal load vector `q1WestergaardTractionVec`.
3. **Quadratic subproblem minimization (`QuadraticSubproblems`)**:
   `quadraticEnergy` and unique global minimization `quadraticEnergy_le_of_mulVec_eq` for
   `PosDef` linear systems.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12520

open Complex Matrix Set intervalIntegral
open scoped InnerProductSpace Matrix.Norms.Frobenius

private noncomputable abbrev nd (x₀ h : ℝ) (k : ℕ) : ℝ := Matrix.gridNode1D x₀ h k
private abbrev seg (x₀ h : ℝ) (k : ℕ) : Set ℝ := Icc (nd x₀ h k) (nd x₀ h (k + 1))
private abbrev box (x₀ h : ℝ) (k l : ℕ) : Set (ℝ × ℝ) := seg x₀ h k ×ˢ seg x₀ h l

/-! ### 1. Integration and Summation Helpers -/

section Helpers

private lemma cont_finset_sum {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    [TopologicalSpace α] (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  fun_prop

private lemma int_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  suffices ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) MeasureTheory.volume a b ∧
        (∫ x in a..b, ∑ i ∈ t, f i x) = ∑ i ∈ t, ∫ x in a..b, f i x from (this s hf).2
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; exact ⟨by simp, by simp⟩
  | insert i t hi ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
    have hi' := ht i (Finset.mem_insert_self _ _)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi'.add h1, (integral_add hi' h1).trans (by rw [h2])⟩

private lemma sum_ijk_to_kij {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) : (∑ i, ∑ j, ∑ k, F i j k) = ∑ k, ∑ i, ∑ j, F i j k :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_swap_2x2 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  (sum_ijk_to_kij fun a b c ↦ ∑ d, F a b c d).trans
    (Finset.sum_congr rfl fun _ _ ↦ sum_ijk_to_kij fun a b d ↦ F a b _ d)

private lemma sum_prod_mul_int2 {ι : Type*} [Fintype ι] (a b c d : ℝ) (v : ι → ℝ)
    (G : ι → ι → ℝ → ℝ → ℝ) :
    (∑ p, ∑ q, v p * ((∫ x in a..b, ∫ y in c..d, G p q x y) * v q)) =
      ∑ pq : ι × ι, ∫ x in a..b, ∫ y in c..d, (v pq.1 * v pq.2) * G pq.1 pq.2 x y := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show ∀ I : ℝ, v p * (I * v q) = (v p * v q) * I from fun _ ↦ by ring, ← integral_const_mul]
  congr 1; ext x; rw [← integral_const_mul]

private lemma continuousOn_intervalIntegral_box {F : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, F x y) (Icc a b) := by
  let g : (Icc a b) → ℝ → ℝ := fun x y ↦ F x.1 (Set.projIcc c d hcd y).1
  have hg : Continuous (Function.uncurry g) :=
    hF.comp_continuous (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp ((continuous_projIcc (h := hcd)).comp continuous_snd)))
      fun p ↦ ⟨p.1.2, (Set.projIcc c d hcd p.2).2⟩
  refine continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume)
      hg c d).congr fun x ↦ integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hcd] at hy; simp [g, Set.projIcc_of_mem hcd hy])

private lemma eq_zero_on_Icc_of_intervalIntegral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) : f t₀ = 0 := by
  by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (hf_nn t₀ ht₀) (Ne.symm hne)
  have hnhds : ∀ᶠ t in nhdsWithin t₀ (Icc a b), f t₀ / 2 < f t :=
    (hf_cont t₀ ht₀).eventually (lt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  rcases hnhds with ⟨δ, hδ, hball⟩
  let u := max a (t₀ - δ / 2)
  let v := min b (t₀ + δ / 2)
  have huv : u < v :=
    lt_min (max_lt hab (by linarith [ht₀.2])) (max_lt (by linarith [ht₀.1]) (by linarith))
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hbd : ∀ t ∈ Icc u v, f t₀ / 2 ≤ f t := fun t ht ↦ by
    refine (hball ?_ (hsub ht)).le
    rw [Real.dist_eq, abs_lt]
    have hlo : t₀ - δ / 2 ≤ u := le_max_right _ _
    have hhi : v ≤ t₀ + δ / 2 := min_le_right _ _
    constructor <;> linarith [ht.1, ht.2]
  have hlow : (v - u) * (f t₀ / 2) ≤ ∫ t in u..v, f t := by
    have h1 := intervalIntegral.integral_mono_on huv.le
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      ((hf_cont.mono hsub).intervalIntegrable_of_Icc huv.le) hbd
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using h1
  have hle : ∫ t in u..v, f t ≤ ∫ t in a..b, f t :=
    intervalIntegral.integral_mono_interval hau huv.le hvb
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        hf_nn t (Ioc_subset_Icc_self ht))
      (hf_cont.intervalIntegrable_of_Icc hab.le)
  have hpos_int : 0 < (v - u) * (f t₀ / 2) := mul_pos (sub_pos.mpr huv) (by linarith)
  linarith

end Helpers

/-! ### 2. 2D Vector Plane-Strain $Q_1$ Elasticity and Rigid-Motion Elimination -/

section PlaneStrainQ1Elasticity

/-- Conforming $Q_1$ 2D vector displacement interpolant on cell `(k, l) : Fin m × Fin m`. -/
def q1DispCellEval {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h x y : ℝ) : Fin 2 → ℝ :=
  fun α ↦ q1NeumannCellEval k l (fun p ↦ u (p, α)) x₀ h x y

/-- Definitional unfolding of `q1DispCellEval`. -/
theorem q1DispCellEval_def {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h x y : ℝ) :
    q1DispCellEval k l u x₀ h x y =
      fun α ↦ q1NeumannCellEval k l (fun p ↦ u (p, α)) x₀ h x y := by rfl

/-- Exact $2 \times 2$ displacement gradient Jacobian $\nabla u_h(x, y)$ on cell `(k, l)`. -/
def q1DispCellJacobian {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h x y : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![q1NeumannCellDx k l (fun p ↦ u (p, 0)) x₀ h y,
     q1NeumannCellDy k l (fun p ↦ u (p, 0)) x₀ h x;
     q1NeumannCellDx k l (fun p ↦ u (p, 1)) x₀ h y,
     q1NeumannCellDy k l (fun p ↦ u (p, 1)) x₀ h x]

/-- Definitional unfolding of `q1DispCellJacobian`. -/
theorem q1DispCellJacobian_def {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h x y : ℝ) :
    q1DispCellJacobian k l u x₀ h x y =
      !![q1NeumannCellDx k l (fun p ↦ u (p, 0)) x₀ h y,
         q1NeumannCellDy k l (fun p ↦ u (p, 0)) x₀ h x;
         q1NeumannCellDx k l (fun p ↦ u (p, 1)) x₀ h y,
         q1NeumannCellDy k l (fun p ↦ u (p, 1)) x₀ h x] := by rfl

/-- Symmetric linearized plane-strain tensor $\varepsilon(u_h) = \mathrm{sym}(\nabla u_h)$ on cell
`(k, l)` using `TauCeti.PDE.symmStrainMat`. -/
def q1DispCellStrain {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h x y : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.PDE.symmStrainMat (q1DispCellJacobian k l u x₀ h x y)

/-- Definitional unfolding of `q1DispCellStrain`. -/
theorem q1DispCellStrain_def {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h x y : ℝ) :
    q1DispCellStrain k l u x₀ h x y =
      TauCeti.PDE.symmStrainMat (q1DispCellJacobian k l u x₀ h x y) := by rfl

/-- Symmetry of the cell strain tensor `q1DispCellStrain`. -/
theorem isSymm_q1DispCellStrain {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h x y : ℝ) :
    (q1DispCellStrain k l u x₀ h x y).IsSymm :=
  TauCeti.PDE.isSymm_symmStrainMat _

/-- Component derivative verification: `HasDerivAt` of each component of `q1DispCellEval` along
$x$ and $y$ equals the corresponding entry of `q1DispCellJacobian`. -/
theorem hasDerivAt_q1DispCellEval {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h x y : ℝ) (α : Fin 2) :
    HasDerivAt (fun t ↦ q1DispCellEval k l u x₀ h t y α)
        (q1DispCellJacobian k l u x₀ h x y α 0) x ∧
      HasDerivAt (fun t ↦ q1DispCellEval k l u x₀ h x t α)
        (q1DispCellJacobian k l u x₀ h x y α 1) y := by
  have hx : HasDerivAt (fun t ↦ q1NeumannCellEval k l (fun p ↦ u (p, α)) x₀ h t y)
      (q1NeumannCellDx k l (fun p ↦ u (p, α)) x₀ h y) x := by
    rw [funext fun t ↦ q1NeumannCellEval_def k l (fun p ↦ u (p, α)) x₀ h t y,
      q1NeumannCellDx_def]
    exact HasDerivAt.fun_sum fun p _ ↦
      ((hasDerivAt_cellHat1DNeumann k p.1 x₀ h x).mul_const _).const_mul _
  have hy : HasDerivAt (fun t ↦ q1NeumannCellEval k l (fun p ↦ u (p, α)) x₀ h x t)
      (q1NeumannCellDy k l (fun p ↦ u (p, α)) x₀ h x) y := by
    rw [funext fun t ↦ q1NeumannCellEval_def k l (fun p ↦ u (p, α)) x₀ h x t,
      q1NeumannCellDy_def]
    exact HasDerivAt.fun_sum fun p _ ↦
      ((hasDerivAt_cellHat1DNeumann l p.2 x₀ h y).const_mul _).const_mul _
  fin_cases α
  · exact ⟨by simpa [q1DispCellEval_def, q1DispCellJacobian_def] using hx,
      by simpa [q1DispCellEval_def, q1DispCellJacobian_def] using hy⟩
  · exact ⟨by simpa [q1DispCellEval_def, q1DispCellJacobian_def] using hx,
      by simpa [q1DispCellEval_def, q1DispCellJacobian_def] using hy⟩

/-- Nodal strain basis matrix for DOF `d : (Fin (m + 1) × Fin (m + 1)) × Fin 2` on cell `(k, l)`.
-/
def q1BasisStrain {m : ℕ} (k l : Fin m)
    (d : (Fin (m + 1) × Fin (m + 1)) × Fin 2) (x₀ h x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  q1DispCellStrain k l (fun d' ↦ if d' = d then 1 else 0) x₀ h x y

/-- Definitional unfolding of `q1BasisStrain`. -/
theorem q1BasisStrain_def {m : ℕ} (k l : Fin m)
    (d : (Fin (m + 1) × Fin (m + 1)) × Fin 2) (x₀ h x y : ℝ) :
    q1BasisStrain k l d x₀ h x y =
      q1DispCellStrain k l (fun d' ↦ if d' = d then 1 else 0) x₀ h x y := by rfl

private lemma continuous_q1BasisStrain_entry {m : ℕ} (k l : Fin m)
    (d : (Fin (m + 1) × Fin (m + 1)) × Fin 2) (x₀ h : ℝ) (r s : Fin 2) :
    Continuous fun z : ℝ × ℝ ↦ q1BasisStrain k l d x₀ h z.1 z.2 r s := by
  have hx (i) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann k i x₀ h z.1 :=
    (continuous_cellHat1DNeumann k i x₀ h).comp continuous_fst
  have hy (j) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann l j x₀ h z.2 :=
    (continuous_cellHat1DNeumann l j x₀ h).comp continuous_snd
  simp only [q1BasisStrain_def, q1DispCellStrain_def, TauCeti.PDE.symmStrainMat_apply,
    q1DispCellJacobian_def, q1NeumannCellDx_def, q1NeumannCellDy_def]
  fin_cases r <;> fin_cases s <;> dsimp <;> fun_prop

/-- Linear basis expansion of `q1DispCellStrain`. -/
theorem q1DispCellStrain_eq_sum_smul {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h x y : ℝ) :
    q1DispCellStrain k l u x₀ h x y =
      ∑ d : (Fin (m + 1) × Fin (m + 1)) × Fin 2, u d • q1BasisStrain k l d x₀ h x y := by
  ext r s
  have hdx (α : Fin 2) : q1NeumannCellDx k l (fun p ↦ u (p, α)) x₀ h y =
      ∑ d : (Fin (m + 1) × Fin (m + 1)) × Fin 2,
        u d * q1NeumannCellDx k l (fun p ↦ if (p, α) = d then 1 else 0) x₀ h y := by
    symm
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single_of_mem α (Finset.mem_univ _)]
    · rw [q1NeumannCellDx_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [q1NeumannCellDx_def, Prod.mk.injEq, and_true]
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
      · simp
      · intro q _ hqp; simp [hqp]
    · intro β _ hβ
      exact Finset.sum_eq_zero fun p _ ↦ by
        simp [q1NeumannCellDx_def, Prod.mk.injEq, hβ.symm]
  have hdy (α : Fin 2) : q1NeumannCellDy k l (fun p ↦ u (p, α)) x₀ h x =
      ∑ d : (Fin (m + 1) × Fin (m + 1)) × Fin 2,
        u d * q1NeumannCellDy k l (fun p ↦ if (p, α) = d then 1 else 0) x₀ h x := by
    symm
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single_of_mem α (Finset.mem_univ _)]
    · rw [q1NeumannCellDy_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [q1NeumannCellDy_def, Prod.mk.injEq, and_true]
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
      · simp
      · intro q _ hqp; simp [hqp]
    · intro β _ hβ
      exact Finset.sum_eq_zero fun p _ ↦ by
        simp [q1NeumannCellDy_def, Prod.mk.injEq, hβ.symm]
  simp only [q1DispCellStrain_def, TauCeti.PDE.symmStrainMat_apply, q1DispCellJacobian_def,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, q1BasisStrain_def]
  fin_cases r <;> fin_cases s <;> dsimp
  · rw [hdx 0, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  · rw [hdx 1, hdy 0, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  · rw [hdx 1, hdy 0, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  · rw [hdy 1, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Sum-of-squares expansion of `planeStrainEnergyDensity` on symmetric strains for $E \ne 0$,
$\nu \ne -1$, and $\nu \ne 1/2$. -/
theorem planeStrainEnergyDensity_eq_sum_squares {E ν : ℝ} (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    planeStrainEnergyDensity E ν ε =
      (E / (2 * (1 + ν) * (1 - 2 * ν))) *
        ((1 / 2 : ℝ) * (ε 0 0 + ε 1 1) ^ 2 +
          ((1 - 2 * ν) / 2) * (ε 0 0 - ε 1 1) ^ 2 +
          2 * (1 - 2 * ν) * (ε 0 1) ^ 2) := by
  rw [planeStrainEnergyDensity_eq E ν hε, Elasticity.shearModulus_def,
    Elasticity.lameFirstParam_def]
  field_simp [hE, hν1, hν2]
  ring

/-- Strict positivity equivalence for `planeStrainEnergyDensity` on symmetric $2 \times 2$
strains under physical plane-strain parameters $E > 0$ and $-1 < \nu < 1/2$. -/
theorem planeStrainEnergyDensity_nonneg_of_isSymm {E ν : ℝ} (hE : 0 < E) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    0 ≤ planeStrainEnergyDensity E ν ε ∧
      (planeStrainEnergyDensity E ν ε = 0 ↔ ε = 0) := by
  have hp1 : 0 < 1 + ν := by linarith
  have hp2 : 0 < 1 - 2 * ν := by linarith
  have hfac : 0 < E / (2 * (1 + ν) * (1 - 2 * ν)) := by positivity
  rw [planeStrainEnergyDensity_eq_sum_squares hE.ne' hp1.ne' hp2.ne' hε]
  refine ⟨by positivity, ?_⟩
  constructor
  · intro hz
    have hsum : (1 / 2 : ℝ) * (ε 0 0 + ε 1 1) ^ 2 +
        ((1 - 2 * ν) / 2) * (ε 0 0 - ε 1 1) ^ 2 + 2 * (1 - 2 * ν) * (ε 0 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hz).resolve_left hfac.ne'
    have h01 : ε 0 1 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ε 0 0 + ε 1 1), sq_nonneg (ε 0 0 - ε 1 1)])
    have hadd : ε 0 0 + ε 1 1 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ε 0 0 - ε 1 1), sq_nonneg (ε 0 1)])
    have hsub : ε 0 0 - ε 1 1 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ε 0 0 + ε 1 1), sq_nonneg (ε 0 1)])
    have h10 : ε 1 0 = 0 := by rw [← hε.apply 1 0]; exact h01
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro rfl
    simp

/-- Weighted $Q_1$ 2D plane-strain elastic energy
$\sum_{k, l} \int_{x_k}^{x_{k+1}}\int_{y_l}^{y_{l+1}} w_{kl}(x, y)\, W(\varepsilon(u_h)(x, y))
\,dy\,dx$ on the mesh `[x₀, x₀ + m * h]^2`. -/
def q1PlaneStrainElasticEnergy (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin m, ∑ l : Fin m,
    ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
      ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
        w k l x y * planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y)

/-- Definitional unfolding of `q1PlaneStrainElasticEnergy`. -/
theorem q1PlaneStrainElasticEnergy_def (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    q1PlaneStrainElasticEnergy m E ν x₀ h w u =
      ∑ k : Fin m, ∑ l : Fin m,
        ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
          ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
            w k l x y * planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) := by rfl

/-- Assembled 2D vector plane-strain $Q_1$ stiffness matrix on all displacement DOFs
`(Fin (m + 1) × Fin (m + 1)) × Fin 2`. -/
def q1PlaneStrainStiffness2D (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ) :
    Matrix ((Fin (m + 1) × Fin (m + 1)) × Fin 2)
      ((Fin (m + 1) × Fin (m + 1)) × Fin 2) ℝ :=
  Matrix.of fun d₁ d₂ ↦
    ∑ k : Fin m, ∑ l : Fin m,
      ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
        ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
          w k l x y *
            ⟪Elasticity.hookeStress (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
              (q1BasisStrain k l d₁ x₀ h x y),
              q1BasisStrain k l d₂ x₀ h x y⟫_ℝ

/-- Definitional unfolding of `q1PlaneStrainStiffness2D`. -/
theorem q1PlaneStrainStiffness2D_def (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ) :
    q1PlaneStrainStiffness2D m E ν x₀ h w =
      Matrix.of fun d₁ d₂ ↦
        ∑ k : Fin m, ∑ l : Fin m,
          ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
            ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
              w k l x y *
                ⟪Elasticity.hookeStress (Elasticity.lameFirstParam E ν)
                  (Elasticity.shearModulus E ν) (q1BasisStrain k l d₁ x₀ h x y),
                  q1BasisStrain k l d₂ x₀ h x y⟫_ℝ := by rfl

@[simp, grind =]
theorem q1PlaneStrainStiffness2D_apply (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ)
    (d₁ d₂ : (Fin (m + 1) × Fin (m + 1)) × Fin 2) :
    q1PlaneStrainStiffness2D m E ν x₀ h w d₁ d₂ =
      ∑ k : Fin m, ∑ l : Fin m,
        ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
          ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
            w k l x y *
              ⟪Elasticity.hookeStress (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
                (q1BasisStrain k l d₁ x₀ h x y),
                q1BasisStrain k l d₂ x₀ h x y⟫_ℝ := by rfl

private lemma frobInner_hookeStress_symm (lam mu : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪Elasticity.hookeStress lam mu A, B⟫_ℝ = ⟪Elasticity.hookeStress lam mu B, A⟫_ℝ := by
  simp [Elasticity.hookeStress_def, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Symmetry of `q1PlaneStrainStiffness2D`. -/
theorem isSymm_q1PlaneStrainStiffness2D (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ) :
    (q1PlaneStrainStiffness2D m E ν x₀ h w).IsSymm :=
  IsSymm.ext fun _ _ ↦ by
    simp only [q1PlaneStrainStiffness2D_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1; ext x; congr 1; ext y
    rw [frobInner_hookeStress_symm]

private lemma hookeStress_sum_smul {ι : Type*} (s : Finset ι) (lam mu : ℝ) (c : ι → ℝ)
    (B : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    Elasticity.hookeStress lam mu (∑ i ∈ s, c i • B i) =
      ∑ i ∈ s, c i • Elasticity.hookeStress lam mu (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Elasticity.hookeStress_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Elasticity.hookeStress_add, Elasticity.hookeStress_smul, ih]

private lemma frobInner_hookeStress_sum {ι : Type*} (s : Finset ι) (lam mu : ℝ) (c : ι → ℝ)
    (B : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪Elasticity.hookeStress lam mu (∑ i ∈ s, c i • B i), ∑ j ∈ s, c j • B j⟫_ℝ =
      ∑ ij ∈ s ×ˢ s, (c ij.1 * c ij.2) * ⟪Elasticity.hookeStress lam mu (B ij.1), B ij.2⟫_ℝ := by
  simp only [hookeStress_sum_smul, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Finset.sum_product]
  simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Exact quadratic-form identity**: `q1PlaneStrainElasticEnergy` equals
$\frac{1}{2} u^{\mathsf{T}} K_{\mathrm{el}}(w) u$ for every cellwise-continuous weight `w`. -/
theorem q1PlaneStrainElasticEnergy_eq_dotProduct_mulVec {m : ℕ} (E ν x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {w : Fin m → Fin m → ℝ → ℝ → ℝ}
    (hw : ∀ k l : Fin m, ContinuousOn (fun z : ℝ × ℝ ↦ w k l z.1 z.2)
      (Icc (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)) ×ˢ
       Icc (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1))))
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    q1PlaneStrainElasticEnergy m E ν x₀ h w u =
      (1 / 2 : ℝ) * (u ⬝ᵥ (q1PlaneStrainStiffness2D m E ν x₀ h w *ᵥ u)) := by
  rw [q1PlaneStrainElasticEnergy_def]
  simp only [mulVec, dotProduct, q1PlaneStrainStiffness2D_apply]
  have hrw : (∑ d₁, u d₁ * ∑ d₂, (∑ k : Fin m, ∑ l : Fin m,
      ∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
        ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
          w k l x y * ⟪Elasticity.hookeStress (Elasticity.lameFirstParam E ν)
            (Elasticity.shearModulus E ν) (q1BasisStrain k l d₁ x₀ h x y),
            q1BasisStrain k l d₂ x₀ h x y⟫_ℝ) * u d₂) =
      ∑ k : Fin m, ∑ l : Fin m, ∑ d₁, ∑ d₂,
        u d₁ * ((∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
          ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
            w k l x y * ⟪Elasticity.hookeStress (Elasticity.lameFirstParam E ν)
              (Elasticity.shearModulus E ν) (q1BasisStrain k l d₁ x₀ h x y),
              q1BasisStrain k l d₂ x₀ h x y⟫_ℝ) * u d₂) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact sum_swap_2x2 _
  rw [hrw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hk := Matrix.gridNode1D_mono x₀ hh (Nat.le_succ k.1)
  have hl := Matrix.gridNode1D_mono x₀ hh (Nat.le_succ l.1)
  let G : ((Fin (m + 1) × Fin (m + 1)) × Fin 2) → ((Fin (m + 1) × Fin (m + 1)) × Fin 2) →
      ℝ → ℝ → ℝ := fun d₁ d₂ x y ↦ w k l x y *
    ⟪Elasticity.hookeStress (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
      (q1BasisStrain k l d₁ x₀ h x y), q1BasisStrain k l d₂ x₀ h x y⟫_ℝ
  have hGcont (d₁ d₂) : ContinuousOn (fun z : ℝ × ℝ ↦ G d₁ d₂ z.1 z.2) (box x₀ h k.1 l.1) := by
    have hinner : Continuous fun z : ℝ × ℝ ↦
        ⟪Elasticity.hookeStress (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
          (q1BasisStrain k l d₁ x₀ h z.1 z.2), q1BasisStrain k l d₂ x₀ h z.1 z.2⟫_ℝ := by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Elasticity.hookeStress_def,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace,
        Fin.sum_univ_two]
      have hc := fun d r s ↦ continuous_q1BasisStrain_entry k l d x₀ h r s
      fun_prop
    exact (hw k l).mul hinner.continuousOn
  have hquad := sum_prod_mul_int2 (nd x₀ h k.1) (nd x₀ h (k.1 + 1))
    (nd x₀ h l.1) (nd x₀ h (l.1 + 1)) u G
  have hsum_int :
      (∑ d₁, ∑ d₂, u d₁ * ((∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
        ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1), G d₁ d₂ x y) * u d₂)) =
        ∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
          ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
            ∑ pq : ((Fin (m + 1) × Fin (m + 1)) × Fin 2) ×
              ((Fin (m + 1) × Fin (m + 1)) × Fin 2),
              (u pq.1 * u pq.2) * G pq.1 pq.2 x y := by
    rw [hquad, ← int_finset_sum Finset.univ fun pq _ ↦
      (continuousOn_intervalIntegral_box hl
        (continuousOn_const.mul (hGcont pq.1 pq.2))).intervalIntegrable_of_Icc hk]
    refine integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hk] at hx
    have hKy (pq : ((Fin (m + 1) × Fin (m + 1)) × Fin 2) ×
        ((Fin (m + 1) × Fin (m + 1)) × Fin 2)) :
        ContinuousOn (fun y ↦ (u pq.1 * u pq.2) * G pq.1 pq.2 x y) (seg x₀ h l.1) :=
      (continuousOn_const.mul (hGcont pq.1 pq.2)).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩
    rw [← int_finset_sum Finset.univ fun pq _ ↦ (hKy pq).intervalIntegrable_of_Icc hl]
  rw [show (1 / 2 : ℝ) * ∑ d₁, ∑ d₂, u d₁ * ((∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
      ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1), G d₁ d₂ x y) * u d₂) =
      (1 / 2 : ℝ) * ∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
        ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
          ∑ pq : ((Fin (m + 1) × Fin (m + 1)) × Fin 2) ×
            ((Fin (m + 1) × Fin (m + 1)) × Fin 2), (u pq.1 * u pq.2) * G pq.1 pq.2 x y
      from congrArg ((1 / 2 : ℝ) * ·) hsum_int]
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun x _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun y _ ↦ ?_
  rw [planeStrainEnergyDensity_def, q1DispCellStrain_eq_sum_smul]
  rw [frobInner_hookeStress_sum Finset.univ (Elasticity.lameFirstParam E ν)
    (Elasticity.shearModulus E ν) u (fun d ↦ q1BasisStrain k l d x₀ h x y)]
  rw [Finset.univ_product_univ]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  dsimp only [G]
  ring

/-- Nonnegativity of `q1PlaneStrainElasticEnergy` for `0 < E`, `-1 < ν < 1/2`, `0 ≤ h`, and
nonnegative cell weights. -/
theorem q1PlaneStrainElasticEnergy_nonneg {m : ℕ} {E ν x₀ h : ℝ} (hE : 0 < E) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) (hh : 0 ≤ h) {w : Fin m → Fin m → ℝ → ℝ → ℝ}
    (hw_nn : ∀ k l : Fin m,
      ∀ x ∈ Icc (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)),
      ∀ y ∈ Icc (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1)), 0 ≤ w k l x y)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    0 ≤ q1PlaneStrainElasticEnergy m E ν x₀ h w u := by
  rw [q1PlaneStrainElasticEnergy_def]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
    integral_nonneg (Matrix.gridNode1D_mono x₀ hh (Nat.le_succ k.1)) fun x hx ↦
      integral_nonneg (Matrix.gridNode1D_mono x₀ hh (Nat.le_succ l.1)) fun y hy ↦
        mul_nonneg (hw_nn k l x hx y hy)
          (planeStrainEnergyDensity_nonneg_of_isSymm hE hν1 hν2
            (isSymm_q1DispCellStrain k l u x₀ h x y)).1

/-- Positive semidefiniteness of `q1PlaneStrainStiffness2D`. -/
theorem posSemidef_q1PlaneStrainStiffness2D {m : ℕ} {E ν x₀ h : ℝ} (hE : 0 < E) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) (hh : 0 ≤ h) {w : Fin m → Fin m → ℝ → ℝ → ℝ}
    (hw_cont : ∀ k l : Fin m, ContinuousOn (fun z : ℝ × ℝ ↦ w k l z.1 z.2)
      (Icc (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)) ×ˢ
       Icc (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1))))
    (hw_nn : ∀ k l : Fin m,
      ∀ x ∈ Icc (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)),
      ∀ y ∈ Icc (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1)), 0 ≤ w k l x y) :
    (q1PlaneStrainStiffness2D m E ν x₀ h w).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHerm_of_symm (isSymm_q1PlaneStrainStiffness2D m E ν x₀ h w), fun u ↦ ?_⟩
  rw [star_trivial]
  have he := q1PlaneStrainElasticEnergy_eq_dotProduct_mulVec E ν x₀ hh hw_cont u
  have hnn := q1PlaneStrainElasticEnergy_nonneg hE hν1 hν2 hh hw_nn u
  linarith

/-- Minimal 3-DOF isostatic rigid-motion-free displacement DOFs: removes horizontal & vertical
translation at `(0, 0)` and vertical translation at `(m, 0)` (no artificial boundary clamping). -/
abbrev IsoDispDOF (m : ℕ) : Type :=
  {d : (Fin (m + 1) × Fin (m + 1)) × Fin 2 //
    d ≠ ((0, 0), 0) ∧ d ≠ ((0, 0), 1) ∧ d ≠ ((Fin.last m, 0), 1)}

/-- Zero-extension embedding of rigid-motion-free DOFs `IsoDispDOF m` into all nodal DOFs. -/
def isoEmbed {m : ℕ} (u : IsoDispDOF m → ℝ) :
    (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ :=
  fun d ↦ if h : d ≠ ((0, 0), 0) ∧ d ≠ ((0, 0), 1) ∧ d ≠ ((Fin.last m, 0), 1) then
    u ⟨d, h⟩ else 0

/-- Definitional unfolding of `isoEmbed`. -/
theorem isoEmbed_def {m : ℕ} (u : IsoDispDOF m → ℝ) :
    isoEmbed u = fun d ↦
      if h : d ≠ ((0, 0), 0) ∧ d ≠ ((0, 0), 1) ∧ d ≠ ((Fin.last m, 0), 1) then
        u ⟨d, h⟩ else 0 := by rfl

/-- Restriction of a nodal vector (e.g. external loads) onto `IsoDispDOF m`. -/
def isoRestrict {m : ℕ} (f : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    IsoDispDOF m → ℝ :=
  fun d ↦ f d.1

/-- Definitional unfolding of `isoRestrict`. -/
theorem isoRestrict_def {m : ℕ} (f : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    isoRestrict f = fun d ↦ f d.1 := by rfl

private lemma sum_isoEmbed_mul {m : ℕ} (u : IsoDispDOF m → ℝ)
    (f : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    (∑ d, f d * isoEmbed u d) = ∑ d : IsoDispDOF m, f d.1 * u d := by
  classical
  let P : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → Prop :=
    fun d ↦ d ≠ ((0, 0), 0) ∧ d ≠ ((0, 0), 1) ∧ d ≠ ((Fin.last m, 0), 1)
  let g : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ := fun d ↦ f d * isoEmbed u d
  calc (∑ d, f d * isoEmbed u d)
    _ = ∑ d ∈ Finset.univ.filter P, g d := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P g]
        have h0 : ∑ d ∈ Finset.univ.filter (fun x ↦ ¬ P x), g d = 0 :=
          Finset.sum_eq_zero fun d hd ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
            simp [g, isoEmbed_def, P, hd]
        rw [h0, add_zero]
    _ = ∑ d : {d // P d}, g d.1 :=
        Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp [P]) g
    _ = ∑ d : IsoDispDOF m, f d.1 * u d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [g, isoEmbed_def, P, d.2]

/-- Adjointness `b ⬝ᵥ isoEmbed u = isoRestrict b ⬝ᵥ u`. -/
theorem isoEmbed_dotProduct {m : ℕ} (b : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ)
    (u : IsoDispDOF m → ℝ) :
    b ⬝ᵥ isoEmbed u = isoRestrict b ⬝ᵥ u :=
  sum_isoEmbed_mul u b

/-- Isostatic rigid-motion-pinned plane-strain $Q_1$ stiffness matrix on `IsoDispDOF m`. -/
def q1PlaneStrainPinnedStiffness2D (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ) : Matrix (IsoDispDOF m) (IsoDispDOF m) ℝ :=
  (q1PlaneStrainStiffness2D m E ν x₀ h w).submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `q1PlaneStrainPinnedStiffness2D`. -/
theorem q1PlaneStrainPinnedStiffness2D_def (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ) :
    q1PlaneStrainPinnedStiffness2D m E ν x₀ h w =
      (q1PlaneStrainStiffness2D m E ν x₀ h w).submatrix Subtype.val Subtype.val := by rfl

/-- Symmetry of `q1PlaneStrainPinnedStiffness2D`. -/
theorem isSymm_q1PlaneStrainPinnedStiffness2D (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ) :
    (q1PlaneStrainPinnedStiffness2D m E ν x₀ h w).IsSymm :=
  (isSymm_q1PlaneStrainStiffness2D m E ν x₀ h w).submatrix Subtype.val

/-- Exact quadratic-form compatibility between `q1PlaneStrainPinnedStiffness2D` and
`q1PlaneStrainStiffness2D` via `isoEmbed`. -/
theorem dotProduct_mulVec_q1PlaneStrainPinnedStiffness2D (m : ℕ) (E ν x₀ h : ℝ)
    (w : Fin m → Fin m → ℝ → ℝ → ℝ) (u : IsoDispDOF m → ℝ) :
    u ⬝ᵥ (q1PlaneStrainPinnedStiffness2D m E ν x₀ h w *ᵥ u) =
      isoEmbed u ⬝ᵥ (q1PlaneStrainStiffness2D m E ν x₀ h w *ᵥ isoEmbed u) := by
  rw [dotProduct, dotProduct]
  have h1 (d₁ : IsoDispDOF m) :
      (q1PlaneStrainPinnedStiffness2D m E ν x₀ h w *ᵥ u) d₁ =
        (q1PlaneStrainStiffness2D m E ν x₀ h w *ᵥ isoEmbed u) d₁.1 := by
    simp only [mulVec, q1PlaneStrainPinnedStiffness2D_def, Matrix.submatrix_apply, dotProduct]
    exact (sum_isoEmbed_mul u _).symm
  simp_rw [h1, mul_comm (u _)]
  rw [← sum_isoEmbed_mul u
    (fun d₁ ↦ (q1PlaneStrainStiffness2D m E ν x₀ h w *ᵥ isoEmbed u) d₁)]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma rigid_motion_pinned_eq_zero {m : ℕ} [NeZero m] {h : ℝ} (hh : h ≠ 0)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ)
    (hpin0 : u ((0, 0), 0) = 0) (hpin1 : u ((0, 0), 1) = 0)
    (hpin2 : u ((Fin.last m, 0), 1) = 0)
    (hdx0 : ∀ k l : Fin m,
      u ((k.succ, l.castSucc), 0) = u ((k.castSucc, l.castSucc), 0) ∧
      u ((k.succ, l.succ), 0) = u ((k.castSucc, l.succ), 0))
    (hdy1 : ∀ k l : Fin m,
      u ((k.castSucc, l.succ), 1) = u ((k.castSucc, l.castSucc), 1) ∧
      u ((k.succ, l.succ), 1) = u ((k.succ, l.castSucc), 1))
    (hshear : ∀ k l : Fin m,
      (u ((k.castSucc, l.succ), 0) - u ((k.castSucc, l.castSucc), 0)) / h +
      (u ((k.succ, l.castSucc), 1) - u ((k.castSucc, l.castSucc), 1)) / h = 0) :
    u = 0 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hconst_x : ∀ (i : ℕ) (hi : i ≤ m) (j : Fin (m + 1)),
      u ((⟨i, Nat.lt_succ_of_le hi⟩, j), 0) = u ((0, j), 0) := by
    intro i hi j
    induction i generalizing j with
    | zero => rfl
    | succ i ih =>
      have him : i < m := by omega
      have hji := hdx0 ⟨i, him⟩
      have heq0 : (⟨i, him⟩ : Fin m).castSucc = ⟨i, Nat.lt_succ_of_le him.le⟩ := rfl
      have heq1 : (⟨i, him⟩ : Fin m).succ = ⟨i + 1, Nat.lt_succ_of_le hi⟩ := rfl
      by_cases hj : j.1 < m
      · have hj' : j = (⟨j.1, hj⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hj']
        have hstep := (hji ⟨j.1, hj⟩).1
        rw [heq1, heq0] at hstep
        exact hstep.trans (ih him.le _)
      · have hj1 : j.1 = m := by have := j.isLt; omega
        have hj' : j = (⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ : Fin m).succ :=
          Fin.ext (by simp [hj1]; omega)
        rw [hj']
        have hstep := (hji ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩).2
        rw [heq1, heq0] at hstep
        exact hstep.trans (ih him.le _)
  have hconst_y : ∀ (i : Fin (m + 1)) (j : ℕ) (hj : j ≤ m),
      u ((i, ⟨j, Nat.lt_succ_of_le hj⟩), 1) = u ((i, 0), 1) := by
    intro i j hj
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      have hjm : j < m := by omega
      have heq0 : (⟨j, hjm⟩ : Fin m).castSucc = ⟨j, Nat.lt_succ_of_le hjm.le⟩ := rfl
      have heq1 : (⟨j, hjm⟩ : Fin m).succ = ⟨j + 1, Nat.lt_succ_of_le hj⟩ := rfl
      by_cases hi : i.1 < m
      · have hi' : i = (⟨i.1, hi⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hi']
        have hstep := (hdy1 ⟨i.1, hi⟩ ⟨j, hjm⟩).1
        rw [heq1, heq0] at hstep
        exact hstep.trans (ih _ hjm.le)
      · have hi1 : i.1 = m := by have := i.isLt; omega
        have hi' : i = (⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ : Fin m).succ :=
          Fin.ext (by simp [hi1]; omega)
        rw [hi']
        have hstep := (hdy1 ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ ⟨j, hjm⟩).2
        rw [heq1, heq0] at hstep
        exact hstep.trans (ih _ hjm.le)
  have hstep : ∀ k : Fin m,
      u ((k.succ, 0), 1) - u ((k.castSucc, 0), 1) = -(u ((0, 1), 0) - u ((0, 0), 0)) := by
    intro k
    have hs := hshear k ⟨0, hm_pos⟩
    have h0a := hconst_x k.1 (Nat.le_of_lt k.isLt) 1
    have h0b := hconst_x k.1 (Nat.le_of_lt k.isLt) 0
    have h1eq : (⟨0, hm_pos⟩ : Fin m).succ = 1 := Fin.ext (by simp)
    have h0eq : (⟨0, hm_pos⟩ : Fin m).castSucc = 0 := Fin.ext (by simp)
    have hkeq : (⟨k.1, Nat.lt_succ_of_le (Nat.le_of_lt k.isLt)⟩ : Fin (m + 1)) = k.castSucc :=
      Fin.ext rfl
    rw [h1eq, h0eq] at hs
    rw [hkeq] at h0a h0b
    rw [h0a, h0b] at hs
    have hm := congrArg (· * h) hs
    simp only [zero_mul, add_mul, div_mul_cancel₀ _ hh] at hm
    linarith
  have hteles : ∀ n (hn : n ≤ m),
      u ((⟨n, Nat.lt_succ_of_le hn⟩, 0), 1) - u ((0, 0), 1) =
        -(n : ℝ) * (u ((0, 1), 0) - u ((0, 0), 0)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hnm : n < m := by omega
      have hs := hstep ⟨n, hnm⟩
      have ihn := ih hnm.le
      have heq1 : (⟨n, hnm⟩ : Fin m).succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
      have heq0 : (⟨n, hnm⟩ : Fin m).castSucc = ⟨n, Nat.lt_succ_of_le hnm.le⟩ := rfl
      rw [heq1, heq0] at hs
      push_cast; linarith
  have h01 : u ((0, 1), 0) = 0 := by
    have hm_t := hteles m le_rfl
    rw [show (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m from rfl,
      hpin2, hpin1, hpin0, sub_zero, sub_zero] at hm_t
    have hprod : (m : ℝ) * u ((0, 1), 0) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hu1_edge : ∀ i : Fin (m + 1), u ((i, 0), 1) = 0 := fun ⟨i, hi⟩ ↦ by
    have hm_t := hteles i (by omega)
    rw [hpin1, hpin0, h01] at hm_t
    linarith
  have hu0_edge : ∀ (j : ℕ) (hj : j ≤ m), u ((0, ⟨j, Nat.lt_succ_of_le hj⟩), 0) = 0 := by
    intro j hj
    induction j with
    | zero => exact hpin0
    | succ j ih =>
      have hjm : j < m := by omega
      have hs := hshear ⟨0, hm_pos⟩ ⟨j, hjm⟩
      have hc0 : (⟨0, hm_pos⟩ : Fin m).castSucc = 0 := Fin.ext (by simp)
      have hc1 : (⟨0, hm_pos⟩ : Fin m).succ = 1 := Fin.ext (by simp)
      have hjeq : (⟨j, hjm⟩ : Fin m).castSucc = ⟨j, Nat.lt_succ_of_le hjm.le⟩ := rfl
      have hjs : (⟨j, hjm⟩ : Fin m).succ = ⟨j + 1, Nat.lt_succ_of_le hj⟩ := rfl
      rw [hc0, hc1, hjeq, hjs] at hs
      have h1j := hconst_y 1 j hjm.le
      have h0j := hconst_y 0 j hjm.le
      rw [hu1_edge 1] at h1j
      rw [hu1_edge 0] at h0j
      rw [h1j, h0j] at hs
      have hm := congrArg (· * h) hs
      simp only [zero_mul, add_mul, div_mul_cancel₀ _ hh, sub_self, zero_div] at hm
      have ihj := ih hjm.le
      linarith
  ext ⟨⟨i, j⟩, α⟩
  fin_cases α
  · have hi := hconst_x i.1 (Nat.le_of_lt_succ i.isLt) j
    have hj := hu0_edge j.1 (Nat.le_of_lt_succ j.isLt)
    exact (hi.trans hj)
  · have hj := hconst_y i j.1 (Nat.le_of_lt_succ j.isLt)
    exact (hj.trans (hu1_edge i))

/-- **Strict positive definiteness of the rigid-motion-pinned 2D plane-strain $Q_1$ stiffness
matrix** `q1PlaneStrainPinnedStiffness2D` for `[NeZero m]`, `0 < E`, `-1 < ν < 1/2`, `0 < h`, and
every cellwise-continuous positive weight `w`. -/
theorem posDef_q1PlaneStrainPinnedStiffness2D {m : ℕ} [NeZero m] {E ν x₀ h : ℝ}
    (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (hh : 0 < h)
    {w : Fin m → Fin m → ℝ → ℝ → ℝ}
    (hw_cont : ∀ k l : Fin m, ContinuousOn (fun z : ℝ × ℝ ↦ w k l z.1 z.2)
      (Icc (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)) ×ˢ
       Icc (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1))))
    (hw_pos : ∀ k l : Fin m,
      ∀ x ∈ Icc (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)),
      ∀ y ∈ Icc (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1)), 0 < w k l x y) :
    (q1PlaneStrainPinnedStiffness2D m E ν x₀ h w).PosDef := by
  have hw_nn : ∀ k l : Fin m, ∀ x ∈ seg x₀ h k.1, ∀ y ∈ seg x₀ h l.1, 0 ≤ w k l x y :=
    fun k l x hx y hy ↦ (hw_pos k l x hx y hy).le
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨isHerm_of_symm (isSymm_q1PlaneStrainPinnedStiffness2D m E ν x₀ h w), fun u hu ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_q1PlaneStrainPinnedStiffness2D]
  have he := q1PlaneStrainElasticEnergy_eq_dotProduct_mulVec E ν x₀ hh.le hw_cont (isoEmbed u)
  have hnn := q1PlaneStrainElasticEnergy_nonneg hE hν1 hν2 hh.le hw_nn (isoEmbed u)
  refine lt_of_le_of_ne (by linarith) fun hz ↦ hu (funext fun d ↦ ?_)
  have he0 : q1PlaneStrainElasticEnergy m E ν x₀ h w (isoEmbed u) = 0 := by linarith
  have hcell0 : ∀ k l : Fin m,
      ∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
        ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
          w k l x y * planeStrainEnergyDensity E ν
            (q1DispCellStrain k l (isoEmbed u) x₀ h x y) = 0 := by
    intro k l
    have hsum := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun k' ↦
        ∑ l' : Fin m, ∫ x in nd x₀ h k'.1..nd x₀ h (k'.1 + 1),
          ∫ y in nd x₀ h l'.1..nd x₀ h (l'.1 + 1),
            w k' l' x y * planeStrainEnergyDensity E ν
              (q1DispCellStrain k' l' (isoEmbed u) x₀ h x y)) (fun k' _ ↦
        Finset.sum_nonneg fun l' _ ↦
          integral_nonneg (Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ k'.1)) fun x hx ↦
            integral_nonneg (Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ l'.1)) fun y hy ↦
              mul_nonneg (hw_nn k' l' x hx y hy)
                (planeStrainEnergyDensity_nonneg_of_isSymm hE hν1 hν2
                  (isSymm_q1DispCellStrain _ _ _ _ _ _ _)).1) |>.mp
        (by simpa [q1PlaneStrainElasticEnergy_def] using he0) k (Finset.mem_univ k)
    exact Finset.sum_eq_zero_iff_of_nonneg (fun l' _ ↦
      integral_nonneg (Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ k.1)) fun x hx ↦
        integral_nonneg (Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ l'.1)) fun y hy ↦
          mul_nonneg (hw_nn k l' x hx y hy)
            (planeStrainEnergyDensity_nonneg_of_isSymm hE hν1 hν2
              (isSymm_q1DispCellStrain _ _ _ _ _ _ _)).1) |>.mp hsum l (Finset.mem_univ l)
  have hstrain0 : ∀ k l : Fin m, ∀ x ∈ seg x₀ h k.1, ∀ y ∈ seg x₀ h l.1,
      q1DispCellStrain k l (isoEmbed u) x₀ h x y = 0 := by
    intro k l x hx y hy
    let F : ℝ → ℝ → ℝ := fun s t ↦ w k l s t *
      planeStrainEnergyDensity E ν (q1DispCellStrain k l (isoEmbed u) x₀ h s t)
    have hFcont : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (box x₀ h k.1 l.1) := by
      have hps : Continuous fun z : ℝ × ℝ ↦
          planeStrainEnergyDensity E ν (q1DispCellStrain k l (isoEmbed u) x₀ h z.1 z.2) := by
        simp_rw [q1DispCellStrain_eq_sum_smul]
        simp only [planeStrainEnergyDensity_def, Matrix.frobenius_real_inner_eq_sum_mul,
          Elasticity.hookeStress_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, Matrix.trace, Fin.sum_univ_two, Matrix.sum_apply]
        have hc := fun d r s ↦ continuous_q1BasisStrain_entry k l d x₀ h r s
        fun_prop
      exact (hw_cont k l).mul hps.continuousOn
    have hk_lt := Matrix.gridNode1D_strictMono x₀ hh (Nat.lt_succ_self k.1)
    have hl_lt := Matrix.gridNode1D_strictMono x₀ hh (Nat.lt_succ_self l.1)
    have hFx : ∫ t in nd x₀ h l.1..nd x₀ h (l.1 + 1), F x t = 0 :=
      eq_zero_on_Icc_of_intervalIntegral_eq_zero hk_lt
        (continuousOn_intervalIntegral_box hl_lt.le hFcont)
        (fun s hs ↦ integral_nonneg hl_lt.le fun t ht ↦ mul_nonneg (hw_nn k l s hs t ht)
          (planeStrainEnergyDensity_nonneg_of_isSymm hE hν1 hν2
            (isSymm_q1DispCellStrain _ _ _ _ _ _ _)).1)
        (hcell0 k l) hx
    have hFxy : F x y = 0 := eq_zero_on_Icc_of_intervalIntegral_eq_zero hl_lt
      (hFcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hx, ht⟩)
      (fun t ht ↦ mul_nonneg (hw_nn k l x hx t ht)
        (planeStrainEnergyDensity_nonneg_of_isSymm hE hν1 hν2
          (isSymm_q1DispCellStrain _ _ _ _ _ _ _)).1)
      hFx hy
    have hp0 : planeStrainEnergyDensity E ν (q1DispCellStrain k l (isoEmbed u) x₀ h x y) = 0 :=
      (mul_eq_zero.mp hFxy).resolve_left (hw_pos k l x hx y hy).ne'
    exact (planeStrainEnergyDensity_nonneg_of_isSymm hE hν1 hν2
      (isSymm_q1DispCellStrain k l (isoEmbed u) x₀ h x y)).2.mp hp0
  have hdx0 : ∀ k l : Fin m,
      isoEmbed u ((k.succ, l.castSucc), 0) = isoEmbed u ((k.castSucc, l.castSucc), 0) ∧
      isoEmbed u ((k.succ, l.succ), 0) = isoEmbed u ((k.castSucc, l.succ), 0) := fun k l ↦ by
    have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hstrain0 k l (nd x₀ h k.1)
      ⟨le_rfl, Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _)⟩ (nd x₀ h l.1)
      ⟨le_rfl, Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _)⟩)
    have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hstrain0 k l (nd x₀ h k.1)
      ⟨le_rfl, Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _)⟩ (nd x₀ h (l.1 + 1))
      ⟨Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _), le_rfl⟩)
    simp only [q1DispCellStrain_def, TauCeti.PDE.symmStrainMat_apply, q1DispCellJacobian_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply] at ha hb
    rw [q1NeumannCellDx_left k l _ x₀ hh.ne'] at ha
    rw [q1NeumannCellDx_right k l _ x₀ hh.ne'] at hb
    exact ⟨sub_eq_zero.mp (div_eq_zero_iff.mp (by linarith) |>.resolve_right hh.ne'),
      sub_eq_zero.mp (div_eq_zero_iff.mp (by linarith) |>.resolve_right hh.ne')⟩
  have hdy1 : ∀ k l : Fin m,
      isoEmbed u ((k.castSucc, l.succ), 1) = isoEmbed u ((k.castSucc, l.castSucc), 1) ∧
      isoEmbed u ((k.succ, l.succ), 1) = isoEmbed u ((k.succ, l.castSucc), 1) := fun k l ↦ by
    have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) (hstrain0 k l (nd x₀ h k.1)
      ⟨le_rfl, Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _)⟩ (nd x₀ h l.1)
      ⟨le_rfl, Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _)⟩)
    have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) (hstrain0 k l (nd x₀ h (k.1 + 1))
      ⟨Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _), le_rfl⟩ (nd x₀ h l.1)
      ⟨le_rfl, Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _)⟩)
    simp only [q1DispCellStrain_def, TauCeti.PDE.symmStrainMat_apply, q1DispCellJacobian_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at ha hb
    rw [q1NeumannCellDy_left k l _ x₀ hh.ne'] at ha
    rw [q1NeumannCellDy_right k l _ x₀ hh.ne'] at hb
    exact ⟨sub_eq_zero.mp (div_eq_zero_iff.mp (by linarith) |>.resolve_right hh.ne'),
      sub_eq_zero.mp (div_eq_zero_iff.mp (by linarith) |>.resolve_right hh.ne')⟩
  have hshear : ∀ k l : Fin m,
      (isoEmbed u ((k.castSucc, l.succ), 0) - isoEmbed u ((k.castSucc, l.castSucc), 0)) / h +
      (isoEmbed u ((k.succ, l.castSucc), 1) - isoEmbed u ((k.castSucc, l.castSucc), 1)) / h = 0 :=
    fun k l ↦ by
      have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (hstrain0 k l (nd x₀ h k.1)
        ⟨le_rfl, Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _)⟩ (nd x₀ h l.1)
        ⟨le_rfl, Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ _)⟩)
      simp only [q1DispCellStrain_def, TauCeti.PDE.symmStrainMat_apply, q1DispCellJacobian_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at ha
      rw [q1NeumannCellDx_left k l _ x₀ hh.ne', q1NeumannCellDy_left k l _ x₀ hh.ne'] at ha
      linarith
  have heq0 := rigid_motion_pinned_eq_zero hh.ne' (isoEmbed u)
    (by simp [isoEmbed_def]) (by simp [isoEmbed_def]) (by simp [isoEmbed_def])
    hdx0 hdy1 hshear
  have hval := congrFun heq0 d.1
  simpa [isoEmbed_def, d.2] using hval

end PlaneStrainQ1Elasticity

/-! ### 3. Exact Westergaard Neumann Boundary Traction Work -/

section WestergaardBoundaryTractions

/-- Boundary trace of the $Q_1$ vector displacement field on the 4 outer edges of
`[x₀, x₀ + m * h]^2` integrated against the exact Westergaard Cauchy tractions
$\sigma_W(z)\,n$ (`eigenphase.tex`, `\ref{fr6uMc}`, `\ref{xKpcyU}`, `\ref{Y3wM39}`). -/
def q1WestergaardTractionWork (m : ℕ) (a σ₀ x₀ h : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) : ℝ :=
  (∑ l : Fin m, ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
    ∑ α : Fin 2, ∑ j : Fin (m + 1), u ((Fin.last m, j), α) *
      (westergaardStress a σ₀ ⟨Matrix.gridNode1D x₀ h m, y⟩ *ᵥ ![1, 0]) α *
      cellHat1DNeumann l j x₀ h y) +
  (∑ k : Fin m, ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
    ∑ α : Fin 2, ∑ i : Fin (m + 1), u ((i, Fin.last m), α) *
      (westergaardStress a σ₀ ⟨x, Matrix.gridNode1D x₀ h m⟩ *ᵥ ![0, 1]) α *
      cellHat1DNeumann k i x₀ h x) +
  (∑ l : Fin m, ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
    ∑ α : Fin 2, ∑ j : Fin (m + 1), u ((0, j), α) *
      (westergaardStress a σ₀ ⟨x₀, y⟩ *ᵥ ![-1, 0]) α *
      cellHat1DNeumann l j x₀ h y) +
  (∑ k : Fin m, ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
    ∑ α : Fin 2, ∑ i : Fin (m + 1), u ((i, 0), α) *
      (westergaardStress a σ₀ ⟨x, x₀⟩ *ᵥ ![0, -1]) α *
      cellHat1DNeumann k i x₀ h x)

/-- Definitional unfolding of `q1WestergaardTractionWork`. -/
theorem q1WestergaardTractionWork_def (m : ℕ) (a σ₀ x₀ h : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    q1WestergaardTractionWork m a σ₀ x₀ h u =
      (∑ l : Fin m, ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
        ∑ α : Fin 2, ∑ j : Fin (m + 1), u ((Fin.last m, j), α) *
          (westergaardStress a σ₀ ⟨Matrix.gridNode1D x₀ h m, y⟩ *ᵥ ![1, 0]) α *
          cellHat1DNeumann l j x₀ h y) +
      (∑ k : Fin m, ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
        ∑ α : Fin 2, ∑ i : Fin (m + 1), u ((i, Fin.last m), α) *
          (westergaardStress a σ₀ ⟨x, Matrix.gridNode1D x₀ h m⟩ *ᵥ ![0, 1]) α *
          cellHat1DNeumann k i x₀ h x) +
      (∑ l : Fin m, ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
        ∑ α : Fin 2, ∑ j : Fin (m + 1), u ((0, j), α) *
          (westergaardStress a σ₀ ⟨x₀, y⟩ *ᵥ ![-1, 0]) α *
          cellHat1DNeumann l j x₀ h y) +
      (∑ k : Fin m, ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
        ∑ α : Fin 2, ∑ i : Fin (m + 1), u ((i, 0), α) *
          (westergaardStress a σ₀ ⟨x, x₀⟩ *ᵥ ![0, -1]) α *
          cellHat1DNeumann k i x₀ h x) := by rfl

/-- Assembled nodal Westergaard boundary traction load vector on
`(Fin (m + 1) × Fin (m + 1)) × Fin 2`. -/
def q1WestergaardTractionVec (m : ℕ) (a σ₀ x₀ h : ℝ) :
    (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ := fun d ↦
  (if d.1.1 = Fin.last m then
    ∑ l : Fin m, ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
      (westergaardStress a σ₀ ⟨Matrix.gridNode1D x₀ h m, y⟩ *ᵥ ![1, 0]) d.2 *
        cellHat1DNeumann l d.1.2 x₀ h y
    else 0) +
  (if d.1.2 = Fin.last m then
    ∑ k : Fin m, ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
      (westergaardStress a σ₀ ⟨x, Matrix.gridNode1D x₀ h m⟩ *ᵥ ![0, 1]) d.2 *
        cellHat1DNeumann k d.1.1 x₀ h x
    else 0) +
  (if d.1.1 = 0 then
    ∑ l : Fin m, ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
      (westergaardStress a σ₀ ⟨x₀, y⟩ *ᵥ ![-1, 0]) d.2 *
        cellHat1DNeumann l d.1.2 x₀ h y
    else 0) +
  (if d.1.2 = 0 then
    ∑ k : Fin m, ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
      (westergaardStress a σ₀ ⟨x, x₀⟩ *ᵥ ![0, -1]) d.2 *
        cellHat1DNeumann k d.1.1 x₀ h x
    else 0)

/-- Definitional unfolding of `q1WestergaardTractionVec`. -/
theorem q1WestergaardTractionVec_def (m : ℕ) (a σ₀ x₀ h : ℝ) :
    q1WestergaardTractionVec m a σ₀ x₀ h = fun d ↦
      (if d.1.1 = Fin.last m then
        ∑ l : Fin m, ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
          (westergaardStress a σ₀ ⟨Matrix.gridNode1D x₀ h m, y⟩ *ᵥ ![1, 0]) d.2 *
            cellHat1DNeumann l d.1.2 x₀ h y
        else 0) +
      (if d.1.2 = Fin.last m then
        ∑ k : Fin m, ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
          (westergaardStress a σ₀ ⟨x, Matrix.gridNode1D x₀ h m⟩ *ᵥ ![0, 1]) d.2 *
            cellHat1DNeumann k d.1.1 x₀ h x
        else 0) +
      (if d.1.1 = 0 then
        ∑ l : Fin m, ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
          (westergaardStress a σ₀ ⟨x₀, y⟩ *ᵥ ![-1, 0]) d.2 *
            cellHat1DNeumann l d.1.2 x₀ h y
        else 0) +
      (if d.1.2 = 0 then
        ∑ k : Fin m, ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
          (westergaardStress a σ₀ ⟨x, x₀⟩ *ᵥ ![0, -1]) d.2 *
            cellHat1DNeumann k d.1.1 x₀ h x
        else 0) := by rfl

private lemma continuous_westergaardStress_line_v {a : ℝ} (ha : 0 ≤ a) (σ₀ x : ℝ)
    (hx : a < |x|) (i j : Fin 2) :
    Continuous fun y : ℝ ↦ westergaardStress a σ₀ ⟨x, y⟩ i j := by
  have hz_not : ∀ y : ℝ, (⟨x, y⟩ : ℂ) ∈ (crackSlit a)ᶜ := fun y hmem ↦ by
    rw [mem_crackSlit_iff] at hmem; linarith [hmem.2]
  have hmap : Continuous (fun y : ℝ ↦ (⟨x, y⟩ : ℂ)) := by
    rw [show (fun y : ℝ ↦ (⟨x, y⟩ : ℂ)) = fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I from
      funext fun y ↦ Complex.ext (by simp) (by simp)]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hz := (continuousOn_westergaardZ ha σ₀).comp_continuous hmap hz_not
  have hzd := (continuousOn_westergaardZDeriv ha σ₀).comp_continuous hmap hz_not
  have hws (y : ℝ) := westergaardStress_def a σ₀ ⟨x, y⟩
  simp_rw [hws]
  fin_cases i <;> fin_cases j <;> dsimp
  · exact (Complex.continuous_re.comp hz).sub (continuous_id.mul (Complex.continuous_im.comp hzd))
  · exact (continuous_neg.comp continuous_id).mul (Complex.continuous_re.comp hzd)
  · exact (continuous_neg.comp continuous_id).mul (Complex.continuous_re.comp hzd)
  · exact (Complex.continuous_re.comp hz).add (continuous_id.mul (Complex.continuous_im.comp hzd))

private lemma continuous_westergaardStress_line_h {a : ℝ} (ha : 0 ≤ a) (σ₀ y : ℝ)
    (hy : y ≠ 0) (i j : Fin 2) :
    Continuous fun x : ℝ ↦ westergaardStress a σ₀ ⟨x, y⟩ i j := by
  have hz_not : ∀ x : ℝ, (⟨x, y⟩ : ℂ) ∈ (crackSlit a)ᶜ := fun x hmem ↦ by
    rw [mem_crackSlit_iff] at hmem; exact hy hmem.1
  have hmap : Continuous (fun x : ℝ ↦ (⟨x, y⟩ : ℂ)) := by
    rw [show (fun x : ℝ ↦ (⟨x, y⟩ : ℂ)) = fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I from
      funext fun x ↦ Complex.ext (by simp) (by simp)]
    exact Complex.continuous_ofReal.add continuous_const
  have hz := (continuousOn_westergaardZ ha σ₀).comp_continuous hmap hz_not
  have hzd := (continuousOn_westergaardZDeriv ha σ₀).comp_continuous hmap hz_not
  have hws (x : ℝ) := westergaardStress_def a σ₀ ⟨x, y⟩
  simp_rw [hws]
  fin_cases i <;> fin_cases j <;> dsimp
  · exact (Complex.continuous_re.comp hz).sub
      (continuous_const.mul (Complex.continuous_im.comp hzd))
  · exact continuous_const.mul (Complex.continuous_re.comp hzd)
  · exact continuous_const.mul (Complex.continuous_re.comp hzd)
  · exact (Complex.continuous_re.comp hz).add
      (continuous_const.mul (Complex.continuous_im.comp hzd))

private lemma edge_integral_sum {m : ℕ} (x₀ h : ℝ) (g : Fin 2 → ℝ → ℝ)
    (hg : ∀ α, Continuous (g α)) (c : Fin (m + 1) → Fin 2 → ℝ) :
    (∑ k : Fin m, ∫ t in nd x₀ h k.1..nd x₀ h (k.1 + 1),
      ∑ α : Fin 2, ∑ i : Fin (m + 1), c i α * g α t * cellHat1DNeumann k i x₀ h t) =
      ∑ α : Fin 2, ∑ i : Fin (m + 1),
        (∑ k : Fin m, ∫ t in nd x₀ h k.1..nd x₀ h (k.1 + 1),
          g α t * cellHat1DNeumann k i x₀ h t) * c i α := by
  have hint k α i : IntervalIntegrable
      (fun t ↦ c i α * g α t * cellHat1DNeumann k i x₀ h t)
      MeasureTheory.volume (nd x₀ h k.1) (nd x₀ h (k.1 + 1)) :=
    ((continuous_const.mul (hg α)).mul (continuous_cellHat1DNeumann k i x₀ h)).intervalIntegrable
      _ _
  have h1 : (∑ k : Fin m, ∫ t in nd x₀ h k.1..nd x₀ h (k.1 + 1),
      ∑ α : Fin 2, ∑ i : Fin (m + 1), c i α * g α t * cellHat1DNeumann k i x₀ h t) =
      ∑ k : Fin m, ∑ α : Fin 2, ∫ t in nd x₀ h k.1..nd x₀ h (k.1 + 1),
        ∑ i : Fin (m + 1), c i α * g α t * cellHat1DNeumann k i x₀ h t :=
    Finset.sum_congr rfl fun k _ ↦ int_finset_sum Finset.univ fun α _ ↦
      (cont_finset_sum Finset.univ fun i _ ↦ (continuous_const.mul (hg α)).mul
        (continuous_cellHat1DNeumann k i x₀ h)).intervalIntegrable _ _
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [int_finset_sum Finset.univ fun i _ ↦ hint _ α i]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_mul_const]
  congr 1; ext t; ring

private lemma sum_col_eq_dot {m : ℕ} (i₀ : Fin (m + 1)) (L : Fin 2 → Fin (m + 1) → ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    (∑ α : Fin 2, ∑ j : Fin (m + 1), L α j * u ((i₀, j), α)) =
      ∑ d : (Fin (m + 1) × Fin (m + 1)) × Fin 2,
        (if d.1.1 = i₀ then L d.2 d.1.2 else 0) * u d := by
  symm
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
  · simp
  · intro i _ hi; simp [hi]

private lemma sum_row_eq_dot {m : ℕ} (j₀ : Fin (m + 1)) (L : Fin 2 → Fin (m + 1) → ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    (∑ α : Fin 2, ∑ i : Fin (m + 1), L α i * u ((i, j₀), α)) =
      ∑ d : (Fin (m + 1) × Fin (m + 1)) × Fin 2,
        (if d.1.2 = j₀ then L d.2 d.1.1 else 0) * u d := by
  symm
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀)]
  · simp
  · intro j _ hj; simp [hj]

/-- **Exact nodal-load linearity of `q1WestergaardTractionWork`** when the crack `[-a, a]` sits
strictly inside `(x₀, x₀ + m * h)^2`:
`q1WestergaardTractionWork m a σ₀ x₀ h u = q1WestergaardTractionVec m a σ₀ x₀ h ⬝ᵥ u`. -/
theorem q1WestergaardTractionWork_eq_dotProduct {m : ℕ} {a : ℝ} (σ₀ x₀ h : ℝ) (ha : 0 ≤ a)
    (hx_lo : x₀ < -a) (hx_hi : a < x₀ + (m : ℝ) * h)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    q1WestergaardTractionWork m a σ₀ x₀ h u =
      q1WestergaardTractionVec m a σ₀ x₀ h ⬝ᵥ u := by
  have hxm : nd x₀ h m = x₀ + (m : ℝ) * h := Matrix.gridNode1D_def x₀ h m
  have haxR : a < |nd x₀ h m| := by rw [hxm]; exact lt_of_lt_of_le hx_hi (le_abs_self _)
  have haxL : a < |x₀| := by rw [abs_of_neg (by linarith)]; linarith
  have hyT : nd x₀ h m ≠ 0 := by rw [hxm]; linarith
  have hyB : x₀ ≠ 0 := by linarith
  have hc_v : ∀ x, a < |x| → ∀ (n : Fin 2 → ℝ) (α : Fin 2),
      Continuous fun y ↦ (westergaardStress a σ₀ ⟨x, y⟩ *ᵥ n) α := fun x hx n α ↦ by
    have hc := fun r s ↦ continuous_westergaardStress_line_v ha σ₀ x hx r s
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((hc α 0).mul continuous_const).add ((hc α 1).mul continuous_const)
  have hc_h : ∀ y, y ≠ 0 → ∀ (n : Fin 2 → ℝ) (α : Fin 2),
      Continuous fun x ↦ (westergaardStress a σ₀ ⟨x, y⟩ *ᵥ n) α := fun y hy n α ↦ by
    have hc := fun r s ↦ continuous_westergaardStress_line_h ha σ₀ y hy r s
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((hc α 0).mul continuous_const).add ((hc α 1).mul continuous_const)
  have hR := (edge_integral_sum x₀ h _ (hc_v (nd x₀ h m) haxR ![1, 0])
    (fun j α ↦ u ((Fin.last m, j), α))).trans (sum_col_eq_dot (Fin.last m) _ u)
  have hT := (edge_integral_sum x₀ h _ (hc_h (nd x₀ h m) hyT ![0, 1])
    (fun i α ↦ u ((i, Fin.last m), α))).trans (sum_row_eq_dot (Fin.last m) _ u)
  have hL := (edge_integral_sum x₀ h _ (hc_v x₀ haxL ![-1, 0])
    (fun j α ↦ u ((0, j), α))).trans (sum_col_eq_dot 0 _ u)
  have hB := (edge_integral_sum x₀ h _ (hc_h x₀ hyB ![0, -1])
    (fun i α ↦ u ((i, 0), α))).trans (sum_row_eq_dot 0 _ u)
  rw [q1WestergaardTractionWork_def]
  rw [hR, hT, hL, hB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [dotProduct, q1WestergaardTractionVec_def, add_mul]

end WestergaardBoundaryTractions

/-! ### 4. Quadratic Linear-System Minimization -/

section QuadraticSubproblems

/-- Quadratic subproblem energy $\frac{1}{2} x^{\mathsf{T}} A x - b^{\mathsf{T}} x$. -/
def quadraticEnergy {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - b ⬝ᵥ x

/-- Definitional unfolding of `quadraticEnergy`. -/
theorem quadraticEnergy_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b x : n → ℝ) :
    quadraticEnergy A b x = (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - b ⬝ᵥ x := by rfl

/-- Second-order Taylor expansion of `quadraticEnergy A b` when `A` is symmetric. -/
theorem quadraticEnergy_sub_eq_of_isSymm {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (b x y : n → ℝ) :
    quadraticEnergy A b y - quadraticEnergy A b x =
      (y - x) ⬝ᵥ (A *ᵥ x - b) + (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (A *ᵥ (y - x))) := by
  have hsym : x ⬝ᵥ (A *ᵥ (y - x)) = (y - x) ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  have hb : b ⬝ᵥ y - b ⬝ᵥ x = (y - x) ⬝ᵥ b := by
    rw [dotProduct_comm b y, dotProduct_comm b x, ← sub_dotProduct]
  rw [quadraticEnergy_def, quadraticEnergy_def]
  conv_lhs => arg 1; arg 1; arg 2; rw [show y = x + (y - x) by ext i; simp]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_sub, hsym]
  linarith

/-- Every solution `A *ᵥ x = b` for `A.PosDef` is the unique global minimizer of
`quadraticEnergy`. -/
theorem quadraticEnergy_le_of_mulVec_eq {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosDef) {b x : n → ℝ} (hx : A *ᵥ x = b) (y : n → ℝ) :
    quadraticEnergy A b x ≤ quadraticEnergy A b y ∧
      (quadraticEnergy A b y = quadraticEnergy A b x ↔ y = x) := by
  have hdiff := quadraticEnergy_sub_eq_of_isSymm (by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq) b x y
  rw [hx, sub_self, dotProduct_zero, zero_add] at hdiff
  by_cases hyx : y = x
  · subst hyx; exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have h := (posDef_iff_dotProduct_mulVec.mp hA).2 (sub_ne_zero.mpr hyx)
    rw [star_trivial] at h
    exact ⟨by linarith, ⟨fun _ ↦ False.elim (by linarith), fun h0 ↦ False.elim (hyx h0)⟩⟩

end QuadraticSubproblems

end Papers.arxiv_2101_12520
