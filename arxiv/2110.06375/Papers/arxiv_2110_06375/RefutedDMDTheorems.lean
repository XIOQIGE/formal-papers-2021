module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Viguerie, Gabriel F. Barros, Malú
   Grave, Alessandro Reali, Alvaro L. G. A. Coutinho, "Coupled and Uncoupled Dynamic Mode
   Decomposition in Multi-Compartmental Systems with Applications to Epidemiological and
   Additive Manufacturing Problems", arXiv:2110.06375 (v1), https://arxiv.org/abs/2110.06375,
   DOI: https://doi.org/10.1016/j.cma.2022.114600. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_06375.DMDOperator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic

/-!
# Refutations and Standing-Hypothesis Non-Vacuity for Section 3.1 DMD Claims

This module formalizes the mathematical analysis of Section 3.1
(`sections/3_methodology.tex:63-126`) of Viguerie, Barros, Grave, Reali, and Coutinho
(`arXiv:2110.06375v1`).

While one-step / training-subspace mass conservation and permutation equivariance hold
(`DMDOperator.lean`), four compiled claims in Section 3.1 are false as stated in general even when
every standing and local hypothesis of Sections 2–3 is satisfied:

1. **Theorem 1** (`sections/3_methodology.tex:65-68`, Eq. `(condition2)`): all-time mass
   conservation of the coupled DMD reconstruction (`theorem1_exactOperator_disproof`,
   `theorem1_projected_disproof`, `theorem1_exactModal_disproof`, and continuous spatial
   integral `theorem1_spatial_disproof`).
2. **Theorem 2 (first claim)** (`sections/3_methodology.tex:95-98`): subset compartment mass
   conservation under coupled DMD (`theorem2_subset_mass_disproof`).
3. **Remark 2** (`sections/3_methodology.tex:125-126`): preservation of original compartment mass
   when augmenting the state space with a nonlinear observable `g(u₁, u₂)`
   (`remark2_augmented_observable_disproof`).
4. **Theorem 3** (`sections/3_methodology.tex:111-121`, Eq. `(positivityThm)`): uniform `L¹` error
   boundedness under non-negativity of both the true states `u_i ≥ 0` and the coupled DMD
   reconstructions `ũ_i ≥ 0` across all discrete time steps (`theorem3_l1_error_unbounded_disproof`
   and spatial `theorem3_spatial_l1_error_unbounded_disproof`).

All declarations live strictly in `namespace Papers.arxiv_2110_06375` and compile solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2110_06375

open Matrix MeasureTheory
open scoped ComplexOrder

public section

/-! ### 1. Standing Hypotheses and Spatial Conservation Predicates (Sections 2 & 3.1) -/

section StandingHypotheses

/-- Discrete-time compartmental mass conservation Eq. `(constantSum)`: at every discrete time
`k : ℕ`, the total mass summed over all `n` compartments and `s` spatial nodes equals `M`. -/
def DiscreteCompartmentMassConst {n s : ℕ} (u : ℕ → Fin n → Fin s → ℝ) (M : ℝ) : Prop :=
  ∀ k : ℕ, (∑ c : Fin n, ∑ x : Fin s, u k c x) = M

theorem discreteCompartmentMassConst_def {n s : ℕ} (u : ℕ → Fin n → Fin s → ℝ) (M : ℝ) :
    DiscreteCompartmentMassConst u M ↔ ∀ k : ℕ, (∑ c : Fin n, ∑ x : Fin s, u k c x) = M :=
  Iff.rfl

/-- Componentwise non-negativity `u_i(x, t_k) ≥ 0` across all time steps, compartments, and
spatial nodes (`sections/3_methodology.tex:111`). -/
def DiscreteCompartmentNonneg {n s : ℕ} (u : ℕ → Fin n → Fin s → ℝ) : Prop :=
  ∀ (k : ℕ) (c : Fin n) (x : Fin s), 0 ≤ u k c x

theorem discreteCompartmentNonneg_def {n s : ℕ} (u : ℕ → Fin n → Fin s → ℝ) :
    DiscreteCompartmentNonneg u ↔ ∀ (k : ℕ) (c : Fin n) (x : Fin s), 0 ≤ u k c x :=
  Iff.rfl

/-- Coupled exact DMD state at discrete step `k` trained on the first `m + 1` snapshots
`u 0, …, u m` (`sections/2_fem_dmd.tex:62-69`, `sections/3_methodology.tex:30-50`). -/
@[expose] noncomputable def coupledExactDMDState {n s m : ℕ} (u : ℕ → Fin n → Fin s → ℝ)
    (k : ℕ) : Fin n → Fin s → ℝ :=
  let Y₁ := snapshotLeft fun j : Fin (m + 1) ↦ coupledState (u j)
  let Y₂ := snapshotRight fun j : Fin (m + 1) ↦ coupledState (u j)
  fun c ↦ compartmentSlice (exactDMDState Y₁ Y₂ (coupledState (u 0)) k) c

theorem coupledExactDMDState_def {n s m : ℕ} (u : ℕ → Fin n → Fin s → ℝ) (k : ℕ) :
    coupledExactDMDState (m := m) u k =
      let Y₁ := snapshotLeft fun j : Fin (m + 1) ↦ coupledState (u j)
      let Y₂ := snapshotRight fun j : Fin (m + 1) ↦ coupledState (u j)
      fun c ↦ compartmentSlice (exactDMDState Y₁ Y₂ (coupledState (u 0)) k) c := rfl

/-- Continuous-domain spatial mass conservation Eq. `(condition1)` on `Ω = [0, 1] ⊂ ℝ`:
`∫ x in Icc (0 : ℝ) 1, (u₁(x, t_k) + … + u_n(x, t_k)) = M` for all `k : ℕ`. -/
def SpatialCompartmentMassConst {n : ℕ} (u : ℕ → Fin n → ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ k : ℕ, (∫ x in Set.Icc (0 : ℝ) 1, ∑ c : Fin n, u k c x) = M

theorem spatialCompartmentMassConst_def {n : ℕ} (u : ℕ → Fin n → ℝ → ℝ) (M : ℝ) :
    SpatialCompartmentMassConst u M ↔
      ∀ k : ℕ, (∫ x in Set.Icc (0 : ℝ) 1, ∑ c : Fin n, u k c x) = M :=
  Iff.rfl

private lemma coupledState_two_two (w : Fin 2 → Fin 2 → ℝ) :
    coupledState w = ![w 0 0, w 0 1, w 1 0, w 1 1] := by
  ext i
  fin_cases i
  · exact coupledState_finProdFinEquiv w 0 0
  · exact coupledState_finProdFinEquiv w 0 1
  · exact coupledState_finProdFinEquiv w 1 0
  · exact coupledState_finProdFinEquiv w 1 1

/-- Standing-hypothesis non-vacuity witness
(`sections/2_fem_dmd.tex`, `sections/3_methodology.tex`):
there exists a non-trivial, non-constant, non-negative multi-compartment system (`n = 2`, `s = 2`,
`m = 2`, positive total mass `M = 3`) exchanging mass across compartments and spatial nodes,
satisfying both `DiscreteCompartmentMassConst` and `SpatialCompartmentMassConst` on `[0, 1]`,
for which coupled exact DMD also conserves mass for all `k : ℕ`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (u : ℕ → Fin 2 → Fin 2 → ℝ) (u_cont : ℕ → Fin 2 → ℝ → ℝ),
      DiscreteCompartmentNonneg u ∧
      DiscreteCompartmentMassConst u 3 ∧
      u 0 ≠ u 1 ∧
      u 1 ≠ u 2 ∧
      (∀ k : ℕ, (∑ c : Fin 2, ∑ x : Fin 2, coupledExactDMDState (m := 2) u k c x) = 3) ∧
      SpatialCompartmentMassConst u_cont 3 := by
  let s0 : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![0, 0]]
  let s1 : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 0]]
  let s2 : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]
  let u : ℕ → Fin 2 → Fin 2 → ℝ
    | 0 => s0
    | 1 => s1
    | _ + 2 => s2
  let u_cont : ℕ → Fin 2 → ℝ → ℝ := fun k c x ↦
    if x < 1 / 2 then 2 * u k c 0 else 2 * u k c 1
  have hmass : DiscreteCompartmentMassConst u 3 := by
    intro k
    rcases k with _ | _ | k <;>
      simp [u, s0, s1, s2, Fin.sum_univ_two] <;> norm_num
  have hnonneg : DiscreteCompartmentNonneg u := by
    intro k c x
    rcases k with _ | _ | k <;> fin_cases c <;> fin_cases x <;>
      simp [u, s0, s1, s2]
  have hne01 : u 0 ≠ u 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [u, s0, s1] at h00
  have hne12 : u 1 ≠ u 2 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [u, s1, s2] at h00
  let Y₁ := snapshotLeft fun j : Fin 3 ↦ coupledState (u j)
  let Y₂ := snapshotRight fun j : Fin 3 ↦ coupledState (u j)
  have hInv : ∀ j : Fin 2, ∃ c : Fin 2 → ℝ, Y₁ *ᵥ c = Y₂.col j := by
    intro j
    fin_cases j
    · refine ⟨![0, 1], ?_⟩
      ext i
      fin_cases i <;>
        simp [Y₁, Y₂, snapshotLeft_apply, snapshotRight_apply, coupledState_two_two, u, s0, s1,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![-1, 2], ?_⟩
      ext i
      fin_cases i
      · simp [Y₁, Y₂, snapshotLeft_apply, snapshotRight_apply, coupledState_two_two, u, s0, s1,
          s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [Y₁, Y₂, snapshotLeft_apply, snapshotRight_apply, coupledState_two_two, u, s0, s1,
          s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      · simp [Y₁, Y₂, snapshotLeft_apply, snapshotRight_apply, coupledState_two_two, u, s0, s1,
          s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [Y₁, Y₂, snapshotLeft_apply, snapshotRight_apply, coupledState_two_two, u, s0, s1,
          s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have honeLeft : (fun _ : Fin (2 * 2) ↦ (1 : ℝ)) ᵥ* Y₁ = fun _ ↦ 3 := by
    ext j
    fin_cases j
    · simp [Y₁, snapshotLeft_apply, coupledState_two_two, u, s0, s1, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four]; norm_num
    · simp [Y₁, snapshotLeft_apply, coupledState_two_two, u, s0, s1, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four]; norm_num
  have honeRight : (fun _ : Fin (2 * 2) ↦ (1 : ℝ)) ᵥ* Y₂ = fun _ ↦ 3 := by
    ext j
    fin_cases j <;>
      (simp [Y₂, snapshotRight_apply, coupledState_two_two, u, s1, s2, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four]; norm_num)
  have hu₀ : ∃ c : Fin 2 → ℝ, Y₁ *ᵥ c = coupledState (u 0) := by
    refine ⟨![1, 0], ?_⟩
    ext i
    fin_cases i <;>
      simp [Y₁, snapshotLeft_apply, coupledState_two_two, u, s0, s1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hdmdMass : ∀ k : ℕ, (∑ c : Fin 2, ∑ x : Fin 2, coupledExactDMDState (m :=
    2) u k c x) = 3 := by
    intro k
    have hcons := (exactDMDOperator_invariant_conservation Y₁ Y₂ (fun _ ↦ 1) 3
      honeLeft honeRight hInv hu₀ k).2
    have h0 : (fun _ : Fin (2 * 2) ↦ (1 : ℝ)) ⬝ᵥ coupledState (u 0) = 3 := by
      simp [coupledState_two_two, u, s0, dotProduct, Fin.sum_univ_four]
      norm_num
    rw [h0] at hcons
    simpa [coupledExactDMDState, Y₁, Y₂, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
      finProdFinEquiv, add_assoc] using hcons
  have hspatial : SpatialCompartmentMassConst u_cont 3 := by
    intro k
    have hsum : (fun x : ℝ ↦ ∑ c : Fin 2, u_cont k c x) =
        fun x ↦ if x < 1 / 2 then 2 * ∑ c : Fin 2, u k c 0 else 2 * ∑ c : Fin 2, u k c 1 := by
      ext x
      simp only [u_cont, Fin.sum_univ_two]
      split_ifs <;> ring
    rw [hsum]
    have hsplit : Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨h0, h1⟩
        by_cases hlt : x < 1 / 2
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr ⟨not_lt.mp hlt, h1⟩
      · rintro (⟨h0, hlt⟩ | ⟨hge, h1⟩) <;> exact ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Icc (1 / 2 : ℝ) 1) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    have hint1 : IntegrableOn
        (fun x : ℝ ↦ if x < 1 / 2 then 2 * ∑ c : Fin 2, u k c 0 else 2 * ∑ c : Fin 2, u k c 1)
        (Set.Ico (0 : ℝ) (1 / 2)) :=
      IntegrableOn.congr_fun
        (integrableOn_const (C := 2 * ∑ c : Fin 2, u k c 0) (hs := measure_Ico_lt_top.ne))
        (fun x hx ↦ by
          split_ifs with hlt
          · rfl
          · exact absurd hx.2 hlt)
        measurableSet_Ico
    have hint2 : IntegrableOn
        (fun x : ℝ ↦ if x < 1 / 2 then 2 * ∑ c : Fin 2, u k c 0 else 2 * ∑ c : Fin 2, u k c 1)
        (Set.Icc (1 / 2 : ℝ) 1) :=
      IntegrableOn.congr_fun
        (integrableOn_const (C := 2 * ∑ c : Fin 2, u k c 1) (hs := measure_Icc_lt_top.ne))
        (fun x hx ↦ by
          split_ifs with hlt
          · exact absurd hlt (not_lt.mpr hx.1)
          · rfl)
        measurableSet_Icc
    rw [hsplit, setIntegral_union hdisj measurableSet_Icc hint1 hint2]
    have hi1 : (∫ x in Set.Ico (0 : ℝ) (1 / 2),
        if x < 1 / 2 then 2 * ∑ c : Fin 2, u k c 0 else 2 * ∑ c : Fin 2, u k c 1) =
        ∑ c : Fin 2, u k c 0 := by
      have hcongr : Set.EqOn
          (fun x : ℝ ↦ if x < 1 / 2 then 2 * ∑ c : Fin 2, u k c 0 else 2 * ∑ c : Fin 2, u k c 1)
          (fun _ ↦ 2 * ∑ c : Fin 2, u k c 0) (Set.Ico (0 : ℝ) (1 / 2)) := by
        intro x hx
        change (if x < 1 / 2 then 2 * ∑ c : Fin 2, u k c 0 else 2 * ∑ c : Fin 2, u k c 1) = _
        split_ifs with hlt
        · rfl
        · exact absurd hx.2 hlt
      rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, Measure.real_def,
        Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
      ring
    have hi2 : (∫ x in Set.Icc (1 / 2 : ℝ) 1,
        if x < 1 / 2 then 2 * ∑ c : Fin 2, u k c 0 else 2 * ∑ c : Fin 2, u k c 1) =
        ∑ c : Fin 2, u k c 1 := by
      have hcongr : Set.EqOn
          (fun x : ℝ ↦ if x < 1 / 2 then 2 * ∑ c : Fin 2, u k c 0 else 2 * ∑ c : Fin 2, u k c 1)
          (fun _ ↦ 2 * ∑ c : Fin 2, u k c 1) (Set.Icc (1 / 2 : ℝ) 1) := by
        intro x hx
        change (if x < 1 / 2 then 2 * ∑ c : Fin 2, u k c 0 else 2 * ∑ c : Fin 2, u k c 1) = _
        split_ifs with hlt
        · exact absurd hlt (not_lt.mpr hx.1)
        · rfl
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, Measure.real_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      ring
    rw [hi1, hi2]
    have hk := hmass k
    simp only [Fin.sum_univ_two] at hk ⊢
    linarith
  exact ⟨u, u_cont, hnonneg, hmass, hne01, hne12, hdmdMass, hspatial⟩

end StandingHypotheses

/-! ### 2. Private Counterexample Trajectory & Exact Pseudoinverse Identities -/

section CounterexampleHelpers

private lemma coupledState_two_one (w : Fin 2 → Fin 1 → ℝ) :
    coupledState w = ![w 0 0, w 1 0] := by
  ext i
  fin_cases i
  · exact coupledState_finProdFinEquiv w 0 0
  · exact coupledState_finProdFinEquiv w 1 0

private lemma coupledState_three_one (w : Fin 3 → Fin 1 → ℝ) :
    coupledState w = ![w 0 0, w 1 0, w 2 0] := by
  ext i
  fin_cases i
  · exact coupledState_finProdFinEquiv w 0 0
  · exact coupledState_finProdFinEquiv w 1 0
  · exact coupledState_finProdFinEquiv w 2 0

private def flipTraj : ℕ → Fin 2 → Fin 1 → ℝ
  | 0 => ![![1], ![0]]
  | _ + 1 => ![![0], ![1]]

private lemma flipTraj_mass : DiscreteCompartmentMassConst flipTraj 1 := by
  intro k
  rcases k with _ | k <;> simp [flipTraj, Fin.sum_univ_two]

private lemma flipTraj_nonneg : DiscreteCompartmentNonneg flipTraj := by
  intro k c x
  rcases k with _ | k <;> fin_cases c <;> fin_cases x <;> simp [flipTraj]

private def flipY₁ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

private def flipY₂ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

private def flipG : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

private lemma flipY₁_eq :
    snapshotLeft (fun j : Fin 2 ↦ coupledState (flipTraj j)) = flipY₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [snapshotLeft_apply, coupledState_two_one, flipTraj, flipY₁]

private lemma flipY₂_eq :
    snapshotRight (fun j : Fin 2 ↦ coupledState (flipTraj j)) = flipY₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [snapshotRight_apply, coupledState_two_one, flipTraj, flipY₂]

private lemma flipY₁_pinv : flipY₁.pinv = flipG := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;>
      (fin_cases j; simp [flipY₁, flipG, Matrix.mul_apply, Fin.sum_univ_two])
  · ext i j; fin_cases i; fin_cases j <;>
      simp [flipY₁, flipG, Matrix.mul_apply]
  · have hprod : flipY₁ * flipG = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [flipY₁, flipG, Matrix.mul_apply]
    rw [hprod]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hprod : flipG * flipY₁ = !![1] := by
      ext i j; fin_cases i; fin_cases j
      simp [flipY₁, flipG, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hprod]
    ext i j; fin_cases i; fin_cases j; simp

private lemma flip_exactDMDOperator :
    exactDMDOperator flipY₁ flipY₂ = !![0, 0; 1, 0] := by
  rw [exactDMDOperator_def, flipY₁_pinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [flipY₂, flipG, Matrix.mul_apply]

private lemma flip_exactDMDState_two :
    exactDMDState flipY₁ flipY₂ (coupledState (flipTraj 0)) 2 = 0 := by
  rw [exactDMDState_succ, exactDMDState_succ, exactDMDState_zero, flip_exactDMDOperator]
  ext i; fin_cases i <;>
    simp [coupledState_two_one, flipTraj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end CounterexampleHelpers

/-! ### 3. Refutation of Theorem 1 (Exact, Projected, Modal, and Spatial Formulations) -/

section Theorem1Disproofs

/-- **Formal Refutation of Theorem 1 (Exact Coupled DMD Operator)**
(`sections/3_methodology.tex:65-68`, Eq. `(condition2)`):
even when a multi-compartment system satisfies `0 ≤ u_i` and exact mass conservation
`∑_i u_i(t_k) = M` for all `k : ℕ`, the coupled exact DMD reconstruction `ũ_k = (Y₂ Y₁⁺)^k u₀`
fails to conserve mass beyond the training range (`M_DMD(2) = 0 ≠ 1`). -/
theorem theorem1_exactOperator_disproof :
    ¬ (∀ (n s m : ℕ) [NeZero n] [NeZero s] [NeZero m]
        (u : ℕ → Fin n → Fin s → ℝ) (M : ℝ),
        DiscreteCompartmentNonneg u →
        DiscreteCompartmentMassConst u M →
        ∀ k : ℕ, (∑ c : Fin n, ∑ x : Fin s, coupledExactDMDState (m := m) u k c x) = M) := by
  intro hAll
  have h2 := hAll 2 1 1 flipTraj 1 flipTraj_nonneg flipTraj_mass 2
  have hzero : (∑ c : Fin 2, ∑ x : Fin 1, coupledExactDMDState (m := 1) flipTraj 2 c x) = 0 := by
    simp only [coupledExactDMDState_def, flipY₁_eq, flipY₂_eq, flip_exactDMDState_two,
      compartmentSlice_apply, Pi.zero_apply, Finset.sum_const_zero]
  linarith

/-- **Formal Refutation of Theorem 1 (SVD-Projected Coupled DMD)**
(`sections/2_fem_dmd.tex:76-85`, `sections/3_methodology.tex:65-68`):
even with an exact full-rank compact SVD `Y₁ = Uᵣ Σᵣ Vᵣᵀ` (`r = 1 = rank Y₁`, `Σᵣ > 0`), the
projected DMD trajectory `ũ_k = Uᵣ Ã^k Uᵣᵀ u₀` fails to conserve mass at `k = 2`. -/
theorem theorem1_projected_disproof :
    ¬ (∀ (n s m r : ℕ) [NeZero n] [NeZero s] [NeZero m]
        (u : ℕ → Fin n → Fin s → ℝ) (M : ℝ)
        (D : CompactSVD (n * s) m r),
        D.IsCompactSVD (snapshotLeft fun j : Fin (m + 1) ↦ coupledState (u j)) →
        (∀ i : Fin r, 0 < D.s i) →
        DiscreteCompartmentNonneg u →
        DiscreteCompartmentMassConst u M →
        ∀ k : ℕ,
          (∑ c : Fin n, ∑ x : Fin s,
            compartmentSlice
              (projectedDMDState D (snapshotRight fun j : Fin (m + 1) ↦ coupledState (u j))
                (coupledState (u 0)) k) c x) = M) := by
  intro hAll
  let D : CompactSVD (2 * 1) 1 1 := {
    U := !![1; 0]
    s := ![1]
    V := !![1]
  }
  have hD : D.IsCompactSVD (snapshotLeft fun j : Fin 2 ↦ coupledState (flipTraj j)) := by
    rw [flipY₁_eq, D.isCompactSVD_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply]
    · intro i; fin_cases i; simp [D]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [D, flipY₁, Matrix.CompactSVD.eval_apply]
  have hs : ∀ i : Fin 1, 0 < D.s i := fun i ↦ by fin_cases i; simp [D]
  have h2 := hAll 2 1 1 1 flipTraj 1 D hD hs flipTraj_nonneg flipTraj_mass 2
  have hred : reducedDMDOperator D flipY₂ = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [reducedDMDOperator_def, D, flipY₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hproj :
      projectedDMDState D (snapshotRight fun j : Fin 2 ↦ coupledState (flipTraj j))
        (coupledState (flipTraj 0)) 2 = 0 := by
    rw [flipY₂_eq, projectedDMDState_def, hred]
    ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct]
  simp only [hproj, compartmentSlice_apply, Pi.zero_apply, Finset.sum_const_zero] at h2
  norm_num at h2

/-- **Formal Refutation of Theorem 1 (Exact Modal Coupled DMD)**
(`sections/2_fem_dmd.tex:89-107`, `sections/3_methodology.tex:65-68`):
with exact SVD `Y₁ = Uᵣ Σᵣ Vᵣᵀ`, eigendecomposition `Ã W = W Λ`, DMD modes `Ψ = Y₂ Vᵣ Σᵣ⁻¹ W`,
and modal coordinates `b = Ψ⁺ u₀`, the modal reconstruction `ũ_k = Ψ Λ^k b` also fails to
conserve mass (`M_modal(2) = 0 ≠ 1`). -/
theorem theorem1_exactModal_disproof :
    ¬ (∀ (n s m r : ℕ) [NeZero n] [NeZero s] [NeZero m]
        (u : ℕ → Fin n → Fin s → ℝ) (M : ℝ)
        (D : CompactSVD (n * s) m r) (W Lambda : Matrix (Fin r) (Fin r) ℝ),
        D.IsCompactSVD (snapshotLeft fun j : Fin (m + 1) ↦ coupledState (u j)) →
        (∀ i : Fin r, 0 < D.s i) →
        reducedDMDOperator D (snapshotRight fun j : Fin (m + 1) ↦ coupledState (u j)) * W =
          W * Lambda →
        IsUnit W →
        DiscreteCompartmentNonneg u →
        DiscreteCompartmentMassConst u M →
        ∀ k : ℕ,
          (∑ c : Fin n, ∑ x : Fin s,
            compartmentSlice
              (exactModalDMDState
                (exactDMDModes D (snapshotRight fun j : Fin (m + 1) ↦ coupledState (u j)) W)
                Lambda (coupledState (u 0)) k) c x) = M) := by
  intro hAll
  let D : CompactSVD (2 * 1) 1 1 := { U := !![1; 0], s := ![1], V := !![1] }
  have hD : D.IsCompactSVD (snapshotLeft fun j : Fin 2 ↦ coupledState (flipTraj j)) := by
    rw [flipY₁_eq, D.isCompactSVD_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply]
    · intro i; fin_cases i; simp [D]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [D, flipY₁, Matrix.CompactSVD.eval_apply]
  have hs : ∀ i : Fin 1, 0 < D.s i := fun i ↦ by fin_cases i; simp [D]
  have hred : reducedDMDOperator D (snapshotRight fun j : Fin 2 ↦ coupledState (flipTraj j)) =
    0 := by
    rw [flipY₂_eq]
    ext i j; fin_cases i; fin_cases j
    simp [reducedDMDOperator_def, D, flipY₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hEig : reducedDMDOperator D (snapshotRight fun j : Fin 2 ↦ coupledState (flipTraj j)) *
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : Matrix (Fin 1) (Fin 1) ℝ) * 0 := by
    rw [hred]; simp
  have h2 := hAll 2 1 1 1 flipTraj 1 D 1 0 hD hs hEig isUnit_one flipTraj_nonneg flipTraj_mass 2
  have hmod :
      exactModalDMDState
        (exactDMDModes D (snapshotRight fun j : Fin 2 ↦ coupledState (flipTraj j)) 1)
        0 (coupledState (flipTraj 0)) 2 = 0 := by
    simp [exactModalDMDState_def]
  simp only [hmod, compartmentSlice_apply, Pi.zero_apply, Finset.sum_const_zero] at h2
  norm_num at h2

/-- **Formal Refutation of Theorem 1 (Continuous Spatial Integral Formulation)**
(`sections/3_methodology.tex:65-68`, Eqs. `(condition1)`–`(condition2)`):
for spatial fields `u_c(x, t_k)` on `Ω = [0, 1] ⊂ ℝ` satisfying `∫_Ω (u₁ + u₂) dΩ = 1` for every
`k : ℕ`, the coupled DMD spatial reconstruction fails `∫_Ω (ũ₁ + ũ₂) dΩ = 1` at `k = 2`. -/
theorem theorem1_spatial_disproof :
    ¬ (∀ (n s m : ℕ) [NeZero n] [NeZero s] [NeZero m]
        (u_grid : ℕ → Fin n → Fin s → ℝ)
        (u_field : ℕ → Fin n → ℝ → ℝ) (M : ℝ),
        (∀ (k : ℕ) (c : Fin n) (x : ℝ), 0 ≤ u_field k c x) →
        SpatialCompartmentMassConst u_field M →
        DiscreteCompartmentMassConst u_grid M →
        (∀ (k : ℕ) (c : Fin n),
          (∫ x in Set.Icc (0 : ℝ) 1, u_field k c x) = ∑ j : Fin s, u_grid k c j) →
        ∀ k : ℕ,
          (∫ _x in Set.Icc (0 : ℝ) 1,
            ∑ c : Fin n, ∑ j : Fin s, coupledExactDMDState (m := m) u_grid k c j) = M) := by
  intro hAll
  let u_field : ℕ → Fin 2 → ℝ → ℝ := fun k c _ ↦ flipTraj k c 0
  have hnonneg : ∀ (k : ℕ) (c : Fin 2) (x : ℝ), 0 ≤ u_field k c x :=
    fun k c _ ↦ flipTraj_nonneg k c 0
  have hspatial : SpatialCompartmentMassConst u_field 1 := by
    intro k
    have hcongr : Set.EqOn (fun x : ℝ ↦ ∑ c : Fin 2, u_field k c x) (fun _ ↦ (1 : ℝ))
        (Set.Icc (0 : ℝ) 1) := by
      intro x _
      have hk := flipTraj_mass k
      simpa [u_field, Fin.sum_univ_two] using hk
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, Measure.real_def,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    norm_num
  have hmatch : ∀ (k : ℕ) (c : Fin 2),
      (∫ x in Set.Icc (0 : ℝ) 1, u_field k c x) = ∑ j : Fin 1, flipTraj k c j := by
    intro k c
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one]
    simp
  have h2 := hAll 2 1 1 flipTraj u_field 1 hnonneg hspatial flipTraj_mass hmatch 2
  have hzero : (∑ c : Fin 2, ∑ j : Fin 1, coupledExactDMDState (m := 1) flipTraj 2 c j) = 0 := by
    simp only [coupledExactDMDState_def, flipY₁_eq, flipY₂_eq, flip_exactDMDState_two,
      compartmentSlice_apply, Pi.zero_apply, Finset.sum_const_zero]
  simp only [hzero, integral_zero] at h2
  norm_num at h2

end Theorem1Disproofs

/-! ### 4. Refutation of Theorem 2 (Subset Mass Conservation) & Remark 2 (Nonlinear Observables) -/

section Theorem2AndRemark2Disproofs

private def subsetTraj : ℕ → Fin 3 → Fin 1 → ℝ
  | 0 => ![![1], ![0], ![0]]
  | _ + 1 => ![![0], ![1], ![1]]

private def subY₁ : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]

private def subY₂ : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 1]

private def subG : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]

private lemma subY₁_eq :
    snapshotLeft (fun j : Fin 2 ↦ coupledState (subsetTraj j)) = subY₁ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [snapshotLeft_apply, coupledState_three_one, subsetTraj, subY₁]

private lemma subY₂_eq :
    snapshotRight (fun j : Fin 2 ↦ coupledState (subsetTraj j)) = subY₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [snapshotRight_apply, coupledState_three_one, subsetTraj, subY₂]

private lemma subY₁_pinv : subY₁.pinv = subG := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;>
      (fin_cases j; simp [subY₁, subG, Matrix.mul_apply, Fin.sum_univ_three])
  · ext i j; fin_cases i; fin_cases j <;>
      simp [subY₁, subG, Matrix.mul_apply]
  · have hprod : subY₁ * subG = !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [subY₁, subG, Matrix.mul_apply]
    rw [hprod]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hprod : subG * subY₁ = !![1] := by
      ext i j; fin_cases i; fin_cases j
      simp [subY₁, subG, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hprod]
    ext i j; fin_cases i; fin_cases j; simp

private lemma sub_exactDMDState_two :
    exactDMDState subY₁ subY₂ (coupledState (subsetTraj 0)) 2 = 0 := by
  rw [exactDMDState_succ, exactDMDState_succ, exactDMDState_zero, exactDMDOperator_def, subY₁_pinv]
  ext i; fin_cases i <;>
    simp [coupledState_three_one, subsetTraj, subY₂, subG, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_three]

/-- **Formal Refutation of Theorem 2 (First Claim — Subset Compartment Mass Conservation)**
(`sections/3_methodology.tex:95-98`):
even when compartments `{0, 1}` in a 3-compartment system satisfy `u_0 + u_1 = 1` for all `k : ℕ`,
the coupled DMD reconstruction over `{0, 1, 2}` fails to conserve the subset mass `ũ_0 + ũ_1`
(`M_sub(2) = 0 ≠ 1`). (By contrast, the second claim of Theorem 2 — permutation equivariance
`P A P⁻¹ = Â` — holds unconditionally and is proved in `DMDOperator.lean`.) -/
theorem theorem2_subset_mass_disproof :
    ¬ (∀ (n s m : ℕ) [NeZero n] [NeZero s] [NeZero m]
        (u : ℕ → Fin n → Fin s → ℝ) (S : Finset (Fin n)) (M : ℝ),
        DiscreteCompartmentNonneg u →
        (∀ k : ℕ, (∑ c ∈ S, ∑ x : Fin s, u k c x) = M) →
        ∀ k : ℕ,
          (∑ c ∈ S, ∑ x : Fin s, coupledExactDMDState (m := m) u k c x) = M) := by
  intro hAll
  let S : Finset (Fin 3) := {0, 1}
  have hnonneg : DiscreteCompartmentNonneg subsetTraj := by
    intro k c x
    rcases k with _ | _ | k <;> fin_cases c <;> fin_cases x <;> simp [subsetTraj]
  have hsub : ∀ k : ℕ, (∑ c ∈ S, ∑ x : Fin 1, subsetTraj k c x) = 1 := by
    intro k
    rcases k with _ | _ | k <;> simp [S, subsetTraj]
  have h2 := hAll 3 1 1 subsetTraj S 1 hnonneg hsub 2
  have hzero : (∑ c ∈ S, ∑ x : Fin 1, coupledExactDMDState (m := 1) subsetTraj 2 c x) = 0 := by
    simp only [coupledExactDMDState_def, subY₁_eq, subY₂_eq, sub_exactDMDState_two,
      compartmentSlice_apply, Pi.zero_apply, Finset.sum_const_zero]
  linarith

/-- **Formal Refutation of Remark 2 (Nonlinear Observable Augmentation)**
(`sections/3_methodology.tex:125-126`):
for a two-compartment system `(u₁, u₂)` with `u₁ + u₂ = 1` at every time step and a nonlinear
observable `g(u₁, u₂) = u₂ ^ 2`, performing coupled DMD on the augmented state `[u₁, u₂, g(u₁, u₂)]`
does not preserve `ũ₁ + ũ₂ = 1` (`ũ₁(2) + ũ₂(2) = 0 ≠ 1`). -/
theorem remark2_augmented_observable_disproof :
    ¬ (∀ (s m : ℕ) [NeZero s] [NeZero m]
        (u : ℕ → Fin 2 → Fin s → ℝ) (g : ℝ → ℝ → ℝ) (M : ℝ),
        DiscreteCompartmentNonneg u →
        DiscreteCompartmentMassConst u M →
        let uAug : ℕ → Fin 3 → Fin s → ℝ := fun k c x ↦
          Fin.cases (u k 0 x) (fun j ↦ Fin.cases (u k 1 x) (fun _ ↦ g (u k 0 x) (u k 1 x)) j) c
        ∀ k : ℕ,
          (∑ c : Fin 2, ∑ x : Fin s,
            coupledExactDMDState (m := m) uAug k c.castSucc x) = M) := by
  intro hAll
  let g : ℝ → ℝ → ℝ := fun _ y ↦ y ^ 2
  have hAugEq :
      (fun (k : ℕ) (c : Fin 3) (x : Fin 1) ↦
        Fin.cases (flipTraj k 0 x)
          (fun j ↦ Fin.cases (flipTraj k 1 x) (fun _ ↦ g (flipTraj k 0 x) (flipTraj k 1 x)) j) c) =
      subsetTraj := by
    ext k c x
    rcases k with _ | _ | k <;> fin_cases x <;> revert c
    · refine Fin.cases (by simp [flipTraj, subsetTraj])
        (Fin.cases (by simp [flipTraj, subsetTraj]; rfl)
          (Fin.cases (by simp [flipTraj, subsetTraj, g]; rfl) fun c ↦ Fin.elim0 c))
    · refine Fin.cases (by simp [flipTraj, subsetTraj])
        (Fin.cases (by simp [flipTraj, subsetTraj]; rfl)
          (Fin.cases (by simp [flipTraj, subsetTraj, g]; rfl) fun c ↦ Fin.elim0 c))
    · refine Fin.cases (by simp [flipTraj, subsetTraj])
        (Fin.cases (by simp [flipTraj, subsetTraj]; rfl)
          (Fin.cases (by simp [flipTraj, subsetTraj, g]; rfl) fun c ↦ Fin.elim0 c))
  have h2 := hAll 1 1 flipTraj g 1 flipTraj_nonneg flipTraj_mass 2
  rw [hAugEq] at h2
  have hzero : (∑ c : Fin 2, ∑ x : Fin 1,
      coupledExactDMDState (m := 1) subsetTraj 2 c.castSucc x) = 0 := by
    simp only [coupledExactDMDState_def, subY₁_eq, subY₂_eq, sub_exactDMDState_two,
      compartmentSlice_apply, Pi.zero_apply, Finset.sum_const_zero]
  linarith

end Theorem2AndRemark2Disproofs

/-! ### 5. Refutation of Theorem 3 (`L¹` Error Boundedness under Non-Negativity) -/

section Theorem3Disproofs

private noncomputable def growTraj : ℕ → Fin 2 → Fin 1 → ℝ
  | 0 => ![![1 / 3], ![2 / 3]]
  | _ + 1 => ![![0], ![1]]

private lemma growTraj_mass : DiscreteCompartmentMassConst growTraj 1 := by
  intro k
  rcases k with _ | k
  · simp [growTraj, Fin.sum_univ_two]; norm_num
  · simp [growTraj, Fin.sum_univ_two]

private lemma growTraj_nonneg : DiscreteCompartmentNonneg growTraj := by
  intro k c x
  rcases k with _ | k
  · fin_cases c
    · fin_cases x; simp [growTraj]
    · fin_cases x; simp [growTraj]; norm_num
  · fin_cases c <;> fin_cases x <;> simp [growTraj]

private noncomputable def growY₁ : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 3; 2 / 3]

private def growY₂ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

private noncomputable def growG : Matrix (Fin 1) (Fin 2) ℝ := !![3 / 5, 6 / 5]

private lemma growY₁_eq :
    snapshotLeft (fun j : Fin 2 ↦ coupledState (growTraj j)) = growY₁ := by
  ext i j; fin_cases i
  · fin_cases j; simp [snapshotLeft_apply, coupledState_two_one, growTraj, growY₁]
  · fin_cases j; simp [snapshotLeft_apply, coupledState_two_one, growTraj, growY₁]

private lemma growY₂_eq :
    snapshotRight (fun j : Fin 2 ↦ coupledState (growTraj j)) = growY₂ := by
  ext i j; fin_cases i
  · fin_cases j; simp [snapshotRight_apply, coupledState_two_one, growTraj, growY₂]
  · fin_cases j; simp [snapshotRight_apply, coupledState_two_one, growTraj, growY₂]

private lemma growY₁_pinv : growY₁.pinv = growG := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;>
      (fin_cases j; simp [growY₁, growG, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  · ext i j; fin_cases i; fin_cases j <;>
      (simp [growY₁, growG, Matrix.mul_apply]; norm_num)
  · have hprod : growY₁ * growG = !![1 / 5, 2 / 5; 2 / 5, 4 / 5] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [growY₁, growG, Matrix.mul_apply]; norm_num)
    rw [hprod]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hprod : growG * growY₁ = !![1] := by
      ext i j; fin_cases i; fin_cases j
      simp [growY₁, growG, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hprod]
    ext i j; fin_cases i; fin_cases j; simp

private lemma grow_exactDMDOperator :
    exactDMDOperator growY₁ growY₂ = !![0, 0; 3 / 5, 6 / 5] := by
  rw [exactDMDOperator_def, growY₁_pinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [growY₂, growG, Matrix.mul_apply]

private lemma grow_exactDMDState_succ (k : ℕ) :
    exactDMDState growY₁ growY₂ (coupledState (growTraj 0)) (k + 1) =
      ![0, (6 / 5 : ℝ) ^ k] := by
  induction k with
  | zero =>
    rw [exactDMDState_succ, exactDMDState_zero, grow_exactDMDOperator]
    ext i; fin_cases i
    · simp [coupledState_two_one, growTraj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [coupledState_two_one, growTraj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  | succ k ih =>
    rw [exactDMDState_succ, ih, grow_exactDMDOperator]
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ']

private lemma grow_coupledDMD_nonneg :
    DiscreteCompartmentNonneg (coupledExactDMDState (m := 1) growTraj) := by
  intro k c x
  rcases k with _ | k
  · fin_cases c
    · fin_cases x; simp [coupledExactDMDState_def, growTraj]
    · fin_cases x; simp [coupledExactDMDState_def, growTraj]; norm_num
  · simp only [coupledExactDMDState_def, growY₁_eq, growY₂_eq, grow_exactDMDState_succ,
      compartmentSlice_apply]
    fin_cases c
    · fin_cases x; exact le_rfl
    · fin_cases x; change 0 ≤ (6 / 5 : ℝ) ^ k; positivity

/-- **Formal Refutation of Theorem 3 (`L¹` Error Boundedness under Non-Negativity)**
(`sections/3_methodology.tex:111-121`, Eq. `(positivityThm)`):
even when a closed compartmental system satisfies `∑_i u_i(t_k) = 1` and BOTH `u_i(x, t_k) ≥ 0`
AND the coupled DMD reconstruction `ũ_i(x, t_k) ≥ 0` hold at every space-time point `(x, k)`,
the `L¹` error `‖u(t_k) - ũ(t_k)‖_{L¹}` grows exponentially like `(6 / 5)^{k - 1} - 1` and is
unbounded across `k : ℕ`. (In the paper's proof, Eq. `(positivityThm)` erroneously substitutes
`‖ũ‖_{L¹} = M` from the false Theorem 1.) -/
theorem theorem3_l1_error_unbounded_disproof :
    ¬ (∀ (n s m : ℕ) [NeZero n] [NeZero s] [NeZero m]
        (u : ℕ → Fin n → Fin s → ℝ) (M : ℝ),
        DiscreteCompartmentMassConst u M →
        DiscreteCompartmentNonneg u →
        DiscreteCompartmentNonneg (coupledExactDMDState (m := m) u) →
        ∃ B : ℝ, ∀ k : ℕ,
          (∑ c : Fin n, ∑ x : Fin s,
            |u k c x - coupledExactDMDState (m := m) u k c x|) ≤ B) := by
  intro hAll
  obtain ⟨B, hB⟩ := hAll 2 1 1 growTraj 1 growTraj_mass growTraj_nonneg grow_coupledDMD_nonneg
  obtain ⟨k, hk⟩ := exists_nat_gt (5 * (max B 0 + 2))
  have hbern : 1 + (k : ℝ) * (1 / 5 : ℝ) ≤ (6 / 5 : ℝ) ^ k := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 5) k
    linarith [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num]
  have hpow_ge_one : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ k := by
    have : 0 ≤ (k : ℝ) * (1 / 5 : ℝ) := by positivity
    linarith
  have herr :
      (∑ c : Fin 2, ∑ x : Fin 1,
        |growTraj (k + 1) c x - coupledExactDMDState (m := 1) growTraj (k + 1) c x|) =
        (6 / 5 : ℝ) ^ k - 1 := by
    simp only [coupledExactDMDState_def, growY₁_eq, growY₂_eq, grow_exactDMDState_succ,
      compartmentSlice_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [growTraj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, one_mul,
      Fin.zero_eta, Fin.mk_one, sub_self, abs_zero, zero_add]
    rw [abs_of_nonpos (sub_nonpos.mpr hpow_ge_one), neg_sub]
  have hle := hB (k + 1)
  rw [herr] at hle
  have hmax : B ≤ max B 0 := le_max_left B 0
  linarith

/-- Spatial `MeasureTheory` `L¹([0, 1])` version of `theorem3_l1_error_unbounded_disproof`:
extending `growTraj` as spatially constant densities over `Ω = [0, 1] ⊂ ℝ`, both `u_i(x, t_k) ≥ 0`
and the coupled exact DMD reconstruction `ũ_i(x, t_k) ≥ 0` hold everywhere on `[0, 1] × ℕ` with
`∫_Ω (u₁ + u₂) dΩ = 1` matching the discrete snapshots, yet `∫_Ω ∑_c |u_c - ũ_c| dΩ` is unbounded
in `k : ℕ`. -/
theorem theorem3_spatial_l1_error_unbounded_disproof :
    ¬ (∀ (n s m : ℕ) [NeZero n] [NeZero s] [NeZero m]
        (u_grid : ℕ → Fin n → Fin s → ℝ)
        (u_field : ℕ → Fin n → ℝ → ℝ) (M : ℝ),
        (∀ (k : ℕ) (c : Fin n) (x : ℝ), 0 ≤ u_field k c x) →
        DiscreteCompartmentNonneg u_grid →
        DiscreteCompartmentNonneg (coupledExactDMDState (m := m) u_grid) →
        SpatialCompartmentMassConst u_field M →
        DiscreteCompartmentMassConst u_grid M →
        (∀ (k : ℕ) (c : Fin n),
          (∫ x in Set.Icc (0 : ℝ) 1, u_field k c x) = ∑ j : Fin s, u_grid k c j) →
        ∃ B : ℝ, ∀ k : ℕ,
          (∫ x in Set.Icc (0 : ℝ) 1,
            ∑ c : Fin n,
              |u_field k c x - ∑ j : Fin s, coupledExactDMDState (m := m) u_grid k c j|) ≤ B) := by
  intro hAll
  let u_field : ℕ → Fin 2 → ℝ → ℝ := fun k c _ ↦ growTraj k c 0
  have hnonneg : ∀ (k : ℕ) (c : Fin 2) (x : ℝ), 0 ≤ u_field k c x :=
    fun k c _ ↦ growTraj_nonneg k c 0
  have hspatial : SpatialCompartmentMassConst u_field 1 := by
    intro k
    have hcongr : Set.EqOn (fun x : ℝ ↦ ∑ c : Fin 2, u_field k c x) (fun _ ↦ (1 : ℝ))
        (Set.Icc (0 : ℝ) 1) := by
      intro _ _
      have hk := growTraj_mass k
      simpa [u_field, Fin.sum_univ_two] using hk
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, Measure.real_def,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    norm_num
  have hmatch : ∀ (k : ℕ) (c : Fin 2),
      (∫ x in Set.Icc (0 : ℝ) 1, u_field k c x) = ∑ j : Fin 1, growTraj k c j := by
    intro k c
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one]
    simp
  obtain ⟨B, hB⟩ := hAll 2 1 1 growTraj u_field 1 hnonneg growTraj_nonneg grow_coupledDMD_nonneg
    hspatial growTraj_mass hmatch
  obtain ⟨k, hk⟩ := exists_nat_gt (5 * (max B 0 + 2))
  have hbern : 1 + (k : ℝ) * (1 / 5 : ℝ) ≤ (6 / 5 : ℝ) ^ k := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 5) k
    linarith [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num]
  have hpow_ge_one : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ k := by
    have : 0 ≤ (k : ℝ) * (1 / 5 : ℝ) := by positivity
    linarith
  have hint :
      (∫ x in Set.Icc (0 : ℝ) 1,
        ∑ c : Fin 2,
          |u_field (k + 1) c x - ∑ j : Fin 1, coupledExactDMDState (m := 1) growTraj (k + 1) c j|) =
        (6 / 5 : ℝ) ^ k - 1 := by
    dsimp only [u_field]
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one]
    simp only [one_smul, coupledExactDMDState_def, growY₁_eq, growY₂_eq,
      grow_exactDMDState_succ, compartmentSlice_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [growTraj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, one_mul,
      Fin.zero_eta, Fin.mk_one, sub_self, abs_zero, zero_add]
    rw [abs_of_nonpos (sub_nonpos.mpr hpow_ge_one), neg_sub]
  have hle := hB (k + 1)
  rw [hint] at hle
  have hmax : B ≤ max B 0 := le_max_left B 0
  linarith

end Theorem3Disproofs

end

end Papers.arxiv_2110_06375
