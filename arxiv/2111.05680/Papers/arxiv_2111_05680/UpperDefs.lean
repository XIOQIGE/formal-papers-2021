module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2111_05680.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Upper-Level Optimality Conditions, Block Matrices, and Upper JUC

Formalizes the upper-level KKT system, constraint qualifications (`HasUpperLICQ`,
`HasUpperMFCQ`), critical cone, multiplier set,
Euclidean KKT and cross-derivative block matrices,
reduced Schur Hessian, and upper-level Jacobian uniqueness condition from
Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `HasUpperKKT`, `HasFullKKT`, `HasUpperLICQ`, `HasUpperMFCQ`, `HasUpperStrictCompl`,
  `upperCriticalCone`, `upperMultiplierSet`: upper-level KKT, MFCQ, critical cone, and
  multiplier set.
- `jacobianMatrix`, `crossHessian`, `kktMatrix`, `crossBlock`, `schurReducedHessian`: block
  matrices `K_\alpha(x)` and `\widetilde{N}_\alpha(x)`.
- `HasUpperJUC`: upper-level Jacobian uniqueness condition.

## Source correspondence

- `main.tex` (`arXiv:2111.05680v1`): Section 2 and Section 3.

## Formalization Notes

- `\label{Nx}` (L231-238): `crossBlock` uses `-jacobianMatrix (lowerIneq)` and `\nabla^2_{yx} L`
  (matching the `-J_y g_\alpha` sign and dimensions of `kktMatrix` in `\label{eq:Kx}`).
-/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators

namespace Papers.arxiv_2111_05680

namespace ConstrainedMinimax

/-! ### 1. Upper-Level KKT, LICQ, MFCQ, Critical Cone, and Multiplier Set -/

private lemma linearIndependent_sum_neg_right_upper {ι₁ ι₂ R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (f : ι₁ → M) (g : ι₂ → M) :
    LinearIndependent R (Sum.elim f g) ↔ LinearIndependent R (Sum.elim f (-g)) := by
  suffices ∀ g' : ι₂ → M, LinearIndependent R (Sum.elim f g') →
      LinearIndependent R (Sum.elim f (-g')) from
    ⟨this g, fun h ↦ by simpa [neg_neg] using this (-g) h⟩
  intro g' hg'
  rw [linearIndependent_iff] at hg' ⊢
  intro l hl
  let l' : (ι₁ ⊕ ι₂) →₀ R := Finsupp.onFinset l.support
    (Sum.elim (fun i ↦ l (.inl i)) (fun j ↦ -l (.inr j)))
    (fun x hx ↦ by rw [Finsupp.mem_support_iff]; cases x <;> simpa using hx)
  have hsum : Finsupp.linearCombination R (Sum.elim f g') l' =
      Finsupp.linearCombination R (Sum.elim f (-g')) l := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, l']
    refine Finset.sum_congr (Finset.Subset.antisymm Finsupp.support_onFinset_subset
      fun x hx ↦ ?_) fun x _ ↦ ?_
    · cases x <;> simp_all [Finsupp.mem_support_iff]
    · cases x <;> simp
  have hl' := hg' l' (hsum.trans hl)
  ext x; cases x with
  | inl i => simpa [l'] using congr_fun (congr_arg DFunLike.coe hl') (.inl i)
  | inr j => simpa [l'] using neg_eq_zero.1 (congr_fun (congr_arg DFunLike.coe hl') (.inr j))

section UpperBasic
variable {X Y ιH ιG ιh ιg : Type*}

/-- Upper-level strict complementarity `v_i - G_i(x) > 0` for `i \in I(x)`
(`\label{def:CS}(iii)`). -/
def HasUpperStrictCompl (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (v : ιG → ℝ) : Prop :=
  ∀ i ∈ P.upperActive x, 0 < v i - P.upperIneq i x

/-- Definitional unfolding of `ConstrainedMinimax.HasUpperStrictCompl`. -/
theorem hasUpperStrictCompl_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (v : ιG → ℝ) :
    P.HasUpperStrictCompl x v = (∀ i ∈ P.upperActive x, 0 < v i - P.upperIneq i x) := rfl

@[simp, grind =]
theorem hasUpperStrictCompl_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {v : ιG → ℝ} :
    P.HasUpperStrictCompl x v ↔ ∀ i ∈ P.upperActive x, 0 < v i - P.upperIneq i x := Iff.rfl

end UpperBasic

section UpperXConditions
variable {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Upper-level LICQ for `\Phi` at `x`. -/
def HasUpperLICQ (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) : Prop :=
  LinearIndependent ℝ (Sum.elim
    (fun j : ιH ↦ fderiv ℝ (P.upperEq j) x)
    (fun i : {i : ιG // i ∈ P.upperActive x} ↦ fderiv ℝ (P.upperIneq i.1) x))

/-- Definitional unfolding of `ConstrainedMinimax.HasUpperLICQ`. -/
theorem hasUpperLICQ_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) :
    P.HasUpperLICQ x =
      LinearIndependent ℝ (Sum.elim
        (fun j : ιH ↦ fderiv ℝ (P.upperEq j) x)
        (fun i : {i : ιG // i ∈ P.upperActive x} ↦ fderiv ℝ (P.upperIneq i.1) x)) := rfl

@[simp, grind =]
theorem hasUpperLICQ_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} :
    P.HasUpperLICQ x ↔
      LinearIndependent ℝ (Sum.elim
        (fun j : ιH ↦ fderiv ℝ (P.upperEq j) x)
        (fun i : {i : ιG // i ∈ P.upperActive x} ↦ fderiv ℝ (P.upperIneq i.1) x)) := Iff.rfl

/-- Bridge between `HasUpperLICQ` and `Optimization.NonlinearProgram.HasLICQ`. -/
theorem hasUpperLICQ_iff_upperProgram (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (φ : X → ℝ) (x : X) :
    P.HasUpperLICQ x ↔ (P.upperProgram φ).HasLICQ x := by
  rw [hasUpperLICQ_iff, Optimization.NonlinearProgram.hasLICQ_iff]
  let f1 : ιH → StrongDual ℝ X := fun j ↦ fderiv ℝ (P.upperEq j) x
  let g1 : {i : ιG // i ∈ P.upperActive x} → StrongDual ℝ X :=
    fun i ↦ fderiv ℝ (P.upperIneq i.1) x
  let f2 : ιH → StrongDual ℝ X := fun j ↦ fderiv ℝ ((P.upperProgram φ).eqCon j) x
  let g2 : {i : ιG // (P.upperProgram φ).ineqCon i x = 0} → StrongDual ℝ X :=
    fun i ↦ fderiv ℝ ((P.upperProgram φ).ineqCon i.1) x
  let e : (ιH ⊕ {i : ιG // i ∈ P.upperActive x}) ≃
      (ιH ⊕ {i : ιG // (P.upperProgram φ).ineqCon i x = 0}) :=
    Equiv.sumCongr (Equiv.refl ιH) (Equiv.subtypeEquiv (Equiv.refl ιG) fun i ↦ by simp)
  change LinearIndependent ℝ (Sum.elim f1 g1) ↔ LinearIndependent ℝ (Sum.elim f2 g2)
  rw [linearIndependent_sum_neg_right_upper f1 g1]
  have heq : Sum.elim f1 (-g1) = Sum.elim f2 g2 ∘ e := by
    funext k
    cases k with
    | inl j => rfl
    | inr i =>
      change -fderiv ℝ (P.upperIneq i.1) x = fderiv ℝ (fun z ↦ -P.upperIneq i.1 z) x
      exact fderiv_fun_neg.symm
  rw [heq]
  exact ⟨fun h ↦ (linearIndependent_equiv' e rfl).1 h,
    fun h ↦ (linearIndependent_equiv' e rfl).2 h⟩

/-- Mangasarian-Fromovitz constraint qualification (MFCQ) for `\Phi` at `x`. -/
def HasUpperMFCQ (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) : Prop :=
  LinearIndependent ℝ (fun j : ιH ↦ fderiv ℝ (P.upperEq j) x) ∧
    ∃ d : X, (∀ j : ιH, fderiv ℝ (P.upperEq j) x d = 0) ∧
      (∀ i ∈ P.upperActive x, fderiv ℝ (P.upperIneq i) x d < 0)

/-- Definitional unfolding of `ConstrainedMinimax.HasUpperMFCQ`. -/
theorem hasUpperMFCQ_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) :
    P.HasUpperMFCQ x =
      (LinearIndependent ℝ (fun j : ιH ↦ fderiv ℝ (P.upperEq j) x) ∧
        ∃ d : X, (∀ j : ιH, fderiv ℝ (P.upperEq j) x d = 0) ∧
          (∀ i ∈ P.upperActive x, fderiv ℝ (P.upperIneq i) x d < 0)) := rfl

@[simp, grind =]
theorem hasUpperMFCQ_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} :
    P.HasUpperMFCQ x ↔
      LinearIndependent ℝ (fun j : ιH ↦ fderiv ℝ (P.upperEq j) x) ∧
        ∃ d : X, (∀ j : ιH, fderiv ℝ (P.upperEq j) x d = 0) ∧
          (∀ i ∈ P.upperActive x, fderiv ℝ (P.upperIneq i) x d < 0) := Iff.rfl

/-- Bridge between `HasUpperMFCQ` and `Optimization.NonlinearProgram.HasMFCQ`. -/
theorem hasUpperMFCQ_iff_upperProgram (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (φ : X → ℝ) (x : X) :
    P.HasUpperMFCQ x ↔ (P.upperProgram φ).HasMFCQ x := by
  rw [hasUpperMFCQ_iff, Optimization.NonlinearProgram.hasMFCQ_iff]
  refine and_congr Iff.rfl (exists_congr fun d ↦ and_congr Iff.rfl (forall_congr' fun i ↦ ?_))
  rw [upperProgram_activeSet]
  refine forall_congr' fun _ ↦ ?_
  have hneg : fderiv ℝ ((P.upperProgram φ).ineqCon i) x = -fderiv ℝ (P.upperIneq i) x := by
    change fderiv ℝ (fun z ↦ -P.upperIneq i z) x = _; exact fderiv_fun_neg
  rw [hneg, neg_apply, neg_pos]

/-- Upper-level KKT conditions at `(x, u, v, y, \mu, \lambda)`. -/
def HasUpperKKT [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (u : ιH → ℝ) (v : ιG → ℝ) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) : Prop :=
  P.upperFeasible x ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, v i * P.upperIneq i x = 0) ∧
    fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x +
      (∑ j : ιH, u j • fderiv ℝ (P.upperEq j) x) +
      (∑ i : ιG, v i • fderiv ℝ (P.upperIneq i) x) = 0

/-- Definitional unfolding of `ConstrainedMinimax.HasUpperKKT`. -/
theorem hasUpperKKT_def [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (u : ιH → ℝ) (v : ιG → ℝ) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.HasUpperKKT x u v y μ lam =
      (P.upperFeasible x ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, v i * P.upperIneq i x = 0) ∧
        fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x +
          (∑ j : ιH, u j • fderiv ℝ (P.upperEq j) x) +
          (∑ i : ιG, v i • fderiv ℝ (P.upperIneq i) x) = 0) := rfl

@[simp, grind =]
theorem hasUpperKKT_iff [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {u : ιH → ℝ} {v : ιG → ℝ} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ} :
    P.HasUpperKKT x u v y μ lam ↔
      P.upperFeasible x ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, v i * P.upperIneq i x = 0) ∧
        fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x +
          (∑ j : ιH, u j • fderiv ℝ (P.upperEq j) x) +
          (∑ i : ιG, v i • fderiv ℝ (P.upperIneq i) x) = 0 := Iff.rfl

/-- Bridge between `HasUpperKKT` and `Optimization.NonlinearProgram.IsKKTPoint` for `upperProgram φ`
whenever `fderiv ℝ φ x = fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x`. -/
theorem hasUpperKKT_iff_upperProgram [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {φ : X → ℝ}
    {x : X} {u : ιH → ℝ} {v : ιG → ℝ} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hφ : fderiv ℝ φ x = fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x) :
    P.HasUpperKKT x u v y μ lam ↔ (P.upperProgram φ).IsKKTPoint x (-u) v := by
  rw [hasUpperKKT_iff, Optimization.NonlinearProgram.isKKTPoint_iff, upperProgram_isFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall_congr' fun i ↦ by simp
  · have hsum1 : ∑ j : ιH, (-u) j • fderiv ℝ ((P.upperProgram φ).eqCon j) x =
        -(∑ j : ιH, u j • fderiv ℝ (P.upperEq j) x) := by
      simp_rw [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rfl
    have hsum2 : ∑ i : ιG, v i • fderiv ℝ ((P.upperProgram φ).ineqCon i) x =
        -(∑ i : ιG, v i • fderiv ℝ (P.upperIneq i) x) := by
      have hni : ∀ i : ιG, fderiv ℝ ((P.upperProgram φ).ineqCon i) x =
          -fderiv ℝ (P.upperIneq i) x := fun i ↦ by
        change fderiv ℝ (fun z ↦ -P.upperIneq i z) x = _; exact fderiv_fun_neg
      simp_rw [hni, smul_neg, Finset.sum_neg_distrib]
    change _ = 0 ↔ fderiv ℝ φ x - _ - _ = 0
    rw [hφ, hsum1, hsum2, sub_neg_eq_add, sub_neg_eq_add]

/-- At a feasible upper point with `v \ge 0`, `HasUpperStrictCompl` is equivalent to
`0 < v i - G_i(x)` for all `i`. -/
theorem HasUpperKKT.hasUpperStrictCompl_iff_forall [Fintype ιH] [Fintype ιG]
    [Fintype ιh] [Fintype ιg]
    {P : ConstrainedMinimax X Y ιH ιG ιh ιg}
    {x : X} {u : ιH → ℝ} {v : ιG → ℝ} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hkkt : P.HasUpperKKT x u v y μ lam) :
    P.HasUpperStrictCompl x v ↔ ∀ i : ιG, 0 < v i - P.upperIneq i x := by
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
  by_cases hi : i ∈ P.upperActive x
  · exact h i hi
  · have hlt : P.upperIneq i x < 0 := lt_of_le_of_ne (hkkt.1.2 i) hi
    linarith [hkkt.2.1 i]

/-- Upper-level critical cone `C(x^*)`. -/
def upperCriticalCone [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) : Set X :=
  {d | (∀ j : ιH, fderiv ℝ (P.upperEq j) x d = 0) ∧
    (∀ i ∈ P.upperActive x, fderiv ℝ (P.upperIneq i) x d ≤ 0) ∧
    fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x d ≤ 0}

/-- Definitional unfolding of `ConstrainedMinimax.upperCriticalCone`. -/
theorem upperCriticalCone_def [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.upperCriticalCone x y μ lam =
      {d | (∀ j : ιH, fderiv ℝ (P.upperEq j) x d = 0) ∧
        (∀ i ∈ P.upperActive x, fderiv ℝ (P.upperIneq i) x d ≤ 0) ∧
        fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x d ≤ 0} := rfl

@[simp, grind =]
theorem mem_upperCriticalCone_iff [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ} {d : X} :
    d ∈ P.upperCriticalCone x y μ lam ↔
      (∀ j : ιH, fderiv ℝ (P.upperEq j) x d = 0) ∧
      (∀ i ∈ P.upperActive x, fderiv ℝ (P.upperIneq i) x d ≤ 0) ∧
      fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x d ≤ 0 := Iff.rfl

/-- Set of upper-level KKT multipliers `\Lambda(x)`. -/
def upperMultiplierSet [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) : Set ((ιH → ℝ) × (ιG → ℝ)) :=
  {p | P.HasUpperKKT x p.1 p.2 y μ lam}

/-- Definitional unfolding of `ConstrainedMinimax.upperMultiplierSet`. -/
theorem upperMultiplierSet_def [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.upperMultiplierSet x y μ lam = {p | P.HasUpperKKT x p.1 p.2 y μ lam} := rfl

@[simp, grind =]
theorem mem_upperMultiplierSet_iff [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ} {p : (ιH → ℝ) × (ιG → ℝ)} :
    p ∈ P.upperMultiplierSet x y μ lam ↔ P.HasUpperKKT x p.1 p.2 y μ lam := Iff.rfl

/-- Under upper-level LICQ, any two upper KKT multiplier pairs `(u₁, v₁)` and `(u₂, v₂)` agree. -/
theorem HasUpperKKT.unique_multipliers_of_hasUpperLICQ [Fintype ιH] [Fintype ιG]
    [Fintype ιh] [Fintype ιg]
    {P : ConstrainedMinimax X Y ιH ιG ιh ιg} {x : X} {u₁ u₂ : ιH → ℝ} {v₁ v₂ : ιG → ℝ}
    {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hlicq : P.HasUpperLICQ x)
    (h1 : P.HasUpperKKT x u₁ v₁ y μ lam)
    (h2 : P.HasUpperKKT x u₂ v₂ y μ lam) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  let φ : X → ℝ := fun x' ↦ P.lagrangian x' y μ lam
  have hp1 := (P.hasUpperKKT_iff_upperProgram (φ := φ) rfl).1 h1
  have hp2 := (P.hasUpperKKT_iff_upperProgram (φ := φ) rfl).1 h2
  have hl := (P.hasUpperLICQ_iff_upperProgram φ x).1 hlicq
  obtain ⟨hu, hv⟩ := hp1.unique_multipliers_of_hasLICQ hl hp2
  exact ⟨funext fun j ↦ neg_inj.1 (congr_fun hu j), hv⟩

end UpperXConditions

section UpperXYConditions
variable {X Y ιH ιG ιh ιg : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Full minimax KKT conditions combining upper and lower KKT conditions. -/
def HasFullKKT [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (u : ιH → ℝ) (v : ιG → ℝ) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) : Prop :=
  P.HasUpperKKT x u v y μ lam ∧ P.HasLowerKKT x y μ lam

/-- Definitional unfolding of `ConstrainedMinimax.HasFullKKT`. -/
theorem hasFullKKT_def [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (u : ιH → ℝ) (v : ιG → ℝ) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.HasFullKKT x u v y μ lam =
      (P.HasUpperKKT x u v y μ lam ∧ P.HasLowerKKT x y μ lam) := rfl

@[simp, grind =]
theorem hasFullKKT_iff [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {u : ιH → ℝ} {v : ιG → ℝ} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ} :
    P.HasFullKKT x u v y μ lam ↔
      P.HasUpperKKT x u v y μ lam ∧ P.HasLowerKKT x y μ lam := Iff.rfl

end UpperXYConditions

/-! ### 2. Euclidean Block Matrices, Schur Reduced Hessian, and Upper JUC -/

section JacobianMatrix
/-- Jacobian matrix `J F(x)` of `F : EuclideanSpace ℝ (Fin k) → ι → ℝ` at `x`:
row `i` consists of the partial derivatives of `F · i` along the standard basis. -/
noncomputable def jacobianMatrix {k : ℕ} {ι : Type*}
    (F : EuclideanSpace ℝ (Fin k) → ι → ℝ) (x : EuclideanSpace ℝ (Fin k)) : Matrix ι (Fin k) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z ↦ F z i) x (EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {k : ℕ} {ι : Type*}
    (F : EuclideanSpace ℝ (Fin k) → ι → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    jacobianMatrix F x = Matrix.of fun i j ↦
      fderiv ℝ (fun z ↦ F z i) x (EuclideanSpace.single j (1 : ℝ)) := rfl

@[simp, grind =]
theorem jacobianMatrix_apply {k : ℕ} {ι : Type*}
    (F : EuclideanSpace ℝ (Fin k) → ι → ℝ) (x : EuclideanSpace ℝ (Fin k)) (i : ι) (j : Fin k) :
    jacobianMatrix F x i j = fderiv ℝ (fun z ↦ F z i) x (EuclideanSpace.single j (1 : ℝ)) := rfl

/-- Evaluating `fderiv ℝ (fun z ↦ F z i) x d` equals `(jacobianMatrix F x *ᵥ d.ofLp) i`. -/
theorem fderiv_eq_jacobianMatrix_mulVec {k : ℕ} {ι : Type*}
    (F : EuclideanSpace ℝ (Fin k) → ι → ℝ) (x d : EuclideanSpace ℝ (Fin k)) (i : ι) :
    fderiv ℝ (fun z ↦ F z i) x d = (jacobianMatrix F x *ᵥ d.ofLp) i := by
  have hd : d = ∑ j : Fin k, d j • EuclideanSpace.single j (1 : ℝ) := by
    apply WithLp.ofLp_injective 2
    ext l
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  conv_lhs => rw [hd]
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jacobianMatrix_apply, mul_comm]

end JacobianMatrix

section LowerMatrices
variable {n m : ℕ} {ιH ιG ιh ιg : Type*} [Fintype ιh] [Fintype ιg]

/-- Mixed second derivative matrix `\nabla^2_{xy} L(x, y, \mu, \lambda)` of size `n \times m`. -/
noncomputable def crossHessian (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (μ : ιh → ℝ) (lam : ιg → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y
      (EuclideanSpace.single j (1 : ℝ))) x (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `ConstrainedMinimax.crossHessian`. -/
theorem crossHessian_def (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.crossHessian x y μ lam = Matrix.of fun i j ↦
      fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y
        (EuclideanSpace.single j (1 : ℝ))) x (EuclideanSpace.single i (1 : ℝ)) := rfl

@[simp, grind =]
theorem crossHessian_apply (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (μ : ιh → ℝ) (lam : ιg → ℝ) (i : Fin n) (j : Fin m) :
    P.crossHessian x y μ lam i j =
      fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y
        (EuclideanSpace.single j (1 : ℝ))) x (EuclideanSpace.single i (1 : ℝ)) := rfl

/-- Symmetric KKT block matrix `K_A(x)` over active inequality set `A`. -/
noncomputable def kktMatrix (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (A : Finset ιg) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (μ : ιh → ℝ) (lam : ιg → ℝ) :
    Matrix (Fin m ⊕ (ιh ⊕ A)) (Fin m ⊕ (ιh ⊕ A)) ℝ :=
  let G22 := Optimization.hessianMatrix (fun y' ↦ P.lagrangian x y' μ lam) y
  let Jy := Matrix.fromRows
    (jacobianMatrix (fun y' i ↦ P.lowerEq i x y') y)
    (-jacobianMatrix (fun y' (j : A) ↦ P.lowerIneq j.1 x y') y)
  Matrix.fromBlocks G22 Jyᵀ Jy 0

/-- Definitional unfolding of `ConstrainedMinimax.kktMatrix`. -/
theorem kktMatrix_def (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (A : Finset ιg) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.kktMatrix A x y μ lam =
      let G22 := Optimization.hessianMatrix (fun y' ↦ P.lagrangian x y' μ lam) y
      let Jy := Matrix.fromRows
        (jacobianMatrix (fun y' i ↦ P.lowerEq i x y') y)
        (-jacobianMatrix (fun y' (j : A) ↦ P.lowerIneq j.1 x y') y)
      Matrix.fromBlocks G22 Jyᵀ Jy 0 := rfl

/-- Cross-derivative block `\widetilde{N}_A(x)` (`\label{Nx}`, with `-J_x g_A` and
`\nabla^2_{yx} L = (\nabla^2_{xy} L)^T`) matching `kktMatrix`. -/
noncomputable def crossBlock (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (A : Finset ιg) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (μ : ιh → ℝ) (lam : ιg → ℝ) :
    Matrix (Fin m ⊕ (ιh ⊕ A)) (Fin n) ℝ :=
  Matrix.fromRows
    (P.crossHessian x y μ lam)ᵀ
    (Matrix.fromRows
      (jacobianMatrix (fun x' i ↦ P.lowerEq i x' y) x)
      (-jacobianMatrix (fun x' (j : A) ↦ P.lowerIneq j.1 x' y) x))

/-- Definitional unfolding of `ConstrainedMinimax.crossBlock`. -/
theorem crossBlock_def (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (A : Finset ιg) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.crossBlock A x y μ lam =
      Matrix.fromRows
        (P.crossHessian x y μ lam)ᵀ
        (Matrix.fromRows
          (jacobianMatrix (fun x' i ↦ P.lowerEq i x' y) x)
          (-jacobianMatrix (fun x' (j : A) ↦ P.lowerIneq j.1 x' y) x)) := rfl

end LowerMatrices

section EuclideanMatrices
variable {n m : ℕ} {ιH ιG ιh ιg : Type*}
  [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]

/-- Second-order reduced upper-level Hessian matrix
`\sum u_j \nabla^2_{xx} H_j(x) + \sum v_i \nabla^2_{xx} G_i(x) + \nabla^2_{xx} L -
\widetilde{N}_A^T K_A^{-1} \widetilde{N}_A`. -/
noncomputable def schurReducedHessian (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (A : Finset ιg) (x : EuclideanSpace ℝ (Fin n)) (u : ιH → ℝ) (v : ιG → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (μ : ιh → ℝ) (lam : ιg → ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Optimization.hessianMatrix (fun x' ↦ P.lagrangian x' y μ lam) x +
    (∑ j : ιH, u j • Optimization.hessianMatrix (P.upperEq j) x) +
    (∑ i : ιG, v i • Optimization.hessianMatrix (P.upperIneq i) x) -
    (P.crossBlock A x y μ lam)ᵀ * (P.kktMatrix A x y μ lam)⁻¹ * (P.crossBlock A x y μ lam)

/-- Definitional unfolding of `ConstrainedMinimax.schurReducedHessian`. -/
theorem schurReducedHessian_def [DecidableEq ιh] [DecidableEq ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (A : Finset ιg) (x : EuclideanSpace ℝ (Fin n)) (u : ιH → ℝ) (v : ιG → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.schurReducedHessian A x u v y μ lam =
      Optimization.hessianMatrix (fun x' ↦ P.lagrangian x' y μ lam) x +
        (∑ j : ιH, u j • Optimization.hessianMatrix (P.upperEq j) x) +
        (∑ i : ιG, v i • Optimization.hessianMatrix (P.upperIneq i) x) -
        (P.crossBlock A x y μ lam)ᵀ * (P.kktMatrix A x y μ lam)⁻¹ *
          (P.crossBlock A x y μ lam) := by
  dsimp [schurReducedHessian]
  congr!

/-- Upper-level Jacobian uniqueness condition at `(x, u, v, y, \mu, \lambda)`. -/
def HasUpperJUC (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (x : EuclideanSpace ℝ (Fin n)) (u : ιH → ℝ) (v : ιG → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (μ : ιh → ℝ) (lam : ιg → ℝ) : Prop :=
  P.HasUpperKKT x u v y μ lam ∧ P.HasUpperLICQ x ∧ P.HasUpperStrictCompl x v ∧
    P.HasLowerJUC x y μ lam ∧
    ∀ d ∈ P.upperCriticalCone x y μ lam, d ≠ 0 →
      0 < d.ofLp ⬝ᵥ (P.schurReducedHessian (P.lowerActiveFinset x y) x u v y μ lam *ᵥ d.ofLp)

/-- Definitional unfolding of `ConstrainedMinimax.HasUpperJUC`. -/
theorem hasUpperJUC_def (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (x : EuclideanSpace ℝ (Fin n)) (u : ιH → ℝ) (v : ιG → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.HasUpperJUC x u v y μ lam =
      (P.HasUpperKKT x u v y μ lam ∧ P.HasUpperLICQ x ∧ P.HasUpperStrictCompl x v ∧
        P.HasLowerJUC x y μ lam ∧
        ∀ d ∈ P.upperCriticalCone x y μ lam, d ≠ 0 →
          0 < d.ofLp ⬝ᵥ
            (P.schurReducedHessian (P.lowerActiveFinset x y) x u v y μ lam *ᵥ d.ofLp)) := rfl

@[simp, grind =]
theorem hasUpperJUC_iff (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {x : EuclideanSpace ℝ (Fin n)} {u : ιH → ℝ} {v : ιG → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {μ : ιh → ℝ} {lam : ιg → ℝ} :
    P.HasUpperJUC x u v y μ lam ↔
      P.HasUpperKKT x u v y μ lam ∧ P.HasUpperLICQ x ∧ P.HasUpperStrictCompl x v ∧
        P.HasLowerJUC x y μ lam ∧
        ∀ d ∈ P.upperCriticalCone x y μ lam, d ≠ 0 →
          0 < d.ofLp ⬝ᵥ
            (P.schurReducedHessian (P.lowerActiveFinset x y) x u v y μ lam *ᵥ d.ofLp) := Iff.rfl

end EuclideanMatrices

end ConstrainedMinimax

end Papers.arxiv_2111_05680
