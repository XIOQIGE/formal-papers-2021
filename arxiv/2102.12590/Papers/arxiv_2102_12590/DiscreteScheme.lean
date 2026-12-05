module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2102_12590.Solutions

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Full Discrete `P₁` Finite Element and Implicit Euler Scheme

This module formalizes Section 6.1 (`\label{sec6}`, `main.tex:981-1042`) of `arXiv:2102.12590v1`:
the uniform spatial partition `Γ_h` of `(0, L)`, the time grid `t_j = j Δt`, the conforming `P₁`
finite element space `s_h ⊆ H¹(0, L)` with its finite-dimensionality and nontrivial Dirichlet tent
function `hatH1`, the implicit Euler variational scheme with unique single-step solvability, and
the discrete energy `E^n` with non-negativity and strict positivity on nontrivial `P₁` states.

## Main declarations

- `Papers.«arxiv-2102.12590».meshSize`, `Papers.«arxiv-2102.12590».gridNode`,
  `Papers.«arxiv-2102.12590».meshElement`, `Papers.«arxiv-2102.12590».timeStep`,
  `Papers.«arxiv-2102.12590».discreteTime`.
- `Papers.«arxiv-2102.12590».IsAffineOn`, `Papers.«arxiv-2102.12590».femSubspaceP1`,
  `Papers.«arxiv-2102.12590».finiteDimensional_femSubspaceP1`, `Papers.«arxiv-2102.12590».hatH1`.
- `Papers.«arxiv-2102.12590».IsImplicitEulerStep`, `Papers.«arxiv-2102.12590».discreteEnergy`,
  `Papers.«arxiv-2102.12590».existsUnique_implicitEulerStep`,
  `Papers.«arxiv-2102.12590».existsUnique_implicitEulerStep_femP1`,
  `Papers.«arxiv-2102.12590».discreteEnergy_nonneg`.
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

/-! ### Uniform Spatial Partition `Γ_h` and Time Discretization -/

/-- Uniform spatial mesh size `h = L / s` on `(0, L)` (`main.tex:1002`). -/
noncomputable def meshSize (L : ℝ) (s : ℕ) : ℝ := L / s

lemma meshSize_def (L : ℝ) (s : ℕ) : meshSize L s = L / s := by rfl

/-- Positivity of `meshSize L s` when `L > 0` and `s > 0`. -/
theorem meshSize_pos {L : ℝ} (hL : 0 < L) {s : ℕ} (hs : 0 < s) : 0 < meshSize L s :=
  div_pos hL (Nat.cast_pos.mpr hs)

/-- Uniform spatial grid node `x_j = j * h` (`main.tex:1001-1002`). -/
noncomputable def gridNode (L : ℝ) (s j : ℕ) : ℝ := j * meshSize L s

lemma gridNode_def (L : ℝ) (s j : ℕ) : gridNode L s j = j * meshSize L s := by rfl

@[simp] lemma gridNode_zero (L : ℝ) (s : ℕ) : gridNode L s 0 = 0 := by simp [gridNode]

/-- Right endpoint identity `x_s = L` for `s > 0`. -/
theorem gridNode_self (L : ℝ) {s : ℕ} (hs : 0 < s) : gridNode L s s = L := by
  rw [gridNode_def, meshSize_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne')]

/-- Uniform subinterval spacing `x_{j+1} - x_j = h` (`main.tex:1002`). -/
theorem gridNode_succ_sub (L : ℝ) (s j : ℕ) :
    gridNode L s (j + 1) - gridNode L s j = meshSize L s := by
  rw [gridNode_def, gridNode_def, Nat.cast_add, Nat.cast_one]; ring

private lemma gridNode_mono {L : ℝ} (hL : 0 ≤ L) (s : ℕ) : Monotone (gridNode L s) :=
  fun _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hL (Nat.cast_nonneg s))

/-- Strict monotonicity `x_0 < x_1 < ⋯ < x_s` when `L > 0` and `s > 0` (`main.tex:1001`). -/
theorem gridNode_strictMono {L : ℝ} (hL : 0 < L) {s : ℕ} (hs : 0 < s) :
    StrictMono (gridNode L s) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (meshSize_pos hL hs)

private lemma gridNode_mem_Icc {L : ℝ} (hL : 0 ≤ L) {s j : ℕ} (hs : 0 < s) (hj : j ≤ s) :
    gridNode L s j ∈ Icc 0 L :=
  ⟨by simpa only [gridNode_zero] using gridNode_mono hL s (Nat.zero_le j),
    by simpa only [gridNode_self L hs] using gridNode_mono hL s hj⟩

/-- Closed element interval `R_j = [x_j, x_{j+1}]` of `Γ_h` (`main.tex:992-1002`). -/
noncomputable def meshElement (L : ℝ) (s : ℕ) (j : Fin s) : Set ℝ :=
  Icc (gridNode L s j) (gridNode L s (j + 1))

lemma meshElement_def (L : ℝ) (s : ℕ) (j : Fin s) :
    meshElement L s j = Icc (gridNode L s j) (gridNode L s (j + 1)) := by rfl

/-- Partition condition (1a): every element `R_j ∈ Γ_h` is closed (`main.tex:995`). -/
theorem isClosed_meshElement (L : ℝ) (s : ℕ) (j : Fin s) : IsClosed (meshElement L s j) :=
  isClosed_Icc

/-- Partition condition (1b): every element `R_j ∈ Γ_h` lies in `[0, L]` (`main.tex:995`). -/
theorem meshElement_subset_Icc {L : ℝ} (hL : 0 ≤ L) {s : ℕ} (j : Fin s) :
    meshElement L s j ⊆ Icc 0 L := fun _ hx ↦
  ⟨(gridNode_mem_Icc hL j.pos (Nat.le_of_lt j.isLt)).1.trans hx.1,
    hx.2.trans (gridNode_mem_Icc hL j.pos (Nat.succ_le_of_lt j.isLt)).2⟩

/-- Partition condition (2a): Lebesgue measure `|R_j| = h` of each element (`main.tex:996-997`). -/
theorem volume_meshElement (L : ℝ) {s : ℕ} (j : Fin s) :
    volume (meshElement L s j) = ENNReal.ofReal (meshSize L s) := by
  rw [meshElement_def, Real.volume_Icc, gridNode_succ_sub]

/-- Pairwise equal Lebesgue measure `|R_i| = |R_j|` across `Γ_h` (`main.tex:996-997`). -/
theorem volume_meshElement_eq (L : ℝ) {s : ℕ} (i j : Fin s) :
    volume (meshElement L s i) = volume (meshElement L s j) := by
  rw [volume_meshElement L i, volume_meshElement L j]

private lemma meshElement_inter_of_lt {L : ℝ} (hL : 0 < L) {s : ℕ} {i j : Fin s} (hij : i < j) :
    meshElement L s i ∩ meshElement L s j = ∅ ∨
      ((i : ℕ) + 1 = j ∧ meshElement L s i ∩ meshElement L s j = {gridNode L s (i + 1)}) := by
  rw [meshElement_def, meshElement_def, Icc_inter_Icc,
    max_eq_right (gridNode_mono hL.le s (le_of_lt hij)),
    min_eq_left (gridNode_mono hL.le s (Nat.add_le_add_right (le_of_lt hij) 1))]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hij) with hlt | heq
  · exact Or.inl (Icc_eq_empty (not_le_of_gt (gridNode_strictMono hL i.pos hlt)))
  · exact Or.inr ⟨heq, by rw [← heq, Icc_self]⟩

/-- Partition condition (2b): distinct elements `R_i ≠ R_j` intersect either in `∅` or in a shared
endpoint (`main.tex:997-998`). -/
theorem meshElement_inter_of_ne {L : ℝ} (hL : 0 < L) {s : ℕ} {i j : Fin s} (hij : i ≠ j) :
    meshElement L s i ∩ meshElement L s j = ∅ ∨
      meshElement L s i ∩ meshElement L s j = {gridNode L s (i + 1)} ∨
      meshElement L s i ∩ meshElement L s j = {gridNode L s i} := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (meshElement_inter_of_lt hL hlt).imp id fun ⟨_, h⟩ ↦ Or.inl h
  · exact absurd rfl hij
  · rcases meshElement_inter_of_lt hL hgt with h | ⟨heq, h⟩
    · exact Or.inl (inter_comm _ _ ▸ h)
    · exact Or.inr (Or.inr (by rw [inter_comm, h, heq]))

/-- Partition condition (3): `[0, L] = ⋃_{j : Fin s} R_j` for `L ≥ 0`, `s > 0` (`main.tex:999`). -/
theorem iUnion_meshElement {L : ℝ} (hL : 0 ≤ L) {s : ℕ} (hs : 0 < s) :
    (⋃ j : Fin s, meshElement L s j) = Icc 0 L := by
  refine Subset.antisymm (iUnion_subset fun j ↦ meshElement_subset_Icc hL j) fun x hx ↦ ?_
  rw [mem_iUnion]; rcases eq_or_lt_of_le hL with rfl | hL_pos
  · exact ⟨⟨0, hs⟩, by simp [meshElement, gridNode, meshSize, le_antisymm hx.2 hx.1]⟩
  · have hh : 0 < meshSize L s := meshSize_pos hL_pos hs
    rcases eq_or_lt_of_le hx.2 with hx_eq_L | hxL
    · subst hx_eq_L; refine ⟨⟨s - 1, Nat.sub_lt hs zero_lt_one⟩, ?_⟩
      have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs
      rw [meshElement_def]; dsimp only; rw [hs1, gridNode_self x hs]
      exact ⟨(gridNode_mono hL s (Nat.sub_le s 1)).trans_eq (gridNode_self x hs), le_rfl⟩
    · have hk_lt : ⌊x / meshSize L s⌋₊ < s := by
        rw [Nat.floor_lt (div_nonneg hx.1 hh.le), div_lt_iff₀ hh, ← gridNode_def,
          gridNode_self L hs]; exact hxL
      refine ⟨⟨⌊x / meshSize L s⌋₊, hk_lt⟩, ?_⟩; rw [meshElement_def]; dsimp only
      exact ⟨by rw [gridNode_def]; exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx.1 hh.le)),
        by rw [gridNode_def, Nat.cast_add, Nat.cast_one]
           exact le_of_lt ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x / meshSize L s)))⟩

/-- Time-discretization step size `Δt = T / N` (`main.tex:1003`). -/
noncomputable def timeStep (T : ℝ) (N : ℕ) : ℝ := T / N

lemma timeStep_def (T : ℝ) (N : ℕ) : timeStep T N = T / N := by rfl

/-- Positivity of `timeStep T N` when `T > 0` and `N > 0`. -/
theorem timeStep_pos {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) : 0 < timeStep T N :=
  div_pos hT (Nat.cast_pos.mpr hN)

/-- Discrete time level `t_j = j * Δt` (`main.tex:1027`). -/
def discreteTime (Δt : ℝ) (j : ℕ) : ℝ := j * Δt

lemma discreteTime_def (Δt : ℝ) (j : ℕ) : discreteTime Δt j = j * Δt := by rfl

@[simp] lemma discreteTime_zero (Δt : ℝ) : discreteTime Δt 0 = 0 := by simp [discreteTime]

/-- Non-negativity `t_j ≥ 0` when `Δt ≥ 0`. -/
theorem discreteTime_nonneg {Δt : ℝ} (hΔt : 0 ≤ Δt) (j : ℕ) : 0 ≤ discreteTime Δt j :=
  mul_nonneg (Nat.cast_nonneg j) hΔt

/-! ### Piecewise-Linear `P₁` Finite Element Space `s_h` -/

/-- Predicate that `f : ℝ → ℝ` agrees on `R ⊆ ℝ` with an affine function `x ↦ a * x + b`
(`P₁(R)`, `main.tex:1006-1008`). -/
def IsAffineOn (R : Set ℝ) (f : ℝ → ℝ) : Prop := ∃ a b : ℝ, ∀ x ∈ R, f x = a * x + b

@[simp] lemma isAffineOn_iff (R : Set ℝ) (f : ℝ → ℝ) :
    IsAffineOn R f ↔ ∃ a b : ℝ, ∀ x ∈ R, f x = a * x + b := by rfl

/-- Equivalence between `IsAffineOn R f` and restriction to `R` of a real polynomial of degree at
most `1` (`main.tex:1007-1008`). -/
theorem isAffineOn_iff_exists_polynomial_natDegree_le_one (R : Set ℝ) (f : ℝ → ℝ) :
    IsAffineOn R f ↔ ∃ p : Polynomial ℝ, p.natDegree ≤ 1 ∧ ∀ x ∈ R, f x = p.eval x := by
  refine ⟨fun ⟨a, b, h⟩ ↦ ⟨Polynomial.C a * Polynomial.X + Polynomial.C b,
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp)),
    fun x hx ↦ by simp [h x hx]⟩, fun ⟨p, hp, h⟩ ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hp
  exact ⟨a, b, fun x hx ↦ by simpa using h x hx⟩

/-- Conforming `P₁` finite element space `s_h = {u_h ∈ H¹(0, L) : ∀ R ∈ Γ_h, u_h|_R ∈ P₁(R)}`
(`main.tex:1006`). -/
noncomputable def femSubspaceP1 {L : ℝ} (hL : 0 < L) (s : ℕ) : Submodule ℝ (SpaceH1 L) where
  carrier := {u : SpaceH1 L | ∀ j : Fin s, ∃ a b : ℝ, ∀ x : Icc (0 : ℝ) L,
    (x : ℝ) ∈ meshElement L s j → TauCeti.W1p.intervalRepresentativeL hL u x = a * (x : ℝ) + b}
  zero_mem' _ := ⟨0, 0, fun _ _ ↦ by simp⟩
  add_mem' {u v} hu hv j := by
    obtain ⟨a₁, b₁, h₁⟩ := hu j; obtain ⟨a₂, b₂, h₂⟩ := hv j
    exact ⟨a₁ + a₂, b₁ + b₂, fun x hx ↦ by
      rw [map_add, ContinuousMap.add_apply, h₁ x hx, h₂ x hx]; ring⟩
  smul_mem' c {u} hu j := by
    obtain ⟨a, b, h⟩ := hu j
    exact ⟨c * a, c * b, fun x hx ↦ by
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, h x hx]; ring⟩

@[simp] lemma mem_femSubspaceP1_iff {L : ℝ} {hL : 0 < L} {s : ℕ} {u : SpaceH1 L} :
    u ∈ femSubspaceP1 hL s ↔ ∀ j : Fin s, ∃ a b : ℝ, ∀ x : Icc (0 : ℝ) L,
      (x : ℝ) ∈ meshElement L s j →
        TauCeti.W1p.intervalRepresentativeL hL u x = a * (x : ℝ) + b := by rfl

/-- Characterization of `femSubspaceP1 hL s` via `IsAffineOn` on every `meshElement L s j`. -/
theorem mem_femSubspaceP1_iff_isAffineOn {L : ℝ} (hL : 0 < L) (s : ℕ) (u : SpaceH1 L) :
    u ∈ femSubspaceP1 hL s ↔ ∀ j : Fin s, IsAffineOn (meshElement L s j)
      (fun t ↦ TauCeti.W1p.intervalRepresentativeL hL u (projIcc 0 L hL.le t)) := by
  rw [mem_femSubspaceP1_iff]
  refine forall_congr' fun j ↦ ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, fun t ht ↦ ?_⟩,
    fun ⟨a, b, h⟩ ↦ ⟨a, b, fun x hx ↦ by simpa [projIcc_val hL.le x] using h (x : ℝ) hx⟩⟩
  have htIcc : t ∈ Icc 0 L := meshElement_subset_Icc hL.le j ht
  simpa [projIcc_of_mem hL.le htIcc] using h ⟨t, htIcc⟩ ht

/-- Finite-dimensionality of `femSubspaceP1 hL s` for `s > 0` via injectivity of grid-node
evaluation into `ℝ^{s + 1}`. -/
theorem finiteDimensional_femSubspaceP1 {L : ℝ} (hL : 0 < L) {s : ℕ} (hs : 0 < s) :
    FiniteDimensional ℝ (femSubspaceP1 hL s) := by
  let nodePt (k : Fin (s + 1)) : Icc (0 : ℝ) L :=
    ⟨gridNode L s k, gridNode_mem_Icc hL.le hs (Nat.le_of_lt_succ k.isLt)⟩
  let evalMap : femSubspaceP1 hL s →ₗ[ℝ] (Fin (s + 1) → ℝ) :=
    { toFun := fun u k ↦ TauCeti.W1p.intervalRepresentativeL hL u.1 (nodePt k)
      map_add' := fun _ _ ↦ by ext k; simp
      map_smul' := fun _ _ ↦ by ext k; simp }
  refine FiniteDimensional.of_injective evalMap fun u v huv ↦ Subtype.ext ?_
  apply TauCeti.W1p.intervalRepresentativeL_injective hL; ext x
  have hcov : (x : ℝ) ∈ ⋃ j : Fin s, meshElement L s j := by
    rw [iUnion_meshElement hL.le hs]; exact x.2
  obtain ⟨j, hj⟩ := mem_iUnion.mp hcov; obtain ⟨a, b, hab⟩ := (Submodule.sub_mem _ u.2 v.2) j
  have hk0 : TauCeti.W1p.intervalRepresentativeL hL (u.1 - v.1)
      (nodePt ⟨j, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by
    simpa [evalMap, sub_eq_zero] using congrFun huv ⟨j, Nat.lt_succ_of_lt j.isLt⟩
  have hk1 : TauCeti.W1p.intervalRepresentativeL hL (u.1 - v.1)
      (nodePt ⟨j + 1, Nat.add_lt_add_right j.isLt 1⟩) = 0 := by
    simpa [evalMap, sub_eq_zero] using congrFun huv ⟨j + 1, Nat.add_lt_add_right j.isLt 1⟩
  have eq0 : a * gridNode L s j + b = 0 :=
    (hab _ ⟨le_rfl, gridNode_mono hL.le s (Nat.le_succ j)⟩).symm.trans hk0
  have eq1 : a * gridNode L s (j + 1) + b = 0 :=
    (hab _ ⟨gridNode_mono hL.le s (Nat.le_succ j), le_rfl⟩).symm.trans hk1
  have hstep : a * meshSize L s = 0 := by
    rw [← gridNode_succ_sub L s j]; linarith
  have ha : a = 0 := (mul_eq_zero.mp hstep).resolve_right (meshSize_pos hL hs).ne'
  have hb : b = 0 := by rw [ha, zero_mul, zero_add] at eq0; exact eq0
  have hx0 : TauCeti.W1p.intervalRepresentativeL hL (u.1 - v.1) x = 0 := by
    rw [hab x hj, ha, hb]; ring
  simpa [sub_eq_zero] using hx0

private lemma eq_zero_of_h1ValL_eq_zero {L : ℝ} {u : SpaceH1 L} (h : h1ValL L u = 0) : u = 0 := by
  apply TauCeti.W1p.ext_value; rw [← h1ValL_apply, ← h1ValL_apply, h, map_zero]

private lemma eq_zero_of_mul_norm_h1ValL_sq_nonpos {L ρ : ℝ} (hρ : 0 < ρ) {u : SpaceH1 L}
    (h : ρ * ‖h1ValL L u‖ ^ 2 ≤ 0) : u = 0 :=
  eq_zero_of_h1ValL_eq_zero (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h hρ) (sq_nonneg _))))

/-- Explicit piecewise-linear tent function in `H¹(0, L)` vanishing at `0` and `L` with peak `1`
at `x = L / 2`. -/
noncomputable def hatH1 (L : ℝ) : SpaceH1 L :=
  TauCeti.W1p.intervalLiftL 0 L (0, 2) -
    (2 : ℝ) • TauCeti.W1p.posPart (by norm_num) (TauCeti.W1p.intervalLiftL 0 L (-1, 1))

private lemma intervalRepresentativeL_posPart {L : ℝ} (hL : 0 < L) (u : SpaceH1 L)
    (x : Icc (0 : ℝ) L) :
    TauCeti.W1p.intervalRepresentativeL hL (TauCeti.W1p.posPart (by norm_num) u) x =
      max (TauCeti.W1p.intervalRepresentativeL hL u x) 0 := by
  let w : C(Icc (0 : ℝ) L, ℝ) := ⟨fun t ↦ max (TauCeti.W1p.intervalRepresentativeL hL u t) 0,
    (TauCeti.W1p.intervalRepresentativeL hL u).continuous.max continuous_const⟩
  have heq : TauCeti.W1p.intervalRepresentativeL hL (TauCeti.W1p.posPart (by norm_num) u) = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hL _ w).mpr
    have hp : (TauCeti.W1p.value (TauCeti.W1p.posPart (by norm_num) u) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) L)] fun t ↦ max (TauCeti.W1p.value u t) 0 := by
      rw [TauCeti.W1p.value_posPart]; exact Lp.coeFn_posPart (TauCeti.W1p.value u)
    filter_upwards [hp, TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u] with t ht1 ht2
    rw [ht1, ht2]; rfl
  exact congrArg (fun f : C(Icc (0 : ℝ) L, ℝ) ↦ f x) heq

/-- Pointwise formula for the continuous representative of `hatH1 L` on `[0, L]` (`L > 0`). -/
theorem intervalRepresentativeL_hatH1 {L : ℝ} (hL : 0 < L) (x : Icc (0 : ℝ) L) :
    TauCeti.W1p.intervalRepresentativeL hL (hatH1 L) x =
      2 * (x : ℝ) / L - 2 * max (-1 + 2 * (x : ℝ) / L) 0 := by
  rw [hatH1, map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    intervalRepresentativeL_posPart hL, TauCeti.W1p.intervalRepresentativeL_intervalLiftL hL,
    TauCeti.W1p.intervalRepresentativeL_intervalLiftL hL]; ring_nf

/-- Membership of the tent function `hatH1 L` in `femSubspaceP1 hL 2`. -/
theorem hatH1_mem_femSubspaceP1 {L : ℝ} (hL : 0 < L) : hatH1 L ∈ femSubspaceP1 hL 2 := by
  rw [mem_femSubspaceP1_iff]; intro j; fin_cases j
  · refine ⟨2 / L, 0, fun x hx ↦ ?_⟩; dsimp only at hx
    rw [meshElement_def, gridNode_zero, show gridNode L 2 1 = L / 2 by simp [gridNode, meshSize]]
      at hx
    rw [intervalRepresentativeL_hatH1 hL x, max_eq_right
      (by linarith [(div_le_one hL).mpr (by linarith [hx.2] : 2 * (x : ℝ) ≤ L)])]; ring
  · refine ⟨-2 / L, 2, fun x hx ↦ ?_⟩; dsimp only at hx
    rw [meshElement_def, show gridNode L 2 1 = L / 2 by simp [gridNode, meshSize]] at hx
    rw [intervalRepresentativeL_hatH1 hL x, max_eq_left
      (by linarith [(one_le_div hL).mpr (by linarith [hx.1] : L ≤ 2 * (x : ℝ))])]; ring

/-- Zero-boundary membership `hatH1 L ∈ DirichletH1 L` for `L > 0`. -/
theorem hatH1_mem_dirichletH1 {L : ℝ} (hL : 0 < L) : hatH1 L ∈ DirichletH1 L := by
  rw [mem_dirichletH1_iff_trace hL, TauCeti.W1p.intervalTraceL_apply,
    show (0 : ℝ × ℝ) = (0, 0) from rfl, Prod.mk.injEq]
  refine ⟨by rw [intervalRepresentativeL_hatH1 hL]
             change 2 * (0 : ℝ) / L - 2 * max (-1 + 2 * 0 / L) 0 = 0; norm_num, ?_⟩
  rw [intervalRepresentativeL_hatH1 hL]; change 2 * L / L - 2 * max (-1 + 2 * L / L) 0 = 0
  rw [show 2 * L / L = 2 by field_simp [hL.ne']]; norm_num

/-- Non-triviality `hatH1 L ≠ 0` for `L > 0` (its midpoint value at `L / 2` is `1`). -/
theorem hatH1_ne_zero {L : ℝ} (hL : 0 < L) : hatH1 L ≠ 0 := fun h0 ↦ by
  let mid : Icc (0 : ℝ) L := ⟨L / 2, ⟨by linarith, by linarith⟩⟩
  have hval := intervalRepresentativeL_hatH1 hL mid
  have hmid : 2 * (mid : ℝ) / L = 1 := by change 2 * (L / 2) / L = 1; field_simp [hL.ne']
  rw [h0, map_zero, ContinuousMap.zero_apply, hmid] at hval; norm_num at hval

private lemma h1ValL_hatH1_ne_zero {L : ℝ} (hL : 0 < L) : h1ValL L (hatH1 L) ≠ 0 :=
  fun h0 ↦ hatH1_ne_zero hL (eq_zero_of_h1ValL_eq_zero h0)

/-! ### Implicit Euler Variational Scheme and Discrete Energy -/

/-- Single-step implicit Euler variational relation at time step `n ≥ 1` (`main.tex:1010-1026`) on
spatial test subspaces `(V_φ, V_ψ, V_w)` of `H¹(0, L)`. -/
structure IsImplicitEulerStep (P : BresseParams) (g : ℝ → ℝ) (Δt : ℝ)
    (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 P.L))
    (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L) (n : ℕ) : Prop where
  /-- Step index `n ≥ 1`. -/
  step_pos : 1 ≤ n
  /-- Strictly positive time step `Δt > 0`. -/
  dt_pos : 0 < Δt
  /-- Displacement `φ_h^n ∈ V_φ`. -/
  mem_φ : φ_h n ∈ V_φ
  /-- Shear angle `ψ_h^n ∈ V_ψ`. -/
  mem_ψ : ψ_h n ∈ V_ψ
  /-- Longitudinal displacement `w_h^n ∈ V_w`. -/
  mem_w : w_h n ∈ V_w
  /-- Velocity `Φ_h^n ∈ V_φ`. -/
  mem_Φ : Φ_h n ∈ V_φ
  /-- Angular velocity `Ψ_h^n ∈ V_ψ`. -/
  mem_Ψ : Ψ_h n ∈ V_ψ
  /-- Longitudinal velocity `W_h^n ∈ V_w`. -/
  mem_W : W_h n ∈ V_w
  /-- Backward Euler kinematic relation `φ_h^n - φ_h^{n-1} = Δt Φ_h^n`. -/
  vel_φ : φ_h n - φ_h (n - 1) = Δt • Φ_h n
  /-- Backward Euler kinematic relation `ψ_h^n - ψ_h^{n-1} = Δt Ψ_h^n`. -/
  vel_ψ : ψ_h n - ψ_h (n - 1) = Δt • Ψ_h n
  /-- Backward Euler kinematic relation `w_h^n - w_h^{n-1} = Δt W_h^n`. -/
  vel_w : w_h n - w_h (n - 1) = Δt • W_h n
  /-- First discrete variational equation (`main.tex:1014-1016`). -/
  eq_φ : ∀ v ∈ V_φ,
    (P.ρ₁ / Δt) * ⟪h1ValL P.L (Φ_h n - Φ_h (n - 1)), h1ValL P.L v⟫_ℝ +
      P.k₁ * ⟪h1DerivL P.L (φ_h n) + h1ValL P.L (ψ_h n) + P.l • h1ValL P.L (w_h n),
        h1DerivL P.L v⟫_ℝ -
      P.l * P.k₃ * ⟪h1DerivL P.L (w_h n) - P.l • h1ValL P.L (φ_h n), h1ValL P.L v⟫_ℝ = 0
  /-- Second discrete variational equation with quadrature memory sum (`main.tex:1017-1020`). -/
  eq_ψ : ∀ v ∈ V_ψ,
    (P.ρ₂ / Δt) * ⟪h1ValL P.L (Ψ_h n - Ψ_h (n - 1)), h1ValL P.L v⟫_ℝ +
      P.k₂ * ⟪h1DerivL P.L (ψ_h n), h1DerivL P.L v⟫_ℝ +
      P.k₁ * ⟪h1DerivL P.L (φ_h n) + h1ValL P.L (ψ_h n) + P.l • h1ValL P.L (w_h n),
        h1ValL P.L v⟫_ℝ -
      Δt * ∑ m ∈ Finset.Icc 1 n,
        g (discreteTime Δt (n - m)) * ⟪h1DerivL P.L (ψ_h m), h1DerivL P.L v⟫_ℝ = 0
  /-- Third discrete variational equation (`main.tex:1022-1025`). -/
  eq_w : ∀ v ∈ V_w,
    (P.ρ₁ / Δt) * ⟪h1ValL P.L (W_h n - W_h (n - 1)), h1ValL P.L v⟫_ℝ +
      P.k₃ * ⟪h1DerivL P.L (w_h n) - P.l • h1ValL P.L (φ_h n), h1DerivL P.L v⟫_ℝ +
      P.k₁ * P.l * ⟪h1DerivL P.L (φ_h n) + h1ValL P.L (ψ_h n) + P.l • h1ValL P.L (w_h n),
        h1ValL P.L v⟫_ℝ = 0

@[ext]
private structure StepTriple {L : ℝ} (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 L)) where
  φ : V_φ
  ψ : V_ψ
  w : V_w

private noncomputable instance instAddCommGroupStepTriple {L : ℝ}
    (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 L)) :
    AddCommGroup (StepTriple V_φ V_ψ V_w) where
  add a b := ⟨a.φ + b.φ, a.ψ + b.ψ, a.w + b.w⟩
  add_assoc a b c := StepTriple.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0, 0⟩
  zero_add a := StepTriple.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := StepTriple.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul n a := ⟨n • a.φ, n • a.ψ, n • a.w⟩
  nsmul_zero a :=
    StepTriple.ext (AddMonoid.nsmul_zero _) (AddMonoid.nsmul_zero _) (AddMonoid.nsmul_zero _)
  nsmul_succ n a :=
    StepTriple.ext (AddMonoid.nsmul_succ _ _) (AddMonoid.nsmul_succ _ _) (AddMonoid.nsmul_succ _ _)
  neg a := ⟨-a.φ, -a.ψ, -a.w⟩
  zsmul z a := ⟨z • a.φ, z • a.ψ, z • a.w⟩
  zsmul_zero' a := StepTriple.ext (SubNegMonoid.zsmul_zero' _)
    (SubNegMonoid.zsmul_zero' _) (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n a := StepTriple.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' n a := StepTriple.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel a := StepTriple.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := StepTriple.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)

private noncomputable instance instModuleStepTriple {L : ℝ}
    (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 L)) :
    Module ℝ (StepTriple V_φ V_ψ V_w) where
  smul c a := ⟨c • a.φ, c • a.ψ, c • a.w⟩
  one_smul _ := StepTriple.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := StepTriple.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := StepTriple.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := StepTriple.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := StepTriple.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := StepTriple.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

private noncomputable def stepTripleEquiv {L : ℝ} (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 L)) :
    (V_φ × V_ψ × V_w) ≃ₗ[ℝ] StepTriple V_φ V_ψ V_w where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun a := (a.φ, a.ψ, a.w)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finiteDimensional_stepTriple {L : ℝ} (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 L))
    [FiniteDimensional ℝ V_φ] [FiniteDimensional ℝ V_ψ] [FiniteDimensional ℝ V_w] :
    FiniteDimensional ℝ (StepTriple V_φ V_ψ V_w) :=
  (stepTripleEquiv V_φ V_ψ V_w).finiteDimensional

private noncomputable def innerPairMap {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B : E → H) (hA : IsLinearMap ℝ A) (hB : IsLinearMap ℝ B) :
    E →ₗ[ℝ] Module.Dual ℝ E where
  toFun u :=
    { toFun := fun v ↦ ⟪A u, B v⟫_ℝ
      map_add' := fun x y ↦ by rw [hB.map_add, inner_add_right]
      map_smul' := fun c x ↦ by rw [hB.map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' x y := by ext v; simp [hA.map_add, inner_add_left]
  map_smul' c x := by ext v; simp [hA.map_smul, inner_smul_left]

@[simp] private lemma innerPairMap_apply {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B : E → H) (hA : IsLinearMap ℝ A) (hB : IsLinearMap ℝ B) (u v : E) :
    innerPairMap A B hA hB u v = ⟪A u, B v⟫_ℝ := rfl

private noncomputable def dualInner {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) (B : E → H) (hB : IsLinearMap ℝ B) : Module.Dual ℝ E where
  toFun v := ⟪x, B v⟫_ℝ
  map_add' a b := by rw [hB.map_add, inner_add_right]
  map_smul' c a := by rw [hB.map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]

@[simp] private lemma dualInner_apply {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) (B : E → H) (hB : IsLinearMap ℝ B) (v : E) :
    dualInner x B hB v = ⟪x, B v⟫_ℝ := rfl

private noncomputable def stepBilinear (P : BresseParams) (g : ℝ → ℝ) (Δt : ℝ)
    (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 P.L)) :
    StepTriple V_φ V_ψ V_w →ₗ[ℝ] Module.Dual ℝ (StepTriple V_φ V_ψ V_w) :=
  let valΦ : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1ValL P.L u.φ.1
  let derΦ : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1DerivL P.L u.φ.1
  let valΨ : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1ValL P.L u.ψ.1
  let derΨ : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1DerivL P.L u.ψ.1
  let valW : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1ValL P.L u.w.1
  let derW : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1DerivL P.L u.w.1
  let sh : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ derΦ u + valΨ u + P.l • valW u
  let ax : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ derW u - P.l • valΦ u
  have hvalΦ : IsLinearMap ℝ valΦ := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hderΦ : IsLinearMap ℝ derΦ := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hvalΨ : IsLinearMap ℝ valΨ := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hderΨ : IsLinearMap ℝ derΨ := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hvalW : IsLinearMap ℝ valW := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hderW : IsLinearMap ℝ derW := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hsh : IsLinearMap ℝ sh :=
    ⟨fun x y ↦ by dsimp only [sh]; rw [hderΦ.map_add, hvalΨ.map_add, hvalW.map_add, smul_add]; abel,
     fun c x ↦ by
       dsimp only [sh]
       rw [hderΦ.map_smul, hvalΨ.map_smul, hvalW.map_smul, smul_add, smul_add, smul_comm c P.l]⟩
  have hax : IsLinearMap ℝ ax :=
    ⟨fun x y ↦ by dsimp only [ax]; rw [hderW.map_add, hvalΦ.map_add, smul_add]; abel,
     fun c x ↦ by
       dsimp only [ax]
       rw [hderW.map_smul, hvalΦ.map_smul, smul_sub, smul_comm c P.l]⟩
  (P.ρ₁ / Δt) • innerPairMap valΦ valΦ hvalΦ hvalΦ +
    (P.ρ₂ / Δt) • innerPairMap valΨ valΨ hvalΨ hvalΨ +
    (P.ρ₁ / Δt) • innerPairMap valW valW hvalW hvalW +
    (Δt * P.k₁) • innerPairMap sh sh hsh hsh +
    (Δt * P.k₃) • innerPairMap ax ax hax hax +
    (Δt * (P.k₂ - Δt * g 0)) • innerPairMap derΨ derΨ hderΨ hderΨ

private lemma stepBilinear_bijective (P : BresseParams) (g : ℝ → ℝ) {Δt : ℝ}
    (hΔt : 0 < Δt) (hg : g 0 * Δt ≤ P.k₂) (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 P.L))
    [FiniteDimensional ℝ V_φ] [FiniteDimensional ℝ V_ψ] [FiniteDimensional ℝ V_w] :
    Function.Bijective (stepBilinear P g Δt V_φ V_ψ V_w) := by
  have := finiteDimensional_stepTriple V_φ V_ψ V_w
  have hinj : Function.Injective (stepBilinear P g Δt V_φ V_ψ V_w) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have hself : stepBilinear P g Δt V_φ V_ψ V_w u u = 0 := by
      rw [LinearMap.mem_ker.mp hu, LinearMap.zero_apply]
    simp only [stepBilinear, LinearMap.add_apply, LinearMap.smul_apply, innerPairMap_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul] at hself
    have hc1 : 0 < P.ρ₁ / Δt := div_pos P.hρ₁ hΔt
    have hc2 : 0 < P.ρ₂ / Δt := div_pos P.hρ₂ hΔt
    have hk1 := mul_nonneg (mul_nonneg hΔt.le P.hk₁.le)
      (sq_nonneg ‖h1DerivL P.L u.φ.1 + h1ValL P.L u.ψ.1 + P.l • h1ValL P.L u.w.1‖)
    have hk3 := mul_nonneg (mul_nonneg hΔt.le P.hk₃.le)
      (sq_nonneg ‖h1DerivL P.L u.w.1 - P.l • h1ValL P.L u.φ.1‖)
    have hk2 := mul_nonneg (mul_nonneg hΔt.le (by linarith : 0 ≤ P.k₂ - Δt * g 0))
      (sq_nonneg ‖h1DerivL P.L u.ψ.1‖)
    have hn1 := mul_nonneg hc1.le (sq_nonneg ‖h1ValL P.L u.φ.1‖)
    have hn2 := mul_nonneg hc2.le (sq_nonneg ‖h1ValL P.L u.ψ.1‖)
    have hn3 := mul_nonneg hc1.le (sq_nonneg ‖h1ValL P.L u.w.1‖)
    exact StepTriple.ext
      (Subtype.ext (eq_zero_of_mul_norm_h1ValL_sq_nonpos hc1 (by linarith)))
      (Subtype.ext (eq_zero_of_mul_norm_h1ValL_sq_nonpos hc2 (by linarith)))
      (Subtype.ext (eq_zero_of_mul_norm_h1ValL_sq_nonpos hc1 (by linarith)))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

private noncomputable def stepRHS (P : BresseParams) (g : ℝ → ℝ) (Δt : ℝ)
    (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 P.L)) (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L)
    (n : ℕ) : Module.Dual ℝ (StepTriple V_φ V_ψ V_w) :=
  let valΦ : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1ValL P.L u.φ.1
  let derΦ : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1DerivL P.L u.φ.1
  let valΨ : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1ValL P.L u.ψ.1
  let derΨ : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1DerivL P.L u.ψ.1
  let valW : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1ValL P.L u.w.1
  let derW : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ h1DerivL P.L u.w.1
  let sh : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ derΦ u + valΨ u + P.l • valW u
  let ax : StepTriple V_φ V_ψ V_w → SpaceL2 P.L := fun u ↦ derW u - P.l • valΦ u
  have hvalΦ : IsLinearMap ℝ valΦ := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hderΦ : IsLinearMap ℝ derΦ := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hvalΨ : IsLinearMap ℝ valΨ := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hderΨ : IsLinearMap ℝ derΨ := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hvalW : IsLinearMap ℝ valW := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hderW : IsLinearMap ℝ derW := ⟨fun _ _ ↦ map_add _ _ _, fun _ _ ↦ map_smul _ _ _⟩
  have hsh : IsLinearMap ℝ sh :=
    ⟨fun x y ↦ by dsimp only [sh]; rw [hderΦ.map_add, hvalΨ.map_add, hvalW.map_add, smul_add]; abel,
     fun c x ↦ by
       dsimp only [sh]
       rw [hderΦ.map_smul, hvalΨ.map_smul, hvalW.map_smul, smul_add, smul_add, smul_comm c P.l]⟩
  have hax : IsLinearMap ℝ ax :=
    ⟨fun x y ↦ by dsimp only [ax]; rw [hderW.map_add, hvalΦ.map_add, smul_add]; abel,
     fun c x ↦ by
       dsimp only [ax]
       rw [hderW.map_smul, hvalΦ.map_smul, smul_sub, smul_comm c P.l]⟩
  let S₀ := h1DerivL P.L (φ_h (n - 1)) + h1ValL P.L (ψ_h (n - 1)) + P.l • h1ValL P.L (w_h (n - 1))
  let D₀ := h1DerivL P.L (w_h (n - 1)) - P.l • h1ValL P.L (φ_h (n - 1))
  let memVec := ∑ m ∈ Finset.Ico 1 n, g (discreteTime Δt (n - m)) • h1DerivL P.L (ψ_h m)
  (P.ρ₁ / Δt) • dualInner (h1ValL P.L (Φ_h (n - 1))) valΦ hvalΦ +
    (P.ρ₂ / Δt) • dualInner (h1ValL P.L (Ψ_h (n - 1))) valΨ hvalΨ +
    (P.ρ₁ / Δt) • dualInner (h1ValL P.L (W_h (n - 1))) valW hvalW -
    P.k₁ • dualInner S₀ sh hsh -
    P.k₃ • dualInner D₀ ax hax -
    (P.k₂ - Δt * g 0) • dualInner (h1DerivL P.L (ψ_h (n - 1))) derΨ hderΨ +
    Δt • dualInner memVec derΨ hderΨ

private lemma stepResidual_decomp (P : BresseParams) (g : ℝ → ℝ) (Δt : ℝ)
    (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 P.L)) (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L)
    {n : ℕ} (hn : 1 ≤ n) (u v : StepTriple V_φ V_ψ V_w) :
    stepBilinear P g Δt V_φ V_ψ V_w u v -
        stepRHS P g Δt V_φ V_ψ V_w φ_h ψ_h w_h Φ_h Ψ_h W_h n v =
      (let φ' := φ_h (n - 1) + Δt • u.φ.1; let ψ' := ψ_h (n - 1) + Δt • u.ψ.1
       let w' := w_h (n - 1) + Δt • u.w.1; let ψu := Function.update ψ_h n ψ'
       ((P.ρ₁ / Δt) * ⟪h1ValL P.L (u.φ.1 - Φ_h (n - 1)), h1ValL P.L v.φ.1⟫_ℝ +
          P.k₁ * ⟪h1DerivL P.L φ' + h1ValL P.L ψ' + P.l • h1ValL P.L w', h1DerivL P.L v.φ.1⟫_ℝ -
          P.l * P.k₃ * ⟪h1DerivL P.L w' - P.l • h1ValL P.L φ', h1ValL P.L v.φ.1⟫_ℝ) +
        ((P.ρ₂ / Δt) * ⟪h1ValL P.L (u.ψ.1 - Ψ_h (n - 1)), h1ValL P.L v.ψ.1⟫_ℝ +
          P.k₂ * ⟪h1DerivL P.L ψ', h1DerivL P.L v.ψ.1⟫_ℝ +
          P.k₁ * ⟪h1DerivL P.L φ' + h1ValL P.L ψ' + P.l • h1ValL P.L w', h1ValL P.L v.ψ.1⟫_ℝ -
          Δt * ∑ m ∈ Finset.Icc 1 n,
            g (discreteTime Δt (n - m)) * ⟪h1DerivL P.L (ψu m), h1DerivL P.L v.ψ.1⟫_ℝ) +
        ((P.ρ₁ / Δt) * ⟪h1ValL P.L (u.w.1 - W_h (n - 1)), h1ValL P.L v.w.1⟫_ℝ +
          P.k₃ * ⟪h1DerivL P.L w' - P.l • h1ValL P.L φ', h1DerivL P.L v.w.1⟫_ℝ +
          P.k₁ * P.l *
            ⟪h1DerivL P.L φ' + h1ValL P.L ψ' + P.l • h1ValL P.L w', h1ValL P.L v.w.1⟫_ℝ)) := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  dsimp only; rw [hIcc, Finset.sum_insert (by simp)]
  have htail : ∑ m ∈ Finset.Ico 1 n, g (discreteTime Δt (n - m)) *
      ⟪h1DerivL P.L (Function.update ψ_h n (ψ_h (n - 1) + Δt • u.ψ.1) m),
        h1DerivL P.L v.ψ.1⟫_ℝ =
      ∑ m ∈ Finset.Ico 1 n,
        g (discreteTime Δt (n - m)) * ⟪h1DerivL P.L (ψ_h m), h1DerivL P.L v.ψ.1⟫_ℝ :=
    Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_Ico.mp hm).2.ne]
  rw [htail]
  simp only [stepBilinear, stepRHS, Function.update_self, Nat.sub_self, discreteTime_zero,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    innerPairMap_apply, dualInner_apply, sum_inner, map_add, map_sub, map_smul,
    inner_add_left, inner_sub_left, inner_smul_left, inner_add_right,
    inner_sub_right, inner_smul_right, RCLike.conj_to_real, smul_eq_mul]; ring

private lemma stepBilinear_eq_stepRHS_iff (P : BresseParams) (g : ℝ → ℝ) {Δt : ℝ}
    (hΔt : 0 < Δt) (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 P.L))
    (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L) {n : ℕ} (hn : 1 ≤ n)
    (hφ_prev : φ_h (n - 1) ∈ V_φ) (hψ_prev : ψ_h (n - 1) ∈ V_ψ)
    (hw_prev : w_h (n - 1) ∈ V_w) (u : StepTriple V_φ V_ψ V_w) :
    stepBilinear P g Δt V_φ V_ψ V_w u = stepRHS P g Δt V_φ V_ψ V_w φ_h ψ_h w_h Φ_h Ψ_h W_h n ↔
      IsImplicitEulerStep P g Δt V_φ V_ψ V_w
        (Function.update φ_h n (φ_h (n - 1) + Δt • u.φ.1))
        (Function.update ψ_h n (ψ_h (n - 1) + Δt • u.ψ.1))
        (Function.update w_h n (w_h (n - 1) + Δt • u.w.1))
        (Function.update Φ_h n u.φ.1) (Function.update Ψ_h n u.ψ.1)
        (Function.update W_h n u.w.1) n := by
  have hne : n - 1 ≠ n := by omega
  refine ⟨fun heq ↦ ⟨hn, hΔt,
    by simp [Submodule.add_mem _ hφ_prev (Submodule.smul_mem _ Δt u.φ.2)],
    by simp [Submodule.add_mem _ hψ_prev (Submodule.smul_mem _ Δt u.ψ.2)],
    by simp [Submodule.add_mem _ hw_prev (Submodule.smul_mem _ Δt u.w.2)],
    by simp [u.φ.2], by simp [u.ψ.2], by simp [u.w.2],
    by simp [hne], by simp [hne], by simp [hne],
    fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩, fun hS ↦ LinearMap.ext fun v ↦ ?_⟩
  · have h := sub_eq_zero.mpr (LinearMap.congr_fun heq ⟨⟨v, hv⟩, 0, 0⟩)
    rw [stepResidual_decomp P g Δt V_φ V_ψ V_w φ_h ψ_h w_h Φ_h Ψ_h W_h hn] at h; simpa [hne] using h
  · have h := sub_eq_zero.mpr (LinearMap.congr_fun heq ⟨0, ⟨v, hv⟩, 0⟩)
    rw [stepResidual_decomp P g Δt V_φ V_ψ V_w φ_h ψ_h w_h Φ_h Ψ_h W_h hn] at h; simpa [hne] using h
  · have h := sub_eq_zero.mpr (LinearMap.congr_fun heq ⟨0, 0, ⟨v, hv⟩⟩)
    rw [stepResidual_decomp P g Δt V_φ V_ψ V_w φ_h ψ_h w_h Φ_h Ψ_h W_h hn] at h; simpa [hne] using h
  · rw [← sub_eq_zero, stepResidual_decomp P g Δt V_φ V_ψ V_w φ_h ψ_h w_h Φ_h Ψ_h W_h hn]
    have e1 := hS.eq_φ v.φ.1 v.φ.2; have e2 := hS.eq_ψ v.ψ.1 v.ψ.2
    have e3 := hS.eq_w v.w.1 v.w.2
    simp only [Function.update_self, Function.update_of_ne hne] at e1 e2 e3; dsimp only; linarith

/-- Unique solvability of each implicit Euler step `n ≥ 1` on finite-dimensional subspaces
`(V_φ, V_ψ, V_w)` of `H¹(0, L)` when `Δt > 0` and `g(0) * Δt ≤ k₂`. -/
theorem existsUnique_implicitEulerStep (P : BresseParams) (g : ℝ → ℝ) {Δt : ℝ}
    (hΔt : 0 < Δt) (hg : g 0 * Δt ≤ P.k₂) (V_φ V_ψ V_w : Submodule ℝ (SpaceH1 P.L))
    [FiniteDimensional ℝ V_φ] [FiniteDimensional ℝ V_ψ] [FiniteDimensional ℝ V_w]
    (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L) {n : ℕ} (hn : 1 ≤ n)
    (hφ_prev : φ_h (n - 1) ∈ V_φ) (hψ_prev : ψ_h (n - 1) ∈ V_ψ) (hw_prev : w_h (n - 1) ∈ V_w) :
    ∃! U : (SpaceH1 P.L × SpaceH1 P.L × SpaceH1 P.L) ×
        (SpaceH1 P.L × SpaceH1 P.L × SpaceH1 P.L),
      IsImplicitEulerStep P g Δt V_φ V_ψ V_w
        (Function.update φ_h n U.1.1) (Function.update ψ_h n U.1.2.1)
        (Function.update w_h n U.1.2.2) (Function.update Φ_h n U.2.1)
        (Function.update Ψ_h n U.2.2.1) (Function.update W_h n U.2.2.2) n := by
  have hne : n - 1 ≠ n := by omega
  obtain ⟨u, hu, hunique⟩ := (stepBilinear_bijective P g hΔt hg V_φ V_ψ V_w).existsUnique
    (stepRHS P g Δt V_φ V_ψ V_w φ_h ψ_h w_h Φ_h Ψ_h W_h n)
  refine ⟨((φ_h (n - 1) + Δt • u.φ.1, ψ_h (n - 1) + Δt • u.ψ.1, w_h (n - 1) + Δt • u.w.1),
      (u.φ.1, u.ψ.1, u.w.1)),
    (stepBilinear_eq_stepRHS_iff P g hΔt V_φ V_ψ V_w φ_h ψ_h w_h Φ_h Ψ_h W_h hn
      hφ_prev hψ_prev hw_prev u).mp hu, fun U hU ↦ ?_⟩
  have hvφ : U.1.1 = φ_h (n - 1) + Δt • U.2.1 := by
    simpa only [Function.update_self, Function.update_of_ne hne, sub_eq_iff_eq_add'] using hU.vel_φ
  have hvψ : U.1.2.1 = ψ_h (n - 1) + Δt • U.2.2.1 := by
    simpa only [Function.update_self, Function.update_of_ne hne, sub_eq_iff_eq_add'] using hU.vel_ψ
  have hvw : U.1.2.2 = w_h (n - 1) + Δt • U.2.2.2 := by
    simpa only [Function.update_self, Function.update_of_ne hne, sub_eq_iff_eq_add'] using hU.vel_w
  let u' : StepTriple V_φ V_ψ V_w := ⟨⟨U.2.1, by simpa using hU.mem_Φ⟩,
    ⟨U.2.2.1, by simpa using hU.mem_Ψ⟩, ⟨U.2.2.2, by simpa using hU.mem_W⟩⟩
  have heq : u' = u := hunique u' ((stepBilinear_eq_stepRHS_iff P g hΔt V_φ V_ψ V_w
    φ_h ψ_h w_h Φ_h Ψ_h W_h hn hφ_prev hψ_prev hw_prev u').mpr
      (by simpa [u', ← hvφ, ← hvψ, ← hvw] using hU))
  have h1 : U.2.1 = u.φ.1 := congrArg (fun z : StepTriple V_φ V_ψ V_w ↦ z.φ.1) heq
  have h2 : U.2.2.1 = u.ψ.1 := congrArg (fun z : StepTriple V_φ V_ψ V_w ↦ z.ψ.1) heq
  have h3 : U.2.2.2 = u.w.1 := congrArg (fun z : StepTriple V_φ V_ψ V_w ↦ z.w.1) heq
  ext <;> simp [hvφ, hvψ, hvw, h1, h2, h3]

/-- Unique solvability of each implicit Euler step `n ≥ 1` on the conforming `P₁` finite element
subspaces `(femSubspaceP1 P.hL s ⊓ DirichletH1 P.L, femSubspaceP1 P.hL s ⊓ MeanZeroH1 P.L,
femSubspaceP1 P.hL s ⊓ MeanZeroH1 P.L)` for `s > 0`, `Δt > 0`, and `g(0) * Δt < k₂`. -/
theorem existsUnique_implicitEulerStep_femP1 (P : BresseParams) (g : ℝ → ℝ) {Δt : ℝ}
    (hΔt : 0 < Δt) (hg : g 0 * Δt < P.k₂) {s : ℕ} (hs : 0 < s)
    (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L) {n : ℕ} (hn : 1 ≤ n)
    (hφ_prev : φ_h (n - 1) ∈ femSubspaceP1 P.hL s ⊓ DirichletH1 P.L)
    (hψ_prev : ψ_h (n - 1) ∈ femSubspaceP1 P.hL s ⊓ MeanZeroH1 P.L)
    (hw_prev : w_h (n - 1) ∈ femSubspaceP1 P.hL s ⊓ MeanZeroH1 P.L) :
    ∃! U : (SpaceH1 P.L × SpaceH1 P.L × SpaceH1 P.L) ×
        (SpaceH1 P.L × SpaceH1 P.L × SpaceH1 P.L),
      IsImplicitEulerStep P g Δt (femSubspaceP1 P.hL s ⊓ DirichletH1 P.L)
        (femSubspaceP1 P.hL s ⊓ MeanZeroH1 P.L) (femSubspaceP1 P.hL s ⊓ MeanZeroH1 P.L)
        (Function.update φ_h n U.1.1) (Function.update ψ_h n U.1.2.1)
        (Function.update w_h n U.1.2.2) (Function.update Φ_h n U.2.1)
        (Function.update Ψ_h n U.2.2.1) (Function.update W_h n U.2.2.2) n := by
  have := finiteDimensional_femSubspaceP1 P.hL hs
  have := Submodule.finiteDimensional_inf_left (femSubspaceP1 P.hL s) (DirichletH1 P.L)
  have := Submodule.finiteDimensional_inf_left (femSubspaceP1 P.hL s) (MeanZeroH1 P.L)
  exact existsUnique_implicitEulerStep P g hΔt hg.le _ _ _ φ_h ψ_h w_h Φ_h Ψ_h W_h hn
    hφ_prev hψ_prev hw_prev

/-- Discrete energy functional `E^n` (`main.tex:1028-1042`). -/
noncomputable def discreteEnergy (P : BresseParams) (g : ℝ → ℝ) (Δt : ℝ)
    (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L) (n : ℕ) : ℝ :=
  P.ρ₁ * ‖h1ValL P.L (Φ_h n)‖ ^ 2 + P.ρ₁ * ‖h1ValL P.L (W_h n)‖ ^ 2 +
    P.ρ₂ * ‖h1ValL P.L (Ψ_h n)‖ ^ 2 +
    P.k₁ * ‖h1DerivL P.L (φ_h n) + h1ValL P.L (ψ_h n) + P.l • h1ValL P.L (w_h n)‖ ^ 2 +
    P.k₃ * ‖h1DerivL P.L (w_h n) - P.l • h1ValL P.L (φ_h n)‖ ^ 2 +
    P.k₂ * ‖h1DerivL P.L (ψ_h n)‖ ^ 2 -
    (∫ t in (0 : ℝ)..(discreteTime Δt n), g t) * ‖h1DerivL P.L (ψ_h n)‖ ^ 2 +
    (1 / 2 : ℝ) * Δt * ∑ m ∈ Finset.Icc 1 n,
      g (discreteTime Δt (n - m)) * ‖h1DerivL P.L (ψ_h n) - h1DerivL P.L (ψ_h m)‖ ^ 2

lemma discreteEnergy_def (P : BresseParams) (g : ℝ → ℝ) (Δt : ℝ)
    (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L) (n : ℕ) :
    discreteEnergy P g Δt φ_h ψ_h w_h Φ_h Ψ_h W_h n =
      P.ρ₁ * ‖h1ValL P.L (Φ_h n)‖ ^ 2 + P.ρ₁ * ‖h1ValL P.L (W_h n)‖ ^ 2 +
        P.ρ₂ * ‖h1ValL P.L (Ψ_h n)‖ ^ 2 +
        P.k₁ * ‖h1DerivL P.L (φ_h n) + h1ValL P.L (ψ_h n) + P.l • h1ValL P.L (w_h n)‖ ^ 2 +
        P.k₃ * ‖h1DerivL P.L (w_h n) - P.l • h1ValL P.L (φ_h n)‖ ^ 2 +
        P.k₂ * ‖h1DerivL P.L (ψ_h n)‖ ^ 2 -
        (∫ t in (0 : ℝ)..(discreteTime Δt n), g t) * ‖h1DerivL P.L (ψ_h n)‖ ^ 2 +
        (1 / 2 : ℝ) * Δt * ∑ m ∈ Finset.Icc 1 n,
          g (discreteTime Δt (n - m)) * ‖h1DerivL P.L (ψ_h n) - h1DerivL P.L (ψ_h m)‖ ^ 2 := by
  rfl

private lemma kinetic_le_discreteEnergy {P : BresseParams} {g : ℝ → ℝ} (hA1 : RelaxationHypA1 P g)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L) (n : ℕ) :
    P.ρ₁ * ‖h1ValL P.L (Φ_h n)‖ ^ 2 + P.ρ₁ * ‖h1ValL P.L (W_h n)‖ ^ 2 +
      P.ρ₂ * ‖h1ValL P.L (Ψ_h n)‖ ^ 2 ≤ discreteEnergy P g Δt φ_h ψ_h w_h Φ_h Ψ_h W_h n := by
  rw [discreteEnergy_def]
  have hkc := mul_nonneg (kernel_coeff_pos hA1 (discreteTime_nonneg hΔt n)).le
    (sq_nonneg ‖h1DerivL P.L (ψ_h n)‖)
  have hsum : 0 ≤ (1 / 2 : ℝ) * Δt * ∑ m ∈ Finset.Icc 1 n,
      g (discreteTime Δt (n - m)) * ‖h1DerivL P.L (ψ_h n) - h1DerivL P.L (ψ_h m)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hΔt) (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hA1.nonneg _ (discreteTime_nonneg hΔt (n - m))) (sq_nonneg _))
  linarith [mul_nonneg P.hk₁.le
      (sq_nonneg ‖h1DerivL P.L (φ_h n) + h1ValL P.L (ψ_h n) + P.l • h1ValL P.L (w_h n)‖),
    mul_nonneg P.hk₃.le (sq_nonneg ‖h1DerivL P.L (w_h n) - P.l • h1ValL P.L (φ_h n)‖)]

/-- Non-negativity `E^n ≥ 0` of the discrete energy under hypothesis `(A1)` and `Δt ≥ 0`. -/
theorem discreteEnergy_nonneg {P : BresseParams} {g : ℝ → ℝ} (hA1 : RelaxationHypA1 P g)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L) (n : ℕ) :
    0 ≤ discreteEnergy P g Δt φ_h ψ_h w_h Φ_h Ψ_h W_h n :=
  le_trans (add_nonneg (add_nonneg (mul_nonneg P.hρ₁.le (sq_nonneg _))
    (mul_nonneg P.hρ₁.le (sq_nonneg _))) (mul_nonneg P.hρ₂.le (sq_nonneg _)))
    (kinetic_le_discreteEnergy hA1 hΔt φ_h ψ_h w_h Φ_h Ψ_h W_h n)

/-- Strict positivity `E^n > 0` on the nontrivial conforming `P₁` tent displacement `hatH1 P.L`. -/
theorem discreteEnergy_hatH1_pos (P : BresseParams) (g : ℝ → ℝ) (Δt : ℝ) (n : ℕ) :
    0 < discreteEnergy P g Δt (fun _ ↦ hatH1 P.L) 0 0 0 0 0 n := by
  rw [discreteEnergy_def]
  have hne := smul_ne_zero (neg_ne_zero.mpr P.hl.ne') (h1ValL_hatH1_ne_zero P.hL)
  have hpos : 0 < P.k₃ * ‖h1DerivL P.L (0 : SpaceH1 P.L) - P.l • h1ValL P.L (hatH1 P.L)‖ ^ 2 := by
    rw [map_zero, zero_sub, ← neg_smul]; exact mul_pos P.hk₃ (sq_pos_of_pos (norm_pos_iff.mpr hne))
  simpa using add_pos_of_nonneg_of_pos
    (mul_nonneg P.hk₁.le
      (sq_nonneg ‖h1DerivL P.L (hatH1 P.L) + h1ValL P.L 0 + P.l • h1ValL P.L 0‖)) hpos

/-- Non-vacuity of the coupled `P₁` implicit Euler scheme: from initial velocity `hatH1 P.L`, the
unique step-`1` implicit Euler iterate exists in the conforming `P₁` spaces and has `E^1 > 0`. -/
theorem exists_implicitEulerStep_femP1_discreteEnergy_pos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Δt : ℝ} (hΔt : 0 < Δt) (hg : g 0 * Δt < P.k₂) :
    ∃ φ_h ψ_h w_h Φ_h Ψ_h W_h : ℕ → SpaceH1 P.L,
      Φ_h 0 = hatH1 P.L ∧
      IsImplicitEulerStep P g Δt (femSubspaceP1 P.hL 2 ⊓ DirichletH1 P.L)
        (femSubspaceP1 P.hL 2 ⊓ MeanZeroH1 P.L) (femSubspaceP1 P.hL 2 ⊓ MeanZeroH1 P.L)
        φ_h ψ_h w_h Φ_h Ψ_h W_h 1 ∧
      0 < discreteEnergy P g Δt φ_h ψ_h w_h Φ_h Ψ_h W_h 1 := by
  let Φ₀ : ℕ → SpaceH1 P.L := fun _ ↦ hatH1 P.L
  obtain ⟨U, hU, _⟩ := existsUnique_implicitEulerStep_femP1 P g hΔt hg (by norm_num : 0 < 2)
    0 0 0 Φ₀ 0 0 le_rfl (Submodule.zero_mem _) (Submodule.zero_mem _) (Submodule.zero_mem _)
  set φ_h := Function.update (0 : ℕ → SpaceH1 P.L) 1 U.1.1
  set ψ_h := Function.update (0 : ℕ → SpaceH1 P.L) 1 U.1.2.1
  set w_h := Function.update (0 : ℕ → SpaceH1 P.L) 1 U.1.2.2
  set Φ_h := Function.update Φ₀ 1 U.2.1
  set Ψ_h := Function.update (0 : ℕ → SpaceH1 P.L) 1 U.2.2.1
  set W_h := Function.update (0 : ℕ → SpaceH1 P.L) 1 U.2.2.2
  have hΦ0 : Φ_h 0 = hatH1 P.L := by simp [Φ_h, Φ₀]
  refine ⟨φ_h, ψ_h, w_h, Φ_h, Ψ_h, W_h, hΦ0, hU, ?_⟩; by_contra hle
  have hkin := (kinetic_le_discreteEnergy hA1 hΔt.le φ_h ψ_h w_h Φ_h Ψ_h W_h 1).trans
    (not_lt.mp hle)
  have a1 := mul_nonneg P.hρ₁.le (sq_nonneg ‖h1ValL P.L (Φ_h 1)‖)
  have a2 := mul_nonneg P.hρ₁.le (sq_nonneg ‖h1ValL P.L (W_h 1)‖)
  have a3 := mul_nonneg P.hρ₂.le (sq_nonneg ‖h1ValL P.L (Ψ_h 1)‖)
  have hΦ1 : Φ_h 1 = 0 := eq_zero_of_mul_norm_h1ValL_sq_nonpos P.hρ₁ (by linarith)
  have hW1 : W_h 1 = 0 := eq_zero_of_mul_norm_h1ValL_sq_nonpos P.hρ₁ (by linarith)
  have hΨ1 : Ψ_h 1 = 0 := eq_zero_of_mul_norm_h1ValL_sq_nonpos P.hρ₂ (by linarith)
  have hφ1 : φ_h 1 = 0 := by simpa [Nat.sub_self, show φ_h 0 = 0 by simp [φ_h], hΦ1] using hU.vel_φ
  have hψ1 : ψ_h 1 = 0 := by simpa [Nat.sub_self, show ψ_h 0 = 0 by simp [ψ_h], hΨ1] using hU.vel_ψ
  have hw1 : w_h 1 = 0 := by simpa [Nat.sub_self, show w_h 0 = 0 by simp [w_h], hW1] using hU.vel_w
  have heq1 := hU.eq_φ (hatH1 P.L) ⟨hatH1_mem_femSubspaceP1 P.hL, hatH1_mem_dirichletH1 P.hL⟩
  rw [Nat.sub_self, hΦ1, hΦ0, hφ1, hψ1, hw1] at heq1
  simp only [zero_sub, map_neg, map_zero, smul_zero, add_zero, sub_zero, inner_neg_left,
    inner_zero_left, mul_zero, real_inner_self_eq_norm_sq] at heq1
  linarith [mul_pos (div_pos P.hρ₁ hΔt)
    (sq_pos_of_pos (norm_pos_iff.mpr (h1ValL_hatH1_ne_zero P.hL)))]

end Papers.arxiv_2102_12590
end
