module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, P. G. L. Leach,
   "Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation",
   arXiv:2107.01647 (v1), https://arxiv.org/abs/2107.01647, DOI:
   https://doi.org/10.1088/1402-4896/ac0dff. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01647.SolvableModels

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner Automorphisms and Model One-Dimensional Optimal Systems

Explicit inner automorphism groups, infinitesimal adjoint-derivative identities, and irredundant
Ovsiannikov one-dimensional optimal systems on the coordinate Lie algebras `DiagScaleLie4`,
`DiagScaleLie4 × ℝ`, and `TauCeti.heisenberg ℝ × ℝ`, supporting Sections 3 and 4 of Paliathanasis
and Leach (`arXiv:2107.01647v1`).

## Main declarations

- `diagAffAut`, `diagAdExp`, `diagAutGroup`, `diagOptimalSet`, `isOptimalOneDimSystem_diagScale`:
  inner automorphism group and exact 6-stratum 1D optimal system on `DiagScaleLie4`.
- `diagProdAutGroup`, `diagProdOptimalSet`, `isOptimalOneDimSystem_diagScaleProd`: inner
  automorphism group and exact 1D optimal system on `DiagScaleLie4 × ℝ`.
- `heisProdInnAut`, `heisProdAutGroup`, `heisProdOptimalSet`, `isOptimalOneDimSystem_heisProd`:
  inner automorphism group and exact 4-stratum 1D optimal system on `TauCeti.heisenberg ℝ × ℝ`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sw.04}`–`\label{sw.07}`,
  lines 236–267), Section 3 (lines 303–337), and Section 4 (lines 460–707).

## Formalization notes

Provides the irredundant model optimal systems transported to repair the Section 3 and Section 4
one-dimensional optimal system classifications; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01647

attribute [scoped instance 100] LieRing.ofAssociativeRing

/-! ### 1. Inner automorphisms and 1D optimal system on `DiagScaleLie4` -/

private lemma exp_neg_mul_cancel (a x : ℝ) : Real.exp a * (Real.exp (-a) * x) = x := by
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- General inner automorphism `F(s, t₁, t₂, t₃)` of `DiagScaleLie4`. -/
noncomputable def diagAffAut (s t₁ t₂ t₃ : ℝ) : DiagScaleLie4 ≃ₗ⁅ℝ⁆ DiagScaleLie4 where
  toFun x := ⟨![Real.exp (3 * s) * x.v 0 + t₁ * x.v 3,
    Real.exp s * x.v 1 + t₂ * x.v 3, Real.exp s * x.v 2 + t₃ * x.v 3, x.v 3]⟩
  invFun x := ⟨![Real.exp (-(3 * s)) * (x.v 0 - t₁ * x.v 3),
    Real.exp (-s) * (x.v 1 - t₂ * x.v 3), Real.exp (-s) * (x.v 2 - t₃ * x.v 3), x.v 3]⟩
  left_inv x := by ext i; fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]
  right_inv x := by ext i; fin_cases i <;> simp [exp_neg_mul_cancel]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  map_lie' {x y} := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem diagAffAut_v (s t₁ t₂ t₃ : ℝ) (x : DiagScaleLie4) :
    (diagAffAut s t₁ t₂ t₃ x).v =
      ![Real.exp (3 * s) * x.v 0 + t₁ * x.v 3, Real.exp s * x.v 1 + t₂ * x.v 3,
        Real.exp s * x.v 2 + t₃ * x.v 3, x.v 3] := by rfl

/-- `diagAffAut 0 0 0 0` is the identity Lie algebra equivalence. -/
theorem diagAffAut_zero : diagAffAut 0 0 0 0 = LieEquiv.refl := by
  ext x i; fin_cases i <;> simp

/-- Composition law for `diagAffAut`. -/
theorem diagAffAut_trans (s t₁ t₂ t₃ s' t₁' t₂' t₃' : ℝ) :
    (diagAffAut s t₁ t₂ t₃).trans (diagAffAut s' t₁' t₂' t₃') =
      diagAffAut (s + s') (Real.exp (3 * s') * t₁ + t₁')
        (Real.exp s' * t₂ + t₂') (Real.exp s' * t₃ + t₃') := by
  ext x i; fin_cases i <;> simp [Real.exp_add, mul_add, add_mul] <;> ring

/-- Inverse law for `diagAffAut`. -/
theorem diagAffAut_symm (s t₁ t₂ t₃ : ℝ) :
    (diagAffAut s t₁ t₂ t₃).symm =
      diagAffAut (-s) (-Real.exp (-(3 * s)) * t₁) (-Real.exp (-s) * t₂) (-Real.exp (-s) * t₃) :=
  LieEquiv.ext fun y ↦ (diagAffAut s t₁ t₂ t₃).injective <| by
    change (diagAffAut s t₁ t₂ t₃) ((diagAffAut s t₁ t₂ t₃).symm y) =
      ((diagAffAut (-s) (-Real.exp (-(3 * s)) * t₁) (-Real.exp (-s) * t₂)
        (-Real.exp (-s) * t₃)).trans (diagAffAut s t₁ t₂ t₃)) y
    rw [LieEquiv.apply_symm_apply, diagAffAut_trans]
    ext i; fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]

/-- Elementary one-parameter adjoint automorphism `Ad(exp(ε eᵢ))` on `DiagScaleLie4`. -/
noncomputable def diagAdExp (i : Fin 4) (ε : ℝ) : DiagScaleLie4 ≃ₗ⁅ℝ⁆ DiagScaleLie4 :=
  match i with
  | 0 => diagAffAut 0 (-3 * ε) 0 0 | 1 => diagAffAut 0 0 (-ε) 0
  | 2 => diagAffAut 0 0 0 (-ε)     | 3 => diagAffAut ε 0 0 0

@[simp] theorem diagAdExp_zero (ε : ℝ) : diagAdExp 0 ε = diagAffAut 0 (-3 * ε) 0 0 := by rfl
@[simp] theorem diagAdExp_one (ε : ℝ) : diagAdExp 1 ε = diagAffAut 0 0 (-ε) 0 := by rfl
@[simp] theorem diagAdExp_two (ε : ℝ) : diagAdExp 2 ε = diagAffAut 0 0 0 (-ε) := by rfl
@[simp] theorem diagAdExp_three (ε : ℝ) : diagAdExp 3 ε = diagAffAut ε 0 0 0 := by rfl

/-- Infinitesimal generator derivative of translation automorphisms on `DiagScaleLie4`. -/
theorem hasDerivAt_diagTrans (a₀ a₂ : ℝ) (x : DiagScaleLie4) :
    HasDerivAt (fun ε ↦ (diagAffAut 0 (-3 * a₀ * ε) 0 (-a₂ * ε) x).v)
      (-⁅(⟨![a₀, 0, a₂, 0]⟩ : DiagScaleLie4), x⁆).v 0 := by
  have hbr : (-⁅(⟨![a₀, 0, a₂, 0]⟩ : DiagScaleLie4), x⁆).v =
      ![-3 * a₀ * x.v 3, 0, -a₂ * x.v 3, 0] := by
    ext i; fin_cases i <;> simp <;> ring
  rw [hbr, hasDerivAt_pi]; intro j; fin_cases j <;> simp only [diagAffAut_v]
  · simpa [mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (-3 * a₀)).mul_const (x.v 3)).const_add (x.v 0)
  · simpa using (hasDerivAt_const (0 : ℝ) (x.v 1))
  · simpa [mul_assoc, mul_comm] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (-a₂)).mul_const (x.v 3)).const_add (x.v 2)
  · exact hasDerivAt_const _ _

/-- Infinitesimal generator derivative of `diagAdExp i (k * ε)` at `ε = 0`. -/
theorem hasDerivAt_diagAdExp_scale (i : Fin 4) (k : ℝ) (x : DiagScaleLie4) :
    HasDerivAt (fun ε ↦ (diagAdExp i (k * ε) x).v)
      (-⁅(k • (SemidirectLie4.basis i : DiagScaleLie4)), x⁆).v 0 := by
  have hk : HasDerivAt (fun ε : ℝ ↦ k * ε) k 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
  rw [SemidirectLie4.basis_apply]
  fin_cases i
  · change HasDerivAt (fun ε ↦ (diagAdExp 0 (k * ε) x).v)
      (-⁅k • (⟨Pi.single 0 1⟩ : DiagScaleLie4), x⁆).v 0
    have hbr : (-⁅k • (⟨Pi.single 0 1⟩ : DiagScaleLie4), x⁆).v = ![-3 * k * x.v 3, 0, 0, 0] := by
      ext j; fin_cases j <;> simp; ring
    rw [hbr, hasDerivAt_pi]; intro j; fin_cases j <;> simp only [diagAdExp, diagAffAut_v]
    · simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hk.const_mul (-3)).mul_const (x.v 3) |>.const_add (x.v 0)
    · simpa using hasDerivAt_const (0 : ℝ) (x.v 1)
    · simpa using hasDerivAt_const (0 : ℝ) (x.v 2)
    · exact hasDerivAt_const _ _
  · change HasDerivAt (fun ε ↦ (diagAdExp 1 (k * ε) x).v)
      (-⁅k • (⟨Pi.single 1 1⟩ : DiagScaleLie4), x⁆).v 0
    have hbr : (-⁅k • (⟨Pi.single 1 1⟩ : DiagScaleLie4), x⁆).v = ![0, -k * x.v 3, 0, 0] := by
      ext j; fin_cases j <;> simp
    rw [hbr, hasDerivAt_pi]; intro j; fin_cases j <;> simp only [diagAdExp, diagAffAut_v]
    · simpa using hasDerivAt_const (0 : ℝ) (x.v 0)
    · simpa [mul_assoc, mul_comm] using hk.neg.mul_const (x.v 3) |>.const_add (x.v 1)
    · simpa using hasDerivAt_const (0 : ℝ) (x.v 2)
    · exact hasDerivAt_const _ _
  · change HasDerivAt (fun ε ↦ (diagAdExp 2 (k * ε) x).v)
      (-⁅k • (⟨Pi.single 2 1⟩ : DiagScaleLie4), x⁆).v 0
    have hbr : (-⁅k • (⟨Pi.single 2 1⟩ : DiagScaleLie4), x⁆).v = ![0, 0, -k * x.v 3, 0] := by
      ext j; fin_cases j <;> simp
    rw [hbr, hasDerivAt_pi]; intro j; fin_cases j <;> simp only [diagAdExp, diagAffAut_v]
    · simpa using hasDerivAt_const (0 : ℝ) (x.v 0)
    · simpa using hasDerivAt_const (0 : ℝ) (x.v 1)
    · simpa [mul_assoc, mul_comm] using hk.neg.mul_const (x.v 3) |>.const_add (x.v 2)
    · exact hasDerivAt_const _ _
  · change HasDerivAt (fun ε ↦ (diagAdExp 3 (k * ε) x).v)
      (-⁅k • (⟨Pi.single 3 1⟩ : DiagScaleLie4), x⁆).v 0
    have hbr : (-⁅k • (⟨Pi.single 3 1⟩ : DiagScaleLie4), x⁆).v =
        ![3 * k * x.v 0, k * x.v 1, k * x.v 2, 0] := by
      ext j; fin_cases j <;> simp [mul_comm, mul_assoc]
    rw [hbr, hasDerivAt_pi]; intro j; fin_cases j <;> simp only [diagAdExp, diagAffAut_v]
    · simpa [mul_assoc, mul_comm, mul_left_comm] using ((hk.const_mul 3).exp).mul_const (x.v 0)
    · simpa [mul_comm] using hk.exp.mul_const (x.v 1)
    · simpa [mul_comm] using hk.exp.mul_const (x.v 2)
    · exact hasDerivAt_const _ _

/-- Generated inner automorphism subgroup of `DiagScaleLie4`. -/
def diagAutGroup : Set (DiagScaleLie4 ≃ₗ⁅ℝ⁆ DiagScaleLie4) :=
  genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = diagAdExp i ε}

/-- Explicit coordinate description of `diagAutGroup`. -/
theorem diagAutGroup_eq_range_diagAffAut :
    diagAutGroup = {g | ∃ s t₁ t₂ t₃ : ℝ, g = diagAffAut s t₁ t₂ t₃} := by
  refine genAutGroup_le ⟨⟨0, 0, 0, 0, diagAffAut_zero.symm⟩, ?_, ?_⟩
    (by rintro _ ⟨i, ε, rfl⟩; fin_cases i <;> exact ⟨_, _, _, _, rfl⟩) ?_
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩; exact ⟨_, _, _, _, diagAffAut_symm s t₁ t₂ t₃⟩
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩ _ ⟨s', t₁', t₂', t₃', rfl⟩
    exact ⟨_, _, _, _, diagAffAut_trans s t₁ t₂ t₃ s' t₁' t₂' t₃'⟩
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩
    have h := isAutSubgroup_genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = diagAdExp i ε}
    convert h.2.2 _ (subset_genAutGroup _ ⟨3, s, rfl⟩) _
      (h.2.2 _ (subset_genAutGroup _ ⟨0, -t₁ / 3, rfl⟩) _
        (h.2.2 _ (subset_genAutGroup _ ⟨1, -t₂, rfl⟩) _
          (subset_genAutGroup _ ⟨2, -t₃, rfl⟩))) using 1
    ext x i; fin_cases i <;> simp [diagAdExp]; ring

/-- Exact 6-stratum one-dimensional optimal system on `DiagScaleLie4`. -/
def diagOptimalSet : Set DiagScaleLie4 :=
  {SemidirectLie4.e4, SemidirectLie4.e1, SemidirectLie4.e1 + SemidirectLie4.e3,
    SemidirectLie4.e1 - SemidirectLie4.e3, SemidirectLie4.e3} ∪
  Set.range (fun α : ℝ ↦ SemidirectLie4.e1 + SemidirectLie4.e2 + α • SemidirectLie4.e3) ∪
  Set.range (fun α : ℝ ↦ SemidirectLie4.e1 - SemidirectLie4.e2 + α • SemidirectLie4.e3) ∪
  Set.range (fun α : ℝ ↦ SemidirectLie4.e2 + α • SemidirectLie4.e3)

theorem diagOptimalSet_def :
    diagOptimalSet =
      {SemidirectLie4.e4, SemidirectLie4.e1, SemidirectLie4.e1 + SemidirectLie4.e3,
        SemidirectLie4.e1 - SemidirectLie4.e3, SemidirectLie4.e3} ∪
      Set.range (fun α : ℝ ↦ SemidirectLie4.e1 + SemidirectLie4.e2 + α • SemidirectLie4.e3) ∪
      Set.range (fun α : ℝ ↦ SemidirectLie4.e1 - SemidirectLie4.e2 + α • SemidirectLie4.e3) ∪
      Set.range (fun α : ℝ ↦ SemidirectLie4.e2 + α • SemidirectLie4.e3) := by rfl

/-- Coordinate characterization of membership in `diagOptimalSet`. -/
theorem mem_diagOptimalSet_iff_coords (x : DiagScaleLie4) :
    x ∈ diagOptimalSet ↔
      (x.v 3 = 1 ∧ x.v 0 = 0 ∧ x.v 1 = 0 ∧ x.v 2 = 0) ∨
      (x.v 3 = 0 ∧ x.v 0 = 1 ∧
        ((x.v 1 = 1 ∨ x.v 1 = -1) ∨ (x.v 1 = 0 ∧ (x.v 2 = 0 ∨ x.v 2 = 1 ∨ x.v 2 = -1)))) ∨
      (x.v 3 = 0 ∧ x.v 0 = 0 ∧ x.v 1 = 1) ∨
      (x.v 3 = 0 ∧ x.v 0 = 0 ∧ x.v 1 = 0 ∧ x.v 2 = 1) := by
  constructor
  · rintro ((((rfl | rfl | rfl | rfl | rfl) | ⟨α, rfl⟩) | ⟨α, rfl⟩) | ⟨α, rfl⟩) <;> simp
  · rintro (⟨h3, h0, h1, h2⟩ | ⟨h3, h0, (h1 | h1) | ⟨h1, h2 | h2 | h2⟩⟩ | ⟨h3, h0, h1⟩ |
      ⟨h3, h0, h1, h2⟩)
    · left; left; left; left; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    · left; left; right; refine ⟨x.v 2, ?_⟩; ext i; fin_cases i <;> simp [h0, h1, h3]
    · left; right; refine ⟨x.v 2, ?_⟩; ext i; fin_cases i <;> simp [h0, h1, h3]
    · left; left; left; right; left; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    · left; left; left; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    · left; left; left; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    · right; refine ⟨x.v 2, ?_⟩; ext i; fin_cases i <;> simp [h0, h1, h3]
    · left; left; left; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2, h3]

private lemma exists_half_log_scale {x₀ u : ℝ} (hx₀ : x₀ ≠ 0) (hu : u ≠ 0) :
    ∃ s σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Real.exp s * σ * u ≠ 0 ∧
      Real.exp (3 * s) * x₀ = Real.exp s * σ * u ∧
      ∀ w : ℝ, Real.exp s * w = (Real.exp s * σ * u) * (σ * (w / u)) := by
  set s := Real.log |u / x₀| / 2
  set σ : ℝ := if 0 < u / x₀ then 1 else -1
  have hσ_or : σ = 1 ∨ σ = -1 := by by_cases h : 0 < u / x₀ <;> simp [σ, h]
  have hσ2 : σ * σ = 1 := by rcases hσ_or with h | h <;> rw [h] <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ_or with h | h <;> rw [h] <;> norm_num
  have hσ_abs : |u / x₀| = σ * (u / x₀) := by
    rcases lt_or_gt_of_ne (div_ne_zero hu hx₀) with h | h
    · simp [σ, not_lt.mpr (le_of_lt h), abs_of_neg h]
    · simp [σ, h, abs_of_pos h]
  have he3s : Real.exp (3 * s) = Real.exp s * |u / x₀| := by
    rw [← Real.exp_log (abs_pos.mpr (div_ne_zero hu hx₀)), ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  refine ⟨s, σ, hσ_or, mul_ne_zero (mul_ne_zero (Real.exp_ne_zero s) hσ_ne) hu, ?_, fun w ↦ ?_⟩
  · rw [he3s, hσ_abs]; field_simp [hx₀]
  · calc Real.exp s * w = Real.exp s * (σ * σ) * (u * (w / u)) := by
          rw [hσ2, mul_one, mul_div_cancel₀ _ hu]
      _ = (Real.exp s * σ * u) * (σ * (w / u)) := by ring

private lemma pos_mul_sign_eq {a u w : ℝ} (ha : 0 < a) (hu : u = 1 ∨ u = -1)
    (hw : w = 1 ∨ w = -1) (heq : a * u = w) : a = 1 ∧ u = w := by
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> constructor <;> linarith

/-- `diagOptimalSet` is an exact Ovsiannikov optimal one-dimensional system on `DiagScaleLie4`. -/
theorem isOptimalOneDimSystem_diagScale :
    LieAlgebra.IsOptimalOneDimSystem diagAutGroup diagOptimalSet := by
  rw [diagAutGroup_eq_range_diagAffAut]; refine ⟨?_, ?_, ?_⟩
  · intro x hx h0; rw [mem_diagOptimalSet_iff_coords, h0] at hx
    rcases hx with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> exact one_ne_zero h.symm
  · intro x hx
    by_cases hx3 : x.v 3 ≠ 0
    · have he4 : SemidirectLie4.e4 ∈ diagOptimalSet :=
        (mem_diagOptimalSet_iff_coords _).mpr (Or.inl (by simp))
      refine ⟨SemidirectLie4.e4, he4,
        diagAffAut 0 (-x.v 0 / x.v 3) (-x.v 1 / x.v 3) (-x.v 2 / x.v 3),
        ⟨0, _, _, _, rfl⟩, x.v 3, hx3, ?_⟩
      ext i; fin_cases i <;> simp [div_mul_cancel₀ _ hx3]
    · push Not at hx3
      by_cases hx0 : x.v 0 = 0
      · by_cases hx1 : x.v 1 ≠ 0
        · refine ⟨⟨![0, 1, x.v 2 / x.v 1, 0]⟩,
            (mem_diagOptimalSet_iff_coords _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
            diagAffAut 0 0 0 0, ⟨0, 0, 0, 0, rfl⟩, x.v 1, hx1, ?_⟩
          ext i; fin_cases i <;> simp [hx0, hx3, mul_div_cancel₀ _ hx1]
        · push Not at hx1
          have hx2 : x.v 2 ≠ 0 := fun h2 ↦ hx (by ext i; fin_cases i <;> simp [hx0, hx1, h2, hx3])
          refine ⟨SemidirectLie4.e3,
            (mem_diagOptimalSet_iff_coords _).mpr (Or.inr (Or.inr (Or.inr (by simp)))),
            diagAffAut 0 0 0 0, ⟨0, 0, 0, 0, rfl⟩, x.v 2, hx2, ?_⟩
          ext i; fin_cases i <;> simp [hx0, hx1, hx3]
      · by_cases hx1 : x.v 1 ≠ 0
        · obtain ⟨s, σ, hσ, hc, he0, hew⟩ := exists_half_log_scale hx0 hx1
          refine ⟨⟨![1, σ, σ * (x.v 2 / x.v 1), 0]⟩,
            (mem_diagOptimalSet_iff_coords _).mpr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl hσ⟩)),
            diagAffAut s 0 0 0, ⟨s, 0, 0, 0, rfl⟩, Real.exp s * σ * x.v 1, hc, ?_⟩
          ext i; fin_cases i
          · simpa [hx3] using he0
          · simpa [hx3, div_self hx1] using hew (x.v 1)
          · simpa [hx3] using hew (x.v 2)
          · simp [hx3]
        · push Not at hx1
          by_cases hx2 : x.v 2 = 0
          · refine ⟨SemidirectLie4.e1, (mem_diagOptimalSet_iff_coords _).mpr
              (Or.inr (Or.inl ⟨by simp, by simp, Or.inr ⟨by simp, Or.inl (by simp)⟩⟩)),
              diagAffAut 0 0 0 0, ⟨0, 0, 0, 0, rfl⟩, x.v 0, hx0, ?_⟩
            ext i; fin_cases i <;> simp [hx1, hx2, hx3]
          · obtain ⟨s, σ, hσ, hc, he0, hew⟩ := exists_half_log_scale hx0 hx2
            refine ⟨⟨![1, 0, σ, 0]⟩, (mem_diagOptimalSet_iff_coords _).mpr
                (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, Or.inr hσ⟩⟩)),
              diagAffAut s 0 0 0, ⟨s, 0, 0, 0, rfl⟩, Real.exp s * σ * x.v 2, hc, ?_⟩
            ext i; fin_cases i
            · simpa [hx3] using he0
            · simp [hx1, hx3]
            · simpa [hx3, div_self hx2] using hew (x.v 2)
            · simp [hx3]
  · intro x hx y hy ⟨_, ⟨s, t₁, t₂, t₃, rfl⟩, c, hc, hrel⟩
    have hv : ∀ i : Fin 4, (diagAffAut s t₁ t₂ t₃ x).v i = c * y.v i :=
      fun i ↦ by simpa using congrFun (congrArg SemidirectLie4.v hrel) i
    have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
    simp only [diagAffAut_v, Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1 hv2 hv3
    change Real.exp s * x.v 2 + t₃ * x.v 3 = c * y.v 2 at hv2
    change x.v 3 = c * y.v 3 at hv3
    rw [mem_diagOptimalSet_iff_coords] at hx hy
    have hexp : 0 < Real.exp s := Real.exp_pos s
    have hexp3 : 0 < Real.exp (3 * s) := Real.exp_pos (3 * s)
    have hexp2 : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
    have he31 : Real.exp (3 * s) = Real.exp s * Real.exp (2 * s) := by
      rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
    ext i
    rcases hx with ⟨hx3, hx0, hx1, hx2⟩ | ⟨hx3, hx0, hx12⟩ | ⟨hx3, hx0, hx1⟩ |
      ⟨hx3, hx0, hx1, hx2⟩
    · rcases hy with ⟨hy3, hy0, hy1, hy2⟩ | ⟨hy3, -⟩ | ⟨hy3, -⟩ | ⟨hy3, -⟩
      · fin_cases i <;> simp [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]
      all_goals exfalso; simp [hx3, hy3] at hv3
    · rcases hy with ⟨hy3, -⟩ | ⟨hy3, hy0, hy12⟩ | ⟨hy3, hy0, -⟩ | ⟨hy3, hy0, -⟩
      · exfalso; simp [hx3, hy3] at hv3; exact hc hv3.symm
      · simp only [hx3, hx0, hy0, mul_zero, add_zero, mul_one] at hv0 hv1 hv2
        subst hv0
        rcases hx12 with hx1 | ⟨hx1, hx2⟩ <;> rcases hy12 with hy1 | ⟨hy1, hy2⟩
        · have hsign : Real.exp (2 * s) * y.v 1 = x.v 1 := by
            rcases hx1 with hx1 | hx1 <;> rcases hy1 with hy1 | hy1 <;> nlinarith [he31, hexp]
          obtain ⟨he21, h1eq⟩ := pos_mul_sign_eq hexp2 hy1 hx1 hsign
          have hs0 : s = 0 := by simpa using congrArg Real.log he21
          subst hs0; simp at hv2; fin_cases i <;> simp [hx0, hx3, hy0, hy3, h1eq, hv2]
        · exfalso; simp [hy1] at hv1; rcases hx1 with hx1 | hx1 <;> linarith
        · exfalso; simp [hx1] at hv1; rcases hy1 with hy1 | hy1 <;> linarith
        · have h2eq : x.v 2 = y.v 2 := by
            rcases hx2 with hx2 | hx2 | hx2 <;> rcases hy2 with hy2 | hy2 | hy2 <;>
              simp [hx2, hy2] at hv2 ⊢ <;> nlinarith [he31, hexp, hexp2]
          fin_cases i <;> simp [hx0, hx1, hx3, hy0, hy1, hy3, h2eq]
      all_goals exfalso; simp [hx3, hx0, hy0] at hv0
    · rcases hy with ⟨hy3, -⟩ | ⟨hy3, hy0, -⟩ | ⟨hy3, hy0, hy1⟩ | ⟨hy3, hy0, hy1, -⟩
      · exfalso; simp [hx3, hy3] at hv3; exact hc hv3.symm
      · exfalso; simp [hx3, hx0, hy0] at hv0; exact hc hv0.symm
      · simp only [hx3, hx1, hy1, mul_zero, add_zero, mul_one] at hv1 hv2
        subst hv1
        have h2eq : x.v 2 = y.v 2 := mul_left_cancel₀ (Real.exp_ne_zero s) hv2
        fin_cases i <;> simp [hx0, hx1, hx3, hy0, hy1, hy3, h2eq]
      · exfalso; simp [hx3, hx1, hy1] at hv1
    · rcases hy with ⟨hy3, -⟩ | ⟨hy3, hy0, -⟩ | ⟨hy3, hy0, hy1⟩ | ⟨hy3, hy0, hy1, hy2⟩
      · exfalso; simp [hx3, hy3] at hv3; exact hc hv3.symm
      · exfalso; simp [hx3, hx0, hy0] at hv0; exact hc hv0.symm
      · exfalso; simp [hx3, hx1, hy1] at hv1; exact hc hv1.symm
      · fin_cases i <;> simp [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]

/-! ### 2. Inner automorphisms and 1D optimal system on `DiagScaleLie4 × ℝ` -/

/-- Generated inner automorphism subgroup of `DiagScaleLie4 × ℝ`. -/
def diagProdAutGroup : Set ((DiagScaleLie4 × ℝ) ≃ₗ⁅ℝ⁆ (DiagScaleLie4 × ℝ)) :=
  genAutGroup {g | ∃ i : Fin 4, ∃ ε : ℝ, g = (diagAdExp i ε).prodCongr LieEquiv.refl}

/-- Explicit coordinate description of `diagProdAutGroup`. -/
theorem diagProdAutGroup_eq :
    diagProdAutGroup =
      {g | ∃ s t₁ t₂ t₃ : ℝ, g = (diagAffAut s t₁ t₂ t₃).prodCongr LieEquiv.refl} := by
  refine genAutGroup_le ⟨⟨0, 0, 0, 0, by rw [diagAffAut_zero]; simp⟩, ?_, ?_⟩
    (by rintro _ ⟨i, ε, rfl⟩; fin_cases i <;> exact ⟨_, _, _, _, rfl⟩) ?_
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩
    refine ⟨-s, -Real.exp (-(3 * s)) * t₁, -Real.exp (-s) * t₂, -Real.exp (-s) * t₃, ?_⟩
    refine LieEquiv.ext fun ⟨x, z⟩ ↦ Prod.ext ?_ rfl
    exact congrArg (fun f : DiagScaleLie4 ≃ₗ⁅ℝ⁆ DiagScaleLie4 ↦ f x)
      (diagAffAut_symm s t₁ t₂ t₃)
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩ _ ⟨s', t₁', t₂', t₃', rfl⟩
    refine ⟨s + s', Real.exp (3 * s') * t₁ + t₁', Real.exp s' * t₂ + t₂',
      Real.exp s' * t₃ + t₃', ?_⟩
    refine LieEquiv.ext fun ⟨x, z⟩ ↦ Prod.ext ?_ rfl
    exact congrArg (fun f : DiagScaleLie4 ≃ₗ⁅ℝ⁆ DiagScaleLie4 ↦ f x)
      (diagAffAut_trans s t₁ t₂ t₃ s' t₁' t₂' t₃')
  · rintro _ ⟨s, t₁, t₂, t₃, rfl⟩
    have h := isAutSubgroup_genAutGroup
      {g | ∃ i : Fin 4, ∃ ε : ℝ, g = (diagAdExp i ε).prodCongr (LieEquiv.refl (R := ℝ) (L₁ := ℝ))}
    convert h.2.2 _ (subset_genAutGroup _ ⟨3, s, rfl⟩) _
      (h.2.2 _ (subset_genAutGroup _ ⟨0, -t₁ / 3, rfl⟩) _
        (h.2.2 _ (subset_genAutGroup _ ⟨1, -t₂, rfl⟩) _
          (subset_genAutGroup _ ⟨2, -t₃, rfl⟩))) using 1
    refine LieEquiv.ext fun ⟨x, z⟩ ↦ Prod.ext ?_ rfl
    ext i; fin_cases i <;> simp [diagAdExp]; ring

/-- Exact one-dimensional optimal system on `DiagScaleLie4 × ℝ`. -/
def diagProdOptimalSet : Set (DiagScaleLie4 × ℝ) :=
  Set.range (fun γ : ℝ ↦ (SemidirectLie4.e4, γ)) ∪
  {(0, 1), (SemidirectLie4.e3, 1), (-SemidirectLie4.e3, 1)} ∪
  ((fun x ↦ (x, (0 : ℝ))) '' diagOptimalSet) ∪
  Set.range (fun p : ℝ × ℝ ↦
    (SemidirectLie4.e1 + p.1 • SemidirectLie4.e2 + p.2 • SemidirectLie4.e3, 1)) ∪
  Set.range (fun p : ℝ × ℝ ↦
    (-SemidirectLie4.e1 + p.1 • SemidirectLie4.e2 + p.2 • SemidirectLie4.e3, 1)) ∪
  Set.range (fun α : ℝ ↦ (SemidirectLie4.e2 + α • SemidirectLie4.e3, 1)) ∪
  Set.range (fun α : ℝ ↦ (-SemidirectLie4.e2 + α • SemidirectLie4.e3, 1))

theorem diagProdOptimalSet_def :
    diagProdOptimalSet =
      Set.range (fun γ : ℝ ↦ (SemidirectLie4.e4, γ)) ∪
      {(0, 1), (SemidirectLie4.e3, 1), (-SemidirectLie4.e3, 1)} ∪
      ((fun x ↦ (x, (0 : ℝ))) '' diagOptimalSet) ∪
      Set.range (fun p : ℝ × ℝ ↦
        (SemidirectLie4.e1 + p.1 • SemidirectLie4.e2 + p.2 • SemidirectLie4.e3, 1)) ∪
      Set.range (fun p : ℝ × ℝ ↦
        (-SemidirectLie4.e1 + p.1 • SemidirectLie4.e2 + p.2 • SemidirectLie4.e3, 1)) ∪
      Set.range (fun α : ℝ ↦ (SemidirectLie4.e2 + α • SemidirectLie4.e3, 1)) ∪
      Set.range (fun α : ℝ ↦ (-SemidirectLie4.e2 + α • SemidirectLie4.e3, 1)) := by rfl

/-- Coordinate characterization of membership in `diagProdOptimalSet`. -/
theorem mem_diagProdOptimalSet_iff (x : DiagScaleLie4) (z : ℝ) :
    (x, z) ∈ diagProdOptimalSet ↔
      (x.v 3 = 1 ∧ x.v 0 = 0 ∧ x.v 1 = 0 ∧ x.v 2 = 0) ∨
      (x.v 3 = 0 ∧ z = 0 ∧ x ∈ diagOptimalSet) ∨
      (x.v 3 = 0 ∧ z = 1 ∧
        ((x.v 0 = 1 ∨ x.v 0 = -1) ∨
          (x.v 0 = 0 ∧ (x.v 1 = 1 ∨ x.v 1 = -1)) ∨
          (x.v 0 = 0 ∧ x.v 1 = 0 ∧ (x.v 2 = 0 ∨ x.v 2 = 1 ∨ x.v 2 = -1)))) := by
  constructor
  · rintro ((((((⟨γ, h⟩ | (h | h | h)) | ⟨u, hu, h⟩) | ⟨q, h⟩) | ⟨q, h⟩) | ⟨α, h⟩) | ⟨α, h⟩) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr ⟨by simp, rfl, Or.inr (Or.inr ⟨by simp, by simp, Or.inl (by simp)⟩)⟩)
    · exact Or.inr (Or.inr ⟨by simp, rfl,
        Or.inr (Or.inr ⟨by simp, by simp, Or.inr (Or.inl (by simp))⟩)⟩)
    · exact Or.inr (Or.inr ⟨by simp, rfl,
        Or.inr (Or.inr ⟨by simp, by simp, Or.inr (Or.inr (by simp))⟩)⟩)
    · by_cases hu3 : u.v 3 = 0
      · exact Or.inr (Or.inl ⟨hu3, rfl, hu⟩)
      · rcases (mem_diagOptimalSet_iff_coords u).mp hu with ⟨h3, h0, h1, h2⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ |
          ⟨h3, -⟩
        · exact Or.inl ⟨h3, h0, h1, h2⟩
        all_goals exact absurd h3 hu3
    · exact Or.inr (Or.inr ⟨by simp, rfl, Or.inl (Or.inl (by simp))⟩)
    · exact Or.inr (Or.inr ⟨by simp, rfl, Or.inl (Or.inr (by simp))⟩)
    · exact Or.inr (Or.inr ⟨by simp, rfl, Or.inr (Or.inl ⟨by simp, Or.inl (by simp)⟩)⟩)
    · exact Or.inr (Or.inr ⟨by simp, rfl, Or.inr (Or.inl ⟨by simp, Or.inr (by simp)⟩)⟩)
  · rintro (⟨h3, h0, h1, h2⟩ | ⟨_, rfl, hx⟩ |
      ⟨h3, rfl, (h0 | h0) | ⟨h0, h1 | h1⟩ | ⟨h0, h1, h2 | h2 | h2⟩⟩)
    · left; left; left; left; left; left
      refine ⟨z, Prod.ext ?_ rfl⟩; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))))
    · left; left; left; right
      refine ⟨(x.v 1, x.v 2), Prod.ext ?_ rfl⟩; ext i; fin_cases i <;> simp [h0, h3]
    · left; left; right
      refine ⟨(x.v 1, x.v 2), Prod.ext ?_ rfl⟩; ext i; fin_cases i <;> simp [h0, h3]
    · left; right; refine ⟨x.v 2, Prod.ext ?_ rfl⟩; ext i; fin_cases i <;> simp [h0, h1, h3]
    · right; refine ⟨x.v 2, Prod.ext ?_ rfl⟩; ext i; fin_cases i <;> simp [h0, h1, h3]
    · left; left; left; left; left; right; left
      refine Prod.ext ?_ rfl; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    · left; left; left; left; left; right; right; left
      refine Prod.ext ?_ rfl; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    · left; left; left; left; left; right; right; right
      refine Prod.ext ?_ rfl; ext i; fin_cases i <;> simp [h0, h1, h2, h3]

private lemma exists_exp_mul_eq_sign {r : ℝ} (hr : r ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    ∃ s : ℝ, Real.exp (k * s) * r = 1 ∨ Real.exp (k * s) * r = -1 := by
  refine ⟨-Real.log |r| / k, ?_⟩
  rw [mul_div_cancel₀ _ hk, Real.exp_neg, Real.exp_log (abs_pos.mpr hr)]
  rcases lt_or_gt_of_ne hr with h | h
  · right; rw [abs_of_neg h]; field_simp [hr]
  · left; rw [abs_of_pos h, inv_mul_cancel₀ hr]

/-- `diagProdOptimalSet` is an exact Ovsiannikov optimal one-dimensional system on
`DiagScaleLie4 × ℝ`. -/
theorem isOptimalOneDimSystem_diagScaleProd :
    LieAlgebra.IsOptimalOneDimSystem diagProdAutGroup diagProdOptimalSet := by
  have hB := isOptimalOneDimSystem_diagScale
  rw [diagProdAutGroup_eq]; refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, z⟩ hp h0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    rw [mem_diagProdOptimalSet_iff] at hp
    rcases hp with ⟨h3, _⟩ | ⟨_, _, hx⟩ | ⟨_, hz, _⟩
    · exact one_ne_zero h3.symm
    · exact hB.1 0 hx rfl
    · exact one_ne_zero hz.symm
  · rintro ⟨x, z⟩ hxz
    by_cases hx3 : x.v 3 ≠ 0
    · refine ⟨(SemidirectLie4.e4, z / x.v 3),
        (mem_diagProdOptimalSet_iff _ _).mpr (Or.inl (by simp)),
        (diagAffAut 0 (-x.v 0 / x.v 3) (-x.v 1 / x.v 3) (-x.v 2 / x.v 3)).prodCongr LieEquiv.refl,
        ⟨0, _, _, _, rfl⟩, x.v 3, hx3, Prod.ext ?_ (by simp [mul_div_cancel₀ _ hx3])⟩
      ext i; fin_cases i <;> simp [div_mul_cancel₀ _ hx3]
    · push Not at hx3
      by_cases hz : z = 0
      · subst hz
        obtain ⟨y, hy, g, hg, c, hc, hgx⟩ := hB.2.1 x (fun h0 ↦ hxz (Prod.ext h0 rfl))
        rw [diagAutGroup_eq_range_diagAffAut] at hg
        obtain ⟨s, t₁, t₂, t₃, rfl⟩ := hg
        have hy3 : y.v 3 = 0 := by
          have hv3 : x.v 3 = c * y.v 3 := by
            simpa using congrFun (congrArg SemidirectLie4.v hgx) 3
          rw [hx3] at hv3; exact (mul_eq_zero.mp hv3.symm).resolve_left hc
        exact ⟨(y, 0), (mem_diagProdOptimalSet_iff _ _).mpr (Or.inr (Or.inl ⟨hy3, rfl, hy⟩)),
          (diagAffAut s t₁ t₂ t₃).prodCongr LieEquiv.refl, ⟨s, t₁, t₂, t₃, rfl⟩, c, hc,
          Prod.ext hgx (by simp)⟩
      · by_cases hu0 : x.v 0 / z ≠ 0
        · obtain ⟨s, hs⟩ := exists_exp_mul_eq_sign hu0 (by norm_num : (3 : ℝ) ≠ 0)
          refine ⟨(⟨![Real.exp (3 * s) * (x.v 0 / z), Real.exp s * (x.v 1 / z),
              Real.exp s * (x.v 2 / z), 0]⟩, 1),
            (mem_diagProdOptimalSet_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl hs⟩)),
            (diagAffAut s 0 0 0).prodCongr LieEquiv.refl, ⟨s, 0, 0, 0, rfl⟩, z, hz,
            Prod.ext ?_ (by simp)⟩
          ext i; fin_cases i <;> simp [hx3] <;> field_simp [hz]
        · push Not at hu0
          have hx0 : x.v 0 = 0 := (div_eq_zero_iff.mp hu0).resolve_right hz
          by_cases hu1 : x.v 1 / z ≠ 0
          · obtain ⟨s, hs⟩ := exists_exp_mul_eq_sign hu1 one_ne_zero; simp only [one_mul] at hs
            refine ⟨(⟨![0, Real.exp s * (x.v 1 / z), Real.exp s * (x.v 2 / z), 0]⟩, 1),
              (mem_diagProdOptimalSet_iff _ _).mpr
                (Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, hs⟩)⟩)),
              (diagAffAut s 0 0 0).prodCongr LieEquiv.refl, ⟨s, 0, 0, 0, rfl⟩, z, hz,
              Prod.ext ?_ (by simp)⟩
            ext i; fin_cases i <;> simp [hx0, hx3] <;> field_simp [hz]
          · push Not at hu1
            have hx1 : x.v 1 = 0 := (div_eq_zero_iff.mp hu1).resolve_right hz
            by_cases hu2 : x.v 2 / z ≠ 0
            · obtain ⟨s, hs⟩ := exists_exp_mul_eq_sign hu2 one_ne_zero; simp only [one_mul] at hs
              refine ⟨(⟨![0, 0, Real.exp s * (x.v 2 / z), 0]⟩, 1),
                (mem_diagProdOptimalSet_iff _ _).mpr
                  (Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inr hs⟩)⟩)),
                (diagAffAut s 0 0 0).prodCongr LieEquiv.refl, ⟨s, 0, 0, 0, rfl⟩, z, hz,
                Prod.ext ?_ (by simp)⟩
              ext i; fin_cases i <;> simp [hx0, hx1, hx3]; field_simp [hz]
            · push Not at hu2
              have hx2 : x.v 2 = 0 := (div_eq_zero_iff.mp hu2).resolve_right hz
              refine ⟨(0, 1), (mem_diagProdOptimalSet_iff _ _).mpr
                  (Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)⟩)),
                (diagAffAut 0 0 0 0).prodCongr LieEquiv.refl, ⟨0, 0, 0, 0, rfl⟩, z, hz,
                Prod.ext ?_ (by simp)⟩
              ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3]
  · rintro ⟨x, z⟩ hxz ⟨y, w⟩ hyw ⟨_, ⟨s, t₁, t₂, t₃, rfl⟩, c, hc, hrel⟩
    have hfst : diagAffAut s t₁ t₂ t₃ x = c • y := congrArg Prod.fst hrel
    have hsnd : z = c * w := by simpa using congrArg Prod.snd hrel
    have hv : ∀ i : Fin 4, (diagAffAut s t₁ t₂ t₃ x).v i = c * y.v i :=
      fun i ↦ by simpa using congrFun (congrArg SemidirectLie4.v hfst) i
    have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
    simp only [diagAffAut_v, Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1 hv2 hv3
    change Real.exp s * x.v 2 + t₃ * x.v 3 = c * y.v 2 at hv2
    change x.v 3 = c * y.v 3 at hv3
    rw [mem_diagProdOptimalSet_iff] at hxz hyw
    rcases hxz with ⟨hx3, hx0, hx1, hx2⟩ | ⟨hx3, hz, hxB⟩ | ⟨hx3, rfl, hxc⟩
    · rcases hyw with ⟨hy3, hy0, hy1, hy2⟩ | ⟨hy3, -⟩ | ⟨hy3, -⟩
      · have hc1 : c = 1 := by simp [hx3, hy3] at hv3; exact hv3.symm
        rw [hc1, one_mul] at hsnd; refine Prod.ext ?_ hsnd
        ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]
      all_goals exfalso; simp [hx3, hy3] at hv3
    · rcases hyw with ⟨hy3, -⟩ | ⟨hy3, hw, hyB⟩ | ⟨hy3, rfl, -⟩
      · exfalso; simp [hx3, hy3] at hv3; exact hc hv3.symm
      · have hmemG : diagAffAut s t₁ t₂ t₃ ∈ diagAutGroup := by
          rw [diagAutGroup_eq_range_diagAffAut]; exact ⟨s, t₁, t₂, t₃, rfl⟩
        exact Prod.ext (hB.2.2 x hxB y hyB ⟨_, hmemG, c, hc, hfst⟩) (hz.trans hw.symm)
      · exfalso; simp [hz] at hsnd; exact hc hsnd.symm
    · rcases hyw with ⟨hy3, -⟩ | ⟨hy3, hw, -⟩ | ⟨hy3, rfl, hyc⟩
      · exfalso; simp [hx3, hy3] at hv3; exact hc hv3.symm
      · exfalso; simp [hw] at hsnd
      · have hc1 : c = 1 := by simpa using hsnd.symm
        subst hc1; simp only [hx3, mul_zero, add_zero, one_mul] at hv0 hv1 hv2
        have hexp : 0 < Real.exp s := Real.exp_pos s
        have hexp3 : 0 < Real.exp (3 * s) := Real.exp_pos (3 * s)
        refine Prod.ext ?_ rfl; ext i
        rcases hxc with hx0 | ⟨hx0, hx1⟩ | ⟨hx0, hx1, hx2⟩
        · rcases hyc with hy0 | ⟨hy0, -⟩ | ⟨hy0, -⟩
          · obtain ⟨he1, h0eq⟩ := pos_mul_sign_eq hexp3 hx0 hy0 hv0
            have hs0 : s = 0 := by simpa using congrArg Real.log he1
            subst hs0; simp at hv1 hv2; fin_cases i <;> simp [hx3, hy3, h0eq, hv1, hv2]
          all_goals exfalso; simp [hy0] at hv0; rcases hx0 with hx0 | hx0 <;> linarith
        · rcases hyc with hy0 | ⟨hy0, hy1⟩ | ⟨hy0, hy1, -⟩
          · exfalso; simp [hx0] at hv0; rcases hy0 with hy0 | hy0 <;> linarith
          · obtain ⟨he1, h1eq⟩ := pos_mul_sign_eq hexp hx1 hy1 hv1
            have hs0 : s = 0 := by simpa using congrArg Real.log he1
            subst hs0; simp at hv2; fin_cases i <;> simp [hx0, hx3, hy0, hy3, h1eq, hv2]
          · exfalso; simp [hy1] at hv1; rcases hx1 with hx1 | hx1 <;> linarith
        · rcases hyc with hy0 | ⟨hy0, hy1⟩ | ⟨hy0, hy1, hy2⟩
          · exfalso; simp [hx0] at hv0; rcases hy0 with hy0 | hy0 <;> linarith
          · exfalso; simp [hx1] at hv1; rcases hy1 with hy1 | hy1 <;> linarith
          · have h2eq : x.v 2 = y.v 2 := by
              rcases hx2 with hx2 | hx2 | hx2 <;> rcases hy2 with hy2 | hy2 | hy2 <;>
                simp [hx2, hy2] at hv2 ⊢ <;> nlinarith [hexp]
            fin_cases i <;> simp [hx0, hx1, hx3, hy0, hy1, hy3, h2eq]

/-! ### 3. Inner automorphisms and 1D optimal system on `TauCeti.heisenberg ℝ × ℝ` -/

/-- General inner automorphism `H(a, b)` of `TauCeti.heisenberg ℝ × ℝ`:
`X ↦ X + a • Z`, `Y ↦ Y + b • Z`, fixing `Z` and the central `ℝ` factor. -/
def heisProdInnAut (a b : ℝ) : (TauCeti.heisenberg ℝ × ℝ) ≃ₗ⁅ℝ⁆ (TauCeti.heisenberg ℝ × ℝ) where
  toFun p := (p.1 + (a * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 +
      b * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2) • TauCeti.heisenbergZ ℝ, p.2)
  invFun p := (p.1 - (a * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 +
      b * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2) • TauCeti.heisenbergZ ℝ, p.2)
  left_inv p := Prod.ext (by simp [TauCeti.coe_heisenbergZ]) rfl
  right_inv p := Prod.ext (by simp [TauCeti.coe_heisenbergZ]) rfl
  map_add' p q := Prod.ext (by simp [mul_add, add_smul]; abel) rfl
  map_smul' r p := Prod.ext (by simp [smul_add]; module) rfl
  map_lie' {p q} := Prod.ext (by
    simp [add_lie, lie_add, smul_lie, lie_smul,
      TauCeti.lie_eq_smul_heisenbergZ, TauCeti.coe_heisenbergZ]) rfl

@[simp] theorem heisProdInnAut_apply (a b : ℝ) (p : TauCeti.heisenberg ℝ × ℝ) :
    heisProdInnAut a b p =
      (p.1 + (a * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 +
        b * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2) • TauCeti.heisenbergZ ℝ, p.2) := by rfl

/-- `heisProdInnAut 0 0` is the identity equivalence. -/
theorem heisProdInnAut_zero : heisProdInnAut 0 0 = LieEquiv.refl :=
  LieEquiv.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) rfl

/-- Inverse law for `heisProdInnAut`. -/
theorem heisProdInnAut_symm (a b : ℝ) :
    (heisProdInnAut a b).symm = heisProdInnAut (-a) (-b) := by
  refine LieEquiv.ext fun ⟨A, z⟩ ↦ Prod.ext ?_ rfl
  change A - _ = _
  simp [sub_eq_add_neg]; module

/-- Composition law for `heisProdInnAut`. -/
theorem heisProdInnAut_trans (a b a' b' : ℝ) :
    (heisProdInnAut a b).trans (heisProdInnAut a' b') = heisProdInnAut (a + a') (b + b') := by
  refine LieEquiv.ext fun ⟨A, z⟩ ↦ Prod.ext ?_ rfl
  simp [TauCeti.coe_heisenbergZ]; module

/-- Inner automorphism group of `TauCeti.heisenberg ℝ × ℝ`. -/
def heisProdAutGroup : Set ((TauCeti.heisenberg ℝ × ℝ) ≃ₗ⁅ℝ⁆ (TauCeti.heisenberg ℝ × ℝ)) :=
  {g | ∃ a b : ℝ, g = heisProdInnAut a b}

theorem heisProdAutGroup_def :
    heisProdAutGroup = {g | ∃ a b : ℝ, g = heisProdInnAut a b} := by rfl

@[simp]
theorem mem_heisProdAutGroup_iff (g : (TauCeti.heisenberg ℝ × ℝ) ≃ₗ⁅ℝ⁆ (TauCeti.heisenberg ℝ × ℝ)) :
    g ∈ heisProdAutGroup ↔ ∃ a b : ℝ, g = heisProdInnAut a b := by rfl

/-- `heisProdAutGroup` is an `IsAutSubgroup`. -/
theorem isAutSubgroup_heisProdAutGroup : LieSubalgebra.IsAutSubgroup heisProdAutGroup :=
  ⟨⟨0, 0, heisProdInnAut_zero.symm⟩,
   fun _ ⟨a, b, h⟩ ↦ ⟨-a, -b, by rw [h, heisProdInnAut_symm]⟩,
   fun _ ⟨a, b, h₁⟩ _ ⟨a', b', h₂⟩ ↦ ⟨a + a', b + b', by rw [h₁, h₂, heisProdInnAut_trans]⟩⟩

/-- Exact 4-stratum 1D optimal system on `TauCeti.heisenberg ℝ × ℝ`. -/
def heisProdOptimalSet : Set (TauCeti.heisenberg ℝ × ℝ) :=
  Set.range (fun p : ℝ × ℝ ↦ (TauCeti.heisenbergX ℝ + p.2 • TauCeti.heisenbergY ℝ, p.1)) ∪
  Set.range (fun α : ℝ ↦ (TauCeti.heisenbergY ℝ, α)) ∪
  Set.range (fun α : ℝ ↦ (α • TauCeti.heisenbergZ ℝ, 1)) ∪
  {(TauCeti.heisenbergZ ℝ, 0)}

theorem heisProdOptimalSet_def :
    heisProdOptimalSet =
      Set.range (fun p : ℝ × ℝ ↦ (TauCeti.heisenbergX ℝ + p.2 • TauCeti.heisenbergY ℝ, p.1)) ∪
      Set.range (fun α : ℝ ↦ (TauCeti.heisenbergY ℝ, α)) ∪
      Set.range (fun α : ℝ ↦ (α • TauCeti.heisenbergZ ℝ, 1)) ∪
      {(TauCeti.heisenbergZ ℝ, 0)} := by rfl

private lemma heis_mat_add (A B : TauCeti.heisenberg ℝ) (i j : Fin 3) :
    ((A + B : TauCeti.heisenberg ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j =
      (A : Matrix (Fin 3) (Fin 3) ℝ) i j + (B : Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

private lemma heis_mat_smul (r : ℝ) (A : TauCeti.heisenberg ℝ) (i j : Fin 3) :
    ((r • A : TauCeti.heisenberg ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j =
      r * (A : Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

private lemma heisX_01 : ((TauCeti.heisenbergX ℝ : Matrix (Fin 3) (Fin 3) ℝ) 0 1) = 1 := by
  simp [TauCeti.coe_heisenbergX]
private lemma heisX_12 : ((TauCeti.heisenbergX ℝ : Matrix (Fin 3) (Fin 3) ℝ) 1 2) = 0 := by
  simp [TauCeti.coe_heisenbergX]
private lemma heisX_02 : ((TauCeti.heisenbergX ℝ : Matrix (Fin 3) (Fin 3) ℝ) 0 2) = 0 := by
  simp [TauCeti.coe_heisenbergX]
private lemma heisY_01 : ((TauCeti.heisenbergY ℝ : Matrix (Fin 3) (Fin 3) ℝ) 0 1) = 0 := by
  simp [TauCeti.coe_heisenbergY]
private lemma heisY_12 : ((TauCeti.heisenbergY ℝ : Matrix (Fin 3) (Fin 3) ℝ) 1 2) = 1 := by
  simp [TauCeti.coe_heisenbergY]
private lemma heisY_02 : ((TauCeti.heisenbergY ℝ : Matrix (Fin 3) (Fin 3) ℝ) 0 2) = 0 := by
  simp [TauCeti.coe_heisenbergY]
private lemma heisZ_01 : ((TauCeti.heisenbergZ ℝ : Matrix (Fin 3) (Fin 3) ℝ) 0 1) = 0 := by
  simp [TauCeti.coe_heisenbergZ]
private lemma heisZ_12 : ((TauCeti.heisenbergZ ℝ : Matrix (Fin 3) (Fin 3) ℝ) 1 2) = 0 := by
  simp [TauCeti.coe_heisenbergZ]
private lemma heisZ_02 : ((TauCeti.heisenbergZ ℝ : Matrix (Fin 3) (Fin 3) ℝ) 0 2) = 1 := by
  simp [TauCeti.coe_heisenbergZ]

/-- `heisProdOptimalSet` is an exact Ovsiannikov optimal one-dimensional system on
`TauCeti.heisenberg ℝ × ℝ`. -/
theorem isOptimalOneDimSystem_heisProd :
    LieAlgebra.IsOptimalOneDimSystem heisProdAutGroup heisProdOptimalSet := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw h0
    rcases hw with ((⟨p, rfl⟩ | ⟨α, rfl⟩) | ⟨α, rfl⟩) | rfl
    · have hm := congrFun (congrFun (congrArg (fun q : TauCeti.heisenberg ℝ × ℝ ↦
        (q.1 : Matrix (Fin 3) (Fin 3) ℝ)) h0) 0) 1
      simp [heis_mat_add, heis_mat_smul, heisX_01, heisY_01] at hm
    · have hm := congrFun (congrFun (congrArg (fun q : TauCeti.heisenberg ℝ × ℝ ↦
        (q.1 : Matrix (Fin 3) (Fin 3) ℝ)) h0) 1) 2
      simp [heisY_12] at hm
    · exact one_ne_zero (congrArg Prod.snd h0)
    · have hm := congrFun (congrFun (congrArg (fun q : TauCeti.heisenberg ℝ × ℝ ↦
        (q.1 : Matrix (Fin 3) (Fin 3) ℝ)) h0) 0) 2
      simp [heisZ_02] at hm
  · rintro ⟨A, z⟩ hAz
    set x := (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1
    set y := (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2
    set w := (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2
    have hA : A = x • TauCeti.heisenbergX ℝ + y • TauCeti.heisenbergY ℝ +
        w • TauCeti.heisenbergZ ℝ :=
      TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A
    by_cases hx : x ≠ 0
    · refine ⟨(TauCeti.heisenbergX ℝ + (y / x) • TauCeti.heisenbergY ℝ, z / x),
        Or.inl (Or.inl (Or.inl ⟨(z / x, y / x), rfl⟩)),
        heisProdInnAut (-w / x) 0, ⟨-w / x, 0, rfl⟩, x, hx,
        Prod.ext ?_ (by simp [mul_div_cancel₀ _ hx])⟩
      simp only [heisProdInnAut_apply, Prod.smul_fst]
      change A + (-w / x * x + 0 * y) • TauCeti.heisenbergZ ℝ =
        x • (TauCeti.heisenbergX ℝ + (y / x) • TauCeti.heisenbergY ℝ)
      rw [hA, div_mul_cancel₀ _ hx, zero_mul, add_zero, smul_add, smul_smul,
        mul_div_cancel₀ _ hx]
      module
    · push Not at hx
      by_cases hy : y ≠ 0
      · refine ⟨(TauCeti.heisenbergY ℝ, z / y), Or.inl (Or.inl (Or.inr ⟨z / y, rfl⟩)),
          heisProdInnAut 0 (-w / y), ⟨0, -w / y, rfl⟩, y, hy,
          Prod.ext ?_ (by simp [mul_div_cancel₀ _ hy])⟩
        simp only [heisProdInnAut_apply, Prod.smul_fst]
        change A + (0 * x + -w / y * y) • TauCeti.heisenbergZ ℝ = y • TauCeti.heisenbergY ℝ
        rw [hA, hx, zero_smul, zero_add, zero_mul, zero_add, div_mul_cancel₀ _ hy]; module
      · push Not at hy
        by_cases hz : z ≠ 0
        · refine ⟨((w / z) • TauCeti.heisenbergZ ℝ, 1), Or.inl (Or.inr ⟨w / z, rfl⟩),
            heisProdInnAut 0 0, ⟨0, 0, rfl⟩, z, hz, Prod.ext ?_ (by simp)⟩
          simp only [heisProdInnAut_apply, Prod.smul_fst]
          change A + (0 * x + 0 * y) • TauCeti.heisenbergZ ℝ =
            z • ((w / z) • TauCeti.heisenbergZ ℝ)
          rw [hA, hx, hy]; simp [smul_smul, mul_div_cancel₀ _ hz]
        · push Not at hz
          have hw : w ≠ 0 := fun hw0 ↦ hAz (Prod.ext (by rw [hA, hx, hy, hw0]; simp) hz)
          refine ⟨(TauCeti.heisenbergZ ℝ, 0), Or.inr rfl, heisProdInnAut 0 0, ⟨0, 0, rfl⟩,
            w, hw, Prod.ext ?_ (by simp [hz])⟩
          simp only [heisProdInnAut_apply, Prod.smul_fst]
          change A + (0 * x + 0 * y) • TauCeti.heisenbergZ ℝ = w • TauCeti.heisenbergZ ℝ
          rw [hA, hx, hy]; simp
  · intro u hu v hv ⟨_, ⟨a, b, rfl⟩, c, hc, hrel⟩
    have h01 := congrFun (congrFun (congrArg
      (fun q : TauCeti.heisenberg ℝ × ℝ ↦ (q.1 : Matrix (Fin 3) (Fin 3) ℝ)) hrel) 0) 1
    have h12 := congrFun (congrFun (congrArg
      (fun q : TauCeti.heisenberg ℝ × ℝ ↦ (q.1 : Matrix (Fin 3) (Fin 3) ℝ)) hrel) 1) 2
    have h02 := congrFun (congrFun (congrArg
      (fun q : TauCeti.heisenberg ℝ × ℝ ↦ (q.1 : Matrix (Fin 3) (Fin 3) ℝ)) hrel) 0) 2
    have hsnd := congrArg Prod.snd hrel
    rcases hu with ((⟨⟨α₁, β₁⟩, rfl⟩ | ⟨α₁, rfl⟩) | ⟨α₁, rfl⟩) | rfl <;>
    rcases hv with ((⟨⟨α₂, β₂⟩, rfl⟩ | ⟨α₂, rfl⟩) | ⟨α₂, rfl⟩) | rfl
    · simp only [heisProdInnAut_apply, Prod.smul_fst, Prod.smul_snd, heis_mat_add, heis_mat_smul,
        heisX_01, heisX_12, heisY_01, heisY_12, heisZ_01, heisZ_12, mul_zero, mul_one, add_zero,
        zero_add] at h01 h12 hsnd
      obtain rfl := h01.symm; simp only [one_mul] at h12 hsnd; simp [h12, hsnd]
    · exfalso; simp [heis_mat_add, heis_mat_smul, heisX_01, heisY_01, heisZ_01] at h01
    · exfalso; simp [heis_mat_add, heis_mat_smul, heisX_01, heisY_01, heisZ_01] at h01
    · exfalso; simp [heis_mat_add, heis_mat_smul, heisX_01, heisY_01, heisZ_01] at h01
    · exfalso; simp [heis_mat_add, heis_mat_smul, heisX_01, heisY_01, heisZ_01] at h01
      exact hc h01.symm
    · simp [heis_mat_add, heis_mat_smul, heisY_12, heisZ_12] at h12 hsnd
      obtain rfl := h12.symm; simp [hsnd]
    · exfalso; simp [heis_mat_add, heis_mat_smul, heisY_12, heisZ_12] at h12
    · exfalso; simp [heis_mat_add, heis_mat_smul, heisY_12, heisZ_12] at h12
    · exfalso; simp [heis_mat_add, heis_mat_smul, heisX_01, heisY_01, heisZ_01] at h01
      exact hc h01.symm
    · exfalso; simp [heis_mat_smul, heisY_12, heisZ_12] at h12
      exact hc h12.symm
    · simp [heis_mat_smul, heisZ_01, heisZ_12, heisZ_02] at h02 hsnd
      obtain rfl := hsnd.symm; simp [h02]
    · exfalso; simp at hsnd
    · exfalso; simp [heis_mat_add, heis_mat_smul, heisX_01, heisY_01, heisZ_01] at h01
      exact hc h01.symm
    · exfalso; simp [heis_mat_smul, heisY_12, heisZ_12] at h12
      exact hc h12.symm
    · exfalso; simp at hsnd; exact hc hsnd.symm
    · rfl

end Papers.arxiv_2107_01647
