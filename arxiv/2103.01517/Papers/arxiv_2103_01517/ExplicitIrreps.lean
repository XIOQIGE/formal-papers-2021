module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilchand Mahto, Jagmohan Tanti, "Invariant
   bilinear forms under the rigid motions of a regular polygon", arXiv:2103.01517 (v1),
   https://arxiv.org/abs/2103.01517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2103_01517.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Explicit Real-Orthogonal Irreducible Representations of `DihedralGroup m`

This module constructs the explicit family of real-orthogonal complex irreducible matrix
representations of the dihedral group `DihedralGroup m` (`m ≥ 1`), corresponding to Tables 1 and 2
of `arXiv:2103.01517v1`.

## Main declarations

- `IrrepIdx`, `irrepIdxEquivSum`, `card_irrepIdx`, `card_irrepIdx_eq_two_mul_center_add`:
  finite index type for the `2|Z(D_m)| + ⌊(m - 1) / 2⌋` explicit irreducible representations.
- `irrepDeg`, `sum_irrepDeg_sq`: degree (`1` or `2`) of each explicit representation and the
  sum-of-squares identity `∑ i, irrepDeg i ^ 2 = 2 * m`.
- `degOneSign`, `rotMat`, `reflMat`, `degTwoAngle`, `degTwoMat`, `irrepMat`: explicit orthogonal
  matrices for all degree-1 and degree-2 irreducible representations.
- `irrepRep`, `irrepMat_transpose_mul_self`, `irrepMat_mul_transpose_self`: the bundled
  `Representation ℂ (DihedralGroup m) (Fin (irrepDeg i) → ℂ)` and its orthogonality identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.01517v1`), Section 2,
Subsections 2.1–2.4 and Tables 1–2 (`main.tex:209-340`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2103_01517

open Matrix

/-- Index type for the explicit irreducible complex representations of `DihedralGroup m` (`m ≥ 1`):
- `degOne i` indexes the `2` (for odd `m`) or `4` (for even `m`) degree-1 representations;
- `degTwo t` indexes the `⌊(m - 1) / 2⌋` degree-2 representations. -/
inductive IrrepIdx (m : ℕ) : Type
  | degOne (i : Fin (if Even m then 4 else 2))
  | degTwo (t : Fin ((m - 1) / 2))
  deriving DecidableEq

/-- Equivalence between `IrrepIdx m` and a disjoint sum of `Fin` types. -/
def irrepIdxEquivSum (m : ℕ) :
    IrrepIdx m ≃ Fin (if Even m then 4 else 2) ⊕ Fin ((m - 1) / 2) where
  toFun
    | .degOne i => Sum.inl i
    | .degTwo t => Sum.inr t
  invFun
    | Sum.inl i => .degOne i
    | Sum.inr t => .degTwo t
  left_inv
    | .degOne _ => rfl
    | .degTwo _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

/-- Finite enumeration of `IrrepIdx m` transported from `irrepIdxEquivSum m`. -/
instance instFintypeIrrepIdx (m : ℕ) : Fintype (IrrepIdx m) :=
  Fintype.ofEquiv _ (irrepIdxEquivSum m).symm

/-- Number of explicit irreducible representations of `DihedralGroup m`. -/
theorem card_irrepIdx (m : ℕ) :
    Fintype.card (IrrepIdx m) = (if Even m then 4 else 2) + (m - 1) / 2 := by
  rw [Fintype.card_congr (irrepIdxEquivSum m), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

/-- For `m ≥ 3`, the number of explicit irreducible representations is
`2 * |Z(DihedralGroup m)| + (m - 1) / 2`. -/
theorem card_irrepIdx_eq_two_mul_center_add {m : ℕ} (hm : 3 ≤ m) :
    Fintype.card (IrrepIdx m) =
      2 * Nat.card (Subgroup.center (DihedralGroup m)) + (m - 1) / 2 := by
  rw [card_irrepIdx, card_center_dihedral hm]
  split_ifs <;> omega

/-- Degree (`1` or `2`) of the explicit irreducible representation indexed by `i : IrrepIdx m`. -/
@[expose] def irrepDeg {m : ℕ} : IrrepIdx m → ℕ
  | .degOne _ => 1
  | .degTwo _ => 2

@[simp]
theorem irrepDeg_degOne {m : ℕ} (i : Fin (if Even m then 4 else 2)) :
    irrepDeg (.degOne i : IrrepIdx m) = 1 :=
  rfl

@[simp]
theorem irrepDeg_degTwo {m : ℕ} (t : Fin ((m - 1) / 2)) :
    irrepDeg (.degTwo t : IrrepIdx m) = 2 :=
  rfl

/-- Sum of squares of the degrees of all explicit irreducible representations of `DihedralGroup m`
equals `2 * m` for `m ≥ 1`. -/
theorem sum_irrepDeg_sq {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : IrrepIdx m, irrepDeg i ^ 2 = 2 * m := by
  rw [← Equiv.sum_comp (irrepIdxEquivSum m).symm]
  rw [Fintype.sum_sum_type]
  simp only [irrepIdxEquivSum, Equiv.coe_fn_symm_mk, irrepDeg_degOne, irrepDeg_degTwo,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  by_cases h : Even m
  · obtain ⟨k, rfl⟩ := h
    simp only [Even.add_self, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    have hodd : Odd m := Nat.not_even_iff_odd.mp h
    obtain ⟨k, rfl⟩ := hodd
    omega

/-- Sign value `±1` in `ℂ` of the degree-1 irreducible representation `i` on `g : DihedralGroup m`,
matching Table 1 (`m` odd) and Table 2 (`m` even). -/
noncomputable def degOneSign {m : ℕ} (i : Fin (if Even m then 4 else 2))
    (g : DihedralGroup m) : ℂ :=
  match i.val, g with
  | 0, _ => 1
  | 1, .r _ => 1
  | 1, .sr _ => -1
  | 2, .r s => (-1 : ℂ) ^ s.val
  | 2, .sr s => -((-1 : ℂ) ^ s.val)
  | 3, .r s => (-1 : ℂ) ^ s.val
  | 3, .sr s => (-1 : ℂ) ^ s.val
  | _, _ => 1

private theorem neg_one_pow_eq_mod_two (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  have h := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [h]
  rw [pow_add, pow_mul]
  norm_num

private theorem neg_one_pow_zmod_val_add {m : ℕ} (hm : 1 ≤ m) (heven : Even m) (a b : ZMod m) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have h2dvd : 2 ∣ m := even_iff_two_dvd.mp heven
  have : NeZero m := ⟨by omega⟩
  have hval : (a + b).val = (a.val + b.val) % m := ZMod.val_add a b
  rw [hval, ← pow_add]
  have hmod : (a.val + b.val) % m % 2 = (a.val + b.val) % 2 := Nat.mod_mod_of_dvd _ h2dvd
  rw [neg_one_pow_eq_mod_two ((a.val + b.val) % m), neg_one_pow_eq_mod_two (a.val + b.val), hmod]

private theorem neg_one_pow_zmod_val_sub {m : ℕ} (hm : 1 ≤ m) (heven : Even m) (a b : ZMod m) :
    (-1 : ℂ) ^ (a - b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have h := neg_one_pow_zmod_val_add hm heven (a - b) b
  rw [sub_add_cancel] at h
  have hsq : (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ b.val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : ℂ) ^ (a - b).val
      = (-1 : ℂ) ^ (a - b).val * ((-1 : ℂ) ^ b.val * (-1 : ℂ) ^ b.val) := by rw [hsq, mul_one]
    _ = ((-1 : ℂ) ^ (a - b).val * (-1 : ℂ) ^ b.val) * (-1 : ℂ) ^ b.val := by ring
    _ = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by rw [← h]

/-- `degOneSign` is multiplicative on `DihedralGroup m` for `m ≥ 1`. -/
theorem degOneSign_mul {m : ℕ} (hm : 1 ≤ m) (i : Fin (if Even m then 4 else 2))
    (g h : DihedralGroup m) :
    degOneSign i (g * h) = degOneSign i g * degOneSign i h := by
  have hi_even : i.val = 2 ∨ i.val = 3 → Even m := by
    intro h23
    by_contra hne
    have hlt := i.isLt
    simp [hne] at hlt
    omega
  have hi_lt : i.val < 4 := by
    have hlt := i.isLt
    split_ifs at hlt <;> omega
  rcases g with s₁ | s₁ <;> rcases h with s₂ | s₂
  · simp only [DihedralGroup.r_mul_r]
    match hv : i.val with
    | 0 => simp [degOneSign, hv]
    | 1 => simp [degOneSign, hv]
    | 2 =>
      have heven := hi_even (Or.inl hv)
      simp only [degOneSign, hv]
      exact neg_one_pow_zmod_val_add hm heven s₁ s₂
    | 3 =>
      have heven := hi_even (Or.inr hv)
      simp only [degOneSign, hv]
      exact neg_one_pow_zmod_val_add hm heven s₁ s₂
    | n + 4 => omega
  · simp only [DihedralGroup.r_mul_sr]
    match hv : i.val with
    | 0 => simp [degOneSign, hv]
    | 1 => simp [degOneSign, hv]
    | 2 =>
      have heven := hi_even (Or.inl hv)
      simp only [degOneSign, hv]
      rw [neg_one_pow_zmod_val_sub hm heven s₂ s₁]
      ring
    | 3 =>
      have heven := hi_even (Or.inr hv)
      simp only [degOneSign, hv]
      rw [neg_one_pow_zmod_val_sub hm heven s₂ s₁]
      ring
    | n + 4 => omega
  · simp only [DihedralGroup.sr_mul_r]
    match hv : i.val with
    | 0 => simp [degOneSign, hv]
    | 1 => simp [degOneSign, hv]
    | 2 =>
      have heven := hi_even (Or.inl hv)
      simp only [degOneSign, hv]
      rw [neg_one_pow_zmod_val_add hm heven s₁ s₂]
      ring
    | 3 =>
      have heven := hi_even (Or.inr hv)
      simp only [degOneSign, hv]
      exact neg_one_pow_zmod_val_add hm heven s₁ s₂
    | n + 4 => omega
  · simp only [DihedralGroup.sr_mul_sr]
    match hv : i.val with
    | 0 => simp [degOneSign, hv]
    | 1 => simp [degOneSign, hv]
    | 2 =>
      have heven := hi_even (Or.inl hv)
      simp only [degOneSign, hv]
      rw [neg_one_pow_zmod_val_sub hm heven s₂ s₁]
      ring
    | 3 =>
      have heven := hi_even (Or.inr hv)
      simp only [degOneSign, hv]
      rw [neg_one_pow_zmod_val_sub hm heven s₂ s₁]
      ring
    | n + 4 => omega

@[simp]
theorem degOneSign_one {m : ℕ} (i : Fin (if Even m then 4 else 2)) :
    degOneSign i 1 = 1 := by
  rw [DihedralGroup.one_def]
  have hi_lt : i.val < 4 := by
    have hlt := i.isLt
    split_ifs at hlt <;> omega
  unfold degOneSign
  match hv : i.val with
  | 0 => rfl
  | 1 => rfl
  | 2 => simp only [ZMod.val_zero, pow_zero]
  | 3 => simp only [ZMod.val_zero, pow_zero]
  | n + 4 => omega

theorem degOneSign_sq {m : ℕ} (i : Fin (if Even m then 4 else 2)) (g : DihedralGroup m) :
    degOneSign i g * degOneSign i g = 1 := by
  have hsq : ∀ k : ℕ, (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := fun k ↦ by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rcases g with s | s
  · match hv : i.val with
    | 0 => simp [degOneSign, hv]
    | 1 => simp [degOneSign, hv]
    | 2 => simp [degOneSign, hv, hsq]
    | 3 => simp [degOneSign, hv, hsq]
    | n + 4 => simp [degOneSign, hv]
  · match hv : i.val with
    | 0 => simp [degOneSign, hv]
    | 1 => simp [degOneSign, hv]
    | 2 =>
      simp only [degOneSign, hv]
      calc -((-1 : ℂ) ^ s.val) * -((-1 : ℂ) ^ s.val)
          = (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ s.val := by ring
        _ = 1 := hsq s.val
    | 3 => simp [degOneSign, hv, hsq]
    | n + 4 => simp [degOneSign, hv]

/-- Explicit value of `degOneSign` on rotations `r s`. -/
theorem degOneSign_r {m : ℕ} (i : Fin (if Even m then 4 else 2)) (s : ZMod m) :
    degOneSign i (.r s) =
      if i.val = 0 ∨ i.val = 1 then 1 else (-1 : ℂ) ^ s.val := by
  have hi_lt : i.val < 4 := by
    have hlt := i.isLt
    split_ifs at hlt <;> omega
  unfold degOneSign
  match hv : i.val with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | n + 4 => omega

/-- Explicit value of `degOneSign` on reflections `sr s`. -/
theorem degOneSign_sr {m : ℕ} (i : Fin (if Even m then 4 else 2)) (s : ZMod m) :
    degOneSign i (.sr s) =
      match i.val with
      | 0 => 1
      | 1 => -1
      | 2 => -((-1 : ℂ) ^ s.val)
      | 3 => (-1 : ℂ) ^ s.val
      | _ => 1 := by
  unfold degOneSign
  match hv : i.val with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => rfl

/-- Complex `2 × 2` counter-clockwise rotation matrix by angle `θ : ℝ`. -/
noncomputable def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (Real.cos θ : ℂ)
    | 0, 1 => -(Real.sin θ : ℂ)
    | 1, 0 => (Real.sin θ : ℂ)
    | 1, 1 => (Real.cos θ : ℂ)

/-- Complex `2 × 2` reflection matrix across the `x`-axis (`diag(1, -1)`). -/
noncomputable def reflMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

@[simp]
theorem rotMat_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

@[simp]
theorem rotMat_apply_zero_zero (θ : ℝ) : rotMat θ 0 0 = (Real.cos θ : ℂ) := by
  rfl

@[simp]
theorem rotMat_apply_zero_one (θ : ℝ) : rotMat θ 0 1 = -(Real.sin θ : ℂ) := by
  rfl

@[simp]
theorem rotMat_apply_one_zero (θ : ℝ) : rotMat θ 1 0 = (Real.sin θ : ℂ) := by
  rfl

@[simp]
theorem rotMat_apply_one_one (θ : ℝ) : rotMat θ 1 1 = (Real.cos θ : ℂ) := by
  rfl

@[simp]
theorem reflMat_apply_zero_zero : reflMat 0 0 = 1 := by rfl

@[simp]
theorem reflMat_apply_zero_one : reflMat 0 1 = 0 := by rfl

@[simp]
theorem reflMat_apply_one_zero : reflMat 1 0 = 0 := by rfl

@[simp]
theorem reflMat_apply_one_one : reflMat 1 1 = -1 := by rfl

theorem rotMat_add (θ φ : ℝ) : rotMat (θ + φ) = rotMat θ * rotMat φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] <;>
    ring

theorem rotMat_transpose (θ : ℝ) : (rotMat θ)ᵀ = rotMat (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, Real.cos_neg, Real.sin_neg]

theorem rotMat_transpose_mul_self (θ : ℝ) : (rotMat θ)ᵀ * rotMat θ = 1 := by
  rw [rotMat_transpose, ← rotMat_add, neg_add_cancel, rotMat_zero]

theorem reflMat_mul_reflMat : reflMat * reflMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem reflMat_transpose : reflMatᵀ = reflMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflMat]

theorem reflMat_mul_rotMat (θ : ℝ) : reflMat * rotMat θ = rotMat (-θ) * reflMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflMat, rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]

theorem rotMat_periodic_two_pi (θ : ℝ) (k : ℤ) : rotMat (θ + k * (2 * Real.pi)) = rotMat θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Rotation angle `θ_t = 2π (t + 1) / m` for the `(t + 1)`-th degree-2 irreducible
representation of `DihedralGroup m`. -/
noncomputable def degTwoAngle (m : ℕ) (t : Fin ((m - 1) / 2)) : ℝ :=
  2 * Real.pi * ((t.val + 1 : ℕ) : ℝ) / (m : ℝ)

theorem degTwoAngle_def (m : ℕ) (t : Fin ((m - 1) / 2)) :
    degTwoAngle m t = 2 * Real.pi * ((t.val + 1 : ℕ) : ℝ) / (m : ℝ) := by
  rfl

/-- Explicit `2 × 2` orthogonal matrix for the `(t + 1)`-th degree-2 irreducible representation of
`DihedralGroup m`: `r s ↦ R(s θ)` and `sr s ↦ R(-s θ) * diag(1, -1)` (so `a^s b = sr (-s)` maps
to `R(s θ) * diag(1, -1)`). -/
noncomputable def degTwoMat {m : ℕ} (t : Fin ((m - 1) / 2)) (g : DihedralGroup m) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  match g with
  | .r s => rotMat ((s.val : ℝ) * degTwoAngle m t)
  | .sr s => rotMat (-((s.val : ℝ) * degTwoAngle m t)) * reflMat

@[simp]
theorem degTwoMat_r {m : ℕ} (t : Fin ((m - 1) / 2)) (s : ZMod m) :
    degTwoMat t (.r s) = rotMat ((s.val : ℝ) * degTwoAngle m t) := by
  rfl

@[simp]
theorem degTwoMat_sr {m : ℕ} (t : Fin ((m - 1) / 2)) (s : ZMod m) :
    degTwoMat t (.sr s) = rotMat (-((s.val : ℝ) * degTwoAngle m t)) * reflMat := by
  rfl

private theorem rotMat_zmod_natCast {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) (n : ℕ) :
    rotMat ((((n : ZMod m).val : ℝ)) * degTwoAngle m t) = rotMat ((n : ℝ) * degTwoAngle m t) := by
  have : NeZero m := ⟨by omega⟩
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : (n : ZMod m).val = n % m := ZMod.val_natCast (n := m) n
  let q : ℕ := n / m
  let r : ℕ := n % m
  have hnat : n = r + q * m := by
    dsimp only [q, r]
    rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  have hdiv : (n : ℝ) = (r : ℝ) + (q : ℝ) * (m : ℝ) := by
    exact_mod_cast hnat
  rw [hval]
  have hangle : (n : ℝ) * degTwoAngle m t =
      (r : ℝ) * degTwoAngle m t +
        (((q * (t.val + 1) : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv, degTwoAngle]
    push_cast
    field_simp [hmR]
  rw [hangle, rotMat_periodic_two_pi]

private theorem rotMat_zmod_add {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) (a b : ZMod m) :
    rotMat (((a + b).val : ℝ) * degTwoAngle m t) =
      rotMat ((a.val : ℝ) * degTwoAngle m t) * rotMat ((b.val : ℝ) * degTwoAngle m t) := by
  have : NeZero m := ⟨by omega⟩
  have hcast : a + b = ((a.val + b.val : ℕ) : ZMod m) := by
    simp [Nat.cast_add]
  rw [hcast, rotMat_zmod_natCast hm t (a.val + b.val), Nat.cast_add, add_mul, rotMat_add]

private theorem rotMat_zmod_sub {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) (a b : ZMod m) :
    rotMat (((a - b).val : ℝ) * degTwoAngle m t) =
      rotMat ((a.val : ℝ) * degTwoAngle m t) * rotMat (-((b.val : ℝ) * degTwoAngle m t)) := by
  have h := rotMat_zmod_add hm t (a - b) b
  rw [sub_add_cancel] at h
  calc rotMat (((a - b).val : ℝ) * degTwoAngle m t)
      = rotMat (((a - b).val : ℝ) * degTwoAngle m t) *
          (rotMat ((b.val : ℝ) * degTwoAngle m t) *
            rotMat (-((b.val : ℝ) * degTwoAngle m t))) := by
        rw [← rotMat_add, add_neg_cancel, rotMat_zero, Matrix.mul_one]
    _ = (rotMat (((a - b).val : ℝ) * degTwoAngle m t) *
          rotMat ((b.val : ℝ) * degTwoAngle m t)) *
          rotMat (-((b.val : ℝ) * degTwoAngle m t)) := by
        rw [Matrix.mul_assoc]
    _ = rotMat ((a.val : ℝ) * degTwoAngle m t) *
          rotMat (-((b.val : ℝ) * degTwoAngle m t)) := by
        rw [← h]

/-- `degTwoMat` is multiplicative on `DihedralGroup m`. -/
theorem degTwoMat_mul {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2))
    (g h : DihedralGroup m) :
    degTwoMat t (g * h) = degTwoMat t g * degTwoMat t h := by
  rcases g with s₁ | s₁ <;> rcases h with s₂ | s₂
  · simp only [DihedralGroup.r_mul_r, degTwoMat]
    exact rotMat_zmod_add hm t s₁ s₂
  · simp only [DihedralGroup.r_mul_sr, degTwoMat]
    have hsub := rotMat_zmod_sub hm t s₂ s₁
    have hinv : rotMat (-(((s₂ - s₁).val : ℝ) * degTwoAngle m t)) =
        rotMat ((s₁.val : ℝ) * degTwoAngle m t) *
          rotMat (-((s₂.val : ℝ) * degTwoAngle m t)) := by
      rw [← rotMat_transpose, hsub, Matrix.transpose_mul, rotMat_transpose, rotMat_transpose,
        neg_neg]
    rw [hinv, Matrix.mul_assoc]
  · simp only [DihedralGroup.sr_mul_r, degTwoMat]
    have hadd := rotMat_zmod_add hm t s₁ s₂
    have hinv : rotMat (-(((s₁ + s₂).val : ℝ) * degTwoAngle m t)) =
        rotMat (-((s₁.val : ℝ) * degTwoAngle m t)) *
          rotMat (-((s₂.val : ℝ) * degTwoAngle m t)) := by
      rw [← rotMat_transpose, hadd, Matrix.transpose_mul, rotMat_transpose, rotMat_transpose,
        ← rotMat_add, ← rotMat_add, add_comm]
    rw [hinv, Matrix.mul_assoc, ← reflMat_mul_rotMat, ← Matrix.mul_assoc]
  · simp only [DihedralGroup.sr_mul_sr, degTwoMat]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc reflMat, reflMat_mul_rotMat, neg_neg,
      Matrix.mul_assoc, reflMat_mul_reflMat, Matrix.mul_one, ← rotMat_add, add_comm, rotMat_add]
    exact rotMat_zmod_sub hm t s₂ s₁

@[simp]
theorem degTwoMat_one {m : ℕ} (t : Fin ((m - 1) / 2)) :
    degTwoMat t 1 = 1 := by
  change rotMat (((0 : ZMod m).val : ℝ) * degTwoAngle m t) = 1
  simp

/-- Every matrix `degTwoMat t g` is orthogonal (`Mᵀ * M = 1`). -/
theorem degTwoMat_transpose_mul_self {m : ℕ} (t : Fin ((m - 1) / 2)) (g : DihedralGroup m) :
    (degTwoMat t g)ᵀ * degTwoMat t g = 1 := by
  rcases g with s | s
  · exact rotMat_transpose_mul_self _
  · simp only [degTwoMat, Matrix.transpose_mul, reflMat_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rotMat _)ᵀ, rotMat_transpose_mul_self,
      Matrix.one_mul, reflMat_mul_reflMat]

/-- Explicit matrix of the irreducible representation `i : IrrepIdx m` at `g : DihedralGroup m`. -/
noncomputable def irrepMat {m : ℕ} (i : IrrepIdx m) (g : DihedralGroup m) :
    Matrix (Fin (irrepDeg i)) (Fin (irrepDeg i)) ℂ :=
  match i with
  | .degOne j => Matrix.of fun _ _ ↦ degOneSign j g
  | .degTwo t => degTwoMat t g

@[simp]
theorem irrepMat_degOne {m : ℕ} (j : Fin (if Even m then 4 else 2)) (g : DihedralGroup m) :
    irrepMat (.degOne j) g = Matrix.of fun _ _ ↦ degOneSign j g := by
  rfl

@[simp]
theorem irrepMat_degTwo {m : ℕ} (t : Fin ((m - 1) / 2)) (g : DihedralGroup m) :
    irrepMat (.degTwo t) g = degTwoMat t g := by
  rfl

@[simp]
theorem irrepMat_one {m : ℕ} (i : IrrepIdx m) :
    irrepMat i 1 = 1 := by
  cases i with
  | degOne j =>
    ext a b
    fin_cases a; fin_cases b
    simp only [irrepMat_degOne, Matrix.of_apply, Matrix.one_apply_eq, degOneSign_one]
  | degTwo t => exact degTwoMat_one t

theorem irrepMat_mul {m : ℕ} (hm : 1 ≤ m) (i : IrrepIdx m) (g h : DihedralGroup m) :
    irrepMat i (g * h) = irrepMat i g * irrepMat i h := by
  cases i with
  | degOne j =>
    change (Matrix.of fun _ _ : Fin 1 ↦ degOneSign j (g * h)) =
      (Matrix.of fun _ _ : Fin 1 ↦ degOneSign j g) * (Matrix.of fun _ _ : Fin 1 ↦ degOneSign j h)
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.mul_apply, degOneSign_mul hm]
  | degTwo t => exact degTwoMat_mul hm t g h

/-- Every explicit irreducible matrix representation of `DihedralGroup m` is orthogonal:
`(irrepMat i g)ᵀ * irrepMat i g = 1`. -/
theorem irrepMat_transpose_mul_self {m : ℕ} (i : IrrepIdx m) (g : DihedralGroup m) :
    (irrepMat i g)ᵀ * irrepMat i g = 1 := by
  cases i with
  | degOne j =>
    change (Matrix.of fun _ _ : Fin 1 ↦ degOneSign j g)ᵀ *
        (Matrix.of fun _ _ : Fin 1 ↦ degOneSign j g) = 1
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.mul_apply, degOneSign_sq]
  | degTwo t => exact degTwoMat_transpose_mul_self t g

/-- Every explicit irreducible matrix representation satisfies
`irrepMat i g * (irrepMat i g)ᵀ = 1`. -/
theorem irrepMat_mul_transpose_self {m : ℕ} (hm : 1 ≤ m) (i : IrrepIdx m) (g : DihedralGroup m) :
    irrepMat i g * (irrepMat i g)ᵀ = 1 := by
  have hinv : irrepMat i g⁻¹ = (irrepMat i g)ᵀ := by
    have hmul : (irrepMat i g)ᵀ * irrepMat i g = 1 := irrepMat_transpose_mul_self i g
    have hginv : irrepMat i g * irrepMat i g⁻¹ = 1 := by
      rw [← irrepMat_mul hm, mul_inv_cancel, irrepMat_one]
    calc irrepMat i g⁻¹ = 1 * irrepMat i g⁻¹ := (Matrix.one_mul _).symm
      _ = ((irrepMat i g)ᵀ * irrepMat i g) * irrepMat i g⁻¹ := by rw [hmul]
      _ = (irrepMat i g)ᵀ * (irrepMat i g * irrepMat i g⁻¹) := Matrix.mul_assoc _ _ _
      _ = (irrepMat i g)ᵀ := by rw [hginv, Matrix.mul_one]
  rw [← hinv, ← irrepMat_mul hm, mul_inv_cancel, irrepMat_one]

/-- The explicit irreducible complex representation of `DihedralGroup m` indexed by
`i : IrrepIdx m`, acting on `Fin (irrepDeg i) → ℂ` via `irrepMat i`. -/
noncomputable def irrepRep (m : ℕ) (hm : 1 ≤ m) (i : IrrepIdx m) :
    Representation ℂ (DihedralGroup m) (Fin (irrepDeg i) → ℂ) where
  toFun g := Matrix.toLin' (irrepMat i g)
  map_one' := by
    rw [irrepMat_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    rw [irrepMat_mul hm, Matrix.toLin'_mul]
    rfl

theorem irrepRep_def (m : ℕ) (hm : 1 ≤ m) (i : IrrepIdx m) (g : DihedralGroup m) :
    irrepRep m hm i g = Matrix.toLin' (irrepMat i g) := by
  rfl

@[simp]
theorem irrepRep_apply (m : ℕ) (hm : 1 ≤ m) (i : IrrepIdx m) (g : DihedralGroup m)
    (v : Fin (irrepDeg i) → ℂ) :
    irrepRep m hm i g v = (irrepMat i g) *ᵥ v := by
  rfl

@[simp]
theorem repMatrix_irrepRep (m : ℕ) (hm : 1 ≤ m) (i : IrrepIdx m) (g : DihedralGroup m) :
    repMatrix (irrepRep m hm i) (Pi.basisFun ℂ (Fin (irrepDeg i))) g = irrepMat i g := by
  simp [repMatrix_def, irrepRep_def, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

end Papers.arxiv_2103_01517
