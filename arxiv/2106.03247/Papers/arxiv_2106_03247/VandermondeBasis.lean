module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Integral Bases and Invariant
   Vectors for Weil Representations", arXiv:2106.03247, https://arxiv.org/abs/2106.03247, DOI:
   https://doi.org/10.1007/s40993-022-00413-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2106_03247.VandermondePoly

import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Vandermonde Decomposition and Integrality for Cyclic Prime Discriminant Forms

Formalizes Lemmas 4.2–4.3 (`\label{Vdm}`, `\label{withflhr}`) and Proposition 4.4
(`\label{inintbasis}`) of Shaul Zemel, *Integral Bases and Invariant Vectors for Weil
Representations* (`arXiv:2106.03247`). Note that `main.tex` prints `i = h ≤ j` in prose for `N_h`,
whereas the lower-triangular column operation used in Lemma 4.3 has `j = h ≤ i` (`vdmN`).
-/

@[expose] public section
namespace Papers.arxiv_2106_03247
noncomputable section
open Finset Matrix Polynomial
open scoped nonZeroDivisors

/-! ### Lemma 4.2 (`\label{Vdm}`): Vandermonde LU and Lower-Triangular Decomposition -/

/-- Recursive complete homogeneous symmetric sum `h_d(f 0, ..., f (k - 1))`. -/
def completeHomSum {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, d + 1 => completeHomSum f k (d + 1) + f k * completeHomSum f (k + 1) d

/-- Lower triangular factor `L` in the Vandermonde decomposition `M = L U`. -/
def vdmL {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ∏ m : Fin n, if m.1 < j.1 then x i - x m else 1

/-- Upper unitriangular factor `U` in the Vandermonde decomposition `M = L U`. -/
def vdmU {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ≤ j then
    completeHomSum (fun m ↦ if h : m < n then x ⟨m, h⟩ else 0) (i.1 + 1) (j.1 - i.1) else 0

/-- `vdmL` vanishes above the main diagonal (`i < j`). -/
theorem vdmL_apply_of_lt {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) {i j : Fin n}
    (hij : i < j) : vdmL x i j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij])

/-- `vdmU` is upper triangular. -/
theorem vdmU_isUpperTriangular {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    (vdmU x).IsUpperTriangular := fun i j hji ↦ by
  have hnot : ¬ i ≤ j := not_le_of_gt hji; simp [vdmU, hnot]

/-- Diagonal entries of `vdmU` equal `1`. -/
theorem vdmU_diag {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (i : Fin n) :
    vdmU x i i = 1 := by simp [vdmU, completeHomSum]

/-- `vdmU` has determinant `1`. -/
theorem vdmU_det_eq_one {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : (vdmU x).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (vdmU_isUpperTriangular x)]; simp [vdmU_diag]

/-- Entries of `(vdmU x)⁻¹` lie in `Algebra.adjoin ℤ (Set.range x)`. -/
theorem vdmU_inv_mem_adjoin {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (i j : Fin n) :
    (vdmU x)⁻¹ i j ∈ Algebra.adjoin ℤ (Set.range x) := by
  let S := Algebra.adjoin ℤ (Set.range x)
  have hchs : ∀ {f : ℕ → R} (k d : ℕ), (∀ t < k, f t ∈ S) → completeHomSum f k d ∈ S := by
    intro f k; induction k with
    | zero => intro d _; cases d <;> simp [completeHomSum, S.one_mem, S.zero_mem]
    | succ k ihk =>
      intro d hf; induction d with
      | zero => simp [completeHomSum, S.one_mem]
      | succ d ihd =>
        rw [completeHomSum]; exact S.add_mem (ihk (d + 1) fun t ht ↦ hf t (Nat.lt_succ_of_lt ht))
          (S.mul_mem (hf k (Nat.lt_succ_self k)) ihd)
  have hU : ∀ a b : Fin n, vdmU x a b ∈ S := fun a b ↦ by
    by_cases hab : a ≤ b
    · rw [vdmU, Matrix.of_apply, ite_eq_left hab]
      exact hchs _ _ fun t _ ↦ by split_ifs; exacts [Algebra.subset_adjoin ⟨_, rfl⟩, S.zero_mem]
    · rw [vdmU, Matrix.of_apply, ite_eq_right hab]; exact S.zero_mem
  rw [Matrix.inv_def, vdmU_det_eq_one, Ring.inverse_one, one_smul, Matrix.adjugate_apply,
    Matrix.det_apply']
  refine S.sum_mem fun σ _ ↦ S.mul_mem (S.intCast_mem _) (S.prod_mem fun k _ ↦ ?_)
  by_cases hσ : σ k = j
  · rw [Matrix.updateRow_apply, ite_eq_left hσ, Pi.single_apply]
    split_ifs <;> [exact S.one_mem; exact S.zero_mem]
  · rw [Matrix.updateRow_apply, ite_eq_right hσ]; exact hU _ _

/-- First part of Lemma 4.2 (`\label{Vdm}`): `Matrix.vandermonde x = vdmL x * vdmU x`. -/
theorem vandermonde_eq_vdmL_mul_vdmU {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    Matrix.vandermonde x = vdmL x * vdmU x := by
  classical
  ext i j; let s : ℕ → R := fun m ↦ if h : m < n then x ⟨m, h⟩ else 0
  have hcongr : ∀ {f g : ℕ → R} (k r : ℕ), (∀ t < k, f t = g t) →
      completeHomSum f k r = completeHomSum g k r := fun {f g} k ↦ by
    induction k with
    | zero => intro r _; cases r <;> simp [completeHomSum]
    | succ k ihk =>
      intro r hfg; induction r with
      | zero => simp [completeHomSum]
      | succ r ihr => simp only [completeHomSum]; rw [ihk (r + 1) fun t ht ↦
          hfg t (Nat.lt_succ_of_lt ht), hfg k (Nat.lt_succ_self k), ihr]
  have hstep : ∀ m d : ℕ, completeHomSum (fun t ↦ if t < m then s t else x i) (m + 1) (d + 1) =
      completeHomSum s (m + 1) (d + 1) +
        (x i - s m) * completeHomSum (fun t ↦ if t < m + 1 then s t else x i) (m + 2) d := by
    intro m d; let g : ℕ → R := fun t ↦ if t < m then s t else x i
    let g' : ℕ → R := fun t ↦ if t < m + 1 then s t else x i
    have hgm : ∀ k, completeHomSum g m k = completeHomSum s m k :=
      fun k ↦ hcongr m k fun t ht ↦ ite_eq_left ht
    have hg'm : ∀ k, completeHomSum g' (m + 1) k = completeHomSum s (m + 1) k :=
      fun k ↦ hcongr (m + 1) k fun t ht ↦ ite_eq_left ht
    induction d with
    | zero => simp only [completeHomSum, g, ite_eq_right (lt_irrefl _), hgm 1]; ring
    | succ d ih =>
      have hA : completeHomSum g (m + 1) (d + 2) =
          completeHomSum s m (d + 2) + x i * completeHomSum g (m + 1) (d + 1) := by
        simp only [completeHomSum, g, ite_eq_right (lt_irrefl _), hgm (d + 2)]
      have hB : completeHomSum s (m + 1) (d + 2) =
          completeHomSum s m (d + 2) + s m * completeHomSum s (m + 1) (d + 1) := by
        simp [completeHomSum]
      have hC : completeHomSum g' (m + 2) (d + 1) =
          completeHomSum s (m + 1) (d + 1) + x i * completeHomSum g' (m + 2) d := by
        simp only [completeHomSum, g', ite_eq_right (lt_irrefl _), hg'm (d + 1)]
      change completeHomSum g (m + 1) (d + 2) = _
      change completeHomSum g (m + 1) (d + 1) =
        completeHomSum s (m + 1) (d + 1) + (x i - s m) * completeHomSum g' (m + 2) d at ih
      rw [hA, hB, hC]; linear_combination x i * ih
  have hvdmL : ∀ r : Fin n, vdmL x i r = ∏ m ∈ Finset.range r.1, (x i - s m) := fun r ↦ by
    rw [vdmL, Matrix.of_apply, ← Finset.prod_filter (p := fun m : Fin n ↦ m.1 < r.1)]
    exact Finset.prod_bij (fun m _ ↦ m.1) (fun _ hm ↦ Finset.mem_range.mpr (by simpa using hm))
      (fun _ _ _ _ hab ↦ Fin.ext hab) (fun a ha ↦ ⟨⟨a, lt_trans (Finset.mem_range.mp ha) r.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
      (fun m _ ↦ by simp [s])
  have hclaim : ∀ t : ℕ, t ≤ j.1 → ∑ r ∈ Finset.Icc (j.1 - t) j.1,
        (∏ k ∈ Finset.Ico (j.1 - t) r, (x i - s k)) * completeHomSum s (r + 1) (j.1 - r) =
      completeHomSum (fun k ↦ if k < j.1 - t then s k else x i) (j.1 - t + 1) t := fun t ↦ by
    induction t with
    | zero => intro _; simp [completeHomSum]
    | succ t ih =>
      intro ht; let m := j.1 - (t + 1); have hm1 : m + 1 = j.1 - t := by omega
      rw [show j.1 - (t + 1) = m from rfl,
        show Finset.Icc m j.1 = insert m (Finset.Icc (m + 1) j.1) by ext r; simp; omega,
        Finset.sum_insert (by simp), Finset.Ico_self, Finset.prod_empty, one_mul,
        show j.1 - m = t + 1 by omega]
      have htail : ∑ r ∈ Finset.Icc (m + 1) j.1,
          (∏ k ∈ Finset.Ico m r, (x i - s k)) * completeHomSum s (r + 1) (j.1 - r) =
          (x i - s m) * ∑ r ∈ Finset.Icc (m + 1) j.1,
            (∏ k ∈ Finset.Ico (m + 1) r, (x i - s k)) * completeHomSum s (r + 1) (j.1 - r) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr; rw [show Finset.Ico m r = insert m (Finset.Ico (m + 1) r) by
          ext k; simp; omega, Finset.prod_insert (by simp), mul_assoc]
      rw [htail, hm1, ih (Nat.le_of_succ_le ht), ← hm1]; exact (hstep m t).symm
  have h1 : ∀ d, completeHomSum (fun _ ↦ x i) 1 d = x i ^ d := fun d ↦ by
    induction d with
    | zero => simp [completeHomSum]
    | succ d ih => simp [completeHomSum, ih, pow_succ']
  have hsum := hclaim j.1 le_rfl; rw [Nat.sub_self] at hsum
  simp only [ite_eq_right (Nat.not_lt_zero _), zero_add, h1] at hsum
  rw [Matrix.vandermonde_apply, ← hsum, Matrix.mul_apply,
    ← Finset.sum_filter_of_ne (p := fun r : Fin n ↦ r ≤ j) (fun r _ hr ↦ by
      by_contra hnot; simp [vdmU, ite_eq_right hnot] at hr)]
  exact (Finset.sum_bij (fun r _ ↦ r.1)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ hab ↦ Fin.ext hab)
    (fun r hr ↦ ⟨⟨r, lt_of_le_of_lt (Finset.mem_Icc.mp hr).2 j.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hr).2⟩, rfl⟩)
    (fun r hr ↦ by rw [hvdmL, Nat.Ico_zero_eq_range, vdmU, Matrix.of_apply,
      ite_eq_left (Finset.mem_filter.mp hr).2])).symm

/-- Lower triangular unipotent factor `N_h` from Lemma 4.2 (`\label{Vdm}`). -/
def vdmN {R : Type*} [CommRing R] {n : ℕ} (h : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j ∨ (j = h ∧ h ≤ i) then 1 else 0

/-- Explicit inverse of `vdmN h`. -/
def vdmNInv {R : Type*} [CommRing R] {n : ℕ} (h : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = h ∧ h < i then -1 else 0

/-- Diagonal factor `D_h` from Lemma 4.2 (`\label{Vdm}`). -/
def vdmD {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (h : Fin n) :
    Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i ↦ if i ≤ h then 1 else x i - x h

/-- Explicit inverse of `vdmD x h` over a field `F`. -/
def vdmDInv {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (h : Fin n) :
    Matrix (Fin n) (Fin n) F := Matrix.diagonal fun i ↦ if i ≤ h then 1 else (x i - x h)⁻¹

/-- Action of `vdmNInv h` on a vector `v`. -/
theorem vdmNInv_mulVec {R : Type*} [CommRing R] {n : ℕ} (h : Fin n) (v : Fin n → R) (m : Fin n) :
    (vdmNInv h *ᵥ v) m = if m ≤ h then v m else v m - v h := by
  rw [Matrix.mulVec, dotProduct]; by_cases hmh : m ≤ h
  · rw [ite_eq_left hmh, Finset.sum_eq_single m (fun k _ hkm ↦ by
      simp [vdmNInv, hkm.symm, show ¬ (k = h ∧ h < m) from fun hkh ↦ not_le.mpr hkh.2 hmh])
      (fun hnot ↦ absurd (Finset.mem_univ m) hnot)]; simp [vdmNInv]
  · have hhm : h < m := lt_of_not_ge hmh; have hmne : h ≠ m := Fin.ne_of_lt hhm
    rw [ite_eq_right hmh, ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmne, Finset.mem_univ h⟩),
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_erase] at hk; simp [vdmNInv, hk.2.1.symm, hk.1], add_zero]
    simp [vdmNInv, hmne.symm, hhm]; ring

/-- `vdmNInv h * vdmN h = 1`. -/
theorem vdmNInv_mul_vdmN {R : Type*} [CommRing R] {n : ℕ} (h : Fin n) :
    vdmNInv (R := R) h * vdmN h = 1 := by
  ext i j
  change (vdmNInv h *ᵥ fun k ↦ vdmN (R := R) h k j) i = (1 : Matrix (Fin n) (Fin n) R) i j
  rw [vdmNInv_mulVec, Matrix.one_apply]; simp only [vdmN, Matrix.of_apply]
  by_cases hih : i ≤ h
  · rw [ite_eq_left hih]; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show ¬ (j = h ∧ h ≤ i) from fun ⟨hjh, hle⟩ ↦ hij (hjh ▸ le_antisymm hih hle)]
  · have hhi : h < i := lt_of_not_ge hih; rw [ite_eq_right hih]
    by_cases hij : i = j
    · subst hij; simp [Fin.ne_of_lt hhi, Fin.ne_of_gt hhi]
    · by_cases hjh : j = h
      · subst hjh; simp [hij, le_of_lt hhi]
      · simp [hij, hjh, Ne.symm hjh]

/-- `vdmDInv x h * vdmD x h = 1` when `x i - x h ≠ 0` for `i > h`. -/
theorem vdmDInv_mul_vdmD {F : Type*} [Field F] {n : ℕ} {x : Fin n → F} (h : Fin n)
    (hx : ∀ i : Fin n, h < i → x i - x h ≠ 0) : vdmDInv x h * vdmD x h = 1 := by
  ext i j; rw [vdmDInv, vdmD, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, ite_eq_left rfl]
    by_cases hih : i ≤ h; · simp [hih]
    · simp [hih, inv_mul_cancel₀ (hx i (lt_of_not_ge hih))]
  · simp [hij]

/-- Action of `vdmDInv x h` on a vector `v`. -/
theorem vdmDInv_mulVec {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (h : Fin n) (v : Fin n → F)
    (m : Fin n) : (vdmDInv x h *ᵥ v) m = if m ≤ h then v m else (x m - x h)⁻¹ * v m := by
  rw [vdmDInv, Matrix.mulVec_diagonal]; split_ifs <;> simp

private def blockDiag1 {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (M i') j) i

/-- Second part of Lemma 4.2 (`\label{Vdm}`): `vdmL x` factors as `∏ h, N_h D_h`. -/
theorem vdmL_eq_prod_vdmN_vdmD {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (x : Fin n → R),
      vdmL x = (List.ofFn fun h : Fin (n - 1) ↦
        vdmN ⟨h.1, by omega⟩ * vdmD x ⟨h.1, by omega⟩).prod
  | 0, _ => by ext i; exact i.elim0
  | 1, x => by ext i j; fin_cases i; fin_cases j; simp [vdmL]
  | n + 2, x => by
    have hbd : ∀ l : List (Matrix (Fin (n + 1)) (Fin (n + 1)) R),
        blockDiag1 l.prod = (l.map blockDiag1).prod := fun l ↦ by
      induction l with
      | nil =>
        ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
          simp [blockDiag1, Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]
      | cons a l ih =>
        simp only [List.prod_cons, List.map_cons, ← ih]
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
          simp [blockDiag1, Matrix.mul_apply]
    have hstep : ∀ h : Fin (n + 1),
        vdmN h.succ * vdmD x h.succ = blockDiag1 (vdmN h * vdmD (Fin.tail x) h) := fun h ↦ by
      ext i j; simp only [vdmN, vdmD, Matrix.mul_diagonal, Matrix.of_apply]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
        simp [blockDiag1, Matrix.mul_diagonal, Fin.succ_inj, Fin.succ_le_succ_iff, Fin.tail,
          Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, not_le.mpr (Fin.succ_pos h)]
    have hmap : blockDiag1 (vdmL (Fin.tail x)) =
        (List.ofFn fun h : Fin n ↦ vdmN h.castSucc.succ * vdmD x h.castSucc.succ).prod := by
      rw [vdmL_eq_prod_vdmN_vdmD (Fin.tail x), hbd, List.map_ofFn]
      congr 2; funext h; exact (hstep h.castSucc).symm
    have hlist : (List.ofFn fun h : Fin ((n + 2) - 1) ↦
        vdmN ⟨h.1, by omega⟩ * vdmD x ⟨h.1, by omega⟩) = (vdmN 0 * vdmD x 0) ::
          List.ofFn fun h : Fin n ↦ vdmN h.castSucc.succ * vdmD x h.castSucc.succ :=
      List.ofFn_succ (f := fun h : Fin (n + 1) ↦ vdmN ⟨h.1, by omega⟩ * vdmD x ⟨h.1, by omega⟩)
    rw [hlist, List.prod_cons, ← hmap]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    let M0 : Matrix (Fin (n + 2)) (Fin (n + 2)) R := vdmN 0 * vdmD x 0
    have hstep0 : ∀ a b : Fin (n + 2),
        M0 a b = if b = 0 then 1 else if a = b then x a - x 0 else 0 := fun a b ↦ by
      dsimp only [M0, vdmN, vdmD]; rw [Matrix.mul_diagonal, Matrix.of_apply]
      by_cases hb : b = 0
      · subst hb; simp
      · have hle : ¬ b ≤ 0 := fun h ↦ hb (le_antisymm h (Fin.zero_le b))
        by_cases hab : a = b <;> simp [hb, hle, hab]
    change vdmL x i j = M0 i 0 * blockDiag1 (vdmL (Fin.tail x)) 0 j +
      ∑ k : Fin (n + 1), M0 i k.succ * blockDiag1 (vdmL (Fin.tail x)) k.succ j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [vdmL, hstep0, blockDiag1]
    · simp only [hstep0, ↓reduceIte, blockDiag1, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        mul_zero, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, zero_mul, Finset.sum_const_zero,
        add_zero]; exact vdmL_apply_of_lt x (Fin.succ_pos j')
    · simp [vdmL, hstep0, blockDiag1]
    · rw [hstep0 i'.succ 0, ite_eq_left rfl, blockDiag1]
      simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add]
      rw [Finset.sum_eq_single i'
        (fun k _ hki ↦ by simp [hstep0, Fin.succ_ne_zero, Fin.succ_inj, hki.symm])
        (fun hnot ↦ absurd (Finset.mem_univ i') hnot)]
      simp only [hstep0, Fin.succ_ne_zero, ↓reduceIte]
      rw [vdmL, vdmL, Matrix.of_apply, Matrix.of_apply, Fin.prod_univ_succ]; simp [Fin.tail]

/-! ### Lemma 4.3 (`\label{withflhr}`): Explicit Inverse Formula -/

/-- The Vandermonde nodes `x_m = z^{(m+1)^2}` (with 0-based `m : Fin n`). -/
def xVec {R : Type*} [CommRing R] (z : Rˣ) (n : ℕ) (m : Fin n) : R := (z : R) ^ ((m.1 + 1) ^ 2)

/-- Right-hand side vector `ε_m = (z^{2km} - z^{-2km}) / (z^{2m} - z^{-2m})`. -/
def epsVec {F : Type*} [Field F] (z : Fˣ) (k n : ℕ) (m : Fin n) : F :=
  ((z : F) ^ (2 * k * (m.1 + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * k * (m.1 + 1))) /
    ((z : F) ^ (2 * (m.1 + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * (m.1 + 1)))

/-- Rational multiplier `φ_{m, h}(z)` from Lemma 4.3 (`\label{withflhr}`). -/
def phiRat {F : Type*} [Field F] (z : Fˣ) (m h : ℕ) : F :=
  (((z : F) ^ (2 * m) - ((z⁻¹ : Fˣ) : F) ^ (2 * m)) /
      ((z : F) ^ (2 * h) - ((z⁻¹ : Fˣ) : F) ^ (2 * h))) *
    ∏ j ∈ Finset.Ico 1 h,
      (((z : F) ^ (m ^ 2) - (z : F) ^ (j ^ 2)) / ((z : F) ^ (h ^ 2) - (z : F) ^ (j ^ 2)))

/-- Recurrence `f_{m, h}^{(r)}(z) := fPolyRec (phiRat z) r m h`. -/
def fRat {F : Type*} [Field F] (z : Fˣ) (r m h : ℕ) : F := fPolyRec (phiRat z) r m h

/-- Prefix inverse matrix `D_t⁻¹ N_t⁻¹ ... D_1⁻¹ N_1⁻¹` (applied for `t` steps, `0 ≤ t ≤ n - 1`). -/
def vdmInvPrefix {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) : ℕ → Matrix (Fin n) (Fin n) F
  | 0 => 1
  | t + 1 => (if ht : t < n then vdmDInv x ⟨t, ht⟩ * vdmNInv ⟨t, ht⟩ else 1) * vdmInvPrefix x t

/-- `vdmInvPrefix x (n - 1)` is a left inverse to `vdmL x` when the nodes are distinct. -/
theorem vdmInvPrefix_mul_vdmL {F : Type*} [Field F] {n : ℕ} {x : Fin n → F}
    (hx : ∀ j m : Fin n, j < m → x m - x j ≠ 0) : vdmInvPrefix x (n - 1) * vdmL x = 1 := by
  have hrev : ∀ (t : ℕ) (ht : t ≤ n), vdmInvPrefix x t =
      (List.ofFn fun h : Fin t ↦ vdmDInv x ⟨h.1, lt_of_lt_of_le h.2 ht⟩ *
        vdmNInv ⟨h.1, lt_of_lt_of_le h.2 ht⟩).reverse.prod := fun t ht ↦ by
    induction t with
    | zero => simp [vdmInvPrefix]
    | succ t ih =>
      rw [vdmInvPrefix, dite_eq_left (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht),
        List.ofFn_succ', List.concat_eq_append, List.reverse_append]; simp
  have hcancel : ∀ l : List (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F),
      (∀ p ∈ l, p.2 * p.1 = 1) → (l.map Prod.snd).reverse.prod * (l.map Prod.fst).prod = 1 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro hl; simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc p.2, hl p (by simp), one_mul]
      exact ih fun q hq ↦ hl q (by simp [hq])
  rw [hrev (n - 1) (Nat.sub_le n 1), vdmL_eq_prod_vdmN_vdmD x]
  let l : List (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :=
    List.ofFn fun h : Fin (n - 1) ↦ (vdmN ⟨h.1, by omega⟩ * vdmD x ⟨h.1, by omega⟩,
      vdmDInv x ⟨h.1, by omega⟩ * vdmNInv ⟨h.1, by omega⟩)
  simpa [l, List.map_ofFn, Function.comp_def] using hcancel l fun p hp ↦ by
    obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hp
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (vdmNInv _), vdmNInv_mul_vdmN, Matrix.one_mul,
      vdmDInv_mul_vdmD _ fun i hi ↦ hx _ i hi]

/-- `(vdmL x)⁻¹ = vdmInvPrefix x (n - 1)` when the nodes are distinct. -/
theorem vdmL_inv_eq_vdmInvPrefix {F : Type*} [Field F] {n : ℕ} {x : Fin n → F}
    (hx : ∀ j m : Fin n, j < m → x m - x j ≠ 0) : (vdmL x)⁻¹ = vdmInvPrefix x (n - 1) :=
  Matrix.inv_eq_left_inv (vdmInvPrefix_mul_vdmL hx)

/-- First part of Lemma 4.3 (`\label{withflhr}`): entrywise formula for
`D_t⁻¹ N_t⁻¹ ... D_1⁻¹ N_1⁻¹ ε` at row `m` with `t ≤ m.1` (`m > t` in 1-based indexing). -/
theorem withflhr_step {F : Type*} [Field F] {n : ℕ} (z : Fˣ) (k : ℕ)
    (hodd_nz : ∀ m : Fin n,
      (z : F) ^ (2 * (m.1 + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * (m.1 + 1)) ≠ 0)
    (hx_inj : ∀ j m : Fin n, j < m →
      (z : F) ^ ((m.1 + 1) ^ 2) - (z : F) ^ ((j.1 + 1) ^ 2) ≠ 0)
    (t : ℕ) : ∀ m : Fin n, t ≤ m.1 →
      (vdmInvPrefix (xVec z n) t *ᵥ epsVec z k n) m =
        (((z : F) ^ (2 * k) - ((z⁻¹ : Fˣ) : F) ^ (2 * k)) *
          ∑ r ∈ Finset.range (m.1 + 1),
            fRat z r (m.1 + 1) t * ((z : F) ^ k - ((z⁻¹ : Fˣ) : F) ^ k) ^ (2 * r)) /
          (((z : F) ^ (2 * (m.1 + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * (m.1 + 1))) *
            ∏ j ∈ Finset.Icc 1 t, ((z : F) ^ ((m.1 + 1) ^ 2) - (z : F) ^ (j ^ 2))) := by
  have hden : ∀ (a : Fin n) {s : ℕ}, s ≤ a.1 →
      ((z : F) ^ (2 * (a.1 + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * (a.1 + 1))) *
        ∏ j ∈ Finset.Icc 1 s, ((z : F) ^ ((a.1 + 1) ^ 2) - (z : F) ^ (j ^ 2)) ≠ 0 :=
    fun a s hsa ↦ mul_ne_zero (hodd_nz a) (Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; have hj1 : j - 1 < a.1 := by omega
      simpa [show j - 1 + 1 = j by omega] using hx_inj ⟨j - 1, lt_trans hj1 a.2⟩ a hj1)
  induction t with
  | zero =>
    intro m _; simp only [vdmInvPrefix, Matrix.one_mulVec,
      Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, mul_one, epsVec, fRat,
      fPolyRec_zero]
    have hch := unit_pow_sub_inv_pow_eq_sum_choose (z ^ k) (m.1 + 1)
    rw [Units.val_pow_eq_pow_val, show (((z ^ k)⁻¹ : Fˣ) : F) = ((z⁻¹ : Fˣ) : F) ^ k by simp,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, show k * 2 = 2 * k by ring,
      show k * (2 * (m.1 + 1)) = 2 * k * (m.1 + 1) by ring] at hch; rw [hch]
  | succ t ih =>
    intro m hm; have ht : t < n := by omega
    let hFin : Fin n := ⟨t, ht⟩; have hlt : hFin < m := hm
    rw [vdmInvPrefix, dite_eq_left ht, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      vdmDInv_mulVec, ite_eq_right (not_le_of_gt hlt), vdmNInv_mulVec,
      ite_eq_right (not_le_of_gt hlt), ih m (Nat.le_of_succ_le hm), ih hFin le_rfl]
    have hdm := hden m (Nat.le_of_succ_le hm); have hdh := hden hFin le_rfl
    have hds : (z : F) ^ ((m.1 + 1) ^ 2) - (z : F) ^ ((t + 1) ^ 2) ≠ 0 := hx_inj hFin m hlt
    have hsum_ext : ∑ r ∈ Finset.range (t + 1),
          fRat z r (t + 1) t * ((z : F) ^ k - ((z⁻¹ : Fˣ) : F) ^ k) ^ (2 * r) =
        ∑ r ∈ Finset.range (m.1 + 1),
          fRat z r (t + 1) t * ((z : F) ^ k - ((z⁻¹ : Fˣ) : F) ^ k) ^ (2 * r) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot ↦ by
        rw [Finset.mem_range] at hr hnot; rw [fRat, fPolyRec_eq_of_le (phiRat z) (by omega : t ≤ r)]
        simp [Nat.choose_eq_zero_of_lt (by omega : t + 1 + r < 2 * r + 1)]
    have hrec_sum : ∑ r ∈ Finset.range (m.1 + 1),
          fRat z r (m.1 + 1) (t + 1) * ((z : F) ^ k - ((z⁻¹ : Fˣ) : F) ^ k) ^ (2 * r) =
        ∑ r ∈ Finset.range (m.1 + 1),
            fRat z r (m.1 + 1) t * ((z : F) ^ k - ((z⁻¹ : Fˣ) : F) ^ k) ^ (2 * r) -
          phiRat z (m.1 + 1) (t + 1) * ∑ r ∈ Finset.range (m.1 + 1),
            fRat z r (t + 1) t * ((z : F) ^ k - ((z⁻¹ : Fˣ) : F) ^ k) ^ (2 * r) := by
      simp_rw [fRat, fPolyRec_succ, sub_mul, mul_assoc]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [xVec, hFin] at hdh ⊢
    rw [hsum_ext, show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), hrec_sum, phiRat, show Finset.Ico 1 (t + 1) = Finset.Icc 1 t by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega,
      Finset.prod_div_distrib, div_mul_div_comm]
    set dm := ((z : F) ^ (2 * (m.1 + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * (m.1 + 1))) *
      ∏ j ∈ Finset.Icc 1 t, ((z : F) ^ ((m.1 + 1) ^ 2) - (z : F) ^ (j ^ 2))
    set dh := ((z : F) ^ (2 * (t + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * (t + 1))) *
      ∏ j ∈ Finset.Icc 1 t, ((z : F) ^ ((t + 1) ^ 2) - (z : F) ^ (j ^ 2))
    set ds := (z : F) ^ ((m.1 + 1) ^ 2) - (z : F) ^ ((t + 1) ^ 2)
    rw [show ((z : F) ^ (2 * (m.1 + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * (m.1 + 1))) *
      (ds * ∏ j ∈ Finset.Icc 1 t, ((z : F) ^ ((m.1 + 1) ^ 2) - (z : F) ^ (j ^ 2))) = ds * dm by
      ring]; field_simp [hdm, hdh, hds]

/-- Second part of Lemma 4.3 (`\label{withflhr}`): entrywise formula for `(vdmL (xVec z n))⁻¹ *ᵥ ε`
given by specializing `withflhr_step` at `t = m.1` (i.e. `h = m - 1` in 1-based indexing). -/
theorem withflhr_L_inv {F : Type*} [Field F] {n : ℕ} (z : Fˣ) (k : ℕ)
    (hodd_nz : ∀ m : Fin n,
      (z : F) ^ (2 * (m.1 + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * (m.1 + 1)) ≠ 0)
    (hx_inj : ∀ j m : Fin n, j < m →
      (z : F) ^ ((m.1 + 1) ^ 2) - (z : F) ^ ((j.1 + 1) ^ 2) ≠ 0)
    (m : Fin n) :
    ((vdmL (xVec z n))⁻¹ *ᵥ epsVec z k n) m =
      (((z : F) ^ (2 * k) - ((z⁻¹ : Fˣ) : F) ^ (2 * k)) *
        ∑ r ∈ Finset.range (m.1 + 1),
          fRat z r (m.1 + 1) m.1 * ((z : F) ^ k - ((z⁻¹ : Fˣ) : F) ^ k) ^ (2 * r)) /
        (((z : F) ^ (2 * (m.1 + 1)) - ((z⁻¹ : Fˣ) : F) ^ (2 * (m.1 + 1))) *
          ∏ j ∈ Finset.Icc 1 m.1, ((z : F) ^ ((m.1 + 1) ^ 2) - (z : F) ^ (j ^ 2))) := by
  rw [vdmL_inv_eq_vdmInvPrefix (show ∀ j i : Fin n, j < i → xVec z n i - xVec z n j ≠ 0
    from hx_inj)]
  have hinv : ∀ t : ℕ, m.1 ≤ t → (vdmInvPrefix (xVec z n) t *ᵥ epsVec z k n) m =
      (vdmInvPrefix (xVec z n) m.1 *ᵥ epsVec z k n) m := fun t ↦ by
    induction t with
    | zero => intro hmt; rw [show m.1 = 0 by omega]
    | succ t ih =>
      intro hmt; rcases eq_or_lt_of_le hmt with heq | hlt
      · rw [heq]
      · rw [vdmInvPrefix]; split_ifs with ht
        · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            vdmDInv_mulVec, ite_eq_left (show m ≤ ⟨t, ht⟩ from Nat.le_of_lt_succ hlt),
            vdmNInv_mulVec, ite_eq_left (show m ≤ ⟨t, ht⟩ from Nat.le_of_lt_succ hlt),
            ih (Nat.le_of_lt_succ hlt)]
        · rw [Matrix.one_mul, ih (Nat.le_of_lt_succ hlt)]
  rw [hinv (n - 1) (Nat.le_sub_one_of_lt m.2)]; exact withflhr_step z k hodd_nz hx_inj m.1 m le_rfl

/-! ### Proposition 4.4 (`\label{inintbasis}`): Integrality Over `ℤ[ζ]` -/

private def intPolyToRatFunc : Polynomial ℤ →+* RatFunc ℚ :=
  (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
private theorem intPolyToRatFunc_X : intPolyToRatFunc Polynomial.X = RatFunc.X := by
  simp [intPolyToRatFunc, RatFunc.algebraMap_X]
private theorem ratFunc_X_pow_ne_one {a : ℕ} (ha : 1 ≤ a) : (RatFunc.X : RatFunc ℚ) ^ a ≠ 1 := by
  intro h0
  have hX : Polynomial.X ^ a - (1 : Polynomial ℤ) = 0 := ((RatFunc.algebraMap_injective ℚ).comp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)) (by simp [h0])
  have hdeg := congrArg Polynomial.natDegree hX
  rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
  omega
private theorem unit_odd_ne_zero {F : Type*} [Field F] {z : Fˣ} {a : ℕ}
    (h : (z : F) ^ (2 * a) ≠ 1) : (z : F) ^ a - ((z⁻¹ : Fˣ) : F) ^ a ≠ 0 := fun h0 ↦ h (by
  have heq := sub_eq_zero.mp h0
  calc (z : F) ^ (2 * a) = (z : F) ^ a * (z : F) ^ a := by ring
    _ = (((z⁻¹ : Fˣ) : F) * (z : F)) ^ a := by rw [mul_pow, ← heq]
    _ = 1 := by simp)
private theorem unit_pow_sub_ne_zero {F : Type*} [Field F] {z : Fˣ} {a b : ℕ} (hba : b < a)
    (h : (z : F) ^ (a - b) ≠ 1) : (z : F) ^ a - (z : F) ^ b ≠ 0 := fun h0 ↦ h (by
  have heq := sub_eq_zero.mp h0; rw [← Nat.add_sub_of_le (le_of_lt hba), pow_add] at heq
  exact mul_left_cancel₀ (pow_ne_zero b z.ne_zero) (by simpa [mul_comm] using heq))
private theorem eps_div_eq {F : Type*} [Field F] {z : F} {k a : ℕ} (hz0 : z ≠ 0)
    (hnz : z ^ a - z⁻¹ ^ a ≠ 0) (hne : z ^ (2 * a) - 1 ≠ 0) :
    (z ^ (k * a) - z⁻¹ ^ (k * a)) / (z ^ a - z⁻¹ ^ a) =
      (z ^ (2 * k * a) - 1) * z ^ a / (z ^ (k * a) * (z ^ (2 * a) - 1)) := by
  rw [div_eq_div_iff hnz (mul_ne_zero (pow_ne_zero _ hz0) hne)]; simp only [inv_pow]
  field_simp [hz0]
  rw [← pow_mul, ← pow_mul, show k * a * 2 = 2 * k * a by ring, show a * 2 = 2 * a by ring]
private def denomMonoid (p : ℕ) : Submonoid (Polynomial ℤ) := Submonoid.closure
  {d : Polynomial ℤ | d = Polynomial.X ∨ ∃ a : ℕ, 1 ≤ a ∧ ¬ p ∣ a ∧ d = Polynomial.X ^ a - 1}
private theorem denom_map_ne_zero {F : Type*} [Field F] {p : ℕ} (f : Polynomial ℤ →+* F)
    (hX : f Polynomial.X ≠ 0) (hpow : ∀ a, 1 ≤ a → ¬ p ∣ a → f Polynomial.X ^ a ≠ 1)
    {d : Polynomial ℤ} (hd : d ∈ denomMonoid p) : f d ≠ 0 := by
  induction hd using Submonoid.closure_induction with
  | mem _ hx =>
    rcases hx with rfl | ⟨a, ha, hndvd, rfl⟩
    exacts [hX, by simpa [sub_ne_zero] using hpow a ha hndvd]
  | one => simp
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_ne_zero ha hb
private def phiPS : Polynomial ℚ →+* FractionRing (PowerSeries ℚ) :=
  (algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))).comp shiftHom
private theorem phiPS_mem_nzd : (Polynomial ℚ)⁰ ≤ (FractionRing (PowerSeries ℚ))⁰.comap phiPS :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    ((IsFractionRing.injective (PowerSeries ℚ) _).comp shiftHom_injective)
private theorem ratToPS_L_inv_integral {n : ℕ} (k : ℕ) (m : Fin n) :
    let z_RF : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    ∃ g : PowerSeries ℚ,
      RatFunc.liftRingHom phiPS phiPS_mem_nzd (((vdmL (xVec z_RF n))⁻¹ *ᵥ epsVec z_RF k n) m) =
        algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) g := by
  intro z_RF; let ratToPS := RatFunc.liftRingHom phiPS phiPS_mem_nzd
  let ιPS := algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))
  let z_PS : (FractionRing (PowerSeries ℚ))ˣ := Units.map ιPS.toMonoidHom oneAddXUnit
  have hz_map : ratToPS (z_RF : RatFunc ℚ) = (z_PS : FractionRing (PowerSeries ℚ)) := by
    simp [ratToPS, phiPS, ιPS, z_RF, z_PS, RatFunc.liftRingHom_X, shiftHom_X, oneAddXUnit_val]
  have hz_inv : ratToPS ((z_RF⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((z_PS⁻¹ : (FractionRing (PowerSeries ℚ))ˣ) : FractionRing (PowerSeries ℚ)) := by
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, hz_map]
  have hz_pow : ∀ d : ℕ, ιPS ((oneAddXUnit ^ (d : ℤ) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      (z_PS : FractionRing (PowerSeries ℚ)) ^ d := fun d ↦ by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow]; rfl
  have hz_neg_pow : ∀ d : ℕ,
      ιPS ((oneAddXUnit ^ (-(d : ℤ)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      ((z_PS⁻¹ : (FractionRing (PowerSeries ℚ))ˣ) : FractionRing (PowerSeries ℚ)) ^ d := fun d ↦ by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, map_pow]; rfl
  have hX_ne : ιPS PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff ιPS (IsFractionRing.injective (PowerSeries ℚ) _)).mpr PowerSeries.X_ne_zero
  have hodd_ps : ∀ a : ℕ, ratToPS ((z_RF : RatFunc ℚ) ^ (2 * a) -
      ((z_RF⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 * a)) = ιPS (PowerSeries.X * normOddSeries a) :=
    fun a ↦ by rw [X_mul_normOddSeries, map_sub, map_sub, map_pow, map_pow,
      show (2 * (a : ℤ)) = ((2 * a : ℕ) : ℤ) by push_cast; rfl, hz_pow, hz_neg_pow, hz_map, hz_inv]
  have hsq_ps : ∀ a b : ℕ, ratToPS ((z_RF : RatFunc ℚ) ^ (a ^ 2) - (z_RF : RatFunc ℚ) ^ (b ^ 2)) =
      ιPS (PowerSeries.X * normDiffSqSeries a b) := fun a b ↦ by
    rw [X_mul_normDiffSqSeries, map_sub, map_sub, map_pow, map_pow,
      show ((a : ℤ) ^ 2) = ((a ^ 2 : ℕ) : ℤ) by push_cast; rfl,
      show ((b : ℤ) ^ 2) = ((b ^ 2 : ℕ) : ℤ) by push_cast; rfl, hz_pow, hz_pow, hz_map]
  have hinv_cc : ∀ f : PowerSeries ℚ, PowerSeries.constantCoeff f ≠ 0 → (ιPS f)⁻¹ = ιPS f⁻¹ :=
    fun f hf ↦ inv_eq_of_mul_eq_one_right (by
      rw [← map_mul, PowerSeries.mul_inv_cancel _ hf, map_one])
  have hphi_map : ∀ a b : ℕ, 1 ≤ b → ratToPS (phiRat z_RF a b) = ιPS (phiSeries a b) :=
    fun a b hb ↦ by
      rw [phiRat, phiSeries_def, map_mul, map_div₀, map_prod, map_mul, map_mul, map_prod,
        hodd_ps a, hodd_ps b, map_mul, map_mul, mul_div_mul_left _ _ hX_ne, div_eq_mul_inv,
        hinv_cc _ (by rw [constantCoeff_normOddSeries]; positivity)]
      congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj; rw [map_div₀, hsq_ps a j, hsq_ps b j, map_mul, map_mul,
        mul_div_mul_left _ _ hX_ne, div_eq_mul_inv, map_mul, hinv_cc _ (by
          rw [constantCoeff_normDiffSqSeries]
          have : (j : ℚ) < b := Nat.cast_lt.mpr hj.2; nlinarith)]
  have hf_map : ∀ r a h : ℕ, ratToPS (fRat z_RF r a h) = ιPS (fRec phiSeries r a h) := by
    intro r a h; rw [fRat, ringHom_fPolyRec, fRec_eq_fPolyRec]
    induction h generalizing a with
    | zero => simp
    | succ h ih =>
      simp only [fPolyRec_succ, ih, hphi_map _ (h + 1) (Nat.succ_pos h), map_sub, map_mul]
  let s0 : PowerSeries ℚ := ((oneAddXUnit ^ (k : ℤ) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) -
    ((oneAddXUnit ^ (-(k : ℤ)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)
  obtain ⟨S', hS'⟩ : PowerSeries.X ^ m.1 ∣
      ∑ r ∈ Finset.range (m.1 + 1), fRec phiSeries r (m.1 + 1) m.1 * s0 ^ (2 * r) :=
    Finset.dvd_sum fun r hr ↦ by
      rw [Finset.mem_range] at hr
      have h1 := PowerSeries.X_pow_dvd_iff.mpr (PowerSeries.nat_le_order_iff.mp
        (fRec_phiSeries_order_ge (by omega : r ≤ m.1) (Nat.succ_pos m.1)))
      have hX0 : PowerSeries.X ∣ s0 := PowerSeries.X_dvd_iff.mpr (by simp [s0])
      exact dvd_trans (pow_dvd_pow PowerSeries.X (by omega : m.1 ≤ (m.1 - r) + 2 * r))
        (by rw [pow_add]; exact mul_dvd_mul h1 (pow_dvd_pow_of_dvd hX0 (2 * r)))
  let D : PowerSeries ℚ :=
    normOddSeries (m.1 + 1) * ∏ j ∈ Finset.Icc 1 m.1, normDiffSqSeries (m.1 + 1) j
  have hD_cc : PowerSeries.constantCoeff D ≠ 0 := by
    rw [map_mul, map_prod]; refine mul_ne_zero (by rw [constantCoeff_normOddSeries]; positivity)
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    rw [Finset.mem_Icc] at hj; rw [constantCoeff_normDiffSqSeries]
    have : (j : ℚ) < (m.1 + 1 : ℕ) := Nat.cast_lt.mpr (by omega); nlinarith
  refine ⟨normOddSeries k * S' * D⁻¹, ?_⟩
  rw [withflhr_L_inv z_RF k (fun a ↦ unit_odd_ne_zero (ratFunc_X_pow_ne_one (by omega)))
      (fun j i hji ↦ unit_pow_sub_ne_zero (Nat.pow_lt_pow_left (Nat.add_lt_add_right hji 1)
        (by decide)) (ratFunc_X_pow_ne_one (by
          have := Nat.pow_lt_pow_left (Nat.add_lt_add_right hji 1) (by decide : 2 ≠ 0); omega))) m,
    map_div₀, map_mul, map_mul, map_sum, map_prod, hodd_ps k, hodd_ps (m.1 + 1)]
  have hsum_eq : (∑ r ∈ Finset.range (m.1 + 1), ratToPS (fRat z_RF r (m.1 + 1) m.1 *
      ((z_RF : RatFunc ℚ) ^ k - ((z_RF⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ k) ^ (2 * r))) =
      ιPS (PowerSeries.X ^ m.1 * S') := by
    rw [← hS', map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, hf_map, map_pow, map_sub, map_pow, map_pow, hz_map, hz_inv,
      map_mul, map_pow, map_sub, hz_pow, hz_neg_pow]
  have hden_eq : ιPS (PowerSeries.X * normOddSeries (m.1 + 1)) *
      ∏ j ∈ Finset.Icc 1 m.1, ratToPS ((z_RF : _) ^ ((m.1 + 1) ^ 2) - (z_RF : _) ^ (j ^ 2)) =
      ιPS (PowerSeries.X ^ (m.1 + 1) * D) := by
    have hp : (∏ j ∈ Finset.Icc 1 m.1,
        ratToPS ((z_RF : _) ^ ((m.1 + 1) ^ 2) - (z_RF : _) ^ (j ^ 2))) =
        ιPS (PowerSeries.X ^ m.1 * ∏ j ∈ Finset.Icc 1 m.1, normDiffSqSeries (m.1 + 1) j) := by
      have : (∏ j ∈ Finset.Icc 1 m.1, (PowerSeries.X * normDiffSqSeries (m.1 + 1) j)) =
          PowerSeries.X ^ m.1 * ∏ j ∈ Finset.Icc 1 m.1, normDiffSqSeries (m.1 + 1) j := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]; simp
      rw [← this, map_prod]; exact Finset.prod_congr rfl fun j _ ↦ hsq_ps (m.1 + 1) j
    rw [hp, ← map_mul]; congr 1; dsimp only [D]; ring
  rw [hsum_eq, hden_eq,
    show ιPS (PowerSeries.X * normOddSeries k) * ιPS (PowerSeries.X ^ m.1 * S') =
      ιPS (PowerSeries.X ^ (m.1 + 1)) * ιPS (normOddSeries k * S') by
      rw [← map_mul, ← map_mul]; congr 1; ring,
    map_mul ιPS (PowerSeries.X ^ (m.1 + 1)) D,
    mul_div_mul_left _ _ (by rw [map_pow]; exact pow_ne_zero _ hX_ne),
    div_eq_mul_inv, hinv_cc D hD_cc, ← map_mul]

/-- Main theorem (Proposition 4.4, `\label{inintbasis}`): solutions `c` to the cyclic prime
Vandermonde system lie in `ℤ[ζ]`. Holds over any field `K` and any `k : ℕ` (in particular for
`1 ≤ k ≤ p - 1` and `K = ℚ(ζ)` or `ℂ`). -/
theorem vandermonde_antidiag_system_mem_adjoin {K : Type*} [Field K] {p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (k : ℕ)
    (c : Fin ((p - 1) / 2) → K)
    (hc : ∀ m : Fin ((p - 1) / 2), ∑ l : Fin ((p - 1) / 2),
      (ζ ^ (2 * (m.1 + 1)) - ζ ^ (-(2 * (m.1 + 1)) : ℤ)) * ζ ^ (l.1 * (m.1 + 1) ^ 2) * c l =
      ζ ^ (2 * k * (m.1 + 1)) - ζ ^ (-(2 * k * (m.1 + 1)) : ℤ)) :
    ∀ l, c l ∈ Algebra.adjoin ℤ ({ζ} : Set K) := by
  let n := (p - 1) / 2; have hn2 : 2 * n + 1 = p := by obtain ⟨t, rfl⟩ := hp_odd; omega
  let ζu : Kˣ := Units.mk0 ζ (hζ.ne_zero hp.ne_zero)
  let z_RF : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hndvd4 : ∀ m : Fin n, ¬ p ∣ 4 * (m.1 + 1) := fun m hd ↦ by
    have hcop : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)); obtain ⟨t, rfl⟩ := hp_odd; omega
    have := Nat.le_of_dvd (Nat.succ_pos _) (hcop.dvd_of_dvd_mul_left hd); omega
  have hndvd_sq : ∀ j m : Fin n, j < m → ¬ p ∣ (m.1 + 1) ^ 2 - (j.1 + 1) ^ 2 := fun j m hjm hd ↦ by
    have hfac : (m.1 + 1) ^ 2 - (j.1 + 1) ^ 2 = (m.1 - j.1) * (m.1 + j.1 + 2) := by
      zify [Nat.le_of_lt hjm, Nat.pow_le_pow_left (Nat.add_le_add_right (le_of_lt hjm) 1) 2]; ring
    rw [hfac, hp.dvd_mul] at hd; rcases hd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  have hodd_nz_K : ∀ m : Fin n,
      (ζu : K) ^ (2 * (m.1 + 1)) - ((ζu⁻¹ : Kˣ) : K) ^ (2 * (m.1 + 1)) ≠ 0 := fun m ↦
    unit_odd_ne_zero fun hpow ↦ hndvd4 m (by
      rw [show 4 * (m.1 + 1) = 2 * (2 * (m.1 + 1)) by ring]; exact hζ.dvd_of_pow_eq_one _ hpow)
  have hx_inj_K : ∀ j m : Fin n, j < m → xVec ζu n m - xVec ζu n j ≠ 0 := fun j m hjm ↦
    unit_pow_sub_ne_zero (Nat.pow_lt_pow_left (Nat.add_lt_add_right hjm 1) (by decide)) fun hpow ↦
      hndvd_sq j m hjm (hζ.dvd_of_pow_eq_one _ hpow)
  have hMc : Matrix.vandermonde (xVec ζu n) *ᵥ c = epsVec ζu k n := by
    ext m; rw [Matrix.mulVec, dotProduct]
    have hmul : (ζ ^ (2 * (m.1 + 1)) - ζ⁻¹ ^ (2 * (m.1 + 1))) *
        ∑ l : Fin n, (xVec ζu n m) ^ l.1 * c l =
        ζ ^ (2 * k * (m.1 + 1)) - ζ⁻¹ ^ (2 * k * (m.1 + 1)) := by
      rw [Finset.mul_sum]; convert hc m using 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [zpow_neg, inv_pow]; norm_cast
        simp only [xVec, ζu, Units.val_mk0, ← pow_mul, mul_comm ((m.1 + 1) ^ 2) l.1]; ring
      · rw [zpow_neg, inv_pow]; norm_cast
    exact eq_div_of_mul_eq (hodd_nz_K m) (mul_comm (∑ l, (xVec ζu n m) ^ l.1 * c l) _ ▸ hmul)
  have hc_eq : c = (vdmU (xVec ζu n))⁻¹ *ᵥ ((vdmL (xVec ζu n))⁻¹ *ᵥ epsVec ζu k n) := by
    have hL : (vdmU (xVec ζu n)) *ᵥ c = (vdmL (xVec ζu n))⁻¹ *ᵥ epsVec ζu k n := by
      rw [← hMc, vandermonde_eq_vdmL_mul_vdmU, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        vdmL_inv_eq_vdmInvPrefix hx_inj_K, vdmInvPrefix_mul_vdmL hx_inj_K, Matrix.one_mul]
    rw [← hL, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by
      rw [vdmU_det_eq_one]; exact isUnit_one), Matrix.one_mulVec]
  have hRF_ne : ∀ {d}, d ∈ denomMonoid p → intPolyToRatFunc d ≠ 0 := denom_map_ne_zero _
    (by simpa [intPolyToRatFunc_X] using RatFunc.X_ne_zero)
    (fun a ha _ ↦ by simpa [intPolyToRatFunc_X] using ratFunc_X_pow_ne_one ha)
  have hK_ne : ∀ {d}, d ∈ denomMonoid p → Polynomial.aeval ζ d ≠ 0 := denom_map_ne_zero _
    (by simpa using hζ.ne_zero hp.ne_zero)
    (fun a _ hndvd h0 ↦ hndvd (hζ.dvd_of_pow_eq_one a (by simpa using h0)))
  let Good (x : RatFunc ℚ) (y : K) : Prop := ∃ P : Polynomial ℤ, ∃ d ∈ denomMonoid p,
    x = intPolyToRatFunc P / intPolyToRatFunc d ∧ y = Polynomial.aeval ζ P / Polynomial.aeval ζ d
  have hgood_prefix : ∀ t : ℕ, ∀ m : Fin n,
      Good ((vdmInvPrefix (xVec z_RF n) t *ᵥ epsVec z_RF k n) m)
        ((vdmInvPrefix (xVec ζu n) t *ᵥ epsVec ζu k n) m) := fun t ↦ by
    induction t with
    | zero =>
      intro m; simp only [vdmInvPrefix, Matrix.one_mulVec, epsVec]
      refine ⟨(Polynomial.X ^ (4 * k * (m.1 + 1)) - 1) * Polynomial.X ^ (2 * (m.1 + 1)),
        Polynomial.X ^ (2 * k * (m.1 + 1)) * (Polynomial.X ^ (4 * (m.1 + 1)) - 1),
        (denomMonoid p).mul_mem
          ((denomMonoid p).pow_mem (Submonoid.subset_closure (Or.inl rfl)) _)
          (Submonoid.subset_closure (Or.inr ⟨4 * (m.1 + 1), by omega, hndvd4 m, rfl⟩)), ?_, ?_⟩
      · simpa [z_RF, map_mul, map_sub, map_pow, intPolyToRatFunc_X, map_one,
          show k * (2 * (m.1 + 1)) = 2 * k * (m.1 + 1) by ring,
          show 2 * k * (2 * (m.1 + 1)) = 4 * k * (m.1 + 1) by ring,
          show 2 * (2 * (m.1 + 1)) = 4 * (m.1 + 1) by ring] using
          eps_div_eq (z := (RatFunc.X : RatFunc ℚ)) (k := k) (a := 2 * (m.1 + 1)) RatFunc.X_ne_zero
            (unit_odd_ne_zero (z := z_RF) (ratFunc_X_pow_ne_one (by omega)))
            (sub_ne_zero.mpr (ratFunc_X_pow_ne_one (by omega)))
      · simpa [ζu, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one,
          show k * (2 * (m.1 + 1)) = 2 * k * (m.1 + 1) by ring,
          show 2 * k * (2 * (m.1 + 1)) = 4 * k * (m.1 + 1) by ring,
          show 2 * (2 * (m.1 + 1)) = 4 * (m.1 + 1) by ring] using
          eps_div_eq (z := ζ) (k := k) (a := 2 * (m.1 + 1)) (hζ.ne_zero hp.ne_zero) (hodd_nz_K m)
            (sub_ne_zero.mpr fun h0 ↦ hndvd4 m (by
              rw [show 4 * (m.1 + 1) = 2 * (2 * (m.1 + 1)) by ring]
              exact hζ.dvd_of_pow_eq_one _ h0))
    | succ t ih =>
      intro m; rw [vdmInvPrefix, vdmInvPrefix]; split_ifs with ht
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, vdmDInv_mulVec, vdmDInv_mulVec, vdmNInv_mulVec, vdmNInv_mulVec]
        by_cases hmt : m ≤ ⟨t, ht⟩
        · simp only [ite_eq_left hmt]; exact ih m
        · simp only [ite_eq_right hmt]; have hlt : (⟨t, ht⟩ : Fin n) < m := lt_of_not_ge hmt
          have hpow_lt : (t + 1) ^ 2 < (m.1 + 1) ^ 2 :=
            Nat.pow_lt_pow_left (Nat.add_lt_add_right hlt 1) (by decide)
          obtain ⟨P₁, d₁, hd₁, hx₁, hy₁⟩ := ih m; obtain ⟨P₂, d₂, hd₂, hx₂, hy₂⟩ := ih ⟨t, ht⟩
          refine ⟨P₁ * d₂ - P₂ * d₁, Polynomial.X ^ ((t + 1) ^ 2) *
              (Polynomial.X ^ ((m.1 + 1) ^ 2 - (t + 1) ^ 2) - 1) * (d₁ * d₂),
            (denomMonoid p).mul_mem ((denomMonoid p).mul_mem
              ((denomMonoid p).pow_mem (Submonoid.subset_closure (Or.inl rfl)) _)
              (Submonoid.subset_closure (Or.inr ⟨_, Nat.sub_pos_of_lt hpow_lt,
                hndvd_sq ⟨t, ht⟩ m hlt, rfl⟩))) ((denomMonoid p).mul_mem hd₁ hd₂), ?_, ?_⟩
          · rw [hx₁, hx₂, div_sub_div _ _ (hRF_ne hd₁) (hRF_ne hd₂), inv_mul_eq_div, div_div]
            simp only [xVec, z_RF, Units.val_mk0, map_mul, map_sub, map_pow, intPolyToRatFunc_X,
              mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hpow_lt)]; ring
          · rw [hy₁, hy₂, div_sub_div _ _ (hK_ne hd₁) (hK_ne hd₂), inv_mul_eq_div, div_div]
            simp only [xVec, ζu, Units.val_mk0, map_mul, map_sub, map_pow, Polynomial.aeval_X,
              mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hpow_lt)]; ring
      · simpa using ih m
  have hdenom_spec : ∀ {d : Polynomial ℤ}, d ∈ denomMonoid p →
      ∃ e : ℕ, (shiftHom (d.map (Int.castRingHom ℚ))).order = e ∧
        ∃ u : (Algebra.adjoin ℤ ({ζ} : Set K))ˣ, Polynomial.aeval ζ d = (u : K) * (ζ - 1) ^ e := by
    let A := Algebra.adjoin ℤ ({ζ} : Set K); let ζA : A := ⟨ζ, Algebra.subset_adjoin rfl⟩
    have hζA : IsPrimitiveRoot ζA p := (IsPrimitiveRoot.iff_def ζA p).mpr ⟨
      Subtype.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
    have huζ : IsUnit ζA := ⟨⟨ζA, ζA ^ (p - 1),
      by rw [← pow_succ', Nat.sub_add_cancel hp.pos, hζA.pow_eq_one],
      by rw [← pow_succ, Nat.sub_add_cancel hp.pos, hζA.pow_eq_one]⟩, rfl⟩
    intro d hd; induction hd using Submonoid.closure_induction with
    | mem _ hx =>
      rcases hx with rfl | ⟨a, ha, hndvd, rfl⟩
      · refine ⟨0, ?_, huζ.unit, by simp [ζA]⟩; rw [Polynomial.map_X, shiftHom_X]
        exact PowerSeries.order_eq_nat.mpr ⟨by simp, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      · refine ⟨1, ?_, ?_⟩
        · rw [show shiftHom ((Polynomial.X ^ a - 1 : Polynomial ℤ).map (Int.castRingHom ℚ)) =
              (((1 + Polynomial.X : Polynomial ℚ) ^ a - 1 : Polynomial ℚ) : PowerSeries ℚ) by
              simp [shiftHom_X]]
          refine PowerSeries.order_eq_nat.mpr ⟨?_, fun i hi ↦ by rw [Nat.lt_one_iff.mp hi]; simp⟩
          rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow,
            ← Polynomial.C_1, Polynomial.coeff_C]; simp; omega
        · have hu := hζA.geom_sum_isUnit hp.two_le (hp.coprime_iff_not_dvd.mpr hndvd).symm
          exact ⟨hu.unit, by
            simpa [ζA, pow_one, hu.unit_spec] using (congrArg Subtype.val (geom_sum_mul ζA a)).symm⟩
    | one => exact ⟨0, by simp, 1, by simp⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨e₁, ho₁, u₁, ha₁⟩ := hx; obtain ⟨e₂, ho₂, u₂, ha₂⟩ := hy
      exact ⟨e₁ + e₂, by rw [Polynomial.map_mul, map_mul, PowerSeries.order_mul, ho₁, ho₂,
        ENat.natCast_add], u₁ * u₂, by
        simp only [map_mul, Units.val_mul, Subalgebra.coe_mul, pow_add, ha₁, ha₂]; ring⟩
  have hL_inv_mem : ∀ m : Fin n,
      ((vdmL (xVec ζu n))⁻¹ *ᵥ epsVec ζu k n) m ∈ Algebra.adjoin ℤ ({ζ} : Set K) := fun m ↦ by
    have hx_inj_RF : ∀ j i : Fin n, j < i → xVec z_RF n i - xVec z_RF n j ≠ 0 := fun j i hji ↦
      unit_pow_sub_ne_zero (Nat.pow_lt_pow_left (Nat.add_lt_add_right hji 1) (by decide))
        (ratFunc_X_pow_ne_one (by
          have := Nat.pow_lt_pow_left (Nat.add_lt_add_right hji 1) (by decide : 2 ≠ 0); omega))
    have hgood := hgood_prefix (n - 1) m
    rw [← vdmL_inv_eq_vdmInvPrefix hx_inj_RF, ← vdmL_inv_eq_vdmInvPrefix hx_inj_K] at hgood
    obtain ⟨P, d, hd, hPd, hval⟩ := hgood; obtain ⟨g, hg⟩ := ratToPS_L_inv_integral (n := n) k m
    obtain ⟨e, he_ord, u, hu_eq⟩ := hdenom_spec hd
    have hP_eq_dg : shiftHom (P.map (Int.castRingHom ℚ)) =
        shiftHom (d.map (Int.castRingHom ℚ)) * g := by
      let rps := RatFunc.liftRingHom phiPS phiPS_mem_nzd
      have hlift : ∀ Q : Polynomial ℤ, rps (intPolyToRatFunc Q) = algebraMap (PowerSeries ℚ)
          (FractionRing (PowerSeries ℚ)) (shiftHom (Q.map (Int.castRingHom ℚ))) :=
        fun Q ↦ by simp [rps, intPolyToRatFunc, RatFunc.liftRingHom_algebraMap, phiPS]
      have h1 := congrArg rps hPd; rw [hg, map_div₀, hlift P, hlift d] at h1
      have hd_nz : algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))
          (shiftHom (d.map (Int.castRingHom ℚ))) ≠ 0 := by
        rw [← hlift d]; exact (map_ne_zero_iff _ rps.injective).mpr (hRF_ne hd)
      exact IsFractionRing.injective (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) (by
        rw [map_mul, mul_comm, eq_div_iff hd_nz |>.mp h1])
    obtain ⟨Q, hQ⟩ := dvd_of_order_shiftHom_le (show (e : ℕ∞) ≤
      (shiftHom (P.map (Int.castRingHom ℚ))).order by
        rw [hP_eq_dg, PowerSeries.order_mul, he_ord]; exact le_self_add)
    rw [hval, hQ, map_mul, map_pow, map_sub, Polynomial.aeval_X, map_one, hu_eq,
      mul_comm ((u : Algebra.adjoin ℤ ({ζ} : Set K)) : K),
      mul_div_mul_left _ _ (pow_ne_zero e (sub_ne_zero.mpr (hζ.ne_one hp.one_lt))), div_eq_mul_inv,
      show ((u : Algebra.adjoin ℤ ({ζ} : Set K)) : K)⁻¹ =
        ((u⁻¹ : (Algebra.adjoin ℤ ({ζ} : Set K))ˣ) : K) from
        inv_eq_of_mul_eq_one_right (by exact_mod_cast congrArg Subtype.val u.mul_inv)]
    exact (Algebra.adjoin ℤ ({ζ} : Set K)).mul_mem
      (Polynomial.aeval_mem_adjoin_singleton ℤ ζ) ((u⁻¹ : _).1.2)
  intro l; rw [hc_eq, Matrix.mulVec, dotProduct]
  refine (Algebra.adjoin ℤ ({ζ} : Set K)).sum_mem fun m _ ↦
    (Algebra.adjoin ℤ ({ζ} : Set K)).mul_mem ?_ (hL_inv_mem m)
  have hsub : Algebra.adjoin ℤ (Set.range (xVec ζu n)) ≤ Algebra.adjoin ℤ ({ζ} : Set K) := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    exact (Algebra.adjoin ℤ ({ζ} : Set K)).pow_mem (Algebra.subset_adjoin rfl) _
  exact hsub (vdmU_inv_mem_adjoin (xVec ζu n) l m)

/-- Corollary of Proposition 4.4 (`\label{inintbasis}`): every `c l` is integral over `ℤ`. -/
theorem vandermonde_antidiag_system_integral {K : Type*} [Field K] {p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (k : ℕ)
    (c : Fin ((p - 1) / 2) → K)
    (hc : ∀ m : Fin ((p - 1) / 2), ∑ l : Fin ((p - 1) / 2),
      (ζ ^ (2 * (m.1 + 1)) - ζ ^ (-(2 * (m.1 + 1)) : ℤ)) * ζ ^ (l.1 * (m.1 + 1) ^ 2) * c l =
      ζ ^ (2 * k * (m.1 + 1)) - ζ ^ (-(2 * k * (m.1 + 1)) : ℤ)) :
    ∀ l, IsIntegral ℤ (c l) := fun l ↦ by
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_one hp.ne_zero, by simp [hζ.pow_eq_one]⟩
  exact Algebra.adjoin_induction (fun x hx ↦ hx ▸ hζ_int) (fun _ ↦ isIntegral_algebraMap)
    (fun _ _ _ _ ↦ IsIntegral.add) (fun _ _ _ _ ↦ IsIntegral.mul)
    (vandermonde_antidiag_system_mem_adjoin hp hp_odd hζ k c hc l)

end
end Papers.arxiv_2106_03247
