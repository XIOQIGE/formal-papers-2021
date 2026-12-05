module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Kharaghani, Sho Suda, Vlad Zaitsev,
   "On a class of optimal constant weight ternary codes", arXiv:2109.14995,
   https://arxiv.org/abs/2109.14995. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14995.Defs
public import Papers.arxiv_2109_14995.ProjectiveOA

import Mathlib.Algebra.Order.Star.Rat

/-!
# The KPS Balanced Weighing Matrix Family and `BW(19, 9, 4)`

This module constructs the infinite Kharaghani--Pender--Suda family of balanced weighing matrices
`BW(1 + 18 * ((9 ^ (m + 1) - 1) / 8), 9 ^ (m + 1), 4 * 9 ^ m)` for all `m : ℕ`, including
`BW(19, 9, 4)` at `m = 0`, together with the general matrix-to-symmetric-BIBD bridge
`isBalancedWeighingMatrix_of_abs_mul_transpose`.

## Main declarations

* `isBalancedWeighingMatrix_of_abs_mul_transpose`: matrix-theoretic criterion for a weighing
  matrix to be balanced.
* `v4Mul`, `qKPS_fun`, `Q_kps`, `D_kps`, `R_kps`, `R'_kps`: verified `V₄`-difference and integer
  generator matrices.
* `kpsSize`, `kpsOA`, `kpsBGW`, `kpsBlock`, `kpsBW`, `isWeighingMatrix_kpsBW`,
  `abs_kpsBW_mul_transpose`, `isBalancedWeighingMatrix_kpsBW`, `exists_kps_balancedWeighing`,
  `exists_bw_19_9_4`.

## Source correspondence

* `main.tex` (`arXiv:2109.14995`):
  * Section 4 (`main.tex:403, 418`): infinite family
    $BW(1 + 18 \cdot \frac{9^{m+1}-1}{8}, 9^{m+1}, 4 \cdot 9^m)$ and $BW(19, 9, 4)$ from
    Kharaghani--Pender--Suda (`\cite{KPS}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_14995

open Finset Function Matrix

section BalancedWeighingBridge

/-- Any `(0, ±1)` weighing matrix `W` of order `v ≥ 2` and weight `k` whose entrywise absolute
value matrix `A` satisfies `A * Aᵀ = (k - l) • 1 + l • J` (`0 < l < k`) is a balanced weighing
matrix `BW(v, k, l)`. -/
theorem isBalancedWeighingMatrix_of_abs_mul_transpose {v k l : ℕ} (hv : 2 ≤ v) (hl0 : 0 < l)
    (hlk : l < k) {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsWeighingMatrix W k)
    (habs : (Matrix.of fun i j ↦ |W i j|) * (Matrix.of fun i j ↦ |W i j|)ᵀ =
      ((k - l : ℕ) : ℤ) • (1 : Matrix (Fin v) (Fin v) ℤ) +
        (l : ℤ) • Matrix.of fun _ _ ↦ 1) :
    IsBalancedWeighingMatrix v k l W := by
  have h01 : ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1 :=
    isZeroOneNegOneMatrix_iff.mp hW.zeroOneNegOne
  have hsum_abs : ∀ u : Fin v → ℤ, (∀ j, u j = 0 ∨ u j = 1 ∨ u j = -1) → hammingNorm u = k →
      ∑ j : Fin v, |u j| = (k : ℤ) := fun u hu hnorm ↦ by
    have hk : (hammingNorm u : ℤ) = k := by exact_mod_cast hnorm
    rw [← hk, hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hu j with h | h | h <;> simp [h]
  have hrow_abs : ∀ i : Fin v, ∑ j : Fin v, |W i j| = (k : ℤ) :=
    fun i ↦ hsum_abs (W i) (h01 i) (hW.row_hammingNorm_eq i)
  have hcol_abs : ∀ j : Fin v, ∑ i : Fin v, |W i j| = (k : ℤ) :=
    fun j ↦ hsum_abs (fun i ↦ W i j) (fun i ↦ h01 i j) (hW.col_hammingNorm_eq j)
  let M : Matrix (Fin v) (Fin v) ℚ := Matrix.of fun i j ↦ (|W i j| : ℚ)
  let J : Matrix (Fin v) (Fin v) ℚ := Matrix.of fun _ _ ↦ 1
  have hMJ : M * J = (k : ℚ) • J := by
    ext i j
    simp only [M, J, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact_mod_cast hrow_abs i
  have hJM : J * M = (k : ℚ) • J := by
    ext i j
    simp only [M, J, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
      mul_one]
    exact_mod_cast hcol_abs j
  have hMtJ : Mᵀ * J = (k : ℚ) • J := by
    ext i j
    simp only [M, J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one,
      Matrix.smul_apply, smul_eq_mul]
    exact_mod_cast hcol_abs i
  have hJJ : J * J = (v : ℚ) • J := by ext i j; simp [J, Matrix.mul_apply]
  let kl : ℚ := (k : ℚ) - (l : ℚ)
  have hMMt : M * Mᵀ = kl • (1 : Matrix (Fin v) (Fin v) ℚ) + (l : ℚ) • J := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun habs i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Int.cast_sum,
      Int.cast_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_sub hlk.le] at h
    simpa [M, J, kl, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
  have hk2 : (k : ℚ) ^ 2 = kl + (l : ℚ) * (v : ℚ) := by
    have hlhs : (M * Mᵀ) * J = (k : ℚ) ^ 2 • J := by
      rw [Matrix.mul_assoc, hMtJ, Matrix.mul_smul, hMJ, smul_smul, ← sq]
    have hrhs : (kl • (1 : Matrix (Fin v) (Fin v) ℚ) + (l : ℚ) • J) * J =
        (kl + (l : ℚ) * (v : ℚ)) • J := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hJJ, smul_smul,
        ← add_smul]
    rw [hMMt, hrhs] at hlhs
    simpa [J] using (congrFun (congrFun hlhs ⟨0, by omega⟩) ⟨0, by omega⟩).symm
  let C : Matrix (Fin v) (Fin v) ℚ := kl • (1 : Matrix (Fin v) (Fin v) ℚ) + (l : ℚ) • J
  let B : Matrix (Fin v) (Fin v) ℚ :=
    kl⁻¹ • (1 : Matrix (Fin v) (Fin v) ℚ) - ((l : ℚ) / (kl * (k : ℚ) ^ 2)) • J
  have hkl_ne : kl ≠ 0 := by
    have : (l : ℚ) < (k : ℚ) := by exact_mod_cast hlk
    linarith
  have hk_ne : (k : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (k : ℚ) := by exact_mod_cast lt_trans hl0 hlk
    exact ne_of_gt this
  have hCB : C * B = 1 := by
    have h1 : C * B = (kl * kl⁻¹) • (1 : Matrix (Fin v) (Fin v) ℚ) +
        (-(kl * ((l : ℚ) / (kl * (k : ℚ) ^ 2))) + (l : ℚ) * kl⁻¹ -
          (l : ℚ) * ((l : ℚ) / (kl * (k : ℚ) ^ 2)) * (v : ℚ)) • J := by
      dsimp only [C, B]
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hJJ, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hcoeffJ : -(kl * ((l : ℚ) / (kl * (k : ℚ) ^ 2))) + (l : ℚ) * kl⁻¹ -
        (l : ℚ) * ((l : ℚ) / (kl * (k : ℚ) ^ 2)) * (v : ℚ) = 0 := by
      field_simp [hkl_ne, hk_ne]; linear_combination (l : ℚ) * hk2
    rw [h1, mul_inv_cancel₀ hkl_ne, one_smul, hcoeffJ, zero_smul, add_zero]
  have hBC : B * C = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin v))).mp hCB
  have hMtBM : (Mᵀ * B) * M = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin v))).mp
      (by rw [← Matrix.mul_assoc, hMMt]; exact hCB)
  have hBM : B * M = M * B := by
    dsimp only [B]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hJM, hMJ]
  have hMtM : Mᵀ * M = C := by
    calc Mᵀ * M = (Mᵀ * M) * 1 := (Matrix.mul_one _).symm
      _ = (Mᵀ * M) * (B * C) := by rw [hBC]
      _ = (Mᵀ * (M * B)) * C := by simp only [Matrix.mul_assoc]
      _ = (Mᵀ * (B * M)) * C := by rw [hBM]
      _ = ((Mᵀ * B) * M) * C := by simp only [Matrix.mul_assoc]
      _ = 1 * C := by rw [hMtBM]
      _ = C := Matrix.one_mul C
  have hinj : Function.Injective (rowSupport W) := by
    intro i₁ i₂ heq
    by_contra hne
    have h := congrFun (congrFun habs i₁) i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte, smul_eq_mul, mul_zero, zero_add,
      mul_one] at h
    have hinter : (∑ j : Fin v, |W i₁ j| * |W i₂ j|) =
        ((rowSupport W i₁ ∩ rowSupport W i₂).card : ℤ) := by
      rw [card_inter_rowSupport_eq_commonSupport, commonSupport_def, Finset.card_filter,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases h01 i₁ j with h1 | h1 | h1 <;> rcases h01 i₂ j with h2 | h2 | h2 <;> simp [h1, h2]
    rw [hinter] at h
    have hcard_l : (rowSupport W i₁ ∩ rowSupport W i₂).card = l := by exact_mod_cast h
    rw [heq, Finset.inter_self, card_rowSupport_eq_hammingNorm, hW.row_hammingNorm_eq] at hcard_l
    omega
  rw [isBalancedWeighingMatrix_iff]
  refine ⟨hW, hv, Finset.isSymmetricBIBD_iff.mpr ⟨Finset.isBIBD_iff.mpr ?_, ?_⟩⟩
  · refine ⟨Fintype.card_fin v, hl0, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
    · rcases Finset.mem_image.mp hβ with ⟨i, -, rfl⟩
      rw [card_rowSupport_eq_hammingNorm, hW.row_hammingNorm_eq]
    · obtain ⟨j₁, j₂, hj, rfl⟩ := Finset.card_eq_two.mp hT
      have hfilt : (Finset.univ.image (rowSupport W)).filter ({j₁, j₂} ⊆ ·) =
          (Finset.univ.filter fun i : Fin v ↦
            j₁ ∈ rowSupport W i ∧ j₂ ∈ rowSupport W i).image (rowSupport W) := by
        ext β
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        constructor
        · rintro ⟨⟨i, rfl⟩, h1, h2⟩; exact ⟨i, ⟨h1, h2⟩, rfl⟩
        · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨i, rfl⟩, h1, h2⟩
      rw [hfilt, Finset.card_image_of_injective _ hinj]
      have hmt := congrFun (congrFun hMtM j₁) j₂
      simp only [C, M, J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hj, ↓reduceIte, smul_eq_mul,
        mul_zero, zero_add, mul_one] at hmt
      have hsum : (∑ i : Fin v, (|W i j₁| : ℚ) * (|W i j₂| : ℚ)) =
          ((Finset.univ.filter fun i : Fin v ↦
            j₁ ∈ rowSupport W i ∧ j₂ ∈ rowSupport W i).card : ℚ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [mem_rowSupport_iff]
        rcases h01 i j₁ with h1 | h1 | h1 <;> rcases h01 i j₂ with h2 | h2 | h2 <;> simp [h1, h2]
      rw [hsum] at hmt
      exact_mod_cast hmt
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

end BalancedWeighingBridge

section KPSGenerators

/-- Group multiplication in the Klein four-group `Bool × Bool` (coordinatewise `xor`). -/
def v4Mul (a b : Bool × Bool) : Bool × Bool :=
  (xor a.1 b.1, xor a.2 b.2)

/-- Definitional unfolding of `v4Mul`. -/
theorem v4Mul_def (a b : Bool × Bool) : v4Mul a b = (xor a.1 b.1, xor a.2 b.2) := by
  rw [v4Mul.eq_1]

@[simp]
theorem v4Mul_self (a : Bool × Bool) : v4Mul a a = (false, false) := by
  rw [v4Mul_def]; rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

@[simp]
theorem v4Mul_false_left (a : Bool × Bool) : v4Mul (false, false) a = a := by
  rw [v4Mul_def]; rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

@[simp]
theorem v4Mul_false_right (a : Bool × Bool) : v4Mul a (false, false) = a := by
  rw [v4Mul_def]; rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

private lemma v4Mul_comm (a b : Bool × Bool) : v4Mul a b = v4Mul b a := by
  rw [v4Mul_def, v4Mul_def]; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private lemma v4Mul_eq_iff (a b g : Bool × Bool) : v4Mul a b = g ↔ b = v4Mul a g := by
  rw [v4Mul_def, v4Mul_def]; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  rcases g with ⟨g1, g2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases g1 <;>
    cases g2 <;> decide

/-- Difference-matrix profile on `Fin 3 × Fin 3` valued in `Option (Bool × Bool)` for `Q_kps`. -/
def qKPS_fun (z : Fin 3 × Fin 3) : Option (Bool × Bool) :=
  if z.1 = 0 ∧ z.2 = 0 then none
  else if z.2 = 0 then some (false, false)
  else if z.1 = 0 then some (true, false)
  else if z.1 = z.2 then some (false, true)
  else some (true, true)

/-- Definitional unfolding of `qKPS_fun`. -/
theorem qKPS_fun_def (z : Fin 3 × Fin 3) :
    qKPS_fun z =
      if z.1 = 0 ∧ z.2 = 0 then none
      else if z.2 = 0 then some (false, false)
      else if z.1 = 0 then some (true, false)
      else if z.1 = z.2 then some (false, true)
      else some (true, true) := by
  rw [qKPS_fun.eq_1]

/-- `9 × 9` generalized Hadamard/weighing core `Q_kps` over `Option (Bool × Bool)`. -/
def Q_kps : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (Option (Bool × Bool)) :=
  Matrix.of fun x y ↦ qKPS_fun (y - x)

/-- Entry evaluation of `Q_kps`. -/
@[simp]
theorem Q_kps_apply (x y : Fin 3 × Fin 3) : Q_kps x y = qKPS_fun (y - x) := by
  rw [Q_kps.eq_1]; rfl

private lemma qKPS_fun_count (g : Bool × Bool) :
    (Finset.univ.filter fun z : Fin 3 × Fin 3 ↦ qKPS_fun z = some g).card = 2 := by
  simp_rw [qKPS_fun_def]; revert g; decide

private lemma qKPS_fun_diff_count {d : Fin 3 × Fin 3} (hd : d ≠ 0) (g : Bool × Bool) :
    (Finset.univ.filter fun z : Fin 3 × Fin 3 ↦
      ∃ a b, qKPS_fun z = some a ∧ qKPS_fun (z + d) = some b ∧ v4Mul a b = g).card =
      if g = (false, false) then 1 else 2 := by
  simp_rw [qKPS_fun_def, v4Mul_def]; revert d hd g; decide

/-- Each row of `Q_kps` contains every element `g : Bool × Bool` exactly twice. -/
theorem Q_kps_row_count (x : Fin 3 × Fin 3) (g : Bool × Bool) :
    (Finset.univ.filter fun y : Fin 3 × Fin 3 ↦ Q_kps x y = some g).card = 2 := by
  rw [← qKPS_fun_count g]
  refine Finset.card_bij (fun y _ ↦ y - x)
    (fun y hy ↦ by simpa [Q_kps_apply] using hy)
    (fun _ _ _ _ heq ↦ sub_left_injective heq)
    (fun z hz ↦ ⟨z + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [Q_kps_apply] using (Finset.mem_filter.mp hz).2⟩, add_sub_cancel_right z x⟩)

/-- Each row of `Q_kps` has `8` non-`none` entries. -/
theorem Q_kps_row_isSome (x : Fin 3 × Fin 3) :
    (Finset.univ.filter fun y : Fin 3 × Fin 3 ↦ (Q_kps x y).isSome).card = 8 := by
  have hpart : (Finset.univ.filter fun y : Fin 3 × Fin 3 ↦ (Q_kps x y).isSome) =
      (Finset.univ : Finset (Bool × Bool)).biUnion
        (fun g ↦ Finset.univ.filter fun y : Fin 3 × Fin 3 ↦ Q_kps x y = some g) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Option.isSome_iff_exists]
  rw [hpart, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun g _ ↦ Q_kps_row_count x g]; decide
  · intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2
    exact hne (Option.some.inj (hy1.2.symm.trans hy2.2))

/-- For distinct rows `x₁ ≠ x₂` of `Q_kps`, the count of columns `y` where `Q_kps x₁ y = some a`,
`Q_kps x₂ y = some b`, and `v4Mul a b = g` is `1` when `g = (false, false)` and `2` otherwise. -/
theorem Q_kps_row_pair_count {x₁ x₂ : Fin 3 × Fin 3} (hx : x₁ ≠ x₂) (g : Bool × Bool) :
    (Finset.univ.filter fun y : Fin 3 × Fin 3 ↦
      ∃ a b, Q_kps x₁ y = some a ∧ Q_kps x₂ y = some b ∧ v4Mul a b = g).card =
      if g = (false, false) then 1 else 2 := by
  rw [← qKPS_fun_diff_count (sub_ne_zero.mpr hx) g]
  refine Finset.card_bij (fun y _ ↦ y - x₁) ?_ (fun _ _ _ _ heq ↦ sub_left_injective heq) ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q_kps_apply] at hy ⊢
    rcases hy with ⟨a, b, ha, hb, hab⟩
    exact ⟨a, b, ha, by rwa [show y - x₁ + (x₁ - x₂) = y - x₂ by abel], hab⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨a, b, ha, hb, hab⟩
    refine ⟨z + x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b,
      by simpa [Q_kps_apply] using ha,
      by simpa [Q_kps_apply, show z + x₁ - x₂ = z + (x₁ - x₂) by abel] using hb, hab⟩,
      add_sub_cancel_right z x₁⟩

/-- Equivalence between `Fin 9` and `Fin 3 × Fin 3` in row-major order `i.1 * 3 + i.2`. -/
def eFin9 : Fin 9 ≃ Fin 3 × Fin 3 where
  toFun k := (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)
  invFun x := ⟨x.1.val * 3 + x.2.val, by omega⟩
  left_inv k := by ext; dsimp; omega
  right_inv x := by ext <;> dsimp <;> omega

@[simp]
theorem eFin9_apply (k : Fin 9) :
    eFin9 k = (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩) := by
  rw [eFin9.eq_1]; rfl

@[simp]
theorem eFin9_symm_apply (x : Fin 3 × Fin 3) :
    eFin9.symm x = ⟨x.1.val * 3 + x.2.val, by omega⟩ := by
  rw [eFin9.eq_1]; rfl

private def vecOf9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℤ) (k : Fin 9) : ℤ :=
  match k.val with
  | 0 => a0 | 1 => a1 | 2 => a2
  | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | _ => a8

private def uB : Fin 9 → ℤ := vecOf9 1 1 0 0 0 (-1) 0 0 (-1)
private def uE : Fin 9 → ℤ := vecOf9 (-1) 1 0 1 (-1) 0 0 0 0
private def uBp : Fin 9 → ℤ := vecOf9 1 (-1) 0 (-1) 1 0 0 0 0
private def uEp : Fin 9 → ℤ := vecOf9 (-1) (-1) 0 0 0 1 (-1) (-1) 0
private def uBpp : Fin 9 → ℤ := vecOf9 0 0 (-1) 0 0 (-1) (-1) (-1) 1
private def uEpp : Fin 9 → ℤ := vecOf9 0 0 1 (-1) (-1) 0 0 0 1

private def makeMat (u : Fin 9 → ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j ↦ u (eFin9.symm (eFin9 j - eFin9 i))

/-- Derived KPS generator matrix `D_kps : Matrix (Fin 9) (Fin 18) ℤ = [B | E]`. -/
def D_kps : Matrix (Fin 9) (Fin 18) ℤ :=
  Matrix.of fun i j ↦
    if h : j.val < 9 then makeMat uB i ⟨j.val, h⟩ else makeMat uE i ⟨j.val - 9, by omega⟩

/-- First residual KPS generator matrix `R_kps : Matrix (Fin 10) (Fin 18) ℤ`. -/
def R_kps : Matrix (Fin 10) (Fin 18) ℤ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val < 9 then 1 else 0)
    else if h : j.val < 9 then makeMat uBp ⟨i.val - 1, by omega⟩ ⟨j.val, h⟩
    else makeMat uEp ⟨i.val - 1, by omega⟩ ⟨j.val - 9, by omega⟩

/-- Second residual KPS generator matrix `R'_kps : Matrix (Fin 10) (Fin 18) ℤ`. -/
def R'_kps : Matrix (Fin 10) (Fin 18) ℤ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val < 9 then 0 else 1)
    else if h : j.val < 9 then makeMat uBpp ⟨i.val - 1, by omega⟩ ⟨j.val, h⟩
    else makeMat uEpp ⟨i.val - 1, by omega⟩ ⟨j.val - 9, by omega⟩

/-- `D_kps` is a `(0, ±1)`-matrix. -/
theorem D_kps_zeroOneNegOne : IsZeroOneNegOneMatrix D_kps := by
  rw [isZeroOneNegOneMatrix_iff]; dsimp [D_kps, makeMat, uB, uE, vecOf9, eFin9]; decide

/-- `R_kps` is a `(0, ±1)`-matrix. -/
theorem R_kps_zeroOneNegOne : IsZeroOneNegOneMatrix R_kps := by
  rw [isZeroOneNegOneMatrix_iff]; dsimp [R_kps, makeMat, uBp, uEp, vecOf9, eFin9]; decide

/-- `R'_kps` is a `(0, ±1)`-matrix. -/
theorem R'_kps_zeroOneNegOne : IsZeroOneNegOneMatrix R'_kps := by
  rw [isZeroOneNegOneMatrix_iff]; dsimp [R'_kps, makeMat, uBpp, uEpp, vecOf9, eFin9]; decide

/-- `R_kps * R_kpsᵀ = 9 • 1`. -/
theorem R_kps_mul_transpose :
    R_kps * R_kpsᵀ = (9 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  dsimp [R_kps, makeMat, uBp, uEp, vecOf9, eFin9]; revert i j; decide

/-- `R'_kps * R'_kpsᵀ = 9 • 1`. -/
theorem R'_kps_mul_transpose :
    R'_kps * R'_kpsᵀ = (9 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  dsimp [R'_kps, makeMat, uBpp, uEpp, vecOf9, eFin9]; revert i j; decide

/-- `D_kps * D_kpsᵀ = 9 • 1 - J`. -/
theorem D_kps_mul_transpose :
    D_kps * D_kpsᵀ = (9 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) - Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  dsimp [D_kps, makeMat, uB, uE, vecOf9, eFin9]; revert i j; decide

/-- `R_kps * D_kpsᵀ = 0`. -/
theorem R_kps_mul_D_kps_transpose : R_kps * D_kpsᵀ = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  dsimp [R_kps, D_kps, makeMat, uBp, uEp, uB, uE, vecOf9, eFin9]; revert i j; decide

/-- `R'_kps * D_kpsᵀ = 0`. -/
theorem R'_kps_mul_D_kps_transpose : R'_kps * D_kpsᵀ = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  dsimp [R'_kps, D_kps, makeMat, uBpp, uEpp, uB, uE, vecOf9, eFin9]; revert i j; decide

/-- `R_kps * R'_kpsᵀ = R'_kps * R_kpsᵀ` (symmetry of the cross product). -/
theorem R_kps_mul_R'_kps_transpose : R_kps * R'_kpsᵀ = R'_kps * R_kpsᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  dsimp [R_kps, R'_kps, makeMat, uBp, uEp, uBpp, uEpp, vecOf9, eFin9]; revert i j; decide

/-- `|R_kps| + |R'_kps| = J_{10, 18}` (disjoint supports partitioning all `10 × 18` positions). -/
theorem abs_R_kps_add_abs_R'_kps :
    (Matrix.of fun i j ↦ |R_kps i j|) + (Matrix.of fun i j ↦ |R'_kps i j|) =
      Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply]
  dsimp [R_kps, R'_kps, makeMat, uBp, uEp, uBpp, uEpp, vecOf9, eFin9]; revert i j; decide

/-- `|R_kps| * |R_kps|ᵀ = 5 • 1 + 4 • J`. -/
theorem abs_R_kps_mul_transpose :
    (Matrix.of fun i j ↦ |R_kps i j|) * (Matrix.of fun i j ↦ |R_kps i j|)ᵀ =
      (5 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) + (4 : ℤ) • Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  dsimp [R_kps, makeMat, uBp, uEp, vecOf9, eFin9]; revert i j; decide

/-- `|R'_kps| * |R'_kps|ᵀ = 5 • 1 + 4 • J`. -/
theorem abs_R'_kps_mul_transpose :
    (Matrix.of fun i j ↦ |R'_kps i j|) * (Matrix.of fun i j ↦ |R'_kps i j|)ᵀ =
      (5 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) + (4 : ℤ) • Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  dsimp [R'_kps, makeMat, uBpp, uEpp, vecOf9, eFin9]; revert i j; decide

/-- `|D_kps| * |D_kps|ᵀ = 5 • 1 + 3 • J`. -/
theorem abs_D_kps_mul_transpose :
    (Matrix.of fun i j ↦ |D_kps i j|) * (Matrix.of fun i j ↦ |D_kps i j|)ᵀ =
      (5 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) + (3 : ℤ) • Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  dsimp [D_kps, makeMat, uB, uE, vecOf9, eFin9]; revert i j; decide

/-- `|R_kps| * |D_kps|ᵀ = 4 • J`. -/
theorem abs_R_kps_mul_abs_D_kps_transpose :
    (Matrix.of fun i j ↦ |R_kps i j|) * (Matrix.of fun i j ↦ |D_kps i j|)ᵀ =
      (4 : ℤ) • Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  dsimp [R_kps, D_kps, makeMat, uBp, uEp, uB, uE, vecOf9, eFin9]; revert i j; decide

/-- `|R'_kps| * |D_kps|ᵀ = 4 • J`. -/
theorem abs_R'_kps_mul_abs_D_kps_transpose :
    (Matrix.of fun i j ↦ |R'_kps i j|) * (Matrix.of fun i j ↦ |D_kps i j|)ᵀ =
      (4 : ℤ) • Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  dsimp [R'_kps, D_kps, makeMat, uBpp, uEpp, uB, uE, vecOf9, eFin9]; revert i j; decide

/-- `|R_kps| * |R'_kps|ᵀ = 5 • J - 5 • 1`. -/
theorem abs_R_kps_mul_abs_R'_kps_transpose :
    (Matrix.of fun i j ↦ |R_kps i j|) * (Matrix.of fun i j ↦ |R'_kps i j|)ᵀ =
      (5 : ℤ) • (Matrix.of fun _ _ ↦ 1) - (5 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  dsimp [R_kps, R'_kps, makeMat, uBp, uEp, uBpp, uEpp, vecOf9, eFin9]; revert i j; decide

end KPSGenerators

section KPSFamilyConstruction

/-- Size parameter `(9 ^ (m + 1) - 1) / 8` of the KPS generalized weighing array `G_m`. -/
@[expose] def kpsSize (m : ℕ) : ℕ :=
  (9 ^ (m + 1) - 1) / 8

/-- Definitional unfolding of `kpsSize`. -/
theorem kpsSize_def (m : ℕ) : kpsSize m = (9 ^ (m + 1) - 1) / 8 := rfl

@[simp]
theorem kpsSize_zero : kpsSize 0 = 1 := by rw [kpsSize_def]; decide

private lemma eight_dvd_nine_pow_sub_one (m : ℕ) : 8 ∣ 9 ^ (m + 1) - 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨9 * t + 1, ?_⟩
    have h1 : 1 ≤ 9 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ']; omega

/-- `8 * kpsSize m + 1 = 9 ^ (m + 1)`. -/
theorem eight_mul_kpsSize_add_one (m : ℕ) : 8 * kpsSize m + 1 = 9 ^ (m + 1) := by
  rw [kpsSize_def, Nat.mul_div_cancel' (eight_dvd_nine_pow_sub_one m)]
  have h1 : 1 ≤ 9 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
  omega

/-- Positivity of `kpsSize m`. -/
theorem kpsSize_pos (m : ℕ) : 0 < kpsSize m := by
  have h := eight_mul_kpsSize_add_one m
  have h2 : 9 ^ 1 ≤ 9 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Additive recurrence `kpsSize (m + 1) = kpsSize m + 9 ^ (m + 1)`. -/
theorem kpsSize_succ (m : ℕ) : kpsSize (m + 1) = kpsSize m + 9 ^ (m + 1) := by
  have h1 := eight_mul_kpsSize_add_one m
  have h2 := eight_mul_kpsSize_add_one (m + 1)
  rw [pow_succ'] at h2; omega

/-- Multiplicative recurrence `kpsSize (m + 1) = 1 + 9 * kpsSize m`. -/
theorem kpsSize_succ' (m : ℕ) : kpsSize (m + 1) = 1 + 9 * kpsSize m := by
  rw [kpsSize_succ, ← eight_mul_kpsSize_add_one m]; omega

private lemma ten_mul_kpsSize_add_nine_pow (m : ℕ) :
    10 * kpsSize m + 9 ^ (m + 1) = 1 + 18 * kpsSize m := by
  rw [← eight_mul_kpsSize_add_one m]; omega

private lemma eight_mul_oa_agree_add_one (m : ℕ) : 8 * ((9 ^ m - 1) / 8) + 1 = 9 ^ m := by
  cases m with
  | zero => decide
  | succ k => exact eight_mul_kpsSize_add_one k

private lemma kpsSize_sub_oa_agree (m : ℕ) : kpsSize m - (9 ^ m - 1) / 8 = 9 ^ m := by
  cases m with
  | zero => rw [kpsSize_zero]; decide
  | succ k =>
    change kpsSize (k + 1) - kpsSize k = 9 ^ (k + 1)
    rw [kpsSize_succ, Nat.add_sub_cancel_left]

private lemma isPrimePow_nine : IsPrimePow 9 :=
  (by decide : Nat.Prime 3).isPrimePow.pow (by decide : 2 ≠ 0)

private lemma kpsOA_cols_eq (m : ℕ) : (9 ^ (m + 1) - 1) / (9 - 1) = kpsSize m := by
  rw [kpsSize_def]

private noncomputable def kpsOARaw (k : ℕ) :
    Matrix (Fin (9 ^ (k + 2))) (Fin ((9 ^ (k + 2) - 1) / (9 - 1))) (Fin 9) :=
  Classical.choose
    (exists_projective_orthogonal_array (p := 9) (m := k + 1) isPrimePow_nine (by omega))

private lemma kpsOARaw_row_agree (k : ℕ) {r₁ r₂ : Fin (9 ^ (k + 2))} (hr : r₁ ≠ r₂) :
    (Finset.univ.filter fun c ↦ kpsOARaw k r₁ c = kpsOARaw k r₂ c).card =
      (9 ^ (k + 1) - 1) / 8 := by
  have hspec := Classical.choose_spec
    (exists_projective_orthogonal_array (p := 9) (m := k + 1) isPrimePow_nine (by omega))
  have hagree : (Finset.univ.filter fun c ↦ kpsOARaw k r₁ c = kpsOARaw k r₂ c).card =
      (9 ^ (k + 1) - 1) / (9 - 1) := hspec.2 r₁ r₂ hr
  simpa [show (9 - 1 : ℕ) = 8 by decide] using hagree

/-- Orthogonal array `O_m` of size `9 ^ (m + 1) × kpsSize m` over `Fin 9` whose distinct rows
agree in `(9 ^ m - 1) / 8` columns. -/
noncomputable def kpsOA (m : ℕ) : Matrix (Fin (9 ^ (m + 1))) (Fin (kpsSize m)) (Fin 9) :=
  match m with
  | 0 => Matrix.of fun r _ ↦ r
  | k + 1 => Matrix.reindex (Equiv.refl _) (finCongr (kpsOA_cols_eq (k + 1))) (kpsOARaw k)

private lemma kpsOA_zero_apply (r : Fin (9 ^ 1)) (c : Fin (kpsSize 0)) : kpsOA 0 r c = r := by
  rw [kpsOA.eq_1]; rfl

private lemma kpsOA_succ_apply (k : ℕ) (r : Fin (9 ^ (k + 2))) (c : Fin (kpsSize (k + 1))) :
    kpsOA (k + 1) r c = kpsOARaw k r ((finCongr (kpsOA_cols_eq (k + 1))).symm c) := by
  rw [kpsOA.eq_2]; simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma kpsOA_row_agree (m : ℕ) {r₁ r₂ : Fin (9 ^ (m + 1))} (hr : r₁ ≠ r₂) :
    (Finset.univ.filter fun c ↦ kpsOA m r₁ c = kpsOA m r₂ c).card = (9 ^ m - 1) / 8 := by
  cases m with
  | zero =>
    have hzero : ((9 ^ 0 - 1) / 8 : ℕ) = 0 := by decide
    rw [hzero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _; simpa [kpsOA_zero_apply] using hr
  | succ k =>
    rw [← kpsOARaw_row_agree k hr]
    let e := finCongr (kpsOA_cols_eq (k + 1))
    refine Finset.card_bij (fun c _ ↦ e.symm c) ?_ (fun _ _ _ _ heq ↦ e.symm.injective heq) ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, kpsOA_succ_apply] at hc ⊢
      exact hc
    · intro c hc
      exact ⟨e c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [kpsOA_succ_apply, e] using (Finset.mem_filter.mp hc).2⟩, e.symm_apply_apply c⟩

private def unitEquivFin1 : Unit ≃ Fin 1 :=
  ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun i ↦ Subsingleton.elim _ i⟩

private def bgwRowEquiv (m : ℕ) :
    Fin (kpsSize m) ⊕ Fin (9 ^ (m + 1)) ≃ Fin (kpsSize (m + 1)) :=
  finSumFinEquiv.trans (finCongr (kpsSize_succ m).symm)

private def bgwColEquiv (m : ℕ) :
    Unit ⊕ Fin (kpsSize m) × Fin 9 ≃ Fin (kpsSize (m + 1)) :=
  (Equiv.sumCongr unitEquivFin1
    (finProdFinEquiv.trans (finCongr (mul_comm (kpsSize m) 9)))).trans
    (finSumFinEquiv.trans (finCongr (kpsSize_succ' m).symm))

private noncomputable def kpsBGWStep (m : ℕ)
    (G : Matrix (Fin (kpsSize m)) (Fin (kpsSize m)) (Option (Bool × Bool))) :
    Matrix (Fin (kpsSize m) ⊕ Fin (9 ^ (m + 1))) (Unit ⊕ Fin (kpsSize m) × Fin 9)
      (Option (Bool × Bool)) :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl _, Sum.inl () => none
    | Sum.inl i, Sum.inr (j, _) => G i j
    | Sum.inr _, Sum.inl () => some (false, false)
    | Sum.inr x, Sum.inr (j, y) => Q_kps (eFin9 (kpsOA m x j)) (eFin9 y)

private lemma kpsBGWStep_inl_inl (m : ℕ)
    (G : Matrix (Fin (kpsSize m)) (Fin (kpsSize m)) (Option (Bool × Bool)))
    (i : Fin (kpsSize m)) (u : Unit) :
    kpsBGWStep m G (Sum.inl i) (Sum.inl u) = none := by
  cases u; rw [kpsBGWStep.eq_1]; rfl

private lemma kpsBGWStep_inl_inr (m : ℕ)
    (G : Matrix (Fin (kpsSize m)) (Fin (kpsSize m)) (Option (Bool × Bool)))
    (i j : Fin (kpsSize m)) (y : Fin 9) :
    kpsBGWStep m G (Sum.inl i) (Sum.inr (j, y)) = G i j := by
  rw [kpsBGWStep.eq_1]; rfl

private lemma kpsBGWStep_inr_inl (m : ℕ)
    (G : Matrix (Fin (kpsSize m)) (Fin (kpsSize m)) (Option (Bool × Bool)))
    (x : Fin (9 ^ (m + 1))) (u : Unit) :
    kpsBGWStep m G (Sum.inr x) (Sum.inl u) = some (false, false) := by
  cases u; rw [kpsBGWStep.eq_1]; rfl

private lemma kpsBGWStep_inr_inr (m : ℕ)
    (G : Matrix (Fin (kpsSize m)) (Fin (kpsSize m)) (Option (Bool × Bool)))
    (x : Fin (9 ^ (m + 1))) (j : Fin (kpsSize m)) (y : Fin 9) :
    kpsBGWStep m G (Sum.inr x) (Sum.inr (j, y)) = Q_kps (eFin9 (kpsOA m x j)) (eFin9 y) := by
  rw [kpsBGWStep.eq_1]; rfl

/-- Recursive generalized weighing matrix `G_m` of order `(9 ^ (m + 1) - 1) / 8` over
`Option (Bool × Bool)`. -/
noncomputable def kpsBGW :
    ∀ m : ℕ, Matrix (Fin (kpsSize m)) (Fin (kpsSize m)) (Option (Bool × Bool))
  | 0 => Matrix.of fun _ _ ↦ some (false, false)
  | m + 1 => Matrix.reindex (bgwRowEquiv m) (bgwColEquiv m) (kpsBGWStep m (kpsBGW m))

private lemma kpsBGW_zero (i j : Fin (kpsSize 0)) :
    kpsBGW 0 i j = some (false, false) := by
  rw [kpsBGW.eq_1]; rfl

private lemma kpsBGW_succ_apply (m : ℕ)
    (r : Fin (kpsSize m) ⊕ Fin (9 ^ (m + 1))) (c : Unit ⊕ Fin (kpsSize m) × Fin 9) :
    kpsBGW (m + 1) (bgwRowEquiv m r) (bgwColEquiv m c) = kpsBGWStep m (kpsBGW m) r c := by
  rw [kpsBGW.eq_2]; simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter fun a ↦ p (e a)).card := by
  simp_rw [Finset.card_filter]; exact (Equiv.sum_comp e _).symm

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun a ↦ p (Sum.inl a)).card +
        (Finset.univ.filter fun b ↦ p (Sum.inr b)).card := by
  simp_rw [Finset.card_filter, Fintype.sum_sum_type]

private lemma sum_ite_eq_card_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a : α, if p a then 1 else 0) = (Finset.univ.filter p).card :=
  (Finset.card_filter p Finset.univ).symm

/-- Every row of `kpsBGW m` has exactly `9 ^ m` non-`none` (`some`) entries. -/
theorem kpsBGW_row_weight (m : ℕ) (i : Fin (kpsSize m)) :
    (Finset.univ.filter fun c ↦ (kpsBGW m i c).isSome).card = 9 ^ m := by
  induction m with
  | zero =>
    have htrue : ∀ c : Fin (kpsSize 0), (kpsBGW 0 i c).isSome = true := fun c ↦ by
      rw [kpsBGW_zero]; rfl
    simp [htrue]
  | succ m ih =>
    obtain ⟨r, rfl⟩ := (bgwRowEquiv m).surjective i
    rw [card_filter_equiv (bgwColEquiv m)]
    simp_rw [kpsBGW_succ_apply]
    rw [card_filter_sum]
    cases r with
    | inl i₀ =>
      have h0 : (Finset.univ.filter fun u : Unit ↦
          (kpsBGWStep m (kpsBGW m) (Sum.inl i₀) (Sum.inl u)).isSome).card = 0 := by
        simp [kpsBGWStep_inl_inl]
      rw [h0, zero_add]
      simp_rw [Finset.card_filter, Fintype.sum_prod_type, kpsBGWStep_inl_inr]
      have hinner : ∀ j : Fin (kpsSize m),
          (∑ _y : Fin 9, if (kpsBGW m i₀ j).isSome = true then 1 else 0) =
            if (kpsBGW m i₀ j).isSome then 9 else 0 := fun j ↦ by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
      simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
      have hfilt : (Finset.univ.filter fun j : Fin (kpsSize m) ↦ (kpsBGW m i₀ j).isSome) =
          Finset.univ.filter fun j : Fin (kpsSize m) ↦ (kpsBGW m i₀ j).isSome = true := by
        ext j; simp
      rw [hfilt, ih i₀, pow_succ]
    | inr x =>
      have h1 : (Finset.univ.filter fun u : Unit ↦
          (kpsBGWStep m (kpsBGW m) (Sum.inr x) (Sum.inl u)).isSome).card = 1 := by
        simp [kpsBGWStep_inr_inl]
      rw [h1]
      simp_rw [Finset.card_filter, Fintype.sum_prod_type, kpsBGWStep_inr_inr]
      have hinner : ∀ j : Fin (kpsSize m),
          (∑ y : Fin 9, if (Q_kps (eFin9 (kpsOA m x j)) (eFin9 y)).isSome = true
            then 1 else 0) = 8 := fun j ↦ by
        rw [sum_ite_eq_card_filter, ← Q_kps_row_isSome (eFin9 (kpsOA m x j))]
        exact (card_filter_equiv eFin9
          (fun y ↦ (Q_kps (eFin9 (kpsOA m x j)) y).isSome = true)).symm
      rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have hsz := eight_mul_kpsSize_add_one m; omega

private lemma qKPS_pair_same (s : Fin 9) (g : Bool × Bool) :
    (Finset.univ.filter fun y : Fin 9 ↦
      ∃ a b, Q_kps (eFin9 s) (eFin9 y) = some a ∧
        Q_kps (eFin9 s) (eFin9 y) = some b ∧ v4Mul a b = g).card =
      if g = (false, false) then 8 else 0 := by
  by_cases hg : g = (false, false)
  · subst hg
    simp only [↓reduceIte]
    rw [← Q_kps_row_isSome (eFin9 s), card_filter_equiv eFin9]
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    exact ⟨fun ⟨a, _, ha, _, _⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, a, ha, ha, v4Mul_self a⟩⟩
  · simp only [hg, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y _ ⟨a, b, ha, hb, hab⟩
    obtain rfl := Option.some.inj (ha.symm.trans hb)
    rw [v4Mul_self] at hab; exact hg hab.symm

private lemma qKPS_pair_ne {s₁ s₂ : Fin 9} (hs : s₁ ≠ s₂) (g : Bool × Bool) :
    (Finset.univ.filter fun y : Fin 9 ↦
      ∃ a b, Q_kps (eFin9 s₁) (eFin9 y) = some a ∧
        Q_kps (eFin9 s₂) (eFin9 y) = some b ∧ v4Mul a b = g).card =
      if g = (false, false) then 1 else 2 := by
  rw [← Q_kps_row_pair_count (eFin9.injective.ne hs) g]
  exact (card_filter_equiv eFin9 (fun y ↦
    ∃ a b, Q_kps (eFin9 s₁) y = some a ∧ Q_kps (eFin9 s₂) y = some b ∧ v4Mul a b = g)).symm

private lemma kps_left_opt_pair_card (opt : Option (Bool × Bool)) (s : Fin 9) (g : Bool × Bool) :
    (Finset.univ.filter fun y : Fin 9 ↦
      ∃ a b, opt = some a ∧ Q_kps (eFin9 s) (eFin9 y) = some b ∧ v4Mul a b = g).card =
      if opt.isSome then 2 else 0 := by
  cases opt with
  | none => simp
  | some a =>
    simp only [Option.isSome_some, ↓reduceIte]
    rw [← Q_kps_row_count (eFin9 s) (v4Mul a g), card_filter_equiv eFin9]
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, b, ha', hb, hab⟩ ↦ by
      obtain rfl := Option.some.inj ha'
      rwa [← (v4Mul_eq_iff a b g).mp hab],
      fun hb ↦ ⟨a, v4Mul a g, rfl, hb, (v4Mul_eq_iff a _ g).mpr rfl⟩⟩

private lemma kpsBGW_pair_card_symm {ι : Type*} [Fintype ι]
    (f₁ f₂ : ι → Option (Bool × Bool)) (g : Bool × Bool) :
    (Finset.univ.filter fun c ↦ ∃ a b, f₁ c = some a ∧ f₂ c = some b ∧ v4Mul a b = g).card =
      (Finset.univ.filter fun c ↦ ∃ a b, f₂ c = some a ∧ f₁ c = some b ∧ v4Mul a b = g).card := by
  congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, by rwa [v4Mul_comm]⟩,
    fun ⟨b, a, hb, ha, hba⟩ ↦ ⟨a, b, ha, hb, by rwa [v4Mul_comm]⟩⟩

private lemma kpsBGW_pair_inl_inr (m : ℕ) (a₁ : Fin (kpsSize m)) (x : Fin (9 ^ (m + 1)))
    (g : Bool × Bool) :
    (Finset.univ.filter fun c : Unit ⊕ Fin (kpsSize m) × Fin 9 ↦
      ∃ a b, kpsBGWStep m (kpsBGW m) (Sum.inl a₁) c = some a ∧
        kpsBGWStep m (kpsBGW m) (Sum.inr x) c = some b ∧ v4Mul a b = g).card = 2 * 9 ^ m := by
  rw [card_filter_sum]
  have h0 : (Finset.univ.filter fun u : Unit ↦
      ∃ a b, kpsBGWStep m (kpsBGW m) (Sum.inl a₁) (Sum.inl u) = some a ∧
        kpsBGWStep m (kpsBGW m) (Sum.inr x) (Sum.inl u) = some b ∧ v4Mul a b = g).card = 0 := by
    simp [kpsBGWStep_inl_inl]
  rw [h0, zero_add]
  simp_rw [Finset.card_filter, Fintype.sum_prod_type, kpsBGWStep_inl_inr, kpsBGWStep_inr_inr]
  have hinner : ∀ j : Fin (kpsSize m),
      (∑ y : Fin 9, if ∃ a b, kpsBGW m a₁ j = some a ∧
          Q_kps (eFin9 (kpsOA m x j)) (eFin9 y) = some b ∧ v4Mul a b = g
        then 1 else 0) = if (kpsBGW m a₁ j).isSome then 2 else 0 := fun j ↦ by
    rw [sum_ite_eq_card_filter]; exact kps_left_opt_pair_card (kpsBGW m a₁ j) (kpsOA m x j) g
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
  simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
  have hfilt : (Finset.univ.filter fun j : Fin (kpsSize m) ↦ (kpsBGW m a₁ j).isSome) =
      Finset.univ.filter fun j : Fin (kpsSize m) ↦ (kpsBGW m a₁ j).isSome = true := by
    ext j; simp
  rw [hfilt, kpsBGW_row_weight m a₁, mul_comm]

private lemma kpsBGW_pair_inr_inr (m : ℕ) {x₁ x₂ : Fin (9 ^ (m + 1))} (hx : x₁ ≠ x₂)
    (g : Bool × Bool) :
    (Finset.univ.filter fun c : Unit ⊕ Fin (kpsSize m) × Fin 9 ↦
      ∃ a b, kpsBGWStep m (kpsBGW m) (Sum.inr x₁) c = some a ∧
        kpsBGWStep m (kpsBGW m) (Sum.inr x₂) c = some b ∧ v4Mul a b = g).card = 2 * 9 ^ m := by
  rw [card_filter_sum]
  have hu : (Finset.univ.filter fun u : Unit ↦
      ∃ a b, kpsBGWStep m (kpsBGW m) (Sum.inr x₁) (Sum.inl u) = some a ∧
        kpsBGWStep m (kpsBGW m) (Sum.inr x₂) (Sum.inl u) = some b ∧ v4Mul a b = g).card =
      if g = (false, false) then 1 else 0 := by
    simp_rw [kpsBGWStep_inr_inl]
    by_cases hg : g = (false, false) <;> simp [hg, eq_comm]
  rw [hu]
  simp_rw [Finset.card_filter, Fintype.sum_prod_type, kpsBGWStep_inr_inr]
  let A := Finset.univ.filter fun j : Fin (kpsSize m) ↦ kpsOA m x₁ j = kpsOA m x₂ j
  let F := fun j : Fin (kpsSize m) ↦ ∑ y : Fin 9, if ∃ a b,
    Q_kps (eFin9 (kpsOA m x₁ j)) (eFin9 y) = some a ∧
    Q_kps (eFin9 (kpsOA m x₂ j)) (eFin9 y) = some b ∧ v4Mul a b = g then 1 else 0
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (kpsSize m))))
    (fun j ↦ kpsOA m x₁ j = kpsOA m x₂ j) F).symm
  rw [hsplit]
  have hA : ∑ j ∈ A, F j = A.card * (if g = (false, false) then 8 else 0) := by
    have hterm : ∀ j ∈ A, F j = if g = (false, false) then 8 else 0 := fun j hj ↦ by
      have heq : kpsOA m x₁ j = kpsOA m x₂ j := (Finset.mem_filter.mp hj).2
      dsimp [F]; rw [sum_ite_eq_card_filter]
      have hcongr : ∀ y : Fin 9,
          (∃ a b, Q_kps (eFin9 (kpsOA m x₁ j)) (eFin9 y) = some a ∧
            Q_kps (eFin9 (kpsOA m x₂ j)) (eFin9 y) = some b ∧ v4Mul a b = g) ↔
          (∃ a b, Q_kps (eFin9 (kpsOA m x₂ j)) (eFin9 y) = some a ∧
            Q_kps (eFin9 (kpsOA m x₂ j)) (eFin9 y) = some b ∧ v4Mul a b = g) := fun y ↦ by
        rw [heq]
      rw [Finset.filter_congr fun y _ ↦ hcongr y]
      exact qKPS_pair_same (kpsOA m x₂ j) g
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hAc : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ kpsOA m x₁ j = kpsOA m x₂ j), F j =
      (Finset.univ.filter fun j : Fin (kpsSize m) ↦ ¬ kpsOA m x₁ j = kpsOA m x₂ j).card *
        (if g = (false, false) then 1 else 2) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j ↦ ¬ kpsOA m x₁ j = kpsOA m x₂ j),
        F j = if g = (false, false) then 1 else 2 := fun j hj ↦ by
      dsimp [F]; rw [sum_ite_eq_card_filter]
      exact qKPS_pair_ne (Finset.mem_filter.mp hj).2 g
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (kpsSize m)))) (fun j ↦ kpsOA m x₁ j = kpsOA m x₂ j)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hA_card : A.card = (9 ^ m - 1) / 8 := kpsOA_row_agree m hx
  have hAc_card : (Finset.univ.filter fun j : Fin (kpsSize m) ↦
      ¬ kpsOA m x₁ j = kpsOA m x₂ j).card = kpsSize m - A.card := by
    change A.card + _ = kpsSize m at hpart; omega
  rw [hA, hAc, hAc_card, hA_card, kpsSize_sub_oa_agree m]
  have h8 := eight_mul_oa_agree_add_one m
  by_cases hg : g = (false, false) <;> simp [hg] <;> omega

/-- For `1 ≤ m` and distinct rows `i₁ ≠ i₂` of `kpsBGW m`, every element `g : Bool × Bool`
appears as `v4Mul a b` across pairs of `some` entries in `2 * 9 ^ (m - 1)` columns. -/
theorem kpsBGW_row_pair_count {m : ℕ} (hm : 1 ≤ m) {i₁ i₂ : Fin (kpsSize m)} (hi : i₁ ≠ i₂)
    (g : Bool × Bool) :
    (Finset.univ.filter fun c ↦
      ∃ a b, kpsBGW m i₁ c = some a ∧ kpsBGW m i₂ c = some b ∧ v4Mul a b = g).card =
      2 * 9 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨r₁, rfl⟩ := (bgwRowEquiv m).surjective i₁
    obtain ⟨r₂, rfl⟩ := (bgwRowEquiv m).surjective i₂
    have hr : r₁ ≠ r₂ := fun h ↦ hi (congrArg (bgwRowEquiv m) h)
    rw [card_filter_equiv (bgwColEquiv m)]
    simp_rw [kpsBGW_succ_apply, Nat.add_sub_cancel]
    cases r₁ with
    | inl a₁ =>
      cases r₂ with
      | inl a₂ =>
        have ha : a₁ ≠ a₂ := fun h ↦ hr (congrArg Sum.inl h)
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have hm' : m = 0 := by omega
          subst hm'
          have h1 : a₁.val < 1 := kpsSize_zero ▸ a₁.isLt
          have h2 : a₂.val < 1 := kpsSize_zero ▸ a₂.isLt
          exact ha (Fin.ext (by omega))
        rw [card_filter_sum]
        have h0 : (Finset.univ.filter fun u : Unit ↦
            ∃ a b, kpsBGWStep m (kpsBGW m) (Sum.inl a₁) (Sum.inl u) = some a ∧
              kpsBGWStep m (kpsBGW m) (Sum.inl a₂) (Sum.inl u) = some b ∧
              v4Mul a b = g).card = 0 := by simp [kpsBGWStep_inl_inl]
        rw [h0, zero_add]
        simp_rw [Finset.card_filter, Fintype.sum_prod_type, kpsBGWStep_inl_inr]
        have hinner : ∀ j : Fin (kpsSize m),
            (∑ _y : Fin 9, if ∃ a b, kpsBGW m a₁ j = some a ∧ kpsBGW m a₂ j = some b ∧
                v4Mul a b = g then 1 else 0) =
              if ∃ a b, kpsBGW m a₁ j = some a ∧ kpsBGW m a₂ j = some b ∧ v4Mul a b = g
              then 9 else 0 := fun j ↦ by split_ifs <;> simp
        rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
        simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
        rw [ih hm1 ha,
          show 2 * 9 ^ (m - 1) * 9 = 2 * 9 ^ m by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm1]]
      | inr x => exact kpsBGW_pair_inl_inr m a₁ x g
    | inr x =>
      cases r₂ with
      | inl a₂ =>
        rw [kpsBGW_pair_card_symm]
        exact kpsBGW_pair_inl_inr m a₂ x g
      | inr x₂ => exact kpsBGW_pair_inr_inr m (fun h ↦ hr (congrArg Sum.inr h)) g

/-- Block replacement map sending `Option (Bool × Bool)` to `0`, `±R_kps`, or `±R'_kps`. -/
def kpsBlock (x : Option (Bool × Bool)) : Matrix (Fin 10) (Fin 18) ℤ :=
  match x with
  | none => 0
  | some (false, false) => R_kps
  | some (true, false) => -R_kps
  | some (false, true) => R'_kps
  | some (true, true) => -R'_kps

private lemma kpsBlock_zeroOneNegOne (x : Option (Bool × Bool)) :
    IsZeroOneNegOneMatrix (kpsBlock x) := by
  cases x with
  | none => exact isZeroOneNegOneMatrix_iff.mpr fun _ _ ↦ Or.inl rfl
  | some g =>
    rcases g with ⟨b1, b2⟩
    cases b1 <;> cases b2
    · exact R_kps_zeroOneNegOne
    · exact R'_kps_zeroOneNegOne
    · exact R_kps_zeroOneNegOne.neg
    · exact R'_kps_zeroOneNegOne.neg

private lemma kpsBlock_mul_D_kps_transpose (x : Option (Bool × Bool)) :
    kpsBlock x * D_kpsᵀ = 0 := by
  cases x with
  | none => simp [kpsBlock]
  | some g =>
    rcases g with ⟨b1, b2⟩
    cases b1 <;> cases b2
    · exact R_kps_mul_D_kps_transpose
    · exact R'_kps_mul_D_kps_transpose
    · simp [kpsBlock, R_kps_mul_D_kps_transpose]
    · simp [kpsBlock, R'_kps_mul_D_kps_transpose]

private lemma kpsBlock_mul_transpose_self (g : Bool × Bool) :
    kpsBlock (some g) * (kpsBlock (some g))ᵀ =
      (9 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  rcases g with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [kpsBlock, R_kps_mul_transpose, R'_kps_mul_transpose]

private def kpsPairMul (g : Bool × Bool) : Matrix (Fin 10) (Fin 10) ℤ :=
  match g with
  | (false, false) => (9 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)
  | (true, false) => -((9 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ))
  | (false, true) => R_kps * R'_kpsᵀ
  | (true, true) => -(R_kps * R'_kpsᵀ)

private lemma kpsBlock_mul_transpose_pair (a b : Bool × Bool) :
    kpsBlock (some a) * (kpsBlock (some b))ᵀ = kpsPairMul (v4Mul a b) := by
  rw [v4Mul_def]; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [kpsBlock, kpsPairMul, R_kps_mul_transpose, R'_kps_mul_transpose,
      R_kps_mul_R'_kps_transpose]

private lemma sum_kpsPairMul : ∑ g : Bool × Bool, kpsPairMul g = 0 := by
  simp [Fintype.sum_prod_type, kpsPairMul]; abel

private lemma abs_R'_kps_mul_abs_R_kps_transpose :
    (Matrix.of fun i j ↦ |R'_kps i j|) * (Matrix.of fun i j ↦ |R_kps i j|)ᵀ =
      (5 : ℤ) • (Matrix.of fun _ _ ↦ 1) - (5 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  have h := congrArg Matrix.transpose abs_R_kps_mul_abs_R'_kps_transpose
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at h
  rw [h]; ext i j
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, eq_comm]

private def kpsAbsPairMul (g : Bool × Bool) : Matrix (Fin 10) (Fin 10) ℤ :=
  match g with
  | (false, false) =>
    (5 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) + (4 : ℤ) • Matrix.of fun _ _ ↦ 1
  | (true, false) =>
    (5 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) + (4 : ℤ) • Matrix.of fun _ _ ↦ 1
  | (false, true) =>
    (5 : ℤ) • (Matrix.of fun _ _ ↦ 1) - (5 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)
  | (true, true) =>
    (5 : ℤ) • (Matrix.of fun _ _ ↦ 1) - (5 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)

private lemma abs_kpsBlock_mul_transpose_pair (a b : Bool × Bool) :
    (Matrix.of fun r c ↦ |kpsBlock (some a) r c|) *
      (Matrix.of fun r c ↦ |kpsBlock (some b) r c|)ᵀ = kpsAbsPairMul (v4Mul a b) := by
  rw [v4Mul_def]; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [-Matrix.transpose_of, kpsBlock, kpsAbsPairMul, abs_R_kps_mul_transpose,
      abs_R'_kps_mul_transpose, abs_R_kps_mul_abs_R'_kps_transpose,
      abs_R'_kps_mul_abs_R_kps_transpose]

private lemma abs_kpsBlock_mul_abs_D_kps_entry (opt : Option (Bool × Bool)) (r : Fin 10)
    (s : Fin 9) :
    ((Matrix.of fun a b ↦ |kpsBlock opt a b|) * (Matrix.of fun a b ↦ |D_kps a b|)ᵀ) r s =
      if opt.isSome then 4 else 0 := by
  cases opt with
  | none => simp [kpsBlock, Matrix.mul_apply]
  | some g =>
    rcases g with ⟨b1, b2⟩
    cases b1 <;> cases b2 <;>
      simp [-Matrix.transpose_of, kpsBlock, abs_R_kps_mul_abs_D_kps_transpose,
        abs_R'_kps_mul_abs_D_kps_transpose]

private lemma sum_kpsAbsPairMul :
    ∑ g : Bool × Bool, kpsAbsPairMul g = (18 : ℤ) • Matrix.of fun _ _ ↦ 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, kpsAbsPairMul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  ring

private lemma sum_kpsBGW_row {m : ℕ} (i : Fin (kpsSize m)) (F : Option (Bool × Bool) → ℤ) (c : ℤ)
    (hnone : F none = 0) (hsome : ∀ a, F (some a) = c) :
    ∑ j : Fin (kpsSize m), F (kpsBGW m i j) = (9 ^ m : ℤ) * c := by
  have hterm : ∀ j : Fin (kpsSize m),
      F (kpsBGW m i j) = if (kpsBGW m i j).isSome then c else 0 := fun j ↦ by
    cases h : kpsBGW m i j with
    | none => simp [hnone]
    | some a => simp [hsome a]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  have hfilt : (Finset.univ.filter fun j : Fin (kpsSize m) ↦ (kpsBGW m i j).isSome) =
      Finset.univ.filter fun j : Fin (kpsSize m) ↦ (kpsBGW m i j).isSome = true := by
    ext j; simp
  rw [hfilt, kpsBGW_row_weight m i]
  push_cast; rfl

private lemma sum_kpsBGW_pair_of_v4Mul {m : ℕ} (hm : 1 ≤ m) {i₁ i₂ : Fin (kpsSize m)}
    (hi : i₁ ≠ i₂) (F : Option (Bool × Bool) → Option (Bool × Bool) → ℤ)
    (G : Bool × Bool → ℤ) (hnone₁ : ∀ y, F none y = 0) (hnone₂ : ∀ x, F x none = 0)
    (hsome : ∀ a b, F (some a) (some b) = G (v4Mul a b)) :
    ∑ j : Fin (kpsSize m), F (kpsBGW m i₁ j) (kpsBGW m i₂ j) =
      (2 * (9 ^ (m - 1) : ℤ)) * ∑ g : Bool × Bool, G g := by
  let S : Bool × Bool → Finset (Fin (kpsSize m)) := fun g ↦
    Finset.univ.filter fun j ↦ ∃ a b, kpsBGW m i₁ j = some a ∧ kpsBGW m i₂ j = some b ∧
      v4Mul a b = g
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Bool × Bool)) S := by
    intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro j hj₁ hj₂
    rcases (Finset.mem_filter.mp hj₁).2 with ⟨a₁, b₁, ha₁, hb₁, hab₁⟩
    rcases (Finset.mem_filter.mp hj₂).2 with ⟨a₂, b₂, ha₂, hb₂, hab₂⟩
    obtain rfl := Option.some.inj (ha₁.symm.trans ha₂)
    obtain rfl := Option.some.inj (hb₁.symm.trans hb₂)
    exact hne (hab₁.symm.trans hab₂)
  have hsum_sub : (∑ j ∈ (Finset.univ : Finset (Bool × Bool)).biUnion S,
      F (kpsBGW m i₁ j) (kpsBGW m i₂ j)) =
      ∑ j : Fin (kpsSize m), F (kpsBGW m i₁ j) (kpsBGW m i₂ j) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
    cases h1 : kpsBGW m i₁ j with
    | none => exact hnone₁ _
    | some a =>
      cases h2 : kpsBGW m i₂ j with
      | none => exact hnone₂ _
      | some b =>
        exact absurd (Finset.mem_biUnion.mpr ⟨v4Mul a b, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, h1, h2, rfl⟩⟩) hnot
  rw [← hsum_sub, Finset.sum_biUnion hS_disj]
  have hterm : ∀ g : Bool × Bool, (∑ j ∈ S g, F (kpsBGW m i₁ j) (kpsBGW m i₂ j)) =
      (2 * (9 ^ (m - 1) : ℤ)) * G g := fun g ↦ by
    have hconst : ∀ j ∈ S g, F (kpsBGW m i₁ j) (kpsBGW m i₂ j) = G g := fun j hj ↦ by
      rcases (Finset.mem_filter.mp hj).2 with ⟨a, b, ha, hb, hab⟩
      rw [ha, hb, hsome a b, hab]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      kpsBGW_row_pair_count hm hi g]
    push_cast; ring
  rw [Finset.sum_congr rfl fun g _ ↦ hterm g, ← Finset.mul_sum]

private lemma sum_kpsOA_pair (m : ℕ) (x₁ x₂ : Fin (9 ^ (m + 1))) (F : Fin 9 → Fin 9 → ℤ)
    (c_eq c_ne : ℤ) (heq : ∀ s, F s s = c_eq) (hne : ∀ s₁ s₂, s₁ ≠ s₂ → F s₁ s₂ = c_ne) :
    ∑ j : Fin (kpsSize m), F (kpsOA m x₁ j) (kpsOA m x₂ j) =
      if x₁ = x₂ then (kpsSize m : ℤ) * c_eq
      else (((9 ^ m - 1) / 8 : ℕ) : ℤ) * c_eq +
        ((kpsSize m - (9 ^ m - 1) / 8 : ℕ) : ℤ) * c_ne := by
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun j _ ↦ heq (kpsOA m x₁ j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · simp only [hx, ↓reduceIte]
    let A := Finset.univ.filter fun j : Fin (kpsSize m) ↦ kpsOA m x₁ j = kpsOA m x₂ j
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (kpsSize m))))
      (fun j ↦ kpsOA m x₁ j = kpsOA m x₂ j) (fun j ↦ F (kpsOA m x₁ j) (kpsOA m x₂ j))]
    have hA : ∑ j ∈ A, F (kpsOA m x₁ j) (kpsOA m x₂ j) = (A.card : ℤ) * c_eq := by
      have hterm : ∀ j ∈ A, F (kpsOA m x₁ j) (kpsOA m x₂ j) = c_eq := fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2]; exact heq _
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hAc : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ kpsOA m x₁ j = kpsOA m x₂ j),
        F (kpsOA m x₁ j) (kpsOA m x₂ j) =
        ((Finset.univ.filter fun j : Fin (kpsSize m) ↦
          ¬ kpsOA m x₁ j = kpsOA m x₂ j).card : ℤ) * c_ne := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j ↦ ¬ kpsOA m x₁ j = kpsOA m x₂ j),
          F (kpsOA m x₁ j) (kpsOA m x₂ j) = c_ne := fun j hj ↦
        hne _ _ (Finset.mem_filter.mp hj).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (kpsSize m)))) (fun j ↦ kpsOA m x₁ j = kpsOA m x₂ j)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hA_card : A.card = (9 ^ m - 1) / 8 := kpsOA_row_agree m hx
    have hAc_card : (Finset.univ.filter fun j : Fin (kpsSize m) ↦
        ¬ kpsOA m x₁ j = kpsOA m x₂ j).card = kpsSize m - (9 ^ m - 1) / 8 := by
      change A.card + _ = kpsSize m at hpart; omega
    rw [hA, hAc, hA_card, hAc_card]

private def bwRowEquiv (m : ℕ) :
    Fin (kpsSize m) × Fin 10 ⊕ Fin (9 ^ (m + 1)) ≃ Fin (1 + 18 * kpsSize m) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by have h := ten_mul_kpsSize_add_nine_pow m; omega)))

private def bwColEquiv (m : ℕ) :
    Unit ⊕ Fin (kpsSize m) × Fin 18 ≃ Fin (1 + 18 * kpsSize m) :=
  (Equiv.sumCongr unitEquivFin1 finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

private noncomputable def kpsBWBlocks (m : ℕ) :
    Matrix (Fin (kpsSize m) × Fin 10 ⊕ Fin (9 ^ (m + 1)))
      (Unit ⊕ Fin (kpsSize m) × Fin 18) ℤ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (_, _), Sum.inl () => 0
    | Sum.inl (i, r₀), Sum.inr (j, c₀) => kpsBlock (kpsBGW m i j) r₀ c₀
    | Sum.inr _, Sum.inl () => 1
    | Sum.inr x, Sum.inr (j, c₀) => D_kps (kpsOA m x j) c₀

private lemma kpsBWBlocks_inl_inl (m : ℕ) (ir : Fin (kpsSize m) × Fin 10) (u : Unit) :
    kpsBWBlocks m (Sum.inl ir) (Sum.inl u) = 0 := by
  cases u; rw [kpsBWBlocks.eq_1]; rfl

private lemma kpsBWBlocks_inl_inr (m : ℕ) (i : Fin (kpsSize m)) (r₀ : Fin 10)
    (j : Fin (kpsSize m)) (c₀ : Fin 18) :
    kpsBWBlocks m (Sum.inl (i, r₀)) (Sum.inr (j, c₀)) = kpsBlock (kpsBGW m i j) r₀ c₀ := by
  rw [kpsBWBlocks.eq_1]; rfl

private lemma kpsBWBlocks_inr_inl (m : ℕ) (x : Fin (9 ^ (m + 1))) (u : Unit) :
    kpsBWBlocks m (Sum.inr x) (Sum.inl u) = 1 := by
  cases u; rw [kpsBWBlocks.eq_1]; rfl

private lemma kpsBWBlocks_inr_inr (m : ℕ) (x : Fin (9 ^ (m + 1))) (j : Fin (kpsSize m))
    (c₀ : Fin 18) :
    kpsBWBlocks m (Sum.inr x) (Sum.inr (j, c₀)) = D_kps (kpsOA m x j) c₀ := by
  rw [kpsBWBlocks.eq_1]; rfl

/-- KPS balanced weighing matrix of order `1 + 18 * ((9 ^ (m + 1) - 1) / 8)`, weight `9 ^ (m + 1)`,
and intersection parameter `4 * 9 ^ m`. -/
noncomputable def kpsBW (m : ℕ) :
    Matrix (Fin (1 + 18 * kpsSize m)) (Fin (1 + 18 * kpsSize m)) ℤ :=
  Matrix.reindex (bwRowEquiv m) (bwColEquiv m) (kpsBWBlocks m)

private lemma kpsBW_apply_equiv (m : ℕ)
    (r : Fin (kpsSize m) × Fin 10 ⊕ Fin (9 ^ (m + 1)))
    (c : Unit ⊕ Fin (kpsSize m) × Fin 18) :
    kpsBW m (bwRowEquiv m r) (bwColEquiv m c) = kpsBWBlocks m r c := by
  rw [kpsBW.eq_1]; simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma kpsBW_zeroOneNegOne (m : ℕ) : IsZeroOneNegOneMatrix (kpsBW m) := by
  rw [isZeroOneNegOneMatrix_iff]
  intro i j
  obtain ⟨r, rfl⟩ := (bwRowEquiv m).surjective i
  obtain ⟨c, rfl⟩ := (bwColEquiv m).surjective j
  rw [kpsBW_apply_equiv]
  cases r with
  | inl ir =>
    cases c with
    | inl u => rw [kpsBWBlocks_inl_inl]; exact Or.inl rfl
    | inr jc =>
      rw [kpsBWBlocks_inl_inr]
      exact (isZeroOneNegOneMatrix_iff.mp (kpsBlock_zeroOneNegOne (kpsBGW m ir.1 jc.1))) ir.2 jc.2
  | inr x =>
    cases c with
    | inl u => rw [kpsBWBlocks_inr_inl]; exact Or.inr (Or.inl rfl)
    | inr jc =>
      rw [kpsBWBlocks_inr_inr]
      exact (isZeroOneNegOneMatrix_iff.mp D_kps_zeroOneNegOne) (kpsOA m x jc.1) jc.2

private lemma kpsSize_ne_imp_one_le {m : ℕ} {i₁ i₂ : Fin (kpsSize m)} (hi : i₁ ≠ i₂) :
    1 ≤ m := by
  by_contra hm0
  have hm' : m = 0 := by omega
  subst hm'
  have h1 : i₁.val < 1 := kpsSize_zero ▸ i₁.isLt
  have h2 : i₂.val < 1 := kpsSize_zero ▸ i₂.isLt
  exact hi (Fin.ext (by omega))

private lemma kpsBW_mul_inl_inl (m : ℕ) (i₁ i₂ : Fin (kpsSize m)) (r₁ r₂ : Fin 10) :
    ∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      kpsBlock (kpsBGW m i₁ j) r₁ c * kpsBlock (kpsBGW m i₂ j) r₂ c =
      (9 ^ (m + 1) : ℤ) * if (i₁, r₁) = (i₂, r₂) then 1 else 0 := by
  have hcomm : (∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      kpsBlock (kpsBGW m i₁ j) r₁ c * kpsBlock (kpsBGW m i₂ j) r₂ c) =
      ∑ j : Fin (kpsSize m), (kpsBlock (kpsBGW m i₁ j) * (kpsBlock (kpsBGW m i₂ j))ᵀ) r₁ r₂ :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply]
  rw [hcomm]
  by_cases hi : i₁ = i₂
  · subst hi
    have hsum := sum_kpsBGW_row i₁ (fun x ↦ (kpsBlock x * (kpsBlock x)ᵀ) r₁ r₂)
      (if r₁ = r₂ then (9 : ℤ) else 0) (by simp [kpsBlock]) (fun a ↦ by
        rw [kpsBlock_mul_transpose_self a]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> norm_num)
    rw [hsum]; by_cases hr : r₁ = r₂ <;> simp [hr, pow_succ]
  · have hsum := sum_kpsBGW_pair_of_v4Mul (kpsSize_ne_imp_one_le hi) hi
      (fun x y ↦ (kpsBlock x * (kpsBlock y)ᵀ) r₁ r₂) (fun g ↦ kpsPairMul g r₁ r₂)
      (fun _ ↦ by simp [kpsBlock]) (fun _ ↦ by simp [kpsBlock])
      (fun a b ↦ by rw [kpsBlock_mul_transpose_pair a b])
    have h0 : (∑ g : Bool × Bool, kpsPairMul g r₁ r₂) = 0 := by
      simpa [Matrix.sum_apply] using congrFun (congrFun sum_kpsPairMul r₁) r₂
    rw [hsum, h0, mul_zero]; simp [hi]

private lemma kpsBW_mul_inl_inr (m : ℕ) (i : Fin (kpsSize m)) (r : Fin 10)
    (x : Fin (9 ^ (m + 1))) :
    ∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      kpsBlock (kpsBGW m i j) r c * D_kps (kpsOA m x j) c = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h := congrFun (congrFun (kpsBlock_mul_D_kps_transpose (kpsBGW m i j)) r) (kpsOA m x j)
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using h

private lemma kpsBW_mul_inr_inr (m : ℕ) (x₁ x₂ : Fin (9 ^ (m + 1))) :
    1 + ∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      D_kps (kpsOA m x₁ j) c * D_kps (kpsOA m x₂ j) c =
      (9 ^ (m + 1) : ℤ) * if x₁ = x₂ then 1 else 0 := by
  have hcomm : (∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      D_kps (kpsOA m x₁ j) c * D_kps (kpsOA m x₂ j) c) =
      ∑ j : Fin (kpsSize m), (D_kps * D_kpsᵀ) (kpsOA m x₁ j) (kpsOA m x₂ j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hcomm, sum_kpsOA_pair m x₁ x₂ (fun s₁ s₂ ↦ (D_kps * D_kpsᵀ) s₁ s₂) 8 (-1)
    (fun s ↦ by
      rw [D_kps_mul_transpose]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        Matrix.of_apply, smul_eq_mul]
      norm_num)
    (fun s₁ s₂ hne ↦ by
      rw [D_kps_mul_transpose]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte,
        Matrix.of_apply, smul_eq_mul]
      norm_num)]
  by_cases hx : x₁ = x₂
  · subst hx; simp only [↓reduceIte, mul_one]
    have h8 : 8 * (kpsSize m : ℤ) + 1 = 9 ^ (m + 1) := by
      exact_mod_cast eight_mul_kpsSize_add_one m
    linarith
  · simp only [hx, ↓reduceIte, mul_zero]
    rw [kpsSize_sub_oa_agree m]
    have hpow : ((9 ^ m : ℕ) : ℤ) = 8 * (((9 ^ m - 1) / 8 : ℕ) : ℤ) + 1 := by
      exact_mod_cast (eight_mul_oa_agree_add_one m).symm
    rw [hpow]; ring

/-- Every KPS matrix `kpsBW m` is a weighing matrix
`W(1 + 18 * ((9 ^ (m + 1) - 1) / 8), 9 ^ (m + 1))`. -/
theorem isWeighingMatrix_kpsBW (m : ℕ) : IsWeighingMatrix (kpsBW m) (9 ^ (m + 1)) := by
  rw [isWeighingMatrix_iff]
  refine ⟨kpsBW_zeroOneNegOne m, ?_⟩
  ext i₁ i₂
  obtain ⟨u, rfl⟩ := (bwRowEquiv m).surjective i₁
  obtain ⟨v, rfl⟩ := (bwRowEquiv m).surjective i₂
  rw [Matrix.mul_apply, ← Equiv.sum_comp (bwColEquiv m)]
  simp only [Matrix.transpose_apply, kpsBW_apply_equiv, Matrix.smul_apply, Matrix.one_apply,
    (bwRowEquiv m).apply_eq_iff_eq, smul_eq_mul, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Fintype.sum_prod_type]
  cases u with
  | inl ir₁ =>
    rcases ir₁ with ⟨i₁, r₁⟩
    cases v with
    | inl ir₂ =>
      rcases ir₂ with ⟨i₂, r₂⟩
      simp only [kpsBWBlocks_inl_inl, kpsBWBlocks_inl_inr, mul_zero, zero_add, Sum.inl.injEq]
      exact kpsBW_mul_inl_inl m i₁ i₂ r₁ r₂
    | inr x =>
      simp only [kpsBWBlocks_inl_inl, kpsBWBlocks_inl_inr, kpsBWBlocks_inr_inr, zero_mul,
        zero_add, reduceCtorEq, ↓reduceIte, mul_zero]
      exact kpsBW_mul_inl_inr m i₁ r₁ x
  | inr x =>
    cases v with
    | inl ir₂ =>
      rcases ir₂ with ⟨i₂, r₂⟩
      simp only [kpsBWBlocks_inl_inl, kpsBWBlocks_inr_inr, kpsBWBlocks_inl_inr, mul_zero,
        zero_add, reduceCtorEq, ↓reduceIte]
      simp_rw [mul_comm (D_kps _ _) (kpsBlock _ _ _)]
      exact kpsBW_mul_inl_inr m i₂ r₂ x
    | inr x₂ =>
      simp only [kpsBWBlocks_inr_inl, kpsBWBlocks_inr_inr, mul_one, Sum.inr.injEq]
      exact kpsBW_mul_inr_inr m x x₂

private lemma abs_kpsBW_mul_inl_inl (m : ℕ) (i₁ i₂ : Fin (kpsSize m)) (r₁ r₂ : Fin 10) :
    ∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      |kpsBlock (kpsBGW m i₁ j) r₁ c| * |kpsBlock (kpsBGW m i₂ j) r₂ c| =
      ((5 * 9 ^ m : ℕ) : ℤ) * (if (i₁, r₁) = (i₂, r₂) then 1 else 0) + ((4 * 9 ^ m : ℕ) : ℤ) := by
  have hcomm : (∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      |kpsBlock (kpsBGW m i₁ j) r₁ c| * |kpsBlock (kpsBGW m i₂ j) r₂ c|) =
      ∑ j : Fin (kpsSize m), ((Matrix.of fun r c ↦ |kpsBlock (kpsBGW m i₁ j) r c|) *
        (Matrix.of fun r c ↦ |kpsBlock (kpsBGW m i₂ j) r c|)ᵀ) r₁ r₂ :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply]
  rw [hcomm]
  by_cases hi : i₁ = i₂
  · subst hi
    have hsum := sum_kpsBGW_row i₁
      (fun x ↦ ((Matrix.of fun r c ↦ |kpsBlock x r c|) *
        (Matrix.of fun r c ↦ |kpsBlock x r c|)ᵀ) r₁ r₂)
      (if r₁ = r₂ then (9 : ℤ) else 4) (by simp [kpsBlock, Matrix.mul_apply]) (fun a ↦ by
        have h := abs_kpsBlock_mul_transpose_pair a a
        rw [v4Mul_self] at h; rw [h]
        simp only [kpsAbsPairMul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul]
        by_cases hr : r₁ = r₂ <;> simp [hr])
    rw [hsum]; by_cases hr : r₁ = r₂ <;> simp [hr] <;> ring
  · have hm1 := kpsSize_ne_imp_one_le hi
    have hsum := sum_kpsBGW_pair_of_v4Mul hm1 hi
      (fun x y ↦ ((Matrix.of fun r c ↦ |kpsBlock x r c|) *
        (Matrix.of fun r c ↦ |kpsBlock y r c|)ᵀ) r₁ r₂)
      (fun g ↦ kpsAbsPairMul g r₁ r₂) (fun _ ↦ by simp [kpsBlock, Matrix.mul_apply])
      (fun _ ↦ by simp [kpsBlock, Matrix.mul_apply])
      (fun a b ↦ by rw [abs_kpsBlock_mul_transpose_pair a b])
    have h18 : (∑ g : Bool × Bool, kpsAbsPairMul g r₁ r₂) = 18 := by
      simpa [Matrix.sum_apply] using congrFun (congrFun sum_kpsAbsPairMul r₁) r₂
    rw [hsum, h18]
    have hpow : (9 : ℤ) ^ m = 9 * 9 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    simp only [Prod.mk.injEq, hi, false_and, ↓reduceIte, mul_zero, zero_add]
    push_cast; rw [hpow]; ring

private lemma abs_kpsBW_mul_inl_inr (m : ℕ) (i : Fin (kpsSize m)) (r : Fin 10)
    (x : Fin (9 ^ (m + 1))) :
    ∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      |kpsBlock (kpsBGW m i j) r c| * |D_kps (kpsOA m x j) c| = ((4 * 9 ^ m : ℕ) : ℤ) := by
  have hterm : ∀ j : Fin (kpsSize m), (∑ c : Fin 18,
      |kpsBlock (kpsBGW m i j) r c| * |D_kps (kpsOA m x j) c|) =
      if (kpsBGW m i j).isSome then (4 : ℤ) else 0 := fun j ↦ by
    have h := abs_kpsBlock_mul_abs_D_kps_entry (kpsBGW m i j) r (kpsOA m x j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  have hsum := sum_kpsBGW_row i (fun b ↦ if b.isSome then (4 : ℤ) else 0) 4 (by simp)
    (fun _ ↦ rfl)
  rw [hsum]; push_cast; ring

private lemma abs_kpsBW_mul_inr_inr (m : ℕ) (x₁ x₂ : Fin (9 ^ (m + 1))) :
    1 + ∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      |D_kps (kpsOA m x₁ j) c| * |D_kps (kpsOA m x₂ j) c| =
      ((5 * 9 ^ m : ℕ) : ℤ) * (if x₁ = x₂ then 1 else 0) + ((4 * 9 ^ m : ℕ) : ℤ) := by
  have hcomm : (∑ j : Fin (kpsSize m), ∑ c : Fin 18,
      |D_kps (kpsOA m x₁ j) c| * |D_kps (kpsOA m x₂ j) c|) =
      ∑ j : Fin (kpsSize m), ((Matrix.of fun r c ↦ |D_kps r c|) *
        (Matrix.of fun r c ↦ |D_kps r c|)ᵀ) (kpsOA m x₁ j) (kpsOA m x₂ j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply]
  rw [hcomm, sum_kpsOA_pair m x₁ x₂ (fun s₁ s₂ ↦ ((Matrix.of fun r c ↦ |D_kps r c|) *
    (Matrix.of fun r c ↦ |D_kps r c|)ᵀ) s₁ s₂) 8 3
    (fun s ↦ by
      rw [abs_D_kps_mul_transpose]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        Matrix.of_apply, smul_eq_mul]
      norm_num)
    (fun s₁ s₂ hne ↦ by
      rw [abs_D_kps_mul_transpose]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte,
        Matrix.of_apply, smul_eq_mul]
      norm_num)]
  by_cases hx : x₁ = x₂
  · subst hx; simp only [↓reduceIte, mul_one]
    have h8z : 8 * (kpsSize m : ℤ) + 1 = 9 ^ (m + 1) := by
      exact_mod_cast eight_mul_kpsSize_add_one m
    push_cast
    rw [show (5 : ℤ) * 9 ^ m + 4 * 9 ^ m = 9 ^ (m + 1) by rw [pow_succ']; ring]
    linarith
  · simp only [hx, ↓reduceIte, mul_zero, zero_add]
    rw [kpsSize_sub_oa_agree m]
    have hpow : (9 : ℤ) ^ m = 8 * (((9 ^ m - 1) / 8 : ℕ) : ℤ) + 1 := by
      exact_mod_cast (eight_mul_oa_agree_add_one m).symm
    rw [Nat.cast_mul, Nat.cast_pow]
    norm_num only
    rw [hpow]; ring

/-- Entrywise absolute-value Gram matrix identity for `kpsBW m`:
`|kpsBW m| * |kpsBW m|ᵀ = (5 * 9 ^ m) • 1 + (4 * 9 ^ m) • J`. -/
theorem abs_kpsBW_mul_transpose (m : ℕ) :
    (Matrix.of fun i j ↦ |kpsBW m i j|) * (Matrix.of fun i j ↦ |kpsBW m i j|)ᵀ =
      ((5 * 9 ^ m : ℕ) : ℤ) •
          (1 : Matrix (Fin (1 + 18 * kpsSize m)) (Fin (1 + 18 * kpsSize m)) ℤ) +
        ((4 * 9 ^ m : ℕ) : ℤ) • Matrix.of fun _ _ ↦ 1 := by
  ext i₁ i₂
  obtain ⟨u, rfl⟩ := (bwRowEquiv m).surjective i₁
  obtain ⟨v, rfl⟩ := (bwRowEquiv m).surjective i₂
  rw [Matrix.mul_apply, ← Equiv.sum_comp (bwColEquiv m)]
  simp only [Matrix.transpose_apply, Matrix.of_apply, kpsBW_apply_equiv, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, (bwRowEquiv m).apply_eq_iff_eq, smul_eq_mul,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
  cases u with
  | inl ir₁ =>
    rcases ir₁ with ⟨i₁, r₁⟩
    cases v with
    | inl ir₂ =>
      rcases ir₂ with ⟨i₂, r₂⟩
      simp only [kpsBWBlocks_inl_inl, kpsBWBlocks_inl_inr, abs_zero, mul_zero, zero_add,
        Sum.inl.injEq, mul_one]
      exact abs_kpsBW_mul_inl_inl m i₁ i₂ r₁ r₂
    | inr x =>
      simp only [kpsBWBlocks_inl_inl, kpsBWBlocks_inl_inr, kpsBWBlocks_inr_inr, abs_zero,
        zero_mul, zero_add, reduceCtorEq, ↓reduceIte, mul_zero, mul_one]
      exact abs_kpsBW_mul_inl_inr m i₁ r₁ x
  | inr x =>
    cases v with
    | inl ir₂ =>
      rcases ir₂ with ⟨i₂, r₂⟩
      simp only [kpsBWBlocks_inl_inl, kpsBWBlocks_inr_inr, kpsBWBlocks_inl_inr, abs_zero,
        mul_zero, zero_add, reduceCtorEq, ↓reduceIte, mul_one]
      simp_rw [mul_comm |D_kps _ _| |kpsBlock _ _ _|]
      exact abs_kpsBW_mul_inl_inr m i₂ r₂ x
    | inr x₂ =>
      simp only [kpsBWBlocks_inr_inl, kpsBWBlocks_inr_inr, abs_one, mul_one, Sum.inr.injEq]
      exact abs_kpsBW_mul_inr_inr m x x₂

/-- For every `m : ℕ`, `kpsBW m` is a balanced weighing matrix
`BW(1 + 18 * ((9 ^ (m + 1) - 1) / 8), 9 ^ (m + 1), 4 * 9 ^ m)`. -/
theorem isBalancedWeighingMatrix_kpsBW (m : ℕ) :
    IsBalancedWeighingMatrix (1 + 18 * ((9 ^ (m + 1) - 1) / 8)) (9 ^ (m + 1)) (4 * 9 ^ m)
      (kpsBW m) := by
  have hv : 2 ≤ 1 + 18 * kpsSize m := by have := kpsSize_pos m; omega
  have hl0 : 0 < 4 * 9 ^ m := Nat.mul_pos (by decide) (pow_pos (by decide) m)
  have hlk : 4 * 9 ^ m < 9 ^ (m + 1) := by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) m)
  have hsub : 9 ^ (m + 1) - 4 * 9 ^ m = 5 * 9 ^ m := by rw [pow_succ']; omega
  have habs := abs_kpsBW_mul_transpose m
  rw [← hsub] at habs
  exact isBalancedWeighingMatrix_of_abs_mul_transpose hv hl0 hlk (isWeighingMatrix_kpsBW m) habs

/-- **KPS balanced weighing matrix family**: for every `m : ℕ`, there exists a balanced weighing
matrix `BW(1 + 18 * ((9 ^ (m + 1) - 1) / 8), 9 ^ (m + 1), 4 * 9 ^ m)`. -/
theorem exists_kps_balancedWeighing (m : ℕ) :
    ∃ W : Matrix (Fin (1 + 18 * ((9 ^ (m + 1) - 1) / 8)))
        (Fin (1 + 18 * ((9 ^ (m + 1) - 1) / 8))) ℤ,
      IsBalancedWeighingMatrix (1 + 18 * ((9 ^ (m + 1) - 1) / 8)) (9 ^ (m + 1)) (4 * 9 ^ m) W :=
  ⟨kpsBW m, isBalancedWeighingMatrix_kpsBW m⟩

/-- Concrete `m = 0` instance: there exists a balanced weighing matrix `BW(19, 9, 4)`. -/
theorem exists_bw_19_9_4 :
    ∃ W : Matrix (Fin 19) (Fin 19) ℤ, IsBalancedWeighingMatrix 19 9 4 W := by
  simpa using exists_kps_balancedWeighing 0

end KPSFamilyConstruction

end Papers.arxiv_2109_14995
