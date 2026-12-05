module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Pomata, "Order, Disorder, and
   Transitions in Decorated AKLT States on Bethe Lattices", arXiv:2103.11819 (v1),
   https://arxiv.org/abs/2103.11819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Recurrence Relations for Decorated AKLT States on Bethe Lattices

This module formalizes the foundational combinatorial weights, branch transfer matrices, ratio
recurrence maps, and central-spin polarization functions introduced in Section 2 of
Nicholas Pomata, *Order, Disorder, and Transitions in Decorated AKLT States on Bethe Lattices*
(`arXiv:2103.11819v1`).

## Main declarations

- `spinWeight`: the vertex factorial weight `c_z(m) = m! (z - m)!` from Section 2.
- `decoratedTransferMat`: the `2 × 2` spin-1 decoration transfer matrix `[[2, 1], [1, 2]]`.
- `recurMap`: the `n`-fold decorated Bethe-lattice ratio recurrence `f_{n,z}(W)`.
- `magnetization`: the normalized central-spin polarization `m_z(W)`.
- `decoratedTransferMat_pow`: exact closed form for `decoratedTransferMat ^ n`.
- `recurMap_inv`, `recurMap_strictMonoOn`: spin-flip inversion symmetry and strict monotonicity of
  `f_{n,z}` on `[0, ∞)`.
- `magnetization_inv`, `magnetization_strictAntiOn`: spin-flip antisymmetry and strict
  antitonicity of `m_z` on `[0, ∞)`.

## Source correspondence

- `spinWeight`, `spinWeight_mul_choose`: Section 2, display after `eq:norm-loops`.
- `bare_norm_eq`: Section 2, `eq:norm-bare`.
- `decoratedTransferMat`, `decoratedTransferMat_pow`: Section 2, `eq:decoratedYZ` and `eq:transfer`.
- `decorated_branch_step`: Section 2, unnumbered equation following `eq:transfer`.
- `recurMap`, `recurMap_zero`, `recurMap_one`, `recurMap_inv`: Section 2, `eq:recurnz` and
  Section 2.1.
- `magnetization`, `magnetization_zero`, `magnetization_one`, `magnetization_inv`: Section 2,
  `eq:sz-exact`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11819

open Finset Matrix

private lemma sum_range_reflect_eq (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, f (n - 1 - i) = ∑ i ∈ range n, f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    congr 1
    rw [← ih (fun k ↦ f (k + 1))]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := mem_range.mp hi
    have hidx : n - i = n - 1 - i + 1 := by omega
    rw [hidx]

private lemma skew_double_sum_pos {N : ℕ} (hN : 2 ≤ N)
    (c : ℕ → ℕ → ℝ) (u v : ℕ → ℝ)
    (hskew : ∀ i j, c j i = -c i j)
    (hc_pos : ∀ i j, j < i → 0 < c i j)
    (huv_nonneg : ∀ i j, j < i → 0 ≤ u i * v j - u j * v i)
    (huv_one_zero : 0 < u 1 * v 0 - u 0 * v 1) :
    0 < ∑ i ∈ range N, ∑ j ∈ range N, c i j * (u i * v j) := by
  set S : ℝ := ∑ i ∈ range N, ∑ j ∈ range N, c i j * (u i * v j)
  have hswap : S = ∑ i ∈ range N, ∑ j ∈ range N, c j i * (u j * v i) := by
    dsimp [S]
    exact sum_comm
  have hdouble :
      2 * S = ∑ i ∈ range N, ∑ j ∈ range N, c i j * (u i * v j - u j * v i) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hswap]
    dsimp [S]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hskew j i]
    ring
  have hnonneg : ∀ i ∈ range N, ∀ j ∈ range N, 0 ≤ c i j * (u i * v j - u j * v i) := by
    intro i _ j _
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact mul_nonneg (le_of_lt (hc_pos i j hji)) (huv_nonneg i j hji)
    · simp
    · have hc_nonpos : c i j ≤ 0 := by linarith [hskew j i, hc_pos j i hij]
      have huv_nonpos : u i * v j - u j * v i ≤ 0 := by linarith [huv_nonneg j i hij]
      exact mul_nonneg_of_nonpos_of_nonpos hc_nonpos huv_nonpos
  have hwitness : 0 < c 1 0 * (u 1 * v 0 - u 0 * v 1) :=
    mul_pos (hc_pos 1 0 Nat.zero_lt_one) huv_one_zero
  have h0N : (0 : ℕ) ∈ range N := mem_range.mpr (by omega)
  have h1N : (1 : ℕ) ∈ range N := mem_range.mpr hN
  have hle1 :
      c 1 0 * (u 1 * v 0 - u 0 * v 1) ≤ ∑ j ∈ range N, c 1 j * (u 1 * v j - u j * v 1) :=
    single_le_sum (s := range N) (hnonneg 1 h1N) h0N
  have hle2 :
      (∑ j ∈ range N, c 1 j * (u 1 * v j - u j * v 1)) ≤
        ∑ i ∈ range N, ∑ j ∈ range N, c i j * (u i * v j - u j * v i) :=
    single_le_sum (s := range N) (fun i hi ↦ sum_nonneg (hnonneg i hi)) h1N
  have h2S : 0 < 2 * S := by linarith
  linarith

private lemma cross_pow_nonneg {W₁ W₂ : ℝ} (hW₁ : 0 ≤ W₁) (hlt : W₁ < W₂) {i j : ℕ} (hji : j < i) :
    0 ≤ W₂ ^ i * W₁ ^ j - W₂ ^ j * W₁ ^ i := by
  rcases eq_or_lt_of_le hW₁ with rfl | hW₁pos
  · cases j with
    | zero =>
      simp only [pow_zero, mul_one, zero_pow (Nat.ne_of_gt hji), mul_zero, sub_zero]
      exact pow_nonneg (le_of_lt hlt) i
    | succ j' =>
      have hi0 : i ≠ 0 := by omega
      simp [hi0]
  · have hsub : 1 ≤ i - j := Nat.sub_pos_of_lt hji
    have hpow_lt : W₁ ^ (i - j) < W₂ ^ (i - j) :=
      pow_lt_pow_left₀ hlt hW₁ (Nat.ne_of_gt hsub)
    have hW₁j : 0 < W₁ ^ j := pow_pos hW₁pos j
    have hW₂j : 0 < W₂ ^ j := pow_pos (lt_trans hW₁pos hlt) j
    have hprod : W₂ ^ j * W₁ ^ j * W₁ ^ (i - j) ≤ W₂ ^ j * W₁ ^ j * W₂ ^ (i - j) :=
      mul_le_mul_of_nonneg_left (le_of_lt hpow_lt) (mul_nonneg (le_of_lt hW₂j) (le_of_lt hW₁j))
    have h1 : W₂ ^ j * W₁ ^ j * W₁ ^ (i - j) = W₂ ^ j * W₁ ^ i := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hji)]
    have h2 : W₂ ^ j * W₁ ^ j * W₂ ^ (i - j) = W₂ ^ i * W₁ ^ j := by
      calc
        W₂ ^ j * W₁ ^ j * W₂ ^ (i - j) = (W₂ ^ j * W₂ ^ (i - j)) * W₁ ^ j := by ring
        _ = W₂ ^ i * W₁ ^ j := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hji)]
    linarith

/-- Combinatorial vertex weight `c_z(m) = m! (z - m)!` appearing in the valence-bond norm
expansion on a graph of vertex connectivity `z` (Section 2). -/
def spinWeight (z m : ℕ) : ℕ :=
  m.factorial * (z - m).factorial

lemma spinWeight_def (z m : ℕ) : spinWeight z m = m.factorial * (z - m).factorial :=
  rfl

/-- Relation `binom(z, m) * c_z(m) = z!` for `m ≤ z` (Section 2). -/
theorem spinWeight_mul_choose {z m : ℕ} (hm : m ≤ z) :
    z.choose m * spinWeight z m = z.factorial := by
  rw [spinWeight_def, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hm]

/-- Bare Bethe-lattice norm identity `∑_{m=0}^z binom(z, m) c_z(m) Y^m Z^{z-m} = z! ∑_{m=0}^z Y^m
Z^{z-m}` (`eq:norm-bare`). -/
theorem bare_norm_eq (z : ℕ) (Y Z : ℝ) :
    ∑ m ∈ range (z + 1), (z.choose m : ℝ) * (spinWeight z m : ℝ) * Y ^ m * Z ^ (z - m) =
      (z.factorial : ℝ) * ∑ m ∈ range (z + 1), Y ^ m * Z ^ (z - m) := by
  rw [mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hfac : (z.choose m : ℝ) * (spinWeight z m : ℝ) = (z.factorial : ℝ) := by
    exact_mod_cast spinWeight_mul_choose hm_le
  calc
    (z.choose m : ℝ) * (spinWeight z m : ℝ) * Y ^ m * Z ^ (z - m)
      = ((z.choose m : ℝ) * (spinWeight z m : ℝ)) * (Y ^ m * Z ^ (z - m)) := by ring
    _ = (z.factorial : ℝ) * (Y ^ m * Z ^ (z - m)) := by rw [hfac]

/-- Transfer matrix `[[2, 1], [1, 2]]` propagating `(Y^{(k)}, Z^{(k)})` across a single spin-1
decoration (`eq:decoratedYZ`, `eq:transfer`). -/
def decoratedTransferMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

@[simp]
lemma decoratedTransferMat_zero_zero : decoratedTransferMat 0 0 = 2 := rfl

@[simp]
lemma decoratedTransferMat_zero_one : decoratedTransferMat 0 1 = 1 := rfl

@[simp]
lemma decoratedTransferMat_one_zero : decoratedTransferMat 1 0 = 1 := rfl

@[simp]
lemma decoratedTransferMat_one_one : decoratedTransferMat 1 1 = 2 := rfl

/-- Closed form for the `n`-th power of the spin-1 decoration transfer matrix (`eq:transfer`):
`[[2, 1], [1, 2]]^n = [[(3^n + 1)/2, (3^n - 1)/2], [(3^n - 1)/2, (3^n + 1)/2]]`. -/
theorem decoratedTransferMat_pow (n : ℕ) :
    decoratedTransferMat ^ n =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then ((3 : ℝ) ^ n + 1) / 2 else ((3 : ℝ) ^ n - 1) / 2 := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ] <;>
      ring

/-- Combined step `(Y_{M+1}^{(n)}, Z_{M+1}^{(n)})` obtained by applying `decoratedTransferMat ^ n`
to the degree-`z` branch sums (`eq:decoratedYZ` and `eq:transfer`). -/
theorem decorated_branch_step (n z : ℕ) (Y Z : ℝ) :
    let Y0 : ℝ := (z - 1).factorial * ∑ i ∈ range z, ((i : ℝ) + 1) * Y ^ i * Z ^ (z - i - 1)
    let Z0 : ℝ := (z - 1).factorial * ∑ i ∈ range z, ((z : ℝ) - i) * Y ^ i * Z ^ (z - i - 1)
    (((3 : ℝ) ^ n + 1) / 2 * Y0 + ((3 : ℝ) ^ n - 1) / 2 * Z0 =
        ((z - 1).factorial : ℝ) / 2 *
          ∑ i ∈ range z,
            (((3 : ℝ) ^ n + 1) * (i + 1) + ((3 : ℝ) ^ n - 1) * ((z : ℝ) - i)) *
              Y ^ i * Z ^ (z - i - 1)) ∧
      (((3 : ℝ) ^ n - 1) / 2 * Y0 + ((3 : ℝ) ^ n + 1) / 2 * Z0 =
        ((z - 1).factorial : ℝ) / 2 *
          ∑ i ∈ range z,
            (((3 : ℝ) ^ n - 1) * (i + 1) + ((3 : ℝ) ^ n + 1) * ((z : ℝ) - i)) *
              Y ^ i * Z ^ (z - i - 1)) := by
  dsimp only
  constructor
  · calc
      ((3 : ℝ) ^ n + 1) / 2 *
            ((z - 1).factorial * ∑ i ∈ range z, ((i : ℝ) + 1) * Y ^ i * Z ^ (z - i - 1)) +
          ((3 : ℝ) ^ n - 1) / 2 *
            ((z - 1).factorial * ∑ i ∈ range z, ((z : ℝ) - i) * Y ^ i * Z ^ (z - i - 1))
        = ∑ i ∈ range z,
            (((3 : ℝ) ^ n + 1) / 2 *
                ((z - 1).factorial * (((i : ℝ) + 1) * Y ^ i * Z ^ (z - i - 1))) +
              ((3 : ℝ) ^ n - 1) / 2 *
                ((z - 1).factorial * (((z : ℝ) - i) * Y ^ i * Z ^ (z - i - 1)))) := by
          simp only [mul_sum, sum_add_distrib]
      _ = ((z - 1).factorial : ℝ) / 2 *
            ∑ i ∈ range z,
              (((3 : ℝ) ^ n + 1) * (i + 1) + ((3 : ℝ) ^ n - 1) * ((z : ℝ) - i)) *
                Y ^ i * Z ^ (z - i - 1) := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          ring
  · calc
      ((3 : ℝ) ^ n - 1) / 2 *
            ((z - 1).factorial * ∑ i ∈ range z, ((i : ℝ) + 1) * Y ^ i * Z ^ (z - i - 1)) +
          ((3 : ℝ) ^ n + 1) / 2 *
            ((z - 1).factorial * ∑ i ∈ range z, ((z : ℝ) - i) * Y ^ i * Z ^ (z - i - 1))
        = ∑ i ∈ range z,
            (((3 : ℝ) ^ n - 1) / 2 *
                ((z - 1).factorial * (((i : ℝ) + 1) * Y ^ i * Z ^ (z - i - 1))) +
              ((3 : ℝ) ^ n + 1) / 2 *
                ((z - 1).factorial * (((z : ℝ) - i) * Y ^ i * Z ^ (z - i - 1)))) := by
          simp only [mul_sum, sum_add_distrib]
      _ = ((z - 1).factorial : ℝ) / 2 *
            ∑ i ∈ range z,
              (((3 : ℝ) ^ n - 1) * (i + 1) + ((3 : ℝ) ^ n + 1) * ((z : ℝ) - i)) *
                Y ^ i * Z ^ (z - i - 1) := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          ring

/-- Numerator polynomial of the `n`-fold decorated Bethe-lattice recurrence `f_{n,z}(W)`
(`eq:recurnz`). -/
def recurNum (n z : ℕ) (W : ℝ) : ℝ :=
  ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * W ^ i

lemma recurNum_def (n z : ℕ) (W : ℝ) :
    recurNum n z W =
      ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * W ^ i :=
  rfl

/-- Denominator polynomial of the `n`-fold decorated Bethe-lattice recurrence `f_{n,z}(W)`
(`eq:recurnz`). -/
def recurDen (n z : ℕ) (W : ℝ) : ℝ :=
  ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * W ^ i

lemma recurDen_def (n z : ℕ) (W : ℝ) :
    recurDen n z W =
      ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * W ^ i :=
  rfl

/-- Ratio recurrence map `f_{n,z}(W) = Y_{M+1}^{(n)} / Z_{M+1}^{(n)}` for the `n`-fold decorated
Bethe lattice of coordination number `z` (`eq:recurnz`). -/
noncomputable def recurMap (n z : ℕ) (W : ℝ) : ℝ :=
  recurNum n z W / recurDen n z W

lemma recurMap_def (n z : ℕ) (W : ℝ) : recurMap n z W = recurNum n z W / recurDen n z W :=
  rfl

private lemma recur_coeff_num_pos (n z i : ℕ) (hi : i < z) :
    0 < (3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ) := by
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hz : (1 : ℝ) ≤ (z : ℝ) := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt hi)
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  nlinarith

private lemma recur_coeff_den_pos (n z i : ℕ) (hi : i < z) :
    0 < (3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ) := by
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hi_le : (i : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  nlinarith

/-- Positivity of the numerator polynomial `recurNum n z W` for `z ≥ 1` and `W ≥ 0`. -/
theorem recurNum_pos (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    0 < recurNum n z W := by
  unfold recurNum
  refine sum_pos' (fun i hi ↦ mul_nonneg
      (le_of_lt (recur_coeff_num_pos n z i (mem_range.mp hi))) (pow_nonneg hW i))
    ⟨0, mem_range.mpr hz, by simpa using recur_coeff_num_pos n z 0 hz⟩

/-- Positivity of the denominator polynomial `recurDen n z W` for `z ≥ 1` and `W ≥ 0`. -/
theorem recurDen_pos (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    0 < recurDen n z W := by
  unfold recurDen
  refine sum_pos' (fun i hi ↦ mul_nonneg
      (le_of_lt (recur_coeff_den_pos n z i (mem_range.mp hi))) (pow_nonneg hW i))
    ⟨0, mem_range.mpr hz, by simpa using recur_coeff_den_pos n z 0 hz⟩

/-- Positivity of `f_{n,z}(W)` for `z ≥ 1` and `W ≥ 0`. -/
theorem recurMap_pos (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    0 < recurMap n z W :=
  div_pos (recurNum_pos n hz hW) (recurDen_pos n hz hW)

/-- Value of `f_{n,z}` at `W = 0`: `f_{n,z}(0) = (3^n(z + 1) - z + 1) / (3^n(z + 1) + z - 1)`
(Section 2.1). -/
@[simp]
theorem recurMap_zero (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    recurMap n z 0 =
      ((3 : ℝ) ^ n * ((z : ℝ) + 1) - (z : ℝ) + 1) /
        ((3 : ℝ) ^ n * ((z : ℝ) + 1) + (z : ℝ) - 1) := by
  rw [recurMap_def, recurNum, recurDen, sum_eq_single 0, sum_eq_single 0]
  · simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, sub_zero]
    ring
  · intro i _ hi0
    simp [hi0]
  · intro h0
    exact absurd (mem_range.mpr hz) h0
  · intro i _ hi0
    simp [hi0]
  · intro h0
    exact absurd (mem_range.mpr hz) h0

/-- The disordered state `W = 1` is a fixed point of `f_{n,z}` for every `n` and `z ≥ 1`
(Section 2.1). -/
@[simp]
theorem recurMap_one (n : ℕ) {z : ℕ} (hz : 1 ≤ z) : recurMap n z 1 = 1 := by
  rw [recurMap_def, recurNum, recurDen]
  have hsum :
      ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (1 : ℝ) ^ i =
        ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (1 : ℝ) ^ i := by
    simp only [one_pow, mul_one]
    rw [← sum_range_reflect_eq
      (fun i ↦ (3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) z]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ z - 1 := Nat.le_sub_one_of_lt (mem_range.mp hi)
    have hcast : ((z - 1 - i : ℕ) : ℝ) = (z : ℝ) - 1 - (i : ℝ) := by
      rw [Nat.cast_sub hi_le, Nat.cast_sub hz, Nat.cast_one]
    rw [hcast]
    ring
  rw [hsum]
  exact div_self (ne_of_gt (by simpa [recurDen] using recurDen_pos n hz zero_le_one))

/-- Spin-flip inversion symmetry `f_{n,z}(W⁻¹) = f_{n,z}(W)⁻¹` for `W ≠ 0` (Section 2.1). -/
theorem recurMap_inv (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : W ≠ 0) :
    recurMap n z W⁻¹ = (recurMap n z W)⁻¹ := by
  rw [recurMap_def, recurMap_def, inv_div]
  have hWpow : W ^ (z - 1) ≠ 0 := pow_ne_zero _ hW
  have hnum : W ^ (z - 1) * recurNum n z W⁻¹ = recurDen n z W := by
    unfold recurNum recurDen
    rw [mul_sum, ← sum_range_reflect_eq (fun i ↦
      ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * W ^ i) z]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ z - 1 := Nat.le_sub_one_of_lt (mem_range.mp hi)
    have hcast : ((z - 1 - i : ℕ) : ℝ) = (z : ℝ) - 1 - (i : ℝ) := by
      rw [Nat.cast_sub hi_le, Nat.cast_sub hz, Nat.cast_one]
    have hpow_eq : W ^ (z - 1) * (W⁻¹) ^ i = W ^ (z - 1 - i) := by
      rw [inv_pow, ← pow_sub₀ W hW hi_le]
    rw [hcast]
    calc
      W ^ (z - 1) * (((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (W⁻¹) ^ i)
        = ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) *
            (W ^ (z - 1) * (W⁻¹) ^ i) := by ring
      _ = ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * ((z : ℝ) - 1 - (i : ℝ)) - 1 + (z : ℝ)) *
            W ^ (z - 1 - i) := by
          rw [hpow_eq]
          ring
  have hden : W ^ (z - 1) * recurDen n z W⁻¹ = recurNum n z W := by
    unfold recurNum recurDen
    rw [mul_sum, ← sum_range_reflect_eq (fun i ↦
      ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * W ^ i) z]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ z - 1 := Nat.le_sub_one_of_lt (mem_range.mp hi)
    have hcast : ((z - 1 - i : ℕ) : ℝ) = (z : ℝ) - 1 - (i : ℝ) := by
      rw [Nat.cast_sub hi_le, Nat.cast_sub hz, Nat.cast_one]
    have hpow_eq : W ^ (z - 1) * (W⁻¹) ^ i = W ^ (z - 1 - i) := by
      rw [inv_pow, ← pow_sub₀ W hW hi_le]
    rw [hcast]
    calc
      W ^ (z - 1) * (((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (W⁻¹) ^ i)
        = ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
            (W ^ (z - 1) * (W⁻¹) ^ i) := by ring
      _ = ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * ((z : ℝ) - 1 - (i : ℝ)) + 1 - (z : ℝ)) *
            W ^ (z - 1 - i) := by
          rw [hpow_eq]
          ring
  calc
    recurNum n z W⁻¹ / recurDen n z W⁻¹
      = (W ^ (z - 1) * recurNum n z W⁻¹) / (W ^ (z - 1) * recurDen n z W⁻¹) := by
        rw [mul_div_mul_left _ _ hWpow]
    _ = recurDen n z W / recurNum n z W := by rw [hnum, hden]

/-- Strict monotonicity of `f_{n,z}` on `[0, ∞)` for `z ≥ 2` (Section 2.1). -/
theorem recurMap_strictMonoOn (n : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    StrictMonoOn (recurMap n z) (Set.Ici 0) := by
  intro W₁ hW₁ W₂ hW₂ hlt
  have hz1 : 1 ≤ z := by omega
  have hden₁ : 0 < recurDen n z W₁ := recurDen_pos n hz1 hW₁
  have hden₂ : 0 < recurDen n z W₂ := recurDen_pos n hz1 hW₂
  rw [recurMap_def, recurMap_def, div_lt_div_iff₀ hden₁ hden₂]
  set a : ℕ → ℝ := fun i ↦ (3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)
  set b : ℕ → ℝ := fun i ↦ (3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)
  have hdiff :
      recurNum n z W₂ * recurDen n z W₁ - recurNum n z W₁ * recurDen n z W₂ =
        ∑ i ∈ range z, ∑ j ∈ range z,
          (a i * b j - a j * b i) * (W₂ ^ i * W₁ ^ j) := by
    have h1 : recurNum n z W₂ * recurDen n z W₁ =
        ∑ i ∈ range z, ∑ j ∈ range z, (a i * W₂ ^ i) * (b j * W₁ ^ j) := by
      unfold recurNum recurDen
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
    have h2 : recurNum n z W₁ * recurDen n z W₂ =
        ∑ i ∈ range z, ∑ j ∈ range z, (a j * W₁ ^ j) * (b i * W₂ ^ i) := by
      rw [mul_comm]
      unfold recurNum recurDen
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp [a, b]
      ring
    rw [h1, h2, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hpos := skew_double_sum_pos hz
    (fun i j ↦ a i * b j - a j * b i) (fun i ↦ W₂ ^ i) (fun j ↦ W₁ ^ j)
    (fun i j ↦ by ring)
    (fun i j hji ↦ by
      have hcross : a i * b j - a j * b i =
          4 * ((3 : ℝ) ^ n * ((z : ℝ) + 1)) * ((i : ℝ) - (j : ℝ)) := by
        dsimp [a, b]
        ring
      rw [hcross]
      have hijr : 0 < (i : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hji)
      positivity)
    (fun _ _ hji ↦ cross_pow_nonneg hW₁ hlt hji)
    (by simp [sub_pos.mpr hlt])
  linarith [hdiff]

/-- Normalized central-spin polarization `m_z(W) = ∑_{i=0}^z (z/2 - i) W^i / ∑_{i=0}^z W^i`
(`eq:sz-exact`). -/
noncomputable def magnetization (z : ℕ) (W : ℝ) : ℝ :=
  (∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * W ^ i) / ∑ i ∈ range (z + 1), W ^ i

lemma magnetization_def (z : ℕ) (W : ℝ) :
    magnetization z W =
      (∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * W ^ i) / ∑ i ∈ range (z + 1), W ^ i :=
  rfl

/-- Central-spin polarization at `W = 0`: `m_z(0) = z / 2` (Section 2). -/
@[simp]
theorem magnetization_zero (z : ℕ) : magnetization z 0 = (z : ℝ) / 2 := by
  rw [magnetization_def, sum_eq_single 0, sum_eq_single 0]
  · simp
  · intro i _ hi0
    simp [hi0]
  · intro h0
    exact absurd (mem_range.mpr (Nat.succ_pos z)) h0
  · intro i _ hi0
    simp [hi0]
  · intro h0
    exact absurd (mem_range.mpr (Nat.succ_pos z)) h0

/-- Central-spin polarization vanishes in the disordered state `W = 1`: `m_z(1) = 0`
(Section 2). -/
@[simp]
theorem magnetization_one (z : ℕ) : magnetization z 1 = 0 := by
  rw [magnetization_def]
  have hnum : ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * (1 : ℝ) ^ i = 0 := by
    simp only [one_pow, mul_one]
    have href :
        ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) =
          ∑ i ∈ range (z + 1), -((z : ℝ) / 2 - (i : ℝ)) := by
      rw [← sum_range_reflect_eq (fun i ↦ ((z : ℝ) / 2 - (i : ℝ))) (z + 1)]
      refine sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hcast : ((z + 1 - 1 - i : ℕ) : ℝ) = (z : ℝ) - (i : ℝ) := by
        simp only [Nat.add_sub_cancel]
        exact Nat.cast_sub hi_le
      rw [hcast]
      ring
    rw [sum_neg_distrib] at href
    linarith
  rw [hnum, zero_div]

/-- Spin-flip antisymmetry `m_z(W⁻¹) = -m_z(W)` for `W ≠ 0` (Section 2). -/
theorem magnetization_inv (z : ℕ) {W : ℝ} (hW : W ≠ 0) :
    magnetization z W⁻¹ = -magnetization z W := by
  rw [magnetization_def, magnetization_def, ← neg_div]
  have hWpow : W ^ z ≠ 0 := pow_ne_zero z hW
  have hnum :
      W ^ z * ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * (W⁻¹) ^ i =
        -∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * W ^ i := by
    rw [mul_sum, ← sum_neg_distrib,
      ← sum_range_reflect_eq (fun i ↦ -(((z : ℝ) / 2 - (i : ℝ)) * W ^ i)) (z + 1)]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcast : ((z + 1 - 1 - i : ℕ) : ℝ) = (z : ℝ) - (i : ℝ) := by
      simp only [Nat.add_sub_cancel]
      exact Nat.cast_sub hi_le
    have hpow_eq : W ^ z * (W⁻¹) ^ i = W ^ (z - i) := by
      rw [inv_pow, ← pow_sub₀ W hW hi_le]
    simp only [Nat.add_sub_cancel]
    calc
      W ^ z * (((z : ℝ) / 2 - (i : ℝ)) * (W⁻¹) ^ i)
        = ((z : ℝ) / 2 - (i : ℝ)) * (W ^ z * (W⁻¹) ^ i) := by ring
      _ = -(((z : ℝ) / 2 - ((z + 1 - 1 - i : ℕ) : ℝ)) * W ^ (z - i)) := by
          rw [hpow_eq, hcast]
          ring
  have hden : W ^ z * ∑ i ∈ range (z + 1), (W⁻¹) ^ i = ∑ i ∈ range (z + 1), W ^ i := by
    rw [mul_sum, ← sum_range_reflect_eq (fun i ↦ W ^ i) (z + 1)]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpow_eq : W ^ z * (W⁻¹) ^ i = W ^ (z - i) := by
      rw [inv_pow, ← pow_sub₀ W hW hi_le]
    simp only [Nat.add_sub_cancel]
    exact hpow_eq
  calc
    (∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * (W⁻¹) ^ i) /
        ∑ i ∈ range (z + 1), (W⁻¹) ^ i
      = (W ^ z * ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * (W⁻¹) ^ i) /
          (W ^ z * ∑ i ∈ range (z + 1), (W⁻¹) ^ i) := by
        rw [mul_div_mul_left _ _ hWpow]
    _ = (-∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * W ^ i) /
          ∑ i ∈ range (z + 1), W ^ i := by
        rw [hnum, hden]

/-- Strict antitonicity of `m_z` on `[0, ∞)` for `z ≥ 1` (Section 2). -/
theorem magnetization_strictAntiOn {z : ℕ} (hz : 1 ≤ z) :
    StrictAntiOn (magnetization z) (Set.Ici 0) := by
  intro W₁ hW₁ W₂ hW₂ hlt
  have hden_pos : ∀ {W : ℝ}, 0 ≤ W → 0 < ∑ i ∈ range (z + 1), W ^ i := by
    intro W hW
    exact sum_pos' (fun i _ ↦ pow_nonneg hW i) ⟨0, mem_range.mpr (Nat.succ_pos z), by simp⟩
  have hden₁ := hden_pos hW₁
  have hden₂ := hden_pos hW₂
  rw [magnetization_def, magnetization_def, div_lt_div_iff₀ hden₂ hden₁]
  set a : ℕ → ℝ := fun i ↦ (z : ℝ) / 2 - (i : ℝ)
  have hdiff :
      (∑ i ∈ range (z + 1), a i * W₁ ^ i) * (∑ j ∈ range (z + 1), W₂ ^ j) -
        (∑ i ∈ range (z + 1), a i * W₂ ^ i) * (∑ j ∈ range (z + 1), W₁ ^ j) =
      ∑ i ∈ range (z + 1), ∑ j ∈ range (z + 1),
        ((i : ℝ) - (j : ℝ)) * (W₂ ^ i * W₁ ^ j) := by
    have h1 : (∑ i ∈ range (z + 1), a i * W₁ ^ i) * (∑ j ∈ range (z + 1), W₂ ^ j) =
        ∑ i ∈ range (z + 1), ∑ j ∈ range (z + 1), (a j * W₁ ^ j) * W₂ ^ i := by
      rw [mul_comm, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    have h2 : (∑ i ∈ range (z + 1), a i * W₂ ^ i) * (∑ j ∈ range (z + 1), W₁ ^ j) =
        ∑ i ∈ range (z + 1), ∑ j ∈ range (z + 1), (a i * W₂ ^ i) * W₁ ^ j := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
    rw [h1, h2, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp [a]
    ring
  have hz2 : 2 ≤ z + 1 := Nat.add_le_add_right hz 1
  have hpos := skew_double_sum_pos hz2
    (fun i j ↦ (i : ℝ) - (j : ℝ)) (fun i ↦ W₂ ^ i) (fun j ↦ W₁ ^ j)
    (fun i j ↦ by ring)
    (fun i j hji ↦ sub_pos.mpr (Nat.cast_lt.mpr hji))
    (fun _ _ hji ↦ cross_pow_nonneg hW₁ hlt hji)
    (by simp [sub_pos.mpr hlt])
  linarith [hdiff]

/-- Positive magnetization in the antiferromagnetically ordered regime `0 ≤ W < 1` (`z ≥ 1`). -/
theorem magnetization_pos_of_lt_one {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW0 : 0 ≤ W) (hW1 : W < 1) :
    0 < magnetization z W := by
  have h := magnetization_strictAntiOn hz hW0 (zero_le_one (α := ℝ)) hW1
  rwa [magnetization_one] at h

end Papers.arxiv_2103_11819
