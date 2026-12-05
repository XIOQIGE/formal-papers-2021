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

public import Papers.arxiv_2103_11819.LoopOperator
import Mathlib.Data.Matrix.Basic

/-!
# Continuous Decoration Interpolation and Ferromagnetic–Antiferromagnetic Duality

This module formalizes Sections 4, 4.1, 4.2, and 4.2.1 of Nicholas Pomata, *Order, Disorder, and
Transitions in Decorated AKLT States on Bethe Lattices* (`arXiv:2103.11819v1`):

- Continuous interpolation parameter `γ = (3^n - 1) / (3^n + 1)` and `Γ = (1 + γ) / (1 - γ)`
  (`eq:gamma-def`), together with the continuous recurrence map `f_{γ,z}(W)` (`eq:fcont`), its
  boundary values, self-dual decoupling at `γ = 1`, and strict monotonicity/antitonicity.
- Section 4.1: the onsite-deformed single decoration (`a = sqrt(2 γ)`) reproducing `f_{γ,z}`.
- Section 4.2: the `4 × 4` virtual-density-matrix transfer operators `s_2` and `A_2`, their
  commutation and exact `n`-th power formulas `(s_2 A_2)^n s_2 = A_2^n s_2^{n + 1}`, and the
  frustrated interpolation `s_2 + δ^2 s_2 A_2 s_2` (`eq:interpolation-values`) with exact
  proportionality factors to the `n`-fold decorated transfer operators.
- Section 4.2.1: the ferromagnetic–antiferromagnetic duality
  `f_{γ⁻¹,z}(W) = f_{γ,z}(W⁻¹) = f_{γ,z}(W)⁻¹`, parameter duality `γ ↔ γ⁻¹`, and site
  decoupling via an orthogonal `O(4)` transformation at the self-dual point `γ = 1, δ = sqrt(2)`.

## Source correspondence

- `gammaOfDecorations`, `gammaParam`, `contRecurMap`, `contRecurMap_zero`, `contRecurMap_one`,
  `contRecurMap_selfDual`, `contRecurMap_strictMonoOn`, `contRecurMap_strictAntiOn`,
  `contRecurMap_gammaOfDecorations`: Section 4, `eq:gamma-def` and `eq:fcont`.
- `deformedTransferMat`, `deformedTransferMat_eq_decorated`, `deformedTransferMat_branch_step`,
  `deformedTransferMat_branch_ratio`: Section 4.1.
- `singletPairMat`, `projectorPairMat`, `projectorPairMat_pow`, `decoratedFullTransferMat_pow`,
  `frustratedFullTransferMat_even`, `frustratedFullTransferMat_odd`,
  `frustratedFullTransferMat_prop_decorated_even`,
  `frustratedFullTransferMat_prop_decorated_odd`: Section 4.2, `eq:interpolation-values`.
- `interpolation_delta_duality`, `contRecurMap_inv_gamma`, `contRecurMap_inv_arg`,
  `decouplingUnitMap_orthogonal`, `decouplingUnitMap_mul_transpose`,
  `frustratedFullTransferMat_sqrt_two`, `frustratedFullTransferMat_sqrt_two_mulVec`: Section 4.2.1.

## Formalization notes

In Section 4.2 (`manuscript.tex:997`, the unnumbered display for the `4 × 4` matrix `A`), the
`(4, 4)` entry `A_{4,4}` is printed as `0` instead of `1`; with `A_{4,4} = 1`, `s_2` and `A_2`
commute and all power and interpolation formulas hold identically for all `n ≥ 0`. In Section 4.2.1
(`manuscript.tex:1111`, the unnumbered display for the virtual-pair to singlet-triplet map), the
first term prints `\wket{0}(\bra{\up\down} - \bra{\down\up})` instead of
`\wket{s}(\bra{\up\down} - \bra{\down\up})`; `decouplingUnitMap` uses the intended singlet basis
vector `\wket{s}`. See `Papers/arxiv_2103_11819/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2103_11819/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2103_11819

open Finset Matrix

/-- Continuous decoration parameter `γ = (3^n - 1) / (3^n + 1)` (`eq:gamma-def`). -/
noncomputable def gammaOfDecorations (n : ℕ) : ℝ :=
  ((3 : ℝ) ^ n - 1) / ((3 : ℝ) ^ n + 1)

/-- Effective decoration fugacity `Γ = (1 + γ) / (1 - γ)` (`eq:gamma-def`). -/
noncomputable def gammaParam (γ : ℝ) : ℝ :=
  (1 + γ) / (1 - γ)

lemma gammaParam_def (γ : ℝ) : gammaParam γ = (1 + γ) / (1 - γ) :=
  rfl

/-- For every `n : ℕ`, `γ(n) = (3^n - 1) / (3^n + 1) ∈ [0, 1)`. -/
theorem gammaOfDecorations_mem_Ico (n : ℕ) :
    gammaOfDecorations n ∈ Set.Ico (0 : ℝ) 1 := by
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hden : 0 < (3 : ℝ) ^ n + 1 := by linarith
  refine ⟨div_nonneg (by linarith) (le_of_lt hden), ?_⟩
  rw [gammaOfDecorations, div_lt_one hden]
  linarith

/-- Inverse relation `Γ(γ(n)) = 3^n` (`eq:gamma-def`). -/
@[simp]
theorem gammaParam_gammaOfDecorations (n : ℕ) :
    gammaParam (gammaOfDecorations n) = (3 : ℝ) ^ n := by
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hden : (3 : ℝ) ^ n + 1 ≠ 0 := by linarith
  unfold gammaParam gammaOfDecorations
  field_simp [hden]
  ring

/-- Inverse relation `(Γ(γ) - 1) / (Γ(γ) + 1) = γ` for `γ ≠ 1` (`eq:gamma-def`). -/
theorem gammaOfDecorations_gammaParam {γ : ℝ} (hγ : γ ≠ 1) :
    (gammaParam γ - 1) / (gammaParam γ + 1) = γ := by
  have h1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  unfold gammaParam
  field_simp [h1]
  ring

/-- Numerator of the continuous-`γ` recurrence map `f_{γ,z}(W)` (`eq:fcont`). -/
def contRecurNum (γ : ℝ) (z : ℕ) (W : ℝ) : ℝ :=
  ∑ i ∈ range z, (((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)) * W ^ i

lemma contRecurNum_def (γ : ℝ) (z : ℕ) (W : ℝ) :
    contRecurNum γ z W =
      ∑ i ∈ range z, (((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)) * W ^ i :=
  rfl

/-- Denominator of the continuous-`γ` recurrence map `f_{γ,z}(W)` (`eq:fcont`). -/
def contRecurDen (γ : ℝ) (z : ℕ) (W : ℝ) : ℝ :=
  ∑ i ∈ range z, (((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ))) * W ^ i

lemma contRecurDen_def (γ : ℝ) (z : ℕ) (W : ℝ) :
    contRecurDen γ z W =
      ∑ i ∈ range z, (((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ))) * W ^ i :=
  rfl

/-- Continuous-`γ` recurrence map `f_{γ,z}(W)` (`eq:fcont`). -/
noncomputable def contRecurMap (γ : ℝ) (z : ℕ) (W : ℝ) : ℝ :=
  contRecurNum γ z W / contRecurDen γ z W

lemma contRecurMap_def (γ : ℝ) (z : ℕ) (W : ℝ) :
    contRecurMap γ z W = contRecurNum γ z W / contRecurDen γ z W :=
  rfl

/-- Positivity of `contRecurDen γ z W` for `γ ≥ 0`, `z ≥ 1`, and `W ≥ 0`. -/
theorem contRecurDen_pos {γ : ℝ} (hγ : 0 ≤ γ) {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    0 < contRecurDen γ z W := by
  unfold contRecurDen
  refine sum_pos' (fun i hi ↦ ?_) ⟨0, mem_range.mpr hz, ?_⟩
  · have hi_lt : (i : ℝ) < (z : ℝ) := Nat.cast_lt.mpr (mem_range.mp hi)
    have hcoeff : 0 < ((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ)) := by nlinarith
    exact mul_nonneg (le_of_lt hcoeff) (pow_nonneg hW i)
  · have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
    simp only [Nat.cast_zero, zero_add, sub_zero, pow_zero, mul_one]
    linarith

/-- Positivity of `contRecurMap γ z W` for `γ ≥ 0`, `z ≥ 1`, and `W ≥ 0`. -/
theorem contRecurMap_pos {γ : ℝ} (hγ : 0 ≤ γ) {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    0 < contRecurMap γ z W := by
  rw [contRecurMap_def]
  refine div_pos ?_ (contRecurDen_pos hγ hz hW)
  unfold contRecurNum
  refine sum_pos' (fun i hi ↦ ?_) ⟨0, mem_range.mpr hz, ?_⟩
  · have hi_lt : (i : ℝ) < (z : ℝ) := Nat.cast_lt.mpr (mem_range.mp hi)
    have hcoeff : 0 < ((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1) := by nlinarith
    exact mul_nonneg (le_of_lt hcoeff) (pow_nonneg hW i)
  · have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
    simp only [Nat.cast_zero, sub_zero, zero_add, pow_zero, mul_one]
    nlinarith

/-- Boundary value of `f_{γ,z}` at `W = 0`: `f_{γ,z}(0) = (z γ + 1) / (γ + z)` (`eq:fcont`). -/
theorem contRecurMap_zero (γ : ℝ) {z : ℕ} (hz : 1 ≤ z) :
    contRecurMap γ z 0 = ((z : ℝ) * γ + 1) / (γ + (z : ℝ)) := by
  rw [contRecurMap_def, contRecurNum, contRecurDen, sum_eq_single 0, sum_eq_single 0]
  · simp only [Nat.cast_zero, sub_zero, zero_add, pow_zero, mul_one, one_mul]
  · intro i _ hi0
    simp [hi0]
  · intro h0
    exact absurd (mem_range.mpr hz) h0
  · intro i _ hi0
    simp [hi0]
  · intro h0
    exact absurd (mem_range.mpr hz) h0

private lemma sum_range_sub_eq_sum_range_add (z : ℕ) :
    ∑ i ∈ range z, ((z : ℝ) - (i : ℝ)) = ∑ i ∈ range z, ((i : ℝ) + 1) := by
  induction z with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ, Nat.cast_succ]
    have h1 :
        ∑ x ∈ range k, ((k : ℝ) + 1 - (x : ℝ)) =
          (∑ x ∈ range k, ((k : ℝ) - (x : ℝ))) + (k : ℝ) := by
      have : ∀ x ∈ range k, ((k : ℝ) + 1 - (x : ℝ)) = ((k : ℝ) - (x : ℝ)) + 1 := fun x _ ↦ by
        ring
      rw [sum_congr rfl this, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [h1, ih]
    ring

/-- At `W = 1`, `f_{γ,z}(1) = 1` whenever `γ ≠ -1` and `z ≥ 1` (`eq:fcont`). -/
theorem contRecurMap_one {γ : ℝ} (hγ : γ ≠ -1) {z : ℕ} (hz : 1 ≤ z) :
    contRecurMap γ z 1 = 1 := by
  rw [contRecurMap_def]
  have hsum := sum_range_sub_eq_sum_range_add z
  have hden_eq :
      contRecurDen γ z 1 = (1 + γ) * ∑ i ∈ range z, ((i : ℝ) + 1) := by
    unfold contRecurDen
    simp only [one_pow, mul_one, sum_add_distrib, ← sum_mul]
    rw [hsum]
    simp only [sum_add_distrib]
    ring
  have hnum_eq :
      contRecurNum γ z 1 = (1 + γ) * ∑ i ∈ range z, ((i : ℝ) + 1) := by
    unfold contRecurNum
    simp only [one_pow, mul_one, sum_add_distrib, ← sum_mul]
    rw [hsum]
    simp only [sum_add_distrib]
    ring
  have hpos : 0 < ∑ i ∈ range z, ((i : ℝ) + 1) :=
    sum_pos (fun i _ ↦ by positivity) ⟨0, mem_range.mpr hz⟩
  have h1γ : 1 + γ ≠ 0 := by
    intro h0
    apply hγ
    linarith
  have hden_ne : contRecurDen γ z 1 ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero h1γ (ne_of_gt hpos)
  rw [hnum_eq, ← hden_eq, div_self hden_ne]

/-- At the self-dual point `γ = 1`, neighboring Bethe-lattice spins decouple completely:
`f_{1,z}(W) = 1` for all `z ≥ 1` and `W ≥ 0` (Section 4.2.1). -/
theorem contRecurMap_selfDual {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    contRecurMap 1 z W = 1 := by
  have hden_pos : 0 < contRecurDen 1 z W := contRecurDen_pos zero_le_one hz hW
  have hnum_eq : contRecurNum 1 z W = contRecurDen 1 z W := by
    unfold contRecurNum contRecurDen
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [contRecurMap_def, hnum_eq, div_self (ne_of_gt hden_pos)]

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

/-- Strict monotonicity of `f_{γ,z}` on `[0, ∞)` for `0 ≤ γ < 1` and `z ≥ 2` (`eq:fcont`). -/
theorem contRecurMap_strictMonoOn {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {z : ℕ} (hz : 2 ≤ z) :
    StrictMonoOn (contRecurMap γ z) (Set.Ici 0) := by
  intro W₁ hW₁ W₂ hW₂ hlt
  have hz1 : 1 ≤ z := by omega
  have hden₁ : 0 < contRecurDen γ z W₁ := contRecurDen_pos hγ0 hz1 hW₁
  have hden₂ : 0 < contRecurDen γ z W₂ := contRecurDen_pos hγ0 hz1 hW₂
  rw [contRecurMap_def, contRecurMap_def, div_lt_div_iff₀ hden₁ hden₂]
  set a : ℕ → ℝ := fun i ↦ ((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)
  set b : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ))
  have hdiff :
      contRecurNum γ z W₂ * contRecurDen γ z W₁ -
          contRecurNum γ z W₁ * contRecurDen γ z W₂ =
        ∑ i ∈ range z, ∑ j ∈ range z,
          (a i * b j - a j * b i) * (W₂ ^ i * W₁ ^ j) := by
    have h1 : contRecurNum γ z W₂ * contRecurDen γ z W₁ =
        ∑ i ∈ range z, ∑ j ∈ range z, (a i * W₂ ^ i) * (b j * W₁ ^ j) := by
      unfold contRecurNum contRecurDen
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
    have h2 : contRecurNum γ z W₁ * contRecurDen γ z W₂ =
        ∑ i ∈ range z, ∑ j ∈ range z, (a j * W₁ ^ j) * (b i * W₂ ^ i) := by
      rw [mul_comm]
      unfold contRecurNum contRecurDen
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
  have h1mγ2 : 0 < 1 - γ ^ 2 := by nlinarith
  have hpos := skew_double_sum_pos hz
    (fun i j ↦ a i * b j - a j * b i) (fun i ↦ W₂ ^ i) (fun j ↦ W₁ ^ j)
    (fun i j ↦ by ring)
    (fun i j hji ↦ by
      have hcross : a i * b j - a j * b i =
          (1 - γ ^ 2) * ((z : ℝ) + 1) * ((i : ℝ) - (j : ℝ)) := by
        dsimp [a, b]
        ring
      rw [hcross]
      have hijr : 0 < (i : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hji)
      positivity)
    (fun _ _ hji ↦ cross_pow_nonneg hW₁ hlt hji)
    (by simp [sub_pos.mpr hlt])
  linarith [hdiff]

/-- Equivalence between the continuous-`γ` recurrence map at `γ = (3^n - 1) / (3^n + 1)` and
the `n`-fold decorated recurrence map `f_{n,z}(W)` (`eq:fcont`). -/
theorem contRecurMap_gammaOfDecorations (n z : ℕ) (W : ℝ) :
    contRecurMap (gammaOfDecorations n) z W = recurMap n z W := by
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h3p1 : (3 : ℝ) ^ n + 1 ≠ 0 := by linarith
  have h2_3p1 : 2 * ((3 : ℝ) ^ n + 1) ≠ 0 := by linarith
  have hnum :
      2 * ((3 : ℝ) ^ n + 1) * contRecurNum (gammaOfDecorations n) z W =
        2 * recurNum n z W := by
    unfold contRecurNum gammaOfDecorations
    rw [recurNum_def, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    field_simp [h3p1]
    ring
  have hden :
      2 * ((3 : ℝ) ^ n + 1) * contRecurDen (gammaOfDecorations n) z W =
        2 * recurDen n z W := by
    unfold contRecurDen gammaOfDecorations
    rw [recurDen_def, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    field_simp [h3p1]
    ring
  rw [contRecurMap_def, recurMap_def]
  rw [← mul_div_mul_left (contRecurNum _ z W) (contRecurDen _ z W) h2_3p1, hnum, hden]
  rw [mul_div_mul_left _ _ (by norm_num)]

/-- Deformed `2 × 2` single-decoration transfer matrix `[[2, a^2], [a^2, 2]]` (Section 4.1). -/
def deformedTransferMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, a ^ 2; a ^ 2, 2]

/-- Matching the deformed single-decoration transfer matrix at `a^2 = 2 γ` with the `n`-fold
decorated transfer matrix `decoratedTransferMat ^ n` when `γ = (3^n - 1) / (3^n + 1)`
(Section 4.1). -/
theorem deformedTransferMat_eq_decorated (n : ℕ) {a : ℝ}
    (ha : a ^ 2 = 2 * gammaOfDecorations n) :
    (((3 : ℝ) ^ n + 1) / 4) • deformedTransferMat a = decoratedTransferMat ^ n := by
  rw [decoratedTransferMat_pow n]
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h3p1 : (3 : ℝ) ^ n + 1 ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deformedTransferMat, ha, gammaOfDecorations] <;>
    field_simp [h3p1] <;>
    ring

/-- Single-branch action of the deformed transfer matrix `[[2, a^2], [a^2, 2]]` at `a^2 = 2 γ`
on the `(z - 1)`-fold symmetrized branch weights `(Y_0, Z_0)` (Section 4.1). -/
theorem deformedTransferMat_branch_step (γ : ℝ) {a : ℝ} (ha : a ^ 2 = 2 * γ)
    (z : ℕ) (Y Z : ℝ) :
    let Y0 : ℝ := ((z - 1).factorial : ℝ) *
      ∑ i ∈ range z, ((i : ℝ) + 1) * Y ^ i * Z ^ (z - i - 1)
    let Z0 : ℝ := ((z - 1).factorial : ℝ) *
      ∑ i ∈ range z, ((z : ℝ) - (i : ℝ)) * Y ^ i * Z ^ (z - i - 1)
    (deformedTransferMat a *ᵥ ![Y0, Z0]) 0 =
      2 * ((z - 1).factorial : ℝ) *
        ∑ i ∈ range z, (((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)) *
          Y ^ i * Z ^ (z - i - 1) ∧
    (deformedTransferMat a *ᵥ ![Y0, Z0]) 1 =
      2 * ((z - 1).factorial : ℝ) *
        ∑ i ∈ range z, (((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ))) *
          Y ^ i * Z ^ (z - i - 1) := by
  intro Y0 Z0
  constructor
  · simp only [deformedTransferMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha, Y0, Z0]
    rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  · simp only [deformedTransferMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha, Y0, Z0]
    rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring

/-- The ratio of the two entries after applying the deformed single-decoration transfer matrix at
`a^2 = 2 γ` to the symmetrized branch vector `(Y_0, Z_0)` reproduces the continuous recurrence map
`f_{γ,z}(Y / Z)` (Section 4.1). -/
theorem deformedTransferMat_branch_ratio (γ : ℝ) {a : ℝ} (ha : a ^ 2 = 2 * γ)
    {z : ℕ} (hz : 1 ≤ z) (Y : ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    let Y0 : ℝ := ((z - 1).factorial : ℝ) *
      ∑ i ∈ range z, ((i : ℝ) + 1) * Y ^ i * Z ^ (z - i - 1)
    let Z0 : ℝ := ((z - 1).factorial : ℝ) *
      ∑ i ∈ range z, ((z : ℝ) - (i : ℝ)) * Y ^ i * Z ^ (z - i - 1)
    (deformedTransferMat a *ᵥ ![Y0, Z0]) 0 / (deformedTransferMat a *ᵥ ![Y0, Z0]) 1 =
      contRecurMap γ z (Y / Z) := by
  intro Y0 Z0
  have hstep := deformedTransferMat_branch_step γ ha z Y Z
  have hpow : ∀ i ∈ range z, Y ^ i * Z ^ (z - i - 1) = Z ^ (z - 1) * (Y / Z) ^ i := by
    intro i hi
    have hiz : i < z := mem_range.mp hi
    have hsum_exp : i + (z - i - 1) = z - 1 := by omega
    have hZ_pow : Z ^ (z - 1) = Z ^ i * Z ^ (z - i - 1) := by
      rw [← pow_add, hsum_exp]
    rw [hZ_pow, div_pow]
    have hZi : Z ^ i ≠ 0 := pow_ne_zero i hZ
    field_simp [hZi]
  have hnum :
      (deformedTransferMat a *ᵥ ![Y0, Z0]) 0 =
        (2 * ((z - 1).factorial : ℝ) * Z ^ (z - 1)) * contRecurNum γ z (Y / Z) := by
    rw [hstep.1, contRecurNum_def, mul_assoc, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_assoc _ (Y ^ i), hpow i hi]
    ring
  have hden :
      (deformedTransferMat a *ᵥ ![Y0, Z0]) 1 =
        (2 * ((z - 1).factorial : ℝ) * Z ^ (z - 1)) * contRecurDen γ z (Y / Z) := by
    rw [hstep.2, contRecurDen_def, mul_assoc, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_assoc _ (Y ^ i), hpow i hi]
    ring
  have hfac : (2 * ((z - 1).factorial : ℝ) * Z ^ (z - 1)) ≠ 0 := by
    have hfact : ((z - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (z - 1))
    have hZp : Z ^ (z - 1) ≠ 0 := pow_ne_zero (z - 1) hZ
    exact mul_ne_zero (mul_ne_zero (by norm_num) hfact) hZp
  rw [hnum, hden, mul_div_mul_left _ _ hfac, contRecurMap_def]

/-- `4 × 4` singlet-pair operator `s_2` in the boundary density-matrix basis
`(|↑⟩⟨↑|, |↑⟩⟨↓|, |↓⟩⟨↑|, |↓⟩⟨↓|)` (Section 4.2). -/
def singletPairMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1;
     0, 0, -1, 0;
     0, -1, 0, 0;
     1, 0, 0, 0]

lemma singletPairMat_def :
    singletPairMat =
      !![0, 0, 0, 1;
         0, 0, -1, 0;
         0, -1, 0, 0;
         1, 0, 0, 0] :=
  rfl

/-- `4 × 4` spin-1 projector contraction operator `A_2` (Section 4.2, with `(4, 4)` entry `1`). -/
noncomputable def projectorPairMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 1 / 2;
     0, 0, 1 / 2, 0;
     0, 1 / 2, 0, 0;
     1 / 2, 0, 0, 1]

/-- `s_2` and `A_2` commute (Section 4.2). -/
theorem singletPairMat_comm_projectorPairMat :
    singletPairMat * projectorPairMat = projectorPairMat * singletPairMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singletPairMat, projectorPairMat]

/-- `s_2^2 = I_4` (Section 4.2). -/
theorem singletPairMat_sq : singletPairMat * singletPairMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singletPairMat]

/-- Closed-form `n`-th power `A_2^n` of the `4 × 4` projector-pair operator (Section 4.2). -/
theorem projectorPairMat_pow (n : ℕ) :
    projectorPairMat ^ n =
      (1 / (2 : ℝ) ^ (n + 1)) •
        !![(3 : ℝ) ^ n + 1, 0, 0, (3 : ℝ) ^ n - 1;
           0, 1 + (-1 : ℝ) ^ n, 1 - (-1 : ℝ) ^ n, 0;
           0, 1 - (-1 : ℝ) ^ n, 1 + (-1 : ℝ) ^ n, 0;
           (3 : ℝ) ^ n - 1, 0, 0, (3 : ℝ) ^ n + 1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  | succ n ih =>
    rw [pow_succ, ih, Matrix.smul_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projectorPairMat, pow_succ] <;>
      ring

private lemma singletPairMat_pow_two_mul (m : ℕ) :
    singletPairMat ^ (2 * m) = 1 := by
  rw [pow_mul, sq, singletPairMat_sq, one_pow]

private lemma singletPairMat_pow_two_mul_add_one (m : ℕ) :
    singletPairMat ^ (2 * m + 1) = singletPairMat := by
  rw [pow_succ, singletPairMat_pow_two_mul, one_mul]

/-- Closed-form transfer matrix `(s_2 A_2)^n s_2 = A_2^n s_2^{n + 1}` for `n` decorations
(Section 4.2). -/
theorem decoratedFullTransferMat_pow (n : ℕ) :
    (singletPairMat * projectorPairMat) ^ n * singletPairMat =
      (1 / (2 : ℝ) ^ (n + 1)) •
        !![(3 : ℝ) ^ n - (-1 : ℝ) ^ n, 0, 0, (3 : ℝ) ^ n + (-1 : ℝ) ^ n;
           0, 0, 2 * (-1 : ℝ) ^ (n + 1), 0;
           0, 2 * (-1 : ℝ) ^ (n + 1), 0, 0;
           (3 : ℝ) ^ n + (-1 : ℝ) ^ n, 0, 0, (3 : ℝ) ^ n - (-1 : ℝ) ^ n] := by
  have hcomm : (singletPairMat * projectorPairMat) ^ n =
      projectorPairMat ^ n * singletPairMat ^ n := by
    rw [singletPairMat_comm_projectorPairMat]
    exact Commute.mul_pow singletPairMat_comm_projectorPairMat.symm n
  rw [hcomm, mul_assoc, ← pow_succ, projectorPairMat_pow n]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, singletPairMat_pow_two_mul_add_one, Matrix.smul_mul]
    have hev : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, two_mul m⟩
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    rw [hev, hodd]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [singletPairMat] <;>
      ring
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, singletPairMat_pow_two_mul, mul_one]
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have hev : (-1 : ℝ) ^ (2 * (m + 1)) = 1 := Even.neg_one_pow ⟨m + 1, two_mul (m + 1)⟩
    rw [hodd, hev]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp <;>
      ring

/-- Frustrated single-decoration transfer operator `s_2 + δ^2 s_2 A_2 s_2` (Section 4.2). -/
noncomputable def frustratedFullTransferMat (δ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  singletPairMat + (δ ^ 2) • (singletPairMat * projectorPairMat * singletPairMat)

/-- Frustrated transfer matrix correspondence for even decoration counts:
`δ^2 = 2 γ / (2 - γ)` (`eq:interpolation-values`, `n` even). -/
theorem frustratedFullTransferMat_even {γ δ : ℝ} (hγ : γ ≠ 2)
    (hδ : δ ^ 2 = 2 * γ / (2 - γ)) :
    frustratedFullTransferMat δ =
      (2 / (2 - γ)) •
        !![γ, 0, 0, 1;
           0, 0, γ - 1, 0;
           0, γ - 1, 0, 0;
           1, 0, 0, γ] := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frustratedFullTransferMat, singletPairMat, projectorPairMat, hδ] <;>
    field_simp [h2γ] <;>
    ring

/-- Frustrated transfer matrix correspondence for odd decoration counts:
`δ^2 = 2 / (2 γ - 1)` (`eq:interpolation-values`, `n` odd). -/
theorem frustratedFullTransferMat_odd {γ δ : ℝ} (hγ : 2 * γ ≠ 1)
    (hδ : δ ^ 2 = 2 / (2 * γ - 1)) :
    frustratedFullTransferMat δ =
      (2 / (2 * γ - 1)) •
        !![1, 0, 0, γ;
           0, 0, 1 - γ, 0;
           0, 1 - γ, 0, 0;
           γ, 0, 0, 1] := by
  have h2γ : 2 * γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frustratedFullTransferMat, singletPairMat, projectorPairMat, hδ] <;>
    field_simp [h2γ] <;>
    ring

/-- Exact proportionality between the `(2m)`-fold decorated full transfer matrix
`(s_2 A_2)^{2m} s_2` and the frustrated transfer operator `s_2 + δ^2 s_2 A_2 s_2` for even
decoration counts (`eq:interpolation-values`). -/
theorem frustratedFullTransferMat_prop_decorated_even (m : ℕ) {δ : ℝ}
    (hδ : δ ^ 2 = 2 * gammaOfDecorations (2 * m) / (2 - gammaOfDecorations (2 * m))) :
    (singletPairMat * projectorPairMat) ^ (2 * m) * singletPairMat =
      (((3 : ℝ) ^ (2 * m) + 1) * (2 - gammaOfDecorations (2 * m)) / (2 : ℝ) ^ (2 * m + 2)) •
        frustratedFullTransferMat δ := by
  have hγ_lt : gammaOfDecorations (2 * m) < 1 := (gammaOfDecorations_mem_Ico (2 * m)).2
  have hγ_ne : gammaOfDecorations (2 * m) ≠ 2 := by linarith
  have h3p1_ne : (3 : ℝ) ^ (2 * m) + 1 ≠ 0 := by positivity
  have h2γ_eq :
      2 - gammaOfDecorations (2 * m) = ((3 : ℝ) ^ (2 * m) + 3) / ((3 : ℝ) ^ (2 * m) + 1) := by
    unfold gammaOfDecorations
    field_simp [h3p1_ne]
    ring
  have h3p3_ne : (3 : ℝ) ^ (2 * m) + 3 ≠ 0 := by positivity
  have hev : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, two_mul m⟩
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  rw [decoratedFullTransferMat_pow (2 * m), hev, hodd,
    frustratedFullTransferMat_even hγ_ne hδ, h2γ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaOfDecorations, pow_succ] <;>
    field_simp [h3p1_ne, h3p3_ne] <;>
    ring

/-- Exact proportionality between the `(2m + 1)`-fold decorated full transfer matrix
`(s_2 A_2)^{2m + 1} s_2` and the frustrated transfer operator `s_2 + δ^2 s_2 A_2 s_2` for odd
decoration counts `n = 2m + 1 ≥ 3` (`eq:interpolation-values`). -/
theorem frustratedFullTransferMat_prop_decorated_odd {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ : δ ^ 2 = 2 / (2 * gammaOfDecorations (2 * m + 1) - 1)) :
    (singletPairMat * projectorPairMat) ^ (2 * m + 1) * singletPairMat =
      (((3 : ℝ) ^ (2 * m + 1) + 1) * (2 * gammaOfDecorations (2 * m + 1) - 1) /
          (2 : ℝ) ^ (2 * m + 3)) •
        frustratedFullTransferMat δ := by
  have h3p1_ne : (3 : ℝ) ^ (2 * m + 1) + 1 ≠ 0 := by positivity
  have h2γ_eq :
      2 * gammaOfDecorations (2 * m + 1) - 1 =
        ((3 : ℝ) ^ (2 * m + 1) - 3) / ((3 : ℝ) ^ (2 * m + 1) + 1) := by
    unfold gammaOfDecorations
    field_simp [h3p1_ne]
    ring
  have h3_ge : (27 : ℝ) ≤ (3 : ℝ) ^ (2 * m + 1) := by
    have hpow : (3 : ℝ) ^ 3 ≤ (3 : ℝ) ^ (2 * m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h3m3_ne : (3 : ℝ) ^ (2 * m + 1) - 3 ≠ 0 := by linarith
  have hγ_ne : 2 * gammaOfDecorations (2 * m + 1) ≠ 1 := by
    intro h
    have h0 : 2 * gammaOfDecorations (2 * m + 1) - 1 = 0 := sub_eq_zero.mpr h
    rw [h2γ_eq, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact h3m3_ne h0
    · exact h3p1_ne h0
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  have hev : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 :=
    Even.neg_one_pow ⟨m + 1, by omega⟩
  have hp3 : (2 : ℝ) ^ (2 * m + 3) = (2 : ℝ) ^ (2 * m + 1 + 1) * 2 := by rw [← pow_succ]
  rw [decoratedFullTransferMat_pow (2 * m + 1), hodd, hev,
    frustratedFullTransferMat_odd hγ_ne hδ, h2γ_eq, hp3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaOfDecorations] <;>
    field_simp [h3p1_ne, h3m3_ne] <;>
    ring

/-- Duality exchange `γ ↔ γ⁻¹` relating the even- and odd-decoration interpolation parameters
in `eq:interpolation-values`: `2 γ⁻¹ / (2 - γ⁻¹) = 2 / (2 γ - 1)` (Section 4.2.1). -/
theorem interpolation_delta_duality {γ : ℝ} (hγ0 : γ ≠ 0) (hγ : 2 * γ ≠ 1) :
    2 * γ⁻¹ / (2 - γ⁻¹) = 2 / (2 * γ - 1) := by
  have h1 : 2 * γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have h2 : 2 - γ⁻¹ ≠ 0 := by
    intro h
    apply hγ
    field_simp [hγ0] at h
    linarith
  field_simp [hγ0, h1, h2]

/-- Ferromagnetic–antiferromagnetic duality under `γ ↦ γ⁻¹`:
`f_{γ⁻¹,z}(W) = f_{γ,z}(W)⁻¹` (Section 4.2.1). -/
theorem contRecurMap_inv_gamma {γ : ℝ} (hγ : γ ≠ 0) (z : ℕ) (W : ℝ) :
    contRecurMap γ⁻¹ z W = (contRecurMap γ z W)⁻¹ := by
  have hnum : contRecurNum γ⁻¹ z W = γ⁻¹ * contRecurDen γ z W := by
    unfold contRecurNum contRecurDen
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    field_simp [hγ]
    ring
  have hden : contRecurDen γ⁻¹ z W = γ⁻¹ * contRecurNum γ z W := by
    unfold contRecurNum contRecurDen
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    field_simp [hγ]
    ring
  rw [contRecurMap_def, contRecurMap_def, hnum, hden,
    mul_div_mul_left _ _ (inv_ne_zero hγ), inv_div]

/-- Strict antitonicity of `f_{γ,z}` on `[0, ∞)` in the dual regime `γ > 1` for `z ≥ 2`
(Section 4.2.1). -/
theorem contRecurMap_strictAntiOn {γ : ℝ} (hγ1 : 1 < γ) {z : ℕ} (hz : 2 ≤ z) :
    StrictAntiOn (contRecurMap γ z) (Set.Ici 0) := by
  intro W₁ hW₁ W₂ hW₂ hlt
  have hγ0 : 0 < γ := by linarith
  have hinv0 : 0 ≤ γ⁻¹ := inv_nonneg.mpr (le_of_lt hγ0)
  have hinv1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ1
  have hmono : contRecurMap γ⁻¹ z W₁ < contRecurMap γ⁻¹ z W₂ :=
    contRecurMap_strictMonoOn hinv0 hinv1 hz hW₁ hW₂ hlt
  have hpos : 0 < contRecurMap γ⁻¹ z W₁ := contRecurMap_pos hinv0 (by omega) hW₁
  have hinv_lt : (contRecurMap γ⁻¹ z W₂)⁻¹ < (contRecurMap γ⁻¹ z W₁)⁻¹ :=
    (inv_lt_inv₀ (lt_trans hpos hmono) hpos).mpr hmono
  rwa [contRecurMap_inv_gamma (ne_of_gt hγ0), inv_inv,
    contRecurMap_inv_gamma (ne_of_gt hγ0), inv_inv] at hinv_lt

/-- Inversion covariance `f_{γ,z}(W⁻¹) = f_{γ,z}(W)⁻¹` for `W ≠ 0` (Section 4.2.1). -/
theorem contRecurMap_inv_arg (γ : ℝ) (z : ℕ) {W : ℝ} (hW : W ≠ 0) :
    contRecurMap γ z W⁻¹ = (contRecurMap γ z W)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [contRecurMap, contRecurNum, contRecurDen]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hWk : W ^ k ≠ 0 := pow_ne_zero k hW
    have hnum : W ^ k * contRecurNum γ (k + 1) W⁻¹ = contRecurDen γ (k + 1) W := by
      unfold contRecurNum contRecurDen
      rw [mul_sum, ← sum_range_reflect]
      refine sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      have hcast : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hik
      rw [Nat.add_sub_cancel, hcast, inv_pow, mul_left_comm (W ^ k)]
      have hpow : W ^ k * (W ^ (k - i))⁻¹ = W ^ i := by
        rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hW), ← pow_add, Nat.add_sub_of_le hik]
      rw [hpow]
      push_cast
      ring
    have hden : W ^ k * contRecurDen γ (k + 1) W⁻¹ = contRecurNum γ (k + 1) W := by
      unfold contRecurNum contRecurDen
      rw [mul_sum, ← sum_range_reflect]
      refine sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      have hcast : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hik
      rw [Nat.add_sub_cancel, hcast, inv_pow, mul_left_comm (W ^ k)]
      have hpow : W ^ k * (W ^ (k - i))⁻¹ = W ^ i := by
        rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hW), ← pow_add, Nat.add_sub_of_le hik]
      rw [hpow]
      push_cast
      ring
    rw [contRecurMap_def, contRecurMap_def,
      ← mul_div_mul_left (contRecurNum _ _ W⁻¹) (contRecurDen _ _ W⁻¹) hWk,
      hnum, hden, inv_div]

/-- Virtual-pair to singlet-triplet linear map `(1 / sqrt(2)) U(δ)` (Section 4.2.1). -/
noncomputable def decouplingUnitMap (δ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / Real.sqrt 2) •
    !![0, 1, -1, 0;
       0, 0, 0, δ;
       δ, 0, 0, 0;
       0, -δ / Real.sqrt 2, -δ / Real.sqrt 2, 0]

/-- At the self-dual decoupling point `γ = 1, δ = sqrt(2)`, `(1 / sqrt(2)) U(sqrt(2))` is an
orthogonal (`O(4)`) transformation, decoupling neighboring Bethe lattice spins (Section 4.2.1). -/
theorem decouplingUnitMap_orthogonal :
    (decouplingUnitMap (Real.sqrt 2))ᵀ * decouplingUnitMap (Real.sqrt 2) = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decouplingUnitMap, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hs_ne] <;>
    nlinarith [hsq]

/-- Right orthogonality `(1 / sqrt(2)) U(sqrt(2)) * ((1 / sqrt(2)) U(sqrt(2)))ᵀ = I_4`,
completing `O(4)` orthogonality at the self-dual point `γ = 1, δ = sqrt(2)` (Section 4.2.1). -/
theorem decouplingUnitMap_mul_transpose :
    decouplingUnitMap (Real.sqrt 2) * (decouplingUnitMap (Real.sqrt 2))ᵀ = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decouplingUnitMap, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hs_ne] <;>
    nlinarith [hsq]

/-- At the self-dual point `δ = sqrt(2)` (`γ = 1`), the frustrated `4 × 4` full transfer matrix
collapses to a rank-one projector proportional to `|I⟩⟨I|` in the virtual density-matrix basis
(Section 4.2.1). -/
theorem frustratedFullTransferMat_sqrt_two :
    frustratedFullTransferMat (Real.sqrt 2) =
      (2 : ℝ) •
        !![1, 0, 0, 1;
           0, 0, 0, 0;
           0, 0, 0, 0;
           1, 0, 0, 1] := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 * (1 : ℝ) / (2 - 1) := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [frustratedFullTransferMat_even (γ := 1) (by norm_num) hsq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Action of the self-dual frustrated transfer matrix at `δ = sqrt(2)` on an arbitrary
four-component boundary vector `v`, projecting onto the maximally mixed boundary state
`![1, 0, 0, 1]` with trace weight `2 (v 0 + v 3)` (Section 4.2.1). -/
theorem frustratedFullTransferMat_sqrt_two_mulVec (v : Fin 4 → ℝ) :
    frustratedFullTransferMat (Real.sqrt 2) *ᵥ v =
      (2 * (v 0 + v 3)) • ![1, 0, 0, 1] := by
  rw [frustratedFullTransferMat_sqrt_two]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

end Papers.arxiv_2103_11819
