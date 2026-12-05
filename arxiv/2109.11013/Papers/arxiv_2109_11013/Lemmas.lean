module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Teja Somu, Vidyanshu Mishra, "On a
   Generalization of Tupper's Formula for $m$ Colours and $n$ Dimensions", arXiv:2109.11013,
   https://arxiv.org/abs/2109.11013. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11013.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Lemmas for Multi-Colour Multi-Dimensional Tupper Formulae

This module proves the two core lemmas of Section 2 of `arXiv:2109.11013v1` together with base-`R`
uniqueness for signed digit expansions:

1. Lemma 2: for `xₙ - k ∈ [0, Aₙ)`, `⌊xₙ / R⌋` equals the sum of powers of `2` over all colour
   voxel sets `Sⱼ`, and `⌊xₙ⌋ % R = ⌊xₙ - k⌋`.
2. Lemma 3: for a finite set of distinct integers `I`, `1 / 2 < ⌊bmod(∑_{a ∈ I} 2^a, 2)⌋` if and
   only if `0 ∈ I`.
3. Signed base-`R` uniqueness: a base-`R` polynomial with coefficients bounded strictly by `R` in
   absolute value vanishes if and only if every coefficient vanishes.

## Main declarations

* `Papers.arxiv_2109_11013.floor_last_div_baseParam`: first identity of Lemma 2.
* `Papers.arxiv_2109_11013.floor_last_emod_baseParam`: second identity of Lemma 2.
* `Papers.arxiv_2109_11013.half_lt_floor_realMod_two_pow_sum_iff`: binary bit extraction
  characterization of Lemma 3.
* `Papers.arxiv_2109_11013.signedBaseREval_eq_zero_iff`: uniqueness of signed base-`R` digit
  expansions.
* `Papers.arxiv_2109_11013.voxelExponent_injOn`: injectivity of `voxelExponent` on colour-voxel
  pairs.

## Source correspondence

* Lemma 2 (`\begin{Lemma 1}`, lines 80–87) and Lemma 3 (`\begin{Lemma 2}`, lines 88–94) of
  `Tuppersformulageneralizationformcoloursandndimensions_arxiv.tex` (`arXiv:2109.11013v1`).
-/

public section

namespace Papers.arxiv_2109_11013

/-- Helper relation between `⌊x last⌋` and `⌊x last - k⌋` when `k = encodeConstant A S hS`. -/
lemma floor_last_eq_floor_sub_add_encodeConstant {n m : ℕ} (hn : 0 < n)
    (A : Fin n → ℕ) (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A)
    (x : Fin n → ℝ) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    let k := encodeConstant A S hS
    ⌊x last⌋ = ⌊x last - (k : ℝ)⌋ + (k : ℤ) := by
  intro last k
  have h : x last = (x last - (k : ℝ)) + ((k : ℤ) : ℝ) := by simp
  conv_lhs => rw [h]
  exact Int.floor_add_intCast _ _

/-- First part of Lemma 2: if `xₙ - k ∈ [0, Aₙ)`, then `⌊xₙ / R⌋` equals the double sum of powers
of `2` over `j : Fin m` and `v ∈ Sⱼ`. -/
theorem floor_last_div_baseParam {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Fin n → ℕ) (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A)
    (x : Fin n → ℝ)
    (hx : let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
          let k := encodeConstant A S hS
          0 ≤ x last - (k : ℝ) ∧ x last - (k : ℝ) < (A last : ℝ)) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    let R := baseParam m A
    ⌊x last / (R : ℝ)⌋ =
      ((∑ j : Fin m, ∑ v ∈ ((finite_voxelBox A).subset (hS j)).toFinset,
        2 ^ natVoxelExponent R v (j.val + 1) : ℕ) : ℤ) := by
  dsimp only at hx ⊢
  set last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  set R := baseParam m A
  set M := ∑ j : Fin m, ∑ v ∈ ((finite_voxelBox A).subset (hS j)).toFinset,
    2 ^ natVoxelExponent R v (j.val + 1)
  have hk : encodeConstant A S hS = R * M := encodeConstant_def A S hS
  have hAR : (A last : ℝ) < (R : ℝ) := Nat.cast_lt.mpr (apply_lt_baseParam hm A last)
  have hfl_nonneg : 0 ≤ ⌊x last - (encodeConstant A S hS : ℝ)⌋ := Int.floor_nonneg.mpr hx.1
  have hfl_lt : ⌊x last - (encodeConstant A S hS : ℝ)⌋ < (R : ℤ) := by
    rw [Int.floor_lt]
    exact lt_trans hx.2 hAR
  have hmul : (encodeConstant A S hS : ℤ) = (M : ℤ) * (R : ℤ) := by
    exact_mod_cast hk.trans (mul_comm R M)
  have hfl : ⌊x last⌋ = ⌊x last - (encodeConstant A S hS : ℝ)⌋ + (M : ℤ) * (R : ℤ) := by
    rw [floor_last_eq_floor_sub_add_encodeConstant hn A S hS x, hmul]
  have hRpos : (0 : ℤ) < (R : ℤ) := by
    have : 0 < R := lt_of_le_of_lt (Nat.zero_le _) (apply_lt_baseParam hm A last)
    exact Int.natCast_pos.mpr this
  rw [Int.floor_div_natCast, hfl, Int.add_mul_ediv_right _ _ hRpos.ne',
    Int.ediv_eq_zero_of_lt hfl_nonneg hfl_lt, zero_add]

/-- Second part of Lemma 2: if `xₙ - k ∈ [0, Aₙ)`, then `⌊xₙ⌋ % R = ⌊xₙ - k⌋`. -/
theorem floor_last_emod_baseParam {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Fin n → ℕ) (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A)
    (x : Fin n → ℝ)
    (hx : let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
          let k := encodeConstant A S hS
          0 ≤ x last - (k : ℝ) ∧ x last - (k : ℝ) < (A last : ℝ)) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    let R := baseParam m A
    let k := encodeConstant A S hS
    ⌊x last⌋ % (R : ℤ) = ⌊x last - (k : ℝ)⌋ := by
  dsimp only at hx ⊢
  set last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  set R := baseParam m A
  set M := ∑ j : Fin m, ∑ v ∈ ((finite_voxelBox A).subset (hS j)).toFinset,
    2 ^ natVoxelExponent R v (j.val + 1)
  have hk : encodeConstant A S hS = R * M := encodeConstant_def A S hS
  have hAR : (A last : ℝ) < (R : ℝ) := Nat.cast_lt.mpr (apply_lt_baseParam hm A last)
  have hfl_nonneg : 0 ≤ ⌊x last - (encodeConstant A S hS : ℝ)⌋ := Int.floor_nonneg.mpr hx.1
  have hfl_lt : ⌊x last - (encodeConstant A S hS : ℝ)⌋ < (R : ℤ) := by
    rw [Int.floor_lt]
    exact lt_trans hx.2 hAR
  have hmul : (encodeConstant A S hS : ℤ) = (M : ℤ) * (R : ℤ) := by
    exact_mod_cast hk.trans (mul_comm R M)
  rw [floor_last_eq_floor_sub_add_encodeConstant hn A S hS x, hmul,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt hfl_nonneg hfl_lt]

/-- Geometric tail bound: `∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ K`. -/
private lemma sum_Icc_half_pow (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    ring

/-- Any finite sum of distinct negative powers of `2` lies in `[0, 1)`. -/
private lemma sum_neg_two_zpow_bounds (N : Finset ℤ) (hN : ∀ a ∈ N, a < 0) :
    0 ≤ ∑ a ∈ N, (2 : ℝ) ^ a ∧ ∑ a ∈ N, (2 : ℝ) ^ a < 1 := by
  refine ⟨Finset.sum_nonneg fun a _ ↦ zpow_nonneg (by norm_num) a, ?_⟩
  let K : ℕ := N.sup fun a ↦ (-a).toNat
  have hinj : Set.InjOn (fun a : ℤ ↦ (-a).toNat) N := by
    intro a ha b hb hab
    have ha0 : 0 ≤ -a := by have := hN a ha; omega
    have hb0 : 0 ≤ -b := by have := hN b hb; omega
    have h1 : ((-a).toNat : ℤ) = ((-b).toNat : ℤ) := congrArg Nat.cast hab
    rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] at h1
    omega
  have hsub : N.image (fun a : ℤ ↦ (-a).toNat) ⊆ Finset.Icc 1 K := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
    have ha_neg := hN a ha
    rw [Finset.mem_Icc]
    refine ⟨by omega, Finset.le_sup (f := fun a : ℤ ↦ (-a).toNat) ha⟩
  have hsum_eq : ∑ a ∈ N, (2 : ℝ) ^ a =
      ∑ k ∈ N.image (fun a : ℤ ↦ (-a).toNat), (1 / 2 : ℝ) ^ k := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_neg := hN a ha
    have ha_eq : a = -(((-a).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    conv_lhs => rw [ha_eq, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
  calc ∑ a ∈ N, (2 : ℝ) ^ a
      = ∑ k ∈ N.image (fun a : ℤ ↦ (-a).toNat), (1 / 2 : ℝ) ^ k := hsum_eq
    _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 1 - (1 / 2 : ℝ) ^ K := sum_Icc_half_pow K
    _ < 1 := by
        have : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
        linarith

/-- Any finite sum of positive integer powers of `2` is an even natural number. -/
private lemma exists_even_nat_sum_pos_two_zpow (P : Finset ℤ) (hP : ∀ a ∈ P, 0 < a) :
    ∃ M : ℕ, ∑ a ∈ P, (2 : ℝ) ^ a = ((2 * M : ℤ) : ℝ) := by
  refine ⟨∑ a ∈ P, 2 ^ (a.toNat - 1), ?_⟩
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_pos := hP a ha
  have ha_eq : a = ((a.toNat - 1 + 1 : ℕ) : ℤ) := by
    have : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
    omega
  conv_lhs => rw [ha_eq, zpow_natCast, pow_succ']

/-- Lemma 3: for any finite set `I : Finset ℤ` of distinct integers,
`1 / 2 < ⌊bmod(∑_{a ∈ I} 2^a, 2)⌋` holds if and only if `0 ∈ I`. -/
theorem half_lt_floor_realMod_two_pow_sum_iff (I : Finset ℤ) :
    (1 / 2 : ℝ) < (⌊realMod (∑ a ∈ I, (2 : ℝ) ^ a) 2⌋ : ℝ) ↔ (0 : ℤ) ∈ I := by
  let N := I.filter fun a : ℤ ↦ a < 0
  let P := I.filter fun a : ℤ ↦ 0 < a
  let Z := I.filter fun a : ℤ ↦ a = 0
  have hNP : Disjoint N P :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hNZ : Disjoint N Z :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h1 h2
  have hPZ : Disjoint P Z :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_gt h1 h2
  have hunion : I = N ∪ Z ∪ P := by
    ext a
    by_cases haI : a ∈ I <;> simp [N, Z, P, haI]
    omega
  have hsum : ∑ a ∈ I, (2 : ℝ) ^ a =
      (∑ a ∈ N, (2 : ℝ) ^ a) + (∑ a ∈ Z, (2 : ℝ) ^ a) + (∑ a ∈ P, (2 : ℝ) ^ a) := by
    rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hNP, hPZ.symm⟩),
      Finset.sum_union hNZ]
  let ε : ℤ := if (0 : ℤ) ∈ I then 1 else 0
  have hZ : ∑ a ∈ Z, (2 : ℝ) ^ a = (ε : ℝ) := by
    have hZeq : Z = if (0 : ℤ) ∈ I then {0} else ∅ := by
      ext a
      split_ifs with h0
      · simp only [Z, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0, h⟩⟩
      · simp only [Z, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro ha hEq
        exact h0 (hEq ▸ ha)
    rw [hZeq]
    split_ifs with h0 <;> simp [ε, h0]
  rcases sum_neg_two_zpow_bounds N (fun a ha ↦ (Finset.mem_filter.mp ha).2) with ⟨hN0, hN1⟩
  rcases exists_even_nat_sum_pos_two_zpow P (fun a ha ↦ (Finset.mem_filter.mp ha).2) with ⟨M, hP⟩
  have hε0 : (0 : ℝ) ≤ (ε : ℝ) := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hε1 : (ε : ℝ) ≤ 1 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hfl_half : ⌊(∑ a ∈ I, (2 : ℝ) ^ a) / 2⌋ = (M : ℤ) := by
    rw [Int.floor_eq_iff, hsum, hZ, hP]
    push_cast
    constructor <;> linarith
  have hmod : realMod (∑ a ∈ I, (2 : ℝ) ^ a) 2 = (∑ a ∈ N, (2 : ℝ) ^ a) + (ε : ℝ) := by
    rw [realMod_def, hfl_half, hsum, hZ, hP]
    push_cast
    ring
  have hfl_mod : ⌊realMod (∑ a ∈ I, (2 : ℝ) ^ a) 2⌋ = ε := by
    rw [hmod, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨hN0, hN1⟩, zero_add]
  rw [hfl_mod]
  dsimp [ε]
  split_ifs with h0
  · simp [h0]
    norm_num
  · simp [h0]

/-- Signed base-`R` digit uniqueness: if `1 < R`, `|c| < R`, and `|d r| < R` for all `r : Fin n`,
then `∑ r, d r * R^(n - r) + c = 0` holds if and only if every `d r = 0` and `c = 0`. -/
theorem signedBaseREval_eq_zero_iff :
    ∀ {n : ℕ} {R : ℕ} (_hR : 1 < R) {d : Fin n → ℤ} {c : ℤ}
      (_hd : ∀ r, |d r| < (R : ℤ)) (_hc : |c| < (R : ℤ)),
      (∑ r : Fin n, d r * (R : ℤ) ^ (n - r.val)) + c = 0 ↔ (∀ r, d r = 0) ∧ c = 0
  | 0, R, _, d, c, _, _ => by
    simp
  | n + 1, R, hR, d, c, hd, hc => by
    constructor
    · intro heq
      have hsplit : ∑ r : Fin (n + 1), d r * (R : ℤ) ^ (n + 1 - r.val) =
          ((∑ r : Fin n, d r.castSucc * (R : ℤ) ^ (n - r.val)) + d (Fin.last n)) * (R : ℤ) := by
        rw [Fin.sum_univ_castSucc, add_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hpow : n + 1 - r.val = (n - r.val) + 1 := by omega
          simp only [Fin.val_castSucc, hpow, pow_succ]
          ring
        · simp
      rw [hsplit] at heq
      set Q := (∑ r : Fin n, d r.castSucc * (R : ℤ) ^ (n - r.val)) + d (Fin.last n)
      have hc_eq : c = (-Q) * (R : ℤ) := by linarith
      have hc0 : c = 0 := by
        by_contra hne
        have hQne : -Q ≠ 0 := by
          intro hq
          rw [hq, zero_mul] at hc_eq
          exact hne hc_eq
        have h1 : (1 : ℤ) ≤ |-Q| := Int.one_le_abs hQne
        have hRnonneg : (0 : ℤ) ≤ (R : ℤ) := Int.natCast_nonneg R
        have habs : |c| = |-Q| * (R : ℤ) := by
          rw [hc_eq, abs_mul, abs_of_nonneg hRnonneg]
        have hge : (R : ℤ) ≤ |c| := by
          calc (R : ℤ) = 1 * (R : ℤ) := (one_mul _).symm
            _ ≤ |-Q| * (R : ℤ) := mul_le_mul_of_nonneg_right h1 hRnonneg
            _ = |c| := habs.symm
        linarith
      rw [hc0, add_zero] at heq
      have hRne : (R : ℤ) ≠ 0 := by omega
      have hQ0 : Q = 0 := (mul_eq_zero.mp heq).resolve_right hRne
      rcases (signedBaseREval_eq_zero_iff hR (fun r ↦ hd r.castSucc) (hd (Fin.last n))).mp hQ0 with
        ⟨hd_init, hd_last⟩
      refine ⟨fun r ↦ Fin.lastCases hd_last hd_init r, hc0⟩
    · rintro ⟨hd0, hc0⟩
      simp [hd0, hc0]

/-- Injectivity of `voxelExponent` on colour-voxel pairs `(j, v)` with `v ∈ voxelBox A`. -/
theorem voxelExponent_injOn {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {A : Fin n → ℕ} (hA : ∀ r, 0 < A r) :
    Set.InjOn (fun p : Fin m × (Fin n → ℤ) ↦ voxelExponent (baseParam m A) p.2 (p.1.val + 1))
      {p | p.2 ∈ voxelBox A} := by
  intro p hp q hq heq
  set R := baseParam m A
  have h1R : 1 < R := lt_trans Nat.one_lt_two (two_lt_baseParam hn hm hA)
  have hdiff : (∑ r : Fin n, (p.2 r - q.2 r) * (R : ℤ) ^ (n - r.val)) +
      ((p.1.val + 1 : ℤ) - (q.1.val + 1 : ℤ)) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h1 := voxelExponent_def R p.2 (p.1.val + 1)
    have h2 := voxelExponent_def R q.2 (q.1.val + 1)
    linarith
  have hd_bound : ∀ r : Fin n, |p.2 r - q.2 r| < (R : ℤ) := by
    intro r
    have hpr := (mem_voxelBox_iff A p.2).mp hp r
    have hqr := (mem_voxelBox_iff A q.2).mp hq r
    have hAR : (A r : ℤ) < (R : ℤ) := Nat.cast_lt.mpr (apply_lt_baseParam hm A r)
    rw [abs_lt]
    constructor <;> linarith
  have hc_bound : |(p.1.val + 1 : ℤ) - (q.1.val + 1 : ℤ)| < (R : ℤ) := by
    have hmR : (m : ℤ) < (R : ℤ) := Nat.cast_lt.mpr (lt_baseParam_of_pos hn m hA)
    have hp1 : (p.1.val : ℤ) < (m : ℤ) := Nat.cast_lt.mpr p.1.isLt
    have hq1 : (q.1.val : ℤ) < (m : ℤ) := Nat.cast_lt.mpr q.1.isLt
    rw [abs_lt]
    constructor <;> linarith
  rcases (signedBaseREval_eq_zero_iff h1R hd_bound hc_bound).mp hdiff with ⟨hv_eq, hj_eq⟩
  ext1
  · ext
    omega
  · ext r
    exact sub_eq_zero.mp (hv_eq r)

end Papers.arxiv_2109_11013
