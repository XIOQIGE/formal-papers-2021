module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Michael Hendriksen, Laurence
   Park, "On the enumeration of integer tetrahedra", arXiv:2112.00899,
   https://arxiv.org/abs/2112.00899. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00899.Burnside
public import Papers.arxiv_2112_00899.DiameterBounds
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stable Column Sequence and Bottom-Column Stabilization

Formulae, nearest-integer properties, Burnside orbit identification, unconditional linear
stabilization (`2 * k ≤ d`), boundary obstruction at `(d = 29, n = 146)`, small-`k` bottom-column
counts, and the open stabilization conjecture from Section  of
East–Hendriksen–Park, *"On the enumeration of integer tetrahedra"* (`arXiv:2112.00899`),
in Lean under standard Lean axioms.

## Main declarations

- `stableColumnOffset`, `stableColumnSeq`, `ninetySix_dvd_stableColumnSeq_num`,
  `ninetySix_mul_stableColumnSeq`, `round_stableColumn_even`, `round_stableColumn_odd`,
  `stableColumnSeq_first_twentyFour`
- `DiffTuple`, `ZeroDiffTuple`, `diffOrbitCount`, `fixDiff`, `fixDiff_permId4`,
  `fixDiff_permCycle012`, `fixDiff_permDoubleSwap`, `fixDiff_permSwap12`, `fixDiff_permCycle0132`,
  `diffOrbitCount_eq_stableColumnSeq_of_lt_six`, `diffOrbitCount_sub_six_add_stableColumnSeq`
- `tnd_equiv_zeroDiffTuple`, `tnd_six_mul_sub_eq_stableColumnSeq`,
  `tnd_six_mul`, `tnd_six_mul_sub_one`, `tnd_six_mul_sub_two`, `tnd_six_mul_sub_three`
- `tnd_oneFourSix_twentyNine_lt_stableColumnSeq`,
  `tnd_oneFourSix_twentyNine_ne_stableColumnSeq`
- `ConjStableColumn`, `conjStableColumn_def`

## Source correspondence

- Section  (, ):
  - Small-`k` bottom-column values: `tnd_six_mul`, `tnd_six_mul_sub_one`,
    `tnd_six_mul_sub_two`, `tnd_six_mul_sub_three`.
  - Sequence `a_k` (`\ref{e:ak}`, `\ref{e:ak2}`) and nearest-integer formulas:
    `stableColumnOffset`, `stableColumnSeq`, `ninetySix_dvd_stableColumnSeq_num`,
    `round_stableColumn_even`, `round_stableColumn_odd`, `stableColumnSeq_first_twentyFour`.
  - Unconditional stabilization (`2 * k ≤ d`): `DiffTuple`, `diffOrbitCount`, Burnside evaluation,
    and `tnd_six_mul_sub_eq_stableColumnSeq`.
  - Boundary non-stabilization at `d = 29`, `n = 146`:
    `tnd_oneFourSix_twentyNine_lt_stableColumnSeq`, `tnd_oneFourSix_twentyNine_ne_stableColumnSeq`.
  - Open stabilization conjecture : `ConjStableColumn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00899

/-! ### 1. The Stable Column Sequence and nearest-integer formulas -/

/-- Periodic offset `b_k` appearing in the closed form `(k⁴ + 42k² + b_k) / 96` for the stable
column sequence. -/
@[expose] def stableColumnOffset (k : ℕ) : ℕ :=
  if k = 0 then 96
  else match k % 12 with
    | 0 => 192
    | 1 | 5 | 7 | 11 => 53
    | 2 | 10 => 104
    | 3 | 9 => 117
    | 4 | 8 => 128
    | 6 => 168
    | _ => 0

/-- Definitional unfolding of `stableColumnOffset`. -/
theorem stableColumnOffset_def (k : ℕ) :
    stableColumnOffset k =
      if k = 0 then 96
      else match k % 12 with
        | 0 => 192
        | 1 | 5 | 7 | 11 => 53
        | 2 | 10 => 104
        | 3 | 9 => 117
        | 4 | 8 => 128
        | 6 => 168
        | _ => 0 := rfl

/-- The `k`-th term `a_k = (k⁴ + 42k² + b_k) / 96` of the stable column sequence. -/
@[expose] def stableColumnSeq (k : ℕ) : ℕ :=
  (k ^ 4 + 42 * k ^ 2 + stableColumnOffset k) / 96

/-- Definitional unfolding of `stableColumnSeq`. -/
theorem stableColumnSeq_def (k : ℕ) :
    stableColumnSeq k = (k ^ 4 + 42 * k ^ 2 + stableColumnOffset k) / 96 := rfl

private lemma stableColumnOffset_eq_mod {k : ℕ} (hk : 1 ≤ k) :
    stableColumnOffset k = match k % 12 with
      | 0 => 192
      | 1 | 5 | 7 | 11 => 53
      | 2 | 10 => 104
      | 3 | 9 => 117
      | 4 | 8 => 128
      | 6 => 168
      | _ => 0 := by
  rw [stableColumnOffset_def, ite_eq_right (by omega)]

private lemma ninetySix_dvd_poly_step (q r : ℕ) :
    96 ∣ ((12 * q + r) ^ 4 + 42 * (12 * q + r) ^ 2) - (r ^ 4 + 42 * r ^ 2) := by
  have hle : r ^ 4 + 42 * r ^ 2 ≤ (12 * q + r) ^ 4 + 42 * (12 * q + r) ^ 2 := by
    have h1 : r ≤ 12 * q + r := by omega
    gcongr
  zify [hle]
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨216 * q ^ 4 + 144 * q ^ 3 * t + 36 * q ^ 2 * t ^ 2 + 4 * q * t ^ 3 +
        63 * q ^ 2 + 21 * q * t, ?_⟩
    push_cast; ring
  · refine ⟨216 * q ^ 4 + 72 * q ^ 3 * (2 * t + 1) + 9 * q ^ 2 * (2 * t + 1) ^ 2 +
        63 * q ^ 2 + q * (2 * t + 1) * (2 * t ^ 2 + 2 * t + 11), ?_⟩
    push_cast; ring

/-- The numerator `k⁴ + 42k² + b_k` is always divisible by `96`. -/
theorem ninetySix_dvd_stableColumnSeq_num (k : ℕ) :
    96 ∣ k ^ 4 + 42 * k ^ 2 + stableColumnOffset k := by
  rcases eq_or_ne k 0 with rfl | hk
  · decide
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    let q := k / 12
    let r := k % 12
    have hqr : k = 12 * q + r := (Nat.div_add_mod k 12).symm
    have hstep : 96 ∣ (k ^ 4 + 42 * k ^ 2) - (r ^ 4 + 42 * r ^ 2) := by
      have hp := ninetySix_dvd_poly_step q r
      rwa [← hqr] at hp
    have hrem : 96 ∣ r ^ 4 + 42 * r ^ 2 + stableColumnOffset k := by
      rw [stableColumnOffset_eq_mod hk1]
      have hr : ∀ m : Fin 12, 96 ∣ m.1 ^ 4 + 42 * m.1 ^ 2 + match m.1 with
          | 0 => 192 | 1 | 5 | 7 | 11 => 53 | 2 | 10 => 104
          | 3 | 9 => 117 | 4 | 8 => 128 | 6 => 168 | _ => 0 := by decide
      exact hr ⟨k % 12, Nat.mod_lt k (by decide)⟩
    have hmod_le : r ^ 4 + 42 * r ^ 2 ≤ k ^ 4 + 42 * k ^ 2 := by
      have hrk : r ≤ k := by omega
      gcongr
    have hid : k ^ 4 + 42 * k ^ 2 + stableColumnOffset k =
        ((k ^ 4 + 42 * k ^ 2) - (r ^ 4 + 42 * r ^ 2)) +
          (r ^ 4 + 42 * r ^ 2 + stableColumnOffset k) := by omega
    rw [hid]
    exact Nat.dvd_add hstep hrem

/-- Exact cleared-denominator formula `96 * a_k = k⁴ + 42k² + b_k`. -/
theorem ninetySix_mul_stableColumnSeq (k : ℕ) :
    96 * stableColumnSeq k = k ^ 4 + 42 * k ^ 2 + stableColumnOffset k := by
  rw [stableColumnSeq_def]
  exact Nat.mul_div_cancel' (ninetySix_dvd_stableColumnSeq_num k)

private lemma round_eq_of_abs_sub_lt_half {x : ℝ} {n : ℤ} (h : |x - n| < 1 / 2) :
    round x = n := by
  rw [round_eq_iff, Set.mem_Ico]
  rw [abs_lt] at h
  exact ⟨by linarith, by linarith⟩

/-- Strict `< 1 / 2` error bound (`≤ 44 / 96`) for the even nearest-integer approximation of `a_k`.
-/
theorem abs_stableColumn_even_sub_lt_half {k : ℕ} (hk : 1 ≤ k) (he : Even k) :
    |(((k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 2 + 148) / 96) - (stableColumnSeq k : ℝ)| < 1 / 2 := by
  have hmul : (96 : ℝ) * (stableColumnSeq k : ℝ) =
      (k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 2 + (stableColumnOffset k : ℝ) := by
    exact_mod_cast ninetySix_mul_stableColumnSeq k
  have hdiff : (((k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 2 + 148) / 96) - (stableColumnSeq k : ℝ) =
      (148 - (stableColumnOffset k : ℝ)) / 96 := by linarith
  have hbound : (104 : ℕ) ≤ stableColumnOffset k ∧ stableColumnOffset k ≤ 192 := by
    rw [stableColumnOffset_eq_mod hk]
    rcases he with ⟨t, rfl⟩
    have hmod : (t + t) % 12 = 0 ∨ (t + t) % 12 = 2 ∨ (t + t) % 12 = 4 ∨
        (t + t) % 12 = 6 ∨ (t + t) % 12 = 8 ∨ (t + t) % 12 = 10 := by omega
    rcases hmod with h | h | h | h | h | h <;> rw [h] <;> decide
  have hlo : (104 : ℝ) ≤ (stableColumnOffset k : ℝ) := by exact_mod_cast hbound.1
  have hhi : (stableColumnOffset k : ℝ) ≤ 192 := by exact_mod_cast hbound.2
  rw [hdiff, abs_lt]
  constructor <;> linarith

/-- For every positive even `k`, `a_k` is the nearest integer to `(k⁴ + 42k² + 148) / 96`. -/
theorem round_stableColumn_even {k : ℕ} (hk : 1 ≤ k) (he : Even k) :
    round (((k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 2 + 148) / 96) = (stableColumnSeq k : ℤ) :=
  round_eq_of_abs_sub_lt_half (by simpa using abs_stableColumn_even_sub_lt_half hk he)

/-- Strict `< 1 / 2` error bound (`= 32 / 96 = 1 / 3`) for the odd nearest-integer approximation
of `a_k`. -/
theorem abs_stableColumn_odd_sub_lt_half {k : ℕ} (ho : Odd k) :
    |(((k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 2 + 85) / 96) - (stableColumnSeq k : ℝ)| < 1 / 2 := by
  have hk : 1 ≤ k := by rcases ho with ⟨t, rfl⟩; omega
  have hmul : (96 : ℝ) * (stableColumnSeq k : ℝ) =
      (k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 2 + (stableColumnOffset k : ℝ) := by
    exact_mod_cast ninetySix_mul_stableColumnSeq k
  have hdiff : (((k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 2 + 85) / 96) - (stableColumnSeq k : ℝ) =
      (85 - (stableColumnOffset k : ℝ)) / 96 := by linarith
  have hbound : (53 : ℕ) ≤ stableColumnOffset k ∧ stableColumnOffset k ≤ 117 := by
    rw [stableColumnOffset_eq_mod hk]
    rcases ho with ⟨t, rfl⟩
    have hmod : (2 * t + 1) % 12 = 1 ∨ (2 * t + 1) % 12 = 3 ∨ (2 * t + 1) % 12 = 5 ∨
        (2 * t + 1) % 12 = 7 ∨ (2 * t + 1) % 12 = 9 ∨ (2 * t + 1) % 12 = 11 := by omega
    rcases hmod with h | h | h | h | h | h <;> rw [h] <;> decide
  have hlo : (53 : ℝ) ≤ (stableColumnOffset k : ℝ) := by exact_mod_cast hbound.1
  have hhi : (stableColumnOffset k : ℝ) ≤ 117 := by exact_mod_cast hbound.2
  rw [hdiff, abs_lt]
  constructor <;> linarith

/-- For every odd `k`, `a_k` is the nearest integer to `(k⁴ + 42k² + 85) / 96`. -/
theorem round_stableColumn_odd {k : ℕ} (ho : Odd k) :
    round (((k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 2 + 85) / 96) = (stableColumnSeq k : ℤ) :=
  round_eq_of_abs_sub_lt_half (by simpa using abs_stableColumn_odd_sub_lt_half ho)

/-- Verification of the first `24` values (`k = 0, …, 23`) of `stableColumnSeq`. -/
theorem stableColumnSeq_first_twentyFour :
    (List.range 24).map stableColumnSeq =
      [1, 1, 3, 6, 11, 18, 31, 47, 72, 105, 149, 206, 281, 372, 487, 627, 796, 997,
        1237, 1516, 1843, 2220, 2653, 3147] := by
  decide

/-! ### 2. Deviation tuples and Burnside orbit enumeration -/

/-- Six-tuples `(x₀, …, x₅)` of natural numbers summing to `k`, corresponding to edge deficits
`d - A, d - B, d - C, d - a, d - b, d - c` with `(1,2)=0, (0,2)=1, (0,1)=2, (0,3)=3, (1,3)=4,
(2,3)=5`. -/
abbrev DiffTuple (k : ℕ) : Type := { x : Fin 6 → ℕ // ∑ i, x i = k }

/-- Deviation tuples having at least one zero coordinate (attaining the target diameter). -/
abbrev ZeroDiffTuple (k : ℕ) : Type := { x : DiffTuple k // ∃ i : Fin 6, x.1 i = 0 }

private def edgePair : Fin 6 → Fin 4 × Fin 4
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)
  | 3 => (0, 3)
  | 4 => (1, 3)
  | 5 => (2, 3)

private def edgeIdx (u v : Fin 4) : Fin 6 :=
  match u, v with
  | 1, 2 | 2, 1 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 1 | 1, 0 => 2
  | 0, 3 | 3, 0 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 0

private lemma edgePair_ne (j : Fin 6) : (edgePair j).1 ≠ (edgePair j).2 := by
  fin_cases j <;> decide

private lemma edgeIdx_comm (u v : Fin 4) : edgeIdx u v = edgeIdx v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma edgeIdx_edgePair (j : Fin 6) : edgeIdx (edgePair j).1 (edgePair j).2 = j := by
  fin_cases j <;> rfl

private lemma edgePair_edgeIdx {u v : Fin 4} (huv : u ≠ v) :
    edgePair (edgeIdx u v) = (u, v) ∨ edgePair (edgeIdx u v) = (v, u) := by
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | simp [edgeIdx, edgePair]

private def edgePermFun (σ : Equiv.Perm (Fin 4)) (j : Fin 6) : Fin 6 :=
  edgeIdx (σ (edgePair j).1) (σ (edgePair j).2)

private lemma edgePermFun_one (j : Fin 6) : edgePermFun 1 j = j := by
  simp [edgePermFun, edgeIdx_edgePair]

private lemma edgePermFun_mul (σ τ : Equiv.Perm (Fin 4)) (j : Fin 6) :
    edgePermFun (σ * τ) j = edgePermFun σ (edgePermFun τ j) := by
  dsimp [edgePermFun]
  have hne : τ (edgePair j).1 ≠ τ (edgePair j).2 := τ.injective.ne (edgePair_ne j)
  rcases edgePair_edgeIdx hne with h | h
  · rw [h]
  · rw [h]; exact (edgeIdx_comm _ _).symm

/-- Permutation of the six edge indices induced by a vertex permutation `σ : Perm (Fin 4)`. -/
def edgePerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun := edgePermFun σ
  invFun := edgePermFun σ⁻¹
  left_inv j := by rw [← edgePermFun_mul, inv_mul_cancel, edgePermFun_one]
  right_inv j := by rw [← edgePermFun_mul, mul_inv_cancel, edgePermFun_one]

private lemma edgePerm_apply (σ : Equiv.Perm (Fin 4)) (j : Fin 6) :
    edgePerm σ j = edgeIdx (σ (edgePair j).1) (σ (edgePair j).2) := rfl

private lemma edgePerm_mul (σ τ : Equiv.Perm (Fin 4)) :
    edgePerm (σ * τ) = edgePerm σ * edgePerm τ :=
  Equiv.Perm.ext fun j ↦ edgePermFun_mul σ τ j

private lemma edgePerm_one : edgePerm 1 = 1 :=
  Equiv.Perm.ext edgePermFun_one

private lemma edgePerm_inv (σ : Equiv.Perm (Fin 4)) : (edgePerm σ)⁻¹ = edgePerm σ⁻¹ := rfl

@[no_expose] instance instFintypeDiffTuple (k : ℕ) : Fintype (DiffTuple k) :=
  Fintype.ofEquiv { f : Fin 6 → Fin (k + 1) // ∑ i, (f i).1 = k }
    { toFun := fun f ↦ ⟨fun i ↦ (f.1 i).1, f.2⟩
      invFun := fun x ↦ ⟨fun i ↦ ⟨x.1 i, Nat.lt_succ_of_le (by
        have h := Finset.single_le_sum (f := x.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega)⟩, x.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

instance instMulActionPermDiffTuple (k : ℕ) :
    MulAction (Equiv.Perm (Fin 4)) (DiffTuple k) where
  smul σ x := ⟨fun j ↦ x.1 (edgePerm σ⁻¹ j), by
    rw [Fintype.sum_equiv (edgePerm σ⁻¹) _ x.1 (fun _ ↦ rfl), x.2]⟩
  one_smul x := Subtype.ext (funext fun j ↦ by
    change x.1 (edgePerm (1 : Equiv.Perm (Fin 4))⁻¹ j) = x.1 j
    rw [inv_one, edgePerm_one]; rfl)
  mul_smul σ τ x := Subtype.ext (funext fun j ↦ by
    change x.1 (edgePerm (σ * τ)⁻¹ j) = x.1 (edgePerm τ⁻¹ (edgePerm σ⁻¹ j))
    rw [mul_inv_rev, edgePerm_mul, Equiv.Perm.mul_apply])

/-- Scalar action formula for `Perm (Fin 4)` on `DiffTuple k`. -/
@[simp, grind =]
theorem smul_diffTuple_apply {k : ℕ} (σ : Equiv.Perm (Fin 4)) (x : DiffTuple k) (j : Fin 6) :
    (σ • x).1 j = x.1 (edgePerm σ⁻¹ j) := rfl

instance instMulActionPermZeroDiffTuple (k : ℕ) :
    MulAction (Equiv.Perm (Fin 4)) (ZeroDiffTuple k) where
  smul σ x := ⟨σ • x.1, by
    obtain ⟨i, hi⟩ := x.2
    refine ⟨edgePerm σ i, ?_⟩
    rw [smul_diffTuple_apply]
    change x.1.1 ((edgePerm σ⁻¹ * edgePerm σ) i) = 0
    rw [← edgePerm_mul, inv_mul_cancel, edgePerm_one]
    exact hi⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.1)

/-- Scalar action formula for `Perm (Fin 4)` on `ZeroDiffTuple k`. -/
@[simp, grind =]
theorem smul_zeroDiffTuple_coe {k : ℕ} (σ : Equiv.Perm (Fin 4)) (x : ZeroDiffTuple k) :
    (σ • x).1 = σ • x.1 := rfl

/-- Number of `Perm (Fin 4)`-orbits on `DiffTuple k`. -/
@[expose] noncomputable def diffOrbitCount (k : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (DiffTuple k))

/-- Definitional unfolding of `diffOrbitCount`. -/
theorem diffOrbitCount_def (k : ℕ) :
    diffOrbitCount k =
      Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (DiffTuple k)) := rfl

/-- Number of elements of `DiffTuple k` fixed by permutation `σ`. -/
@[expose] noncomputable def fixDiff (k : ℕ) (σ : Equiv.Perm (Fin 4)) : ℕ :=
  Nat.card (MulAction.fixedBy (DiffTuple k) σ)

/-- Definitional unfolding of `fixDiff`. -/
theorem fixDiff_def (k : ℕ) (σ : Equiv.Perm (Fin 4)) :
    fixDiff k σ = Nat.card (MulAction.fixedBy (DiffTuple k) σ) := rfl

private lemma forall_fin_six (P : Fin 6 → Prop) :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, fun ⟨h0, h1, h2, h3, h4, h5⟩ i ↦ by
    fin_cases i <;> assumption⟩

private lemma diffTuple_cycle012_smul {k : ℕ} (x : DiffTuple k) :
    (permCycle012 • x).1 = ![x.1 2, x.1 0, x.1 1, x.1 5, x.1 3, x.1 4] := by
  ext j
  rw [smul_diffTuple_apply, edgePerm_apply, permCycle012_def]
  fin_cases j <;> rfl

private lemma diffTuple_doubleSwap_smul {k : ℕ} (x : DiffTuple k) :
    (permDoubleSwap • x).1 = ![x.1 0, x.1 4, x.1 5, x.1 3, x.1 1, x.1 2] := by
  ext j
  rw [smul_diffTuple_apply, edgePerm_apply, permDoubleSwap_def]
  fin_cases j <;> rfl

private lemma diffTuple_swap12_smul {k : ℕ} (x : DiffTuple k) :
    (permSwap12 • x).1 = ![x.1 0, x.1 2, x.1 1, x.1 3, x.1 5, x.1 4] := by
  ext j
  rw [smul_diffTuple_apply, edgePerm_apply, permSwap12_def]
  fin_cases j <;> rfl

private lemma diffTuple_cycle0132_smul {k : ℕ} (x : DiffTuple k) :
    (permCycle0132 • x).1 = ![x.1 3, x.1 5, x.1 1, x.1 0, x.1 2, x.1 4] := by
  ext j
  rw [smul_diffTuple_apply, edgePerm_apply, permCycle0132_def]
  fin_cases j <;> rfl

private lemma mem_fixedBy_diff_permCycle012_iff {k : ℕ} (x : DiffTuple k) :
    x ∈ MulAction.fixedBy (DiffTuple k) permCycle012 ↔
      x.1 0 = x.1 1 ∧ x.1 1 = x.1 2 ∧ x.1 3 = x.1 4 ∧ x.1 4 = x.1 5 := by
  rw [MulAction.mem_fixedBy, Subtype.ext_iff, diffTuple_cycle012_smul, funext_iff,
    forall_fin_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

private lemma mem_fixedBy_diff_permDoubleSwap_iff {k : ℕ} (x : DiffTuple k) :
    x ∈ MulAction.fixedBy (DiffTuple k) permDoubleSwap ↔ x.1 1 = x.1 4 ∧ x.1 2 = x.1 5 := by
  rw [MulAction.mem_fixedBy, Subtype.ext_iff, diffTuple_doubleSwap_smul, funext_iff,
    forall_fin_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  tauto

private lemma mem_fixedBy_diff_permSwap12_iff {k : ℕ} (x : DiffTuple k) :
    x ∈ MulAction.fixedBy (DiffTuple k) permSwap12 ↔ x.1 1 = x.1 2 ∧ x.1 4 = x.1 5 := by
  rw [MulAction.mem_fixedBy, Subtype.ext_iff, diffTuple_swap12_smul, funext_iff,
    forall_fin_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  tauto

private lemma mem_fixedBy_diff_permCycle0132_iff {k : ℕ} (x : DiffTuple k) :
    x ∈ MulAction.fixedBy (DiffTuple k) permCycle0132 ↔
      x.1 0 = x.1 3 ∧ x.1 1 = x.1 2 ∧ x.1 2 = x.1 4 ∧ x.1 4 = x.1 5 := by
  rw [MulAction.mem_fixedBy, Subtype.ext_iff, diffTuple_cycle0132_smul, funext_iff,
    forall_fin_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

private lemma finite_tupleSum (m k : ℕ) : Finite { x : Fin m → ℕ // ∑ i, x i = k } :=
  Finite.of_injective
    (fun x (i : Fin m) ↦ (⟨x.1 i, Nat.lt_succ_of_le (by
      have h := Finset.single_le_sum (f := x.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega)⟩ : Fin (k + 1)))
    (fun x y h ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i)))

private lemma card_tupleSum_eq_choose :
    ∀ m k : ℕ, Nat.card { x : Fin (m + 1) → ℕ // ∑ i, x i = k } = (k + m).choose m
  | 0, k => by
    have heqv : { x : Fin 1 → ℕ // ∑ i, x i = k } ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨fun _ ↦ k, by simp⟩,
        fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun i ↦ by
          fin_cases i; dsimp; simp only [Fin.sum_univ_one] at hx; exact hx.symm),
        fun _ ↦ rfl⟩
    rw [Nat.card_congr heqv, Nat.card_unique, Nat.choose_zero_right]
  | m + 1, 0 => by
    have heqv : { x : Fin (m + 2) → ℕ // ∑ i, x i = 0 } ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨0, by simp⟩,
        fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun i ↦ by
          have h := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h0 : x i = 0 := by omega
          exact h0.symm),
        fun _ ↦ rfl⟩
    rw [Nat.card_congr heqv, Nat.card_unique, zero_add, Nat.choose_self]
  | m + 1, k + 1 => by
    let S := { x : Fin (m + 2) → ℕ // ∑ i, x i = k + 1 }
    have hfinS : Finite S := finite_tupleSum (m + 2) (k + 1)
    have hsplit : S ≃ { x : S // x.1 0 = 0 } ⊕ { x : S // x.1 0 ≠ 0 } :=
      (Equiv.sumCompl fun x : S ↦ x.1 0 = 0).symm
    have heqv0 : { x : S // x.1 0 = 0 } ≃ { y : Fin (m + 1) → ℕ // ∑ i, y i = k + 1 } :=
      { toFun := fun x ↦ ⟨Fin.tail x.1.1, by
          have h := x.1.2
          rw [Fin.sum_univ_succ] at h
          have hx0 : x.1.1 0 = 0 := x.2
          change ∑ i : Fin (m + 1), x.1.1 i.succ = k + 1
          omega⟩
        invFun := fun y ↦ ⟨⟨Fin.cons 0 y.1, by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, zero_add]; exact y.2⟩,
          rfl⟩
        left_inv := fun ⟨⟨x, hx⟩, hx0⟩ ↦ Subtype.ext (Subtype.ext (by
          ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact hx0.symm))
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext rfl }
    have heqv1 : { x : S // x.1 0 ≠ 0 } ≃ { y : Fin (m + 2) → ℕ // ∑ i, y i = k } :=
      { toFun := fun x ↦ ⟨Fin.cons (x.1.1 0 - 1) (Fin.tail x.1.1), by
          have h := x.1.2
          rw [Fin.sum_univ_succ] at h
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          have h0 : 1 ≤ x.1.1 0 := Nat.pos_of_ne_zero x.2
          change (x.1.1 0 - 1) + ∑ i : Fin (m + 1), x.1.1 i.succ = k
          omega⟩
        invFun := fun y ↦ ⟨⟨Fin.cons (y.1 0 + 1) (Fin.tail y.1), by
          have h := y.2
          rw [Fin.sum_univ_succ] at h ⊢
          simp only [Fin.cons_zero, Fin.cons_succ]
          change (y.1 0 + 1) + ∑ i : Fin (m + 1), y.1 i.succ = k + 1
          omega⟩, by simp⟩
        left_inv := fun ⟨⟨x, hx⟩, hx0⟩ ↦ Subtype.ext (Subtype.ext (by
          ext i; refine Fin.cases ?_ (fun j ↦ rfl) i
          simp only [Fin.cons_zero]; have h0 : 1 ≤ x 0 := Nat.pos_of_ne_zero hx0; omega))
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by
          ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; simp) }
    rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_congr heqv0, Nat.card_congr heqv1,
      card_tupleSum_eq_choose m (k + 1), card_tupleSum_eq_choose (m + 1) k,
      show k + 1 + (m + 1) = (k + m + 1) + 1 by omega, Nat.choose_succ_succ,
      show k + 1 + m = k + m + 1 by omega, show k + (m + 1) = k + m + 1 by omega, add_comm]

/-- Fixed-point count for `permId4` on `DiffTuple k`. -/
theorem fixDiff_permId4 (k : ℕ) : fixDiff k permId4 = (k + 5).choose 5 := by
  have heqv : MulAction.fixedBy (DiffTuple k) permId4 ≃ { x : Fin 6 → ℕ // ∑ i, x i = k } :=
    ⟨fun x ↦ x.1, fun x ↦ ⟨x, one_smul _ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [fixDiff_def, Nat.card_congr heqv]
  exact card_tupleSum_eq_choose 5 k

/-- Fixed-point count for `permCycle012` on `DiffTuple k`. -/
theorem fixDiff_permCycle012 (k : ℕ) :
    fixDiff k permCycle012 = if 3 ∣ k then k / 3 + 1 else 0 := by
  by_cases h3 : 3 ∣ k
  · rw [ite_eq_left h3]
    have heqv : MulAction.fixedBy (DiffTuple k) permCycle012 ≃
        { y : Fin 2 → ℕ // ∑ i, y i = k / 3 } :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨![x.1 0, x.1 3], by
          obtain ⟨h01, h12, h34, h45⟩ := (mem_fixedBy_diff_permCycle012_iff x).mp hx
          have hsum := x.2
          rw [Fin.sum_univ_six] at hsum
          rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega⟩
        invFun := fun y ↦ ⟨⟨![y.1 0, y.1 0, y.1 0, y.1 1, y.1 1, y.1 1], by
          have hsum := y.2
          rw [Fin.sum_univ_two] at hsum
          rw [Fin.sum_univ_six]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega⟩, (mem_fixedBy_diff_permCycle012_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          obtain ⟨h01, h12, h34, h45⟩ := (mem_fixedBy_diff_permCycle012_iff x).mp hx
          refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
          fin_cases j <;> simp [h01, h12, h34, h45]
        right_inv := fun y ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl) }
    rw [fixDiff_def, Nat.card_congr heqv, card_tupleSum_eq_choose 1 (k / 3), Nat.choose_one_right]
  · rw [ite_eq_right h3, fixDiff_def, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨x, hx⟩ ↦ h3 ?_⟩
    obtain ⟨h01, h12, h34, h45⟩ := (mem_fixedBy_diff_permCycle012_iff x).mp hx
    have hsum := x.2
    rw [Fin.sum_univ_six] at hsum
    exact ⟨x.1 0 + x.1 3, by omega⟩

private lemma two_mul_sum_succ (m : ℕ) : 2 * (∑ s ∈ Finset.range (m + 1), (s + 1)) =
    (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_sym22_even (m : ℕ) :
    6 * (∑ s ∈ Finset.range (m + 1), (s + 1) * (2 * m - 2 * s + 1)) =
      (m + 1) * (m + 2) * (2 * m + 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show 2 * (m + 1) - 2 * (m + 1) + 1 = 1 by omega, mul_one]
    have hcongr : ∑ s ∈ Finset.range (m + 1), (s + 1) * (2 * (m + 1) - 2 * s + 1) =
        ∑ s ∈ Finset.range (m + 1), ((s + 1) * (2 * m - 2 * s + 1) + 2 * (s + 1)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [show 2 * (m + 1) - 2 * s + 1 = (2 * m - 2 * s + 1) + 2 by omega]
      ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, two_mul_sum_succ]
    linarith

private lemma sum_sym22_odd (m : ℕ) :
    3 * (∑ s ∈ Finset.range (m + 1), (s + 1) * (2 * m + 1 - 2 * s + 1)) =
      (m + 1) * (m + 2) * (m + 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show 2 * (m + 1) + 1 - 2 * (m + 1) + 1 = 2 by omega]
    have hcongr : ∑ s ∈ Finset.range (m + 1), (s + 1) * (2 * (m + 1) + 1 - 2 * s + 1) =
        ∑ s ∈ Finset.range (m + 1), ((s + 1) * (2 * m + 1 - 2 * s + 1) + 2 * (s + 1)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [show 2 * (m + 1) + 1 - 2 * s + 1 = (2 * m + 1 - 2 * s + 1) + 2 by omega]
      ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, two_mul_sum_succ]
    linarith

private abbrev Sym22Set (k : ℕ) : Type :=
  { p : (ℕ × ℕ) × (ℕ × ℕ) // p.1.1 + p.1.2 + 2 * (p.2.1 + p.2.2) = k }

private lemma finite_sym22Set (k : ℕ) : Finite (Sym22Set k) :=
  Finite.of_injective
    (fun p : Sym22Set k ↦ ((⟨p.1.1.1, by have := p.2; omega⟩ : Fin (k + 1)),
      (⟨p.1.1.2, by have := p.2; omega⟩ : Fin (k + 1)),
      (⟨p.1.2.1, by have := p.2; omega⟩ : Fin (k + 1)),
      (⟨p.1.2.2, by have := p.2; omega⟩ : Fin (k + 1))))
    (fun p₁ p₂ h ↦ Subtype.ext (by
      rcases p₁ with ⟨⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩, _⟩
      rcases p₂ with ⟨⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩, _⟩
      have ha : a1 = a2 := congrArg (fun t ↦ t.1.1) h
      have hb : b1 = b2 := congrArg (fun t ↦ t.2.1.1) h
      have hc : c1 = c2 := congrArg (fun t ↦ t.2.2.1.1) h
      have hd : d1 = d2 := congrArg (fun t ↦ t.2.2.2.1) h
      simp [ha, hb, hc, hd]))

private lemma card_sym22Set (k : ℕ) :
    Nat.card (Sym22Set k) =
      let m := k / 2
      if 2 ∣ k then (m + 1) * (m + 2) * (2 * m + 3) / 6
      else (m + 1) * (m + 2) * (m + 3) / 3 := by
  let proj (p : Sym22Set k) : Fin (k / 2 + 1) :=
    ⟨p.1.2.1 + p.1.2.2, by have := p.2; omega⟩
  have hfib : Sym22Set k ≃ Σ s : Fin (k / 2 + 1), { p : Sym22Set k // proj p = s } :=
    (Equiv.sigmaFiberEquiv proj).symm
  have hpart : ∀ s : Fin (k / 2 + 1),
      { p : Sym22Set k // proj p = s } ≃
        { u : Fin 2 → ℕ // ∑ i, u i = k - 2 * s.1 } × { v : Fin 2 → ℕ // ∑ i, v i = s.1 } :=
    fun s ↦
    { toFun := fun ⟨p, hp⟩ ↦
        have hps : p.1.2.1 + p.1.2.2 = s.1 := congrArg Fin.val hp
        (⟨![p.1.1.1, p.1.1.2], by
          have hp2 := p.2; rw [Fin.sum_univ_two]; dsimp; omega⟩,
         ⟨![p.1.2.1, p.1.2.2], by rw [Fin.sum_univ_two]; exact hps⟩)
      invFun := fun (u, v) ↦
        ⟨⟨((u.1 0, u.1 1), (v.1 0, v.1 1)), by
          have hu := u.2; have hv := v.2; rw [Fin.sum_univ_two] at hu hv
          have hs : 2 * s.1 ≤ k := by have := s.2; omega
          dsimp only; omega⟩,
         Fin.ext (by have hv := v.2; rw [Fin.sum_univ_two] at hv; exact hv)⟩
      left_inv := fun ⟨⟨((a, b), (c, d)), _⟩, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun (u, v) ↦ by
        ext i <;> fin_cases i <;> rfl }
  have hfinS : Finite (Sym22Set k) := finite_sym22Set k
  let _ := Fintype.ofFinite (Sym22Set k)
  let _ : ∀ s : Fin (k / 2 + 1), Fintype { p : Sym22Set k // proj p = s } := fun _ ↦
    Fintype.ofFinite _
  have hcard : Nat.card (Sym22Set k) =
      ∑ s : Fin (k / 2 + 1), Nat.card { p : Sym22Set k // proj p = s } := by
    rw [Nat.card_congr hfib, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.card_eq_fintype_card]
  have hsum : ∑ s : Fin (k / 2 + 1), Nat.card { p : Sym22Set k // proj p = s } =
      ∑ s ∈ Finset.range (k / 2 + 1), (s + 1) * (k - 2 * s + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ (s + 1) * (k - 2 * s + 1)) (k / 2 + 1)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.card_congr (hpart s), Nat.card_prod,
      card_tupleSum_eq_choose 1 (k - 2 * s.1), card_tupleSum_eq_choose 1 s.1,
      Nat.choose_one_right, Nat.choose_one_right, mul_comm]
  rw [hcard, hsum]
  dsimp only
  by_cases h2 : 2 ∣ k
  · rw [ite_eq_left h2]
    obtain ⟨m, rfl⟩ := h2
    have hm : 2 * m / 2 = m := by omega
    rw [hm]
    exact Nat.eq_div_of_mul_eq_right (by decide) (sum_sym22_even m)
  · rw [ite_eq_right h2]
    have hmod : k = 2 * (k / 2) + 1 := by omega
    have hm : (2 * (k / 2) + 1) / 2 = k / 2 := by omega
    conv_lhs => rw [hmod, hm]
    exact Nat.eq_div_of_mul_eq_right (by decide) (sum_sym22_odd (k / 2))

/-- Fixed-point count for `permDoubleSwap` on `DiffTuple k`. -/
theorem fixDiff_permDoubleSwap (k : ℕ) :
    fixDiff k permDoubleSwap =
      let m := k / 2
      if 2 ∣ k then (m + 1) * (m + 2) * (2 * m + 3) / 6
      else (m + 1) * (m + 2) * (m + 3) / 3 := by
  have heqv : MulAction.fixedBy (DiffTuple k) permDoubleSwap ≃ Sym22Set k :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨((x.1 0, x.1 3), (x.1 1, x.1 2)), by
        obtain ⟨h14, h25⟩ := (mem_fixedBy_diff_permDoubleSwap_iff x).mp hx
        have hsum := x.2; rw [Fin.sum_univ_six] at hsum; dsimp; omega⟩
      invFun := fun ⟨((u, v), (p, q)), hp⟩ ↦ ⟨⟨![u, p, q, v, p, q], by
        rw [Fin.sum_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp at hp; omega⟩, (mem_fixedBy_diff_permDoubleSwap_iff _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨h14, h25⟩ := (mem_fixedBy_diff_permDoubleSwap_iff x).mp hx
        refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
        fin_cases j <;> simp [h14, h25]
      right_inv := fun ⟨((_, _), (_, _)), _⟩ ↦ Subtype.ext rfl }
  rw [fixDiff_def, Nat.card_congr heqv, card_sym22Set]

/-- Fixed-point count for `permSwap12` on `DiffTuple k`. -/
theorem fixDiff_permSwap12 (k : ℕ) :
    fixDiff k permSwap12 =
      let m := k / 2
      if 2 ∣ k then (m + 1) * (m + 2) * (2 * m + 3) / 6
      else (m + 1) * (m + 2) * (m + 3) / 3 := by
  have heqv : MulAction.fixedBy (DiffTuple k) permSwap12 ≃ Sym22Set k :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨((x.1 0, x.1 3), (x.1 1, x.1 4)), by
        obtain ⟨h12, h45⟩ := (mem_fixedBy_diff_permSwap12_iff x).mp hx
        have hsum := x.2; rw [Fin.sum_univ_six] at hsum; dsimp; omega⟩
      invFun := fun ⟨((u, v), (p, q)), hp⟩ ↦ ⟨⟨![u, p, p, v, q, q], by
        rw [Fin.sum_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp at hp; omega⟩, (mem_fixedBy_diff_permSwap12_iff _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨h12, h45⟩ := (mem_fixedBy_diff_permSwap12_iff x).mp hx
        refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
        fin_cases j <;> simp [h12, h45]
      right_inv := fun ⟨((_, _), (_, _)), _⟩ ↦ Subtype.ext rfl }
  rw [fixDiff_def, Nat.card_congr heqv, card_sym22Set]

/-- Fixed-point count for `permCycle0132` on `DiffTuple k`. -/
theorem fixDiff_permCycle0132 (k : ℕ) :
    fixDiff k permCycle0132 = if 2 ∣ k then k / 4 + 1 else 0 := by
  by_cases h2 : 2 ∣ k
  · rw [ite_eq_left h2]
    have heqv : MulAction.fixedBy (DiffTuple k) permCycle0132 ≃ Fin (k / 4 + 1) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1 1, by
          obtain ⟨h03, h12, h24, h45⟩ := (mem_fixedBy_diff_permCycle0132_iff x).mp hx
          have hsum := x.2; rw [Fin.sum_univ_six] at hsum; omega⟩
        invFun := fun j ↦ ⟨⟨![k / 2 - 2 * j.1, j.1, j.1, k / 2 - 2 * j.1, j.1, j.1], by
          rw [Fin.sum_univ_six]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hj : 4 * j.1 ≤ k := by have := j.2; omega
          omega⟩, (mem_fixedBy_diff_permCycle0132_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          obtain ⟨h03, h12, h24, h45⟩ := (mem_fixedBy_diff_permCycle0132_iff x).mp hx
          have hsum := x.2; rw [Fin.sum_univ_six] at hsum
          refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
          fin_cases j <;> simp <;> omega
        right_inv := fun j ↦ Fin.ext rfl }
    rw [fixDiff_def, Nat.card_congr heqv, Nat.card_fin]
  · rw [ite_eq_right h2, fixDiff_def, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨x, hx⟩ ↦ h2 ?_⟩
    obtain ⟨h03, h12, h24, h45⟩ := (mem_fixedBy_diff_permCycle0132_iff x).mp hx
    have hsum := x.2; rw [Fin.sum_univ_six] at hsum
    exact ⟨x.1 0 + 2 * x.1 1, by omega⟩

private lemma mem_perm_fin4_partition (σ : Equiv.Perm (Fin 4)) :
    σ ∈ classId4 ∨ σ ∈ classCycle012 ∨ σ ∈ classDoubleSwap ∨
      σ ∈ classSwap12 ∨ σ ∈ classCycle0132 := by revert σ; decide

private lemma classes_pairwise_disjoint :
    Disjoint classId4 classCycle012 ∧ Disjoint classId4 classDoubleSwap ∧
    Disjoint classId4 classSwap12 ∧ Disjoint classId4 classCycle0132 ∧
    Disjoint classCycle012 classDoubleSwap ∧ Disjoint classCycle012 classSwap12 ∧
    Disjoint classCycle012 classCycle0132 ∧ Disjoint classDoubleSwap classSwap12 ∧
    Disjoint classDoubleSwap classCycle0132 ∧ Disjoint classSwap12 classCycle0132 := by decide

private lemma sum_class_eq {f : Equiv.Perm (Fin 4) → ℕ} (hf : ∀ σ τ, IsConj σ τ → f σ = f τ)
    (s : Finset (Equiv.Perm (Fin 4))) (rep : Equiv.Perm (Fin 4)) (k : ℕ)
    (hc : s.card = k) (hconj : ∀ σ ∈ s, IsConj σ rep) : ∑ σ ∈ s, f σ = k * f rep := by
  rw [Finset.sum_congr rfl fun σ h ↦ hf σ rep (hconj σ h), Finset.sum_const, hc, smul_eq_mul]

private lemma sum_perm_fin4_eq_of_isConj (f : Equiv.Perm (Fin 4) → ℕ)
    (hf : ∀ σ τ, IsConj σ τ → f σ = f τ) :
    ∑ σ : Equiv.Perm (Fin 4), f σ = f permId4 + 8 * f permCycle012 +
      3 * f permDoubleSwap + 6 * f permSwap12 + 6 * f permCycle0132 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 4))) =
      classId4 ∪ (classCycle012 ∪ (classDoubleSwap ∪ (classSwap12 ∪ classCycle0132))) := by
    ext σ; simp [mem_perm_fin4_partition σ]
  have hd := classes_pairwise_disjoint; have hd4 := hd.2.2.2.2.2.2.2.2.2
  have hd3 := Finset.disjoint_union_right.mpr ⟨hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1⟩
  have hd2 := Finset.disjoint_union_right.mpr
    ⟨hd.2.2.2.2.1, Finset.disjoint_union_right.mpr ⟨hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1⟩⟩
  have hd1 := Finset.disjoint_union_right.mpr ⟨hd.1, Finset.disjoint_union_right.mpr
    ⟨hd.2.1, Finset.disjoint_union_right.mpr ⟨hd.2.2.1, hd.2.2.2.1⟩⟩⟩
  rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3, Finset.sum_union hd4,
    sum_class_eq hf classId4 permId4 1 card_classId4 (fun _ ↦ mem_classId4_iff_isConj.mp),
    sum_class_eq hf classCycle012 permCycle012 8 card_classCycle012
      (fun _ ↦ mem_classCycle012_iff_isConj.mp),
    sum_class_eq hf classDoubleSwap permDoubleSwap 3 card_classDoubleSwap
      (fun _ ↦ mem_classDoubleSwap_iff_isConj.mp),
    sum_class_eq hf classSwap12 permSwap12 6 card_classSwap12
      (fun _ ↦ mem_classSwap12_iff_isConj.mp),
    sum_class_eq hf classCycle0132 permCycle0132 6 card_classCycle0132
      (fun _ ↦ mem_classCycle0132_iff_isConj.mp)]; omega

private lemma burnside_perm_fin4 {X : Type*} [MulAction (Equiv.Perm (Fin 4)) X] [Finite X] :
    24 * Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) X) =
      ∑ σ : Equiv.Perm (Fin 4), Nat.card (MulAction.fixedBy X σ) := by
  have h := MulAction.natCard_orbitRel_quotient_mul_natCard_eq_sum_card_fixedBy
    (G := Equiv.Perm (Fin 4)) (X := X)
  have hcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  rwa [hcard, mul_comm, finsum_eq_sum_of_fintype] at h

/-- Burnside's lemma collapsed by `S₄` conjugacy classes for `diffOrbitCount k`. -/
theorem twentyFour_mul_diffOrbitCount_eq_collapsed (k : ℕ) :
    24 * diffOrbitCount k = fixDiff k permId4 + 8 * fixDiff k permCycle012 +
      3 * fixDiff k permDoubleSwap + 6 * fixDiff k permSwap12 + 6 * fixDiff k permCycle0132 := by
  rw [diffOrbitCount_def]
  exact (burnside_perm_fin4 (X := DiffTuple k)).trans
    (sum_perm_fin4_eq_of_isConj (fixDiff k) fun _ _ h ↦ natCard_fixedBy_eq_of_isConj h)

private lemma oneTwenty_mul_choose_five (k : ℕ) :
    120 * (k + 5).choose 5 = (k + 5) * (k + 4) * (k + 3) * (k + 2) * (k + 1) := by
  have h5 : 120 * (k + 5).choose 5 = (k + 5).descFactorial 5 := by
    rw [show (120 : ℕ) = (5 : ℕ).factorial by decide]
    exact (Nat.descFactorial_eq_factorial_mul_choose (k + 5) 5).symm
  rw [h5]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]
  rw [show k + 5 - 4 = k + 1 by omega, show k + 5 - 3 = k + 2 by omega,
    show k + 5 - 2 = k + 3 by omega, show k + 5 - 1 = k + 4 by omega,
    show k + 5 - 0 = k + 5 by omega]
  ring

private lemma twoEightEightZero_mul_diffOrbitCount (k : ℕ) :
    2880 * diffOrbitCount k =
      (k + 5) * (k + 4) * (k + 3) * (k + 2) * (k + 1) +
        960 * (if 3 ∣ k then k / 3 + 1 else 0) +
        1080 * (let m := k / 2
          if 2 ∣ k then (m + 1) * (m + 2) * (2 * m + 3) / 6
          else (m + 1) * (m + 2) * (m + 3) / 3) +
        720 * (if 2 ∣ k then k / 4 + 1 else 0) := by
  have hburn := twentyFour_mul_diffOrbitCount_eq_collapsed k
  rw [fixDiff_permId4, fixDiff_permCycle012, fixDiff_permDoubleSwap, fixDiff_permSwap12,
    fixDiff_permCycle0132] at hburn
  have hmul : 120 * (24 * diffOrbitCount k) = 2880 * diffOrbitCount k := by ring
  rw [← hmul, hburn]
  have hid := oneTwenty_mul_choose_five k
  omega

/-- For `k < 6`, `diffOrbitCount k` equals `stableColumnSeq k`. -/
theorem diffOrbitCount_eq_stableColumnSeq_of_lt_six {k : ℕ} (hk : k < 6) :
    diffOrbitCount k = stableColumnSeq k := by
  have h2880 := twoEightEightZero_mul_diffOrbitCount k
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stableColumnSeq_def, stableColumnOffset_def] at h2880 ⊢ <;> omega

private lemma three_dvd_three_consec (m : ℕ) : 3 ∣ (m + 1) * (m + 2) * (m + 3) := by
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm with h | h | h
  · exact dvd_mul_of_dvd_right ⟨m / 3 + 1, by omega⟩ _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨m / 3 + 1, by omega⟩ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨m / 3 + 1, by omega⟩ _) _

private lemma six_dvd_consec_odd (m : ℕ) :
    6 ∣ (m + 1) * (m + 2) * (2 * m + 3) := by
  have h2 : 2 ∣ (m + 1) * (m + 2) * (2 * m + 3) := by
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨m / 2 + 1, by omega⟩ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨m / 2 + 1, by omega⟩ _) _
  have h3 : 3 ∣ (m + 1) * (m + 2) * (2 * m + 3) := by
    have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm with h | h | h
    · exact dvd_mul_of_dvd_right ⟨2 * (m / 3) + 1, by omega⟩ _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨m / 3 + 1, by omega⟩ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨m / 3 + 1, by omega⟩ _) _
  exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3

private lemma twoEightEightZero_mul_diffOrbitCount_mod (q r : ℕ) :
    let k := 12 * q + r
    2880 * diffOrbitCount k =
      (k + 5) * (k + 4) * (k + 3) * (k + 2) * (k + 1) +
        (if r % 3 = 0 then 960 * (4 * q + r / 3 + 1) else 0) +
        (if r % 2 = 0 then 180 * (6 * q + r / 2 + 1) * (6 * q + r / 2 + 2) * (12 * q + r + 3)
          else 360 * (6 * q + r / 2 + 1) * (6 * q + r / 2 + 2) * (6 * q + r / 2 + 3)) +
        (if r % 2 = 0 then 720 * (3 * q + r / 4 + 1) else 0) := by
  intro k
  have h := twoEightEightZero_mul_diffOrbitCount k
  have h3 : (3 ∣ k) ↔ r % 3 = 0 := by omega
  have h2 : (2 ∣ k) ↔ r % 2 = 0 := by omega
  have hk3 : k / 3 = 4 * q + r / 3 := by omega
  have hk2 : k / 2 = 6 * q + r / 2 := by omega
  have hk4 : k / 4 = 3 * q + r / 4 := by omega
  simp only [h, h3, h2, hk3, hk2, hk4]
  by_cases hr2 : r % 2 = 0
  · simp only [hr2, ↓reduceIte]
    have h6 := six_dvd_consec_odd (6 * q + r / 2)
    have h2m : 2 * (6 * q + r / 2) + 3 = 12 * q + r + 3 := by omega
    rw [h2m] at h6
    have hmul6 := Nat.mul_div_cancel' h6
    have hdiv6 : 1080 * ((6 * q + r / 2 + 1) * (6 * q + r / 2 + 2) * (12 * q + r + 3) / 6) =
        180 * (6 * q + r / 2 + 1) * (6 * q + r / 2 + 2) * (12 * q + r + 3) := by
      rw [show (1080 : ℕ) = 180 * 6 by decide, mul_assoc, hmul6]; ring
    rw [h2m, hdiv6]
    by_cases hr3 : r % 3 = 0 <;> simp [hr3]
  · simp only [hr2, ↓reduceIte]
    have h3d := three_dvd_three_consec (6 * q + r / 2)
    have hmul3 := Nat.mul_div_cancel' h3d
    have hdiv3 : 1080 * ((6 * q + r / 2 + 1) * (6 * q + r / 2 + 2) * (6 * q + r / 2 + 3) / 3) =
        360 * (6 * q + r / 2 + 1) * (6 * q + r / 2 + 2) * (6 * q + r / 2 + 3) := by
      rw [show (1080 : ℕ) = 360 * 3 by decide, mul_assoc, hmul3]; ring
    rw [hdiv3]
    by_cases hr3 : r % 3 = 0 <;> simp [hr3]

private lemma diffOrbitCount_add_six (k : ℕ) :
    diffOrbitCount k + stableColumnSeq (k + 6) = diffOrbitCount (k + 6) := by
  let q := k / 12
  let r := k % 12
  have hqr : k = 12 * q + r := (Nat.div_add_mod k 12).symm
  have hr : r < 12 := Nat.mod_lt k (by decide)
  have hk_mul : 2880 * diffOrbitCount k + 2880 * stableColumnSeq (k + 6) =
      2880 * diffOrbitCount (k + 6) := by
    have h96 : 2880 * stableColumnSeq (k + 6) =
        30 * ((k + 6) ^ 4 + 42 * (k + 6) ^ 2 + stableColumnOffset (k + 6)) := by
      have hm := ninetySix_mul_stableColumnSeq (k + 6)
      linarith
    rw [h96, hqr]
    rcases (by omega : r < 6 ∨ 6 ≤ r) with hr_lt | hr_ge
    · have h1 := twoEightEightZero_mul_diffOrbitCount_mod q r
      have h2 := twoEightEightZero_mul_diffOrbitCount_mod q (r + 6)
      dsimp only at h1 h2
      rw [show 12 * q + r + 6 = 12 * q + (r + 6) by omega, h1, h2,
        stableColumnOffset_eq_mod (by omega)]
      have hmod : (12 * q + (r + 6)) % 12 = r + 6 := by omega
      rw [hmod]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
        hr | hr | hr | hr | hr | hr <;> simp [hr] <;> ring
    · have h1 := twoEightEightZero_mul_diffOrbitCount_mod q r
      have h2 := twoEightEightZero_mul_diffOrbitCount_mod (q + 1) (r - 6)
      dsimp only at h1 h2
      rw [show 12 * q + r + 6 = 12 * (q + 1) + (r - 6) by omega, h1, h2,
        stableColumnOffset_eq_mod (by omega)]
      have hmod : (12 * (q + 1) + (r - 6)) % 12 = r - 6 := by omega
      rw [hmod]
      rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
        hr | hr | hr | hr | hr | hr <;> simp [hr] <;> ring
  omega

/-- Recurrence relating `diffOrbitCount` at `k - 6` and `k` via `stableColumnSeq k` for `6 ≤ k`.
-/
theorem diffOrbitCount_sub_six_add_stableColumnSeq {k : ℕ} (hk : 6 ≤ k) :
    diffOrbitCount (k - 6) + stableColumnSeq k = diffOrbitCount k := by
  have h := diffOrbitCount_add_six (k - 6)
  rwa [Nat.sub_add_cancel hk] at h

/-! ### 3. Unconditional stabilization for `2 * k ≤ d` -/

private noncomputable def orbitQuotientSumEquiv {G X : Type*} [Group G] [MulAction G X]
    (P : X → Prop) (hP : ∀ (g : G) (x : X), P (g • x) ↔ P x)
    [MulAction G { x : X // P x }] [MulAction G { x : X // ¬ P x }]
    (hsmul1 : ∀ (g : G) (x : { x : X // P x }), (g • x).1 = g • x.1)
    (hsmul2 : ∀ (g : G) (x : { x : X // ¬ P x }), (g • x).1 = g • x.1) :
    MulAction.orbitRel.Quotient G X ≃
      MulAction.orbitRel.Quotient G { x : X // P x } ⊕
        MulAction.orbitRel.Quotient G { x : X // ¬ P x } := by
  classical
  refine
    { toFun := Quotient.lift
        (fun x ↦ if hx : P x then Sum.inl (Quotient.mk (MulAction.orbitRel G _) ⟨x, hx⟩)
          else Sum.inr (Quotient.mk (MulAction.orbitRel G _) ⟨x, hx⟩))
        (fun x y hxy ↦ by
          change (MulAction.orbitRel G X) x y at hxy
          obtain ⟨g, hgx⟩ := MulAction.orbitRel_apply.mp hxy
          dsimp only at hgx
          by_cases hy : P y
          · have hx : P x := by rw [← hgx]; exact (hP g y).mpr hy
            rw [dite_eq_left hx, dite_eq_left hy]
            congr 1; apply Quotient.sound
            change (MulAction.orbitRel G { x : X // P x }) _ _
            rw [MulAction.orbitRel_apply]
            exact ⟨g, Subtype.ext ((hsmul1 g ⟨y, hy⟩).trans hgx)⟩
          · have hx : ¬ P x := fun h ↦ by apply hy; rw [← hgx] at h; exact (hP g y).mp h
            rw [dite_eq_right hx, dite_eq_right hy]
            congr 1; apply Quotient.sound
            change (MulAction.orbitRel G { x : X // ¬ P x }) _ _
            rw [MulAction.orbitRel_apply]
            exact ⟨g, Subtype.ext ((hsmul2 g ⟨y, hy⟩).trans hgx)⟩)
      invFun := Sum.elim
        (Quotient.lift (fun x ↦ Quotient.mk (MulAction.orbitRel G X) x.1) fun x y hxy ↦ by
          change (MulAction.orbitRel G { x : X // P x }) x y at hxy
          obtain ⟨g, hgx⟩ := MulAction.orbitRel_apply.mp hxy
          dsimp only at hgx
          apply Quotient.sound; change (MulAction.orbitRel G X) _ _
          rw [MulAction.orbitRel_apply]
          exact ⟨g, (hsmul1 g y).symm.trans (congrArg Subtype.val hgx)⟩)
        (Quotient.lift (fun x ↦ Quotient.mk (MulAction.orbitRel G X) x.1) fun x y hxy ↦ by
          change (MulAction.orbitRel G { x : X // ¬ P x }) x y at hxy
          obtain ⟨g, hgx⟩ := MulAction.orbitRel_apply.mp hxy
          dsimp only at hgx
          apply Quotient.sound; change (MulAction.orbitRel G X) _ _
          rw [MulAction.orbitRel_apply]
          exact ⟨g, (hsmul2 g y).symm.trans (congrArg Subtype.val hgx)⟩)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change Sum.elim _ _ (Quotient.lift _ _ (Quotient.mk _ x)) = Quotient.mk _ x
        rw [Quotient.lift_mk]
        split_ifs
        · rw [Sum.elim_inl, Quotient.lift_mk]
        · rw [Sum.elim_inr, Quotient.lift_mk]
      right_inv := fun s ↦ by
        rcases s with q | q
        · refine Quotient.inductionOn q fun x ↦ ?_
          change Quotient.lift _ _ (Sum.elim _ _ (Sum.inl (Quotient.mk _ x))) =
            Sum.inl (Quotient.mk _ x)
          rw [Sum.elim_inl, Quotient.lift_mk, Quotient.lift_mk, dite_eq_left x.2]
        · refine Quotient.inductionOn q fun x ↦ ?_
          change Quotient.lift _ _ (Sum.elim _ _ (Sum.inr (Quotient.mk _ x))) =
            Sum.inr (Quotient.mk _ x)
          rw [Sum.elim_inr, Quotient.lift_mk, Quotient.lift_mk, dite_eq_right x.2] }

private noncomputable def orbitQuotientEquivOfEquiv {G A B : Type*} [Group G]
    [MulAction G A] [MulAction G B] (e : A ≃ B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    MulAction.orbitRel.Quotient G A ≃ MulAction.orbitRel.Quotient G B where
  toFun := Quotient.lift (fun a ↦ Quotient.mk'' (e a)) fun a₁ a₂ h ↦ by
    change (MulAction.orbitRel G A) a₁ a₂ at h
    rcases MulAction.orbitRel_apply.mp h with ⟨g, hg⟩
    apply Quotient.sound; change (MulAction.orbitRel G B) _ _
    rw [MulAction.orbitRel_apply]; exact ⟨g, by dsimp only at hg ⊢; rw [← he g a₂, hg]⟩
  invFun := Quotient.lift (fun b ↦ Quotient.mk'' (e.symm b)) fun b₁ b₂ h ↦ by
    change (MulAction.orbitRel G B) b₁ b₂ at h
    rcases MulAction.orbitRel_apply.mp h with ⟨g, hg⟩
    apply Quotient.sound; change (MulAction.orbitRel G A) _ _
    rw [MulAction.orbitRel_apply]
    refine ⟨g, e.injective ?_⟩
    dsimp only at hg
    rw [he g (e.symm b₂), e.apply_symm_apply, e.apply_symm_apply, hg]
  left_inv q := by induction q using Quotient.ind with | _ a => simp
  right_inv q := by induction q using Quotient.ind with | _ b => simp

private abbrev PosDiffTuple (k : ℕ) : Type := { x : DiffTuple k // ¬ ∃ i : Fin 6, x.1 i = 0 }

private instance instMulActionPermPosDiffTuple (k : ℕ) :
    MulAction (Equiv.Perm (Fin 4)) (PosDiffTuple k) where
  smul σ x := ⟨σ • x.1, by
    rintro ⟨i, hi⟩
    apply x.2
    refine ⟨edgePerm σ⁻¹ i, ?_⟩
    simpa [smul_diffTuple_apply] using hi⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.1)

/-- For every `k : ℕ`, the number of `Perm (Fin 4)`-orbits on `ZeroDiffTuple k` equals
`stableColumnSeq k`. -/
theorem natCard_orbit_zeroDiffTuple (k : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (ZeroDiffTuple k)) =
      stableColumnSeq k := by
  have hP : ∀ (σ : Equiv.Perm (Fin 4)) (x : DiffTuple k),
      (∃ i : Fin 6, (σ • x).1 i = 0) ↔ (∃ i : Fin 6, x.1 i = 0) := by
    intro σ x
    constructor
    · rintro ⟨i, hi⟩; exact ⟨edgePerm σ⁻¹ i, by simpa [smul_diffTuple_apply] using hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨edgePerm σ i, ?_⟩
      change x.1 ((edgePerm σ).symm (edgePerm σ i)) = 0
      rw [Equiv.symm_apply_apply, hi]
  have heqv := orbitQuotientSumEquiv (G := Equiv.Perm (Fin 4)) (X := DiffTuple k)
    (fun x ↦ ∃ i : Fin 6, x.1 i = 0) hP (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hcard : diffOrbitCount k =
      Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (ZeroDiffTuple k)) +
        Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (PosDiffTuple k)) := by
    rw [diffOrbitCount_def, Nat.card_congr heqv, Nat.card_sum]
  by_cases hk : k < 6
  · have hemp : IsEmpty (PosDiffTuple k) := ⟨fun x ↦ by
      have hpos : ∀ i : Fin 6, 1 ≤ x.1.1 i := fun i ↦ Nat.pos_of_ne_zero fun h ↦ x.2 ⟨i, h⟩
      have hsum := x.1.2
      have h6 : 6 ≤ ∑ i : Fin 6, x.1.1 i := by
        calc 6 = ∑ _i : Fin 6, 1 := by simp
          _ ≤ ∑ i : Fin 6, x.1.1 i := Finset.sum_le_sum fun i _ ↦ hpos i
      omega⟩
    have hempQ : IsEmpty (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (PosDiffTuple k)) :=
      ⟨fun q ↦ Quotient.inductionOn' q fun x ↦ hemp.false x⟩
    have h0 : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (PosDiffTuple k)) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl hempQ)
    rw [h0, add_zero] at hcard
    rw [← hcard, diffOrbitCount_eq_stableColumnSeq_of_lt_six hk]
  · have hk6 : 6 ≤ k := Nat.le_of_not_lt hk
    let hshift : PosDiffTuple k ≃ DiffTuple (k - 6) :=
      { toFun := fun x ↦ ⟨fun i ↦ x.1.1 i - 1, by
          have hpos : ∀ i : Fin 6, 1 ≤ x.1.1 i := fun i ↦ Nat.pos_of_ne_zero fun h ↦ x.2 ⟨i, h⟩
          have hsum := x.1.2
          rw [Fin.sum_univ_six] at hsum ⊢
          have := hpos 0; have := hpos 1; have := hpos 2
          have := hpos 3; have := hpos 4; have := hpos 5
          omega⟩
        invFun := fun y ↦ ⟨⟨fun i ↦ y.1 i + 1, by
          have hsum := y.2
          rw [Fin.sum_univ_six] at hsum ⊢
          omega⟩, by rintro ⟨i, hi⟩; dsimp only at hi; omega⟩
        left_inv := fun ⟨⟨x, hx⟩, hne⟩ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          have hpos : 1 ≤ x i := Nat.pos_of_ne_zero fun h ↦ hne ⟨i, h⟩
          dsimp only
          omega))
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (funext fun i ↦ by simp) }
    have hshift_eq : ∀ (σ : Equiv.Perm (Fin 4)) (x : PosDiffTuple k),
        hshift (σ • x) = σ • hshift x := fun σ x ↦
      Subtype.ext (funext fun i ↦ by
        change (σ • x.1).1 i - 1 = x.1.1 (edgePerm σ⁻¹ i) - 1
        rw [smul_diffTuple_apply])
    have hq := orbitQuotientEquivOfEquiv hshift hshift_eq
    have hpos_card : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (PosDiffTuple k)) =
        diffOrbitCount (k - 6) := by
      rw [diffOrbitCount_def, Nat.card_congr hq]
    rw [hpos_card] at hcard
    have hrec := diffOrbitCount_sub_six_add_stableColumnSeq hk6
    omega

private def graphEdgeAt (G : K4EdgeGraph) (j : Fin 6) : ℕ :=
  match j with
  | 0 => G.A
  | 1 => G.B
  | 2 => G.C
  | 3 => G.a
  | 4 => G.b
  | 5 => G.c

private lemma graphEdgeAt_eq_edge (G : K4EdgeGraph) (j : Fin 6) :
    graphEdgeAt G j = G.edge (edgePair j).1 (edgePair j).2 := by
  fin_cases j <;> rfl

private lemma graphEdgeAt_smul (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) (j : Fin 6) :
    graphEdgeAt (σ • G) j = graphEdgeAt G (edgePerm σ⁻¹ j) := by
  rw [graphEdgeAt_eq_edge, K4EdgeGraph.smul_edge, graphEdgeAt_eq_edge]
  have hne : σ⁻¹ (edgePair j).1 ≠ σ⁻¹ (edgePair j).2 := σ⁻¹.injective.ne (edgePair_ne j)
  rcases edgePair_edgeIdx hne with h | h
  · rw [edgePerm_apply, h]
  · rw [edgePerm_apply, h, G.edge_comm]

private def graphToZeroDiff {d k : ℕ} (G : Tnd (6 * d - k) d) : ZeroDiffTuple k := by
  have hp : G.1.perimeter = 6 * d - k := G.2.1
  have hd : G.1.diameter = d := G.2.2.1
  have hle : ∀ j : Fin 6, graphEdgeAt G.1 j ≤ d := fun j ↦ by
    rw [graphEdgeAt_eq_edge]
    exact Nat.le_trans (G.1.edge_le_diameter _ _) hd.le
  have hsum_pos : G.1.perimeter ≤ 6 * d :=
    Nat.le_trans G.1.perimeter_le_six_mul_diameter (Nat.mul_le_mul_left 6 hd.le)
  have hk_le : k ≤ 6 * d := by
    have h6 := hle 0; have := G.1.hA
    rw [K4EdgeGraph.perimeter_def] at hp; omega
  refine ⟨⟨fun j ↦ d - graphEdgeAt G.1 j, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_six]
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    rw [K4EdgeGraph.perimeter_def] at hp
    dsimp [graphEdgeAt] at h0 h1 h2 h3 h4 h5 ⊢
    omega
  · obtain ⟨u, v, huv, huv_eq⟩ := G.1.exists_edge_eq_diameter
    refine ⟨edgeIdx u v, ?_⟩
    rw [hd] at huv_eq
    rcases edgePair_edgeIdx huv with h | h
    · have hge : graphEdgeAt G.1 (edgeIdx u v) = d := by
        rw [graphEdgeAt_eq_edge, h, huv_eq]
      simp [hge]
    · have hge : graphEdgeAt G.1 (edgeIdx u v) = d := by
        rw [graphEdgeAt_eq_edge, h, G.1.edge_comm, huv_eq]
      simp [hge]

private lemma graphToZeroDiff_injective (d k : ℕ) :
    Function.Injective (graphToZeroDiff (d := d) (k := k)) := by
  intro G₁ G₂ h
  have hd1 : G₁.1.diameter = d := G₁.2.2.1
  have hd2 : G₂.1.diameter = d := G₂.2.2.1
  have hle1 : ∀ j : Fin 6, graphEdgeAt G₁.1 j ≤ d := fun j ↦ by
    rw [graphEdgeAt_eq_edge]; exact Nat.le_trans (G₁.1.edge_le_diameter _ _) hd1.le
  have hle2 : ∀ j : Fin 6, graphEdgeAt G₂.1 j ≤ d := fun j ↦ by
    rw [graphEdgeAt_eq_edge]; exact Nat.le_trans (G₂.1.edge_le_diameter _ _) hd2.le
  have hco : ∀ j : Fin 6, d - graphEdgeAt G₁.1 j = d - graphEdgeAt G₂.1 j :=
    fun j ↦ congrArg (fun x : ZeroDiffTuple k ↦ x.1.1 j) h
  have hedge : ∀ j : Fin 6, graphEdgeAt G₁.1 j = graphEdgeAt G₂.1 j := fun j ↦ by
    have := hle1 j; have := hle2 j; have := hco j; omega
  exact Subtype.ext (K4EdgeGraph.ext (hedge 0) (hedge 1) (hedge 2) (hedge 3) (hedge 4) (hedge 5))

private lemma graphToZeroDiff_smul {d k : ℕ} (σ : Equiv.Perm (Fin 4)) (G : Tnd (6 * d - k) d) :
    graphToZeroDiff (σ • G) = σ • graphToZeroDiff G := by
  refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
  change d - graphEdgeAt (σ • G).1 j = (σ • graphToZeroDiff G).1.1 j
  rw [smul_tnd_coe, graphEdgeAt_smul, smul_zeroDiffTuple_coe, smul_diffTuple_apply]
  rfl

private def diffToK4Graph {d k : ℕ} (hx_lt : ∀ x : ZeroDiffTuple k, ∀ j : Fin 6, x.1.1 j < d)
    (x : ZeroDiffTuple k) : K4EdgeGraph :=
  ⟨d - x.1.1 0, d - x.1.1 1, d - x.1.1 2, d - x.1.1 3, d - x.1.1 4, d - x.1.1 5,
    Nat.sub_pos_of_lt (hx_lt x 0), Nat.sub_pos_of_lt (hx_lt x 1), Nat.sub_pos_of_lt (hx_lt x 2),
    Nat.sub_pos_of_lt (hx_lt x 3), Nat.sub_pos_of_lt (hx_lt x 4), Nat.sub_pos_of_lt (hx_lt x 5)⟩

private lemma graphEdgeAt_diffToK4Graph {d k : ℕ}
    (hx_lt : ∀ x : ZeroDiffTuple k, ∀ j : Fin 6, x.1.1 j < d)
    (x : ZeroDiffTuple k) (j : Fin 6) :
    graphEdgeAt (diffToK4Graph hx_lt x) j = d - x.1.1 j := by
  fin_cases j <;> rfl

private lemma diffToK4Graph_condT1 {d k : ℕ}
    (hx_lt : ∀ x : ZeroDiffTuple k, ∀ j : Fin 6, x.1.1 j < d) (x : ZeroDiffTuple k) :
    CondT1 (6 * d - k) (diffToK4Graph hx_lt x) := by
  rw [condT1_def, K4EdgeGraph.perimeter_def]
  dsimp [diffToK4Graph]
  have hsum := x.1.2
  rw [Fin.sum_univ_six] at hsum
  have h0 := (hx_lt x 0).le; have h1 := (hx_lt x 1).le; have h2 := (hx_lt x 2).le
  have h3 := (hx_lt x 3).le; have h4 := (hx_lt x 4).le; have h5 := (hx_lt x 5).le
  omega

private lemma diffToK4Graph_condT1' {d k : ℕ}
    (hx_lt : ∀ x : ZeroDiffTuple k, ∀ j : Fin 6, x.1.1 j < d) (x : ZeroDiffTuple k) :
    CondT1' d (diffToK4Graph hx_lt x) := by
  rw [condT1'_def, K4EdgeGraph.diameter_def]
  dsimp [diffToK4Graph]
  refine le_antisymm ?_ ?_
  · simp only [max_le_iff]
    exact ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _,
      Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩
  · obtain ⟨i, hi⟩ := x.2
    fin_cases i <;> dsimp at hi <;>
      simp only [hi, Nat.sub_zero, le_max_iff, le_refl, true_or, or_true]

private noncomputable def tndEquivZeroDiffTupleOfCond {d k : ℕ}
    (hx_lt : ∀ x : ZeroDiffTuple k, ∀ j : Fin 6, x.1.1 j < d)
    (hx_real : ∀ x : ZeroDiffTuple k, CondT2_T6 (diffToK4Graph hx_lt x)) :
    Tnd (6 * d - k) d ≃ ZeroDiffTuple k where
  toFun := graphToZeroDiff
  invFun x := ⟨diffToK4Graph hx_lt x, diffToK4Graph_condT1 hx_lt x,
    diffToK4Graph_condT1' hx_lt x, hx_real x⟩
  left_inv G := graphToZeroDiff_injective d k (by
    refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
    have hle : graphEdgeAt G.1 j ≤ d := by
      rw [graphEdgeAt_eq_edge]; exact Nat.le_trans (G.1.edge_le_diameter _ _) G.2.2.1.le
    change d - graphEdgeAt (diffToK4Graph hx_lt (graphToZeroDiff G)) j =
      (graphToZeroDiff G).1.1 j
    rw [graphEdgeAt_diffToK4Graph]
    change d - (d - (d - graphEdgeAt G.1 j)) = d - graphEdgeAt G.1 j
    omega)
  right_inv x := by
    refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
    have hlt := hx_lt x j
    dsimp [graphToZeroDiff]
    rw [graphEdgeAt_diffToK4Graph]
    omega

private lemma diffTuple_lt_of_two_mul_le {d k : ℕ} (hd : 1 ≤ d) (hk : 2 * k ≤ d)
    (x : ZeroDiffTuple k) (j : Fin 6) : x.1.1 j < d := by
  have hj := Finset.single_le_sum (f := x.1.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  rw [x.1.2] at hj
  omega

/-- Equivariant bijection between `Tnd (6 * d - k) d` and `ZeroDiffTuple k` whenever `1 ≤ d` and
`2 * k ≤ d`. -/
noncomputable def tnd_equiv_zeroDiffTuple {d k : ℕ} (hd : 1 ≤ d) (hk : 2 * k ≤ d) :
    Tnd (6 * d - k) d ≃ ZeroDiffTuple k :=
  tndEquivZeroDiffTupleOfCond (diffTuple_lt_of_two_mul_le hd hk) fun x ↦ by
    have hp := diffToK4Graph_condT1 (diffTuple_lt_of_two_mul_le hd hk) x
    have hdiam := diffToK4Graph_condT1' (diffTuple_lt_of_two_mul_le hd hk) x
    rw [condT1_def] at hp
    rw [condT1'_def] at hdiam
    refine condT2_T6_of_two_mul_sub_le_diameter hdiam hd ?_
    rw [hp]
    omega

/-- The bijection `tnd_equiv_zeroDiffTuple` is `Perm (Fin 4)`-equivariant. -/
theorem tnd_equiv_zeroDiffTuple_smul {d k : ℕ} (hd : 1 ≤ d) (hk : 2 * k ≤ d)
    (σ : Equiv.Perm (Fin 4)) (G : Tnd (6 * d - k) d) :
    tnd_equiv_zeroDiffTuple hd hk (σ • G) = σ • tnd_equiv_zeroDiffTuple hd hk G :=
  graphToZeroDiff_smul σ G

/-- Unconditional stabilization theorem: for every `d ≥ 1` and `2 * k ≤ d`,
`tnd (6 * d - k) d = stableColumnSeq k`. -/
theorem tnd_six_mul_sub_eq_stableColumnSeq {d k : ℕ} (hd : 1 ≤ d) (hk : 2 * k ≤ d) :
    tnd (6 * d - k) d = stableColumnSeq k := by
  have hq := orbitQuotientEquivOfEquiv (tnd_equiv_zeroDiffTuple hd hk)
    (tnd_equiv_zeroDiffTuple_smul hd hk)
  rw [tnd_def, Nat.card_congr hq, natCard_orbit_zeroDiffTuple]

/-! ### 4. Small-`k` bottom-column exact formulas -/

/-- Bottom column value `tnd (6 * d) d = 1` for `d ≥ 1`. -/
theorem tnd_six_mul {d : ℕ} (hd : 1 ≤ d) : tnd (6 * d) d = 1 := by
  rw [show 6 * d = 6 * d - 0 by omega, tnd_six_mul_sub_eq_stableColumnSeq hd (k := 0) (by omega)]
  simp [stableColumnSeq_def, stableColumnOffset_def]

/-- Bottom column value `tnd (6 * d - 1) d = 1` for `d ≥ 2`. -/
theorem tnd_six_mul_sub_one {d : ℕ} (hd : 2 ≤ d) : tnd (6 * d - 1) d = 1 := by
  rw [tnd_six_mul_sub_eq_stableColumnSeq (by omega : 1 ≤ d) (k := 1) (by omega)]
  simp [stableColumnSeq_def, stableColumnOffset_def]

private def tuplesSum : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | m + 1, k => (List.range (k + 1)).flatMap fun a ↦
      (tuplesSum m (k - a)).map (a :: ·)

private lemma mem_tuplesSum :
    ∀ (m k : ℕ) (l : List ℕ), l.length = m → l.sum = k → l ∈ tuplesSum m k
  | 0, k, [], _, hsum => by
    simp only [List.sum_nil] at hsum; subst hsum; simp [tuplesSum]
  | 0, _, _ :: _, hlen, _ => by simp at hlen
  | m + 1, k, [], hlen, _ => by simp at hlen
  | m + 1, k, a :: t, hlen, hsum => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.sum_cons] at hsum
    simp only [tuplesSum, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨a, by omega, t, mem_tuplesSum m (k - a) t hlen (by omega), rfl⟩

private def checkTupleCond (d : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [x0, x1, x2, x3, x4, x5] =>
    if h : x0 < d ∧ x1 < d ∧ x2 < d ∧ x3 < d ∧ x4 < d ∧ x5 < d then
      decide (CondT2_T6 ⟨d - x0, d - x1, d - x2, d - x3, d - x4, d - x5,
        Nat.sub_pos_of_lt h.1, Nat.sub_pos_of_lt h.2.1, Nat.sub_pos_of_lt h.2.2.1,
        Nat.sub_pos_of_lt h.2.2.2.1, Nat.sub_pos_of_lt h.2.2.2.2.1,
        Nat.sub_pos_of_lt h.2.2.2.2.2⟩)
    else false
  | _ => false

private lemma condT2_T6_of_all_checkTupleCond {d k : ℕ}
    (hall : (tuplesSum 6 k).all (checkTupleCond d) = true)
    (hx_lt : ∀ x : ZeroDiffTuple k, ∀ j : Fin 6, x.1.1 j < d)
    (x : ZeroDiffTuple k) : CondT2_T6 (diffToK4Graph hx_lt x) := by
  let l : List ℕ := [x.1.1 0, x.1.1 1, x.1.1 2, x.1.1 3, x.1.1 4, x.1.1 5]
  have hl_mem : l ∈ tuplesSum 6 k := mem_tuplesSum 6 k l rfl (by
    have hsum := x.1.2
    rw [Fin.sum_univ_six] at hsum
    change [x.1.1 0, x.1.1 1, x.1.1 2, x.1.1 3, x.1.1 4, x.1.1 5].sum = k
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega)
  have hchk := List.all_eq_true.mp hall l hl_mem
  have hlt : x.1.1 0 < d ∧ x.1.1 1 < d ∧ x.1.1 2 < d ∧ x.1.1 3 < d ∧
      x.1.1 4 < d ∧ x.1.1 5 < d :=
    ⟨hx_lt x 0, hx_lt x 1, hx_lt x 2, hx_lt x 3, hx_lt x 4, hx_lt x 5⟩
  dsimp [l, checkTupleCond] at hchk
  rw [dite_eq_left hlt] at hchk
  exact of_decide_eq_true hchk

private lemma tnd_of_all_checkTupleCond {d k : ℕ} (hkd : k < d)
    (hall : (tuplesSum 6 k).all (checkTupleCond d) = true) :
    tnd (6 * d - k) d = stableColumnSeq k := by
  have hx_lt : ∀ x : ZeroDiffTuple k, ∀ j : Fin 6, x.1.1 j < d := fun x j ↦ by
    have hj := Finset.single_le_sum (f := x.1.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [x.1.2] at hj
    omega
  let e := tndEquivZeroDiffTupleOfCond hx_lt (condT2_T6_of_all_checkTupleCond hall hx_lt)
  have hq := orbitQuotientEquivOfEquiv e (fun σ G ↦ graphToZeroDiff_smul σ G)
  rw [tnd_def, Nat.card_congr hq, natCard_orbit_zeroDiffTuple]

/-- Bottom column value `tnd (6 * d - 2) d = 3` for `d ≥ 3`. -/
theorem tnd_six_mul_sub_two {d : ℕ} (hd : 3 ≤ d) : tnd (6 * d - 2) d = 3 := by
  by_cases hd4 : 4 ≤ d
  · rw [tnd_six_mul_sub_eq_stableColumnSeq (by omega : 1 ≤ d) (k := 2) (by omega)]
    simp [stableColumnSeq_def, stableColumnOffset_def]
  · obtain rfl : d = 3 := by omega
    have hall : (tuplesSum 6 2).all (checkTupleCond 3) = true := by decide
    rw [tnd_of_all_checkTupleCond (d := 3) (k := 2) (by decide) hall]
    simp [stableColumnSeq_def, stableColumnOffset_def]

/-- Bottom column value `tnd (6 * d - 3) d = 6` for `d ≥ 4`. -/
theorem tnd_six_mul_sub_three {d : ℕ} (hd : 4 ≤ d) : tnd (6 * d - 3) d = 6 := by
  by_cases hd6 : 6 ≤ d
  · rw [tnd_six_mul_sub_eq_stableColumnSeq (by omega : 1 ≤ d) (k := 3) (by omega)]
    simp [stableColumnSeq_def, stableColumnOffset_def]
  · rcases (by omega : d = 4 ∨ d = 5) with rfl | rfl
    · have hall : (tuplesSum 6 3).all (checkTupleCond 4) = true := by decide
      rw [tnd_of_all_checkTupleCond (d := 4) (k := 3) (by decide) hall]
      simp [stableColumnSeq_def, stableColumnOffset_def]
    · have hall : (tuplesSum 6 3).all (checkTupleCond 5) = true := by decide
      rw [tnd_of_all_checkTupleCond (d := 5) (k := 3) (by decide) hall]
      simp [stableColumnSeq_def, stableColumnOffset_def]

/-! ### 5. Boundary obstruction at `(d = 29, n = 146)` and open conjecture -/

private lemma card_lt_of_inj_not_surj {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (hf : Function.Injective f) {b₀ : B} (hb₀ : ∀ a, f a ≠ b₀) :
    Nat.card A < Nat.card B := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f hf (b := b₀) ?_
  rintro ⟨a, ha⟩
  exact hb₀ a ha

private noncomputable def orbitMapOfEquivInj {G A B : Type*} [Group G]
    [MulAction G A] [MulAction G B] (f : A → B) (hf_smul : ∀ (g : G) (a : A), f (g • a) = g • f a) :
    MulAction.orbitRel.Quotient G A → MulAction.orbitRel.Quotient G B :=
  Quotient.lift (fun a ↦ Quotient.mk'' (f a)) fun a₁ a₂ h ↦ by
    change (MulAction.orbitRel G A) a₁ a₂ at h
    rcases MulAction.orbitRel_apply.mp h with ⟨g, hg⟩
    apply Quotient.sound; change (MulAction.orbitRel G B) _ _
    rw [MulAction.orbitRel_apply]; exact ⟨g, by dsimp only at hg ⊢; rw [← hf_smul g a₂, hg]⟩

private lemma orbitMapOfEquivInj_injective {G A B : Type*} [Group G]
    [MulAction G A] [MulAction G B] (f : A → B) (hf : Function.Injective f)
    (hf_smul : ∀ (g : G) (a : A), f (g • a) = g • f a) :
    Function.Injective (orbitMapOfEquivInj f hf_smul) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.ind with | _ a₁ =>
  induction q₂ using Quotient.ind with | _ a₂ =>
  dsimp [orbitMapOfEquivInj] at hq
  rcases MulAction.orbitRel_apply.mp (Quotient.exact hq) with ⟨g, hg⟩
  change g • f a₂ = f a₁ at hg
  rw [← hf_smul g a₂] at hg
  have ha : g • a₂ = a₁ := hf hg
  apply Quotient.sound; change (MulAction.orbitRel G A) _ _
  rw [MulAction.orbitRel_apply]; exact ⟨g, ha⟩

/-- Strict boundary inequality `tnd (6 * 29 - 28) 29 < stableColumnSeq 28` witnessing
non-stabilization at `d = 29`, `n = 146`. -/
theorem tnd_oneFourSix_twentyNine_lt_stableColumnSeq :
    tnd (6 * 29 - 28) 29 < stableColumnSeq 28 := by
  let b₀ : ZeroDiffTuple 28 :=
    ⟨⟨![0, 14, 14, 0, 0, 0], by decide⟩, ⟨0, by decide⟩⟩
  have hnot : ∀ G : Tnd (6 * 29 - 28) 29, graphToZeroDiff G ≠ b₀ := by
    intro G hG
    have hle : ∀ j : Fin 6, graphEdgeAt G.1 j ≤ 29 := fun j ↦ by
      rw [graphEdgeAt_eq_edge]; exact Nat.le_trans (G.1.edge_le_diameter _ _) G.2.2.1.le
    have hco : ∀ j : Fin 6, 29 - graphEdgeAt G.1 j = b₀.1.1 j :=
      fun j ↦ congrArg (fun x : ZeroDiffTuple 28 ↦ x.1.1 j) hG
    have hGeq : G.1 = stableFailureGraph29 := by
      have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
      have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
      have c0 := hco 0; have c1 := hco 1; have c2 := hco 2
      have c3 := hco 3; have c4 := hco 4; have c5 := hco 5
      dsimp [graphEdgeAt, b₀] at h0 h1 h2 h3 h4 h5 c0 c1 c2 c3 c4 c5
      rw [K4EdgeGraph.ext_iff, stableFailureGraph29_A, stableFailureGraph29_B,
        stableFailureGraph29_C, stableFailureGraph29_a, stableFailureGraph29_b,
        stableFailureGraph29_c]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have h6 : CondT6 G.1 := G.2.2.2.2.2.2.2
    rw [hGeq] at h6
    exact stableFailureGraph29_properties.2.2.2.2.1 h6
  let φ := orbitMapOfEquivInj (G := Equiv.Perm (Fin 4))
    (graphToZeroDiff (d := 29) (k := 28)) (fun σ G ↦ graphToZeroDiff_smul σ G)
  have hφ_inj : Function.Injective φ :=
    orbitMapOfEquivInj_injective _ (graphToZeroDiff_injective 29 28) _
  have hφ_miss : ∀ q, φ q ≠ Quotient.mk'' b₀ := fun q hq ↦ by
    induction q using Quotient.ind with | _ G =>
    dsimp [φ, orbitMapOfEquivInj] at hq
    rcases MulAction.orbitRel_apply.mp (Quotient.exact hq) with ⟨σ, hσ⟩
    change σ • b₀ = graphToZeroDiff G at hσ
    have hinv : graphToZeroDiff (σ⁻¹ • G) = b₀ := by
      rw [graphToZeroDiff_smul, ← hσ, inv_smul_smul]
    exact hnot (σ⁻¹ • G) hinv
  have hlt := card_lt_of_inj_not_surj φ hφ_inj hφ_miss
  rwa [← tnd_def, natCard_orbit_zeroDiffTuple] at hlt

/-- Non-stabilization at `d = 29`, `n = 146`: `tnd (6 * 29 - 28) 29 ≠ stableColumnSeq 28`. -/
theorem tnd_oneFourSix_twentyNine_ne_stableColumnSeq :
    tnd (6 * 29 - 28) 29 ≠ stableColumnSeq 28 :=
  tnd_oneFourSix_twentyNine_lt_stableColumnSeq.ne

/-- Canonical open conjecture for stabilization of the bottom of each diameter column: for `d ≥ 1`
and `⌈5.035 d⌉ < 6d - k`, the number of full congruence classes `tnd (6d - k) d` equals
`stableColumnSeq k` (unconditionally proven above for `2k ≤ d`). -/
@[expose] def ConjStableColumn : Prop :=
  ∀ d k : ℕ, 1 ≤ d → Int.ceil ((5.035 : ℝ) * d) < (6 * (d : ℤ) - k) →
    tnd (6 * d - k) d = stableColumnSeq k

/-- Definitional unfolding of `ConjStableColumn`. -/
theorem conjStableColumn_def :
    ConjStableColumn =
      (∀ d k : ℕ, 1 ≤ d → Int.ceil ((5.035 : ℝ) * d) < (6 * (d : ℤ) - k) →
        tnd (6 * d - k) d = stableColumnSeq k) := rfl

end Papers.arxiv_2112_00899
