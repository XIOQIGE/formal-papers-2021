module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08905.Symmetries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Cyclic `(n, k)`-Scheme, Symmetries, and Uniqueness

This module formalizes the first part of Section 4 (`Definition 4.1` through `Remark 4.5`) of
*The Biker-Hiker Problem* (`arXiv:2104.08905`); spectral, circulant, and block-equivalence
properties (`Proposition 4.6` through `Proposition 4.9`) are developed in
`Papers.arxiv_2104_08905.CyclicSpectral`.

1. **Definition and optimality (`Definition 4.1`, `Theorem 4.2`)**: `cyclicScheme n k` and
   `cyclicMatrix n k` (row `i` cycles the `k` stages `i*k, ..., i*k + k - 1 (mod n)`), proof of
   `k`-uniformity (`isKUniform_cyclicMatrix`), optimality (`isOptimalKMatrix_cyclicMatrix` and
   `isOptimalKScheme_cyclicScheme` for `k ≤ n`), the quotient reduction
   `cyclicMatrix_div_gcd_eq` modulo `n / gcd(n, k)`, and the `(n, k) = (7, 4)` witness
   `cyclicMatrix_seven_four_witness` clarifying why the source proof appeal to `Proposition 3.10`
   (`c = 0`) does not cover second mounts directly even though `cyclicMatrix n k` is optimal.
2. **Reversal and dual symmetries (`Proposition 4.3`, `Remark 4.5`)**:
   `colRevMatrix_cyclicMatrix_eq_rowRevMatrix` (`M_c = M_r`), involutivity
   `colRevMatrix (rowRevMatrix M) = M`, transpose commutation, the binary dual identity
   `dualMatrix_cyclicMatrix_eq_rowRevMatrix`
   (`dualMatrix (cyclicMatrix n k) = rowRevMatrix (cyclicMatrix n (n - k))`), and preservation of
   `HasOneCycleRideOnCircuit` under row/column permutations, reversals, and binary duality.
3. **One-ride-per-circuit uniqueness (`Theorem 4.4`)**: `HasOneCycleRideOnCircuit` formalizing the
   single cyclic `1`-block condition modulo `n`, `cyclicBlockRow` and `cyclicBlockRow_inj`,
   `hasOneCycleRideOnCircuit_cyclicMatrix`, the counterexample `theorem4_4_counterexample_four_two`
   for `(n, k) = (4, 2)` demonstrating that `Theorem 4.4` fails up to row permutation when
   `gcd(n, k) > 1`, and the repaired uniqueness theorem
   `exists_perm_rowPermMatrix_eq_cyclicMatrix_of_coprime` under `Nat.Coprime n k`.

## Main declarations

- `cyclicScheme`, `cyclicMatrix`, `cyclicMatrix_div_gcd_eq`
- `isKUniform_cyclicMatrix`, `isOptimalKMatrix_cyclicMatrix`, `isOptimalKScheme_cyclicScheme`,
  `cyclicMatrix_seven_four_witness`
- `colRevMatrix_cyclicMatrix_eq_rowRevMatrix`, `colRevMatrix_rowRevMatrix_cyclicMatrix`,
  `rowRevMatrix_transpose_cyclicMatrix`, `dualMatrix_cyclicMatrix_eq_rowRevMatrix`,
  `isOptimalKMatrix_dualMatrix_cyclicMatrix`
- `HasOneCycleRideOnCircuit`, `cyclicBlockRow`, `cyclicBlockRow_inj`,
  `hasOneCycleRideOnCircuit_cyclicMatrix`, `hasOneCycleRideOnCircuit_rowPermMatrix`,
  `hasOneCycleRideOnCircuit_colRevMatrix`, `hasOneCycleRideOnCircuit_rowRevMatrix`,
  `hasOneCycleRideOnCircuit_dualMatrix`, `theorem4_4_counterexample_four_two`,
  `exists_perm_rowPermMatrix_eq_cyclicMatrix_of_coprime`

## Source correspondence

- `main.tex`:
  - Definition 4.1 -> `cyclicScheme`, `cyclicMatrix`
  - Theorem 4.2 -> `isKUniform_cyclicMatrix`, `isOptimalKMatrix_cyclicMatrix`,
    `isOptimalKScheme_cyclicScheme`, `cyclicMatrix_seven_four_witness`
  - Proposition 4.3 -> `colRevMatrix_cyclicMatrix_eq_rowRevMatrix`,
    `colRevMatrix_rowRevMatrix_cyclicMatrix`, `rowRevMatrix_colRevMatrix_cyclicMatrix`,
    `rowRevMatrix_transpose_cyclicMatrix`, `colRevMatrix_transpose_cyclicMatrix`,
    `colRevMatrix_rowRevMatrix_transpose_cyclicMatrix`
  - Theorem 4.4 -> `HasOneCycleRideOnCircuit`, `cyclicBlockRow`, `cyclicBlockRow_inj`,
    `hasOneCycleRideOnCircuit_cyclicMatrix`, `theorem4_4_counterexample_four_two`,
    `exists_perm_rowPermMatrix_eq_cyclicMatrix_of_coprime`
  - Remark 4.5 -> `hasOneCycleRideOnCircuit_rowPermMatrix`,
    `hasOneCycleRideOnCircuit_colRevMatrix`, `hasOneCycleRideOnCircuit_rowRevMatrix`,
    `hasOneCycleRideOnCircuit_dualMatrix`, `dualMatrix_cyclicMatrix_eq_rowRevMatrix`,
    `isOptimalKMatrix_dualMatrix_cyclicMatrix`

## Formalization notes

- Theorem 4.4 (`main.tex` lines 920–940): the source claims that for `1 ≤ k ≤ n - 1`, `M_{n,k}`
  is unique up to row permutation among `k`-uniform schemes with one bike ride per traveller on the
  `n`-circuit. When `d = gcd(n, k) > 1`, the shifts by `k (mod n)` partition the `n` posts into `d`
  disjoint cosets of size `n / d`, allowing independent cyclic schemes on distinct cosets (for
  example `(n, k) = (4, 2)` admits a `2`-uniform optimal matrix with four distinct cyclic-block
  rows `{0,1}, {1,2}, {2,3}, {3,0}`, whereas `cyclicMatrix 4 2` has two repeated row pairs). We
  formalize both the genuine counterexample (`theorem4_4_counterexample_four_two`) and the repaired
  uniqueness theorem under `Nat.Coprime n k`
  (`exists_perm_rowPermMatrix_eq_cyclicMatrix_of_coprime`).
- Proof of Theorem 4.2 (`main.tex` lines 865–869): the source proof appeals to `Proposition 3.10`
  (`c = 0`) as saying a uniform scheme will not stall before some traveller attempts to mount a
  bicycle for the third time. In fact `Proposition 3.10` (`c = 0`) guarantees non-stalling only
  prior to a traveller's third cycled stage (`partialRowSum ≤ 1`), not prior to their third mount
  (`rowRides ≤ 2`). As verified in `cyclicMatrix_seven_four_witness`, row `3` of `cyclicMatrix 7 4`
  mounts a bicycle only twice (`rowRides = 2`), yet its second mount at stage `5` is its third
  cycled stage (`partialRowSum = 2`). Optimality of `cyclicMatrix n k` holds for all `k ≤ n` via
  direct comparison of `partialRowSum` on `partSet10` and `partSet01`
  (`isOptimalKMatrix_cyclicMatrix`).
-/

@[expose] public section

namespace Papers.arxiv_2104_08905

open scoped Matrix

/-! ### Elementary modular arithmetic helpers -/

private lemma mod_eq_ite_of_lt_two_mul {x n : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma add_sub_mod_eq_iff {n a b r : ℕ} (ha : a < n) (hb : b < n) (hr : r < n) :
    (a + n - b) % n = r ↔ (b + r) % n = a := by
  rw [mod_eq_ite_of_lt_two_mul (by omega), mod_eq_ite_of_lt_two_mul (by omega)]
  split_ifs <;> omega

private lemma exists_add_lt_mod_eq_iff {n s k j : ℕ} (hs : s < n) (hk : k ≤ n) (hj : j < n) :
    (∃ a < k, (s + a) % n = j) ↔ (j + n - s) % n < k := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  constructor
  · rintro ⟨a, ha_lt, ha_eq⟩
    have ha_n : a < n := lt_of_lt_of_le ha_lt hk
    rw [(add_sub_mod_eq_iff hj hs ha_n).mpr ha_eq]
    exact ha_lt
  · intro hlt
    refine ⟨(j + n - s) % n, hlt, ?_⟩
    exact (add_sub_mod_eq_iff hj hs (Nat.mod_lt _ hn)).mp rfl

private lemma mul_coprime_fin_inj {v u : ℕ} (hcop : Nat.Coprime v u) :
    Function.Injective (fun r : Fin v ↦ (⟨(r.val * u) % v, Nat.mod_lt _ r.pos⟩ : Fin v)) := by
  intro r₁ r₂ heq
  wlog hle : r₂.val ≤ r₁.val
  · exact (this hcop heq.symm (le_of_not_ge hle)).symm
  have hmod : (r₁.val * u) % v = (r₂.val * u) % v := congrArg Fin.val heq
  have hdvd : v ∣ (r₁.val - r₂.val) * u := by
    rw [Nat.sub_mul]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right u hle)).mp hmod.symm
  have hdvd' : v ∣ r₁.val - r₂.val := hcop.dvd_of_dvd_mul_right hdvd
  have hlt : r₁.val - r₂.val < v := Nat.lt_of_le_of_lt (Nat.sub_le _ _) r₁.isLt
  have hsub0 : r₁.val - r₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
  exact Fin.ext (by omega)

private noncomputable def mulCoprimeEquiv {n k : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n k) :
    Fin n ≃ Fin n := by
  have hinj : Function.Injective (fun r : Fin n ↦ (⟨(r.val * k) % n, Nat.mod_lt _ hn⟩ : Fin n)) :=
    mul_coprime_fin_inj hcop
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

private lemma mulCoprimeEquiv_apply {n k : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n k) (r : Fin n) :
    (mulCoprimeEquiv hn hcop r).val = (r.val * k) % n := rfl

private lemma card_filter_Ico (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun l : Fin n ↦ a ≤ l.val ∧ l.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun l _ ↦ l.val) (fun l hl ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_Ico.mpr hl
  · simp only [Finset.mem_Ico] at hm
    exact ⟨⟨m, lt_of_lt_of_le hm.2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

/-! ### Definition and basic API of the cyclic `(n, k)`-matrix -/

/-- The cyclic `(n, k)`-matrix: entry `(i, j)` is `1` if `(j : ℕ)` lies in the cyclic block
`{(i * k + a) % n | 0 ≤ a < k}`, and `0` otherwise. -/
def cyclicMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if ∃ a < k, (i.val * k + a) % n = j.val then 1 else 0

/-- The cyclic `(n, k)`-scheme corresponding to `cyclicMatrix n k`. -/
def cyclicScheme (n k : ℕ) : Scheme n :=
  schemeOfMatrix (cyclicMatrix n k)

/-- Definitional unfolding of `cyclicMatrix`. -/
theorem cyclicMatrix_def (n k : ℕ) :
    cyclicMatrix n k = Matrix.of fun i j ↦
      if ∃ a < k, (i.val * k + a) % n = j.val then 1 else 0 := rfl

/-- Entrywise evaluation of `cyclicMatrix`. -/
@[simp, grind =]
theorem cyclicMatrix_apply (n k : ℕ) (i j : Fin n) :
    cyclicMatrix n k i j = if ∃ a < k, (i.val * k + a) % n = j.val then 1 else 0 := rfl

/-- Definitional unfolding of `cyclicScheme`. -/
theorem cyclicScheme_def (n k : ℕ) :
    cyclicScheme n k = schemeOfMatrix (cyclicMatrix n k) := rfl

/-- Entrywise evaluation of `cyclicScheme`. -/
@[simp, grind =]
theorem cyclicScheme_apply (n k : ℕ) (i j : Fin n) :
    cyclicScheme n k i j = decide (∃ a < k, (i.val * k + a) % n = j.val) := by
  simp only [cyclicScheme, schemeOfMatrix_apply, cyclicMatrix_apply]
  split_ifs with h <;> simp [h]

/-- Every `cyclicMatrix n k` is a binary `0`/`1` matrix. -/
theorem isBinaryMatrix_cyclicMatrix (n k : ℕ) : IsBinaryMatrix (cyclicMatrix n k) := by
  intro i j; by_cases h : ∃ a < k, (i.val * k + a) % n = j.val <;> simp [h]

/-- The incidence matrix of `cyclicScheme n k` is `cyclicMatrix n k`. -/
@[simp]
theorem incidenceMatrix_cyclicScheme (n k : ℕ) :
    incidenceMatrix (cyclicScheme n k) = cyclicMatrix n k :=
  incidenceMatrix_schemeOfMatrix (isBinaryMatrix_cyclicMatrix n k)

/-- Characterization of `1`-entries in `cyclicMatrix n k`. -/
theorem cyclicMatrix_eq_one_iff (n k : ℕ) (i j : Fin n) :
    cyclicMatrix n k i j = 1 ↔ ∃ a < k, (i.val * k + a) % n = j.val := by
  by_cases h : ∃ a < k, (i.val * k + a) % n = j.val <;> simp [h]

/-- Characterization of `0`-entries in `cyclicMatrix n k`. -/
theorem cyclicMatrix_eq_zero_iff (n k : ℕ) (i j : Fin n) :
    cyclicMatrix n k i j = 0 ↔ ¬ ∃ a < k, (i.val * k + a) % n = j.val := by
  by_cases h : ∃ a < k, (i.val * k + a) % n = j.val <;> simp [h]

/-- Difference modulo `n` characterization of `1`-entries in `cyclicMatrix n k` for `k ≤ n`. -/
theorem cyclicMatrix_eq_one_iff_mod_sub {n k : ℕ} (hk : k ≤ n) (i j : Fin n) :
    cyclicMatrix n k i j = 1 ↔ (j.val + n - (i.val * k) % n) % n < k := by
  rw [cyclicMatrix_eq_one_iff]
  have hmod_lt : (i.val * k) % n < n := Nat.mod_lt _ i.pos
  have hiff := exists_add_lt_mod_eq_iff hmod_lt hk j.isLt
  refine Iff.trans ⟨?_, ?_⟩ hiff
  · rintro ⟨a, ha_lt, ha_eq⟩
    refine ⟨a, ha_lt, ?_⟩
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · rintro ⟨a, ha_lt, ha_eq⟩
    refine ⟨a, ha_lt, ?_⟩
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at ha_eq

/-- Shifting row by `r` and column by `r * k (mod n)` preserves entries of `cyclicMatrix n k`. -/
theorem cyclicMatrix_add_shift_eq {n : ℕ} (k : ℕ) (i j r : Fin n) :
    cyclicMatrix n k (i + r) (j + ⟨(r.val * k) % n, Nat.mod_lt _ i.pos⟩) =
      cyclicMatrix n k i j := by
  have hiff : ∀ a : ℕ, ((i + r).val * k + a) % n =
      (j + ⟨(r.val * k) % n, Nat.mod_lt _ i.pos⟩).val ↔ (i.val * k + a) % n = j.val := by
    intro a
    rw [Fin.val_add, Fin.val_add]
    have hl : ((i.val + r.val) % n * k + a) % n = ((i.val * k + a) + r.val * k) % n := by
      calc ((i.val + r.val) % n * k + a) % n
          = (((i.val + r.val) % n * k) % n + a % n) % n := Nat.add_mod _ _ _
        _ = ((i.val + r.val) * k % n + a % n) % n := by
          rw [Nat.mul_mod ((i.val + r.val) % n), Nat.mod_mod, ← Nat.mul_mod]
        _ = ((i.val + r.val) * k + a) % n := (Nat.add_mod _ _ _).symm
        _ = ((i.val * k + a) + r.val * k) % n := by ring_nf
    have hr : (j.val + (r.val * k) % n) % n = (j.val + r.val * k) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hl, hr]
    change (i.val * k + a) + r.val * k ≡ j.val + r.val * k [MOD n] ↔
      (i.val * k + a) % n = j.val
    constructor
    · intro h
      have h1 := Nat.ModEq.add_right_cancel' (r.val * k) h
      change (i.val * k + a) % n = j.val % n at h1
      rwa [Nat.mod_eq_of_lt j.isLt] at h1
    · intro h
      have h1 : i.val * k + a ≡ j.val [MOD n] := by
        change (i.val * k + a) % n = j.val % n
        rwa [Nat.mod_eq_of_lt j.isLt]
      exact h1.add_right (r.val * k)
  simp only [cyclicMatrix_apply]
  congr 1; apply propext
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ hiff a

/-- Advancing the row index by `1` and the column index by `k (mod n)` preserves entries of
`cyclicMatrix n k`. -/
theorem cyclicMatrix_shift_eq {n : ℕ} [NeZero n] (k : ℕ) (i j : Fin n) :
    cyclicMatrix n k (i + 1) (j + ⟨k % n, Nat.mod_lt k i.pos⟩) = cyclicMatrix n k i j := by
  have h1 : (⟨((1 : Fin n).val * k) % n, Nat.mod_lt _ i.pos⟩ : Fin n) =
      ⟨k % n, Nat.mod_lt k i.pos⟩ := by
    ext
    change ((1 % n) * k) % n = k % n
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, one_mul]
  simpa [h1] using cyclicMatrix_add_shift_eq k i j 1

/-! ### `k`-Uniformity, quotient reduction, optimality, and second-mount witness -/

private lemma cyclicMatrix_mod_quot_eq {n k d v u : ℕ} (hd : d = Nat.gcd n k)
    (hv : v = n / d) (hu : u = k / d) (hd_pos : 0 < d) (i j : Fin n) :
    (j.val + n - (i.val * k) % n) % n < k ↔
      (j.val / d + v - (i.val * u) % v) % v < u := by
  have hd_n : d ∣ n := hd ▸ Nat.gcd_dvd_left n k
  have hd_k : d ∣ k := hd ▸ Nat.gcd_dvd_right n k
  have hn_eq : d * v = n := by rw [hv, Nat.mul_div_cancel' hd_n]
  have hk_eq : d * u = k := by rw [hu, Nat.mul_div_cancel' hd_k]
  have hv_pos : 0 < v := by
    by_contra hv0
    have : v = 0 := Nat.eq_zero_of_not_pos hv0
    rw [this, mul_zero] at hn_eq
    have := i.pos; omega
  have hmul_mod : (i.val * k) % n = d * ((i.val * u) % v) := by
    have hmul : (i.val * (d * u)) % (d * v) = d * ((i.val * u) % v) := by
      rw [← mul_assoc, mul_comm i.val d, mul_assoc, Nat.mul_mod_mul_left]
    exact (congrArg₂ (· % ·) (by rw [hk_eq]) hn_eq.symm).trans hmul
  set s := (i.val * u) % v
  have hs_lt : s < v := Nat.mod_lt _ hv_pos
  have hj_div : j.val / d < v := Nat.div_lt_of_lt_mul (by nlinarith [j.isLt])
  have hsplit : j.val + n - d * s = j.val % d + d * (j.val / d + v - s) := by
    have hjd : d * (j.val / d) + j.val % d = j.val := Nat.div_add_mod j.val d
    have hs_le : s ≤ j.val / d + v := le_trans hs_lt.le (Nat.le_add_left _ _)
    have hds_le : d * s ≤ d * (j.val / d + v) := Nat.mul_le_mul_left d hs_le
    calc j.val + n - d * s
        = j.val % d + d * (j.val / d + v) - d * s := by
          congr 1; linarith [hjd, hn_eq]
      _ = j.val % d + (d * (j.val / d + v) - d * s) := Nat.add_sub_assoc hds_le _
      _ = j.val % d + d * (j.val / d + v - s) := by rw [Nat.mul_sub_left_distrib]
  have hmod_split : (j.val % d + d * (j.val / d + v - s)) % (d * v) =
      j.val % d + d * ((j.val / d + v - s) % v) := by
    set m := j.val / d + v - s
    have hmv : v * (m / v) + m % v = m := Nat.div_add_mod m v
    have hm_split : j.val % d + d * m = d * v * (m / v) + (j.val % d + d * (m % v)) := by
      calc j.val % d + d * m = j.val % d + d * (v * (m / v) + m % v) := by rw [hmv]
        _ = d * v * (m / v) + (j.val % d + d * (m % v)) := by ring
    have hrem_lt : j.val % d + d * (m % v) < d * v := by
      have hrm : m % v < v := Nat.mod_lt _ hv_pos
      have hjd : j.val % d < d := Nat.mod_lt _ hd_pos
      nlinarith
    rw [hm_split, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hdv_lhs : (j.val % d + d * (j.val / d + v - s)) % n =
      (j.val % d + d * (j.val / d + v - s)) % (d * v) := by
    congr 1; exact hn_eq.symm
  rw [hmul_mod, hsplit, hdv_lhs, hmod_split, ← hk_eq]
  set r := (j.val / d + v - s) % v
  have hjd : j.val % d < d := Nat.mod_lt _ hd_pos
  constructor
  · intro hlt
    by_contra hge
    have h1 : u ≤ r := not_lt.mp hge
    have h2 : d * u ≤ d * r := Nat.mul_le_mul_left d h1
    exact absurd hlt (not_lt_of_ge (le_trans h2 (Nat.le_add_left _ _)))
  · intro hlt
    have h1 : r + 1 ≤ u := hlt
    have h2 : d * (r + 1) ≤ d * u := Nat.mul_le_mul_left d h1
    nlinarith

/-- Quotient reduction of `cyclicMatrix n k` (`0 < k ≤ n`) by `d = Nat.gcd n k`: entry `(i, j)`
equals entry `(i % (n / d), j / d)` of `cyclicMatrix (n / d) (k / d)`. -/
theorem cyclicMatrix_div_gcd_eq {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : k ≤ n) (i j : Fin n) :
    cyclicMatrix n k i j =
      cyclicMatrix (n / Nat.gcd n k) (k / Nat.gcd n k)
        ⟨i.val % (n / Nat.gcd n k), Nat.mod_lt _ (Nat.div_pos
          (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n k))
          (Nat.gcd_pos_of_pos_right n hk0))⟩
        ⟨j.val / Nat.gcd n k, Nat.div_lt_of_lt_mul
          ((Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)).symm ▸ j.isLt)⟩ := by
  set d := Nat.gcd n k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hk0
  set v := n / d
  set u := k / d
  have hn_eq : d * v = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk_eq : d * u = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hv_pos : 0 < v :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n k)) hd_pos
  have hu_le_v : u ≤ v := by
    have : d * u ≤ d * v := by rw [hk_eq, hn_eq]; exact hk
    exact Nat.le_of_mul_le_mul_left this hd_pos
  have hj_lt : j.val / d < v := Nat.div_lt_of_lt_mul (hn_eq.symm ▸ j.isLt)
  have hbin1 := isBinaryMatrix_cyclicMatrix n k i j
  have hbin2 := isBinaryMatrix_cyclicMatrix v u ⟨i.val % v, Nat.mod_lt _ hv_pos⟩ ⟨j.val / d, hj_lt⟩
  have hiff : cyclicMatrix n k i j = 1 ↔
      cyclicMatrix v u ⟨i.val % v, Nat.mod_lt _ hv_pos⟩ ⟨j.val / d, hj_lt⟩ = 1 := by
    rw [cyclicMatrix_eq_one_iff_mod_sub hk, cyclicMatrix_eq_one_iff_mod_sub hu_le_v,
      cyclicMatrix_mod_quot_eq rfl rfl rfl hd_pos i j]
    have hm : ((i.val % v) * u) % v = (i.val * u) % v := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    change _ ↔ (j.val / d + v - ((i.val % v) * u) % v) % v < u
    rw [hm]
  rcases hbin1 with h1 | h1 <;> rcases hbin2 with h2 | h2
  · rw [h1, h2]
  · exfalso; have := hiff.mpr h2; omega
  · exfalso; have := hiff.mp h1; omega
  · rw [h1, h2]

/-- Every `cyclicMatrix n k` with `k ≤ n` is `k`-uniform (every row and column sums to `k`). -/
theorem isKUniform_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    IsKUniform k (cyclicMatrix n k) := by
  refine ⟨isBinaryMatrix_cyclicMatrix n k, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [sum_row_eq_card_filter (isBinaryMatrix_cyclicMatrix n k) i]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ cyclicMatrix n k i j = 1).card = k := by
      calc (Finset.univ.filter fun j : Fin n ↦ cyclicMatrix n k i j = 1).card
          = (Finset.Iio k).card := by
            refine Finset.card_bij (fun (j : Fin n) _ ↦ (j.val + n - (i.val * k) % n) % n)
              (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun a ha ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                cyclicMatrix_eq_one_iff_mod_sub hk] at hj
              exact Finset.mem_Iio.mpr hj
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                cyclicMatrix_eq_one_iff_mod_sub hk] at hj₁ hj₂
              have hr1 : (j₁.val + n - (i.val * k) % n) % n < n := Nat.mod_lt _ i.pos
              have hr2 : (j₂.val + n - (i.val * k) % n) % n < n := Nat.mod_lt _ i.pos
              have heq1 := (add_sub_mod_eq_iff j₁.isLt (Nat.mod_lt _ i.pos) hr1).mp rfl
              have heq2 := (add_sub_mod_eq_iff j₂.isLt (Nat.mod_lt _ i.pos) hr2).mp rfl
              exact Fin.ext (heq1.symm.trans (by rw [heq]; exact heq2))
            · have ha_lt : a < k := Finset.mem_Iio.mp ha
              have ha_n : a < n := lt_of_lt_of_le ha_lt hk
              refine ⟨⟨(i.val * k + a) % n, Nat.mod_lt _ i.pos⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyclicMatrix_eq_one_iff]
                exact ⟨a, ha_lt, rfl⟩
              · have hmod : ((i.val * k) % n + a) % n = (i.val * k + a) % n := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                exact (add_sub_mod_eq_iff (Nat.mod_lt _ i.pos) (Nat.mod_lt _ i.pos) ha_n).mpr hmod
        _ = k := Nat.card_Iio k
    exact_mod_cast hcard
  · rw [sum_col_eq_card_filter (isBinaryMatrix_cyclicMatrix n k) j]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ cyclicMatrix n k i j = 1).card = k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · set d := Nat.gcd n k
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hk0)
        set v := n / d
        set u := k / d
        have hd_n : d ∣ n := Nat.gcd_dvd_left n k
        have hd_k : d ∣ k := Nat.gcd_dvd_right n k
        have hn_eq : d * v = n := Nat.mul_div_cancel' hd_n
        have hk_eq : d * u = k := Nat.mul_div_cancel' hd_k
        have hu_le_v : u ≤ v := by
          have : d * u ≤ d * v := by rw [hk_eq, hn_eq]; exact hk
          exact Nat.le_of_mul_le_mul_left this hd_pos
        have hv_pos : 0 < v := by
          by_contra hv0
          have : v = 0 := Nat.eq_zero_of_not_pos hv0
          rw [this, mul_zero] at hn_eq
          exact j.pos.ne' hn_eq.symm
        have hcop : Nat.Coprime v u := Nat.coprime_div_gcd_div_gcd hd_pos
        let eMul : Fin v ≃ Fin v := mulCoprimeEquiv hv_pos hcop
        have hjv : j.val / d < v := Nat.div_lt_of_lt_mul (by nlinarith [j.isLt])
        let eShift : Fin v ≃ Fin v :=
          { toFun := fun s ↦ ⟨(j.val / d + v - s.val) % v, Nat.mod_lt _ hv_pos⟩
            invFun := fun t ↦ ⟨(j.val / d + v - t.val) % v, Nat.mod_lt _ hv_pos⟩
            left_inv := fun s ↦ Fin.ext (by
              change (j.val / d + v - (j.val / d + v - s.val) % v) % v = s.val
              have h1 : j.val / d + v - s.val < 2 * v :=
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by linarith [hjv])
              rw [mod_eq_ite_of_lt_two_mul h1]
              split_ifs with hlt
              · have hs_le : s.val ≤ j.val / d + v := le_trans s.isLt.le (Nat.le_add_left _ _)
                have h2 : j.val / d + v - (j.val / d + v - s.val) = s.val :=
                  Nat.sub_sub_self hs_le
                rw [h2, Nat.mod_eq_of_lt s.isLt]
              · have h2 : j.val / d + v - (j.val / d + v - s.val - v) = s.val + v := by
                  have := s.isLt; omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt])
            right_inv := fun t ↦ Fin.ext (by
              change (j.val / d + v - (j.val / d + v - t.val) % v) % v = t.val
              have h1 : j.val / d + v - t.val < 2 * v :=
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by linarith [hjv])
              rw [mod_eq_ite_of_lt_two_mul h1]
              split_ifs with hlt
              · have ht_le : t.val ≤ j.val / d + v := le_trans t.isLt.le (Nat.le_add_left _ _)
                have h2 : j.val / d + v - (j.val / d + v - t.val) = t.val :=
                  Nat.sub_sub_self ht_le
                rw [h2, Nat.mod_eq_of_lt t.isLt]
              · have h2 : j.val / d + v - (j.val / d + v - t.val - v) = t.val + v := by
                  have := t.isLt; omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]) }
        let eSplit : Fin n ≃ Fin d × Fin v :=
          { toFun := fun i ↦
              (⟨i.val / v, Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])⟩,
               ⟨i.val % v, Nat.mod_lt _ hv_pos⟩)
            invFun := fun p ↦ ⟨p.1.val * v + p.2.val, by
              have h1 : p.1.val * v + p.2.val < d * v := by nlinarith [p.1.isLt, p.2.isLt]
              omega⟩
            left_inv := fun i ↦ Fin.ext (Nat.div_add_mod' i.val v)
            right_inv := fun ⟨q, r⟩ ↦ Prod.ext
              (Fin.ext (by
                change (q.val * v + r.val) / v = q.val
                rw [mul_comm q.val v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt r.isLt, add_zero]))
              (Fin.ext (by
                change (q.val * v + r.val) % v = r.val
                rw [mul_comm q.val v, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])) }
        let eTotal : Fin n ≃ Fin d × Fin v :=
          eSplit.trans (Equiv.prodCongr (Equiv.refl _) (eMul.trans eShift))
        have heq_card : (Finset.univ.filter fun i : Fin n ↦ cyclicMatrix n k i j = 1).card =
            ((Finset.univ : Finset (Fin d × Fin v)).filter fun p ↦ p.2.val < u).card := by
          refine Finset.card_bij (fun i _ ↦ eTotal i) (fun i hi ↦ ?_)
            (fun _ _ _ _ h ↦ eTotal.injective h) (fun p hp ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              cyclicMatrix_eq_one_iff_mod_sub hk] at hi ⊢
            rw [cyclicMatrix_mod_quot_eq rfl rfl rfl hd_pos i j] at hi
            have hm : ((i.val % v) * u) % v = (i.val * u) % v := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            simpa [eTotal, eSplit, eMul, eShift, mulCoprimeEquiv_apply, hm] using hi
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            refine ⟨eTotal.symm p, ?_, eTotal.apply_symm_apply p⟩
            rw [cyclicMatrix_eq_one_iff_mod_sub hk,
              cyclicMatrix_mod_quot_eq rfl rfl rfl hd_pos _ j]
            have hp' := eTotal.apply_symm_apply p
            have h2 := congrArg (fun x : Fin d × Fin v ↦ x.2.val) hp'
            have h2' : (j.val / d + v - (((eTotal.symm p).val % v) * u) % v) % v = p.2.val := by
              simpa [eTotal, eSplit, eMul, eShift, mulCoprimeEquiv_apply] using h2
            have hm : (((eTotal.symm p).val % v) * u) % v = ((eTotal.symm p).val * u) % v := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            rw [← hm, h2']
            exact hp
        have hprod : ((Finset.univ : Finset (Fin d × Fin v)).filter fun p ↦ p.2.val < u) =
            (Finset.univ : Finset (Fin d)) ×ˢ
              ((Finset.univ : Finset (Fin v)).filter fun t : Fin v ↦ t.val < u) := by
          ext p; simp
        rw [heq_card, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        have hfilt_u : ((Finset.univ : Finset (Fin v)).filter fun t : Fin v ↦ t.val < u).card =
            u := by
          simpa using card_filter_Ico v 0 u hu_le_v
        rw [hfilt_u, hk_eq]
    exact_mod_cast hcard

private lemma cyclicMatrix_eq_one_iff_interval {n k : ℕ} (hk : k < n) (i l : Fin n) :
    cyclicMatrix n k i l = 1 ↔
      if (i.val * k) % n + k ≤ n then
        (i.val * k) % n ≤ l.val ∧ l.val < (i.val * k) % n + k
      else l.val < (i.val * k) % n + k - n ∨ (i.val * k) % n ≤ l.val := by
  rw [cyclicMatrix_eq_one_iff_mod_sub hk.le]
  have hs : (i.val * k) % n < n := Nat.mod_lt _ i.pos
  rw [mod_eq_ite_of_lt_two_mul (by omega)]
  split_ifs <;> omega

private lemma partialRowSum_eq_card_filter {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) (i : Fin n) (j : Fin m) :
    partialRowSum M i j = (((Finset.Iic j).filter fun l : Fin m ↦ M i l = 1).card : ℤ) := by
  rw [partialRowSum_def]
  have hterm : ∀ l : Fin m, M i l = if M i l = 1 then (1 : ℤ) else 0 := by
    intro l; rcases hM i l with h | h <;> simp [h]
  calc ∑ l ∈ Finset.Iic j, M i l
      = ∑ l ∈ Finset.Iic j, (if M i l = 1 then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun l _ ↦ hterm l
    _ = (((Finset.Iic j).filter fun l : Fin m ↦ M i l = 1).card : ℤ) := by
      rw [Finset.sum_boole]

/-- For a traveller cycling stage `j` and walking stage `j + 1` in `cyclicMatrix n k` (`k ≤ n`),
their partial row sum through `j` equals `min k (j + 1)`. -/
theorem partialRowSum_cyclicMatrix_of_mem_partSet10 {n k : ℕ} (hk : k ≤ n) {j : Fin n}
    (hj : j.val + 1 < n) {i : Fin n} (hi : i ∈ partSet10 (cyclicMatrix n k) j hj) :
    partialRowSum (cyclicMatrix n k) i j = min (k : ℤ) ((j.val : ℤ) + 1) := by
  rw [mem_partSet10] at hi
  have hk_lt : k < n := by
    by_contra hge
    have hkn : k = n := le_antisymm hk (not_lt.mp hge)
    subst hkn
    have h1 : cyclicMatrix k k i ⟨j.val + 1, hj⟩ = 1 :=
      (cyclicMatrix_eq_one_iff_mod_sub le_rfl i ⟨j.val + 1, hj⟩).mpr (Nat.mod_lt _ i.pos)
    omega
  rw [partialRowSum_eq_card_filter (isBinaryMatrix_cyclicMatrix n k)]
  set s := (i.val * k) % n
  have hs : s < n := Nat.mod_lt _ i.pos
  have h1 := (cyclicMatrix_eq_one_iff_interval hk_lt i j).mp hi.1
  have h0 : ¬ cyclicMatrix n k i ⟨j.val + 1, hj⟩ = 1 := by omega
  have h0' := mt (cyclicMatrix_eq_one_iff_interval hk_lt i ⟨j.val + 1, hj⟩).mpr h0
  change (if s + k ≤ n then s ≤ j.val ∧ j.val < s + k else j.val < s + k - n ∨ s ≤ j.val) at h1
  change ¬ (if s + k ≤ n then s ≤ j.val + 1 ∧ j.val + 1 < s + k
    else j.val + 1 < s + k - n ∨ s ≤ j.val + 1) at h0'
  by_cases hwrap : s + k ≤ n
  · simp only [hwrap, ↓reduceIte] at h1 h0'
    have hsk : s + k = j.val + 1 := by omega
    have hfilt : ((Finset.Iic j).filter fun l : Fin n ↦ cyclicMatrix n k i l = 1) =
        Finset.univ.filter fun l : Fin n ↦ s ≤ l.val ∧ l.val < j.val + 1 := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_def, Finset.mem_univ, true_and,
        cyclicMatrix_eq_one_iff_interval hk_lt]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hwrap hc]
      omega
    rw [hfilt, card_filter_Ico n s (j.val + 1) hj.le]
    have hcard : ((j.val + 1 - s : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [hcard]; omega
  · simp only [hwrap, ↓reduceIte] at h1 h0'
    have hj_eq : j.val + 1 = s + k - n := by omega
    have hfilt : ((Finset.Iic j).filter fun l : Fin n ↦ cyclicMatrix n k i l = 1) =
        Finset.univ.filter fun l : Fin n ↦ 0 ≤ l.val ∧ l.val < j.val + 1 := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_def, Finset.mem_univ, true_and,
        cyclicMatrix_eq_one_iff_interval hk_lt]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hwrap]
      omega
    rw [hfilt, card_filter_Ico n 0 (j.val + 1) hj.le]
    have hlt_k : j.val + 1 < k := by omega
    omega

/-- For a traveller walking stage `j` and cycling stage `j + 1` in `cyclicMatrix n k` (`k ≤ n`),
their partial row sum through `j` equals `max 0 (j + 1 + k - n)`. -/
theorem partialRowSum_cyclicMatrix_of_mem_partSet01 {n k : ℕ} (hk : k ≤ n) {j : Fin n}
    (hj : j.val + 1 < n) {i : Fin n} (hi : i ∈ partSet01 (cyclicMatrix n k) j hj) :
    partialRowSum (cyclicMatrix n k) i j = max 0 ((j.val : ℤ) + 1 + (k : ℤ) - (n : ℤ)) := by
  rw [mem_partSet01] at hi
  have hk_lt : k < n := by
    by_contra hge
    have hkn : k = n := le_antisymm hk (not_lt.mp hge)
    subst hkn
    have h1 : cyclicMatrix k k i j = 1 :=
      (cyclicMatrix_eq_one_iff_mod_sub le_rfl i j).mpr (Nat.mod_lt _ i.pos)
    omega
  rw [partialRowSum_eq_card_filter (isBinaryMatrix_cyclicMatrix n k)]
  set s := (i.val * k) % n
  have hs : s < n := Nat.mod_lt _ i.pos
  have h0 : ¬ cyclicMatrix n k i j = 1 := by omega
  have h0' := mt (cyclicMatrix_eq_one_iff_interval hk_lt i j).mpr h0
  have h1 := (cyclicMatrix_eq_one_iff_interval hk_lt i ⟨j.val + 1, hj⟩).mp hi.2
  change ¬ (if s + k ≤ n then s ≤ j.val ∧ j.val < s + k else j.val < s + k - n ∨ s ≤ j.val) at h0'
  change (if s + k ≤ n then s ≤ j.val + 1 ∧ j.val + 1 < s + k
    else j.val + 1 < s + k - n ∨ s ≤ j.val + 1) at h1
  by_cases hwrap : s + k ≤ n
  · simp only [hwrap, ↓reduceIte] at h0' h1
    have hs_eq : s = j.val + 1 := by omega
    have hfilt : ((Finset.Iic j).filter fun l : Fin n ↦ cyclicMatrix n k i l = 1) = ∅ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_def, Finset.notMem_empty, iff_false,
        not_and, cyclicMatrix_eq_one_iff_interval hk_lt]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hwrap hc]
      omega
    rw [hfilt, Finset.card_empty]
    omega
  · simp only [hwrap, ↓reduceIte] at h0' h1
    have hs_eq : s = j.val + 1 := by omega
    have hfilt : ((Finset.Iic j).filter fun l : Fin n ↦ cyclicMatrix n k i l = 1) =
        Finset.univ.filter fun l : Fin n ↦ 0 ≤ l.val ∧ l.val < j.val + 1 + k - n := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_def, Finset.mem_univ, true_and,
        cyclicMatrix_eq_one_iff_interval hk_lt]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hwrap]
      omega
    rw [hfilt, card_filter_Ico n 0 (j.val + 1 + k - n) (by omega)]
    omega

/-- Every `cyclicMatrix n k` with `k ≤ n` is `k`-optimal. -/
theorem isOptimalKMatrix_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    IsOptimalKMatrix k (cyclicMatrix n k) := by
  have hK : IsKUniform k (cyclicMatrix n k) := isKUniform_cyclicMatrix hk
  refine (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk).mpr ⟨hK, fun j hj ↦ ?_⟩
  rw [exists_optimalAssignment_iff_forall_card_le hK.isColKUniform hj]
  intro s
  let B : ℤ := max 0 ((j.val : ℤ) + 1 + (k : ℤ) - (n : ℤ))
  let A : ℤ := min (k : ℤ) ((j.val : ℤ) + 1)
  have hBA : B ≤ A := by omega
  by_cases hsB : s ≤ B
  · have h10 : ((partSet10 (cyclicMatrix n k) j hj).filter
        fun i ↦ s ≤ partialRowSum (cyclicMatrix n k) i j) =
        partSet10 (cyclicMatrix n k) j hj := by
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hi
      rw [partialRowSum_cyclicMatrix_of_mem_partSet10 hk hj hi]
      exact hsB.trans hBA
    rw [h10, card_partSet10_eq_card_partSet01 hK.isColKUniform j hj]
    exact Finset.card_filter_le _ _
  · have h01 : ((partSet01 (cyclicMatrix n k) j hj).filter
        fun i ↦ s ≤ partialRowSum (cyclicMatrix n k) i j) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hi
      rw [partialRowSum_cyclicMatrix_of_mem_partSet01 hk hj hi]
      exact not_le.mpr (lt_of_not_ge hsB)
    rw [h01, Finset.card_empty]
    exact Nat.zero_le _

/-- Every `cyclicScheme n k` with `k ≤ n` is `k`-optimal. -/
theorem isOptimalKScheme_cyclicScheme {n k : ℕ} (hk : k ≤ n) :
    IsOptimalKScheme k (cyclicScheme n k) :=
  (isOptimalKMatrix_cyclicMatrix hk).2

/-- Concrete witness for `(n, k) = (7, 4)`: traveller `3` mounts a bicycle only twice overall
(`rowRides = 2`), yet their second mount at stage `5` is their third cycled stage
(`partialRowSum = 2`), while `cyclicMatrix 7 4` remains `4`-optimal. -/
theorem cyclicMatrix_seven_four_witness :
    rowRides (cyclicMatrix 7 4) 3 = 2 ∧
    (3 : Fin 7) ∈ partSet01 (cyclicMatrix 7 4) 4 (by decide) ∧
    partialRowSum (cyclicMatrix 7 4) 3 4 = 2 ∧
    IsOptimalKMatrix 4 (cyclicMatrix 7 4) :=
  ⟨by decide, by decide, by decide, isOptimalKMatrix_cyclicMatrix (by omega)⟩

/-! ### Reversal and binary dual symmetries -/

private lemma nat_mod_eq_fin_val_iff_dvd {n a : ℕ} (b : Fin n) :
    a % n = b.val ↔ (n : ℤ) ∣ (a : ℤ) - (b.val : ℤ) := by
  rw [← Int.natCast_inj, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.sub_emod]
  have hb : (b.val : ℤ) % (n : ℤ) = b.val :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast b.isLt)
  rw [hb]
  have ha0 : 0 ≤ (a : ℤ) % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast b.pos.ne')
  have han : (a : ℤ) % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast b.pos)
  constructor
  · intro h; rw [h, sub_self, Int.zero_emod]
  · intro h
    rcases Int.dvd_of_emod_eq_zero h with ⟨t, ht⟩
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast b.pos
    have h0 : t = 0 := by
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · have : (n : ℤ) * t ≤ -(n : ℤ) := by nlinarith
        omega
      · rfl
      · have : (n : ℤ) ≤ (n : ℤ) * t := by nlinarith
        omega
    rw [h0, mul_zero] at ht
    omega

/-- For every `cyclicMatrix n k`, column reversal (`M_c`) equals row reversal (`M_r`). -/
theorem colRevMatrix_cyclicMatrix_eq_rowRevMatrix (n k : ℕ) :
    colRevMatrix (cyclicMatrix n k) = rowRevMatrix (cyclicMatrix n k) := by
  ext i j
  simp only [colRevMatrix_apply, rowRevMatrix_apply, cyclicMatrix_apply]
  have hid : ∀ a < k,
      ((i.rev.val * k + a : ℕ) : ℤ) - (j.val : ℤ) +
        (((i.val * k + (k - 1 - a) : ℕ) : ℤ) - (j.rev.val : ℤ)) =
      (n : ℤ) * ((k : ℤ) - 1) := by
    intro a ha
    rw [Fin.val_rev, Fin.val_rev]
    have hi_le : i.val + 1 ≤ n := i.isLt
    have hj_le : j.val + 1 ≤ n := j.isLt
    have hk1 : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
    have ha1 : a ≤ k - 1 := Nat.le_sub_one_of_lt ha
    zify [hi_le, hj_le, hk1, ha1]
    ring
  have hiff : (∃ a < k, (i.rev.val * k + a) % n = j.val) ↔
      ∃ b < k, (i.val * k + b) % n = j.rev.val := by
    constructor
    · rintro ⟨a, ha, ha_eq⟩
      refine ⟨k - 1 - a, by omega, ?_⟩
      rw [nat_mod_eq_fin_val_iff_dvd] at ha_eq ⊢
      have heq := hid a ha
      have hdvd : (n : ℤ) ∣ (n : ℤ) * ((k : ℤ) - 1) -
          (((i.rev.val * k + a : ℕ) : ℤ) - (j.val : ℤ)) :=
        dvd_sub (dvd_mul_right _ _) ha_eq
      rwa [show (n : ℤ) * ((k : ℤ) - 1) - (((i.rev.val * k + a : ℕ) : ℤ) - (j.val : ℤ)) =
        (((i.val * k + (k - 1 - a) : ℕ) : ℤ) - (j.rev.val : ℤ)) by linarith] at hdvd
    · rintro ⟨b, hb, hb_eq⟩
      refine ⟨k - 1 - b, by omega, ?_⟩
      rw [nat_mod_eq_fin_val_iff_dvd] at hb_eq ⊢
      have heq := hid (k - 1 - b) (by omega)
      rw [show k - 1 - (k - 1 - b) = b by omega] at heq
      have hdvd : (n : ℤ) ∣ (n : ℤ) * ((k : ℤ) - 1) -
          (((i.val * k + b : ℕ) : ℤ) - (j.rev.val : ℤ)) :=
        dvd_sub (dvd_mul_right _ _) hb_eq
      rwa [show (n : ℤ) * ((k : ℤ) - 1) - (((i.val * k + b : ℕ) : ℤ) - (j.rev.val : ℤ)) =
        (((i.rev.val * k + (k - 1 - b) : ℕ) : ℤ) - (j.val : ℤ)) by linarith] at hdvd
  congr 1; apply propext; exact hiff

/-- Reversing rows then columns of `cyclicMatrix n k` recovers `cyclicMatrix n k`. -/
theorem colRevMatrix_rowRevMatrix_cyclicMatrix (n k : ℕ) :
    colRevMatrix (rowRevMatrix (cyclicMatrix n k)) = cyclicMatrix n k := by
  rw [← colRevMatrix_cyclicMatrix_eq_rowRevMatrix, colRevMatrix_colRevMatrix]

/-- Reversing columns then rows of `cyclicMatrix n k` recovers `cyclicMatrix n k`. -/
theorem rowRevMatrix_colRevMatrix_cyclicMatrix (n k : ℕ) :
    rowRevMatrix (colRevMatrix (cyclicMatrix n k)) = cyclicMatrix n k := by
  rw [colRevMatrix_cyclicMatrix_eq_rowRevMatrix, rowRevMatrix_rowRevMatrix]

/-- Row reversal commutes with transposition on `cyclicMatrix n k`. -/
theorem rowRevMatrix_transpose_cyclicMatrix (n k : ℕ) :
    rowRevMatrix (cyclicMatrix n k)ᵀ = (rowRevMatrix (cyclicMatrix n k))ᵀ := by
  rw [← colRevMatrix_transpose, colRevMatrix_cyclicMatrix_eq_rowRevMatrix]

/-- Column reversal commutes with transposition on `cyclicMatrix n k`. -/
theorem colRevMatrix_transpose_cyclicMatrix (n k : ℕ) :
    colRevMatrix (cyclicMatrix n k)ᵀ = (colRevMatrix (cyclicMatrix n k))ᵀ := by
  rw [← rowRevMatrix_transpose, colRevMatrix_cyclicMatrix_eq_rowRevMatrix]

/-- Reversing rows then columns of `(cyclicMatrix n k)ᵀ` recovers `(cyclicMatrix n k)ᵀ`. -/
theorem colRevMatrix_rowRevMatrix_transpose_cyclicMatrix (n k : ℕ) :
    colRevMatrix (rowRevMatrix (cyclicMatrix n k)ᵀ) = (cyclicMatrix n k)ᵀ := by
  rw [rowRevMatrix_transpose_cyclicMatrix, ← rowRevMatrix_transpose, rowRevMatrix_rowRevMatrix]

/-- On `cyclicMatrix n k`, row reversal coincides with the row permutation `Fin.revPerm`. -/
theorem rowRevMatrix_cyclicMatrix_eq_rowPermMatrix (n k : ℕ) :
    rowRevMatrix (cyclicMatrix n k) = rowPermMatrix Fin.revPerm (cyclicMatrix n k) := by
  rw [← colRevMatrix_cyclicMatrix_eq_rowRevMatrix]; ext i j; rfl

/-- The binary dual of `cyclicMatrix n k` (`k ≤ n`) equals the row reversal of
`cyclicMatrix n (n - k)`. -/
theorem dualMatrix_cyclicMatrix_eq_rowRevMatrix {n k : ℕ} (hk : k ≤ n) :
    dualMatrix (cyclicMatrix n k) = rowRevMatrix (cyclicMatrix n (n - k)) := by
  have hbin1 : IsBinaryMatrix (dualMatrix (cyclicMatrix n k)) :=
    (isBinaryMatrix_cyclicMatrix n k).dualMatrix
  have hbin2 : IsBinaryMatrix (rowRevMatrix (cyclicMatrix n (n - k))) :=
    (isBinaryMatrix_cyclicMatrix n (n - k)).rowRevMatrix
  ext i j
  have hiff : dualMatrix (cyclicMatrix n k) i j = 1 ↔
      rowRevMatrix (cyclicMatrix n (n - k)) i j = 1 := by
    rw [dualMatrix_apply, rowRevMatrix_apply,
      show (1 - cyclicMatrix n k i j = 1 ↔ cyclicMatrix n k i j = 0) by omega,
      (isBinaryMatrix_cyclicMatrix n k).eq_zero_iff_ne_one, ne_eq,
      cyclicMatrix_eq_one_iff_mod_sub hk i j,
      cyclicMatrix_eq_one_iff_mod_sub (Nat.sub_le n k) i j.rev]
    have hn : 0 < n := i.pos
    set r₁ := (j.val + n - (i.val * k) % n) % n
    set r₂ := (j.rev.val + n - (i.val * (n - k)) % n) % n
    have hr₁ : r₁ < n := Nat.mod_lt _ hn
    have hr₂ : r₂ < n := Nat.mod_lt _ hn
    have hdvd1 : (n : ℤ) ∣ ((i.val * k + r₁ : ℕ) : ℤ) - (j.val : ℤ) := by
      rw [← nat_mod_eq_fin_val_iff_dvd j]
      have h1 : ((i.val * k) % n + r₁) % n = j.val :=
        (add_sub_mod_eq_iff j.isLt (Nat.mod_lt _ hn) hr₁).mp rfl
      rwa [Nat.add_mod ((i.val * k) % n) r₁ n, Nat.mod_mod (i.val * k) n, ← Nat.add_mod] at h1
    have hdvd2 : (n : ℤ) ∣ ((i.val * (n - k) + r₂ : ℕ) : ℤ) - (j.rev.val : ℤ) := by
      rw [← nat_mod_eq_fin_val_iff_dvd j.rev]
      have h2 : ((i.val * (n - k)) % n + r₂) % n = j.rev.val :=
        (add_sub_mod_eq_iff j.rev.isLt (Nat.mod_lt _ hn) hr₂).mp rfl
      rwa [Nat.add_mod ((i.val * (n - k)) % n) r₂ n,
        Nat.mod_mod (i.val * (n - k)) n, ← Nat.add_mod] at h2
    have hsum_dvd : (n : ℤ) ∣ ((r₁ + r₂ : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) := by
      have hadd := dvd_add hdvd1 hdvd2
      have hid : (((i.val * k + r₁ : ℕ) : ℤ) - j.val) +
          (((i.val * (n - k) + r₂ : ℕ) : ℤ) - j.rev.val) =
          (n : ℤ) * (i.val : ℤ) + (((r₁ + r₂ : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
        rw [Fin.val_rev]
        zify [hk, hn, show j.val + 1 ≤ n from j.isLt]
        ring
      rw [hid] at hadd
      exact (dvd_add_right (dvd_mul_right _ _)).mp hadd
    rcases hsum_dvd with ⟨t, ht⟩
    have h0 : t = 0 := by
      have ht' : (r₁ : ℤ) + r₂ - ((n : ℤ) - 1) = (n : ℤ) * t := by
        zify [hn] at ht; exact ht
      have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · have : (n : ℤ) * t ≤ -(n : ℤ) := by nlinarith
        omega
      · rfl
      · have : (n : ℤ) ≤ (n : ℤ) * t := by nlinarith
        omega
    rw [h0, mul_zero] at ht
    have hsum : r₁ + r₂ = n - 1 := by zify [hn] at ht; omega
    omega
  rcases hbin1 i j with h1 | h1 <;> rcases hbin2 i j with h2 | h2
  · rw [h1, h2]
  · exfalso; have := hiff.mpr h2; omega
  · exfalso; have := hiff.mp h1; omega
  · rw [h1, h2]

/-- The binary dual of `cyclicMatrix n k` (`k ≤ n`) is `(n - k)`-optimal. -/
theorem isOptimalKMatrix_dualMatrix_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    IsOptimalKMatrix (n - k) (dualMatrix (cyclicMatrix n k)) := by
  rw [dualMatrix_cyclicMatrix_eq_rowRevMatrix hk, rowRevMatrix_cyclicMatrix_eq_rowPermMatrix]
  exact isOptimalKMatrix_rowPermMatrix Fin.revPerm
    (isOptimalKMatrix_cyclicMatrix (Nat.sub_le n k))

/-! ### One-ride-per-circuit uniqueness, counterexample, and coprime repair -/

/-- A matrix `M` has one bicycle ride per traveller on the `n`-circuit if every row consists of
`k` cyclically contiguous `1`-entries starting at some post `s : Fin n`. -/
def HasOneCycleRideOnCircuit {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i : Fin n, ∃ s : Fin n, ∀ j : Fin n,
    M i j = if ∃ a < k, (s.val + a) % n = j.val then 1 else 0

/-- Definitional unfolding of `HasOneCycleRideOnCircuit`. -/
theorem hasOneCycleRideOnCircuit_def {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    HasOneCycleRideOnCircuit k M ↔
      ∀ i : Fin n, ∃ s : Fin n, ∀ j : Fin n,
        M i j = if ∃ a < k, (s.val + a) % n = j.val then 1 else 0 :=
  Iff.rfl

/-- Row vector of length `n` consisting of a single cyclically contiguous `1`-block of length `k`
starting at post `s : Fin n`. -/
def cyclicBlockRow {n : ℕ} (k : ℕ) (s j : Fin n) : ℤ :=
  if ∃ a < k, (s.val + a) % n = j.val then 1 else 0

/-- Definitional unfolding of `cyclicBlockRow`. -/
theorem cyclicBlockRow_def {n : ℕ} (k : ℕ) (s j : Fin n) :
    cyclicBlockRow k s j = if ∃ a < k, (s.val + a) % n = j.val then 1 else 0 := rfl

/-- Every `cyclicMatrix n k` satisfies `HasOneCycleRideOnCircuit k`. -/
theorem hasOneCycleRideOnCircuit_cyclicMatrix (n k : ℕ) :
    HasOneCycleRideOnCircuit k (cyclicMatrix n k) := by
  intro i
  refine ⟨⟨(i.val * k) % n, Nat.mod_lt _ i.pos⟩, fun j ↦ ?_⟩
  rw [cyclicMatrix_apply]
  congr 1; apply propext
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  change (i.val * k + a) % n = j.val ↔ ((i.val * k) % n + a) % n = j.val
  rw [Nat.add_mod ((i.val * k) % n), Nat.mod_mod, ← Nat.add_mod]

/-- Any row permutation preserves `HasOneCycleRideOnCircuit k`. -/
theorem hasOneCycleRideOnCircuit_rowPermMatrix {n k : ℕ} (π : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : HasOneCycleRideOnCircuit k M) :
    HasOneCycleRideOnCircuit k (rowPermMatrix π M) := by
  intro i
  obtain ⟨s, hs⟩ := hM (π i)
  exact ⟨s, fun j ↦ (rowPermMatrix_apply π M i j).trans (hs j)⟩

/-- Column reversal (`colRevMatrix`) preserves `HasOneCycleRideOnCircuit k`. -/
theorem hasOneCycleRideOnCircuit_colRevMatrix {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : HasOneCycleRideOnCircuit k M) :
    HasOneCycleRideOnCircuit k (colRevMatrix M) := by
  intro i
  obtain ⟨s, hs⟩ := hM i.rev
  exact ⟨s, fun j ↦ (colRevMatrix_apply M i j).trans (hs j)⟩

/-- Row reversal (`rowRevMatrix`) preserves `HasOneCycleRideOnCircuit k`. -/
theorem hasOneCycleRideOnCircuit_rowRevMatrix {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : HasOneCycleRideOnCircuit k M) :
    HasOneCycleRideOnCircuit k (rowRevMatrix M) := by
  intro i
  obtain ⟨s, hs⟩ := hM i
  let m := k - 1
  let u : Fin n := ⟨(s.val + m) % n, Nat.mod_lt _ i.pos⟩
  have hdvd_u : (n : ℤ) ∣ ((s.val + m : ℕ) : ℤ) - (u.val : ℤ) :=
    (nat_mod_eq_fin_val_iff_dvd u).mp rfl
  refine ⟨u.rev, fun j ↦ ?_⟩
  rw [rowRevMatrix_apply, hs j.rev]
  have hid : ∀ a < k,
      (((s.val + a : ℕ) : ℤ) - (j.rev.val : ℤ)) +
        (((u.rev.val + (m - a) : ℕ) : ℤ) - (j.val : ℤ)) =
      ((s.val + m : ℕ) : ℤ) - (u.val : ℤ) := by
    intro a ha
    rw [Fin.val_rev, Fin.val_rev]
    have hj_le : j.val + 1 ≤ n := j.isLt
    have hu_le : u.val + 1 ≤ n := u.isLt
    have ha_le : a ≤ m := by omega
    zify [hj_le, hu_le, ha_le]
    ring
  have hiff : (∃ a < k, (s.val + a) % n = j.rev.val) ↔
      ∃ b < k, (u.rev.val + b) % n = j.val := by
    constructor
    · rintro ⟨a, ha, ha_eq⟩
      refine ⟨m - a, by omega, ?_⟩
      rw [nat_mod_eq_fin_val_iff_dvd] at ha_eq ⊢
      have hdvd := dvd_sub hdvd_u ha_eq
      rwa [show ((s.val + m : ℕ) : ℤ) - (u.val : ℤ) -
        (((s.val + a : ℕ) : ℤ) - (j.rev.val : ℤ)) =
        (((u.rev.val + (m - a) : ℕ) : ℤ) - (j.val : ℤ)) by linarith [hid a ha]] at hdvd
    · rintro ⟨b, hb, hb_eq⟩
      refine ⟨m - b, by omega, ?_⟩
      rw [nat_mod_eq_fin_val_iff_dvd] at hb_eq ⊢
      have heq := hid (m - b) (by omega)
      rw [show m - (m - b) = b by omega] at heq
      have hdvd := dvd_sub hdvd_u hb_eq
      rwa [show ((s.val + m : ℕ) : ℤ) - (u.val : ℤ) -
        (((u.rev.val + b : ℕ) : ℤ) - (j.val : ℤ)) =
        (((s.val + (m - b) : ℕ) : ℤ) - (j.rev.val : ℤ)) by linarith] at hdvd
  congr 1; apply propext; exact hiff

/-- Binary complementation (`dualMatrix`) maps `HasOneCycleRideOnCircuit k` (`k ≤ n`) to
`HasOneCycleRideOnCircuit (n - k)`. -/
theorem hasOneCycleRideOnCircuit_dualMatrix {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : HasOneCycleRideOnCircuit k M) :
    HasOneCycleRideOnCircuit (n - k) (dualMatrix M) := by
  intro i
  obtain ⟨s, hs⟩ := hM i
  let s' : Fin n := ⟨(s.val + k) % n, Nat.mod_lt _ i.pos⟩
  refine ⟨s', fun j ↦ ?_⟩
  rw [dualMatrix_apply, hs j]
  set r := (j.val + n - s.val) % n
  have hr : r < n := Nat.mod_lt _ i.pos
  have hr_eq : (s.val + r) % n = j.val := (add_sub_mod_eq_iff j.isLt s.isLt hr).mp rfl
  have hiff : (¬ ∃ a < k, (s.val + a) % n = j.val) ↔
      ∃ b < n - k, (s'.val + b) % n = j.val := by
    rw [exists_add_lt_mod_eq_iff s.isLt hk j.isLt, not_lt]
    constructor
    · intro hkr
      refine ⟨r - k, by omega, ?_⟩
      dsimp only [s']
      rw [Nat.add_mod ((s.val + k) % n), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
        show k + (r - k) = r by omega]
      exact hr_eq
    · rintro ⟨b, hb, hb_eq⟩
      dsimp only [s'] at hb_eq
      rw [Nat.add_mod ((s.val + k) % n), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc] at hb_eq
      have hkb : k + b < n := by omega
      have hreq : r = k + b := (add_sub_mod_eq_iff j.isLt s.isLt hkb).mpr hb_eq
      omega
  by_cases hp : ∃ a < k, (s.val + a) % n = j.val
  · have hq : ¬ ∃ b < n - k, (s'.val + b) % n = j.val := fun h ↦ hiff.mpr h hp
    simp only [hp, hq, ↓reduceIte]; rfl
  · have hq : ∃ b < n - k, (s'.val + b) % n = j.val := hiff.mp hp
    simp only [hp, hq, ↓reduceIte]; rfl

/-- Counterexample for `(n, k) = (4, 2)`: there exists a `2`-uniform optimal `4 × 4` matrix with
one cyclic bike ride per traveller on the `4`-circuit that is not a row permutation of
`cyclicMatrix 4 2`. -/
theorem theorem4_4_counterexample_four_two :
    ∃ M : Matrix (Fin 4) (Fin 4) ℤ,
      IsKUniform 2 M ∧ IsOptimalKMatrix 2 M ∧ HasOneCycleRideOnCircuit 2 M ∧
        ∀ π : Equiv.Perm (Fin 4), rowPermMatrix π (cyclicMatrix 4 2) ≠ M := by
  classical
  let M : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i j ↦ if (i.val + 0) % 4 = j.val ∨ (i.val + 1) % 4 = j.val then 1 else 0
  have hM_def : ∀ i j : Fin 4,
      M i j = if ∃ a < 2, (i.val + a) % 4 = j.val then 1 else 0 := by
    intro i j
    have hiff : ((i.val + 0) % 4 = j.val ∨ (i.val + 1) % 4 = j.val) ↔
        ∃ a < 2, (i.val + a) % 4 = j.val := by
      constructor
      · rintro (h | h) <;> [exact ⟨0, by omega, h⟩; exact ⟨1, by omega, h⟩]
      · rintro ⟨a, ha, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h0 | rfl
        · have : a = 0 := by omega
          subst this; exact Or.inl h
        · exact Or.inr h
    dsimp only [M]
    rw [Matrix.of_apply]
    by_cases h1 : (i.val + 0) % 4 = j.val ∨ (i.val + 1) % 4 = j.val
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
  have hK : IsKUniform 2 M := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩ <;>
      [fin_cases i <;> fin_cases j <;> decide; fin_cases i <;> decide; fin_cases j <;> decide]
  have hopt : IsOptimalKMatrix 2 M := isKUniform_optimal_of_n_le_five (by omega) (by omega) hK
  have hone : HasOneCycleRideOnCircuit 2 M := by
    intro i; refine ⟨i, fun j ↦ ?_⟩
    rw [hM_def i j]; congr 1
  refine ⟨M, hK, hopt, hone, fun π heq ↦ ?_⟩
  have hcol : ∀ r : Fin 4, cyclicMatrix 4 2 r 0 = cyclicMatrix 4 2 r 1 := by
    intro r; fin_cases r <;> decide
  have h10 : rowPermMatrix π (cyclicMatrix 4 2) 1 0 = M 1 0 :=
    congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ ↦ A 1 0) heq
  have h11 : rowPermMatrix π (cyclicMatrix 4 2) 1 1 = M 1 1 :=
    congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ ↦ A 1 1) heq
  have hM01 : M 1 0 = 0 ∧ M 1 1 = 1 := by decide
  have heq_perm : rowPermMatrix π (cyclicMatrix 4 2) 1 0 =
      rowPermMatrix π (cyclicMatrix 4 2) 1 1 := hcol (π 1)
  omega

/-- Distinct starting posts `s₁ ≠ s₂` yield distinct cyclic block rows whenever `1 ≤ k < n`. -/
theorem cyclicBlockRow_inj {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    Function.Injective (cyclicBlockRow (n := n) k) := by
  classical
  intro s₁ s₂ h
  have hn : 0 < n := s₂.pos
  have : NeZero n := ⟨hn.ne'⟩
  have hprev_succ : ((s₂ - 1 : Fin n).val + 1) % n = s₂.val := by
    have h1n : 1 < n := lt_of_le_of_lt hk1 hkn
    have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt h1n
    have heq : (s₂ - 1) + 1 = s₂ := sub_add_cancel s₂ 1
    have hv := congrArg Fin.val heq
    rwa [Fin.val_add, h1] at hv
  have hdvd_prev : (n : ℤ) ∣ (((s₂ - 1 : Fin n).val : ℤ) + 1 - s₂.val) :=
    (nat_mod_eq_fin_val_iff_dvd s₂).mp hprev_succ
  have hs₂_self : cyclicBlockRow k s₂ s₂ = 1 := by
    rw [cyclicBlockRow_def, ite_eq_left ⟨0, hk1, Nat.mod_eq_of_lt s₂.isLt⟩]
  have hs₁_at_s₂ : cyclicBlockRow k s₁ s₂ = 1 := by rwa [h]
  have hs₂_prev : cyclicBlockRow k s₂ (s₂ - 1) = 0 := by
    simp only [cyclicBlockRow, ite_eq_right_iff]
    rintro ⟨a, ha_lt, ha_eq⟩
    have hd1 := (nat_mod_eq_fin_val_iff_dvd (s₂ - 1)).mp ha_eq
    have hd2 := dvd_add hd1 hdvd_prev
    have hid : (((s₂.val + a : ℕ) : ℤ) - (s₂ - 1 : Fin n).val) +
        (((s₂ - 1 : Fin n).val : ℤ) + 1 - s₂.val) = ((a + 1 : ℕ) : ℤ) := by omega
    rw [hid] at hd2
    rcases hd2 with ⟨t, ht⟩
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
    have h0 : t = 0 := by
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · have : (n : ℤ) * t ≤ -(n : ℤ) := by nlinarith
        omega
      · rfl
      · have : (n : ℤ) ≤ (n : ℤ) * t := by nlinarith
        omega
    rw [h0, mul_zero] at ht
    omega
  have hs₁_prev : cyclicBlockRow k s₁ (s₂ - 1) = 0 := by rwa [h]
  simp only [cyclicBlockRow, ite_eq_left_iff, not_exists, not_and] at hs₁_at_s₂
  by_contra hne
  obtain ⟨a, ha_lt, ha_eq⟩ : ∃ a < k, (s₁.val + a) % n = s₂.val := by
    by_contra hno
    exact absurd (hs₁_at_s₂ fun a ha heq ↦ hno ⟨a, ha, heq⟩) (by decide)
  have ha_ne : a ≠ 0 := by
    intro ha0; subst ha0
    rw [add_zero, Nat.mod_eq_of_lt s₁.isLt] at ha_eq
    exact hne (Fin.ext ha_eq)
  have ha_prev : (s₁.val + (a - 1)) % n = (s₂ - 1).val := by
    rw [nat_mod_eq_fin_val_iff_dvd]
    have hd1 := (nat_mod_eq_fin_val_iff_dvd s₂).mp ha_eq
    have hd2 := dvd_sub hd1 hdvd_prev
    have hid : (((s₁.val + a : ℕ) : ℤ) - s₂.val) -
        ((((s₂ - 1 : Fin n).val : ℤ) + 1 - s₂.val)) =
        (((s₁.val + (a - 1) : ℕ) : ℤ) - (s₂ - 1 : Fin n).val) := by
      zify [Nat.pos_of_ne_zero ha_ne]; ring
    rwa [hid] at hd2
  have hprev1 : cyclicBlockRow k s₁ (s₂ - 1) = 1 := by
    rw [cyclicBlockRow_def, ite_eq_left ⟨a - 1, by omega, ha_prev⟩]
  omega

/-- Repaired uniqueness theorem: when `1 ≤ k < n` and `Nat.Coprime n k`, any `k`-uniform
matrix with one bicycle ride per traveller on the `n`-circuit is a row permutation of
`cyclicMatrix n k`. -/
theorem exists_perm_rowPermMatrix_eq_cyclicMatrix_of_coprime {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) (hcop : Nat.Coprime n k) {M : Matrix (Fin n) (Fin n) ℤ}
    (hK : IsKUniform k M) (hone : HasOneCycleRideOnCircuit k M) :
    ∃ π : Equiv.Perm (Fin n), rowPermMatrix π (cyclicMatrix n k) = M := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  let startOf : Fin n → Fin n := fun i ↦ Classical.choose (hone i)
  have hstart : ∀ i j, M i j = cyclicBlockRow (m + 1) (startOf i) j :=
    fun i j ↦ Classical.choose_spec (hone i) j
  let cnt : Fin n → ℕ := fun s ↦ (Finset.univ.filter fun i : Fin n ↦ startOf i = s).card
  let off : Fin (m + 1) → Fin n := fun a ↦ ⟨a.val, lt_trans a.isLt hkn⟩
  have hoff_inj : Function.Injective off := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hcol_sum : ∀ j : Fin n, ∑ a : Fin (m + 1), cnt (j - off a) = m + 1 := by
    intro j
    have hkcard := hK.isColKUniform.card_filter_eq j
    have hfilt_eq : (Finset.univ.filter fun i : Fin n ↦ M i j = 1) =
        Finset.univ.filter fun i : Fin n ↦ ∃ a : Fin (m + 1), startOf i = j - off a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstart i j, cyclicBlockRow]
      constructor
      · intro h1
        have hex : ∃ a < m + 1, ((startOf i).val + a) % n = j.val := by
          by_contra hno
          have h0 :
              (if ∃ a < m + 1, ((startOf i).val + a) % n = j.val then (1 : ℤ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hno
          omega
        obtain ⟨a, ha_lt, ha_eq⟩ := hex
        refine ⟨⟨a, ha_lt⟩, Fin.ext ?_⟩
        have ha_n : a < n := lt_trans ha_lt hkn
        have hsub : (j - off ⟨a, ha_lt⟩ : Fin n).val = (j.val + n - a) % n := by
          rw [Fin.val_sub]
          change (n - a + j.val) % n = (j.val + n - a) % n
          rw [show n - a + j.val = j.val + n - a by omega]
        rw [hsub]
        exact ((add_sub_mod_eq_iff j.isLt ha_n (startOf i).isLt).mpr (by rwa [add_comm])).symm
      · rintro ⟨a, ha_eq⟩
        have ha_n : a.val < n := lt_trans a.isLt hkn
        have hsub : (j - off a : Fin n).val = (j.val + n - a.val) % n := by
          rw [Fin.val_sub]
          change (n - a.val + j.val) % n = (j.val + n - a.val) % n
          rw [show n - a.val + j.val = j.val + n - a.val by omega]
        have hmod : ((startOf i).val + a.val) % n = j.val := by
          have hv := congrArg Fin.val ha_eq
          rw [hsub] at hv
          have := (add_sub_mod_eq_iff j.isLt ha_n (startOf i).isLt).mp hv.symm
          rwa [add_comm] at this
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨a.val, a.isLt, hmod⟩ h
    have hunion : (Finset.univ.filter fun i : Fin n ↦ ∃ a : Fin (m + 1), startOf i = j - off a) =
        (Finset.univ : Finset (Fin (m + 1))).biUnion fun a ↦
          Finset.univ.filter fun i : Fin n ↦ startOf i = j - off a := by
      ext i; simp [Finset.mem_biUnion]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (m + 1)))
        fun a ↦ Finset.univ.filter fun i : Fin n ↦ startOf i = j - off a := by
      intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have heq : off a = off b := by
        have hsub := congrArg (j - ·) (hi₁.symm.trans hi₂)
        rwa [sub_sub_cancel, sub_sub_cancel] at hsub
      exact hab (hoff_inj heq)
    have hcard_union : ((Finset.univ : Finset (Fin (m + 1))).biUnion
        fun a ↦ Finset.univ.filter fun i : Fin n ↦ startOf i = j - off a).card =
        ∑ a : Fin (m + 1), cnt (j - off a) :=
      Finset.card_biUnion fun a _ b _ hab ↦ hdisj (Finset.mem_coe.mpr (Finset.mem_univ a))
        (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
    rw [← hcard_union, ← hunion, ← hfilt_eq, hkcard]
  have hcnt_shift : ∀ s : Fin n, cnt (s + ⟨m + 1, hkn⟩) = cnt s := by
    intro s
    let j : Fin n := s + ⟨m, by omega⟩
    have h1n : 1 < n := lt_of_le_of_lt (Nat.succ_pos m) hkn
    have hj1 : j + 1 = s + ⟨m + 1, hkn⟩ := by
      ext
      have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt h1n
      simp only [j, Fin.val_add, h1]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hj_sub : j - off (Fin.last m) = s := by
      have hlast : off (Fin.last m) = ⟨m, by omega⟩ := rfl
      simp [j, hlast]
    have hs1 := hcol_sum (j + 1)
    have hs0 := hcol_sum j
    rw [Fin.sum_univ_succ] at hs1
    rw [Fin.sum_univ_castSucc] at hs0
    have hoff0 : j + 1 - off 0 = j + 1 := by
      have : off 0 = 0 := rfl
      rw [this, sub_zero]
    have hoff_succ : ∀ a : Fin m, j + 1 - off a.succ = j - off a.castSucc := by
      intro a
      have ha1 : off a.succ = off a.castSucc + 1 := by
        ext
        have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt h1n
        simp only [off, Fin.val_succ, Fin.val_castSucc, Fin.val_add, h1]
        exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ a.isLt) hkn)).symm
      rw [ha1]
      abel_nf
    have hsum_eq : ∑ a : Fin m, cnt (j + 1 - off a.succ) =
        ∑ a : Fin m, cnt (j - off a.castSucc) :=
      Finset.sum_congr rfl fun a _ ↦ congrArg cnt (hoff_succ a)
    rw [hoff0, hj1] at hs1
    have hs1' : cnt (s + ⟨m + 1, hkn⟩) + ∑ a : Fin m, cnt (j + 1 - off a.succ) = m + 1 := by
      simpa [hj1] using hs1
    rw [hsum_eq] at hs1'
    rw [hj_sub] at hs0
    omega
  have hcnt_iter : ∀ r : ℕ, cnt ⟨(r * (m + 1)) % n, Nat.mod_lt _ hn⟩ = cnt ⟨0, hn⟩ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have heq : (⟨((r + 1) * (m + 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(r * (m + 1)) % n, Nat.mod_lt _ hn⟩ + ⟨m + 1, hkn⟩ := by
        ext
        rw [Fin.val_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_mul, one_mul]
      rw [heq, hcnt_shift, ih]
  have hcnt_const : ∀ s : Fin n, cnt s = cnt ⟨0, hn⟩ := by
    intro s
    let e := mulCoprimeEquiv hn hcop
    obtain ⟨r, hr⟩ := e.surjective s
    have hval : (r.val * (m + 1)) % n = s.val := congrArg Fin.val hr
    have hs' : s = ⟨(r.val * (m + 1)) % n, Nat.mod_lt _ hn⟩ := Fin.ext hval.symm
    rw [hs', hcnt_iter r.val]
  have hsum_cnt : ∑ s : Fin n, cnt s = n := by
    have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    have hpart := Finset.card_eq_sum_card_fiberwise (f := startOf) (s := Finset.univ)
      (t := Finset.univ) (fun i _ ↦ Finset.mem_univ _)
    have hsum : (Finset.univ : Finset (Fin n)).card = ∑ s : Fin n, cnt s := by
      simpa [cnt] using hpart
    exact hsum.symm.trans hcard_univ
  have hcnt_one : ∀ s : Fin n, cnt s = 1 := by
    intro s
    have hmul : n * cnt ⟨0, hn⟩ = n := by
      calc n * cnt ⟨0, hn⟩ = ∑ _s : Fin n, cnt ⟨0, hn⟩ := by simp
        _ = ∑ s : Fin n, cnt s := Finset.sum_congr rfl fun t _ ↦ (hcnt_const t).symm
        _ = n := hsum_cnt
    have h0 : cnt ⟨0, hn⟩ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : cnt ⟨0, hn⟩ = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      · have : n * 2 ≤ n * cnt ⟨0, hn⟩ := Nat.mul_le_mul_left n hgt
        omega
    rw [hcnt_const s, h0]
  have hstart_surj : Function.Surjective startOf := by
    intro s
    have hpos : 0 < (Finset.univ.filter fun i : Fin n ↦ startOf i = s).card := by
      rw [show (Finset.univ.filter fun i : Fin n ↦ startOf i = s).card = cnt s from rfl,
        hcnt_one s]
      exact Nat.one_pos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hstart_bij : Function.Bijective startOf :=
    (Fintype.bijective_iff_surjective_and_card startOf).mpr ⟨hstart_surj, rfl⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective startOf hstart_bij
  let τ : Equiv.Perm (Fin n) := mulCoprimeEquiv hn hcop
  refine ⟨σ.trans τ.symm, ?_⟩
  ext i j
  rw [rowPermMatrix_apply, cyclicMatrix_apply]
  have hτ : ((τ.symm (σ i)).val * (m + 1)) % n = (startOf i).val := by
    have heq := congrArg Fin.val (τ.apply_symm_apply (σ i))
    change ((τ.symm (σ i)).val * (m + 1)) % n = (σ i).val at heq
    exact heq
  rw [hstart i j, cyclicBlockRow]
  congr 1; apply propext
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  change ((τ.symm (σ i)).val * (m + 1) + a) % n = j.val ↔ ((startOf i).val + a) % n = j.val
  rw [Nat.add_mod ((τ.symm (σ i)).val * (m + 1)), hτ, Nat.add_mod (startOf i).val a n,
    Nat.mod_eq_of_lt (startOf i).isLt]

end Papers.arxiv_2104_08905
