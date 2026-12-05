module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2104_08905.CyclicScheme

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Row/Column Block Structure, Circulant Form, and Determinant of Cyclic Schemes

This module formalizes the second part of Section 4 (`Proposition 4.6` through `Proposition 4.9`)
of *The Biker-Hiker Problem* (`arXiv:2104.08905`), connecting `cyclicMatrix n k` from
`Papers.arxiv_2104_08905.CyclicScheme` to Mathlib's `Matrix.circulant` and `Matrix.vandermonde`:

1. **Row and column block structure (`Proposition 4.6`)**: row equality modulo `n / gcd(n, k)`
   (`cyclicMatrix_row_eq_iff`), column quotient equality (`cyclicMatrix_col_eq_iff`), and the
   contiguous column-block interval characterization (`cyclicMatrix_col_eq_iff_mem_block`).
2. **Circulant form and transpose symmetry (`Remark 4.8`)**: the row-circulant `(0, 1)` matrix
   `circulantC n k` with first row `(1, ..., 1, 0, ..., 0)`, proof of `k`-uniformity and
   `k`-optimality (`isKUniform_circulantC`, `isOptimalKMatrix_circulantC`), row-permutation
   equivalence with `cyclicMatrix n k` when `Nat.Coprime n k`
   (`circulantC_eq_rowPermMatrix_cyclicMatrix`), transpose column rotation
   (`circulantC_transpose_eq_rotate`, `circulantC_transpose_row_add_eq`), and `k`-optimality of
   `(circulantC n k)ᵀ` (`isOptimalKMatrix_circulantC_transpose`).
3. **Determinant formulas (`Proposition 4.7`)**: singularity when `1 < gcd(n, k)`
   (`det_cyclicMatrix_eq_zero_of_not_coprime`), exact determinant `(circulantC n k).det = k` via
   Vandermonde roots-of-unity factorization (`det_circulantC_eq_of_coprime`), and
   `|(cyclicMatrix n k).det| = k` when `Nat.Coprime n k` (`abs_det_cyclicMatrix_eq_of_coprime`).
4. **Cyclic column equivalence (`Proposition 4.9`)**: every two columns of `cyclicMatrix n k`
   (`k ≤ n`) are cyclic row-shifts of one another (`cols_cyclicallyEquivalent_cyclicMatrix`).

## Main declarations

- `cyclicMatrix_row_eq_iff`, `cyclicMatrix_col_eq_iff`, `cyclicMatrix_col_eq_iff_mem_block`
- `det_cyclicMatrix_eq_zero_of_not_coprime`, `det_circulantC_eq_of_coprime`,
  `abs_det_cyclicMatrix_eq_of_coprime`
- `circulantC`, `circulantC_def`, `circulantC_apply`, `isBinaryMatrix_circulantC`,
  `circulantC_eq_one_iff`, `isKUniform_circulantC`, `circulantC_eq_rowPermMatrix_cyclicMatrix`,
  `isOptimalKMatrix_circulantC`, `circulantC_transpose_eq_rotate`,
  `circulantC_transpose_row_add_eq`, `isOptimalKMatrix_circulantC_transpose`
- `cols_cyclicallyEquivalent_cyclicMatrix`

## Source correspondence

- `main.tex`:
  - Proposition 4.6 -> `cyclicMatrix_row_eq_iff`, `cyclicMatrix_col_eq_iff`,
    `cyclicMatrix_col_eq_iff_mem_block`
  - Proposition 4.7 -> `det_cyclicMatrix_eq_zero_of_not_coprime`, `det_circulantC_eq_of_coprime`,
    `abs_det_cyclicMatrix_eq_of_coprime`
  - Remark 4.8 -> `circulantC`, `circulantC_eq_rowPermMatrix_cyclicMatrix`,
    `isOptimalKMatrix_circulantC`, `circulantC_transpose_eq_rotate`,
    `circulantC_transpose_row_add_eq`, `isOptimalKMatrix_circulantC_transpose`
  - Proposition 4.9 -> `cols_cyclicallyEquivalent_cyclicMatrix`
-/

@[expose] public section

namespace Papers.arxiv_2104_08905

open scoped Matrix

/-! ### Private modular helpers -/

private lemma mod_eq_ite_of_lt_two_mul {x n : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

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

private lemma mulCoprimeEquiv_zero {n k : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n k) :
    mulCoprimeEquiv hn hcop ⟨0, hn⟩ = ⟨0, hn⟩ := by
  ext; simp [mulCoprimeEquiv_apply]

private lemma nat_mul_modEq_iff_div_gcd {n k a b : ℕ} (hk : 0 < k) :
    a * k ≡ b * k [MOD n] ↔ a ≡ b [MOD n / Nat.gcd n k] := by
  set d := Nat.gcd n k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hk
  set v := n / d
  set u := k / d
  have hn_eq : d * v = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk_eq : d * u = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hcop : Nat.Coprime v u := Nat.coprime_div_gcd_div_gcd hd_pos
  have hle : ∀ x y : ℕ, y ≤ x → (x * k ≡ y * k [MOD n] ↔ x ≡ y [MOD v]) := by
    intro x y hyx
    have hdvd1 : x * k ≡ y * k [MOD n] ↔ n ∣ (x - y) * k := by
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.mul_le_mul_right k hyx), Nat.sub_mul]
    have hdvd2 : x ≡ y [MOD v] ↔ v ∣ x - y := by
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hyx]
    rw [hdvd1, hdvd2, ← hn_eq, ← hk_eq, ← mul_assoc, mul_comm (x - y) d,
      mul_assoc d (x - y) u, Nat.mul_dvd_mul_iff_left hd_pos]
    exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h u⟩
  rcases le_total b a with hba | hab
  · exact hle a b hba
  · simpa [Nat.ModEq.comm] using hle b a hab

/-! ### Row equivalence and non-coprime singularity -/

/-- Two rows `i` and `i'` of `cyclicMatrix n k` (`k ≤ n`) are identical if and only if
`i ≡ i' [MOD n / gcd(n, k)]`. -/
theorem cyclicMatrix_row_eq_iff {n k : ℕ} [NeZero n] (hk : k ≤ n) (i i' : Fin n) :
    cyclicMatrix n k i = cyclicMatrix n k i' ↔ i.val ≡ i'.val [MOD n / Nat.gcd n k] := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hd : Nat.gcd n 0 = n := Nat.gcd_zero_right n
    rw [hd, Nat.div_self (NeZero.pos n), Nat.ModEq, Nat.mod_one, Nat.mod_one]
    have h0 : ∀ r : Fin n, cyclicMatrix n 0 r = 0 := fun r ↦ by ext j; simp
    simp [h0]
  · rcases eq_or_lt_of_le hk with rfl | hk_lt
    · have hd : Nat.gcd k k = k := Nat.gcd_self k
      rw [hd, Nat.div_self (NeZero.pos k), Nat.ModEq, Nat.mod_one, Nat.mod_one]
      have hall : ∀ r j : Fin k, cyclicMatrix k k r j = 1 := fun r j ↦
        (cyclicMatrix_eq_one_iff_mod_sub le_rfl r j).mpr (Nat.mod_lt _ r.pos)
      have heq : cyclicMatrix k k i = cyclicMatrix k k i' := by
        ext j; rw [hall i j, hall i' j]
      simp [heq]
    · have hblock : ∀ r : Fin n,
          cyclicMatrix n k r = cyclicBlockRow k ⟨(r.val * k) % n, Nat.mod_lt _ i.pos⟩ := by
        intro r; ext j; rw [cyclicMatrix_apply, cyclicBlockRow_def]
        congr 1; apply propext
        refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
        change (r.val * k + a) % n = j.val ↔ ((r.val * k) % n + a) % n = j.val
        rw [Nat.add_mod ((r.val * k) % n), Nat.mod_mod, ← Nat.add_mod]
      rw [hblock i, hblock i', (cyclicBlockRow_inj (Nat.pos_of_ne_zero hk0) hk_lt).eq_iff,
        Fin.ext_iff]
      exact nat_mul_modEq_iff_div_gcd (Nat.pos_of_ne_zero hk0)

/-- When `1 < gcd(n, k)` and `k ≤ n`, `cyclicMatrix n k` has repeated rows and hence determinant
`0`. -/
theorem det_cyclicMatrix_eq_zero_of_not_coprime {n k : ℕ} (hk : k ≤ n) (hd : 1 < Nat.gcd n k) :
    (cyclicMatrix n k).det = 0 := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp at hd
  have : NeZero n := ⟨hn_pos.ne'⟩
  set d := Nat.gcd n k
  have hd_dvd : d ∣ n := Nat.gcd_dvd_left n k
  have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd) (by omega)
  have hnd_lt : n / d < n := Nat.div_lt_self hn_pos hd
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let i₁ : Fin n := ⟨n / d, hnd_lt⟩
  have hne : i₀ ≠ i₁ := fun h ↦ hnd_pos.ne' (congrArg Fin.val h).symm
  have hrow : cyclicMatrix n k i₀ = cyclicMatrix n k i₁ := by
    rw [cyclicMatrix_row_eq_iff hk]
    change 0 ≡ n / d [MOD n / d]
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_self]
  exact Matrix.det_zero_of_row_eq hne hrow

/-! ### Circulant matrix `C`, optimality, and determinant -/

/-- The `n × n` row-circulant `(0, 1)` matrix with first row `(1, ..., 1, 0, ..., 0)` (`k` ones
followed by `n - k` zeros), realized as the transpose of `Matrix.circulant`. -/
def circulantC (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (Matrix.circulant fun j : Fin n ↦ if j.val < k then 1 else 0)ᵀ

/-- Definitional unfolding of `circulantC`. -/
theorem circulantC_def (n k : ℕ) :
    circulantC n k = (Matrix.circulant fun j : Fin n ↦ if j.val < k then 1 else 0)ᵀ := rfl

/-- Entrywise evaluation of `circulantC`. -/
@[simp, grind =]
theorem circulantC_apply (n k : ℕ) (i j : Fin n) :
    circulantC n k i j = if (j - i).val < k then 1 else 0 := rfl

/-- Every `circulantC n k` is a binary matrix. -/
theorem isBinaryMatrix_circulantC (n k : ℕ) : IsBinaryMatrix (circulantC n k) := by
  intro i j; by_cases h : (j - i).val < k <;> simp [h]

/-- Characterization of `1`-entries in `circulantC n k`. -/
theorem circulantC_eq_one_iff (n k : ℕ) (i j : Fin n) :
    circulantC n k i j = 1 ↔ (j - i).val < k := by
  by_cases h : (j - i).val < k <;> simp [h]

/-- Every `circulantC n k` with `k ≤ n` is `k`-uniform. -/
theorem isKUniform_circulantC {n k : ℕ} (hk : k ≤ n) :
    IsKUniform k (circulantC n k) := by
  refine ⟨isBinaryMatrix_circulantC n k, fun i ↦ ?_, fun j ↦ ?_⟩
  · have : NeZero n := ⟨i.pos.ne'⟩
    rw [sum_row_eq_card_filter (isBinaryMatrix_circulantC n k) i]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ circulantC n k i j = 1).card = k := by
      calc (Finset.univ.filter fun j : Fin n ↦ circulantC n k i j = 1).card
          = (Finset.Iio k).card := by
            refine Finset.card_bij (fun (j : Fin n) _ ↦ (j - i).val) (fun j hj ↦ ?_)
              (fun j₁ _ j₂ _ h ↦ ?_) (fun x hx ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                circulantC_eq_one_iff] at hj
              exact Finset.mem_Iio.mpr hj
            · have hsub : j₁ - i = j₂ - i := Fin.ext h
              have := congrArg (· + i) hsub
              rwa [sub_add_cancel, sub_add_cancel] at this
            · have hx_lt : x < k := Finset.mem_Iio.mp hx
              let x' : Fin n := ⟨x, lt_of_lt_of_le hx_lt hk⟩
              refine ⟨x' + i, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  circulantC_eq_one_iff, add_sub_cancel_right]
                exact hx_lt
              · rw [add_sub_cancel_right]
        _ = k := Nat.card_Iio k
    exact_mod_cast hcard
  · have : NeZero n := ⟨j.pos.ne'⟩
    rw [sum_col_eq_card_filter (isBinaryMatrix_circulantC n k) j]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ circulantC n k i j = 1).card = k := by
      calc (Finset.univ.filter fun i : Fin n ↦ circulantC n k i j = 1).card
          = (Finset.Iio k).card := by
            refine Finset.card_bij (fun (i : Fin n) _ ↦ (j - i).val) (fun i hi ↦ ?_)
              (fun i₁ _ i₂ _ h ↦ ?_) (fun x hx ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                circulantC_eq_one_iff] at hi
              exact Finset.mem_Iio.mpr hi
            · have hsub : j - i₁ = j - i₂ := Fin.ext h
              have := congrArg (j - ·) hsub
              rwa [sub_sub_cancel, sub_sub_cancel] at this
            · have hx_lt : x < k := Finset.mem_Iio.mp hx
              let x' : Fin n := ⟨x, lt_of_lt_of_le hx_lt hk⟩
              refine ⟨j - x', ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  circulantC_eq_one_iff, sub_sub_cancel]
                exact hx_lt
              · rw [sub_sub_cancel]
        _ = k := Nat.card_Iio k
    exact_mod_cast hcard

/-- When `Nat.Coprime n k` and `k ≤ n`, `circulantC n k` is a row permutation of
`cyclicMatrix n k`. -/
theorem circulantC_eq_rowPermMatrix_cyclicMatrix {n k : ℕ} (hcop : Nat.Coprime n k) (hk : k ≤ n) :
    ∃ π : Equiv.Perm (Fin n), rowPermMatrix π (cyclicMatrix n k) = circulantC n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨1, by ext i; exact Fin.elim0 i⟩
  · let τ : Equiv.Perm (Fin n) := mulCoprimeEquiv hn_pos hcop
    refine ⟨τ.symm, ?_⟩
    have hbin1 : IsBinaryMatrix (rowPermMatrix τ.symm (cyclicMatrix n k)) :=
      (isBinaryMatrix_cyclicMatrix n k).rowPermMatrix τ.symm
    have hbin2 : IsBinaryMatrix (circulantC n k) := isBinaryMatrix_circulantC n k
    ext i j
    have hτ : ((τ.symm i).val * k) % n = i.val := congrArg Fin.val (τ.apply_symm_apply i)
    have hsub : (j - i : Fin n).val = (j.val + n - i.val) % n := by
      rw [Fin.val_sub]
      rw [show n - i.val + j.val = j.val + n - i.val by omega]
    have hiff : rowPermMatrix τ.symm (cyclicMatrix n k) i j = 1 ↔ circulantC n k i j = 1 := by
      rw [rowPermMatrix_apply, cyclicMatrix_eq_one_iff_mod_sub hk, hτ, circulantC_eq_one_iff, hsub]
    rcases hbin1 i j with h1 | h1 <;> rcases hbin2 i j with h2 | h2
    · rw [h1, h2]
    · exfalso; have := hiff.mpr h2; omega
    · exfalso; have := hiff.mp h1; omega
    · rw [h1, h2]

/-- When `Nat.Coprime n k` and `k ≤ n`, `circulantC n k` is `k`-optimal. -/
theorem isOptimalKMatrix_circulantC {n k : ℕ} (hcop : Nat.Coprime n k) (hk : k ≤ n) :
    IsOptimalKMatrix k (circulantC n k) := by
  obtain ⟨π, hπ⟩ := circulantC_eq_rowPermMatrix_cyclicMatrix hcop hk
  rw [← hπ]
  exact isOptimalKMatrix_rowPermMatrix π (isOptimalKMatrix_cyclicMatrix hk)

/-- The transpose `(circulantC n k)ᵀ` (`k ≤ n`, `[NeZero n]`) equals `circulantC n k` with columns
cyclically shifted forward by `k - 1` places. -/
theorem circulantC_transpose_eq_rotate {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    (circulantC n k)ᵀ =
      Matrix.of fun i j ↦
        circulantC n k i (j + ⟨k - 1, by have := NeZero.pos n; omega⟩) := by
  have hn : 0 < n := NeZero.pos n
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, circulantC_apply]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · set c : Fin n := ⟨k - 1, by omega⟩
    set x : Fin n := j + c - i
    set y : Fin n := i - j
    have hsum : x + y = c := by simp only [x, y]; abel
    have hval : (x.val + y.val) % n = k - 1 := by
      simpa [Fin.val_add, c, Nat.mod_eq_of_lt (by omega : k - 1 < n)] using congrArg Fin.val hsum
    rw [mod_eq_ite_of_lt_two_mul (by omega)] at hval
    have hiff : y.val < k ↔ x.val < k := by split_ifs at hval <;> omega
    by_cases h : y.val < k
    · have h' := hiff.mp h; simp [h, h']
    · have h' := mt hiff.mpr h; simp [h, h']

/-- Row `i + k - 1` of `(circulantC n k)ᵀ` equals row `i` of `circulantC n k` (`k ≤ n`,
`[NeZero n]`). -/
theorem circulantC_transpose_row_add_eq {n k : ℕ} [NeZero n] (hk : k ≤ n) (i j : Fin n) :
    (circulantC n k)ᵀ (i + ⟨k - 1, by have := NeZero.pos n; omega⟩) j =
      circulantC n k i j := by
  have hn : 0 < n := NeZero.pos n
  rw [circulantC_transpose_eq_rotate hk, Matrix.of_apply, circulantC_apply, circulantC_apply]
  have heq : j + ⟨k - 1, by omega⟩ - (i + ⟨k - 1, by omega⟩) = j - i := by abel
  rw [heq]

/-- When `Nat.Coprime n k` and `k ≤ n` (`[NeZero n]`), `(circulantC n k)ᵀ` is `k`-optimal. -/
theorem isOptimalKMatrix_circulantC_transpose {n k : ℕ} [NeZero n] (hcop : Nat.Coprime n k)
    (hk : k ≤ n) : IsOptimalKMatrix k (circulantC n k)ᵀ := by
  let c : Fin n := ⟨k - 1, by have := NeZero.pos n; omega⟩
  have hrow : (circulantC n k)ᵀ = rowPermMatrix (Equiv.subRight c) (circulantC n k) := by
    ext i j
    rw [rowPermMatrix_apply, Equiv.subRight_apply]
    have heq := circulantC_transpose_row_add_eq hk (i - c) j
    simpa [c] using heq
  rw [hrow]
  exact isOptimalKMatrix_rowPermMatrix (Equiv.subRight c) (isOptimalKMatrix_circulantC hcop hk)

private theorem det_transpose_circulant_eq_prod {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {ε : K} (hε : IsPrimitiveRoot ε n) (v : Fin n → K) :
    ((Matrix.circulant v)ᵀ).det =
      ∏ r : Fin n, ∑ m : Fin n, v m * (ε ^ (r : ℕ)) ^ (m : ℕ) := by
  let ω : Fin n → K := fun r ↦ ε ^ (r : ℕ)
  have hε_ne : ε ≠ 0 := hε.ne_zero (NeZero.ne n)
  have hω_inj : Function.Injective ω := by
    intro r₁ r₂ heq
    have hlt_imp : ∀ a b : Fin n, a.val < b.val → ω a ≠ ω b := by
      intro a b hlt hab
      have hpow : ε ^ a.val * 1 = ε ^ a.val * ε ^ (b.val - a.val) := by
        rw [mul_one, ← pow_add, show a.val + (b.val - a.val) = b.val by omega]
        exact hab
      have h1 : ε ^ (b.val - a.val) = 1 := (mul_left_cancel₀ (pow_ne_zero _ hε_ne) hpow).symm
      exact hε.pow_ne_one_of_pos_of_lt (by omega) (by omega) h1
    rcases lt_trichotomy r₁.val r₂.val with hlt | hval | hgt
    · exact absurd heq (hlt_imp r₁ r₂ hlt)
    · exact Fin.ext hval
    · exact absurd heq.symm (hlt_imp r₂ r₁ hgt)
  let V : Matrix (Fin n) (Fin n) K := Matrix.vandermonde ω
  have hV_det : (Vᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hω_inj
  let d : Fin n → K := fun r ↦ ∑ m : Fin n, v m * (ω r) ^ (m : ℕ)
  have hmul : (Matrix.circulant v)ᵀ * Vᵀ = Vᵀ * Matrix.diagonal d := by
    ext i r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.circulant_apply,
      Matrix.vandermonde_apply, V, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hω_pow_n : (ω r) ^ n = 1 := by
      dsimp only [ω]; rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
    have hsum : ∑ l : Fin n, v (l - i) * (ω r) ^ (l : ℕ) =
        ∑ m : Fin n, v m * ((ω r) ^ (m : ℕ) * (ω r) ^ (i : ℕ)) := by
      refine (Fintype.sum_equiv (Equiv.addRight i)
        (fun m ↦ v m * ((ω r) ^ (m : ℕ) * (ω r) ^ (i : ℕ)))
        (fun l ↦ v (l - i) * (ω r) ^ (l : ℕ)) fun m ↦ ?_).symm
      change v m * ((ω r) ^ (m : ℕ) * (ω r) ^ (i : ℕ)) =
        v (m + i - i) * (ω r) ^ ((m + i : Fin n) : ℕ)
      rw [add_sub_cancel_right]
      congr 1
      rw [← pow_add]
      conv_lhs => rw [← Nat.div_add_mod (m.val + i.val) n]
      rw [pow_add, pow_mul, hω_pow_n, one_pow, one_mul, Fin.val_add]
    rw [hsum]
    calc ∑ m : Fin n, v m * ((ω r) ^ (m : ℕ) * (ω r) ^ (i : ℕ))
        = ∑ m : Fin n, (v m * (ω r) ^ (m : ℕ)) * (ω r) ^ (i : ℕ) :=
          Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm
      _ = d r * (ω r) ^ (i : ℕ) := (Finset.sum_mul Finset.univ _ _).symm
      _ = (ω r) ^ (i : ℕ) * d r := mul_comm _ _
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (Vᵀ).det] at hdet
  exact mul_right_cancel₀ hV_det hdet

/-- When `Nat.Coprime n k` and `k ≤ n` (`[NeZero n]`), `det(circulantC n k) = k`. -/
theorem det_circulantC_eq_of_coprime {n k : ℕ} [NeZero n] (hcop : Nat.Coprime n k)
    (hk : k ≤ n) : (circulantC n k).det = (k : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hn1 : n = 1 := by simpa using hcop
    subst hn1
    have hzero : circulantC 1 0 = 0 := by ext i j; fin_cases i; fin_cases j; simp
    rw [hzero, Matrix.det_zero]
    rfl
  · let L := AlgebraicClosure ℚ
    have hneQ : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
    obtain ⟨ε, hε⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L n
    have hcharL : CharZero L := inferInstance
    let a : Fin n → ℤ := fun j ↦ if j.val < k then 1 else 0
    let v : Fin n → L := fun j ↦ algebraMap ℤ L (a j)
    have hmap : (algebraMap ℤ L).mapMatrix (circulantC n k) = (Matrix.circulant v)ᵀ := by
      ext i j; simp [circulantC_apply, v, a]
    have hdet_eq : algebraMap ℤ L (circulantC n k).det =
        ∏ j : Fin n, ∑ l : Fin n, v l * (ε ^ (j : ℕ)) ^ (l : ℕ) := by
      rw [RingHom.map_det, hmap]
      exact det_transpose_circulant_eq_prod hε v
    have haeval_eq : ∀ x : L,
        ∑ l : Fin n, v l * x ^ (l : ℕ) = ∑ l ∈ Finset.range k, x ^ l := by
      intro x
      have hterm : ∀ j : Fin n, v j * x ^ (j : ℕ) =
          if j.val < k then x ^ (j : ℕ) else 0 := by
        intro j; simp only [v, a]; split_ifs <;> simp
      simp_rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · have hm_lt : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hm_lt hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
    let s : Finset (Fin n) := Finset.univ.erase (0 : Fin n)
    let P : Fin n → L := fun j ↦ ∑ l : Fin n, v l * (ε ^ (j : ℕ)) ^ (l : ℕ)
    have hP0 : P 0 = (k : L) := by
      rw [show P 0 = ∑ l ∈ Finset.range k, (ε ^ ((0 : Fin n) : ℕ)) ^ l from haeval_eq _]
      simp
    have hprod_ne : ∏ j ∈ s, (ε ^ (j : ℕ) - 1) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hj_pos : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      exact sub_ne_zero.mpr (hε.pow_ne_one_of_pos_of_lt hj_pos j.isLt)
    have hprod_mul : (∏ j ∈ s, (ε ^ (j : ℕ) - 1)) * (∏ j ∈ s, P j) =
        ∏ j ∈ s, (ε ^ (j : ℕ) - 1) := by
      rw [← Finset.prod_mul_distrib]
      have hfac : ∀ j ∈ s, (ε ^ (j : ℕ) - 1) * P j = ε ^ ((j : ℕ) * k) - 1 := by
        intro j _
        rw [show P j = ∑ l ∈ Finset.range k, (ε ^ (j : ℕ)) ^ l from haeval_eq _,
          mul_comm, geom_sum_mul, pow_mul]
      rw [Finset.prod_congr rfl hfac]
      let σ := mulCoprimeEquiv (NeZero.pos n) hcop
      have hσ0 : σ 0 = 0 := mulCoprimeEquiv_zero (NeZero.pos n) hcop
      refine Finset.prod_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ?_) (fun j _ ↦ ?_)
      · refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 ?_, Finset.mem_univ _⟩
        exact σ.injective (h.trans hσ0.symm)
      · refine ⟨σ.symm j, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 ?_,
          Finset.mem_univ _⟩, σ.apply_symm_apply j⟩
        calc j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
          _ = σ 0 := by rw [h]
          _ = 0 := hσ0
      · have hmod : ε ^ ((j : ℕ) * k) = ε ^ (σ j : ℕ) := by
          rw [mulCoprimeEquiv_apply]
          conv_lhs => rw [← Nat.div_add_mod ((j : ℕ) * k) n]
          rw [pow_add, pow_mul, hε.pow_eq_one, one_pow, one_mul]
        rw [hmod]
    have hprod_one : ∏ j ∈ s, P j = 1 :=
      mul_left_cancel₀ hprod_ne (hprod_mul.trans (mul_one _).symm)
    have hdetL : ((circulantC n k).det : L) = ((k : ℤ) : L) := by
      simpa [Int.cast_id] using hdet_eq.trans (by
        rw [← Finset.mul_prod_erase Finset.univ P (Finset.mem_univ (0 : Fin n))]
        change P 0 * ∏ j ∈ s, P j = algebraMap ℤ L (k : ℤ)
        rw [hP0, hprod_one, mul_one]; simp)
    exact Int.cast_injective hdetL

/-- When `Nat.Coprime n k` and `k ≤ n` (`[NeZero n]`), `|det(cyclicMatrix n k)| = k`. -/
theorem abs_det_cyclicMatrix_eq_of_coprime {n k : ℕ} [NeZero n] (hcop : Nat.Coprime n k)
    (hk : k ≤ n) : |(cyclicMatrix n k).det| = (k : ℤ) := by
  obtain ⟨π, hπ⟩ := circulantC_eq_rowPermMatrix_cyclicMatrix hcop hk
  have hsub : rowPermMatrix π (cyclicMatrix n k) = (cyclicMatrix n k).submatrix π id := rfl
  have habs : |(rowPermMatrix π (cyclicMatrix n k)).det| = |(cyclicMatrix n k).det| := by
    rw [hsub]
    exact Matrix.abs_det_submatrix_equiv_equiv π (Equiv.refl _) (cyclicMatrix n k)
  rw [← habs, hπ, det_circulantC_eq_of_coprime hcop hk]
  exact abs_of_nonneg (Int.natCast_nonneg k)

/-! ### Column block equality and cyclic column equivalence -/

/-- Two columns `j` and `j'` of `cyclicMatrix n k` (`k ≤ n`) are identical if and only if
`j / gcd(n, k) = j' / gcd(n, k)`. -/
theorem cyclicMatrix_col_eq_iff {n k : ℕ} [NeZero n] (hk : k ≤ n) (j j' : Fin n) :
    (fun i ↦ cyclicMatrix n k i j) = (fun i ↦ cyclicMatrix n k i j') ↔
      j.val / Nat.gcd n k = j'.val / Nat.gcd n k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hd : Nat.gcd n 0 = n := Nat.gcd_zero_right n
    rw [hd, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt j'.isLt]
    simp
  · set d := Nat.gcd n k
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hk0)
    set v := n / d
    set u := k / d
    have hd_n : d ∣ n := Nat.gcd_dvd_left n k
    have hd_k : d ∣ k := Nat.gcd_dvd_right n k
    have hn_eq : d * v = n := Nat.mul_div_cancel' hd_n
    have hk_eq : d * u = k := Nat.mul_div_cancel' hd_k
    have hv_pos : 0 < v := by
      by_contra hv0
      have : v = 0 := Nat.eq_zero_of_not_pos hv0
      rw [this, mul_zero] at hn_eq
      exact NeZero.ne n hn_eq.symm
    have : NeZero v := ⟨hv_pos.ne'⟩
    have hu_pos : 0 < u := by
      by_contra hu0
      have : u = 0 := Nat.eq_zero_of_not_pos hu0
      rw [this, mul_zero] at hk_eq
      exact hk0 hk_eq.symm
    have hu_le_v : u ≤ v := by
      have : d * u ≤ d * v := by rw [hk_eq, hn_eq]; exact hk
      exact Nat.le_of_mul_le_mul_left this hd_pos
    have hcop : Nat.Coprime v u := Nat.coprime_div_gcd_div_gcd hd_pos
    have hc_lt : ∀ c : Fin n, c.val / d < v := fun c ↦
      Nat.div_lt_of_lt_mul (by nlinarith [c.isLt])
    have hquot_entry : ∀ (i c : Fin n),
        cyclicMatrix n k i c =
          cyclicMatrix v u ⟨i.val % v, Nat.mod_lt _ hv_pos⟩ ⟨c.val / d, hc_lt c⟩ :=
      fun i c ↦ cyclicMatrix_div_gcd_eq (Nat.pos_of_ne_zero hk0) hk i c
    constructor
    · intro hcol
      let q₁ : Fin v := ⟨j.val / d, hc_lt j⟩
      let q₂ : Fin v := ⟨j'.val / d, hc_lt j'⟩
      by_contra hne
      have hq_ne : q₁ ≠ q₂ := fun h ↦ hne (congrArg Fin.val h)
      have hq_col : ∀ r : Fin v, cyclicMatrix v u r q₁ = cyclicMatrix v u r q₂ := by
        intro r
        have hr_lt : r.val < n := lt_of_lt_of_le r.isLt (Nat.div_le_self n d)
        let i : Fin n := ⟨r.val, hr_lt⟩
        have hiv : (⟨i.val % v, Nat.mod_lt _ hv_pos⟩ : Fin v) = r :=
          Fin.ext (Nat.mod_eq_of_lt r.isLt)
        have hi_eq := congrFun hcol i
        rw [hquot_entry i j, hquot_entry i j', hiv] at hi_eq
        exact hi_eq
      have hdet0 : (cyclicMatrix v u).det = 0 := Matrix.det_zero_of_column_eq hq_ne hq_col
      have hdet_pos : |(cyclicMatrix v u).det| = (u : ℤ) :=
        abs_det_cyclicMatrix_eq_of_coprime hcop hu_le_v
      rw [hdet0, abs_zero] at hdet_pos
      omega
    · intro hdiv
      ext i
      rw [hquot_entry i j, hquot_entry i j']
      simp only [hdiv]

/-- Block-interval characterization of column equality in `cyclicMatrix n k` (`k ≤ n`). -/
theorem cyclicMatrix_col_eq_iff_mem_block {n k : ℕ} [NeZero n] (hk : k ≤ n) (j j' : Fin n) :
    (fun i ↦ cyclicMatrix n k i j) = (fun i ↦ cyclicMatrix n k i j') ↔
      ∃ q < n / Nat.gcd n k,
        Nat.gcd n k * q ≤ j.val ∧ j.val ≤ Nat.gcd n k * (q + 1) - 1 ∧
        Nat.gcd n k * q ≤ j'.val ∧ j'.val ≤ Nat.gcd n k * (q + 1) - 1 := by
  rw [cyclicMatrix_col_eq_iff hk]
  set d := Nat.gcd n k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k (NeZero.pos n)
  have hd_n : d ∣ n := Nat.gcd_dvd_left n k
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hd_n
  constructor
  · intro hdiv
    refine ⟨j.val / d, Nat.div_lt_of_lt_mul (by nlinarith [j.isLt]), ?_, ?_, ?_, ?_⟩
    · exact Nat.mul_div_le j.val d
    · have := Nat.lt_div_mul_add hd_pos (a := j.val)
      rw [mul_comm] at this
      have : j.val < d * (j.val / d + 1) := by linarith
      omega
    · rw [hdiv]; exact Nat.mul_div_le j'.val d
    · rw [hdiv]
      have := Nat.lt_div_mul_add hd_pos (a := j'.val)
      rw [mul_comm] at this
      have : j'.val < d * (j'.val / d + 1) := by linarith
      omega
  · rintro ⟨q, _, h1, h2, h3, h4⟩
    have hj_lt : j.val < d * (q + 1) := by
      have : 0 < d * (q + 1) := Nat.mul_pos hd_pos (Nat.succ_pos q)
      omega
    have hj'_lt : j'.val < d * (q + 1) := by
      have : 0 < d * (q + 1) := Nat.mul_pos hd_pos (Nat.succ_pos q)
      omega
    have hq1 : j.val / d = q := by
      refine le_antisymm ?_ ((Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact h1))
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm]; exact hj_lt))
    have hq2 : j'.val / d = q := by
      refine le_antisymm ?_ ((Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact h3))
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm]; exact hj'_lt))
    exact hq1.trans hq2.symm

/-- Every two columns of `cyclicMatrix n k` (`k ≤ n`) are cyclic rotations of each other. -/
theorem cols_cyclicallyEquivalent_cyclicMatrix {n k : ℕ} [NeZero n] (hk : k ≤ n) (j₁ j₂ : Fin n) :
    ∃ r : Fin n, ∀ i : Fin n, cyclicMatrix n k i j₁ = cyclicMatrix n k (i + r) j₂ := by
  have hn_pos : 0 < n := NeZero.pos n
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨0, fun i ↦ by simp⟩
  · set d := Nat.gcd n k
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hk0)
    set v := n / d
    set u := k / d
    have hd_n : d ∣ n := Nat.gcd_dvd_left n k
    have hd_k : d ∣ k := Nat.gcd_dvd_right n k
    have hn_eq : d * v = n := Nat.mul_div_cancel' hd_n
    have hk_eq : d * u = k := Nat.mul_div_cancel' hd_k
    have hv_pos : 0 < v := by
      by_contra hv0
      have : v = 0 := Nat.eq_zero_of_not_pos hv0
      rw [this, mul_zero] at hn_eq
      exact NeZero.ne n hn_eq.symm
    have hcop : Nat.Coprime v u := Nat.coprime_div_gcd_div_gcd hd_pos
    let e := mulCoprimeEquiv hv_pos hcop
    let q₁ : ℕ := j₁.val / d
    let q₂ : ℕ := j₂.val / d
    have hq₁ : q₁ < v := Nat.div_lt_of_lt_mul (by nlinarith [j₁.isLt])
    have hq₂ : q₂ < v := Nat.div_lt_of_lt_mul (by nlinarith [j₂.isLt])
    let target : Fin v := ⟨(q₂ + v - q₁) % v, Nat.mod_lt _ hv_pos⟩
    obtain ⟨r₀, hr₀⟩ := e.surjective target
    have hr₀_val : (r₀.val * u) % v = (q₂ + v - q₁) % v := congrArg Fin.val hr₀
    have hv_le_n : v ≤ n := Nat.div_le_self n d
    let r : Fin n := ⟨r₀.val, lt_of_lt_of_le r₀.isLt hv_le_n⟩
    let j₁' : Fin n := ⟨d * q₁, by nlinarith⟩
    let j₂' : Fin n := ⟨d * q₂, by nlinarith⟩
    have hj₁_col : ∀ i : Fin n, cyclicMatrix n k i j₁ = cyclicMatrix n k i j₁' := by
      have hdiv : j₁.val / d = j₁'.val / d := by
        change q₁ = (d * q₁) / d
        rw [Nat.mul_div_right _ hd_pos]
      exact congrFun ((cyclicMatrix_col_eq_iff hk j₁ j₁').mpr hdiv)
    have hj₂_col : ∀ i : Fin n, cyclicMatrix n k i j₂' = cyclicMatrix n k i j₂ := by
      have hdiv : j₂'.val / d = j₂.val / d := by
        change (d * q₂) / d = q₂
        rw [Nat.mul_div_right _ hd_pos]
      exact congrFun ((cyclicMatrix_col_eq_iff hk j₂' j₂).mpr hdiv)
    have hr_shift : (j₁' + ⟨(r.val * k) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = j₂' := by
      ext
      rw [Fin.val_add]
      have hrk : (r.val * k) % n = d * ((r₀.val * u) % v) := by
        change (r₀.val * k) % n = _
        have : (r₀.val * (d * u)) % (d * v) = d * ((r₀.val * u) % v) := by
          rw [← mul_assoc, mul_comm r₀.val d, mul_assoc, Nat.mul_mod_mul_left]
        rwa [← hk_eq, ← hn_eq]
      change (j₁'.val + (r.val * k) % n) % n = j₂'.val
      rw [hrk, hr₀_val]
      change (d * q₁ + d * ((q₂ + v - q₁) % v)) % n = d * q₂
      rw [← mul_add, ← hn_eq, Nat.mul_mod_mul_left]
      have hadd : (q₁ + (q₂ + v - q₁) % v) % v = q₂ := by
        rw [Nat.add_mod q₁, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_sub_of_le (le_trans hq₁.le (Nat.le_add_left v q₂)),
          Nat.add_mod_right, Nat.mod_eq_of_lt hq₂]
      rw [hadd]
    refine ⟨r, fun i ↦ ?_⟩
    rw [hj₁_col i, ← cyclicMatrix_add_shift_eq k i j₁' r, hr_shift, hj₂_col (i + r)]

end Papers.arxiv_2104_08905
