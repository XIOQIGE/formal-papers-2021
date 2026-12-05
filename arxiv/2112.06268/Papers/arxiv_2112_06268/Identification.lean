module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Fadis, B. Hebri, S. Khelifa,
   "Identification of a reversible catenary system by the measure of one compartment",
   arXiv:2112.06268, https://arxiv.org/abs/2112.06268. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_06268.Preliminary

/-!
# Identification of Reversible Catenary Compartmental Systems

This module formalizes Section 3 of `arXiv:2112.06268`, establishing the explicit row-by-row and
column-by-column algebraic formulas, the constructive recursive identification algorithm, and the
main identifiability theorem from measuring only the primary compartment:

1. **Primary-compartment relations** (`diag_zero_eq_div`, `backward_zero_eq_div`,
   `beta_one_eq_div`, and the bundled `first_compartment_relations`).
2. **Interior-compartment relations** (`diag_mid_eq_div`, `backward_mid_eq_div`,
   `beta_succ_eq_div`, and the bundled `interior_compartment_relations`).
3. **Constructive identification algorithm** (`identifyOutflow`, `identifyMatrix`,
   `identifyBeta`, and their exact recovery theorems `identifyOutflow_eq`, `identifyMatrix_eq`,
   `identifyBeta_eq`).
4. **Main identifiability theorems** (`reversible_catenary_identifiable_from_modal` and the
   end-to-end trajectory theorem `reversible_catenary_identifiable_from_primary_measure`).

## Main declarations

* `Papers.arxiv_2112_06268.diag_zero_eq_div`
* `Papers.arxiv_2112_06268.backward_zero_eq_div`
* `Papers.arxiv_2112_06268.beta_one_eq_div`
* `Papers.arxiv_2112_06268.first_compartment_relations`
* `Papers.arxiv_2112_06268.diag_mid_eq_div`
* `Papers.arxiv_2112_06268.backward_mid_eq_div`
* `Papers.arxiv_2112_06268.beta_succ_eq_div`
* `Papers.arxiv_2112_06268.interior_compartment_relations`
* `Papers.arxiv_2112_06268.identifyOutflow`
* `Papers.arxiv_2112_06268.identifyMatrix`
* `Papers.arxiv_2112_06268.identifyBeta`
* `Papers.arxiv_2112_06268.identifyOutflow_eq`
* `Papers.arxiv_2112_06268.identifyMatrix_eq`
* `Papers.arxiv_2112_06268.identifyBeta_eq`
* `Papers.arxiv_2112_06268.reversible_catenary_identifiable_from_modal`
* `Papers.arxiv_2112_06268.reversible_catenary_identifiable_from_primary_measure`

## Source correspondence

* Section 3.1 of `arXiv:2112.06268` (`main.tex`, lines 368–466):
  -  and : `first_compartment_relations` (`diag_zero_eq_div`,
    `backward_zero_eq_div`, `beta_one_eq_div`).
  - : `interior_compartment_relations` (`diag_mid_eq_div`, `backward_mid_eq_div`,
    `beta_succ_eq_div`).
* Sections 3.2–3.3 of `arXiv:2112.06268` (`main.tex`, lines
  467–544):
  - : `reversible_catenary_identifiable_from_modal` and
    `reversible_catenary_identifiable_from_primary_measure`.
  - Section 3.3 identification algorithm: `identifyOutflow`, `identifyMatrix`, `identifyBeta`,
    and `identifyOutflow_eq`, `identifyMatrix_eq`, `identifyBeta_eq`.

## Formalization Notes

In the proof of  (`main.tex`, line 524), the
expanded denominator for $\Delta_{j+1}^j$ omits the final factor $k_{j(j+1)}$; the algorithm
and proof here use the full product $\Delta_{j+1}^j = a \prod_{i=1}^j k_{i(i+1)}$ from
`delta_diag_eq_prod`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_06268

/-! ### 1. Primary-Compartment Algebraic Relations -/

/-- Explicit formula for the primary diagonal entry: $k_{0,0} = (\sum_i \lambda_i \beta_i^0) / a$
whenever $a \ne 0$. -/
theorem diag_zero_eq_div {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ} (ha : a ≠ 0)
    (hm : IsCatenaryModalSystem hn k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, by omega⟩ = a)
    (h1 : ∑ i : Fin n, β i ⟨1, by omega⟩ = 0) :
    k ⟨0, by omega⟩ ⟨0, by omega⟩ = (∑ i : Fin n, lam i * β i ⟨0, by omega⟩) / a := by
  have hd1 := delta_first_one hm h0 h1
  simp only [delta_apply, pow_one] at hd1
  exact eq_div_of_mul_eq ha hd1.symm

/-- Explicit formula for the first backward exchange rate:
$k_{1,0} = (\Delta_0^2 - k_{0,0} \Delta_0^1) / (a k_{0,1})$. -/
theorem backward_zero_eq_div {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    k ⟨1, by have := hc.three_lt; omega⟩ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ =
      (delta lam β ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ 2 -
        k ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ *
          delta lam β ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ 1) /
      (a * k ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ ⟨1, by have := hc.three_lt; omega⟩) := by
  have hn := hc.three_lt
  have hrec := delta_first_succ hm (show 1 ≤ 2 by omega)
  have hd21 : delta lam β ⟨1, by omega⟩ 1 = a * k ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    have hp := delta_diag_eq_prod hm h0 hj0 1 le_rfl (by omega)
    have hprod1 : ∏ i : Fin 1, k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ =
        k ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [Fin.prod_univ_one]
      rfl
    simpa [hprod1] using hp
  have hne : a * k ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 :=
    mul_ne_zero ha (hc.forward_ne_zero ⟨0, by omega⟩ (by simp; omega))
  refine eq_div_of_mul_eq hne ?_
  have hsub : (2 : ℕ) - 1 = 1 := rfl
  rw [hsub, hd21] at hrec
  linarith

/-- Explicit formula for the second column of the elementary mass matrix in a reversible catenary
system: $\beta_i^1 = (\lambda_i \beta_i^0 - k_{0,0} \beta_i^0) / k_{1,0}$. -/
theorem beta_one_eq_div {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsReversibleCatenary k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hm : IsCatenaryModalSystem hc.three_lt k lam β) (i : Fin n) :
    β i ⟨1, by have := hc.three_lt; omega⟩ =
      (lam i * β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ -
        k ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ *
          β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩) /
      k ⟨1, by have := hc.three_lt; omega⟩ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ := by
  have hn := hc.three_lt
  have hne : k ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 :=
    hc.backward_ne_zero ⟨0, by omega⟩ (by simp; omega)
  have hmode := hm.mode_zero i
  refine eq_div_of_mul_eq hne ?_
  linarith

/-- Bundled primary-compartment identification relations for a reversible catenary system with
nonzero primary bolus $a \ne 0$: explicit formulas for $k_{0,0}$, $k_{1,0}$, and the entire
second column $\beta_i^1$. -/
theorem first_compartment_relations {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsReversibleCatenary k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) :
    k ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ =
      (∑ i : Fin n, lam i * β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩) / a ∧
    k ⟨1, by have := hc.three_lt; omega⟩ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ =
      (delta lam β ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ 2 -
        k ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ *
          delta lam β ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ 1) /
      (a * k ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ ⟨1, by have := hc.three_lt; omega⟩) ∧
    ∀ i : Fin n,
      β i ⟨1, by have := hc.three_lt; omega⟩ =
        (lam i * β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ -
          k ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ *
            β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩) /
        k ⟨1, by have := hc.three_lt; omega⟩ ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ :=
  ⟨diag_zero_eq_div ha hm h0 (hj0 ⟨1, by have := hc.three_lt; omega⟩ (by simp)),
    backward_zero_eq_div hc.toIsCatenaryMatrix ha hm h0 hj0,
    fun i ↦ beta_one_eq_div hc hm i⟩

/-! ### 2. Interior-Compartment Algebraic Relations -/

/-- Explicit formula for interior diagonal entries ($0 < j < n - 1$):
$k_{j,j} = (\Delta_j^{j+1} - k_{j-1,j} \Delta_{j-1}^j) / \Delta_j^j$ (in 0-based indexing). -/
theorem diag_mid_eq_div {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β i r = 0)
    (j : Fin n) (hj_pos : 0 < j.val) (hj1 : j.val + 1 < n) :
    k j j =
      (delta lam β j (j.val + 1) -
        k ⟨j.val - 1, by omega⟩ j * delta lam β ⟨j.val - 1, by omega⟩ j.val) /
      delta lam β j j.val := by
  have hrec := delta_mid_succ hm j hj_pos hj1 (show 1 ≤ j.val + 1 by omega)
  have hsub : j.val + 1 - 1 = j.val := Nat.add_sub_cancel j.val 1
  rw [hsub] at hrec
  have hzero : delta lam β ⟨j.val + 1, hj1⟩ j.val = 0 :=
    delta_eq_zero_of_sub_ge_two hm hj0 j.val hj_pos ⟨j.val + 1, hj1⟩ (by simp)
  have hne : delta lam β j j.val ≠ 0 := by
    have hne' := delta_diag_ne_zero hc ha hm h0 hj0 j.val hj_pos j.isLt
    simpa [Fin.eta] using hne'
  refine eq_div_of_mul_eq hne ?_
  rw [hzero, mul_zero, add_zero] at hrec
  linarith

/-- Explicit formula for interior backward exchange rates ($0 < j < n - 1$):
$k_{j+1,j} = (\Delta_j^{j+2} - k_{j-1,j} \Delta_{j-1}^{j+1} - k_{j,j} \Delta_j^{j+1}) /
\Delta_{j+1}^{j+1}$ (in 0-based indexing). -/
theorem backward_mid_eq_div {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β i r = 0)
    (j : Fin n) (hj_pos : 0 < j.val) (hj1 : j.val + 1 < n) :
    k ⟨j.val + 1, hj1⟩ j =
      (delta lam β j (j.val + 2) -
        k ⟨j.val - 1, by omega⟩ j * delta lam β ⟨j.val - 1, by omega⟩ (j.val + 1) -
        k j j * delta lam β j (j.val + 1)) /
      delta lam β ⟨j.val + 1, hj1⟩ (j.val + 1) := by
  have hrec := delta_mid_succ hm j hj_pos hj1 (show 1 ≤ j.val + 2 by omega)
  have hsub : j.val + 2 - 1 = j.val + 1 := by omega
  rw [hsub] at hrec
  have hne : delta lam β ⟨j.val + 1, hj1⟩ (j.val + 1) ≠ 0 :=
    delta_diag_ne_zero hc ha hm h0 hj0 (j.val + 1) (by omega) hj1
  refine eq_div_of_mul_eq hne ?_
  linarith

/-- Explicit formula for the $(j+1)$-th column of the elementary mass matrix ($0 < j < n - 1$)
in a reversible catenary system:
$\beta_i^{j+1} = (\lambda_i \beta_i^j - k_{j-1,j} \beta_i^{j-1} - k_{j,j} \beta_i^j) /
k_{j+1,j}$. -/
theorem beta_succ_eq_div {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsReversibleCatenary k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (j : Fin n) (hj_pos : 0 < j.val) (hj1 : j.val + 1 < n) (i : Fin n) :
    β i ⟨j.val + 1, hj1⟩ =
      (lam i * β i j - k ⟨j.val - 1, by omega⟩ j * β i ⟨j.val - 1, by omega⟩ -
        k j j * β i j) /
      k ⟨j.val + 1, hj1⟩ j := by
  have hne : k ⟨j.val + 1, hj1⟩ j ≠ 0 := hc.backward_ne_zero j hj1
  have hmode := hm.mode_mid j hj_pos hj1 i
  refine eq_div_of_mul_eq hne ?_
  linarith

/-- Bundled interior-compartment identification relations for a reversible catenary system with
nonzero primary bolus $a \ne 0$: explicit formulas for $k_{j,j}$, $k_{j+1,j}$, and column
$\beta_i^{j+1}$ for all $0 < j < n - 1$. -/
theorem interior_compartment_relations {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsReversibleCatenary k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β i r = 0) :
    (∀ (j : Fin n), 0 < j.val → ∀ (hj1 : j.val + 1 < n),
      k j j =
        (delta lam β j (j.val + 1) -
          k ⟨j.val - 1, by omega⟩ j * delta lam β ⟨j.val - 1, by omega⟩ j.val) /
        delta lam β j j.val) ∧
    (∀ (j : Fin n), 0 < j.val → ∀ (hj1 : j.val + 1 < n),
      k ⟨j.val + 1, hj1⟩ j =
        (delta lam β j (j.val + 2) -
          k ⟨j.val - 1, by omega⟩ j * delta lam β ⟨j.val - 1, by omega⟩ (j.val + 1) -
          k j j * delta lam β j (j.val + 1)) /
        delta lam β ⟨j.val + 1, hj1⟩ (j.val + 1)) ∧
    (∀ (j : Fin n), 0 < j.val → ∀ (hj1 : j.val + 1 < n), ∀ i : Fin n,
      β i ⟨j.val + 1, hj1⟩ =
        (lam i * β i j - k ⟨j.val - 1, by omega⟩ j * β i ⟨j.val - 1, by omega⟩ -
          k j j * β i j) /
        k ⟨j.val + 1, hj1⟩ j) :=
  ⟨fun j hj_pos hj1 ↦ diag_mid_eq_div hc.toIsCatenaryMatrix ha hm h0 hj0 j hj_pos hj1,
    fun j hj_pos hj1 ↦ backward_mid_eq_div hc.toIsCatenaryMatrix ha hm h0 hj0 j hj_pos hj1,
    fun j hj_pos hj1 i ↦ beta_succ_eq_div hc hm j hj_pos hj1 i⟩

/-! ### 3. Constructive Recursive Identification Algorithm -/

private def colMoment {n : ℕ} (lam c : Fin n → ℝ) (l : ℕ) : ℝ :=
  ∑ i : Fin n, lam i ^ l * c i

/-- Reconstructed environment outflow rate $k_{1e} = -(\sum_i \beta_i^0) / \sum_i (\beta_i^0 /
\lambda_i)$ computed solely from primary-compartment modal parameters `(lam, beta0)`. -/
noncomputable def identifyOutflow {n : ℕ} (lam beta0 : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, beta0 i) / (∑ i : Fin n, beta0 i / lam i)

/-- Definitional unfolding of `identifyOutflow`. -/
theorem identifyOutflow_def {n : ℕ} (lam beta0 : Fin n → ℝ) :
    identifyOutflow lam beta0 = -(∑ i : Fin n, beta0 i) / (∑ i : Fin n, beta0 i / lam i) := by
  rfl

/-- Evaluation of `identifyOutflow`. -/
@[simp, grind =]
theorem identifyOutflow_apply {n : ℕ} (lam beta0 : Fin n → ℝ) :
    identifyOutflow lam beta0 = -(∑ i : Fin n, beta0 i) / (∑ i : Fin n, beta0 i / lam i) := by
  rfl

/-- Recursive identification step computing `(k_{m,m}, k_{m,m+1}, k_{m+1,m}, β^m, β^{m+1})`
from `(lam, beta0)` alone. -/
private noncomputable def identifyRec {n : ℕ} (lam beta0 : Fin n → ℝ) :
    ℕ → ℝ × ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)
  | 0 =>
    let a := ∑ i : Fin n, beta0 i
    let k1e := identifyOutflow lam beta0
    let d0 := colMoment lam beta0 1 / a
    let f0 := -(k1e + d0)
    let b0 := (colMoment lam beta0 2 - d0 * colMoment lam beta0 1) / (a * f0)
    let col1 := fun i : Fin n ↦ (lam i * beta0 i - d0 * beta0 i) / b0
    (d0, f0, b0, beta0, col1)
  | m' + 1 =>
    let prev := identifyRec lam beta0 m'
    let fPrev := prev.2.1
    let bPrev := prev.2.2.1
    let colPrev := prev.2.2.2.1
    let colCurr := prev.2.2.2.2
    let dj :=
      (colMoment lam colCurr (m' + 2) - fPrev * colMoment lam colPrev (m' + 1)) /
        colMoment lam colCurr (m' + 1)
    let fj := -(bPrev + dj)
    let bj :=
      (colMoment lam colCurr (m' + 3) - fPrev * colMoment lam colPrev (m' + 2) -
        dj * colMoment lam colCurr (m' + 2)) /
      (colMoment lam colCurr (m' + 1) * fj)
    let colNext := fun i : Fin n ↦ (lam i * colCurr i - fPrev * colPrev i - dj * colCurr i) / bj
    (dj, fj, bj, colCurr, colNext)

/-- Reconstructed tridiagonal compartmental matrix $k$ computed solely from primary-compartment
modal parameters `(lam, beta0)`. -/
noncomputable def identifyMatrix {n : ℕ} (lam beta0 : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if i.val + 1 < n then (identifyRec lam beta0 i.val).1
      else -(identifyRec lam beta0 (n - 2)).2.2.1
    else if i.val + 1 = j.val then
      (identifyRec lam beta0 i.val).2.1
    else if j.val + 1 = i.val then
      (identifyRec lam beta0 j.val).2.2.1
    else
      0

/-- Reconstructed elementary mass matrix $\beta$ computed solely from primary-compartment modal
parameters `(lam, beta0)`. -/
noncomputable def identifyBeta {n : ℕ} (lam beta0 : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.val + 1 < n then (identifyRec lam beta0 j.val).2.2.2.1 i
    else (identifyRec lam beta0 (n - 2)).2.2.2.2 i

/-- Exact recovery of the environment outflow rate `k1e` from primary-compartment modal
parameters `(lam, β · 0)`. -/
theorem identifyOutflow_eq {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsCatenaryMatrix k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β i r = 0) :
    identifyOutflow lam (fun i ↦ β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩) = k1e := by
  rw [identifyOutflow_apply, h0]
  exact (outflow_eq_neg_div_sum hc ha hlam_ne hm h0 hj0).symm

private lemma delta_diag_step {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hm : IsCatenaryModalSystem hn k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, by omega⟩ = a)
    (hj0 : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β i r = 0)
    (m : ℕ) (hm1 : 1 ≤ m) (hm_lt : m + 1 < n) :
    delta lam β ⟨m, by omega⟩ m * k ⟨m, by omega⟩ ⟨m + 1, hm_lt⟩ =
      delta lam β ⟨m + 1, hm_lt⟩ (m + 1) := by
  rw [delta_diag_eq_prod hm h0 hj0 m hm1 (by omega),
    delta_diag_eq_prod hm h0 hj0 (m + 1) (by omega) hm_lt]
  have hprod : ∏ i : Fin (m + 1), k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ =
      (∏ i : Fin m, k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) *
        k ⟨m, by omega⟩ ⟨m + 1, hm_lt⟩ := by
    simp [Fin.prod_univ_castSucc]
  rw [hprod]
  ring

private lemma identifyRec_eq {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsReversibleCatenary k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β i r = 0) :
    ∀ (m : ℕ) (hm_lt : m + 1 < n),
      identifyRec lam (fun i ↦ β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩) m =
        (k ⟨m, by omega⟩ ⟨m, by omega⟩,
          k ⟨m, by omega⟩ ⟨m + 1, hm_lt⟩,
          k ⟨m + 1, hm_lt⟩ ⟨m, by omega⟩,
          fun i ↦ β i ⟨m, by omega⟩,
          fun i ↦ β i ⟨m + 1, hm_lt⟩) := by
  have hn := hc.three_lt
  intro m
  induction m with
  | zero =>
    intro hm_lt
    have hk1e : identifyOutflow lam (fun i ↦ β i ⟨0, by omega⟩) = k1e :=
      identifyOutflow_eq hc.toIsCatenaryMatrix ha hlam_ne hm h0 hj0
    have hd0 : colMoment lam (fun i ↦ β i ⟨0, by omega⟩) 1 / (∑ i : Fin n, β i ⟨0, by omega⟩) =
        k ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [h0]
      simpa only [colMoment, pow_one] using
        (diag_zero_eq_div ha hm h0 (hj0 ⟨1, by omega⟩ (by simp))).symm
    have hf0 : -(identifyOutflow lam (fun i ↦ β i ⟨0, by omega⟩) +
        colMoment lam (fun i ↦ β i ⟨0, by omega⟩) 1 / (∑ i : Fin n, β i ⟨0, by omega⟩)) =
        k ⟨0, by omega⟩ ⟨1, hm_lt⟩ := by
      rw [hk1e, hd0, hc.diag_zero]
      ring
    have hb0 : (colMoment lam (fun i ↦ β i ⟨0, by omega⟩) 2 -
        k ⟨0, by omega⟩ ⟨0, by omega⟩ * colMoment lam (fun i ↦ β i ⟨0, by omega⟩) 1) /
        ((∑ i : Fin n, β i ⟨0, by omega⟩) * k ⟨0, by omega⟩ ⟨1, hm_lt⟩) =
        k ⟨1, hm_lt⟩ ⟨0, by omega⟩ := by
      rw [h0]
      simpa only [colMoment, delta_apply] using
        (backward_zero_eq_div hc.toIsCatenaryMatrix ha hm h0 hj0).symm
    have hcol1 : (fun i : Fin n ↦
        (lam i * β i ⟨0, by omega⟩ - k ⟨0, by omega⟩ ⟨0, by omega⟩ * β i ⟨0, by omega⟩) /
          k ⟨1, hm_lt⟩ ⟨0, by omega⟩) = fun i ↦ β i ⟨1, hm_lt⟩ := by
      ext i
      exact (beta_one_eq_div hc hm i).symm
    dsimp only [identifyRec]
    rw [hd0]
    have hf0' : -(identifyOutflow lam (fun i ↦ β i ⟨0, by omega⟩) +
        k ⟨0, by omega⟩ ⟨0, by omega⟩) = k ⟨0, by omega⟩ ⟨1, hm_lt⟩ := by
      rw [hk1e, hc.diag_zero]; ring
    rw [hf0', hb0, hcol1]
  | succ m' ih =>
    intro hm_lt
    have hih := ih (by omega)
    dsimp only [identifyRec]
    rw [hih]
    let jm : Fin n := ⟨m' + 1, by omega⟩
    have hjm_pos : 0 < jm.val := by simp [jm]
    have hjm1 : jm.val + 1 < n := by simp [jm]; omega
    have hprev_eq : (⟨jm.val - 1, by omega⟩ : Fin n) = ⟨m', by omega⟩ := by ext; simp [jm]
    have hnext_eq : (⟨jm.val + 1, hjm1⟩ : Fin n) = ⟨m' + 2, hm_lt⟩ := by ext; simp [jm]
    have hdj : (colMoment lam (fun i ↦ β i jm) (m' + 2) -
        k ⟨m', by omega⟩ jm * colMoment lam (fun i ↦ β i ⟨m', by omega⟩) (m' + 1)) /
        colMoment lam (fun i ↦ β i jm) (m' + 1) = k jm jm := by
      have h := diag_mid_eq_div hc.toIsCatenaryMatrix ha hm h0 hj0 jm hjm_pos hjm1
      simpa only [colMoment, delta_apply, hprev_eq, jm] using h.symm
    have hfj : -(k jm ⟨m', by omega⟩ + k jm jm) = k jm ⟨m' + 2, hm_lt⟩ := by
      have hdm := hc.diag_mid jm hjm_pos hjm1
      rw [hprev_eq, hnext_eq] at hdm
      linarith
    have hdenom : colMoment lam (fun i ↦ β i jm) (m' + 1) * k jm ⟨m' + 2, hm_lt⟩ =
        delta lam β ⟨m' + 2, hm_lt⟩ (m' + 2) := by
      simpa only [colMoment, delta_apply, jm] using
        delta_diag_step hm h0 hj0 (m' + 1) (by omega) hm_lt
    have hbj : (colMoment lam (fun i ↦ β i jm) (m' + 3) -
        k ⟨m', by omega⟩ jm * colMoment lam (fun i ↦ β i ⟨m', by omega⟩) (m' + 2) -
        k jm jm * colMoment lam (fun i ↦ β i jm) (m' + 2)) /
        (colMoment lam (fun i ↦ β i jm) (m' + 1) * k jm ⟨m' + 2, hm_lt⟩) =
        k ⟨m' + 2, hm_lt⟩ jm := by
      rw [hdenom]
      have h := backward_mid_eq_div hc.toIsCatenaryMatrix ha hm h0 hj0 jm hjm_pos hjm1
      simpa only [colMoment, delta_apply, hprev_eq, hnext_eq, jm] using h.symm
    have hcol : (fun i : Fin n ↦
        (lam i * β i jm - k ⟨m', by omega⟩ jm * β i ⟨m', by omega⟩ - k jm jm * β i jm) /
          k ⟨m' + 2, hm_lt⟩ jm) = fun i ↦ β i ⟨m' + 2, hm_lt⟩ := by
      ext i
      have h := beta_succ_eq_div hc hm jm hjm_pos hjm1 i
      simpa only [hprev_eq, hnext_eq] using h.symm
    dsimp only
    rw [hdj, hfj, hbj, hcol]

/-- Exact recovery of the entire compartmental matrix `k` by the constructive identification
algorithm `identifyMatrix` from primary-compartment modal parameters `(lam, β · 0)`. -/
theorem identifyMatrix_eq {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsReversibleCatenary k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β i r = 0) :
    identifyMatrix lam (fun i ↦ β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩) = k := by
  have hn := hc.three_lt
  ext i j
  dsimp only [identifyMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hi1 : i.val + 1 < n
    · simp only [hi1, ↓reduceIte]
      rw [identifyRec_eq hc ha hlam_ne hm h0 hj0 i.val hi1]
    · simp only [hi1, ↓reduceIte]
      have hi_lt : i.val < n := i.isLt
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by omega)
      rw [identifyRec_eq hc ha hlam_ne hm h0 hj0 (n - 2) (by omega)]
      dsimp only
      have hsucc : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hsucc]
      conv_rhs => rw [hi_eq]
      rw [hc.diag_last]
  · simp only [hij, ↓reduceIte]
    by_cases hfwd : i.val + 1 = j.val
    · simp only [hfwd, ↓reduceIte]
      have hi1 : i.val + 1 < n := hfwd ▸ j.isLt
      rw [identifyRec_eq hc ha hlam_ne hm h0 hj0 i.val hi1]
      dsimp only
      have hj_eq : (⟨i.val + 1, hi1⟩ : Fin n) = j := Fin.ext hfwd
      rw [hj_eq]
    · simp only [hfwd, ↓reduceIte]
      by_cases hbwd : j.val + 1 = i.val
      · simp only [hbwd, ↓reduceIte]
        have hj1 : j.val + 1 < n := hbwd ▸ i.isLt
        rw [identifyRec_eq hc ha hlam_ne hm h0 hj0 j.val hj1]
        dsimp only
        have hi_eq : (⟨j.val + 1, hj1⟩ : Fin n) = i := Fin.ext hbwd
        rw [hi_eq]
      · simp only [hbwd, ↓reduceIte]
        have h2 : 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
          have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          omega
        exact (hc.tridiag i j h2).symm

/-- Exact recovery of the entire elementary mass matrix `β` by the constructive identification
algorithm `identifyBeta` from primary-compartment modal parameters `(lam, β · 0)`. -/
theorem identifyBeta_eq {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (hc : IsReversibleCatenary k k1e) {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hm : IsCatenaryModalSystem hc.three_lt k lam β)
    (h0 : ∑ i : Fin n, β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩ = a)
    (hj0 : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β i r = 0) :
    identifyBeta lam (fun i ↦ β i ⟨0, Nat.zero_lt_of_lt hc.three_lt⟩) = β := by
  have hn := hc.three_lt
  ext i j
  dsimp only [identifyBeta, Matrix.of_apply]
  by_cases hj1 : j.val + 1 < n
  · simp only [hj1, ↓reduceIte]
    rw [identifyRec_eq hc ha hlam_ne hm h0 hj0 j.val hj1]
  · simp only [hj1, ↓reduceIte]
    have hj_lt : j.val < n := j.isLt
    have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by omega)
    rw [identifyRec_eq hc ha hlam_ne hm h0 hj0 (n - 2) (by omega)]
    dsimp only
    have hsucc : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hsucc, ← hj_eq]

/-! ### 4. Main Identification Theorems -/

/-- Modal-level identifiability of reversible catenary systems: two reversible catenary modal
systems with nonzero eigenvalues and the same primary-compartment modal parameters `(lam, β · 0)`
(with nonzero primary bolus $a \ne 0$) have identical compartmental matrices, environment
outflow rates, and elementary mass matrices. -/
theorem reversible_catenary_identifiable_from_modal {n : ℕ}
    {k₁ k₂ : Matrix (Fin n) (Fin n) ℝ} {k1e₁ k1e₂ : ℝ}
    (hc₁ : IsReversibleCatenary k₁ k1e₁) (hc₂ : IsReversibleCatenary k₂ k1e₂)
    {lam : Fin n → ℝ} {β₁ β₂ : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : a ≠ 0) (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hm₁ : IsCatenaryModalSystem hc₁.three_lt k₁ lam β₁)
    (hm₂ : IsCatenaryModalSystem hc₂.three_lt k₂ lam β₂)
    (h0₁ : ∑ i : Fin n, β₁ i ⟨0, Nat.zero_lt_of_lt hc₁.three_lt⟩ = a)
    (hj₁ : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β₁ i r = 0)
    (h0₂ : ∑ i : Fin n, β₂ i ⟨0, Nat.zero_lt_of_lt hc₂.three_lt⟩ = a)
    (hj₂ : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β₂ i r = 0)
    (hcol0 : ∀ i : Fin n,
      β₁ i ⟨0, Nat.zero_lt_of_lt hc₁.three_lt⟩ = β₂ i ⟨0, Nat.zero_lt_of_lt hc₂.three_lt⟩) :
    k₁ = k₂ ∧ k1e₁ = k1e₂ ∧ β₁ = β₂ := by
  have hcol_fun : (fun i : Fin n ↦ β₁ i ⟨0, Nat.zero_lt_of_lt hc₁.three_lt⟩) =
      (fun i : Fin n ↦ β₂ i ⟨0, Nat.zero_lt_of_lt hc₂.three_lt⟩) :=
    funext hcol0
  refine ⟨?_, ?_, ?_⟩
  · rw [← identifyMatrix_eq hc₁ ha hlam_ne hm₁ h0₁ hj₁, hcol_fun,
      identifyMatrix_eq hc₂ ha hlam_ne hm₂ h0₂ hj₂]
  · rw [← identifyOutflow_eq hc₁.toIsCatenaryMatrix ha hlam_ne hm₁ h0₁ hj₁, hcol_fun,
      identifyOutflow_eq hc₂.toIsCatenaryMatrix ha hlam_ne hm₂ h0₂ hj₂]
  · rw [← identifyBeta_eq hc₁ ha hlam_ne hm₁ h0₁ hj₁, hcol_fun,
      identifyBeta_eq hc₂ ha hlam_ne hm₂ h0₂ hj₂]

private lemma isCatenaryModalSystem_reindex {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} (hm : IsCatenaryModalSystem hn k lam β)
    (σ : Equiv.Perm (Fin n)) :
    IsCatenaryModalSystem hn k (fun i ↦ lam (σ i)) (Matrix.of fun i j ↦ β (σ i) j) where
  mode_zero i := hm.mode_zero (σ i)
  mode_mid j hj0 hj1 i := hm.mode_mid j hj0 hj1 (σ i)
  mode_last i := hm.mode_last (σ i)

/-- Trajectory-level identifiability of a reversible catenary compartmental system by measuring
only the primary compartment on $[0, \infty)$: if two reversible catenary ODE solutions have
pairwise distinct eigenvalues (`lam₁` nonzero) and primary bolus injections (`a₁ ≠ 0`), and
produce identical primary-compartment trajectories $x_{1,0}(t) = x_{2,0}(t)$ for all $t \ge 0$,
then their compartmental matrices, environment outflow rates, initial bolus doses, and full
compartment trajectories are identical, and their modal parameters agree up to a unique
permutation of modes. -/
theorem reversible_catenary_identifiable_from_primary_measure {n : ℕ}
    {k₁ k₂ : Matrix (Fin n) (Fin n) ℝ} {k1e₁ k1e₂ : ℝ}
    (hc₁ : IsReversibleCatenary k₁ k1e₁) (hc₂ : IsReversibleCatenary k₂ k1e₂)
    {lam₁ lam₂ : Fin n → ℝ} {β₁ β₂ : Matrix (Fin n) (Fin n) ℝ}
    {x₁ x₂ : Fin n → ℝ → ℝ} {a₁ a₂ : ℝ}
    (hlam₁ : Function.Injective lam₁) (hlam₂ : Function.Injective lam₂)
    (hlam₁_ne : ∀ i : Fin n, lam₁ i ≠ 0)
    (ha₁ : a₁ ≠ 0)
    (hmod₁ : IsModalRepresentation lam₁ β₁ x₁) (hmod₂ : IsModalRepresentation lam₂ β₂ x₂)
    (hode₁ : IsCatenaryODESolution hc₁.three_lt k₁ x₁)
    (hode₂ : IsCatenaryODESolution hc₂.three_lt k₂ x₂)
    (hinj₁ : HasPrimaryInjection (Nat.zero_lt_of_lt hc₁.three_lt) a₁ x₁)
    (hinj₂ : HasPrimaryInjection (Nat.zero_lt_of_lt hc₂.three_lt) a₂ x₂)
    (hmeas : ∀ t : ℝ, 0 ≤ t →
      x₁ ⟨0, Nat.zero_lt_of_lt hc₁.three_lt⟩ t = x₂ ⟨0, Nat.zero_lt_of_lt hc₂.three_lt⟩ t) :
    k₁ = k₂ ∧ k1e₁ = k1e₂ ∧ a₁ = a₂ ∧
    (∀ j : Fin n, ∀ t : ℝ, 0 ≤ t → x₁ j t = x₂ j t) ∧
    ∃! σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, lam₂ (σ i) = lam₁ i) ∧ ∀ i j : Fin n, β₂ (σ i) j = β₁ i j := by
  have hn := hc₁.three_lt
  have hm₁ := isCatenaryModalSystem_of_ode hlam₁ hmod₁ hode₁
  have hm₂ := isCatenaryModalSystem_of_ode hlam₂ hmod₂ hode₂
  have ⟨h0₁, hj₁⟩ := (hasPrimaryInjection_iff_sum_beta hmod₁).mp hinj₁
  have ⟨h0₂, hj₂⟩ := (hasPrimaryInjection_iff_sum_beta hmod₂).mp hinj₂
  have hbeta₁_ne := beta_first_ne_zero hc₁ ha₁ hm₁ h0₁ hj₁
  have hmod₁' := isModalRepresentation_iff.mp hmod₁
  have hmod₂' := isModalRepresentation_iff.mp hmod₂
  have hexp_eq : ∀ t : ℝ, 0 ≤ t →
      ∑ i : Fin n, β₁ i ⟨0, by omega⟩ * Real.exp (lam₁ i * t) =
        ∑ i : Fin n, β₂ i ⟨0, by omega⟩ * Real.exp (lam₂ i * t) := by
    intro t ht
    rw [← hmod₁' ⟨0, by omega⟩ t ht, ← hmod₂' ⟨0, by omega⟩ t ht]
    exact hmeas t ht
  rcases modal_params_unique_up_to_perm hlam₁ hlam₂ hbeta₁_ne hexp_eq with
    ⟨σ, ⟨hσ_lam, hσ_beta0⟩, hσ_uniq⟩
  let β₂' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ β₂ (σ i) j
  have hm₂' : IsCatenaryModalSystem hc₂.three_lt k₂ lam₁ β₂' := by
    have hlam_eq : (fun i : Fin n ↦ lam₂ (σ i)) = lam₁ := funext hσ_lam
    simpa only [hlam_eq] using isCatenaryModalSystem_reindex hm₂ σ
  have ha_eq : a₁ = a₂ := by
    rw [← h0₁, ← h0₂, ← Equiv.sum_comp σ (fun i ↦ β₂ i ⟨0, by omega⟩)]
    exact Finset.sum_congr rfl fun i _ ↦ (hσ_beta0 i).symm
  have h0₂' : ∑ i : Fin n, β₂' i ⟨0, by omega⟩ = a₁ := by
    simp only [β₂', Matrix.of_apply, hσ_beta0, h0₁]
  have hj₂' : ∀ r : Fin n, 0 < r.val → ∑ i : Fin n, β₂' i r = 0 := by
    intro r hr
    simp only [β₂', Matrix.of_apply]
    rw [Equiv.sum_comp σ (fun i ↦ β₂ i r)]
    exact hj₂ r hr
  have ⟨hk_eq, hk1e_eq, hβ_eq⟩ := reversible_catenary_identifiable_from_modal
    hc₁ hc₂ ha₁ hlam₁_ne hm₁ hm₂' h0₁ hj₁ h0₂' hj₂' (fun i ↦ (hσ_beta0 i).symm)
  have hσ_beta : ∀ i j : Fin n, β₂ (σ i) j = β₁ i j := by
    intro i j
    have h := congrFun (congrFun hβ_eq i) j
    simpa only [β₂', Matrix.of_apply] using h.symm
  have hx_eq : ∀ j : Fin n, ∀ t : ℝ, 0 ≤ t → x₁ j t = x₂ j t := by
    intro j t ht
    rw [hmod₁' j t ht, hmod₂' j t ht,
      ← Equiv.sum_comp σ (fun i ↦ β₂ i j * Real.exp (lam₂ i * t))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hσ_lam i, hσ_beta i j]
  refine ⟨hk_eq, hk1e_eq, ha_eq, hx_eq, σ, ⟨hσ_lam, hσ_beta⟩, fun τ hτ ↦ ?_⟩
  exact hσ_uniq τ ⟨hτ.1, fun i ↦ hτ.2 i ⟨0, by omega⟩⟩

end Papers.arxiv_2112_06268
