module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.SparseGrid.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smolyak Sparse-Grid Collocation Cost Counts (`arXiv:2103.03316`, §5)

Formalization of the Smolyak sparse-grid collocation point counts and computational cost
reductions reported in Section 5 (`main.tex` lines 296–297, 407, 451) of Ramakrishna Tipireddy,
Panos Stinis, and Alexandre M. Tartakovsky, *Time-dependent stochastic basis adaptation for
quantification* (`arXiv:2103.03316`, 2021-03-04):

- Exact Smolyak cardinality formula for a $d$-dimensional sparse grid of level $L \ge 1$ built
  from one-dimensional linear-growth quadrature rules ($m_k = k$, sharing the origin on odd
  levels, yielding effective coordinate-excess multiplicities $\delta_0 = 1, \delta_1 = 2,
  \delta_2 = 2, \delta_3 = 4, \delta_4 = 4, \dots$):
  $$N_{\mathrm{SG}}(d, L) = \sum_{\substack{e_1 + \dots + e_d \le L - 1 \\ e_j \ge 0}}
    \prod_{j=1}^{d} \delta_{e_j}.$$
- Canonical bridge to `SparseGrid.smolyakPointCount` (`PaperLib.NumericalAnalysis.SparseGrid`):
  for all dimensions $d$ and levels $1 \le L \le 4$ (excess $e \le 3$), the linear-growth
  increments $\delta_e$ coincide with the Clenshaw–Curtis hierarchical increments $\bar{m}(e+1)$
  ($1, 2, 2, 4$), so $N_{\mathrm{SG}}(d, L) = \mathrm{smolyakPointCount}(d, L - 1)$; at level
  $L = 5$ ($\kappa = 4$), Clenshaw–Curtis adds $\bar{m}(5) = 8$ axial points per coordinate vs.
  $\delta_4 = 4$, giving $8801$ vs. $8761$ points at $d = 10$.
- Exact verification of every numerical collocation count reported in Section 5:
  1. Low-level basis-adaptation exploration grid ($d = 10$, level $L = 2$, lines 296–297):
     $N_{\mathrm{SG}}(10, 2) = 21$.
  2. Full-dimensional reference solution ($d = 10$, level $L = 5$, lines 296 and 407):
     $N_{\mathrm{SG}}(10, 5) = 8761$.
  3. Subdomain reduced-dimension Richards solution ($r = 5$, level $L = 5$, line 451):
     $N_{\mathrm{SG}}(5, 5) = 781$.
  4. Total four-subdomain Richards simulation count (line 451):
     $4 \times 781 = 3124 < 8761$.
  5. Subdomain reduced-dimension linear-diffusion solution ($r = 3$, level $L = 5$):
     $N_{\mathrm{SG}}(3, 5) = 165$, with four-subdomain total $4 \times 165 = 660 < 8761$.
- General monotonicity of $N_{\mathrm{SG}}(d, L)$ in both stochastic dimension $d$ and level $L$,
  and closed-form level-1 ($N_{\mathrm{SG}}(d, 1) = 1$), level-2 ($N_{\mathrm{SG}}(d, 2) =
  2 d + 1$), level-3, level-4, and level-5 formulas.

## Main declarations

- `Papers.arxiv_2103_03316.smolyakDelta`
- `Papers.arxiv_2103_03316.smolyakGridCount`
- `Papers.arxiv_2103_03316.smolyakGridCountAux_eq_sum_smolyakSimplex`
- `Papers.arxiv_2103_03316.smolyakGridCount_eq_sum_smolyakSimplex`
- `Papers.arxiv_2103_03316.smolyakDelta_eq_clenshawCurtisDelta_succ_of_le_three`
- `Papers.arxiv_2103_03316.smolyakGridCount_eq_smolyakPointCount_of_le_four`
- `Papers.arxiv_2103_03316.smolyakGridCount_d10_L2_eq_smolyakPointCount`
- `Papers.arxiv_2103_03316.smolyakPointCount_d10_L5`
- `Papers.arxiv_2103_03316.smolyakGridCount_d10_L5_lt_smolyakPointCount`
- `Papers.arxiv_2103_03316.smolyakGridCount_level_one`
- `Papers.arxiv_2103_03316.smolyakGridCount_level_two`
- `Papers.arxiv_2103_03316.smolyakGridCount_level_three`
- `Papers.arxiv_2103_03316.three_mul_smolyakGridCount_level_four`
- `Papers.arxiv_2103_03316.three_mul_smolyakGridCount_level_five`
- `Papers.arxiv_2103_03316.smolyakGridCount_mono_dim`
- `Papers.arxiv_2103_03316.smolyakGridCount_mono_level`
- `Papers.arxiv_2103_03316.smolyakGridCount_d10_L2`
- `Papers.arxiv_2103_03316.smolyakGridCount_d10_L5`
- `Papers.arxiv_2103_03316.smolyakGridCount_r5_L5`
- `Papers.arxiv_2103_03316.richards_four_subdomain_cost_lt_reference`
- `Papers.arxiv_2103_03316.linear_four_subdomain_cost_lt_reference`

## Source correspondence

- `main.tex`:
  - Section 5.1 (lines 296–297): $d = 10$, level $5$ ($8761$ points); $d = 10$, level $2$
    ($21$ points); $4$ subdomains with $r = 3$.
  - Section 5.2 (lines 407, 451): $d = 10$, level $5$ ($8761$ points); $4$ subdomains with
    $r = 5$, level $5$ ($781$ points per subdomain, $4 \times 781 = 3124 < 8761$).

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2103_03316

/-- Effective one-dimensional quadrature point increment `\delta_e` at excess level `e = k - 1`
for symmetric linear-growth Gauss quadrature (`m_k = k`, sharing `0` across odd levels `k`):
`\delta_0 = 1` (the single point `{0}`), and for `e ≥ 1`, `\delta_e = e + 1` if `e` is odd
(even `k`, no origin) and `\delta_e = e` if `e` is even (odd `k`, origin already counted at
`e = 0`). Thus `(\delta_0, \delta_1, \delta_2, \delta_3, \delta_4) = (1, 2, 2, 4, 4)`. -/
@[expose] def smolyakDelta : ℕ → ℕ
  | 0 => 1
  | e + 1 => if (e + 1) % 2 = 1 then e + 2 else e + 1

theorem smolyakDelta_zero : smolyakDelta 0 = 1 := rfl
theorem smolyakDelta_one : smolyakDelta 1 = 2 := rfl
theorem smolyakDelta_two : smolyakDelta 2 = 2 := rfl
theorem smolyakDelta_three : smolyakDelta 3 = 4 := rfl
theorem smolyakDelta_four : smolyakDelta 4 = 4 := rfl

theorem smolyakDelta_pos (e : ℕ) : 0 < smolyakDelta e := by
  cases e with
  | zero => exact Nat.one_pos
  | succ n =>
    simp only [smolyakDelta]
    split_ifs <;> omega

/-- Exact number of distinct points in the `d`-dimensional Smolyak sparse grid with total excess
budget `E = L - 1` (so level `L = E + 1`) under the linear-growth Gauss quadrature hierarchy
`smolyakDelta`:
`smolyakGridCountAux d E = \sum_{e_1 + ... + e_d ≤ E} \prod_{j=1}^d \delta_{e_j}`. -/
def smolyakGridCountAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, E => ∑ e ∈ Finset.range (E + 1), smolyakDelta e * smolyakGridCountAux d (E - e)

/-- Exact Smolyak sparse-grid collocation point count at dimension `d` and level `L ≥ 1`
(returning `0` for `L = 0`). -/
@[expose] def smolyakGridCount (d L : ℕ) : ℕ :=
  match L with
  | 0 => 0
  | E + 1 => smolyakGridCountAux d E

theorem smolyakGridCount_def (d E : ℕ) :
    smolyakGridCount d (E + 1) = smolyakGridCountAux d E := rfl

private lemma sum_smolyakSimplex_succ {M : Type*} [AddCommMonoid M] (d κ : ℕ)
    (f : (Fin (d + 1) → ℕ) → M) :
    ∑ ν ∈ SparseGrid.smolyakSimplex (d + 1) κ, f ν =
      ∑ r ∈ Finset.range (κ + 1),
        ∑ ν' ∈ SparseGrid.smolyakSimplex d (κ - r), f (Fin.cons r ν') := by
  rw [← Finset.sum_sigma (Finset.range (κ + 1)) (fun r ↦ SparseGrid.smolyakSimplex d (κ - r))
    (fun p ↦ f (Fin.cons p.1 p.2))]
  refine Finset.sum_nbij' (fun ν ↦ ⟨ν 0, Fin.tail ν⟩) (fun p ↦ Fin.cons p.1 p.2)
    (fun ν hν ↦ ?_) (fun p hp ↦ ?_) (fun ν _ ↦ Fin.cons_self_tail ν)
    (fun ⟨r, ν'⟩ _ ↦ by dsimp only; rw [Fin.cons_zero, Fin.tail_cons])
    (fun ν _ ↦ congr_arg f (Fin.cons_self_tail ν).symm)
  · have hsum : ν 0 + ∑ j : Fin d, Fin.tail ν j ≤ κ := by
      simpa [Fin.sum_univ_succ, Fin.tail] using SparseGrid.mem_smolyakSimplex.mp hν
    rw [Finset.mem_sigma]; dsimp only
    exact ⟨Finset.mem_range.mpr (by omega), SparseGrid.mem_smolyakSimplex.mpr (by omega)⟩
  · obtain ⟨hr, hν'⟩ := Finset.mem_sigma.mp hp
    have hr_lt := Finset.mem_range.mp hr
    have hsum' := SparseGrid.mem_smolyakSimplex.mp hν'
    rw [SparseGrid.mem_smolyakSimplex, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

/-- Exact equivalence between the recursive sparse-grid count `smolyakGridCountAux d E` and the
direct simplex sum `∑ ν ∈ SparseGrid.smolyakSimplex d E, ∏ j : Fin d, smolyakDelta (ν j)`. -/
theorem smolyakGridCountAux_eq_sum_smolyakSimplex (d E : ℕ) :
    smolyakGridCountAux d E =
      ∑ ν ∈ SparseGrid.smolyakSimplex d E, ∏ j : Fin d, smolyakDelta (ν j) := by
  induction d generalizing E with
  | zero =>
    have h0 : SparseGrid.smolyakSimplex 0 E = {0} := by
      ext ν
      simp only [SparseGrid.mem_smolyakSimplex, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.zero_le, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim ν 0
    rw [smolyakGridCountAux, h0, Finset.sum_singleton]
    simp
  | succ d ih =>
    rw [smolyakGridCountAux, sum_smolyakSimplex_succ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ← ih]

/-- Direct simplex-sum formula for `smolyakGridCount d (E + 1)` over
`SparseGrid.smolyakSimplex d E`. -/
theorem smolyakGridCount_eq_sum_smolyakSimplex (d E : ℕ) :
    smolyakGridCount d (E + 1) =
      ∑ ν ∈ SparseGrid.smolyakSimplex d E, ∏ j : Fin d, smolyakDelta (ν j) :=
  smolyakGridCountAux_eq_sum_smolyakSimplex d E

/-- At level `L = 1` (excess budget `0`), the sparse grid consists of the single center point
`0`. -/
theorem smolyakGridCount_level_one (d : ℕ) : smolyakGridCount d 1 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change smolyakGridCountAux (d + 1) 0 = 1
    rw [smolyakGridCountAux, Finset.sum_range_one]
    simp only [Nat.sub_zero, smolyakDelta_zero, one_mul]
    exact ih

/-- At level `L = 2` (excess budget `1`), the sparse grid has exactly `2 * d + 1` collocation
points (one center plus two symmetric axial points per coordinate). -/
theorem smolyakGridCount_level_two (d : ℕ) : smolyakGridCount d 2 = 2 * d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h1 : smolyakGridCountAux d 0 = 1 := smolyakGridCount_level_one d
    change smolyakGridCountAux (d + 1) 1 = 2 * (d + 1) + 1
    rw [smolyakGridCountAux, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, smolyakDelta_zero, smolyakDelta_one, one_mul, h1]
    change smolyakGridCount d 2 + 2 * 1 = 2 * (d + 1) + 1
    rw [ih]
    omega

/-- Monotonicity of the sparse-grid count in the excess level `E`. -/
theorem smolyakGridCountAux_mono_right (d : ℕ) {E₁ E₂ : ℕ} (hE : E₁ ≤ E₂) :
    smolyakGridCountAux d E₁ ≤ smolyakGridCountAux d E₂ := by
  induction d generalizing E₁ E₂ with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [smolyakGridCountAux]
    calc
      ∑ e ∈ Finset.range (E₁ + 1), smolyakDelta e * smolyakGridCountAux d (E₁ - e)
          ≤ ∑ e ∈ Finset.range (E₁ + 1), smolyakDelta e * smolyakGridCountAux d (E₂ - e) := by
            refine Finset.sum_le_sum fun e _ ↦
              Nat.mul_le_mul_left _ (ih (Nat.sub_le_sub_right hE e))
      _ ≤ ∑ e ∈ Finset.range (E₂ + 1), smolyakDelta e * smolyakGridCountAux d (E₂ - e) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hE 1))

/-- Monotonicity of the sparse-grid count in the stochastic dimension `d`. -/
theorem smolyakGridCountAux_mono_left {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (E : ℕ) :
    smolyakGridCountAux d₁ E ≤ smolyakGridCountAux d₂ E := by
  induction hd with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    simp only [smolyakGridCountAux]
    have h0 : 0 ∈ Finset.range (E + 1) := Finset.mem_range.mpr (Nat.succ_pos E)
    have hle := Finset.single_le_sum (f := fun e ↦ smolyakDelta e * smolyakGridCountAux m (E - e))
      (fun _ _ ↦ Nat.zero_le _) h0
    simpa only [smolyakDelta_zero, one_mul, Nat.sub_zero] using hle

/-- Monotonicity of `smolyakGridCount` in stochastic dimension `d`. -/
theorem smolyakGridCount_mono_dim {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (L : ℕ) :
    smolyakGridCount d₁ L ≤ smolyakGridCount d₂ L := by
  cases L with
  | zero => exact le_rfl
  | succ E => exact smolyakGridCountAux_mono_left hd E

/-- Monotonicity of `smolyakGridCount` in sparse-grid level `L`. -/
theorem smolyakGridCount_mono_level (d : ℕ) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    smolyakGridCount d L₁ ≤ smolyakGridCount d L₂ := by
  cases L₁ with
  | zero => exact Nat.zero_le _
  | succ E₁ =>
    cases L₂ with
    | zero => omega
    | succ E₂ => exact smolyakGridCountAux_mono_right d (Nat.succ_le_succ_iff.mp hL)

/-! ### Exact closed-form recurrences for levels 3, 4, and 5 -/

/-- Exact level-3 (`E = 2`) Smolyak sparse-grid cardinality: `2 d^2 + 2 d + 1`. -/
theorem smolyakGridCount_level_three (d : ℕ) :
    smolyakGridCount d 3 = 2 * d ^ 2 + 2 * d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h0 : smolyakGridCountAux d 0 = 1 := smolyakGridCount_level_one d
    have h1 : smolyakGridCountAux d 1 = 2 * d + 1 := smolyakGridCount_level_two d
    change smolyakGridCountAux (d + 1) 2 = 2 * (d + 1) ^ 2 + 2 * (d + 1) + 1
    rw [smolyakGridCountAux, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl,
      smolyakDelta_zero, smolyakDelta_one, smolyakDelta_two, one_mul, h0, h1]
    change smolyakGridCount d 3 + 2 * (2 * d + 1) + 2 * 1 = 2 * (d + 1) ^ 2 + 2 * (d + 1) + 1
    rw [ih]
    ring

/-- Exact level-4 (`E = 3`) Smolyak sparse-grid cardinality:
`3 * smolyakGridCount d 4 = 4 d^3 + 6 d^2 + 14 d + 3`. -/
theorem three_mul_smolyakGridCount_level_four (d : ℕ) :
    3 * smolyakGridCount d 4 = 4 * d ^ 3 + 6 * d ^ 2 + 14 * d + 3 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h0 : smolyakGridCountAux d 0 = 1 := smolyakGridCount_level_one d
    have h1 : smolyakGridCountAux d 1 = 2 * d + 1 := smolyakGridCount_level_two d
    have h2 : smolyakGridCountAux d 2 = 2 * d ^ 2 + 2 * d + 1 := smolyakGridCount_level_three d
    have hstep : smolyakGridCount (d + 1) 4 =
        smolyakGridCount d 4 + 2 * smolyakGridCountAux d 2 + 2 * smolyakGridCountAux d 1 +
          4 * smolyakGridCountAux d 0 := by
      change smolyakGridCountAux (d + 1) 3 = _
      rw [smolyakGridCountAux, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
        smolyakDelta_zero, smolyakDelta_one, smolyakDelta_two, smolyakDelta_three, one_mul]
      rfl
    rw [hstep, h0, h1, h2]
    have hmul :
        3 * (smolyakGridCount d 4 + 2 * (2 * d ^ 2 + 2 * d + 1) + 2 * (2 * d + 1) + 4 * 1) =
          3 * smolyakGridCount d 4 +
            3 * (2 * (2 * d ^ 2 + 2 * d + 1) + 2 * (2 * d + 1) + 4 * 1) := by
      ring
    rw [hmul, ih]
    ring

/-- Exact level-5 (`E = 4`) Smolyak sparse-grid cardinality:
`3 * smolyakGridCount d 5 = 2 d^4 + 4 d^3 + 22 d^2 + 8 d + 3`. -/
theorem three_mul_smolyakGridCount_level_five (d : ℕ) :
    3 * smolyakGridCount d 5 = 2 * d ^ 4 + 4 * d ^ 3 + 22 * d ^ 2 + 8 * d + 3 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h0 : smolyakGridCountAux d 0 = 1 := smolyakGridCount_level_one d
    have h1 : smolyakGridCountAux d 1 = 2 * d + 1 := smolyakGridCount_level_two d
    have h2 : smolyakGridCountAux d 2 = 2 * d ^ 2 + 2 * d + 1 := smolyakGridCount_level_three d
    have h3 : 3 * smolyakGridCountAux d 3 = 4 * d ^ 3 + 6 * d ^ 2 + 14 * d + 3 :=
      three_mul_smolyakGridCount_level_four d
    have hstep : smolyakGridCount (d + 1) 5 =
        smolyakGridCount d 5 + 2 * smolyakGridCountAux d 3 + 2 * smolyakGridCountAux d 2 +
          4 * smolyakGridCountAux d 1 + 4 * smolyakGridCountAux d 0 := by
      change smolyakGridCountAux (d + 1) 4 = _
      rw [smolyakGridCountAux, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
        show 4 - 3 = 1 from rfl, smolyakDelta_zero, smolyakDelta_one, smolyakDelta_two,
        smolyakDelta_three, smolyakDelta_four, one_mul]
      rfl
    rw [hstep, h0, h1, h2]
    have hmul :
        3 * (smolyakGridCount d 5 + 2 * smolyakGridCountAux d 3 + 2 * (2 * d ^ 2 + 2 * d + 1) +
            4 * (2 * d + 1) + 4 * 1) =
          3 * smolyakGridCount d 5 + 2 * (3 * smolyakGridCountAux d 3) +
            3 * (2 * (2 * d ^ 2 + 2 * d + 1) + 4 * (2 * d + 1) + 4 * 1) := by
      ring
    rw [hmul, ih, h3]
    ring

/-! ### Exact verification of the Section 5 collocation point counts -/

/-- Section 5.1 (lines 296–297): the low-level sparse grid at dimension `d = 10`, level `L = 2`
used to compute the linear PC surrogate has exactly `21` collocation points. -/
theorem smolyakGridCount_d10_L2 : smolyakGridCount 10 2 = 21 := by
  rw [smolyakGridCount_level_two]

/-- Section 5.1 (line 296) and Section 5.2 (line 407): the full-dimensional reference sparse grid
at dimension `d = 10`, level `L = 5` requires exactly `8761` deterministic simulations. -/
theorem smolyakGridCount_d10_L5 : smolyakGridCount 10 5 = 8761 := by
  have h := three_mul_smolyakGridCount_level_five 10
  have hrhs : 2 * 10 ^ 4 + 4 * 10 ^ 3 + 22 * 10 ^ 2 + 8 * 10 + 3 = 26283 := by norm_num
  rw [hrhs] at h
  omega

/-- Section 5.2 (line 451): the reduced-dimension sparse grid per subdomain at dimension `r = 5`,
level `L = 5` requires exactly `781` deterministic simulations. -/
theorem smolyakGridCount_r5_L5 : smolyakGridCount 5 5 = 781 := by
  have h := three_mul_smolyakGridCount_level_five 5
  have hrhs : 2 * 5 ^ 4 + 4 * 5 ^ 3 + 22 * 5 ^ 2 + 8 * 5 + 3 = 2343 := by norm_num
  rw [hrhs] at h
  omega

/-- Section 5.2 (line 451): total Richards simulations across `4` subdomains (`4 × 781 = 3124`)
plus the `21` low-level basis-adaptation simulations (`3145`) remain strictly smaller than the
`8761` full-dimensional reference simulations. -/
theorem richards_four_subdomain_cost_lt_reference :
    4 * smolyakGridCount 5 5 = 3124 ∧
    4 * smolyakGridCount 5 5 + smolyakGridCount 10 2 < smolyakGridCount 10 5 := by
  rw [smolyakGridCount_r5_L5, smolyakGridCount_d10_L2, smolyakGridCount_d10_L5]
  norm_num

/-- Section 5.1 (line 296): reduced-dimension sparse grid per subdomain at dimension `r = 3`,
level `L = 5` requires `165` simulations (`4 × 165 = 660`, plus `21` exploration points = `681`,
an over `12×` reduction relative to the `8761` reference simulations). -/
theorem linear_four_subdomain_cost_lt_reference :
    smolyakGridCount 3 5 = 165 ∧
    4 * smolyakGridCount 3 5 + smolyakGridCount 10 2 < smolyakGridCount 10 5 := by
  have h35 : smolyakGridCount 3 5 = 165 := by
    have h := three_mul_smolyakGridCount_level_five 3
    have hrhs : 2 * 3 ^ 4 + 4 * 3 ^ 3 + 22 * 3 ^ 2 + 8 * 3 + 3 = 495 := by norm_num
    rw [hrhs] at h
    omega
  rw [h35, smolyakGridCount_d10_L2, smolyakGridCount_d10_L5]
  norm_num

/-! ### Canonical bridge to `SparseGrid.smolyakPointCount` -/

/-- For excess levels `e ≤ 3` (1D quadrature levels `1` through `4`), the paper's linear-growth
increments `smolyakDelta e` (`1, 2, 2, 4`) coincide with the canonical Clenshaw–Curtis
hierarchical increments `SparseGrid.clenshawCurtisDelta (e + 1)`. -/
theorem smolyakDelta_eq_clenshawCurtisDelta_succ_of_le_three {e : ℕ} (he : e ≤ 3) :
    smolyakDelta e = SparseGrid.clenshawCurtisDelta (e + 1) := by
  match e, he with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

private lemma two_mul_choose_two_add_self (d : ℕ) : 2 * Nat.choose d 2 + d = d ^ 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have h : 2 * (d + Nat.choose d 2) + (d + 1) = (2 * Nat.choose d 2 + d) + 2 * d + 1 := by ring
    rw [h, ih]; ring

private lemma three_mul_smolyakPointCount_three_right (d : ℕ) :
    3 * SparseGrid.smolyakPointCount d 3 = 4 * d ^ 3 + 6 * d ^ 2 + 14 * d + 3 := by
  have h6 : 6 * Nat.choose d 3 + 3 * d ^ 2 = d ^ 3 + 2 * d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.choose_succ_succ]
      have h : 6 * (Nat.choose d 2 + Nat.choose d 3) + 3 * (d + 1) ^ 2 =
          (6 * Nat.choose d 3 + 3 * d ^ 2) + 3 * (2 * Nat.choose d 2 + d) + 3 * d + 3 := by ring
      rw [h, ih, two_mul_choose_two_add_self]; ring
  rw [SparseGrid.smolyakPointCount_three_right]
  have hmul : 3 * (8 * Nat.choose d 3 + 6 * d ^ 2 + 2 * d + 1) =
      4 * (6 * Nat.choose d 3 + 3 * d ^ 2) + 6 * d ^ 2 + 6 * d + 3 := by ring
  rw [hmul, h6]; ring

/-- For every stochastic dimension `d` and sparse-grid level `1 ≤ L ≤ 4`, the paper's
linear-growth sparse-grid point count `smolyakGridCount d L` equals the canonical Clenshaw–Curtis
point count `SparseGrid.smolyakPointCount d (L - 1)`. -/
theorem smolyakGridCount_eq_smolyakPointCount_of_le_four (d : ℕ) {L : ℕ}
    (hL1 : 1 ≤ L) (hL4 : L ≤ 4) :
    smolyakGridCount d L = SparseGrid.smolyakPointCount d (L - 1) := by
  match L, hL1, hL4 with
  | 1, _, _ => rw [smolyakGridCount_level_one, SparseGrid.smolyakPointCount_zero_right]
  | 2, _, _ => rw [smolyakGridCount_level_two, SparseGrid.smolyakPointCount_one_right]
  | 3, _, _ => rw [smolyakGridCount_level_three, SparseGrid.smolyakPointCount_two_right]
  | 4, _, _ =>
    change smolyakGridCount d 4 = SparseGrid.smolyakPointCount d 3
    have hL := three_mul_smolyakGridCount_level_four d
    have hR := three_mul_smolyakPointCount_three_right d
    omega

/-- At dimension `d = 10` and level `L = 2` (excess `κ = 1`), the exploration grid count `21`
matches `SparseGrid.smolyakPointCount 10 1`. -/
theorem smolyakGridCount_d10_L2_eq_smolyakPointCount :
    smolyakGridCount 10 2 = SparseGrid.smolyakPointCount 10 1 :=
  smolyakGridCount_eq_smolyakPointCount_of_le_four 10 (by decide) (by decide)

private lemma three_mul_smolyakPointCount_four_right (d : ℕ) :
    3 * SparseGrid.smolyakPointCount d 4 = 2 * d ^ 4 + 4 * d ^ 3 + 22 * d ^ 2 + 20 * d + 3 := by
  induction d with
  | zero => rw [SparseGrid.smolyakPointCount_zero_left]; norm_num
  | succ d ih =>
    have h0 := SparseGrid.smolyakPointCount_zero_right d
    have h1 := SparseGrid.smolyakPointCount_one_right d
    have h2 := SparseGrid.smolyakPointCount_two_right d
    have h3 := three_mul_smolyakPointCount_three_right d
    have hd1 : SparseGrid.clenshawCurtisDelta 1 = 1 := by
      simp only [SparseGrid.clenshawCurtisDelta_def, SparseGrid.clenshawCurtisCount_def]
    have hd2 : SparseGrid.clenshawCurtisDelta 2 = 2 := by
      simp only [SparseGrid.clenshawCurtisDelta_def, SparseGrid.clenshawCurtisCount_def]
      norm_num
    have hd3 : SparseGrid.clenshawCurtisDelta 3 = 2 := by
      rw [SparseGrid.clenshawCurtisDelta_eq_of_three_le (by decide)]; decide
    have hd4 : SparseGrid.clenshawCurtisDelta 4 = 4 := by
      rw [SparseGrid.clenshawCurtisDelta_eq_of_three_le (by decide)]; decide
    have hd5 : SparseGrid.clenshawCurtisDelta 5 = 8 := by
      rw [SparseGrid.clenshawCurtisDelta_eq_of_three_le (by decide)]; decide
    have hstep : SparseGrid.smolyakPointCount (d + 1) 4 =
        SparseGrid.smolyakPointCount d 4 + 2 * SparseGrid.smolyakPointCount d 3 +
          2 * SparseGrid.smolyakPointCount d 2 + 4 * SparseGrid.smolyakPointCount d 1 +
          8 * SparseGrid.smolyakPointCount d 0 := by
      rw [SparseGrid.smolyakPointCount_succ_left, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      change SparseGrid.clenshawCurtisDelta 1 * SparseGrid.smolyakPointCount d 4 +
          SparseGrid.clenshawCurtisDelta 2 * SparseGrid.smolyakPointCount d 3 +
          SparseGrid.clenshawCurtisDelta 3 * SparseGrid.smolyakPointCount d 2 +
          SparseGrid.clenshawCurtisDelta 4 * SparseGrid.smolyakPointCount d 1 +
          SparseGrid.clenshawCurtisDelta 5 * SparseGrid.smolyakPointCount d 0 = _
      rw [hd1, hd2, hd3, hd4, hd5]
      ring
    rw [hstep, h0, h1, h2]
    have hmul :
        3 * (SparseGrid.smolyakPointCount d 4 + 2 * SparseGrid.smolyakPointCount d 3 +
            2 * (2 * d ^ 2 + 2 * d + 1) + 4 * (2 * d + 1) + 8 * 1) =
          3 * SparseGrid.smolyakPointCount d 4 + 2 * (3 * SparseGrid.smolyakPointCount d 3) +
            3 * (2 * (2 * d ^ 2 + 2 * d + 1) + 4 * (2 * d + 1) + 8 * 1) := by ring
    rw [hmul, ih, h3]; ring

/-- At dimension `d = 10` and level `L = 5` (excess `κ = 4`), the canonical Clenshaw–Curtis sparse
grid has `8801` points: at `e = 4`, Clenshaw–Curtis (`m_5 = 17`) adds `clenshawCurtisDelta 5 = 8`
new points per coordinate whereas the paper's linear-growth quadrature (`m_k = k`, sharing `0` on
odd levels so `m_5 = 5`) adds only `smolyakDelta 4 = 4`, accounting for `10 × (8 - 4) = 40` extra
points (`8761 + 40 = 8801`). -/
theorem smolyakPointCount_d10_L5 : SparseGrid.smolyakPointCount 10 4 = 8801 := by
  have h := three_mul_smolyakPointCount_four_right 10
  have hrhs : 2 * 10 ^ 4 + 4 * 10 ^ 3 + 22 * 10 ^ 2 + 20 * 10 + 3 = 26403 := by norm_num
  rw [hrhs] at h
  omega

/-- At dimension `d = 10` and level `L = 5` (`κ = 4`), the paper's linear-growth quadrature count
`8761` is strictly smaller than the Clenshaw–Curtis sparse-grid count `8801`. -/
theorem smolyakGridCount_d10_L5_lt_smolyakPointCount :
    smolyakGridCount 10 5 < SparseGrid.smolyakPointCount 10 4 := by
  rw [smolyakGridCount_d10_L5, smolyakPointCount_d10_L5]
  norm_num

end Papers.arxiv_2103_03316
