module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristina Dedndreaj, "Two extremal problems
   in the light of Lex graphs", arXiv:2106.15668, https://arxiv.org/abs/2106.15668. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Decompositions and Subsequent Decreasing Summation Parameters

This module formalizes the arithmetic foundations of Dedndreaj's study of extremal independent
sets via Lex graphs (`arXiv:2106.15668v2`), proved under standard Lean axioms.

## Main declarations

- `ceil_sub_half_eq`, `sub_ceil_sub_half_sub_eq_floor`, `nat_sub_ceil_eq_floor`: floor/ceiling
  reflection identities relating `⌈x - 1 / 2⌉` to `⌊x + 1 / 2⌋` and `n - ⌈n - 1 / 2 - y⌉` to
  `⌊1 / 2 + y⌋`.
- `erdosS`, `erdosT`, `isLeast_erdosS`, `erdosS_eq_int_ceil`: Erdős–Hanani triangular
  decomposition `m = s.choose 2 + t` (`0 < t ≤ s`) and its closed form.
- `complEdges`, `indepS`, `indepT`, `indepS_eq_nat_ceil`, `indepS_eq_int_ceil`: complementary
  edge count `n.choose 2 - m` and its Erdős–Hanani parameters.
- `IsSdsDecomp`, `existsUnique_sdsDecomp`, `sdsDepth`, `sdsLastTerm`, `sdsSeq`: subsequent
  decreasing summation decomposition `sds(m, n)` and explicit formulas for `k` and `p_k`.
- `complEdges_eq_sds_decomp`, `sds_choose_eq_erdos_of_lt`, `sds_choose_eq_erdos_of_eq`,
  `obs_one`, `obs_two`: exact arithmetic duality between `(k, p_k)` and `(s, t)` together with
  the equivalence characterizations of the boundary case `p_k = n - k`.

## Source correspondence

- `` (Remark 1), Eqs. `\eqref{secondin}`, `\eqref{sol}`, and Eq. (5) correspond to
  `erdosS`, `erdosT`, `isLeast_erdosS`, `erdosS_eq_int_ceil`, `indepS`, and `indepT`.
- `` (Lemma 1) and Eq. (12) correspond to `ceil_sub_half_eq`,
  `sub_ceil_sub_half_sub_eq_floor`, and `nat_sub_ceil_eq_floor`.
- `` (Lemma 2), `` (Definition 2), Eq. `\eqref{expansion1}`, and
  `` (Remark 2, Eqs. `\eqref{rightineq}`, `\eqref{secondsolution}`, and (9))
  correspond to `IsSdsDecomp`, `existsUnique_sdsDecomp`, `sdsDepth`, `sdsLastTerm`, `sdsSeq`,
  and `isSdsDecomp_sdsSeq`.
- Remark 3 (Eq. (17)) and Observations (1)–(2) correspond to `sds_choose_eq_erdos_of_eq`,
  `obs_one`, and `obs_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_15668

/-! ### Floor and ceiling reflection identities -/

/-- When the fractional part of `x` equals `1 / 2`, shifting by `-1 / 2` lands on an integer,
so `⌈x - 1 / 2⌉ = ⌊x + 1 / 2⌋ - 1`. -/
theorem ceil_sub_half_of_fract_eq_half {x : ℝ} (hx : Int.fract x = 1 / 2) :
    ⌈x - 1 / 2⌉ = ⌊x + 1 / 2⌋ - 1 := by
  have h1 : x - 1 / 2 = (⌊x⌋ : ℝ) := by
    have hf : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
    linarith
  have h2 : x + 1 / 2 = ((⌊x⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [h1, h2, Int.ceil_intCast, Int.floor_intCast]
  ring

/-- When the fractional part of `x` differs from `1 / 2`, we have `⌈x - 1 / 2⌉ = ⌊x + 1 / 2⌋`. -/
theorem ceil_sub_half_of_fract_ne_half {x : ℝ} (hx : Int.fract x ≠ 1 / 2) :
    ⌈x - 1 / 2⌉ = ⌊x + 1 / 2⌋ := by
  have hfx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfx1 : Int.fract x < 1 := Int.fract_lt_one x
  have hxf : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hc : ⌈x - 1 / 2⌉ = ⌊x⌋ := by
      rw [Int.ceil_eq_iff]
      constructor
      · conv_rhs => rw [hxf]
        linarith
      · conv_lhs => rw [hxf]
        linarith
    have hf : ⌊x + 1 / 2⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      constructor
      · conv_rhs => rw [hxf]
        linarith
      · conv_lhs => rw [hxf]
        linarith
    rw [hc, hf]
  · have hc : ⌈x - 1 / 2⌉ = ⌊x⌋ + 1 := by
      rw [Int.ceil_eq_iff]
      constructor
      · conv_rhs => rw [hxf]
        push_cast
        linarith
      · conv_lhs => rw [hxf]
        push_cast
        linarith
    have hf : ⌊x + 1 / 2⌋ = ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]
      constructor
      · conv_rhs => rw [hxf]
        push_cast
        linarith
      · conv_lhs => rw [hxf]
        push_cast
        linarith
    rw [hc, hf]

/-- General floor/ceiling identity relating `⌈x - 1 / 2⌉` to `⌊x + 1 / 2⌋` according to whether
the fractional part of `x` equals `1 / 2`. -/
theorem ceil_sub_half_eq (x : ℝ) :
    ⌈x - 1 / 2⌉ = if Int.fract x = 1 / 2 then ⌊x + 1 / 2⌋ - 1 else ⌊x + 1 / 2⌋ := by
  split_ifs with hx
  · exact ceil_sub_half_of_fract_eq_half hx
  · exact ceil_sub_half_of_fract_ne_half hx

/-- Reflection identity in `ℤ`: `n - ⌈n - 1 / 2 - y⌉ = ⌊1 / 2 + y⌋` for all `n : ℤ` and `y : ℝ`. -/
theorem sub_ceil_sub_half_sub_eq_floor (n : ℤ) (y : ℝ) :
    n - ⌈(n : ℝ) - 1 / 2 - y⌉ = ⌊1 / 2 + y⌋ := by
  have h : (n : ℝ) - 1 / 2 - y = -((1 / 2 + y) - n) := by ring
  rw [h, Int.ceil_neg]
  have hsub : ⌊1 / 2 + y - (n : ℝ)⌋ = ⌊1 / 2 + y⌋ - n := Int.floor_sub_intCast (1 / 2 + y) n
  linarith

/-- Reflection identity in `ℕ`: when `-(1 / 2 : ℝ) ≤ y`, `-1 < (n : ℝ) - 1 / 2 - y`, and
`Nat.ceil ((n : ℝ) - 1 / 2 - y) ≤ n`, we have
`n - Nat.ceil ((n : ℝ) - 1 / 2 - y) = Nat.floor (1 / 2 + y)`. -/
theorem nat_sub_ceil_eq_floor {n : ℕ} {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y)
    (hgt : -1 < (n : ℝ) - 1 / 2 - y)
    (hle : Nat.ceil ((n : ℝ) - 1 / 2 - y) ≤ n) :
    n - Nat.ceil ((n : ℝ) - 1 / 2 - y) = Nat.floor (1 / 2 + y) := by
  have hy0 : 0 ≤ 1 / 2 + y := by linarith
  have hcz : (Nat.ceil ((n : ℝ) - 1 / 2 - y) : ℤ) = ⌈(n : ℝ) - 1 / 2 - y⌉ :=
    Int.natCast_ceil_eq_ceil_of_neg_one_lt hgt
  have hfz : (Nat.floor (1 / 2 + y) : ℤ) = ⌊1 / 2 + y⌋ :=
    Int.natCast_floor_eq_floor hy0
  have hz : ((n - Nat.ceil ((n : ℝ) - 1 / 2 - y) : ℕ) : ℤ) = (Nat.floor (1 / 2 + y) : ℤ) := by
    rw [Int.ofNat_sub hle, hcz, hfz]
    exact sub_ceil_sub_half_sub_eq_floor (n : ℤ) y
  exact Int.ofNat.inj hz

/-! ### Erdős–Hanani triangular decomposition and closed form -/

/-- Discriminant radicand `1 / 4 + n^2 - n - 2 * m` appearing in independent-set bounds. -/
noncomputable def indepRadicand (n m : ℕ) : ℝ :=
  1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ)

theorem indepRadicand_def (n m : ℕ) :
    indepRadicand n m = 1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ) := rfl

/-- The Erdős–Hanani parameter `s(m)` defined by `⌈√(1 / 4 + 2 * m) - 1 / 2⌉₊`. -/
noncomputable def erdosS (m : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (1 / 4 + 2 * (m : ℝ)) - 1 / 2)

theorem erdosS_def (m : ℕ) :
    erdosS m = Nat.ceil (Real.sqrt (1 / 4 + 2 * (m : ℝ)) - 1 / 2) := rfl

/-- The Erdős–Hanani remainder `t(m) = m - s(m).choose 2`. -/
noncomputable def erdosT (m : ℕ) : ℕ :=
  m - (erdosS m).choose 2

theorem erdosT_def (m : ℕ) :
    erdosT m = m - (erdosS m).choose 2 := rfl

/-- Helper identity: `2 * s.choose 2 = s * (s - 1)`. -/
private theorem two_mul_choose_two (s : ℕ) : 2 * s.choose 2 = s * (s - 1) := by
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ s * (s - 1) := by
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (k + k - 1), ?_⟩; ring
    · refine ⟨(2 * k + 1) * k, ?_⟩; rw [Nat.add_sub_cancel]; ring
  exact Nat.mul_div_cancel' hdvd

/-- Helper identity: `2 * n.choose 2 = n^2 - n` in `ℝ`. -/
private theorem two_mul_choose_two_real (n : ℕ) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
  rcases n with _ | k
  · simp
  · have h2' : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
      rw [h2, Nat.add_sub_cancel]
    push_cast at h2'
    rw [h2']
    push_cast
    ring

/-- Helper identity: `s.choose 2 + s = (s + 1).choose 2`. -/
private theorem choose_two_add_self (s : ℕ) : s.choose 2 + s = (s + 1).choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Helper identity: `2 * (s.choose 2 + s) = s * (s + 1)`. -/
private theorem two_mul_choose_two_add_self (s : ℕ) :
    2 * (s.choose 2 + s) = s * (s + 1) := by
  rw [choose_two_add_self, two_mul_choose_two, Nat.add_sub_cancel]
  ring

@[simp] theorem erdosS_zero : erdosS 0 = 0 := by
  rw [erdosS_def]
  have h1 : (1 / 4 : ℝ) + 2 * ((0 : ℕ) : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [h1, Real.sqrt_sq (by norm_num), sub_self, Nat.ceil_zero]

@[simp] theorem erdosT_zero : erdosT 0 = 0 := by
  simp [erdosT_def]

/-- Nonnegativity of `√(1 / 4 + 2 * m) - 1 / 2`. -/
theorem erdosS_arg_nonneg (m : ℕ) :
    0 ≤ Real.sqrt (1 / 4 + 2 * (m : ℝ)) - 1 / 2 := by
  have h : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4 + 2 * (m : ℝ) := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  linarith [Real.le_sqrt_of_sq_le h]

/-- Integer ceiling formula: `(erdosS m : ℤ) = ⌈√(1 / 4 + 2 * m) - 1 / 2⌉` for all `m : ℕ`. -/
theorem erdosS_eq_int_ceil (m : ℕ) :
    (erdosS m : ℤ) = ⌈Real.sqrt (1 / 4 + 2 * (m : ℝ)) - 1 / 2⌉ :=
  Int.natCast_ceil_eq_ceil (erdosS_arg_nonneg m)

/-- Uniqueness of the Erdős–Hanani triangular decomposition `m = s.choose 2 + t` with
`0 < t ≤ s`. -/
theorem eq_of_choose_two_add_eq {m s₁ t₁ s₂ t₂ : ℕ}
    (hm₁ : m = s₁.choose 2 + t₁) (ht₁ : 0 < t₁) (hts₁ : t₁ ≤ s₁)
    (hm₂ : m = s₂.choose 2 + t₂) (ht₂ : 0 < t₂) (hts₂ : t₂ ≤ s₂) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have hlt : ∀ {a ta b tb : ℕ},
      a.choose 2 + ta = b.choose 2 + tb → 0 < ta → ta ≤ a → 0 < tb → tb ≤ b → a < b → False := by
    intro a ta b tb heq hta htas htb htbs hab
    have h1 : a + 1 ≤ b := hab
    have hc : (a + 1).choose 2 ≤ b.choose 2 := Nat.choose_le_choose 2 h1
    have hca : a.choose 2 + a = (a + 1).choose 2 := choose_two_add_self a
    omega
  rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
  · exfalso; exact hlt (hm₁.symm.trans hm₂) ht₁ hts₁ ht₂ hts₂ h12
  · exact ⟨rfl, by omega⟩
  · exfalso; exact hlt (hm₂.symm.trans hm₁) ht₂ hts₂ ht₁ hts₁ h21

/-- Characterization of `erdosS` via quadratic inequality: for all `m, s : ℕ`,
`erdosS m ≤ s ↔ 2 * m ≤ s * (s + 1)`. -/
theorem erdosS_le_iff {m s : ℕ} :
    erdosS m ≤ s ↔ 2 * m ≤ s * (s + 1) := by
  rw [erdosS_def, Nat.ceil_le]
  have hs_nonneg : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have h_iff1 : Real.sqrt (1 / 4 + 2 * (m : ℝ)) - 1 / 2 ≤ s ↔
      Real.sqrt (1 / 4 + 2 * (m : ℝ)) ≤ (s : ℝ) + 1 / 2 := by
    constructor <;> intro h <;> linarith
  rw [h_iff1, Real.sqrt_le_left (by positivity)]
  have hsq : ((s : ℝ) + 1 / 2) ^ 2 = (s : ℝ) * ((s : ℝ) + 1) + 1 / 4 := by ring
  rw [hsq]
  have h_iff2 : 1 / 4 + 2 * (m : ℝ) ≤ (s : ℝ) * ((s : ℝ) + 1) + 1 / 4 ↔
      ((2 * m : ℕ) : ℝ) ≤ ((s * (s + 1) : ℕ) : ℝ) := by
    push_cast
    constructor <;> intro h <;> linarith
  rw [h_iff2]
  exact Nat.cast_le

/-- Positivity of `erdosS m` for `1 ≤ m`. -/
theorem erdosS_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ erdosS m := by
  rw [erdosS_def, Nat.add_one_le_ceil_iff]
  simp only [Nat.cast_zero, sub_pos]
  have h : (1 / 2 : ℝ) ^ 2 < 1 / 4 + 2 * (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  exact (Real.lt_sqrt (by norm_num)).mpr h

/-- For `1 ≤ m`, `erdosS m` is the least positive integer `s` satisfying `2 * m ≤ s * (s + 1)`. -/
theorem isLeast_erdosS {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {s : ℕ | 1 ≤ s ∧ 2 * m ≤ s * (s + 1)} (erdosS m) := by
  refine ⟨⟨erdosS_pos hm, erdosS_le_iff.mp le_rfl⟩, ?_⟩
  rintro s ⟨_, hs⟩
  exact erdosS_le_iff.mpr hs

/-- Real-division version: for `1 ≤ m`, `erdosS m` is the least positive integer `s` satisfying
`(m : ℝ) ≤ (s : ℝ) * ((s : ℝ) + 1) / 2`. -/
theorem isLeast_erdosS_real {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {s : ℕ | 1 ≤ s ∧ (m : ℝ) ≤ (s : ℝ) * ((s : ℝ) + 1) / 2} (erdosS m) := by
  have heq : {s : ℕ | 1 ≤ s ∧ (m : ℝ) ≤ (s : ℝ) * ((s : ℝ) + 1) / 2} =
      {s : ℕ | 1 ≤ s ∧ 2 * m ≤ s * (s + 1)} := by
    ext s
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    have hcast : ((2 * m : ℕ) : ℝ) ≤ ((s * (s + 1) : ℕ) : ℝ) ↔ 2 * m ≤ s * (s + 1) :=
      Nat.cast_le
    rw [← hcast]
    push_cast
    constructor <;> intro h <;> linarith
  rw [heq]
  exact isLeast_erdosS hm

/-- Existence and specification of the Erdős–Hanani decomposition for `1 ≤ m`:
`0 < erdosT m`, `erdosT m ≤ erdosS m`, and `m = (erdosS m).choose 2 + erdosT m`. -/
theorem erdosS_spec {m : ℕ} (hm : 1 ≤ m) :
    0 < erdosT m ∧ erdosT m ≤ erdosS m ∧ m = (erdosS m).choose 2 + erdosT m := by
  have hs1 : 1 ≤ erdosS m := erdosS_pos hm
  have hupper : 2 * m ≤ erdosS m * (erdosS m + 1) := erdosS_le_iff.mp le_rfl
  have hlower : ¬ 2 * m ≤ (erdosS m - 1) * (erdosS m - 1 + 1) := by
    rw [← erdosS_le_iff]
    omega
  have hlt_choose : (erdosS m).choose 2 < m := by
    have h2 : 2 * (erdosS m).choose 2 = (erdosS m - 1) * (erdosS m - 1 + 1) := by
      rw [two_mul_choose_two]
      have : erdosS m - 1 + 1 = erdosS m := Nat.sub_add_cancel hs1
      rw [this, mul_comm]
    omega
  have hle_choose_add : m ≤ (erdosS m).choose 2 + erdosS m := by
    have h2 : 2 * ((erdosS m).choose 2 + erdosS m) = erdosS m * (erdosS m + 1) :=
      two_mul_choose_two_add_self (erdosS m)
    omega
  rw [erdosT_def]
  omega

/-- Converse identification: if `m = s.choose 2 + t` with `0 < t ≤ s`, then `1 ≤ m`,
`s = erdosS m`, and `t = erdosT m`. -/
theorem eq_erdosS_erdosT_of_decomp {m s t : ℕ}
    (hm : m = s.choose 2 + t) (ht : 0 < t) (hts : t ≤ s) :
    1 ≤ m ∧ s = erdosS m ∧ t = erdosT m := by
  have hm1 : 1 ≤ m := by omega
  have hspec := erdosS_spec hm1
  have hu := eq_of_choose_two_add_eq hm ht hts hspec.2.2 hspec.1 hspec.2.1
  exact ⟨hm1, hu.1, hu.2⟩

/-! ### Complementary edges and independent-set parameter `s` -/

/-- Number of edges in the complement of a graph on `n` vertices with `m` edges. -/
def complEdges (n m : ℕ) : ℕ :=
  n.choose 2 - m

theorem complEdges_def (n m : ℕ) : complEdges n m = n.choose 2 - m := rfl

/-- The Erdős–Hanani parameter `s` for the complementary edge count `n.choose 2 - m`. -/
noncomputable def indepS (n m : ℕ) : ℕ :=
  erdosS (complEdges n m)

theorem indepS_def (n m : ℕ) : indepS n m = erdosS (complEdges n m) := rfl

/-- The Erdős–Hanani remainder `t` for the complementary edge count `n.choose 2 - m`. -/
noncomputable def indepT (n m : ℕ) : ℕ :=
  erdosT (complEdges n m)

theorem indepT_def (n m : ℕ) : indepT n m = erdosT (complEdges n m) := rfl

/-- Algebraic identity relating `2 * (n.choose 2 - m)` to `n^2 - n - 2 * m` in `ℝ`
when `m ≤ n.choose 2`. -/
theorem two_mul_complEdges_cast {n m : ℕ} (hm : m ≤ n.choose 2) :
    1 / 4 + 2 * ((complEdges n m : ℕ) : ℝ) = indepRadicand n m := by
  rw [complEdges_def, indepRadicand_def, Nat.cast_sub hm]
  have h2c : 2 * (n.choose 2 : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := two_mul_choose_two_real n
  linarith

/-- Nonnegativity of `indepRadicand n m` when `m ≤ n.choose 2`. -/
theorem indepRadicand_nonneg {n m : ℕ} (hm : m ≤ n.choose 2) :
    0 ≤ indepRadicand n m := by
  rw [← two_mul_complEdges_cast hm]
  positivity

/-- Closed form for `indepS n m` in `ℕ` when `m ≤ n.choose 2`:
`indepS n m = Nat.ceil (-(1 / 2) + √(1 / 4 + n^2 - n - 2 * m))`. -/
theorem indepS_eq_nat_ceil {n m : ℕ} (hm : m ≤ n.choose 2) :
    indepS n m = Nat.ceil (-(1 / 2 : ℝ) + Real.sqrt (indepRadicand n m)) := by
  rw [indepS_def, erdosS_def, two_mul_complEdges_cast hm]
  ring_nf

/-- Closed form for `indepS n m` in `ℤ` when `m ≤ n.choose 2`:
`(indepS n m : ℤ) = ⌈-(1 / 2) + √(1 / 4 + n^2 - n - 2 * m)⌉`. -/
theorem indepS_eq_int_ceil {n m : ℕ} (hm : m ≤ n.choose 2) :
    (indepS n m : ℤ) = ⌈-(1 / 2 : ℝ) + Real.sqrt (indepRadicand n m)⌉ := by
  rw [indepS_def, erdosS_eq_int_ceil, two_mul_complEdges_cast hm]
  ring_nf

/-- For `m < n.choose 2`, `indepS n m` and `indepT n m` give the unique decomposition
`n.choose 2 - m = s.choose 2 + t` with `0 < t ≤ s`. -/
theorem indepS_spec {n m : ℕ} (hm : m < n.choose 2) :
    0 < indepT n m ∧ indepT n m ≤ indepS n m ∧
      complEdges n m = (indepS n m).choose 2 + indepT n m :=
  erdosS_spec (by rw [complEdges_def]; omega)

/-! ### Subsequent decreasing summation decomposition `sds(m, n)` -/

/-- Subsequent decreasing summation decomposition `sds(m, n)` of `m` with base `n` and depth `k`.
A 1-indexed sequence `{p_i}_{i=1}^k` is represented as `p : Fin k → ℕ` with `p ⟨j, hj⟩`
corresponding to `p_{j+1}`. -/
def IsSdsDecomp (m n k : ℕ) (p : Fin k → ℕ) : Prop :=
  (1 ≤ k ∧ k ≤ n - 1) ∧
  (∀ i : Fin k, 0 < p i) ∧
  (∀ i : Fin k, i.val + 1 < k → p i = n - (i.val + 1)) ∧
  (∀ hk : 0 < k, p ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ≠ n - k →
    1 ≤ p ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∧
      p ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ≤ n - k - 1) ∧
  ∑ i : Fin k, p i = m

/-- Equivalent formulation of `IsSdsDecomp` replacing condition (3) with the simpler last-term
bound `1 ≤ p_k ≤ n - k`. -/
theorem isSdsDecomp_iff_last_le (m n k : ℕ) (p : Fin k → ℕ) :
    IsSdsDecomp m n k p ↔
      (1 ≤ k ∧ k ≤ n - 1) ∧
      (∀ i : Fin k, 0 < p i) ∧
      (∀ i : Fin k, i.val + 1 < k → p i = n - (i.val + 1)) ∧
      (∀ hk : 0 < k, 1 ≤ p ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∧
        p ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ≤ n - k) ∧
      ∑ i : Fin k, p i = m := by
  unfold IsSdsDecomp
  constructor
  · rintro ⟨hk, hpos, hpref, hlast, hsum⟩
    refine ⟨hk, hpos, hpref, ?_, hsum⟩
    intro hk0
    by_cases heq : p ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ = n - k
    · exact ⟨hpos ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩, heq.le⟩
    · have h1 := hlast hk0 heq
      omega
  · rintro ⟨hk, hpos, hpref, hlast, hsum⟩
    refine ⟨hk, hpos, hpref, ?_, hsum⟩
    intro hk0 hne
    have h1 := hlast hk0
    omega

/-- Depth `k` of `sds(m, n)`: `⌈n - 1 / 2 - √(1 / 4 + n^2 - n - 2 * m)⌉₊`. -/
noncomputable def sdsDepth (m n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) - 1 / 2 - Real.sqrt (indepRadicand n m))

theorem sdsDepth_def (m n : ℕ) :
    sdsDepth m n = Nat.ceil ((n : ℝ) - 1 / 2 - Real.sqrt (indepRadicand n m)) := rfl

/-- Last term `p_k` of `sds(m, n)`: `m - (k - 1) * (2 * n - k) / 2`. -/
noncomputable def sdsLastTerm (m n : ℕ) : ℕ :=
  m - (sdsDepth m n - 1) * (2 * n - sdsDepth m n) / 2

theorem sdsLastTerm_def (m n : ℕ) :
    sdsLastTerm m n = m - (sdsDepth m n - 1) * (2 * n - sdsDepth m n) / 2 := rfl

/-- Explicit sequence `{p_i}_{i=1}^k` realizing `sds(m, n)`. -/
noncomputable def sdsSeq (m n : ℕ) (i : Fin (sdsDepth m n)) : ℕ :=
  if i.val + 1 < sdsDepth m n then n - (i.val + 1) else sdsLastTerm m n

theorem sdsSeq_def (m n : ℕ) (i : Fin (sdsDepth m n)) :
    sdsSeq m n i = if i.val + 1 < sdsDepth m n then n - (i.val + 1) else sdsLastTerm m n := rfl

/-- Closed form for the prefix sum `∑_{i=0}^{j-1} (n - (i + 1))` when `j ≤ n`. -/
theorem sum_range_sub_succ {n j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ Finset.range j, (n - (i + 1)) = j * (2 * n - (j + 1)) / 2 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le hj
    rw [Finset.sum_range_succ, ih hk]
    have h2 : ∀ a : ℕ, a ≤ n → 2 ∣ a * (2 * n - (a + 1)) := by
      intro a ha
      rcases Nat.even_or_odd a with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨q * (2 * n - (q + q + 1)), by ring⟩
      · have hodd : 2 ∣ 2 * n - (2 * q + 1 + 1) := ⟨n - (q + 1), by omega⟩
        rcases hodd with ⟨r, hr⟩
        exact ⟨(2 * q + 1) * r, by rw [hr]; ring⟩
    have hdvd1 := h2 k hk
    have hdvd2 := h2 (k + 1) hj
    have hmul : k * (2 * n - (k + 1)) + 2 * (n - (k + 1)) = (k + 1) * (2 * n - (k + 1 + 1)) := by
      zify [show k + 1 ≤ 2 * n by omega, show k + 1 + 1 ≤ 2 * n by omega, hj]
      ring
    omega

/-- Divisibility of `(k - 1) * (2 * n - k)` by `2` when `1 ≤ k ≤ n`. -/
theorem two_dvd_sds_prefix_mul {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    2 ∣ (k - 1) * (2 * n - k) := by
  rcases Nat.even_or_odd (k - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
  · refine ⟨q * (2 * n - k), ?_⟩
    rw [hq]
    ring
  · have h2 : 2 ∣ 2 * n - k := ⟨n - (q + 1), by omega⟩
    rcases h2 with ⟨r, hr⟩
    refine ⟨(k - 1) * r, ?_⟩
    rw [hr]
    ring

/-- Sum of the first `k - 1` terms equals `(k - 1) * (2 * n - k) / 2` when `1 ≤ k ≤ n`. -/
theorem sum_range_sub_succ_pred {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.range (k - 1), (n - (i + 1)) = (k - 1) * (2 * n - k) / 2 := by
  have h := sum_range_sub_succ (n := n) (j := k - 1) (by omega)
  have hk_add : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  rwa [hk_add] at h

/-- When `1 ≤ m` and `m ≤ n.choose 2`, necessarily `2 ≤ n`. -/
theorem two_le_of_one_le_le_choose_two {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    2 ≤ n := by
  by_contra hlt
  have hn1 : n ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;> simp at hmn <;> omega

/-- Helper identity relating `k * (2 * n - k - 1)` to `(k - 1) * (2 * n - k) + 2 * (n - k)`. -/
private theorem mul_two_mul_sub_sub_one_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k * (2 * n - k - 1) = (k - 1) * (2 * n - k) + 2 * (n - k) := by
  have hz : ((k * (2 * n - k - 1) : ℕ) : ℤ) =
      (((k - 1) * (2 * n - k) + 2 * (n - k) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1,
      Nat.cast_sub hkn, Nat.cast_sub (by omega : 1 ≤ 2 * n - k),
      Nat.cast_sub (by omega : k ≤ 2 * n)]
    push_cast
    ring
  exact Int.ofNat.inj hz

/-- Helper identity relating `(n - 1) * n - k * (2 * n - k - 1)` to `(n - k) * (n - k - 1)`. -/
private theorem sub_mul_two_mul_sub_sub_one_eq {n k : ℕ} (hn1 : 1 ≤ n) (hkn : k ≤ n) :
    (n - 1) * n - k * (2 * n - k - 1) = (n - k) * (n - k - 1) := by
  have hle : k * (2 * n - k - 1) ≤ (n - 1) * n := by
    have h1 : (k : ℤ) * (2 * (n : ℤ) - (k : ℤ) - 1) ≤ ((n : ℤ) - 1) * (n : ℤ) := by
      have hdiff : ((n : ℤ) - 1) * (n : ℤ) - (k : ℤ) * (2 * (n : ℤ) - (k : ℤ) - 1) =
          ((n : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ) - 1) := by ring
      have hnk : 0 ≤ ((n : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ) - 1) := by
        rcases eq_or_lt_of_le (show (k : ℤ) ≤ n by exact_mod_cast hkn) with heq | hlt
        · rw [heq]; norm_num
        · have h1' : (1 : ℤ) ≤ (n : ℤ) - (k : ℤ) := by omega
          nlinarith
      linarith
    zify [hn1, show 1 ≤ 2 * n - k by omega, show k ≤ 2 * n by omega]
    exact h1
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have h2k : 2 * k - k - 1 = k - 1 := by omega
    rw [h2k, Nat.sub_self, zero_mul, Nat.mul_comm, Nat.sub_self]
  · zify [hle, hn1, show 1 ≤ 2 * n - k by omega, show k ≤ 2 * n by omega,
      show 1 ≤ n - k by omega, hkn]
    ring

/-- Upper bound `indepRadicand n m < (n - 1 / 2)^2` when `1 ≤ m ≤ n.choose 2`. -/
theorem indepRadicand_lt_sq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    indepRadicand n m < ((n : ℝ) - 1 / 2) ^ 2 := by
  have hrad := two_mul_complEdges_cast hmn
  rw [← hrad]
  have hsq : ((n : ℝ) - 1 / 2) ^ 2 = (n : ℝ) ^ 2 - (n : ℝ) + 1 / 4 := by ring
  rw [hsq]
  have hcm : (complEdges n m : ℝ) < (n.choose 2 : ℝ) := by
    rw [complEdges_def, Nat.cast_sub hmn]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    linarith
  have h2c : 2 * (n.choose 2 : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := two_mul_choose_two_real n
  linarith

/-- Strict positivity of `(n : ℝ) - 1 / 2 - √(indepRadicand n m)` when `1 ≤ m ≤ n.choose 2`. -/
theorem sdsDepth_arg_pos {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    0 < (n : ℝ) - 1 / 2 - Real.sqrt (indepRadicand n m) := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hn_half : 0 ≤ (n : ℝ) - 1 / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hsq : Real.sqrt (indepRadicand n m) < (n : ℝ) - 1 / 2 :=
    (Real.sqrt_lt (indepRadicand_nonneg hmn) hn_half).mpr (indepRadicand_lt_sq hm1 hmn)
  linarith

/-- Strict lower bound `-1 < (n : ℝ) - 1 / 2 - √(indepRadicand n m)` for `1 ≤ n` and
`m ≤ n.choose 2`. -/
theorem neg_one_lt_sdsDepth_arg {n m : ℕ} (hn1 : 1 ≤ n) (hmn : m ≤ n.choose 2) :
    -1 < (n : ℝ) - 1 / 2 - Real.sqrt (indepRadicand n m) := by
  have hrad_nonneg : 0 ≤ indepRadicand n m := indepRadicand_nonneg hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hlt : indepRadicand n m < ((n : ℝ) + 1 / 2) ^ 2 := by
    rw [← two_mul_complEdges_cast hmn]
    have hcle : (complEdges n m : ℝ) ≤ n.choose 2 := Nat.cast_le.mpr (Nat.sub_le _ _)
    have h2c : 2 * (n.choose 2 : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := two_mul_choose_two_real n
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hsq : ((n : ℝ) + 1 / 2) ^ 2 = (n : ℝ) ^ 2 + (n : ℝ) + 1 / 4 := by ring
    linarith
  have hsqrt : Real.sqrt (indepRadicand n m) < (n : ℝ) + 1 / 2 :=
    (Real.sqrt_lt hrad_nonneg hn_pos.le).mpr hlt
  linarith

/-- Integer ceiling form of `sdsDepth m n` when `1 ≤ m` and `m ≤ n.choose 2`:
`(sdsDepth m n : ℤ) = ⌈(n : ℝ) - 1 / 2 - √(1 / 4 + n^2 - n - 2 * m)⌉`. -/
theorem sdsDepth_eq_int_ceil {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (sdsDepth m n : ℤ) = ⌈(n : ℝ) - 1 / 2 - Real.sqrt (indepRadicand n m)⌉ :=
  Int.natCast_ceil_eq_ceil (sdsDepth_arg_pos hm1 hmn).le

/-- Quadratic inequality characterization for `sdsDepth m n`: when `m ≤ n.choose 2`, `1 ≤ n`,
and `k ≤ n - 1`, we have `sdsDepth m n ≤ k ↔ 2 * m ≤ k * (2 * n - k - 1)`. -/
theorem sdsDepth_le_iff {m n k : ℕ} (hmn : m ≤ n.choose 2) (hn1 : 1 ≤ n) (hk : k ≤ n - 1) :
    sdsDepth m n ≤ k ↔ 2 * m ≤ k * (2 * n - k - 1) := by
  rw [sdsDepth_def, Nat.ceil_le]
  have hrad_nonneg : 0 ≤ indepRadicand n m := indepRadicand_nonneg hmn
  have hnk : 0 ≤ (n : ℝ) - (k : ℝ) - 1 / 2 := by
    have hkr : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : k + 1 ≤ n := by omega
      have : ((k + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr this
      push_cast at this
      linarith
    linarith
  have h1 : (n : ℝ) - 1 / 2 - Real.sqrt (indepRadicand n m) ≤ (k : ℝ) ↔
      (n : ℝ) - (k : ℝ) - 1 / 2 ≤ Real.sqrt (indepRadicand n m) := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.le_sqrt hnk hrad_nonneg, indepRadicand_def]
  have hsq : ((n : ℝ) - (k : ℝ) - 1 / 2) ^ 2 =
      (n : ℝ) ^ 2 - (n : ℝ) + 1 / 4 - ((k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1)) := by ring
  rw [hsq]
  have hcast : ((2 * m : ℕ) : ℝ) ≤ ((k * (2 * n - k - 1) : ℕ) : ℝ) ↔
      2 * m ≤ k * (2 * n - k - 1) := Nat.cast_le
  have h_real_nat :
      (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) = ((k * (2 * n - k - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * n - k),
      Nat.cast_sub (by omega : k ≤ 2 * n)]
    push_cast
    ring
  rw [h_real_nat, ← hcast]
  push_cast
  constructor <;> intro h <;> linarith

/-- Bounds `1 ≤ sdsDepth m n ≤ n - 1` when `1 ≤ m` and `m ≤ n.choose 2`. -/
theorem sdsDepth_bounds {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    1 ≤ sdsDepth m n ∧ sdsDepth m n ≤ n - 1 := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have h1 : 1 ≤ sdsDepth m n := by
    rw [sdsDepth_def, Nat.one_le_ceil_iff]
    exact sdsDepth_arg_pos hm1 hmn
  have h2 : sdsDepth m n ≤ n - 1 := by
    rw [sdsDepth_le_iff hmn (by omega) le_rfl]
    have hmul : (n - 1) * (2 * n - (n - 1) - 1) = n * (n - 1) := by
      have : 2 * n - (n - 1) - 1 = n := by omega
      rw [this, mul_comm]
    rw [hmul, ← two_mul_choose_two]
    exact Nat.mul_le_mul_left 2 hmn
  exact ⟨h1, h2⟩

/-- Reflection identity in `ℕ` for `sdsDepth`: when `1 ≤ m ≤ n.choose 2`,
`n - sdsDepth m n = Nat.floor (1 / 2 + √(1 / 4 + n^2 - n - 2 * m))`. -/
theorem nat_sub_sdsDepth_eq_floor {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    n - sdsDepth m n = Nat.floor (1 / 2 + Real.sqrt (indepRadicand n m)) := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hbounds := sdsDepth_bounds hm1 hmn
  rw [sdsDepth_def]
  refine nat_sub_ceil_eq_floor ?_ ?_ ?_
  · have : 0 ≤ Real.sqrt (indepRadicand n m) := Real.sqrt_nonneg _
    linarith
  · exact neg_one_lt_sdsDepth_arg (by omega) hmn
  · exact hbounds.2.trans (Nat.sub_le n 1)

/-- Least-element characterization of `sdsDepth m n` for `1 ≤ m ≤ n.choose 2`: `sdsDepth m n`
is the least element of `Finset.Icc 1 (n - 1)` satisfying `2 * m ≤ k * (2 * n - k - 1)`. -/
theorem isLeast_sdsDepth {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    IsLeast {k : ℕ | k ∈ Finset.Icc 1 (n - 1) ∧ 2 * m ≤ k * (2 * n - k - 1)} (sdsDepth m n) := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := sdsDepth_bounds hm1 hmn
  refine ⟨⟨Finset.mem_Icc.mpr hb, (sdsDepth_le_iff hmn (by omega) hb.2).mp le_rfl⟩, ?_⟩
  rintro k ⟨hk_mem, hk_ineq⟩
  have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk_mem).2
  exact (sdsDepth_le_iff hmn (by omega) hkn).mpr hk_ineq

/-- Real-division least-element characterization of `sdsDepth m n`. -/
theorem isLeast_sdsDepth_real {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    IsLeast {k : ℕ | k ∈ Finset.Icc 1 (n - 1) ∧
      (m : ℝ) ≤ (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) / 2} (sdsDepth m n) := by
  have heq : {k : ℕ | k ∈ Finset.Icc 1 (n - 1) ∧
      (m : ℝ) ≤ (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) / 2} =
      {k : ℕ | k ∈ Finset.Icc 1 (n - 1) ∧ 2 * m ≤ k * (2 * n - k - 1)} := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_Icc, and_congr_right_iff]
    rintro ⟨_, hkn⟩
    have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
    have hcast : ((2 * m : ℕ) : ℝ) ≤ ((k * (2 * n - k - 1) : ℕ) : ℝ) ↔
        2 * m ≤ k * (2 * n - k - 1) := Nat.cast_le
    have h_real_nat :
        (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) = ((k * (2 * n - k - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * n - k),
        Nat.cast_sub (by omega : k ≤ 2 * n)]
      push_cast
      ring
    rw [h_real_nat, ← hcast]
    push_cast
    constructor <;> intro h <;> linarith
  rw [heq]
  exact isLeast_sdsDepth hm1 hmn

/-- Prefix sum strictly below `m` and bounds on `sdsLastTerm m n`. -/
theorem sdsLastTerm_bounds {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (sdsDepth m n - 1) * (2 * n - sdsDepth m n) / 2 < m ∧
      1 ≤ sdsLastTerm m n ∧ sdsLastTerm m n ≤ n - sdsDepth m n := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := sdsDepth_bounds hm1 hmn
  set k := sdsDepth m n
  have hupper : 2 * m ≤ k * (2 * n - k - 1) := (sdsDepth_le_iff hmn (by omega) hb.2).mp le_rfl
  have hk_pred_le : k - 1 ≤ n - 1 := by omega
  have hlower : ¬ 2 * m ≤ (k - 1) * (2 * n - (k - 1) - 1) := by
    rw [← sdsDepth_le_iff hmn (by omega) hk_pred_le]
    omega
  have hdvd : 2 ∣ (k - 1) * (2 * n - k) := two_dvd_sds_prefix_mul hb.1 (by omega)
  have h2_eq : 2 * n - (k - 1) - 1 = 2 * n - k := by omega
  rw [h2_eq] at hlower
  have h_pref_2 : 2 * ((k - 1) * (2 * n - k) / 2) = (k - 1) * (2 * n - k) :=
    Nat.mul_div_cancel' hdvd
  have hlt : (k - 1) * (2 * n - k) / 2 < m := by omega
  have h_diff := mul_two_mul_sub_sub_one_eq hb.1 (show k ≤ n by omega)
  have hle_m : m ≤ (k - 1) * (2 * n - k) / 2 + (n - k) := by omega
  rw [sdsLastTerm_def]
  exact ⟨hlt, by change 1 ≤ m - (k - 1) * (2 * n - k) / 2; omega,
    by change m - (k - 1) * (2 * n - k) / 2 ≤ n - k; omega⟩

/-- Prefix-sum subtraction formula for `sdsLastTerm m n` when `1 ≤ m ≤ n.choose 2`:
`sdsLastTerm m n = m - ∑ i ∈ Finset.range (sdsDepth m n - 1), (n - (i + 1))`. -/
theorem sdsLastTerm_eq_sub_sum {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    sdsLastTerm m n = m - ∑ i ∈ Finset.range (sdsDepth m n - 1), (n - (i + 1)) := by
  have hb := sdsDepth_bounds hm1 hmn
  rw [sdsLastTerm_def, sum_range_sub_succ_pred hb.1 (hb.2.trans (Nat.sub_le n 1))]

/-- Real-division equality for `sdsLastTerm m n`. -/
theorem sdsLastTerm_cast {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (sdsLastTerm m n : ℝ) =
      (m : ℝ) - ((sdsDepth m n : ℝ) - 1) * (2 * (n : ℝ) - (sdsDepth m n : ℝ)) / 2 := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := sdsDepth_bounds hm1 hmn
  have hbounds := sdsLastTerm_bounds hm1 hmn
  have hdvd : 2 ∣ (sdsDepth m n - 1) * (2 * n - sdsDepth m n) :=
    two_dvd_sds_prefix_mul hb.1 (by omega)
  rw [sdsLastTerm_def, Nat.cast_sub hbounds.1.le]
  rcases hdvd with ⟨q, hq⟩
  have hq2 : (sdsDepth m n - 1) * (2 * n - sdsDepth m n) / 2 = q := by
    rw [hq, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hq2]
  have hqr : (2 : ℝ) * (q : ℝ) = ((sdsDepth m n : ℝ) - 1) * (2 * (n : ℝ) - (sdsDepth m n : ℝ)) := by
    have hq' := congrArg (Nat.cast (R := ℝ)) hq
    rw [Nat.cast_mul, Nat.cast_sub hb.1, Nat.cast_sub (by omega : sdsDepth m n ≤ 2 * n)] at hq'
    push_cast at hq'
    linarith
  linarith

/-- Helper splitting a `Fin (a + 1)` sum into `Finset.range a` plus the last element. -/
private theorem sum_fin_succ_eq_sum_range_add_last (a : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin (a + 1), f i.val) = (∑ i ∈ Finset.range a, f i) + f a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have hcast : (∑ x : Fin (a + 1), f x.castSucc.val) = ∑ x : Fin (a + 1), f x.val := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Fin.val_castSucc]
    rw [hcast, ih, Finset.sum_range_succ, add_assoc]

/-- Sum of `sdsSeq m n` equals `m` when `1 ≤ m ≤ n.choose 2`. -/
theorem sum_sdsSeq {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    ∑ i : Fin (sdsDepth m n), sdsSeq m n i = m := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := sdsDepth_bounds hm1 hmn
  have hbounds := sdsLastTerm_bounds hm1 hmn
  set k := sdsDepth m n
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hb.1).symm
  have hsplit : ∑ i : Fin k, sdsSeq m n i =
      (∑ i ∈ Finset.range (k - 1), (n - (i + 1))) + sdsLastTerm m n := by
    let f : ℕ → ℕ := fun j => if j + 1 < k then n - (j + 1) else sdsLastTerm m n
    have heq_f : ∀ i : Fin k, sdsSeq m n i = f i.val := fun i => rfl
    have heq_sum : ∑ i : Fin k, sdsSeq m n i =
        ∑ i : Fin ((k - 1) + 1), f i.val := by
      refine Fintype.sum_equiv (finCongr hk_eq) _ _ ?_
      intro i
      rw [heq_f]
      rfl
    rw [heq_sum, sum_fin_succ_eq_sum_range_add_last]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro j hj
      have hjlt : j < k - 1 := Finset.mem_range.mp hj
      dsimp [f]
      split_ifs with hlt
      · rfl
      · exact absurd (by omega : j + 1 < k) hlt
    · dsimp [f]
      split_ifs with hlt
      · exact absurd hlt (by omega)
      · rfl
  rw [hsplit, sum_range_sub_succ_pred hb.1 (by omega), sdsLastTerm_def]
  exact Nat.add_sub_of_le hbounds.1.le

/-- `sdsSeq m n` satisfies `IsSdsDecomp m n (sdsDepth m n) (sdsSeq m n)` for
`1 ≤ m ≤ n.choose 2`. -/
theorem isSdsDecomp_sdsSeq {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    IsSdsDecomp m n (sdsDepth m n) (sdsSeq m n) := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := sdsDepth_bounds hm1 hmn
  have hlast := sdsLastTerm_bounds hm1 hmn
  rw [isSdsDecomp_iff_last_le]
  refine ⟨hb, ?_, ?_, ?_, sum_sdsSeq hm1 hmn⟩
  · intro i
    rw [sdsSeq_def]
    split_ifs with hi
    · omega
    · exact hlast.2.1
  · intro i hi
    rw [sdsSeq_def]
    exact ite_eq_left_iff.mpr fun h => absurd hi h
  · intro hk0
    have hval : sdsSeq m n ⟨sdsDepth m n - 1, Nat.sub_lt hk0 zero_lt_one⟩ = sdsLastTerm m n := by
      rw [sdsSeq_def]
      exact ite_eq_right_iff.mpr fun h => absurd h (by
        change ¬ (sdsDepth m n - 1 + 1 < sdsDepth m n)
        omega)
    rw [hval]
    exact ⟨hlast.2.1, hlast.2.2⟩

/-- Any `IsSdsDecomp m n k p` forces `k = sdsDepth m n` and `p i = sdsSeq m n i`. -/
theorem eq_sdsDepth_sdsSeq_of_isSdsDecomp {m n k : ℕ} {p : Fin k → ℕ}
    (h : IsSdsDecomp m n k p) :
    ∃ hk : k = sdsDepth m n, ∀ i : Fin k, p i = sdsSeq m n (Fin.cast hk i) := by
  have h' := (isSdsDecomp_iff_last_le m n k p).mp h
  rcases h' with ⟨⟨hk1, hkn⟩, _, hpref, hlast, hsum⟩
  have hn1 : 1 ≤ n := by omega
  have hk_le_n : k ≤ n := by omega
  have hsum_split : ∑ i : Fin k, p i =
      (∑ i ∈ Finset.range (k - 1), (n - (i + 1))) + p ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    let f : ℕ → ℕ := fun j => if hj : j < k then p ⟨j, hj⟩ else 0
    have heq_sum : ∑ i : Fin k, p i = ∑ i : Fin ((k - 1) + 1), f i.val := by
      refine Fintype.sum_equiv (finCongr hk_eq) _ _ ?_
      intro i
      dsimp [f]
      have hi : i.val < k := i.isLt
      exact (dite_eq_left_iff.mpr (fun hnot => absurd hi hnot)).symm
    rw [heq_sum, sum_fin_succ_eq_sum_range_add_last]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro j hj
      have hjlt : j < k - 1 := Finset.mem_range.mp hj
      dsimp [f]
      have hjk : j < k := by omega
      have hd : (if hj : j < k then p ⟨j, hj⟩ else 0) = p ⟨j, hjk⟩ := by
        split_ifs
        rfl
      rw [hd]
      exact hpref ⟨j, hjk⟩ (by simp; omega)
    · dsimp [f]
      have hklt : k - 1 < k := Nat.sub_lt hk1 zero_lt_one
      split_ifs
      rfl
  have hm_eq : m = (k - 1) * (2 * n - k) / 2 + p ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ := by
    rw [← hsum, hsum_split, sum_range_sub_succ_pred hk1 hk_le_n]
  have hpk := hlast hk1
  have hm1 : 1 ≤ m := by omega
  have hdvd : 2 ∣ (k - 1) * (2 * n - k) := two_dvd_sds_prefix_mul hk1 hk_le_n
  have h_pref_2 : 2 * ((k - 1) * (2 * n - k) / 2) = (k - 1) * (2 * n - k) :=
    Nat.mul_div_cancel' hdvd
  have h_diff : k * (2 * n - k - 1) = (k - 1) * (2 * n - k) + 2 * (n - k) :=
    mul_two_mul_sub_sub_one_eq hk1 hk_le_n
  have hmn : m ≤ n.choose 2 := by
    have hbound : k * (2 * n - k - 1) ≤ (n - 1) * n := by
      have hpos : k * (2 * n - k - 1) + (n - k) * (n - k - 1) = (n - 1) * n := by
        rcases eq_or_lt_of_le hk_le_n with rfl | hlt
        · have h2k : 2 * k - k - 1 = k - 1 := by omega
          rw [h2k, Nat.sub_self, zero_mul, add_zero, Nat.mul_comm]
        · zify [hn1, hk_le_n, show 1 ≤ 2 * n - k by omega, show k ≤ 2 * n by omega,
            show 1 ≤ n - k by omega]
          ring
      omega
    have h2c : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
    have hle_pk : p ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ ≤ n - k := hpk.2
    have h2m_mul : 2 * m = (k - 1) * (2 * n - k) + 2 * p ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ := by
      rw [hm_eq, mul_add, h_pref_2]
    have h2_le : 2 * m ≤ k * (2 * n - k - 1) := by
      rw [h2m_mul, h_diff]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hle_pk) _
    have h2_le' : 2 * m ≤ (n - 1) * n := h2_le.trans hbound
    have h2c' : 2 * n.choose 2 = (n - 1) * n := by rw [h2c, Nat.mul_comm]
    omega
  have hk_min : sdsDepth m n = k := by
    have hleast := isLeast_sdsDepth hm1 hmn
    have h2m : 2 * m ≤ k * (2 * n - k - 1) := by omega
    have hk_le : sdsDepth m n ≤ k := hleast.2 ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, h2m⟩
    have hle_k : k ≤ sdsDepth m n := by
      by_contra hlt
      have hsds : sdsDepth m n ≤ k - 1 := by omega
      have h2m_sds : 2 * m ≤ (k - 1) * (2 * n - (k - 1) - 1) := by
        have h2m' : 2 * m ≤ sdsDepth m n * (2 * n - sdsDepth m n - 1) := hleast.1.2
        have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n - 1 →
            a * (2 * n - a - 1) ≤ b * (2 * n - b - 1) := by
          intro a b hab hb
          have h1 : (a : ℤ) * (2 * (n : ℤ) - (a : ℤ) - 1) ≤
              (b : ℤ) * (2 * (n : ℤ) - (b : ℤ) - 1) := by
            have hd : (b : ℤ) * (2 * (n : ℤ) - (b : ℤ) - 1) -
                (a : ℤ) * (2 * (n : ℤ) - (a : ℤ) - 1) =
                ((b : ℤ) - (a : ℤ)) * (2 * (n : ℤ) - (a : ℤ) - (b : ℤ) - 1) := by ring
            have hba : 0 ≤ (b : ℤ) - (a : ℤ) := by
              have : (a : ℤ) ≤ b := Nat.cast_le.mpr hab
              linarith
            have h2n : 0 ≤ 2 * (n : ℤ) - (a : ℤ) - (b : ℤ) - 1 := by
              have ha1 : (a : ℤ) ≤ n - 1 := by
                have : a + 1 ≤ n := by omega
                have : ((a + 1 : ℕ) : ℤ) ≤ n := Nat.cast_le.mpr this
                push_cast at this
                linarith
              have hb1 : (b : ℤ) ≤ n - 1 := by
                have : b + 1 ≤ n := by omega
                have : ((b + 1 : ℕ) : ℤ) ≤ n := Nat.cast_le.mpr this
                push_cast at this
                linarith
              linarith
            nlinarith
          have h2 : ((a * (2 * n - a - 1) : ℕ) : ℤ) ≤ ((b * (2 * n - b - 1) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub (by omega : 1 ≤ 2 * n - a), Nat.cast_sub (by omega : a ≤ 2 * n),
              Nat.cast_sub (by omega : 1 ≤ 2 * n - b), Nat.cast_sub (by omega : b ≤ 2 * n)]
            push_cast
            exact h1
          exact Nat.cast_le.mp h2
        exact h2m'.trans (hmono _ _ hsds (by omega))
      have h2_eq : 2 * n - (k - 1) - 1 = 2 * n - k := by omega
      rw [h2_eq] at h2m_sds
      omega
    exact le_antisymm hk_le hle_k
  refine ⟨hk_min.symm, ?_⟩
  intro i
  rw [sdsSeq_def]
  split_ifs with hi
  · exact hpref i (by simpa [← hk_min] using hi)
  · have hi_val : i.val = k - 1 := by
      have hi_lt : i.val < k := i.isLt
      have hi_ge : ¬ i.val + 1 < k := by
        intro hlt
        exact hi (by simpa [← hk_min] using hlt)
      omega
    have hi_eq : i = ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ := Fin.ext hi_val
    rw [hi_eq, sdsLastTerm_def]
    simp_rw [hk_min]
    have hp_eq : p ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ = m - (k - 1) * (2 * n - k) / 2 := by
      omega
    exact hp_eq

/-- Uniqueness and existence of `sds(m, n)` for `1 ≤ m ≤ n.choose 2`, expressed over the
sigma type `Σ k : ℕ, Fin k → ℕ`. -/
theorem existsUnique_sdsDecomp {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    ∃! kp : Σ k : ℕ, Fin k → ℕ, IsSdsDecomp m n kp.1 kp.2 := by
  refine ⟨⟨sdsDepth m n, sdsSeq m n⟩, isSdsDecomp_sdsSeq hm1 hmn, ?_⟩
  rintro ⟨k, p⟩ hp
  rcases eq_sdsDepth_sdsSeq_of_isSdsDecomp hp with ⟨hk, hseq⟩
  cases hk
  congr 1
  funext i
  exact hseq i

/-! ### Duality between `(k, p_k)` and `(s, t)`, Remark 3, and Observations (1)–(2) -/

/-- Exact edge-count duality identity for `1 ≤ m ≤ n.choose 2`:
`n.choose 2 - m = (n - sdsDepth m n).choose 2 + (n - sdsDepth m n - sdsLastTerm m n)`. -/
theorem complEdges_eq_sds_decomp {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    complEdges n m = (n - sdsDepth m n).choose 2 + (n - sdsDepth m n - sdsLastTerm m n) := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := sdsDepth_bounds hm1 hmn
  have hlast := sdsLastTerm_bounds hm1 hmn
  set k := sdsDepth m n
  set pk := sdsLastTerm m n
  have hdvd_n : 2 ∣ n * (n - 1) := by
    have := two_dvd_sds_prefix_mul (n := n) (k := n) (by omega) le_rfl
    have h2 : 2 * n - n = n := by omega
    rwa [h2, mul_comm] at this
  have hdvd_nk : 2 ∣ (n - k) * (n - k - 1) := by
    rcases le_or_gt 1 (n - k) with h1 | h0
    · have := two_dvd_sds_prefix_mul (n := n - k) (k := n - k) h1 le_rfl
      have h2 : 2 * (n - k) - (n - k) = n - k := by omega
      rwa [h2, mul_comm] at this
    · have : n - k = 0 := by omega
      simp [this]
  have hdvd_pref : 2 ∣ (k - 1) * (2 * n - k) := two_dvd_sds_prefix_mul hb.1 (by omega)
  have h_pref_2 : 2 * ((k - 1) * (2 * n - k) / 2) = (k - 1) * (2 * n - k) :=
    Nat.mul_div_cancel' hdvd_pref
  have hm_eq : 2 * m = (k - 1) * (2 * n - k) + 2 * pk := by
    have hpk_def : pk = m - (k - 1) * (2 * n - k) / 2 := rfl
    have hlt := hlast.1
    omega
  rw [complEdges_def, Nat.choose_two_right, Nat.choose_two_right]
  have hmul : 2 * (n * (n - 1) / 2 - m) =
      2 * ((n - k) * (n - k - 1) / 2 + (n - k - pk)) := by
    have hmn' : m ≤ n * (n - 1) / 2 := by rwa [← Nat.choose_two_right]
    rcases hdvd_n with ⟨q1, hq1⟩
    rcases hdvd_nk with ⟨q2, hq2⟩
    have hq1_div : n * (n - 1) / 2 = q1 := by
      rw [hq1, Nat.mul_div_cancel_left _ (by norm_num)]
    have hq2_div : (n - k) * (n - k - 1) / 2 = q2 := by
      rw [hq2, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hq1_div, hq2_div]
    have hz : ((2 * (q1 - m) : ℕ) : ℤ) = ((2 * (q2 + (n - k - pk)) : ℕ) : ℤ) := by
      have hq1z : 2 * (q1 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        zify [show 1 ≤ n by omega] at hq1
        exact hq1.symm
      have hq2z : 2 * (q2 : ℤ) = ((n : ℤ) - k) * ((n : ℤ) - k - 1) := by
        rcases le_or_gt 1 (n - k) with h1 | h0
        · zify [h1, show k ≤ n by omega] at hq2
          exact hq2.symm
        · have hnk0 : n - k = 0 := by omega
          have hn_eq_k : (n : ℤ) = k := by omega
          rw [hnk0, zero_mul] at hq2
          have hq2_0 : q2 = 0 := by omega
          simp [hq2_0, hn_eq_k]
      have hm_z : 2 * (m : ℤ) = ((k : ℤ) - 1) * (2 * (n : ℤ) - (k : ℤ)) + 2 * (pk : ℤ) := by
        zify [hb.1, show k ≤ 2 * n by omega] at hm_eq
        exact hm_eq
      zify [show m ≤ q1 by rwa [← hq1_div], hlast.2.2, show k ≤ n by omega]
      linarith
    exact Int.ofNat.inj hz
  omega

/-- Case A of the `(k, p_k) ↔ (s, t)` bridge: when `1 ≤ m < n.choose 2` and
`sdsLastTerm m n < n - sdsDepth m n`, we have `indepS n m = n - sdsDepth m n` and
`indepT n m = n - sdsDepth m n - sdsLastTerm m n`. -/
theorem indepS_indepT_of_lt {m n : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < n.choose 2)
    (hpk : sdsLastTerm m n < n - sdsDepth m n) :
    indepS n m = n - sdsDepth m n ∧ indepT n m = n - sdsDepth m n - sdsLastTerm m n := by
  have heq := complEdges_eq_sds_decomp hm1 hm_lt.le
  have ht_pos : 0 < n - sdsDepth m n - sdsLastTerm m n := by omega
  have ht_le : n - sdsDepth m n - sdsLastTerm m n ≤ n - sdsDepth m n := Nat.sub_le _ _
  have hid := eq_erdosS_erdosT_of_decomp heq ht_pos ht_le
  exact ⟨hid.2.1.symm, hid.2.2.symm⟩

/-- Binomial-sum identity in the interior case `sdsLastTerm m n < n - sdsDepth m n`: for any
`r : ℕ`, `(n - k - p_k).choose (r - 1) + (n - k).choose r` coincides with
`(indepT n m).choose (r - 1) + (indepS n m).choose r`. -/
theorem sds_choose_eq_erdos_of_lt {m n : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < n.choose 2)
    (hpk : sdsLastTerm m n < n - sdsDepth m n) (r : ℕ) :
    (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r =
      (indepT n m).choose (r - 1) + (indepS n m).choose r := by
  rcases indepS_indepT_of_lt hm1 hm_lt hpk with ⟨hs, ht⟩
  rw [hs, ht]

/-- Case B of the `(k, p_k) ↔ (s, t)` bridge: when `1 ≤ m < n.choose 2` and
`sdsLastTerm m n = n - sdsDepth m n`, we have `2 ≤ n - sdsDepth m n`,
`indepS n m = n - sdsDepth m n - 1`, `indepT n m = n - sdsDepth m n - 1`, and
`complEdges n m = (n - sdsDepth m n).choose 2`. -/
theorem indepS_indepT_of_eq {m n : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < n.choose 2)
    (hpk : sdsLastTerm m n = n - sdsDepth m n) :
    2 ≤ n - sdsDepth m n ∧
      indepS n m = n - sdsDepth m n - 1 ∧
      indepT n m = n - sdsDepth m n - 1 ∧
      complEdges n m = (n - sdsDepth m n).choose 2 := by
  have heq := complEdges_eq_sds_decomp hm1 hm_lt.le
  rw [hpk, Nat.sub_self, add_zero] at heq
  have hcomp_pos : 1 ≤ complEdges n m := by rw [complEdges_def]; omega
  have hnk2 : 2 ≤ n - sdsDepth m n := by
    by_contra hlt
    have hle1 : n - sdsDepth m n ≤ 1 := by omega
    have hch0 : (n - sdsDepth m n).choose 2 = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · simp [h0]
      · simp [h1]
    omega
  have hpas : (n - sdsDepth m n).choose 2 =
      (n - sdsDepth m n - 1).choose 2 + (n - sdsDepth m n - 1) := by
    have h1 : n - sdsDepth m n = (n - sdsDepth m n - 1) + 1 := by omega
    conv_lhs => rw [h1]
    exact (choose_two_add_self _).symm
  have heq' : complEdges n m = (n - sdsDepth m n - 1).choose 2 + (n - sdsDepth m n - 1) :=
    heq.trans hpas
  have hid := eq_erdosS_erdosT_of_decomp heq' (by omega) le_rfl
  exact ⟨hnk2, hid.2.1.symm, hid.2.2.symm, heq⟩

/-- Pascal identity at the boundary `sdsLastTerm m n = n - sdsDepth m n` (`1 ≤ r`). -/
theorem sds_choose_eq_erdos_of_eq {m n : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < n.choose 2)
    (hpk : sdsLastTerm m n = n - sdsDepth m n) {r : ℕ} (hr1 : 1 ≤ r) :
    (n - sdsDepth m n).choose r =
      (indepT n m).choose (r - 1) + (indepS n m).choose r := by
  rcases indepS_indepT_of_eq hm1 hm_lt hpk with ⟨_, hs, ht, _⟩
  rw [hs, ht]
  cases r with
  | zero => omega
  | succ r' =>
    have h1 : n - sdsDepth m n = (n - sdsDepth m n - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [Nat.choose_succ_succ, Nat.add_sub_cancel, add_comm]

/-- Two-term binomial identity at the boundary `sdsLastTerm m n = n - sdsDepth m n` (`2 ≤ r`):
`(n - k - p_k).choose (r - 1) + (n - k).choose r` equals
`(indepT n m).choose (r - 1) + (indepS n m).choose r`. -/
theorem sds_choose_eq_erdos_of_eq_two_le {m n : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < n.choose 2)
    (hpk : sdsLastTerm m n = n - sdsDepth m n) {r : ℕ} (hr2 : 2 ≤ r) :
    (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r =
      (indepT n m).choose (r - 1) + (indepS n m).choose r := by
  rw [hpk, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : 0 < r - 1), zero_add]
  exact sds_choose_eq_erdos_of_eq hm1 hm_lt hpk (by omega)

/-- Boundary behavior at `m = 0` when `2 ≤ n`. -/
theorem indepS_indepT_zero {n : ℕ} (hn2 : 2 ≤ n) :
    complEdges n 0 = n.choose 2 ∧ indepS n 0 = n - 1 ∧ indepT n 0 = n - 1 := by
  have h0 : complEdges n 0 = n.choose 2 := by simp [complEdges_def]
  have hpas : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1]
    exact (choose_two_add_self _).symm
  have heq : complEdges n 0 = (n - 1).choose 2 + (n - 1) := h0.trans hpas
  have hid := eq_erdosS_erdosT_of_decomp heq (by omega) le_rfl
  exact ⟨h0, hid.2.1.symm, hid.2.2.symm⟩

/-- Boundary behavior at `m = n.choose 2` when `2 ≤ n`. -/
theorem sds_at_choose_two {n : ℕ} (hn2 : 2 ≤ n) :
    complEdges n (n.choose 2) = 0 ∧
      sdsDepth (n.choose 2) n = n - 1 ∧
      sdsLastTerm (n.choose 2) n = 1 ∧
      n - sdsDepth (n.choose 2) n = 1 ∧
      n - sdsDepth (n.choose 2) n - sdsLastTerm (n.choose 2) n = 0 := by
  have hc0 : complEdges n (n.choose 2) = 0 := by simp [complEdges_def]
  have hm1 : 1 ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    have : 2 ≤ n * (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      nlinarith
    omega
  have hleast := isLeast_sdsDepth hm1 (le_rfl (a := n.choose 2))
  have hk_le : sdsDepth (n.choose 2) n ≤ n - 1 := (sdsDepth_bounds hm1 le_rfl).2
  have hk_ge : n - 1 ≤ sdsDepth (n.choose 2) n := by
    have h2m : 2 * n.choose 2 ≤ sdsDepth (n.choose 2) n * (2 * n - sdsDepth (n.choose 2) n - 1) :=
      hleast.1.2
    have h2c : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
    have hdiff : (n - 1) * n - sdsDepth (n.choose 2) n * (2 * n - sdsDepth (n.choose 2) n - 1) =
        (n - sdsDepth (n.choose 2) n) * (n - sdsDepth (n.choose 2) n - 1) :=
      sub_mul_two_mul_sub_sub_one_eq (by omega) (by omega)
    have hmul0 : (n - sdsDepth (n.choose 2) n) * (n - sdsDepth (n.choose 2) n - 1) = 0 := by
      have h1 : n * (n - 1) = (n - 1) * n := Nat.mul_comm _ _
      omega
    rcases mul_eq_zero.mp hmul0 with ha | hb <;> omega
  have hk_eq : sdsDepth (n.choose 2) n = n - 1 := le_antisymm hk_le hk_ge
  have heq := complEdges_eq_sds_decomp hm1 le_rfl
  rw [hc0, hk_eq, show n - (n - 1) = 1 by omega] at heq
  simp only [Nat.choose_succ_self, zero_add] at heq
  have hlast := sdsLastTerm_bounds hm1 le_rfl
  rw [hk_eq, show n - (n - 1) = 1 by omega] at hlast
  have hpk : sdsLastTerm (n.choose 2) n = 1 := by omega
  refine ⟨hc0, hk_eq, hpk, by omega, by omega⟩

/-- Helper equivalence: for `k ≤ n`,
`n.choose 2 - ∑_{i=0}^{k-1} (n - (i + 1)) = (n - k).choose 2`. -/
private theorem choose_two_sub_sum_range {n k : ℕ} (hk : k ≤ n) :
    n.choose 2 - ∑ i ∈ Finset.range k, (n - (i + 1)) = (n - k).choose 2 := by
  rw [sum_range_sub_succ hk, Nat.choose_two_right, Nat.choose_two_right]
  have hdvd1 : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (q + q - 1), by ring⟩
    · exact ⟨(2 * q + 1) * q, by rw [Nat.add_sub_cancel]; ring⟩
  have hdvd2 : 2 ∣ k * (2 * n - (k + 1)) := by
    rcases Nat.lt_or_ge k n with hlt | heq
    · have := two_dvd_sds_prefix_mul (n := n) (k := k + 1) (by omega) hlt
      have h1 : k + 1 - 1 = k := by omega
      rwa [h1] at this
    · have hk_n : k = n := le_antisymm hk heq
      subst hk_n
      have h2 : 2 * k - (k + 1) = k - 1 := by omega
      rw [h2]
      exact hdvd1
  have hdvd3 : 2 ∣ (n - k) * (n - k - 1) := by
    rcases Nat.even_or_odd (n - k) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨q * (n - k - 1), by rw [hq]; ring⟩
    · exact ⟨(n - k) * q, by rw [hq, Nat.add_sub_cancel]; ring⟩
  rcases le_or_gt 1 n with hn1 | hn0
  · rcases le_or_gt 1 (n - k) with hnk1 | hnk0
    · rcases hdvd1 with ⟨q1, hq1⟩
      rcases hdvd2 with ⟨q2, hq2⟩
      rcases hdvd3 with ⟨q3, hq3⟩
      rw [hq1, hq2, hq3,
        Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
      have hle : q2 ≤ q1 := by
        have h1 : k * (2 * n - (k + 1)) ≤ n * (n - 1) := by
          have h1z : (k : ℤ) * (2 * (n : ℤ) - ((k : ℤ) + 1)) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
            have hdiff : (n : ℤ) * ((n : ℤ) - 1) - (k : ℤ) * (2 * (n : ℤ) - ((k : ℤ) + 1)) =
                ((n : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ) - 1) := by ring
            have hpos : 0 ≤ ((n : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ) - 1) := by
              have h1' : (1 : ℤ) ≤ (n : ℤ) - (k : ℤ) := by exact_mod_cast hnk1
              nlinarith
            linarith
          zify [hn1, show k + 1 ≤ 2 * n by omega]
          exact h1z
        omega
      have hz : ((q1 - q2 : ℕ) : ℤ) = (q3 : ℤ) := by
        have hq1z : 2 * (q1 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
          zify [hn1] at hq1; exact hq1.symm
        have hq2z : 2 * (q2 : ℤ) = (k : ℤ) * (2 * (n : ℤ) - ((k : ℤ) + 1)) := by
          zify [show k + 1 ≤ 2 * n by omega] at hq2; exact hq2.symm
        have hq3z : 2 * (q3 : ℤ) = ((n : ℤ) - k) * ((n : ℤ) - k - 1) := by
          zify [hnk1, hk] at hq3; exact hq3.symm
        zify [hle]
        linarith
      exact Int.ofNat.inj hz
    · have hnk_eq : n - k = 0 := by omega
      have hk_n : k = n := by omega
      subst hk_n
      simp [show 2 * k - (k + 1) = k - 1 by omega]
  · have hn0' : n = 0 := by omega
    have hk0' : k = 0 := by omega
    simp [hn0', hk0']

/-- Equivalence between prefix sums of `(n - (i + 1))` and complementary triangular numbers:
for `m ≤ n.choose 2`,
`(∃ k ≤ n, m = ∑ i ∈ Finset.range k, (n - (i + 1))) ↔ ∃ s : ℕ, complEdges n m = s.choose 2 + s`. -/
theorem obs_one {m n : ℕ} (hmn : m ≤ n.choose 2) :
    (∃ k ≤ n, m = ∑ i ∈ Finset.range k, (n - (i + 1))) ↔
      ∃ s : ℕ, complEdges n m = s.choose 2 + s := by
  rw [complEdges_def]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [choose_two_sub_sum_range hk]
    rcases Nat.eq_zero_or_pos (n - k) with h0 | hpos
    · exact ⟨0, by simp [h0]⟩
    · refine ⟨n - k - 1, ?_⟩
      have h1 : n - k = (n - k - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      conv_lhs => rw [h1]
      exact (choose_two_add_self _).symm
  · rintro ⟨s, hs⟩
    have hs_eq : (s + 1).choose 2 = n.choose 2 - m :=
      (choose_two_add_self s).symm.trans hs.symm
    rcases eq_or_ne s 0 with rfl | hs0
    · simp only [zero_add] at hs_eq
      have h1c : (1 : ℕ).choose 2 = 0 := by decide
      rw [h1c] at hs_eq
      have hm_eq : m = n.choose 2 := by omega
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact ⟨0, le_rfl, by simpa using hm_eq⟩
      · refine ⟨n - 1, Nat.sub_le _ _, ?_⟩
        have hsum := choose_two_sub_sum_range (n := n) (k := n - 1) (Nat.sub_le _ _)
        have hsub : n - (n - 1) = 1 := by omega
        rw [hsub, h1c] at hsum
        have hle : ∑ i ∈ Finset.range (n - 1), (n - (i + 1)) ≤ n.choose 2 := by
          rw [sum_range_sub_succ (Nat.sub_le _ _), Nat.choose_two_right]
          have h1 : 2 * n - (n - 1 + 1) = n := by omega
          rw [h1, mul_comm]
        omega
    · have hs1_le : s + 1 ≤ n := by
        by_contra hgt
        have hlt : n < s + 1 := by omega
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        have hstrict : n.choose 2 < (s + 1).choose 2 := by
          have hc1 : (n + 1).choose 2 ≤ (s + 1).choose 2 := Nat.choose_le_choose 2 hlt
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · have hpos_ch : 1 ≤ (s + 1).choose 2 := by
              rw [Nat.choose_two_right]
              have h2 : 2 ≤ (s + 1) * (s + 1 - 1) := by
                have : s + 1 - 1 = s := Nat.add_sub_cancel s 1
                rw [this]
                nlinarith
              omega
            exact lt_of_lt_of_le (by decide : (0 : ℕ).choose 2 < 1) hpos_ch
          · have hlt1 : n.choose 2 < (n + 1).choose 2 := by
              rw [← choose_two_add_self n]
              omega
            exact lt_of_lt_of_le hlt1 hc1
        omega
      refine ⟨n - (s + 1), Nat.sub_le _ _, ?_⟩
      have hsum := choose_two_sub_sum_range (n := n) (k := n - (s + 1)) (Nat.sub_le _ _)
      have hsub : n - (n - (s + 1)) = s + 1 := by omega
      rw [hsub, hs_eq] at hsum
      have hsum_le : ∑ i ∈ Finset.range (n - (s + 1)), (n - (i + 1)) ≤ n.choose 2 := by
        by_contra hgt
        have h0 : n.choose 2 - ∑ i ∈ Finset.range (n - (s + 1)), (n - (i + 1)) = 0 := by omega
        rw [h0] at hsum
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        have hpos_ch : 0 < (s + 1).choose 2 := by
          rw [Nat.choose_two_right]
          have h2 : 2 ≤ (s + 1) * (s + 1 - 1) := by
            have : s + 1 - 1 = s := Nat.add_sub_cancel s 1
            rw [this]
            nlinarith
          omega
        omega
      omega

/-- Constrained prefix-sum equivalence for `1 ≤ m < n.choose 2`: `k ∈ [1, n - 1]` and `1 ≤ s`. -/
theorem obs_one_constrained {m n : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < n.choose 2) :
    (∃ k ∈ Finset.Icc 1 (n - 1), m = ∑ i ∈ Finset.range k, (n - (i + 1))) ↔
      ∃ s : ℕ, 1 ≤ s ∧ complEdges n m = s.choose 2 + s := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hm_lt.le
  constructor
  · rintro ⟨k, hk_mem, hk_eq⟩
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk_mem).2.trans (Nat.sub_le _ _)
    obtain ⟨s, hs⟩ := (obs_one hm_lt.le).mp ⟨k, hk_le, hk_eq⟩
    refine ⟨s, ?_, hs⟩
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0
    rw [complEdges_def] at hs
    simp only [Nat.choose_zero_succ, add_zero] at hs
    omega
  · rintro ⟨s, _, hs⟩
    obtain ⟨k, hk_le, hk_eq⟩ := (obs_one hm_lt.le).mpr ⟨s, hs⟩
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk_eq⟩
    · by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp at hk_eq
      omega
    · by_contra hgt
      have hk_n : k = n := by omega
      have hsub := choose_two_sub_sum_range (n := n) (k := k) hk_le
      rw [← hk_eq, hk_n, Nat.sub_self] at hsub
      have h0c : (0 : ℕ).choose 2 = 0 := by decide
      rw [h0c] at hsub
      omega

/-- Fixed-parameter boundary equivalence for `1 ≤ m < n.choose 2`:
`sdsLastTerm m n = n - sdsDepth m n ↔ complEdges n m = (indepS n m).choose 2 + indepS n m`. -/
theorem sdsLastTerm_eq_iff_complEdges_eq_choose_add {m n : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : m < n.choose 2) :
    sdsLastTerm m n = n - sdsDepth m n ↔
      complEdges n m = (indepS n m).choose 2 + indepS n m := by
  constructor
  · intro hpk
    rcases indepS_indepT_of_eq hm1 hm_lt hpk with ⟨_, hs, ht, _⟩
    have hspec := indepS_spec hm_lt
    have hcomp := hspec.2.2
    rw [ht, ← hs] at hcomp
    exact hcomp
  · intro hcomp
    by_contra hne
    have hlast := sdsLastTerm_bounds hm1 hm_lt.le
    have hlt : sdsLastTerm m n < n - sdsDepth m n := lt_of_le_of_ne hlast.2.2 hne
    rcases indepS_indepT_of_lt hm1 hm_lt hlt with ⟨hs, ht⟩
    have hspec := indepS_spec hm_lt
    have h_eq : indepT n m = indepS n m := by
      have : (indepS n m).choose 2 + indepT n m = (indepS n m).choose 2 + indepS n m :=
        hspec.2.2.symm.trans hcomp
      omega
    omega

/-- General fractional-part characterization of complementary triangular numbers:
for any `M : ℕ`, `Int.fract (√(1 / 4 + 2 * M)) = 1 / 2 ↔ ∃ s : ℕ, M = s.choose 2 + s`. -/
theorem fract_sqrt_eq_half_iff_exists_choose_add (M : ℕ) :
    Int.fract (Real.sqrt (1 / 4 + 2 * (M : ℝ))) = 1 / 2 ↔ ∃ s : ℕ, M = s.choose 2 + s := by
  constructor
  · intro hfract
    have hnonneg : 0 ≤ Real.sqrt (1 / 4 + 2 * (M : ℝ)) := Real.sqrt_nonneg _
    have hfl_nonneg : 0 ≤ ⌊Real.sqrt (1 / 4 + 2 * (M : ℝ))⌋ := Int.floor_nonneg.mpr hnonneg
    lift ⌊Real.sqrt (1 / 4 + 2 * (M : ℝ))⌋ to ℕ using hfl_nonneg with s hs
    have hsqrt_eq : Real.sqrt (1 / 4 + 2 * (M : ℝ)) = (s : ℝ) + 1 / 2 := by
      have hf : Int.fract (Real.sqrt (1 / 4 + 2 * (M : ℝ))) =
          Real.sqrt (1 / 4 + 2 * (M : ℝ)) - ⌊Real.sqrt (1 / 4 + 2 * (M : ℝ))⌋ := rfl
      rw [← hs] at hf
      have hs_cast : ((s : ℤ) : ℝ) = (s : ℝ) := Int.cast_natCast s
      linarith
    have hsq : 1 / 4 + 2 * (M : ℝ) = ((s : ℝ) + 1 / 2) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt (by positivity)]
    have h2m_real : ((2 * M : ℕ) : ℝ) = ((s * (s + 1) : ℕ) : ℝ) := by
      push_cast
      linarith [show ((s : ℝ) + 1 / 2) ^ 2 = (s : ℝ) * ((s : ℝ) + 1) + 1 / 4 by ring]
    have h2m : 2 * M = s * (s + 1) := Nat.cast_injective h2m_real
    have h2c := two_mul_choose_two_add_self s
    exact ⟨s, by omega⟩
  · rintro ⟨s, rfl⟩
    have h2c : ((2 * (s.choose 2 + s) : ℕ) : ℝ) = ((s * (s + 1) : ℕ) : ℝ) := by
      rw [two_mul_choose_two_add_self s]
    have hrad : 1 / 4 + 2 * ((s.choose 2 + s : ℕ) : ℝ) = ((s : ℝ) + 1 / 2) ^ 2 := by
      push_cast at h2c ⊢
      linarith [show ((s : ℝ) + 1 / 2) ^ 2 = (s : ℝ) * ((s : ℝ) + 1) + 1 / 4 by ring]
    rw [hrad, Real.sqrt_sq (by positivity)]
    have hfl : ⌊(s : ℝ) + 1 / 2⌋ = (s : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hf : Int.fract ((s : ℝ) + 1 / 2) = (s : ℝ) + 1 / 2 - ⌊(s : ℝ) + 1 / 2⌋ := rfl
    rw [hf, hfl]
    push_cast
    ring

/-- Fractional-part characterization of complementary triangular numbers:
for `m ≤ n.choose 2`,
`Int.fract (√(1 / 4 + n^2 - n - 2 * m)) = 1 / 2 ↔ ∃ s : ℕ, complEdges n m = s.choose 2 + s`. -/
theorem obs_two {m n : ℕ} (hmn : m ≤ n.choose 2) :
    Int.fract (Real.sqrt (indepRadicand n m)) = 1 / 2 ↔
      ∃ s : ℕ, complEdges n m = s.choose 2 + s := by
  rw [← two_mul_complEdges_cast hmn]
  exact fract_sqrt_eq_half_iff_exists_choose_add (complEdges n m)

/-- Fixed-parameter fractional-part characterization for `m < n.choose 2`:
`Int.fract (√(1 / 4 + n^2 - n - 2 * m)) = 1 / 2 ↔`
`complEdges n m = (indepS n m).choose 2 + indepS n m`. -/
theorem obs_two_indepS {m n : ℕ} (hm_lt : m < n.choose 2) :
    Int.fract (Real.sqrt (indepRadicand n m)) = 1 / 2 ↔
      complEdges n m = (indepS n m).choose 2 + indepS n m := by
  rw [obs_two hm_lt.le]
  have hspec := indepS_spec hm_lt
  constructor
  · rintro ⟨s, hs⟩
    have hs1 : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      simp only [Nat.choose_zero_succ, add_zero] at hs
      omega
    have hid := eq_erdosS_erdosT_of_decomp hs hs1 le_rfl
    rw [← indepS_def] at hid
    rw [← hid.2.1]
    exact hs
  · intro h
    exact ⟨indepS n m, h⟩

/-! ### Benchmark sanity checks on `(n, m) = (5, 6)` and `(5, 7)` -/

/-- Sanity check on `(n, m) = (5, 6)` (interior case `p_k < n - k`). -/
theorem benchmark_5_6 :
    sdsDepth 6 5 = 2 ∧
      sdsLastTerm 6 5 = 2 ∧
      complEdges 5 6 = 4 ∧
      indepS 5 6 = 3 ∧
      indepT 5 6 = 1 := by
  have hch5 : Nat.choose 5 2 = 10 := by decide
  have hm1 : 1 ≤ 6 := by omega
  have hm_lt : 6 < Nat.choose 5 2 := by omega
  have hdepth : sdsDepth 6 5 = 2 := by
    have hleast := isLeast_sdsDepth hm1 hm_lt.le
    have hk_le : sdsDepth 6 5 ≤ 2 := hleast.2 ⟨by decide, by decide⟩
    have h1_lt : ¬ sdsDepth 6 5 ≤ 1 := by
      intro hle
      have h2m := hleast.1.2
      have hmem : sdsDepth 6 5 = 1 := by
        have := hleast.1.1
        simp only [Finset.mem_Icc] at this
        omega
      rw [hmem] at h2m
      norm_num at h2m
    omega
  have hlast : sdsLastTerm 6 5 = 2 := by
    rw [sdsLastTerm_def, hdepth]
  have hcomp : complEdges 5 6 = 4 := by
    rw [complEdges_def, hch5]
  have hlt : sdsLastTerm 6 5 < 5 - sdsDepth 6 5 := by omega
  have hid := indepS_indepT_of_lt hm1 hm_lt hlt
  rw [hdepth, hlast] at hid
  exact ⟨hdepth, hlast, hcomp, hid.1, hid.2⟩

/-- Sanity check on `(n, m) = (5, 7)` (boundary case `p_k = n - k`). -/
theorem benchmark_5_7 :
    sdsDepth 7 5 = 2 ∧
      sdsLastTerm 7 5 = 3 ∧
      complEdges 5 7 = 3 ∧
      indepS 5 7 = 2 ∧
      indepT 5 7 = 2 := by
  have hch5 : Nat.choose 5 2 = 10 := by decide
  have hm1 : 1 ≤ 7 := by omega
  have hm_lt : 7 < Nat.choose 5 2 := by omega
  have hdepth : sdsDepth 7 5 = 2 := by
    have hleast := isLeast_sdsDepth hm1 hm_lt.le
    have hk_le : sdsDepth 7 5 ≤ 2 := hleast.2 ⟨by decide, by decide⟩
    have h1_lt : ¬ sdsDepth 7 5 ≤ 1 := by
      intro hle
      have h2m := hleast.1.2
      have hmem : sdsDepth 7 5 = 1 := by
        have := hleast.1.1
        simp only [Finset.mem_Icc] at this
        omega
      rw [hmem] at h2m
      norm_num at h2m
    omega
  have hlast : sdsLastTerm 7 5 = 3 := by
    rw [sdsLastTerm_def, hdepth]
  have hcomp : complEdges 5 7 = 3 := by
    rw [complEdges_def, hch5]
  have heq : sdsLastTerm 7 5 = 5 - sdsDepth 7 5 := by omega
  have hid := indepS_indepT_of_eq hm1 hm_lt heq
  rw [hdepth] at hid
  exact ⟨hdepth, hlast, hcomp, hid.2.1, hid.2.2.1⟩

end Papers.arxiv_2106_15668
