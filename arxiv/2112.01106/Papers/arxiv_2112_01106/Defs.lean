module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel B. Branco, Isabel Colaço, Ignacio
   Ojeda, "The Frobenius Problem for Generalized Repunit Numerical Semigroups",
   arXiv:2112.01106, https://arxiv.org/abs/2112.01106, DOI:
   https://doi.org/10.1007/s00009-022-02233-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius

import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Generalized Repunit Numerical Semigroups: Basic Invariants and Relations

This module formalizes Sections 1–2 (`Sect1`, `Sect2`, up through Lemma 10) of Branco, Colaço, and
Ojeda, *The Frobenius problem for generalized repunit numerical semigroups* (`arXiv:2112.01106`).

## Main declarations

- `Papers.arxiv_2112_01106.baseRepunit_eq_sum_range`, `Papers.arxiv_2112_01106.baseRepunit_add`:
  algebraic identities for base-`b` repunits `Nat.baseRepunit b l` (`def1`).
- `Papers.arxiv_2112_01106.grepunitGen`, `Papers.arxiv_2112_01106.grepunitSemigroup`: the sequence
  `a_i = r_b(n) + a r_b(i - 1)` (`not3`) and submonoid `S_a(b, n) ≤ ℕ`.
- `Papers.arxiv_2112_01106.isNumericalSemigroup_grepunitSemigroup_iff`: `S_a(b, n)` is a numerical
  semigroup if and only if `gcd(r_b(n), a) = 1` (`prop4`).
- `Papers.arxiv_2112_01106.grepunitGen_add_left`,
  `Papers.arxiv_2112_01106.grepunitSemigroup_eq_closure_range`,
  `Papers.arxiv_2112_01106.minimalGenerators_grepunitSemigroup`,
  `Papers.arxiv_2112_01106.embeddingDimension_grepunitSemigroup`: minimal generating set
  `{a_1, …, a_n}` and embedding dimension `e(S_a(b, n)) = n` (`lema5`, `teo6`), plus the
  `(b, n, a) = (2, 4, 5)` minimality counterexample.
- `Papers.arxiv_2112_01106.isNumericalSemigroup_mersenne`,
  `Papers.arxiv_2112_01106.isNumericalSemigroup_repunit`: Mersenne and repunit subfamilies
  (`exa7`).
- `Papers.arxiv_2112_01106.isClosedUnderAffineMap_grepunitSemigroup`,
  `Papers.arxiv_2112_01106.ugolini_shift_pos_iff`,
  `Papers.arxiv_2112_01106.shifted_criterion_iff`,
  `Papers.arxiv_2112_01106.base_mul_grepunitGen_add`: affine map closure (`cor8`), the `[OP18]`
  multiplicity inequality (`rem9`), and generator syzygy relations (`lema10`).

## Source correspondence

- `arXiv:2112.01106`, Section 2 (`\label{Sect2}`):
  - `\label{def1}`: `Nat.baseRepunit` (`PaperLib.Computability.Automata.Substitution`),
    `Papers.arxiv_2112_01106.baseRepunit_eq_sum_range`,
    `Papers.arxiv_2112_01106.example_baseRepunit_two`,
    `Papers.arxiv_2112_01106.example_baseRepunit_three`.
  - `\label{not3}`: `Papers.arxiv_2112_01106.grepunitGen`,
    `Papers.arxiv_2112_01106.grepunitSemigroup`, `Papers.arxiv_2112_01106.grepunitSemigroup_one`.
  - `\label{prop4}`: `Papers.arxiv_2112_01106.isNumericalSemigroup_grepunitSemigroup_iff`.
  - `\label{lema5}`: `Papers.arxiv_2112_01106.grepunitGen_add_left`.
  - `\label{teo6}`: `Papers.arxiv_2112_01106.minimalGenerators_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.embeddingDimension_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.numericalMultiplicity_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.not_isNumericalSemigroup_two_four_five`.
  - `\label{exa7}`: `Papers.arxiv_2112_01106.isNumericalSemigroup_mersenne`,
    `Papers.arxiv_2112_01106.isNumericalSemigroup_repunit`.
  - `\label{cor8}`: `Papers.arxiv_2112_01106.isClosedUnderAffineMap_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.ugolini_shift_pos_iff`.
  - `\label{rem9}`: `Papers.arxiv_2112_01106.shifted_criterion_iff`.
  - `\label{lema10}`: `Papers.arxiv_2112_01106.base_mul_grepunitGen_add`.
-/

@[expose] public section

namespace Nat

/-- Base-`b` repunit of length `l`: `r_b(l) = ∑_{j < l} b^j`. -/
def baseRepunit (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => 1 + b * baseRepunit b l

@[simp]
theorem baseRepunit_zero (b : ℕ) : baseRepunit b 0 = 0 := rfl

@[simp]
theorem baseRepunit_succ (b l : ℕ) : baseRepunit b (l + 1) = 1 + b * baseRepunit b l := rfl

end Nat

namespace Papers.arxiv_2112_01106

section Repunits

/-- Geometric-sum formula for base-`b` repunits:
`Nat.baseRepunit b l = ∑ j ∈ Finset.range l, b ^ j`. -/
theorem baseRepunit_eq_sum_range (b l : ℕ) :
    Nat.baseRepunit b l = ∑ j ∈ Finset.range l, b ^ j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.baseRepunit_succ, ih, Finset.sum_range_succ', pow_zero, add_comm _ 1, Finset.mul_sum]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [pow_succ']

/-- Integer-cast telescoping formula `((b : ℤ) - 1) * (r_b(l) : ℤ) = (b : ℤ)^l - 1`. -/
theorem intCast_sub_one_mul_baseRepunit (b l : ℕ) :
    ((b : ℤ) - 1) * (Nat.baseRepunit b l : ℤ) = (b : ℤ) ^ l - 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.baseRepunit_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    linear_combination (b : ℤ) * ih

/-- Telescoping formula `(b - 1) * r_b(l) = b^l - 1` for `1 ≤ b`. -/
theorem sub_one_mul_baseRepunit {b : ℕ} (hb : 1 ≤ b) (l : ℕ) :
    (b - 1) * Nat.baseRepunit b l = b ^ l - 1 := by
  have hp : 1 ≤ b ^ l := Nat.one_le_pow l b hb
  have hz := intCast_sub_one_mul_baseRepunit b l
  zify [hb, hp]
  exact hz

/-- `r_b(1) = 1` for every base `b`. -/
@[grind =]
theorem baseRepunit_one (b : ℕ) : Nat.baseRepunit b 1 = 1 := by
  simp

/-- Positivity of `r_b(l)` whenever `0 < l`. -/
theorem baseRepunit_pos {l : ℕ} (hl : 0 < l) (b : ℕ) : 0 < Nat.baseRepunit b l := by
  cases l with
  | zero => omega
  | succ l => simp

/-- Strict inequality `1 < r_b(l)` whenever `1 < b` and `1 < l`. -/
theorem one_lt_baseRepunit {b l : ℕ} (hb : 1 < b) (hl : 1 < l) : 1 < Nat.baseRepunit b l := by
  rcases Nat.exists_eq_add_of_le' hl with ⟨m, rfl⟩
  rw [Nat.baseRepunit_succ, Nat.baseRepunit_succ]
  have hpos : 0 < b * (1 + b * Nat.baseRepunit b m) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Addition law `r_b(m + k) = r_b(m) + b^m * r_b(k)`. -/
theorem baseRepunit_add (b m k : ℕ) :
    Nat.baseRepunit b (m + k) = Nat.baseRepunit b m + b ^ m * Nat.baseRepunit b k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, Nat.baseRepunit_succ, ih, Nat.baseRepunit_succ, pow_succ']
    ring

/-- Strict monotonicity of `l ↦ r_b(l)` when `1 ≤ b`. -/
theorem baseRepunit_strictMono {b : ℕ} (hb : 1 ≤ b) : StrictMono (Nat.baseRepunit b) := by
  refine strictMono_nat_of_lt_succ fun l ↦ ?_
  rw [baseRepunit_add, baseRepunit_one, mul_one]
  have hp : 0 < b ^ l := Nat.pow_pos hb
  omega

/-- For `1 < b`, `r_b(l) < b^l` for every `l : ℕ`. -/
theorem baseRepunit_lt_pow {b : ℕ} (hb : 1 < b) (l : ℕ) : Nat.baseRepunit b l < b ^ l := by
  have hmul := sub_one_mul_baseRepunit (b := b) (by omega) l
  have hp : 1 ≤ b ^ l := Nat.one_le_pow l b (by omega)
  have hle : Nat.baseRepunit b l ≤ (b - 1) * Nat.baseRepunit b l :=
    calc Nat.baseRepunit b l = 1 * Nat.baseRepunit b l := (one_mul _).symm
      _ ≤ (b - 1) * Nat.baseRepunit b l := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Coprimality `Nat.Coprime (Nat.baseRepunit b l) b` whenever `1 ≤ l`. -/
theorem coprime_baseRepunit_self (b : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    Nat.Coprime (Nat.baseRepunit b l) b := by
  cases l with
  | zero => omega
  | succ l =>
    refine Nat.coprime_of_dvd fun p hp hdvd1 hdvd2 ↦ ?_
    rw [Nat.baseRepunit_succ] at hdvd1
    exact hp.not_dvd_one ((Nat.dvd_add_left (hdvd2.mul_right _)).mp hdvd1)

/-- First six repunits in base `2`. -/
theorem example_baseRepunit_two :
    [1, 2, 3, 4, 5, 6].map (Nat.baseRepunit 2) = [1, 3, 7, 15, 31, 63] := by
  decide

/-- First six repunits in base `3`. -/
theorem example_baseRepunit_three :
    [1, 2, 3, 4, 5, 6].map (Nat.baseRepunit 3) = [1, 4, 13, 40, 121, 364] := by
  decide

end Repunits

section GeneratorsAndSemigroup

/-- The `i`-th generator `a_i := r_b(n) + a * r_b(i - 1)` (1-based `i ≥ 1`) of the generalized
repunit sequence. -/
def grepunitGen (b n a i : ℕ) : ℕ :=
  Nat.baseRepunit b n + a * Nat.baseRepunit b (i - 1)

/-- Definitional unfolding of `grepunitGen`. -/
theorem grepunitGen_def (b n a i : ℕ) :
    grepunitGen b n a i = Nat.baseRepunit b n + a * Nat.baseRepunit b (i - 1) := rfl

/-- The first generator `a_1` equals `r_b(n)`. -/
@[simp, grind =]
theorem grepunitGen_one (b n a : ℕ) : grepunitGen b n a 1 = Nat.baseRepunit b n := by
  simp [grepunitGen_def]

/-- Recurrence `a_{i+1} = a_i + a * b^(i - 1)` for `1 ≤ i`. -/
theorem grepunitGen_succ {i : ℕ} (hi : 1 ≤ i) (b n a : ℕ) :
    grepunitGen b n a (i + 1) = grepunitGen b n a i + a * b ^ (i - 1) := by
  have hi1 : i = (i - 1) + 1 := (Nat.sub_add_cancel hi).symm
  have hrep : Nat.baseRepunit b i = Nat.baseRepunit b (i - 1) + b ^ (i - 1) := by
    conv_lhs => rw [hi1, baseRepunit_add, baseRepunit_one, mul_one]
  rw [grepunitGen_def, grepunitGen_def, Nat.add_sub_cancel, hrep]
  ring

/-- Difference recurrence `a_i - a_{i-1} = a * b^(i - 2)` for `2 ≤ i`. -/
theorem grepunitGen_sub_pred {i : ℕ} (hi : 2 ≤ i) (b n a : ℕ) :
    grepunitGen b n a i - grepunitGen b n a (i - 1) = a * b ^ (i - 2) := by
  have hi1 : 1 ≤ i - 1 := by omega
  have hs := grepunitGen_succ hi1 b n a
  have heq : i - 1 + 1 = i := by omega
  have hsub : i - 1 - 1 = i - 2 := by omega
  rw [heq, hsub] at hs
  omega

/-- Positivity of `grepunitGen b n a i` whenever `0 < n`. -/
theorem grepunitGen_pos {n : ℕ} (hn : 0 < n) (b a i : ℕ) : 0 < grepunitGen b n a i := by
  rw [grepunitGen_def]
  exact Nat.add_pos_left (baseRepunit_pos hn b) _

/-- Strict monotonicity of `i ↦ a_i` on `{i | 1 ≤ i}` when `1 ≤ b` and `0 < a`. -/
theorem grepunitGen_strictMonoOn {b a : ℕ} (hb : 1 ≤ b) (ha : 0 < a) (n : ℕ) :
    StrictMonoOn (grepunitGen b n a) {i : ℕ | 1 ≤ i} := by
  intro i hi j hj hij
  have hi1 : i - 1 < j - 1 := by
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    omega
  have hlt := baseRepunit_strictMono hb hi1
  rw [grepunitGen_def, grepunitGen_def]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt ha) _

/-- The generalized repunit submonoid `S_a(b, n) ≤ ℕ` generated by `{a_i | i ≥ 1}`. -/
def grepunitSemigroup (b n a : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Set.range fun i : ℕ ↦ grepunitGen b n a (i + 1))

/-- Definitional unfolding of `grepunitSemigroup`. -/
theorem grepunitSemigroup_def (b n a : ℕ) :
    grepunitSemigroup b n a =
      AddSubmonoid.closure (Set.range fun i : ℕ ↦ grepunitGen b n a (i + 1)) := rfl

/-- Every `a_i` (`1 ≤ i`) belongs to `grepunitSemigroup b n a`. -/
theorem grepunitGen_mem_grepunitSemigroup {i : ℕ} (hi : 1 ≤ i) (b n a : ℕ) :
    grepunitGen b n a i ∈ grepunitSemigroup b n a := by
  have heq : grepunitGen b n a ((i - 1) + 1) = grepunitGen b n a i := by
    rw [Nat.sub_add_cancel hi]
  rw [grepunitSemigroup_def, ← heq]
  exact AddSubmonoid.subset_closure ⟨i - 1, rfl⟩

/-- When `n = 1`, `a_1 = 1` and therefore `S_a(b, 1) = ⊤`. -/
@[simp]
theorem grepunitSemigroup_one (b a : ℕ) : grepunitSemigroup b 1 a = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have h1 : (1 : ℕ) ∈ grepunitSemigroup b 1 a := by
    simpa using grepunitGen_mem_grepunitSemigroup (i := 1) le_rfl b 1 a
  simpa using (grepunitSemigroup b 1 a).nsmul_mem h1 x

/-- Reduction relation `a_{n+i} = a_i + a * b^{i-1} * a_1` for all `i ≥ 1`. -/
theorem grepunitGen_add_left {i : ℕ} (hi : 1 ≤ i) (b n a : ℕ) :
    grepunitGen b n a (n + i) =
      grepunitGen b n a i + a * b ^ (i - 1) * grepunitGen b n a 1 := by
  have h1 : n + i - 1 = (i - 1) + n := by omega
  rw [grepunitGen_def, grepunitGen_def, grepunitGen_one, h1, baseRepunit_add]
  ring

/-- Finite-generation reduction: for `1 ≤ n`, `S_a(b, n)` is generated by `{a_1, …, a_n}`. -/
theorem grepunitSemigroup_eq_closure_range {n : ℕ} (hn : 1 ≤ n) (b a : ℕ) :
    grepunitSemigroup b n a =
      AddSubmonoid.closure (Set.range fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) := by
  apply le_antisymm
  · rw [grepunitSemigroup_def, AddSubmonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    induction i using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < n
      · exact AddSubmonoid.subset_closure ⟨⟨m, hm⟩, rfl⟩
      · have hlt : m - n < m := by omega
        have hi : 1 ≤ m - n + 1 := Nat.succ_pos _
        have heq : n + (m - n + 1) = m + 1 := by omega
        have hmem_mn : grepunitGen b n a ((m - n) + 1) ∈
            AddSubmonoid.closure (Set.range fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) :=
          ih (m - n) hlt
        have hmem_1 : grepunitGen b n a 1 ∈
            AddSubmonoid.closure (Set.range fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) :=
          AddSubmonoid.subset_closure ⟨⟨0, hn⟩, rfl⟩
        rw [← heq, grepunitGen_add_left hi]
        refine AddSubmonoid.add_mem _ hmem_mn ?_
        simpa [smul_eq_mul] using AddSubmonoid.nsmul_mem _ hmem_1 (a * b ^ (m - n + 1 - 1))
  · rw [AddSubmonoid.closure_le]
    rintro _ ⟨k, rfl⟩
    exact grepunitGen_mem_grepunitSemigroup (Nat.succ_pos _) b n a

/-- Membership characterization in `S_a(b, n)` as `ℕ`-linear combinations of `{a_1, …, a_n}`
for `1 ≤ n`. -/
theorem mem_grepunitSemigroup_iff_exists {n : ℕ} (hn : 1 ≤ n) (b a s : ℕ) :
    s ∈ grepunitSemigroup b n a ↔ ∃ u : Fin n → ℕ, ∑ k, u k * grepunitGen b n a (k.1 + 1) = s := by
  rw [grepunitSemigroup_eq_closure_range hn b a, AddSubmonoid.mem_closure_range_iff_of_fintype]
  simp only [smul_eq_mul]
  exact exists_congr fun _ ↦ eq_comm

/-- Every element of `S_a(b, n)` is divisible by `gcd(r_b(n), a)`. -/
theorem gcd_dvd_of_mem_grepunitSemigroup {b n a s : ℕ} (hs : s ∈ grepunitSemigroup b n a) :
    Nat.gcd (Nat.baseRepunit b n) a ∣ s := by
  rw [grepunitSemigroup_def] at hs
  induction hs using AddSubmonoid.closure_induction with
  | mem _ hx =>
    rcases hx with ⟨i, rfl⟩
    dsimp only
    rw [grepunitGen_def]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  | zero => exact dvd_zero _
  | add _ _ _ _ ihx ihy => exact Nat.dvd_add ihx ihy

/-- For all `b, n, a : ℕ`, `S_a(b, n)` is a numerical semigroup if and only if
`gcd(r_b(n), a) = 1`. -/
theorem isNumericalSemigroup_grepunitSemigroup_iff (b n a : ℕ) :
    (grepunitSemigroup b n a).IsNumericalSemigroup ↔ Nat.Coprime (Nat.baseRepunit b n) a := by
  constructor
  · intro hnum
    have hgcd := (AddSubmonoid.isNumericalSemigroup_iff_setGcd _).mp hnum
    have hdvd1 : Nat.gcd (Nat.baseRepunit b n) a ∣ 1 := by
      rw [← hgcd]
      exact Nat.dvd_setGcd_iff.mpr fun m hm ↦ gcd_dvd_of_mem_grepunitSemigroup hm
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hdvd1)
  · intro hcop
    have ha1 : grepunitGen b n a 1 ∈ grepunitSemigroup b n a :=
      grepunitGen_mem_grepunitSemigroup le_rfl b n a
    have ha2 : grepunitGen b n a 2 ∈ grepunitSemigroup b n a :=
      grepunitGen_mem_grepunitSemigroup (by decide) b n a
    have hsub : AddSubmonoid.closure ({grepunitGen b n a 1, grepunitGen b n a 2} : Set ℕ) ≤
        grepunitSemigroup b n a := by
      rw [AddSubmonoid.closure_le]
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    have hcop12 : (grepunitGen b n a 1).Coprime (grepunitGen b n a 2) := by
      rw [grepunitGen_one, grepunitGen_def]
      simpa using Nat.coprime_self_add_right.mpr hcop
    have hnum12 : (AddSubmonoid.closure
        ({grepunitGen b n a 1, grepunitGen b n a 2} : Set ℕ)).IsNumericalSemigroup :=
      (AddSubmonoid.isNumericalSemigroup_closure_pair_iff _ _).mpr hcop12
    refine (AddSubmonoid.isNumericalSemigroup_def _).mpr
      (hnum12.finite_numericalGaps.subset fun x hx ↦ ?_)
    rw [AddSubmonoid.mem_numericalGaps]
    exact fun hmem ↦ hx (hsub hmem)

/-- Constructor for `(grepunitSemigroup b n a).IsNumericalSemigroup` from
`Nat.Coprime (Nat.baseRepunit b n) a`. -/
theorem isNumericalSemigroup_grepunitSemigroup {b n a : ℕ}
    (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).IsNumericalSemigroup :=
  (isNumericalSemigroup_grepunitSemigroup_iff b n a).mpr hcop

/-- Helper for minimal-generation minimality: for `2 ≤ i ≤ n`, when `gcd(r_b(n), a) = 1`, `a_i`
is not generated by `{a_1, …, a_{i-1}}`. -/
private theorem grepunitGen_notMem_closure_prefix {b n a i : ℕ}
    (hb : 1 < b) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hi2 : 2 ≤ i) (hin : i ≤ n) :
    grepunitGen b n a i ∉
      AddSubmonoid.closure (Set.range fun k : Fin (i - 1) ↦ grepunitGen b n a (k.1 + 1)) := by
  rw [AddSubmonoid.mem_closure_range_iff_of_fintype]
  rintro ⟨u, hu⟩
  simp only [smul_eq_mul] at hu
  rcases eq_or_lt_of_le (by omega : 1 ≤ a) with ha1 | ha_gt1
  · subst ha1
    have hsum_pos : 0 < ∑ k : Fin (i - 1), u k := by
      by_contra h0
      have hu0 : ∀ k : Fin (i - 1), u k = 0 := fun k ↦ by
        have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (u j)) (Finset.mem_univ k)
        omega
      simp only [hu0, zero_mul, Finset.sum_const_zero] at hu
      exact (grepunitGen_pos (n := n) (by omega) b 1 i).ne' hu
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsum_pos) with hs1 | hs2
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (i - 1), u k₀ = 1 ∧ ∀ k ≠ k₀, u k = 0 := by
        by_contra hnone
        push Not at hnone
        have hle1 : ∀ k : Fin (i - 1), u k ≤ 1 := fun k ↦ by
          have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (u j)) (Finset.mem_univ k)
          omega
        obtain ⟨k₀, _⟩ :=
          Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : Fin (i - 1), u k ≠ 0)
        have hk₀1 : u k₀ = 1 := by have := hle1 k₀; omega
        obtain ⟨k₁, hk₁_ne, _⟩ := hnone k₀ hk₀1
        have hk₁_in : k₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hk₁_ne, Finset.mem_univ _⟩
        have h2 : u k₀ + u k₁ ≤ ∑ k : Fin (i - 1), u k := by
          calc u k₀ + u k₁
              ≤ u k₀ + ∑ j ∈ Finset.univ.erase k₀, u j :=
                Nat.add_le_add_left (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (u j)) hk₁_in) _
            _ = ∑ k : Fin (i - 1), u k := Finset.add_sum_erase _ _ (Finset.mem_univ k₀)
        omega
      have hsum_eq : ∑ k : Fin (i - 1), u k * grepunitGen b n 1 (k.1 + 1) =
          grepunitGen b n 1 (k₀.1 + 1) := by
        rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hk₀.2 k hne])
          (fun h ↦ absurd (Finset.mem_univ k₀) h), hk₀.1, one_mul]
      rw [hsum_eq] at hu
      have heq := (grepunitGen_strictMonoOn (by omega) (by omega) n).injOn
        (show 1 ≤ i from by omega) (by simp) hu
      omega
    · have ha1_le : ∀ k : Fin (i - 1), grepunitGen b n 1 1 ≤ grepunitGen b n 1 (k.1 + 1) :=
        fun k ↦ (grepunitGen_strictMonoOn (by omega) (by omega) n).monotoneOn
          (by simp) (by simp) (Nat.succ_pos _)
      have hlower : 2 * grepunitGen b n 1 1 ≤
          ∑ k : Fin (i - 1), u k * grepunitGen b n 1 (k.1 + 1) := by
        calc 2 * grepunitGen b n 1 1
            ≤ (∑ k : Fin (i - 1), u k) * grepunitGen b n 1 1 := Nat.mul_le_mul_right _ hs2
          _ = ∑ k : Fin (i - 1), u k * grepunitGen b n 1 1 := Finset.sum_mul _ _ _
          _ ≤ ∑ k : Fin (i - 1), u k * grepunitGen b n 1 (k.1 + 1) :=
              Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ (ha1_le k)
      have hlt_a1 : Nat.baseRepunit b (i - 1) < Nat.baseRepunit b n :=
        baseRepunit_strictMono (by omega) (by omega : i - 1 < n)
      rw [← hu, grepunitGen_one, grepunitGen_def] at hlower
      omega
  · set S_u : ℕ := ∑ k : Fin (i - 1), u k
    have hmod_expand : ∑ k : Fin (i - 1), u k * grepunitGen b n a (k.1 + 1) =
        S_u * Nat.baseRepunit b n + a * ∑ k : Fin (i - 1), u k * Nat.baseRepunit b k.1 := by
      simp only [grepunitGen_def, Nat.add_sub_cancel, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum, S_u]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmod_expand, grepunitGen_def] at hu
    have hmod : S_u * Nat.baseRepunit b n ≡ 1 * Nat.baseRepunit b n [MOD a] := by
      rw [Nat.ModEq]
      have hl : (S_u * Nat.baseRepunit b n + a * ∑ k : Fin (i - 1), u k * Nat.baseRepunit b k.1) %
          a = (S_u * Nat.baseRepunit b n) % a := by simp [Nat.add_mod]
      have hr : (Nat.baseRepunit b n + a * Nat.baseRepunit b (i - 1)) % a =
          (Nat.baseRepunit b n) % a := by simp [Nat.add_mod]
      rw [← hl, ← hu, hr, one_mul]
    have hsu_mod : S_u ≡ 1 [MOD a] :=
      Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hcop) hmod
    have hsu_ge1 : 1 ≤ S_u := by
      by_contra h0
      have hs0 : S_u = 0 := by omega
      rw [hs0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt ha_gt1] at hsu_mod
      omega
    rcases eq_or_lt_of_le hsu_ge1 with hs1 | _hs_gt1
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (i - 1), u k₀ = 1 ∧ ∀ k ≠ k₀, u k = 0 := by
        by_contra hnone
        push Not at hnone
        have hle1 : ∀ k : Fin (i - 1), u k ≤ 1 := fun k ↦ by
          have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (u j)) (Finset.mem_univ k)
          change u k ≤ S_u at this
          omega
        obtain ⟨k₀, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : S_u ≠ 0)
        have hk₀1 : u k₀ = 1 := by have := hle1 k₀; omega
        obtain ⟨k₁, hk₁_ne, _⟩ := hnone k₀ hk₀1
        have hk₁_in : k₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hk₁_ne, Finset.mem_univ _⟩
        have h2 : u k₀ + u k₁ ≤ S_u := by
          calc u k₀ + u k₁
              ≤ u k₀ + ∑ j ∈ Finset.univ.erase k₀, u j :=
                Nat.add_le_add_left (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (u j)) hk₁_in) _
            _ = ∑ k : Fin (i - 1), u k := Finset.add_sum_erase _ _ (Finset.mem_univ k₀)
        omega
      have hsum_k₀ : ∑ k : Fin (i - 1), u k * Nat.baseRepunit b k.1 = Nat.baseRepunit b k₀.1 := by
        rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hk₀.2 k hne])
          (fun h ↦ absurd (Finset.mem_univ k₀) h), hk₀.1, one_mul]
      have hu' : Nat.baseRepunit b n + a * Nat.baseRepunit b (i - 1) =
          Nat.baseRepunit b n + a * Nat.baseRepunit b k₀.1 := by
        rw [hu, ← hs1, one_mul, hsum_k₀]
      have hrep_eq : Nat.baseRepunit b (i - 1) = Nat.baseRepunit b k₀.1 :=
        Nat.mul_left_cancel ha (Nat.add_left_cancel hu')
      have heq_idx : i - 1 = k₀.1 := (baseRepunit_strictMono (by omega)).injective hrep_eq
      omega
    · have h1a : 1 + a ≤ S_u := by
        have hsu_symm : 1 ≡ S_u [MOD a] := hsu_mod.symm
        obtain ⟨N, hN⟩ : a ∣ S_u - 1 := (Nat.modEq_iff_dvd' hsu_ge1).mp hsu_symm
        rcases Nat.eq_zero_or_pos N with rfl | hNpos
        · omega
        · have hS_eq : S_u = 1 + a * N := by omega
          nlinarith
      have hge_n1 : Nat.baseRepunit b n + a * Nat.baseRepunit b n ≤
          S_u * Nat.baseRepunit b n + a * ∑ k : Fin (i - 1), u k * Nat.baseRepunit b k.1 := by
        have h_add_n1 : Nat.baseRepunit b n + a * Nat.baseRepunit b n =
            (1 + a) * Nat.baseRepunit b n := by ring
        calc Nat.baseRepunit b n + a * Nat.baseRepunit b n
            = (1 + a) * Nat.baseRepunit b n := h_add_n1
          _ ≤ S_u * Nat.baseRepunit b n := Nat.mul_le_mul_right _ h1a
          _ ≤ S_u * Nat.baseRepunit b n + a * ∑ k : Fin (i - 1), u k * Nat.baseRepunit b k.1 :=
              Nat.le_add_right _ _
      have hlt_ni : grepunitGen b n a i < grepunitGen b n a (n + 1) :=
        grepunitGen_strictMonoOn (by omega) ha n (by simp; omega) (by simp) (by omega)
      unfold grepunitGen at hlt_ni
      simp only [Nat.add_sub_cancel] at hlt_ni
      omega

/-- When `S_a(b, n)` is a numerical semigroup with `1 < b`, `1 < n`, and `0 < a`, its unique
minimal generating set is `{a_1, …, a_n}`. -/
theorem minimalGenerators_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a)
    (hS : (grepunitSemigroup b n a).IsNumericalSemigroup) :
    (grepunitSemigroup b n a).minimalGenerators =
      Set.range (fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) := by
  have hcop : Nat.Coprime (Nat.baseRepunit b n) a :=
    (isNumericalSemigroup_grepunitSemigroup_iff b n a).mp hS
  have hclos : AddSubmonoid.closure (Set.range fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) =
      grepunitSemigroup b n a :=
    (grepunitSemigroup_eq_closure_range (by omega) b a).symm
  refine Set.Subset.antisymm (AddSubmonoid.minimalGenerators_subset_of_closure_eq hclos) ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
  refine ⟨grepunitGen_mem_grepunitSemigroup (Nat.succ_pos _) b n a,
    grepunitGen_pos (by omega) b a (k.1 + 1), ?_⟩
  intro x hxS y hyS hx_pos hy_pos hxy
  rw [mem_grepunitSemigroup_iff_exists (by omega)] at hxS hyS
  obtain ⟨ux, hux⟩ := hxS
  obtain ⟨uy, huy⟩ := hyS
  have hx_lt : x < grepunitGen b n a (k.1 + 1) := by omega
  have hy_lt : y < grepunitGen b n a (k.1 + 1) := by omega
  have hzero_of_lt : ∀ (u : Fin n → ℕ) (s : ℕ),
      ∑ j, u j * grepunitGen b n a (j.1 + 1) = s →
      s < grepunitGen b n a (k.1 + 1) →
      ∀ j : Fin n, k ≤ j → u j = 0 := by
    intro u s hus hs_lt j hjk
    by_contra hj0
    have ha_le : grepunitGen b n a (k.1 + 1) ≤ grepunitGen b n a (j.1 + 1) :=
      (grepunitGen_strictMonoOn (by omega) ha n).monotoneOn
        (by simp) (by simp) (by omega)
    have hsingle := Finset.single_le_sum (fun m _ ↦ Nat.zero_le (u m * grepunitGen b n a (m.1 + 1)))
      (Finset.mem_univ j)
    have h1j : grepunitGen b n a (j.1 + 1) ≤ u j * grepunitGen b n a (j.1 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
    omega
  have hk2 : 2 ≤ k.1 + 1 := by
    by_contra hk1
    have hk0 : k.1 = 0 := by omega
    have hux0 : ∀ j : Fin n, ux j = 0 := fun j ↦ hzero_of_lt ux x hux hx_lt j (by omega)
    simp only [hux0, zero_mul, Finset.sum_const_zero] at hux
    omega
  have hsum_cut : ∀ (w : Fin n → ℕ) (s : ℕ),
      ∑ j : Fin n, w j * grepunitGen b n a (j.1 + 1) = s →
      s < grepunitGen b n a (k.1 + 1) →
      ∑ m : Fin k.1, w ⟨m.1, by omega⟩ * grepunitGen b n a (m.1 + 1) = s := by
    intro w s hws hs_lt
    rw [← hws, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (·.1 < k.1)]
    have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k.1),
        w j * grepunitGen b n a (j.1 + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : k ≤ j := Fin.le_def.mpr (by rw [Finset.mem_filter] at hj; omega)
      simp [hzero_of_lt w s hws hs_lt j hjk]
    rw [hhi, add_zero]
    refine Finset.sum_bij (fun m _ ↦ ⟨m.1, by omega⟩) (fun m _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, m.2⟩) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hux_cut := hsum_cut ux x hux hx_lt
  have huy_cut := hsum_cut uy y huy hy_lt
  have hmem_prefix : grepunitGen b n a (k.1 + 1) ∈
      AddSubmonoid.closure (Set.range fun m : Fin (k.1 + 1 - 1) ↦ grepunitGen b n a (m.1 + 1)) := by
    rw [AddSubmonoid.mem_closure_range_iff_of_fintype]
    refine ⟨fun m ↦ ux ⟨m.1, by omega⟩ + uy ⟨m.1, by omega⟩, ?_⟩
    simp only [smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ m : Fin (k.1 + 1 - 1), ux ⟨m.1, by omega⟩ * grepunitGen b n a (m.1 + 1) =
        ∑ m : Fin k.1, ux ⟨m.1, by omega⟩ * grepunitGen b n a (m.1 + 1) := by
      refine Finset.sum_bij (fun m _ ↦ ⟨m.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun m _ ↦ ⟨⟨m.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have h2 : ∑ m : Fin (k.1 + 1 - 1), uy ⟨m.1, by omega⟩ * grepunitGen b n a (m.1 + 1) =
        ∑ m : Fin k.1, uy ⟨m.1, by omega⟩ * grepunitGen b n a (m.1 + 1) := by
      refine Finset.sum_bij (fun m _ ↦ ⟨m.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun m _ ↦ ⟨⟨m.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [h1, h2, hux_cut, huy_cut, hxy]
  exact grepunitGen_notMem_closure_prefix hb ha hcop hk2 (by omega) hmem_prefix

/-- Injectivity of the minimal generator enumeration `k ↦ a_{k+1}` on `Fin n`. -/
theorem grepunitGen_fin_injective {b n a : ℕ} (hb : 1 ≤ b) (ha : 0 < a) :
    Function.Injective (fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) := by
  intro k₁ k₂ heq
  exact Fin.ext <| by
    have := (grepunitGen_strictMonoOn hb ha n).injOn (by simp) (by simp) heq
    omega

/-- For `1 < b`, `1 < n`, `0 < a`, a numerical semigroup `S_a(b, n)` has embedding dimension
`e(S_a(b, n)) = n`. -/
theorem embeddingDimension_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a)
    (hS : (grepunitSemigroup b n a).IsNumericalSemigroup) :
    (grepunitSemigroup b n a).embeddingDimension = n := by
  rw [AddSubmonoid.embeddingDimension_def, minimalGenerators_grepunitSemigroup hb hn ha hS,
    Set.ncard_range_of_injective (grepunitGen_fin_injective (by omega) ha), Nat.card_fin]

/-- For `1 < b`, `1 < n`, `0 < a`, the multiplicity of a numerical semigroup `S_a(b, n)` equals
`r_b(n)`. -/
theorem numericalMultiplicity_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a)
    (hS : (grepunitSemigroup b n a).IsNumericalSemigroup) :
    (grepunitSemigroup b n a).numericalMultiplicity = Nat.baseRepunit b n := by
  rw [← grepunitGen_one b n a]
  apply le_antisymm
  · exact AddSubmonoid.numericalMultiplicity_le
      (grepunitGen_mem_grepunitSemigroup le_rfl b n a) (grepunitGen_pos (by omega) b a 1)
  · have hmem := AddSubmonoid.numericalMultiplicity_mem hS
    have hpos := AddSubmonoid.numericalMultiplicity_pos hS
    rw [mem_grepunitSemigroup_iff_exists (by omega)] at hmem
    obtain ⟨u, hu⟩ := hmem
    obtain ⟨k, hk⟩ : ∃ k : Fin n, u k ≠ 0 := by
      by_contra hnone
      push Not at hnone
      simp [hnone] at hu
      omega
    have hle_k : grepunitGen b n a 1 ≤ grepunitGen b n a (k.1 + 1) :=
      (grepunitGen_strictMonoOn (by omega) ha n).monotoneOn (by simp) (by simp) (Nat.succ_pos _)
    have hsingle := Finset.single_le_sum (fun m _ ↦ Nat.zero_le (u m * grepunitGen b n a (m.1 + 1)))
      (Finset.mem_univ k)
    have h1k : grepunitGen b n a (k.1 + 1) ≤ u k * grepunitGen b n a (k.1 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk)
    omega

/-- Negative minimality counterwitness: for `b = 2, n = 4, a = 5`, `S_5(2, 4)` is not a
numerical semigroup (`gcd(15, 5) = 5`), and `{15, 20}` already generates `S_5(2, 4)` so
`{15, 20, 30, 50}` is not minimal. -/
theorem not_isNumericalSemigroup_two_four_five :
    ¬ (grepunitSemigroup 2 4 5).IsNumericalSemigroup ∧
      grepunitSemigroup 2 4 5 = AddSubmonoid.closure ({15, 20} : Set ℕ) := by
  have hnot : ¬ (grepunitSemigroup 2 4 5).IsNumericalSemigroup := by
    rw [isNumericalSemigroup_grepunitSemigroup_iff]
    decide
  refine ⟨hnot, le_antisymm ?_ ?_⟩
  · rw [grepunitSemigroup_eq_closure_range (by decide), AddSubmonoid.closure_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact AddSubmonoid.subset_closure (by simp [grepunitGen_def])
    · exact AddSubmonoid.subset_closure (by simp [grepunitGen_def])
    · change grepunitGen 2 4 5 3 ∈ _
      rw [show grepunitGen 2 4 5 3 = 15 + 15 by decide]
      exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (by simp))
        (AddSubmonoid.subset_closure (by simp))
    · change grepunitGen 2 4 5 4 ∈ _
      rw [show grepunitGen 2 4 5 4 = 20 + (15 + 15) by decide]
      exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (by simp))
        (AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (by simp))
          (AddSubmonoid.subset_closure (by simp)))
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · simpa [show grepunitGen 2 4 5 1 = 15 by decide] using
        grepunitGen_mem_grepunitSemigroup (i := 1) le_rfl 2 4 5
    · simpa [show grepunitGen 2 4 5 2 = 20 by decide] using
        grepunitGen_mem_grepunitSemigroup (i := 2) (by decide) 2 4 5

end GeneratorsAndSemigroup

section ExamplesAndAffine

/-- When `b = 2` and `a = 2^n`, `S_{2^n}(2, n)` is a Mersenne numerical semigroup with first
generator `a_1 = 2^n - 1`. -/
theorem isNumericalSemigroup_mersenne (n : ℕ) :
    (grepunitSemigroup 2 n (2 ^ n)).IsNumericalSemigroup ∧
      grepunitGen 2 n (2 ^ n) 1 = 2 ^ n - 1 := by
  have hr : Nat.baseRepunit 2 n = 2 ^ n - 1 := by
    simpa using sub_one_mul_baseRepunit (b := 2) (by decide) n
  have hcop : Nat.Coprime (Nat.baseRepunit 2 n) (2 ^ n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Nat.Coprime.pow_right n (coprime_baseRepunit_self 2 hn)
  exact ⟨isNumericalSemigroup_grepunitSemigroup hcop, by rw [grepunitGen_one, hr]⟩

/-- For any `b, n : ℕ`, `S_{b^n}(b, n)` is a repunit numerical semigroup. -/
theorem isNumericalSemigroup_repunit (b n : ℕ) :
    (grepunitSemigroup b n (b ^ n)).IsNumericalSemigroup := by
  refine isNumericalSemigroup_grepunitSemigroup ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.Coprime.pow_right n (coprime_baseRepunit_self b hn)

/-- The semigroup `S_a(b, n)` is closed under the affine map `x ↦ b * x + a - (b^n - 1)` for
`1 < b` and `1 < n`. -/
theorem isClosedUnderAffineMap_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) :
    (grepunitSemigroup b n a).IsClosedUnderAffineMap b ((a : ℤ) - ((b : ℤ) ^ n - 1)) := by
  refine ⟨by omega, fun s hs hs0 ↦ ?_⟩
  have hgen : ∀ j : ℕ, 1 ≤ j →
      (grepunitGen b n a (j + 1) : ℤ) =
        (b : ℤ) * (grepunitGen b n a j : ℤ) + ((a : ℤ) - ((b : ℤ) ^ n - 1)) := by
    intro j hj
    have hsub := intCast_sub_one_mul_baseRepunit b n
    have hdef : grepunitGen b n a j = Nat.baseRepunit b n + a * Nat.baseRepunit b (j - 1) := rfl
    have hrep : Nat.baseRepunit b j = b * Nat.baseRepunit b (j - 1) + 1 := by
      have hj1 : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
      conv_lhs => rw [hj1, Nat.baseRepunit_succ]
      ring
    have hdef2 : grepunitGen b n a (j + 1) = Nat.baseRepunit b n + a * Nat.baseRepunit b j := by
      simp [grepunitGen_def]
    push_cast [hdef, hdef2, hrep] at *
    linear_combination -hsub
  rw [mem_grepunitSemigroup_iff_exists (by omega)] at hs
  obtain ⟨u, rfl⟩ := hs
  obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : Fin n, u j₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    simp [hnone] at hs0
  let s' : ℕ :=
    (∑ k ∈ Finset.univ.erase j₀, (u k * b) * grepunitGen b n a (k.1 + 1)) +
      ((u j₀ - 1) * b) * grepunitGen b n a (j₀.1 + 1) + grepunitGen b n a (j₀.1 + 2)
  have hs'_mem : s' ∈ grepunitSemigroup b n a := by
    refine AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
      (AddSubmonoid.sum_mem _ fun k _ ↦ ?_) ?_)
      (grepunitGen_mem_grepunitSemigroup (by omega) b n a)
    · simpa [smul_eq_mul] using
        AddSubmonoid.nsmul_mem _ (grepunitGen_mem_grepunitSemigroup (Nat.succ_pos _) b n a)
          (u k * b)
    · simpa [smul_eq_mul] using
        AddSubmonoid.nsmul_mem _ (grepunitGen_mem_grepunitSemigroup (Nat.succ_pos _) b n a)
          ((u j₀ - 1) * b)
  refine ⟨s', hs'_mem, ?_⟩
  have hj₀_ge1 : 1 ≤ u j₀ := Nat.pos_of_ne_zero hj₀_ne
  have hsum_split : ∑ k : Fin n, u k * grepunitGen b n a (k.1 + 1) =
      (∑ k ∈ Finset.univ.erase j₀, u k * grepunitGen b n a (k.1 + 1)) +
        u j₀ * grepunitGen b n a (j₀.1 + 1) := by
    rw [← Finset.sum_erase_add Finset.univ (fun k : Fin n ↦ u k * grepunitGen b n a (k.1 + 1))
      (Finset.mem_univ j₀)]
  have hg := hgen (j₀.1 + 1) (Nat.succ_pos _)
  have hcast_eq :
      ∑ k ∈ Finset.univ.erase j₀, (u k : ℤ) * (b : ℤ) * (grepunitGen b n a (k.1 + 1) : ℤ) =
        (b : ℤ) * ∑ k ∈ Finset.univ.erase j₀, (u k : ℤ) * (grepunitGen b n a (k.1 + 1) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  dsimp only [s']
  push_cast [hsum_split, Nat.cast_sub hj₀_ge1]
  rw [hcast_eq]
  linear_combination hg

/-- For `1 ≤ b`, the affine shift `(a : ℤ) - ((b : ℤ)^n - 1)` is positive if and only if
`b^n - 1 < a`. -/
theorem ugolini_shift_pos_iff {b : ℕ} (hb : 1 ≤ b) (n a : ℕ) :
    (0 : ℤ) < (a : ℤ) - ((b : ℤ) ^ n - 1) ↔ b ^ n - 1 < a := by
  have hpos : 1 ≤ b ^ n := Nat.one_le_pow n b hb
  have hcast : ((b ^ n - 1 : ℕ) : ℤ) = (b : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub hpos]; simp
  omega

/-- Under `1 < b`, `1 < n`, and `gcd(r_b(n), a) = 1`, we necessarily have `a ≠ b^n - 1` (since
`r_b(n) > 1` divides `b^n - 1`). -/
theorem ne_pow_sub_one_of_coprime {b n a : ℕ} (hb : 1 < b) (hn : 1 < n)
    (hcop : Nat.Coprime (Nat.baseRepunit b n) a) : a ≠ b ^ n - 1 := by
  intro heq
  have hr_gt : 1 < Nat.baseRepunit b n := one_lt_baseRepunit hb hn
  have hdvd : Nat.baseRepunit b n ∣ b ^ n - 1 :=
    ⟨b - 1, by rw [mul_comm, sub_one_mul_baseRepunit (by omega) n]⟩
  rw [← heq] at hdvd
  have hgcd := Nat.dvd_gcd dvd_rfl hdvd
  rw [hcop.gcd_eq_one] at hgcd
  exact absurd (Nat.dvd_one.mp hgcd) (by omega)

/-- Under `1 < b`, `1 < n`, and `gcd(r_b(n), a) = 1`, the affine shift
`(a : ℤ) - ((b : ℤ)^n - 1)` is nonnegative if and only if it is positive (`b^n - 1 < a`). -/
theorem ugolini_shift_nonneg_iff {b n a : ℕ} (hb : 1 < b) (hn : 1 < n)
    (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (0 : ℤ) ≤ (a : ℤ) - ((b : ℤ) ^ n - 1) ↔ b ^ n - 1 < a := by
  have hne := ne_pow_sub_one_of_coprime hb hn hcop
  have hpos : 1 ≤ b ^ n := Nat.one_le_pow n b (by omega)
  have hcast : ((b ^ n - 1 : ℕ) : ℤ) = (b : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub hpos]; simp
  omega

/-- Under `1 < b`, `1 < n`, `0 < a`, the shifted-monoid multiplicity inequality
`a^2 * r_b(n - 1)^2 < r_b(n)` holds if and only if `n = 2` and `a^2 < b + 1`. -/
theorem shifted_criterion_iff {b n a : ℕ} (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) :
    a ^ 2 * (Nat.baseRepunit b (n - 1)) ^ 2 < Nat.baseRepunit b n ↔ n = 2 ∧ a ^ 2 < b + 1 := by
  constructor
  · intro hlt
    have hn2 : n = 2 := by
      by_contra hne
      have hn3 : 3 ≤ n := by omega
      have hge_b1 : b + 1 ≤ Nat.baseRepunit b (n - 1) := by
        calc b + 1 = Nat.baseRepunit b 2 := by simp; ring
          _ ≤ Nat.baseRepunit b (n - 1) :=
              (baseRepunit_strictMono (by omega)).monotone (by omega)
      have hrep_n : Nat.baseRepunit b n = 1 + b * Nat.baseRepunit b (n - 1) := by
        have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [heq, Nat.baseRepunit_succ]
      have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha
      have hr2 : Nat.baseRepunit b n < (Nat.baseRepunit b (n - 1)) ^ 2 := by
        rw [hrep_n]
        nlinarith
      have hle : Nat.baseRepunit b n < a ^ 2 * (Nat.baseRepunit b (n - 1)) ^ 2 := by
        calc Nat.baseRepunit b n < (Nat.baseRepunit b (n - 1)) ^ 2 := hr2
          _ = 1 * (Nat.baseRepunit b (n - 1)) ^ 2 := (one_mul _).symm
          _ ≤ a ^ 2 * (Nat.baseRepunit b (n - 1)) ^ 2 := Nat.mul_le_mul_right _ ha2
      omega
    subst hn2
    refine ⟨rfl, ?_⟩
    simpa [add_comm] using hlt
  · rintro ⟨rfl, hlt⟩
    simpa [add_comm] using hlt

/-- Syzygy relation `b * a_i + a_{i+j} = b * a_{i+j-1} + a_{i+1}` for all `1 ≤ i` and
`1 ≤ j`. -/
theorem base_mul_grepunitGen_add {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (b n a : ℕ) :
    b * grepunitGen b n a i + grepunitGen b n a (i + j) =
      b * grepunitGen b n a (i + j - 1) + grepunitGen b n a (i + 1) := by
  have hij1 : i + j - 1 = (i - 1) + j := by omega
  have hij2 : i + j - 1 - 1 = (i - 1) + (j - 1) := by omega
  have hj1 : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
  have hi1 : i = (i - 1) + 1 := (Nat.sub_add_cancel hi).symm
  simp only [grepunitGen_def, Nat.add_sub_cancel]
  rw [hij2, hij1, baseRepunit_add, baseRepunit_add]
  have hrepj : Nat.baseRepunit b j = 1 + b * Nat.baseRepunit b (j - 1) := by
    conv_lhs => rw [hj1, Nat.baseRepunit_succ]
  have hrepi : Nat.baseRepunit b i = Nat.baseRepunit b (i - 1) + b ^ (i - 1) := by
    conv_lhs => rw [hi1, baseRepunit_add, baseRepunit_one, mul_one]
  rw [hrepj, hrepi]
  ring

end ExamplesAndAffine

end Papers.arxiv_2112_01106
