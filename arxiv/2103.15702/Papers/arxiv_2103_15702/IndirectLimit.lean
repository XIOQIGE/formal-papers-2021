module

/- Source paper attribution (adapted work):
Franziskus Wiesnet and Nils Köpp, "Limits of real numbers in the binary signed digit
representation", arXiv:2103.15702 (https://arxiv.org/abs/2103.15702),
DOI 10.46298/lmcs-18(3:24)2022, Copyright © 2021–2022 Franziskus Wiesnet and Nils Köpp,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode
https://creativecommons.org/licenses/by/4.0/legalcode). Provided as-is without warranties
(see Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization with
modifications; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2103_15702.CauchyRep

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Stream.Init

/-!
# Indirect Limit Theorem via Cauchy Completeness

This module formalizes the indirect proof of the binary signed-digit convergence theorem via
constructive completeness of rational Cauchy reals and analyzes the finite lookahead of the
extracted limit operator:

1. **Constructive Cauchy completeness**: `Papers.arxiv_2103_15702.cNatPos`, the diagonalized
   completeness witness `Papers.arxiv_2103_15702.cRealComplete` with shifted modulus
   `p ↦ max (M (p + 2)) ((p : ℕ) + 3)`, representation soundness
   `Papers.arxiv_2103_15702.cRealComplete_represents` and
   `Papers.arxiv_2103_15702.cRealComplete_cauchy_represents`, and the existential completeness
   theorem `Papers.arxiv_2103_15702.realComplete`.
2. **Modulus-based limit properties and `Papers.arxiv_2103_15702.sdLim_indirect`**:
   `Papers.arxiv_2103_15702.isCauchyModulus_of_convergesWithModulus`,
   `Papers.arxiv_2103_15702.abs_le_one_of_convergesWithModulus`,
   `Papers.arxiv_2103_15702.eq_of_convergesWithModulus`,
   `Papers.arxiv_2103_15702.limitProperties`, and the indirect proof
   `Papers.arxiv_2103_15702.sdLim_indirect` of closure of `Real.CoI` under modulus-witnessed
   limits.
3. **Extracted indirect limit operator and lookahead congruence**:
   `Papers.arxiv_2103_15702.cCoILim`, evaluation soundness
   `Papers.arxiv_2103_15702.evalSignedDigit_cCoILim`, the general Cauchy lookahead congruence
   `Papers.arxiv_2103_15702.cCsToStr_get_congr`, and explicit finite-prefix congruence lemmas
   `Papers.arxiv_2103_15702.cCoILim_get_congr_exact`,
   `Papers.arxiv_2103_15702.cCoILim_get_congr`, and
   `Papers.arxiv_2103_15702.cCoILim_head_congr`.
4. **Non-vacuity and erratum sharpness witnesses**: evaluation of
   `Papers.arxiv_2103_15702.cCoILim` on the non-constant geometric halving stream sequence
   `Papers.arxiv_2103_15702.geomHalvingStream`, hypothesis-sharpness checks, and the
   counterexample `Papers.arxiv_2103_15702.not_cRealComplete_literal_mod_represents` showing why
   the literal modulus `p ↦ max (M (p + 1)) ((p : ℕ) + 2)` fails the strict `< 2^{-(p + 1)}` bound
   of `Papers.arxiv_2103_15702.RatCauchy.Represents`.

## Main declarations

- `Papers.arxiv_2103_15702.cNatPos`, `Papers.arxiv_2103_15702.cRealComplete`,
  `Papers.arxiv_2103_15702.cRealComplete_represents`,
  `Papers.arxiv_2103_15702.cRealComplete_cauchy_represents`,
  `Papers.arxiv_2103_15702.realComplete`.
- `Papers.arxiv_2103_15702.isCauchyModulus_of_convergesWithModulus`,
  `Papers.arxiv_2103_15702.abs_le_one_of_convergesWithModulus`,
  `Papers.arxiv_2103_15702.eq_of_convergesWithModulus`,
  `Papers.arxiv_2103_15702.limitProperties`, `Papers.arxiv_2103_15702.sdLim_indirect`.
- `Papers.arxiv_2103_15702.cCoILim`, `Papers.arxiv_2103_15702.evalSignedDigit_cCoILim`,
  `Papers.arxiv_2103_15702.cCsToStr_get_congr`,
  `Papers.arxiv_2103_15702.cCoILim_get_congr_exact`,
  `Papers.arxiv_2103_15702.cCoILim_get_congr`, `Papers.arxiv_2103_15702.cCoILim_head_congr`.
- `Papers.arxiv_2103_15702.geomHalvingStream`,
  `Papers.arxiv_2103_15702.evalSignedDigit_cCoILim_geomHalvingStream`,
  `Papers.arxiv_2103_15702.not_cRealComplete_literal_mod_represents`.

## Source correspondence

- `limit.tex` (`arXiv:2103.15702`):
  - Section ``, Theorem `` (`SdLim`):
    `Papers.arxiv_2103_15702.sdLim_indirect`.
  - Subsection 3.2 (`Indirect approach`):
    - `` (`RealComplete`, `cRealComplete`):
      `Papers.arxiv_2103_15702.cNatPos`, `Papers.arxiv_2103_15702.cRealComplete`,
      `Papers.arxiv_2103_15702.cRealComplete_represents`,
      `Papers.arxiv_2103_15702.cRealComplete_cauchy_represents`,
      `Papers.arxiv_2103_15702.realComplete`.
    - Three-part limit properties lemma:
      `Papers.arxiv_2103_15702.isCauchyModulus_of_convergesWithModulus`,
      `Papers.arxiv_2103_15702.abs_le_one_of_convergesWithModulus`,
      `Papers.arxiv_2103_15702.eq_of_convergesWithModulus`,
      `Papers.arxiv_2103_15702.limitProperties`.
    - Indirect proof of `` and extracted term `cCoILim`:
      `Papers.arxiv_2103_15702.sdLim_indirect`, `Papers.arxiv_2103_15702.cCoILim`,
      `Papers.arxiv_2103_15702.evalSignedDigit_cCoILim`.
  - Subsection 3.3 (`Comparison`):
    - Lookahead analysis of `cCoILim`: `Papers.arxiv_2103_15702.cCsToStr_get_congr`,
      `Papers.arxiv_2103_15702.cCoILim_get_congr_exact`,
      `Papers.arxiv_2103_15702.cCoILim_get_congr`, `Papers.arxiv_2103_15702.cCoILim_head_congr`.

## Formalization Notes

- `limit.tex` (`arXiv:2103.15702`), Section ``,
  Subsection 3.2, `` (`cRealComplete` Haskell listing and modulus formula):
  - Definition `` defines `x ∈ R` with the strict inequality
    `|x - as n| < 2^{-(p + 1)}` for `n ≥ M p`, whereas the `cRealComplete` listing sets the
    modulus to `p ↦ max (M (p + 1)) (p + 2)`. Under `ConvergesWithModulus xs x M`, taking
    `n ≥ max (M (p + 1)) (p + 2)` only ensures `|x - xs n| ≤ 2^{-(p + 1)}` and
    `|xs n - (rs n).seq ((rs n).mod (cNatPos n))| < 2^{-(p + 4)}` (or `≤ (3 / 4) * 2^{-p}`
    under an inner `2^{-(p + 2)}` bound), which can reach or exceed `2^{-(p + 1)}` and fail the
    strict `< 2^{-(p + 1)}` condition of `Papers.arxiv_2103_15702.RatCauchy.Represents` (see
    `Papers.arxiv_2103_15702.not_cRealComplete_literal_mod_represents`). Using the shifted
    modulus `fun p ↦ max (M (p + 2)) ((p : ℕ) + 3)` in `Papers.arxiv_2103_15702.cRealComplete`
    restores strict `< 2^{-(p + 1)}` precision
    (`Papers.arxiv_2103_15702.cRealComplete_represents`).
- Minor expository notes in Subsections 3.2–3.3:
  - The three-part limit properties lemma in Subsection 3.2 states `M, N ∈ Mon`, though all three
    parts follow without monotonicity; our Lean statements omit those unused hypotheses.
  - Subsection 3.3 summarizes the lookahead of the `n`-th digit of `cCoILim M F` as `M (4 + n)`,
    whereas unfolding `cRealComplete` and `cCsToStr` evaluates `M` at `p + 2` with `p = n + 3`
    (i.e. `n + 5` under the unshifted modulus, and `n + 6` with prefix length `m + 3` under the
    repaired moduli of `Papers.arxiv_2103_15702.cRealComplete` and
    `Papers.arxiv_2103_15702.cStrToCs`), and digit `n` depends on all steps `j ≤ n` (bounded by
    `max (M ⟨n + 6, ...⟩) (n + 6)` when `M` is monotone, proved in
    `Papers.arxiv_2103_15702.cCoILim_get_congr`).
-/

public section

namespace Papers.arxiv_2103_15702

open Real PaperLib.Real
open scoped Stream'

/-! ### Private arithmetic helpers -/

private lemma two_zpow_sub_one_add_self (k : ℤ) :
    (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  ring

private lemma exists_pnat_two_zpow_neg_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ+, (2 : ℝ) ^ (-(p : ℤ)) < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨⟨k + 1, Nat.succ_pos k⟩, ?_⟩
  have hle : (2 : ℝ) ^ (-((⟨k + 1, Nat.succ_pos k⟩ : ℕ+) : ℤ)) ≤ (1 / 2 : ℝ) ^ k := by
    have hexp : -((⟨k + 1, Nat.succ_pos k⟩ : ℕ+) : ℤ) = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  exact hle.trans_lt hk

/-! ### Constructive completeness witness and `RealComplete` -/

section ConstructiveCompleteness

/-- Canonical positive integer `n + 1 : ℕ+` corresponding to `n : ℕ`. -/
@[expose]
def cNatPos (n : ℕ) : ℕ+ :=
  ⟨n + 1, Nat.succ_pos n⟩

/-- Definitional expansion of `cNatPos`. -/
lemma cNatPos_def (n : ℕ) : cNatPos n = ⟨n + 1, Nat.succ_pos n⟩ :=
  rfl

/-- Underlying natural number value of `cNatPos n`. -/
@[simp]
lemma cNatPos_coe (n : ℕ) : ((cNatPos n : ℕ+) : ℕ) = n + 1 :=
  rfl

/-- Constructive completeness witness mapping a sequence of Cauchy representations `rs` and a
convergence modulus `M` to the diagonalized rational sequence
`n ↦ (rs n).seq ((rs n).mod (cNatPos n))` with modulus `p ↦ max (M (p + 2)) ((p : ℕ) + 3)`. -/
@[expose]
def cRealComplete (rs : ℕ → RatCauchy) (M : ℕ+ → ℕ) : RatCauchy :=
  ⟨fun n ↦ (rs n).seq ((rs n).mod (cNatPos n)), fun p ↦ max (M (p + 2)) ((p : ℕ) + 3)⟩

/-- Definitional expansion of `cRealComplete`. -/
lemma cRealComplete_def (rs : ℕ → RatCauchy) (M : ℕ+ → ℕ) :
    cRealComplete rs M =
      ⟨fun n ↦ (rs n).seq ((rs n).mod (cNatPos n)), fun p ↦ max (M (p + 2)) ((p : ℕ) + 3)⟩ :=
  rfl

/-- Sequence projection of `cRealComplete`. -/
@[simp]
lemma cRealComplete_seq (rs : ℕ → RatCauchy) (M : ℕ+ → ℕ) (n : ℕ) :
    (cRealComplete rs M).seq n = (rs n).seq ((rs n).mod (cNatPos n)) :=
  rfl

/-- Modulus projection of `cRealComplete`. -/
@[simp]
lemma cRealComplete_mod (rs : ℕ → RatCauchy) (M : ℕ+ → ℕ) (p : ℕ+) :
    (cRealComplete rs M).mod p = max (M (p + 2)) ((p : ℕ) + 3) :=
  rfl

/-- Soundness of `cRealComplete`: if `M` is monotone, each `rs n` represents `xs n`, and
`xs` converges to `x` with modulus `M`, then `cRealComplete rs M` represents `x`. -/
theorem cRealComplete_represents {xs : ℕ → ℝ} {x : ℝ} {rs : ℕ → RatCauchy} {M : ℕ+ → ℕ}
    (hM : Monotone M) (hrs : ∀ n, (rs n).Represents (xs n))
    (hconv : ConvergesWithModulus xs x M) :
    (cRealComplete rs M).Represents x := by
  rw [ratCauchy_represents_iff]
  refine ⟨fun a b hab ↦ ?_, fun p n hn ↦ ?_⟩
  · simp only [cRealComplete_mod]
    exact max_le_max (hM (add_le_add hab le_rfl))
      (Nat.add_le_add_right ((PNat.coe_le_coe a b).mpr hab) 3)
  · simp only [cRealComplete_mod, max_le_iff] at hn
    simp only [cRealComplete_seq]
    have hconv' : |x - xs n| ≤ (2 : ℝ) ^ (-((p + 2 : ℕ+) : ℤ)) :=
      (convergesWithModulus_iff.mp hconv) (p + 2) n hn.1
    have hrs' : |xs n - ((rs n).seq ((rs n).mod (cNatPos n)) : ℝ)| <
        (2 : ℝ) ^ (-(((cNatPos n : ℕ+) : ℤ) + 1)) :=
      (ratCauchy_represents_iff.mp (hrs n)).2 (cNatPos n) ((rs n).mod (cNatPos n)) le_rfl
    have hp2 : -((p + 2 : ℕ+) : ℤ) = -((p : ℤ) + 1) - 1 := by
      have hp_eq : ((p + 2 : ℕ+) : ℤ) = (p : ℤ) + 2 := by simp
      omega
    have hcn_le : (2 : ℝ) ^ (-(((cNatPos n : ℕ+) : ℤ) + 1)) ≤ (2 : ℝ) ^ (-((p : ℤ) + 1) - 1) := by
      refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
      have hcn : ((cNatPos n : ℕ+) : ℤ) = (n : ℤ) + 1 := by
        simp [cNatPos_coe]
      omega
    have htri : |x - ((rs n).seq ((rs n).mod (cNatPos n)) : ℝ)| ≤
        |x - xs n| + |xs n - ((rs n).seq ((rs n).mod (cNatPos n)) : ℝ)| :=
      abs_sub_le x (xs n) _
    rw [hp2] at hconv'
    have hsum_lt : |x - xs n| + |xs n - ((rs n).seq ((rs n).mod (cNatPos n)) : ℝ)| <
        (2 : ℝ) ^ (-((p : ℤ) + 1) - 1) + (2 : ℝ) ^ (-((p : ℤ) + 1) - 1) :=
      add_lt_add_of_le_of_lt hconv' (hrs'.trans_le hcn_le)
    rw [two_zpow_sub_one_add_self] at hsum_lt
    exact htri.trans_lt hsum_lt

private lemma cauchySeq_of_isCauchyModulus {xs : ℕ → ℝ} {M : ℕ+ → ℕ}
    (hcau : IsCauchyModulus xs M) : CauchySeq xs := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_pnat_two_zpow_neg_lt hε
  refine ⟨M p, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact ((isCauchyModulus_iff.mp hcau) p m n hm hn).trans_lt hp

private lemma convergesWithModulus_of_isCauchyModulus_tendsto {xs : ℕ → ℝ} {x : ℝ} {M : ℕ+ → ℕ}
    (hcau : IsCauchyModulus xs M) (htend : Filter.Tendsto xs Filter.atTop (nhds x)) :
    ConvergesWithModulus xs x M := by
  rw [convergesWithModulus_iff]
  intro p m hm
  have hlim : Filter.Tendsto (fun n ↦ |xs n - xs m|) Filter.atTop (nhds |x - xs m|) :=
    (htend.sub_const (xs m)).abs
  have hev : ∀ᶠ n in Filter.atTop, |xs n - xs m| ≤ (2 : ℝ) ^ (-(p : ℤ)) :=
    Filter.eventually_atTop.mpr ⟨M p, fun n hn ↦ (isCauchyModulus_iff.mp hcau) p n m hn hm⟩
  exact le_of_tendsto hlim hev

/-- If `M` is monotone, each `rs n` represents `xs n`, and `xs` is Cauchy with modulus `M`, then
`xs` converges with modulus `M` to a limit `x` represented by `cRealComplete rs M`. -/
theorem cRealComplete_cauchy_represents {xs : ℕ → ℝ} {rs : ℕ → RatCauchy} {M : ℕ+ → ℕ}
    (hM : Monotone M) (hrs : ∀ n, (rs n).Represents (xs n))
    (hcau : IsCauchyModulus xs M) :
    ∃ x : ℝ, (cRealComplete rs M).Represents x ∧ ConvergesWithModulus xs x M := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_isCauchyModulus hcau)
  have hconv : ConvergesWithModulus xs x M :=
    convergesWithModulus_of_isCauchyModulus_tendsto hcau hx
  exact ⟨x, cRealComplete_represents hM hrs hconv, hconv⟩

/-- Completeness of `CauchyRealSet`: every sequence in `CauchyRealSet` that is Cauchy with respect
to a monotone modulus `M` converges with modulus `M` to a limit in `CauchyRealSet`. -/
theorem realComplete {xs : ℕ → ℝ} {M : ℕ+ → ℕ} (hM : Monotone M)
    (hxs : ∀ n, xs n ∈ CauchyRealSet) (hcau : IsCauchyModulus xs M) :
    ∃ x ∈ CauchyRealSet, ConvergesWithModulus xs x M := by
  choose rs hrs using fun n ↦ mem_cauchyRealSet_iff.mp (hxs n)
  obtain ⟨x, hrep, hconv⟩ := cRealComplete_cauchy_represents hM hrs hcau
  exact ⟨x, mem_cauchyRealSet_iff.mpr ⟨cRealComplete rs M, hrep⟩, hconv⟩

end ConstructiveCompleteness

/-! ### Limit properties and indirect convergence theorem -/

section IndirectLimit

/-- Every sequence converging with modulus `M` is Cauchy with shifted modulus `p ↦ M (p + 1)`. -/
theorem isCauchyModulus_of_convergesWithModulus {xs : ℕ → ℝ} {x : ℝ} {M : ℕ+ → ℕ}
    (hconv : ConvergesWithModulus xs x M) :
    IsCauchyModulus xs (fun p ↦ M (p + 1)) := by
  rw [isCauchyModulus_iff]
  intro p m n hm hn
  have hm' : |x - xs m| ≤ (2 : ℝ) ^ (-((p + 1 : ℕ+) : ℤ)) :=
    (convergesWithModulus_iff.mp hconv) (p + 1) m hm
  have hn' : |x - xs n| ≤ (2 : ℝ) ^ (-((p + 1 : ℕ+) : ℤ)) :=
    (convergesWithModulus_iff.mp hconv) (p + 1) n hn
  have htri : |xs m - xs n| ≤ |x - xs m| + |x - xs n| := by
    rw [abs_sub_comm x (xs m)]
    exact abs_sub_le (xs m) x (xs n)
  have hexp : -((p + 1 : ℕ+) : ℤ) = -(p : ℤ) - 1 := by
    have hp : ((p + 1 : ℕ+) : ℤ) = (p : ℤ) + 1 := by simp
    omega
  have hadd : (2 : ℝ) ^ (-((p + 1 : ℕ+) : ℤ)) + (2 : ℝ) ^ (-((p + 1 : ℕ+) : ℤ)) =
      (2 : ℝ) ^ (-(p : ℤ)) := by
    rw [hexp, two_zpow_sub_one_add_self]
  linarith

/-- If `xs` converges with a modulus `M` to `x` and `|xs n| ≤ 1` for all `n`, then `|x| ≤ 1`. -/
theorem abs_le_one_of_convergesWithModulus {xs : ℕ → ℝ} {x : ℝ} {M : ℕ+ → ℕ}
    (hconv : ConvergesWithModulus xs x M) (hbdd : ∀ n, |xs n| ≤ 1) : |x| ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨p, hp⟩ := exists_pnat_two_zpow_neg_lt hε
  have htri : |x| ≤ |x - xs (M p)| + |xs (M p)| := by
    simpa [sub_add_cancel] using abs_add_le (x - xs (M p)) (xs (M p))
  have hc : |x - xs (M p)| ≤ (2 : ℝ) ^ (-(p : ℤ)) :=
    (convergesWithModulus_iff.mp hconv) p (M p) le_rfl
  have hb : |xs (M p)| ≤ 1 := hbdd (M p)
  linarith

/-- Limits with respect to convergence moduli are unique. -/
theorem eq_of_convergesWithModulus {xs : ℕ → ℝ} {x y : ℝ} {M N : ℕ+ → ℕ}
    (hx : ConvergesWithModulus xs x M) (hy : ConvergesWithModulus xs y N) : x = y := by
  have hle : |x - y| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p, hp⟩ := exists_pnat_two_zpow_neg_lt hε
    let n := max (M (p + 1)) (N (p + 1))
    have hxn : |x - xs n| ≤ (2 : ℝ) ^ (-((p + 1 : ℕ+) : ℤ)) :=
      (convergesWithModulus_iff.mp hx) (p + 1) n (le_max_left _ _)
    have hyn : |y - xs n| ≤ (2 : ℝ) ^ (-((p + 1 : ℕ+) : ℤ)) :=
      (convergesWithModulus_iff.mp hy) (p + 1) n (le_max_right _ _)
    have htri : |x - y| ≤ |x - xs n| + |y - xs n| := by
      rw [abs_sub_comm y (xs n)]
      exact abs_sub_le x (xs n) y
    have hexp : -((p + 1 : ℕ+) : ℤ) = -(p : ℤ) - 1 := by
      have hp_val : ((p + 1 : ℕ+) : ℤ) = (p : ℤ) + 1 := by simp
      omega
    have hadd : (2 : ℝ) ^ (-((p + 1 : ℕ+) : ℤ)) + (2 : ℝ) ^ (-((p + 1 : ℕ+) : ℤ)) =
        (2 : ℝ) ^ (-(p : ℤ)) := by
      rw [hexp, two_zpow_sub_one_add_self]
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Bundled three-part limit properties for sequences converging with a modulus: `xs` is Cauchy
with shifted modulus `p ↦ M (p + 1)`, boundedness `|xs n| ≤ 1` transfers to `|x| ≤ 1`, and limits
with respect to convergence moduli are unique. -/
theorem limitProperties {xs : ℕ → ℝ} {M : ℕ+ → ℕ} {x : ℝ}
    (hconv : ConvergesWithModulus xs x M) :
    IsCauchyModulus xs (fun p ↦ M (p + 1)) ∧
      ((∀ n, |xs n| ≤ 1) → |x| ≤ 1) ∧
      (∀ y N, ConvergesWithModulus xs y N → x = y) :=
  ⟨isCauchyModulus_of_convergesWithModulus hconv,
    abs_le_one_of_convergesWithModulus hconv,
    fun _ _ hy ↦ eq_of_convergesWithModulus hconv hy⟩

/-- Indirect proof of the convergence theorem (`SdLim`): if `M` is monotone, every
`xs n ∈ Real.CoI`, and `xs` converges to `x` with modulus `M`, then `x ∈ Real.CoI`. -/
theorem sdLim_indirect {x : ℝ} {xs : ℕ → ℝ} {M : ℕ+ → ℕ} (hM : Monotone M)
    (hxs : ∀ n, xs n ∈ CoI) (hconv : ConvergesWithModulus xs x M) : x ∈ CoI := by
  have hcs : ∀ n, xs n ∈ CauchyRealSet ∧ |xs n| ≤ 1 := fun n ↦ strToCs (hxs n)
  have hcau : IsCauchyModulus xs (fun p ↦ M (p + 1)) :=
    isCauchyModulus_of_convergesWithModulus hconv
  have hMshift : Monotone (fun p : ℕ+ ↦ M (p + 1)) := fun _ _ hab ↦ hM (add_le_add hab le_rfl)
  obtain ⟨y, hyR, hyconv⟩ := realComplete hMshift (fun n ↦ (hcs n).1) hcau
  have hyabs : |y| ≤ 1 := abs_le_one_of_convergesWithModulus hyconv (fun n ↦ (hcs n).2)
  have hyx : y = x := eq_of_convergesWithModulus hyconv hconv
  exact coICompat (csToStr hyR hyabs) hyx

end IndirectLimit

/-! ### Extracted indirect limit algorithm and lookahead analysis -/

section ExtractedLimit

/-- Extracted indirect limit algorithm mapping a convergence modulus `M` and a sequence of
signed-digit streams `F` to a signed-digit stream representing the limit. -/
@[expose]
def cCoILim (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) : Stream' SignedDigit :=
  cCsToStr (cRealComplete (fun n ↦ cStrToCs (F n)) (fun p ↦ M (p + 1)))

/-- Definitional expansion of `cCoILim`. -/
lemma cCoILim_def (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    cCoILim M F = cCsToStr (cRealComplete (fun n ↦ cStrToCs (F n)) (fun p ↦ M (p + 1))) :=
  rfl

/-- Correctness of `cCoILim`: if `M` is monotone and `fun n ↦ Real.evalSignedDigit (F n)`
converges to `x` with modulus `M`, then `Real.evalSignedDigit (cCoILim M F) = x`. -/
theorem evalSignedDigit_cCoILim {x : ℝ} {M : ℕ+ → ℕ} {F : ℕ → Stream' SignedDigit}
    (hM : Monotone M) (hconv : ConvergesWithModulus (fun n ↦ evalSignedDigit (F n)) x M) :
    evalSignedDigit (cCoILim M F) = x := by
  have hMshift : Monotone (fun p : ℕ+ ↦ M (p + 1)) := fun _ _ hab ↦ hM (add_le_add hab le_rfl)
  have hconvShift : ConvergesWithModulus (fun n ↦ evalSignedDigit (F n)) x (fun p ↦ M (p + 1)) := by
    rw [convergesWithModulus_iff] at hconv ⊢
    intro p n hn
    refine (hconv (p + 1) n hn).trans ?_
    refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hp : ((p + 1 : ℕ+) : ℤ) = (p : ℤ) + 1 := by simp
    omega
  have hrep : (cRealComplete (fun n ↦ cStrToCs (F n)) (fun p ↦ M (p + 1))).Represents x :=
    cRealComplete_represents hMshift (fun n ↦ cStrToCs_represents (F n)) hconvShift
  have hxabs : |x| ≤ 1 :=
    abs_le_one_of_convergesWithModulus hconv (fun n ↦ abs_evalSignedDigit_le_one (F n))
  rw [cCoILim_def]
  exact evalSignedDigit_cCsToStr hrep hxabs

private lemma cCsToStrAux_fst_congr {r₁ r₂ : RatCauchy}
    (hseq : r₁.seq (r₁.mod 3) = r₂.seq (r₂.mod 3)) :
    (cCsToStrAux r₁).1 = (cCsToStrAux r₂).1 := by
  rw [cCsToStrAux_def, cCsToStrAux_def, hseq]
  split_ifs <;> rfl

/-- Finite-prefix lookahead congruence for `cCsToStr`: the `n`-th digit `(cCsToStr r).get n`
depends only on `r.mod p` and `r.seq (r.mod p)` for positive indices `3 ≤ (p : ℕ) ≤ n + 3`. -/
theorem cCsToStr_get_congr :
    ∀ (n : ℕ) {r₁ r₂ : RatCauchy},
      (∀ p : ℕ+, 3 ≤ (p : ℕ) → (p : ℕ) ≤ n + 3 →
        r₁.mod p = r₂.mod p ∧ r₁.seq (r₁.mod p) = r₂.seq (r₂.mod p)) →
      (cCsToStr r₁).get n = (cCsToStr r₂).get n
  | 0, r₁, r₂, h => by
    have h3 := h 3 (by decide) (by decide)
    change (cCsToStr r₁).head = (cCsToStr r₂).head
    rw [head_cCsToStr, head_cCsToStr]
    exact cCsToStrAux_fst_congr h3.2
  | n + 1, r₁, r₂, h => by
    rw [← Stream'.get_tail, ← Stream'.get_tail, tail_cCsToStr, tail_cCsToStr]
    have h3_le : ((3 : ℕ+) : ℕ) ≤ (n + 1) + 3 := by
      change 3 ≤ (n + 1) + 3
      omega
    have h3 := h 3 (by decide) h3_le
    have hfst : (cCsToStrAux r₁).1 = (cCsToStrAux r₂).1 := cCsToStrAux_fst_congr h3.2
    refine cCsToStr_get_congr n (r₁ := (cCsToStrAux r₁).2) (r₂ := (cCsToStrAux r₂).2) ?_
    intro p hp3 hpn
    have hp1 : 3 ≤ ((p + 1 : ℕ+) : ℕ) := by
      have hp_val : ((p + 1 : ℕ+) : ℕ) = (p : ℕ) + 1 := rfl
      omega
    have hpn1 : ((p + 1 : ℕ+) : ℕ) ≤ (n + 1) + 3 := by
      have hp_val : ((p + 1 : ℕ+) : ℕ) = (p : ℕ) + 1 := rfl
      omega
    have hnext := h (p + 1) hp1 hpn1
    refine ⟨?_, ?_⟩
    · rw [cCsToStrAux_snd_mod, cCsToStrAux_snd_mod]
      exact hnext.1
    · rw [cCsToStrAux_snd_mod, cCsToStrAux_snd_mod, cCsToStrAux_snd_seq, cCsToStrAux_snd_seq,
        hfst, hnext.2]

private lemma cRealComplete_cStrToCs_seq_eq (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) (m : ℕ) :
    (cRealComplete (fun k ↦ cStrToCs (F k)) (fun p ↦ M (p + 1))).seq m =
      ratPartialSumSignedDigit (F m) (m + 3) := by
  rw [cRealComplete_seq, cStrToCs_seq_eq, cStrToCs_mod, cNatPos_coe]

private lemma cRealComplete_cStrToCs_mod_eq (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) (p : ℕ+) :
    (cRealComplete (fun k ↦ cStrToCs (F k)) (fun p ↦ M (p + 1))).mod p =
      max (M (p + 3)) ((p : ℕ) + 3) := by
  rw [cRealComplete_mod]
  rfl

/-- Exact step-wise lookahead congruence for `cCoILim`: the `n`-th digit
`(cCoILim M F).get n` depends only on the first `m + 3` digits of `F m` at the `n + 1`
queried indices `m = max (M ⟨j + 6, _⟩) (j + 6)` for `j ≤ n`. -/
theorem cCoILim_get_congr_exact {M : ℕ+ → ℕ} {F G : ℕ → Stream' SignedDigit} (n : ℕ)
    (hfg : ∀ j ≤ n,
      let m := max (M ⟨j + 6, Nat.succ_pos (j + 5)⟩) (j + 6)
      ∀ i < m + 3, (F m).get i = (G m).get i) :
    (cCoILim M F).get n = (cCoILim M G).get n := by
  rw [cCoILim_def, cCoILim_def]
  refine cCsToStr_get_congr n ?_
  intro p hp3 hpn
  have hmod :
      (cRealComplete (fun k ↦ cStrToCs (F k)) (fun q ↦ M (q + 1))).mod p =
        (cRealComplete (fun k ↦ cStrToCs (G k)) (fun q ↦ M (q + 1))).mod p := by
    rw [cRealComplete_cStrToCs_mod_eq, cRealComplete_cStrToCs_mod_eq]
  refine ⟨hmod, ?_⟩
  rw [hmod, cRealComplete_cStrToCs_seq_eq, cRealComplete_cStrToCs_seq_eq,
    cRealComplete_cStrToCs_mod_eq]
  let j : ℕ := (p : ℕ) - 3
  have hj : j ≤ n := by omega
  have hp_eq : p + 3 = ⟨j + 6, Nat.succ_pos (j + 5)⟩ := by
    apply Subtype.ext
    change (p : ℕ) + 3 = j + 6
    omega
  have hp_val : (p : ℕ) + 3 = j + 6 := by omega
  rw [hp_eq, hp_val]
  simp only [ratPartialSumSignedDigit_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < max (M ⟨j + 6, Nat.succ_pos (j + 5)⟩) (j + 6) + 3 := Finset.mem_range.mp hi
  rw [hfg j hj i hi']

/-- Lookahead congruence for `cCoILim` under a monotone modulus `M`: the `n`-th digit
`(cCoILim M F).get n` depends only on the first `m + 3` digits `(F m).get i` (`i < m + 3`)
for `m ≤ max (M ⟨n + 6, Nat.succ_pos (n + 5)⟩) (n + 6)`. -/
theorem cCoILim_get_congr {M : ℕ+ → ℕ} {F G : ℕ → Stream' SignedDigit} (n : ℕ)
    (hM : Monotone M)
    (hfg : ∀ m ≤ max (M ⟨n + 6, Nat.succ_pos (n + 5)⟩) (n + 6),
      ∀ i < m + 3, (F m).get i = (G m).get i) :
    (cCoILim M F).get n = (cCoILim M G).get n := by
  refine cCoILim_get_congr_exact n fun j hj i hi ↦ ?_
  have hle_pnat : (⟨j + 6, Nat.succ_pos (j + 5)⟩ : ℕ+) ≤ ⟨n + 6, Nat.succ_pos (n + 5)⟩ :=
    (PNat.coe_le_coe _ _).mpr (by change j + 6 ≤ n + 6; omega)
  have hm_le : max (M ⟨j + 6, Nat.succ_pos (j + 5)⟩) (j + 6) ≤
      max (M ⟨n + 6, Nat.succ_pos (n + 5)⟩) (n + 6) :=
    max_le_max (hM hle_pnat) (by omega)
  exact hfg _ hm_le i hi

/-- Head-digit lookahead congruence for `cCoILim`: `(cCoILim M F).head` depends solely
on the first `k + 3` digits of the single stream `F k` at `k = max (M 6) 6`. -/
theorem cCoILim_head_congr {M : ℕ+ → ℕ} {F G : ℕ → Stream' SignedDigit}
    (hfg : ∀ i < max (M 6) 6 + 3,
      (F (max (M 6) 6)).get i = (G (max (M 6) 6)).get i) :
    (cCoILim M F).head = (cCoILim M G).head := by
  change (cCoILim M F).get 0 = (cCoILim M G).get 0
  refine cCoILim_get_congr_exact 0 fun j hj i hi ↦ ?_
  obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
  exact hfg i hi

end ExtractedLimit

/-! ### Non-vacuity and erratum sharpness witnesses -/

section NonVacuity

/-- Non-constant geometric halving sequence of signed-digit streams starting from `1, 1, ...` and
prepending `n` leading zeros at index `n`, representing `2^{-n}`. -/
@[expose]
def geomHalvingStream (n : ℕ) : Stream' SignedDigit :=
  Nat.rec (Stream'.const .one) (fun _ u ↦ .zero :: u) n

/-- Definitional expansion of `geomHalvingStream`. -/
lemma geomHalvingStream_def (n : ℕ) :
    geomHalvingStream n = Nat.rec (Stream'.const .one) (fun _ u ↦ .zero :: u) n :=
  rfl

/-- Base case of `geomHalvingStream`. -/
@[simp]
lemma geomHalvingStream_zero : geomHalvingStream 0 = Stream'.const .one :=
  rfl

/-- Recursive step of `geomHalvingStream`. -/
@[simp]
lemma geomHalvingStream_succ (n : ℕ) :
    geomHalvingStream (n + 1) = .zero :: geomHalvingStream n :=
  rfl

/-- `geomHalvingStream n` evaluates to `2^{-n}`. -/
theorem evalSignedDigit_geomHalvingStream (n : ℕ) :
    evalSignedDigit (geomHalvingStream n) = (2 : ℝ) ^ (-(n : ℤ)) := by
  induction n with
  | zero =>
    simp [geomHalvingStream_zero]
  | succ n ih =>
    rw [geomHalvingStream_succ, evalSignedDigit_cons, SignedDigit.toReal_zero, zero_add, ih]
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [div_eq_mul_inv]

/-- `geomHalvingStream` evaluates to a non-constant sequence converging to `0` with the
identity modulus `p ↦ (p : ℕ)`. -/
theorem convergesWithModulus_geomHalvingStream :
    ConvergesWithModulus (fun n ↦ evalSignedDigit (geomHalvingStream n)) 0 (fun p ↦ (p : ℕ)) := by
  rw [convergesWithModulus_iff]
  intro p n hn
  rw [evalSignedDigit_geomHalvingStream, zero_sub, abs_neg,
    abs_of_nonneg (zpow_nonneg (by norm_num) _)]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

/-- Non-vacuity witness for `cCoILim`: applying `cCoILim` with modulus `p ↦ (p : ℕ)`
to `geomHalvingStream` yields a stream evaluating to `0`. -/
theorem evalSignedDigit_cCoILim_geomHalvingStream :
    evalSignedDigit (cCoILim (fun p ↦ (p : ℕ)) geomHalvingStream) = 0 :=
  evalSignedDigit_cCoILim (fun _ _ hab ↦ (PNat.coe_le_coe _ _).mpr hab)
    convergesWithModulus_geomHalvingStream

/-- Non-vacuity witness for `sdLim_indirect` on `geomHalvingStream`. -/
theorem sdLim_indirect_geomHalvingStream : (0 : ℝ) ∈ CoI :=
  sdLim_indirect (fun _ _ hab ↦ (PNat.coe_le_coe _ _).mpr hab)
    (fun n ↦ evalSignedDigit_mem_coI (geomHalvingStream n))
    convergesWithModulus_geomHalvingStream

private lemma ratPartialSumSignedDigit_geomHalvingStream_six :
    ratPartialSumSignedDigit (geomHalvingStream 6) 9 = 7 / 512 := by
  have h0 : (geomHalvingStream 6).get 0 = .zero := rfl
  have h1 : (geomHalvingStream 6).get 1 = .zero := rfl
  have h2 : (geomHalvingStream 6).get 2 = .zero := rfl
  have h3 : (geomHalvingStream 6).get 3 = .zero := rfl
  have h4 : (geomHalvingStream 6).get 4 = .zero := rfl
  have h5 : (geomHalvingStream 6).get 5 = .zero := rfl
  have h6 : (geomHalvingStream 6).get 6 = .one := rfl
  have h7 : (geomHalvingStream 6).get 7 = .one := rfl
  have h8 : (geomHalvingStream 6).get 8 = .one := rfl
  simp only [ratPartialSumSignedDigit_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  norm_num

/-- Concrete head-digit computation for `cCoILim (fun p ↦ (p : ℕ)) geomHalvingStream`. -/
theorem head_cCoILim_geomHalvingStream :
    (cCoILim (fun p ↦ (p : ℕ)) geomHalvingStream).head = .zero := by
  rw [cCoILim_def, head_cCsToStr, cCsToStrAux_def]
  have hmod :
      (cRealComplete (fun k ↦ cStrToCs (geomHalvingStream k))
        (fun q ↦ ((q + 1 : ℕ+) : ℕ))).mod 3 = 6 := by
    rw [cRealComplete_cStrToCs_mod_eq]
    rfl
  have hseq :
      (cRealComplete (fun k ↦ cStrToCs (geomHalvingStream k))
        (fun q ↦ ((q + 1 : ℕ+) : ℕ))).seq 6 = 7 / 512 := by
    rw [cRealComplete_cStrToCs_seq_eq]
    exact ratPartialSumSignedDigit_geomHalvingStream_six
  rw [hmod, hseq]
  norm_num

/-- Lookahead witness: replacing `geomHalvingStream` at every index `m ≠ 6` or beyond the
first `9` digits leaves the head digit of `cCoILim (fun p ↦ (p : ℕ)) geomHalvingStream`
equal to `.zero`. -/
theorem head_cCoILim_geomHalvingStream_truncated :
    let G : ℕ → Stream' SignedDigit := fun m ↦
      fun i ↦ if m = 6 ∧ i < 9 then (geomHalvingStream 6).get i else .one
    (cCoILim (fun p ↦ (p : ℕ)) G).head = .zero := by
  intro G
  have hcongr :
      (cCoILim (fun p ↦ (p : ℕ)) geomHalvingStream).head =
        (cCoILim (fun p ↦ (p : ℕ)) G).head := by
    refine cCoILim_head_congr fun i hi ↦ ?_
    have hmax : max (((6 : ℕ+) : ℕ)) 6 = 6 := rfl
    rw [hmax] at hi ⊢
    change (geomHalvingStream 6).get i =
      if 6 = 6 ∧ i < 9 then (geomHalvingStream 6).get i else SignedDigit.one
    split_ifs with h
    · rfl
    · exact absurd ⟨rfl, hi⟩ h
  rw [← hcongr, head_cCoILim_geomHalvingStream]

/-- Erratum counterexample for the modulus in `cRealComplete` (`arXiv:2103.15702`, Subsection 3.2):
using the literal unshifted modulus `p ↦ max (M (p + 1)) ((p : ℕ) + 2)` yields sequences `xs`,
`rs`, and a monotone modulus `M` satisfying all hypotheses of `RealComplete` (and converging to
`0` with modulus `M`), yet failing the strict `< 2^{-(p + 1)}` requirement of
`RatCauchy.Represents` at `p = 1`, `n = 3`. -/
theorem not_cRealComplete_literal_mod_represents :
    ∃ (xs : ℕ → ℝ) (rs : ℕ → RatCauchy) (M : ℕ+ → ℕ),
      Monotone M ∧ (∀ n, (rs n).Represents (xs n)) ∧ IsCauchyModulus xs M ∧
      ConvergesWithModulus xs 0 M ∧
      ¬ ∃ x : ℝ,
        ({ seq := fun n ↦ (rs n).seq ((rs n).mod (cNatPos n)),
           mod := fun p ↦ max (M (p + 1)) ((p : ℕ) + 2) } : RatCauchy).Represents x ∧
        ConvergesWithModulus xs x M := by
  let xs : ℕ → ℝ := fun n ↦ if n ≤ 3 then 1 / 4 else 0
  let rs : ℕ → RatCauchy := fun n ↦ RatCauchy.const (if n ≤ 3 then (1 / 4 : ℚ) else 0)
  let M : ℕ+ → ℕ := fun p ↦ if (p : ℕ) ≤ 2 then 3 else 4
  have hM : Monotone M := by
    intro a b hab
    have hab' : (a : ℕ) ≤ (b : ℕ) := (PNat.coe_le_coe a b).mpr hab
    dsimp only [M]
    split_ifs <;> omega
  have hrs : ∀ n, (rs n).Represents (xs n) := by
    intro n
    dsimp only [rs, xs]
    split_ifs
    · simpa using RatCauchy.const_represents (1 / 4)
    · simpa using RatCauchy.const_represents 0
  have hp_ge_quarter : ∀ p : ℕ+, (p : ℕ) ≤ 2 → (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
    intro p hp
    have hpow : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
    rw [hpow]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hcau : IsCauchyModulus xs M := by
    rw [isCauchyModulus_iff]
    intro p m n hm hn
    dsimp only [M, xs] at hm hn ⊢
    split_ifs at hm hn with hp
    · refine le_trans ?_ (hp_ge_quarter p hp)
      split_ifs <;> norm_num
    · have hm3 : ¬ (m ≤ 3) := by omega
      have hn3 : ¬ (n ≤ 3) := by omega
      simp only [hm3, hn3, ↓reduceIte, sub_self, abs_zero]
      exact zpow_nonneg (by norm_num) _
  have hconv0 : ConvergesWithModulus xs 0 M := by
    rw [convergesWithModulus_iff]
    intro p n hn
    dsimp only [M, xs] at hn ⊢
    split_ifs at hn with hp
    · refine le_trans ?_ (hp_ge_quarter p hp)
      split_ifs <;> norm_num
    · have hn3 : ¬ (n ≤ 3) := by omega
      simp only [hn3, ↓reduceIte, sub_self, abs_zero]
      exact zpow_nonneg (by norm_num) _
  refine ⟨xs, rs, M, hM, hrs, hcau, hconv0, ?_⟩
  rintro ⟨x, hrep, hconvx⟩
  obtain rfl : x = 0 := eq_of_convergesWithModulus hconvx hconv0
  rw [ratCauchy_represents_iff] at hrep
  have hmod1 : max (M (1 + 1)) ((1 : ℕ+) + 2 : ℕ) = 3 := by
    have h12 : ((1 + 1 : ℕ+) : ℕ) = 2 := rfl
    dsimp only [M]
    rw [h12]
    norm_num
  have hlt := hrep.2 1 3 (by simpa using hmod1.le)
  have hseq3 : (rs 3).seq ((rs 3).mod (cNatPos 3)) = 1 / 4 := by
    simp [rs]
  rw [hseq3] at hlt
  norm_num at hlt

/-- Sharpness check for `cRealComplete_represents`: dropping `Monotone M` can cause
`(cRealComplete rs M).mod` to be non-monotone and fail `RatCauchy.Represents`. -/
theorem not_cRealComplete_represents_of_non_monotone_mod :
    ∃ (xs : ℕ → ℝ) (rs : ℕ → RatCauchy) (M : ℕ+ → ℕ),
      (∀ n, (rs n).Represents (xs n)) ∧ ConvergesWithModulus xs 0 M ∧
      ¬ (cRealComplete rs M).Represents 0 := by
  let M : ℕ+ → ℕ := fun p ↦ if (p : ℕ) = 3 then 10 else 0
  refine ⟨fun _ ↦ 0, fun _ ↦ RatCauchy.const 0, M,
    fun _ ↦ by simpa using RatCauchy.const_represents 0,
    fun p n _ ↦ by simp, fun hrep ↦ ?_⟩
  rw [ratCauchy_represents_iff] at hrep
  have hle : (1 : ℕ+) ≤ 2 := by decide
  have hmono := hrep.1 hle
  have h1 : ((1 + 2 : ℕ+) : ℕ) = 3 := rfl
  have h2 : ((2 + 2 : ℕ+) : ℕ) = 4 := rfl
  simp only [cRealComplete_mod, M, h1, h2] at hmono
  norm_num at hmono

/-- Sharpness check for `sdLim_indirect`: convergence in `CauchyRealSet` without
assuming `∀ n, xs n ∈ Real.CoI` does not force the limit into `Real.CoI`. -/
theorem not_sdLim_indirect_outside_coI :
    ∃ (xs : ℕ → ℝ) (M : ℕ+ → ℕ),
      Monotone M ∧ (∀ n, xs n ∈ CauchyRealSet) ∧
      ConvergesWithModulus xs 2 M ∧ (2 : ℝ) ∉ CoI := by
  let xs : ℕ → ℝ := fun n ↦ 2 + (2 : ℝ) ^ (-(n : ℤ))
  refine ⟨xs, fun p ↦ (p : ℕ), fun _ _ hab ↦ (PNat.coe_le_coe _ _).mpr hab, fun n ↦ ?_,
    fun p n hn ↦ ?_, two_notMem_coI⟩
  · have hq : (((2 : ℚ) + (2 : ℚ) ^ (-(n : ℤ)) : ℚ) : ℝ) = xs n := by
      simp [xs]
    rw [← hq]
    exact ratCast_mem_cauchyRealSet _
  · dsimp only at hn
    rw [show (2 : ℝ) - xs n = -(2 : ℝ) ^ (-(n : ℤ)) by dsimp only [xs]; ring,
      abs_neg, abs_of_nonneg (zpow_nonneg (by norm_num) _)]
    refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
    omega

end NonVacuity

end Papers.arxiv_2103_15702
