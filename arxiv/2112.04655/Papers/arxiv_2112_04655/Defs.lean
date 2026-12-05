module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Farah, "Cutoff Phenomenon and
   Limiting Profile of a Random Walk on the Symmetric Group", arXiv:2112.04655 (v1),
   https://arxiv.org/abs/2112.04655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.HookSum
public import PaperLib.RepresentationTheory.SymmetricGroup.RandomTranspositions
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Shared Definitions for Random Transpositions Cutoff and Limiting Profile

Shared paper-specific definitions and basic APIs for Ahmed Farah, *Cutoff Phenomenon and Limiting
Profile of a Random Walk on the Symmetric Group* (`arXiv:2112.04655v1`), stated directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2112_04655.cutoffStep`: step count $k = \lfloor \frac{1}{2} n \log n + c n
  \rfloor$.
- `Papers.arxiv_2112_04655.charRatio`: symmetric-group transposition character ratio
  $r(\lambda) = \chi_\lambda(\tau) / d_\lambda$ and its identities with `YoungDiagram.contentSum`
  and `TauCeti.randomTranspositionMultiplier`.
- `Papers.arxiv_2112_04655.innerZone`, `Papers.arxiv_2112_04655.midZone`,
  `Papers.arxiv_2112_04655.outerZone`: Diaconis–Shahshahani three-zone partition $A_1 \sqcup
  A_2 \sqcup A_3$ of the partitions of $n$.
- `Papers.arxiv_2112_04655.largeFirstRow`: large-first-row subset $S_M = \{\lambda \vdash n :
  \lambda_1 \ge n - M\}$.
- `Papers.arxiv_2112_04655.contentSum_insertRow`, `Papers.arxiv_2112_04655.attachFirstRow`:
  content-sum shift and partition-level first-row attachment on top of canonical
  `YoungDiagram.insertRow` and `YoungDiagram.eraseFirstRow`.

## Source correspondence

- `main.tex` (`arXiv:2112.04655v1`):
  - Section 1: `cutoffStep`.
  - Section 3 (`\label{mainsum}`, Section 3.3): `charRatio`, `innerZone`,
    `midZone`, `outerZone`.
  - Section 4 (Lemmas 9–10): `largeFirstRow`, `attachFirstRow`.

## Formalization notes

None in this definitions module; see `Papers/arxiv_2112_04655/README.md` (`## Formalization Notes`).
-/

public section

open Filter
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2112_04655

/-! ### 1. Cutoff Step Count -/

/-- The cutoff step count $k = \lfloor \frac{1}{2} n \log n + c n \rfloor$ at scale $n$ with window
parameter $c \in \mathbb{R}$. -/
noncomputable def cutoffStep (n : ℕ) (c : ℝ) : ℕ :=
  ⌊(n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ)⌋₊

/-- Unfolding formula for `cutoffStep`. -/
theorem cutoffStep_def (n : ℕ) (c : ℝ) :
    cutoffStep n c = ⌊(n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ)⌋₊ := (rfl)

/-- Upper floor bound on `cutoffStep` whenever the real argument is nonnegative. -/
theorem cutoffStep_le {n : ℕ} {c : ℝ} (hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ)) :
    (cutoffStep n c : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) := by
  rw [cutoffStep_def]
  exact Nat.floor_le hnn

/-- Lower floor bound on `cutoffStep`: the real argument is strictly less than `cutoffStep + 1`. -/
theorem lt_cutoffStep_add_one (n : ℕ) (c : ℝ) :
    (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) < (cutoffStep n c : ℝ) + 1 := by
  rw [cutoffStep_def]
  exact Nat.lt_floor_add_one _

/-- For fixed $c \in \mathbb{R}$, $\frac{1}{2} n \log n + c n$ is eventually at least $1$, and
`cutoffStep n c` lies in $(\frac{1}{2} n \log n + c n - 1, \frac{1}{2} n \log n + c n]$. -/
theorem eventually_cutoffStep_bounds (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) ∧
        (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) - 1 < (cutoffStep n c : ℝ) ∧
        (cutoffStep n c : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop (2 * (1 - c)))]
    with n hn2 hln
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hge1 : 1 ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) := by nlinarith
  refine ⟨hge1, ?_, cutoffStep_le (by linarith)⟩
  linarith [lt_cutoffStep_add_one n c]

/-- On the nonnegative-step domain, `(cutoffStep n c : ℤ)` agrees with the un-clamped integer
floor $\lfloor \frac{1}{2} n \log n + c n \rfloor$. -/
theorem cutoffStep_coe_int {n : ℕ} {c : ℝ}
    (hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ)) :
    (cutoffStep n c : ℤ) = ⌊(n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ)⌋ := by
  rw [cutoffStep_def]
  exact Int.natCast_floor_eq_floor hnn

/-- Piecewise specification of `TauCeti.randomTranspositionDist`: $\nu_n(1) = 1 / n$,
$\nu_n(g) = 2 / n^2$ when $g$ is a transposition, and $\nu_n(g) = 0$ otherwise. -/
theorem randomTranspositionDist_spec (n : ℕ) [NeZero n] (g : Equiv.Perm (Fin n))
    [Decidable g.IsSwap] :
    TauCeti.randomTranspositionDist n g =
      if g = 1 then 1 / (n : ℝ) else if g.IsSwap then 2 / (n : ℝ) ^ 2 else 0 := by
  split_ifs with h1 hsw
  · rw [h1, TauCeti.randomTranspositionDist_one]
  · exact TauCeti.randomTranspositionDist_of_isSwap hsw
  · exact TauCeti.randomTranspositionDist_eq_zero h1 hsw

/-! ### 2. Symmetric-Group Character Ratio $r(\lambda)$ -/

/-- The transposition character ratio $r(\lambda) = \chi_\lambda(\tau) / d_\lambda$ of the
irreducible complex representation $S^\lambda_{\mathbb{C}}$ of $\mathfrak{S}_n$ (evaluated at any
transposition $\tau$ for $n \ge 2$, and $0$ for $n < 2$). -/
noncomputable def charRatio {n : ℕ} (lam : n.Partition) : ℝ :=
  if h : 2 ≤ n then
    (TauCeti.spechtChar lam (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) : ℝ) /
      (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ)
  else 0

/-- Unfolding formula for `charRatio`. -/
theorem charRatio_def {n : ℕ} (lam : n.Partition) :
    charRatio lam =
      if h : 2 ≤ n then
        (TauCeti.spechtChar lam (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) : ℝ) /
          (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ)
      else 0 := (rfl)

/-- Evaluation of `charRatio` at any transposition `(u v)` with `u ≠ v`. -/
theorem charRatio_eq_spechtChar_div {n : ℕ} (lam : n.Partition) {u v : Fin n} (huv : u ≠ v) :
    charRatio lam =
      (TauCeti.spechtChar lam (Equiv.swap u v) : ℝ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) := by
  have hn : 2 ≤ n := by
    have hcard := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
    rw [Fintype.card_fin] at hcard
    omega
  rw [charRatio_def, dite_eq_left hn]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [TauCeti.spechtChar_eq_of_isConj lam (Equiv.Perm.isConj_swap h01 huv)]

/-- Exact content-sum formula for `charRatio`: for $n \ge 2$,
$r(\lambda) = \frac{2}{n(n-1)} \mathrm{contentSum}(\lambda)$. -/
theorem charRatio_eq_two_mul_contentSum_div {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    charRatio lam =
      2 * ((YoungDiagram.ofPartition lam).contentSum : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  rw [charRatio_eq_spechtChar_div lam huv, TauCeti.finrank_spechtModuleℂ]
  have hq := congrArg (Rat.cast (K := ℝ))
    (TauCeti.spechtChar_swap_div_finrank_spechtModule lam huv)
  push_cast at hq
  rw [hq]
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one] at hcast
      exact hcast
    linarith
  rw [hch]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]

/-- Bridge between `charRatio` and the random-transpositions Fourier multiplier:
$\frac{1}{n} + \frac{n-1}{n} r(\lambda) = \theta(\lambda)$ for $n \ge 2$. -/
theorem one_div_add_mul_charRatio_eq_multiplier {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    have : NeZero n := ⟨by omega⟩
    1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio lam =
      (TauCeti.randomTranspositionMultiplier lam : ℝ) := by
  intro
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  rw [charRatio_eq_spechtChar_div lam huv, TauCeti.finrank_spechtModuleℂ]
  have hq := congrArg (Rat.cast (K := ℝ))
    (TauCeti.one_div_add_mul_spechtChar_swap_div_eq_randomTranspositionMultiplier lam huv)
  push_cast at hq
  exact hq

/-- Transpose antisymmetry of the character ratio: $r(\lambda') = -r(\lambda)$. -/
@[simp]
theorem charRatio_conjugate {n : ℕ} (lam : n.Partition) :
    charRatio lam.conjugate = -charRatio lam := by
  by_cases hn : 2 ≤ n
  · rw [charRatio_eq_two_mul_contentSum_div hn, charRatio_eq_two_mul_contentSum_div hn,
      YoungDiagram.ofPartition_conjugate, YoungDiagram.contentSum_transpose]
    push_cast
    ring
  · simp [charRatio_def, hn]

/-- Uniform bound $|r(\lambda)| \le 1$. -/
theorem abs_charRatio_le_one {n : ℕ} (lam : n.Partition) : |charRatio lam| ≤ 1 := by
  by_cases hn : 2 ≤ n
  · have : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmul := one_div_add_mul_charRatio_eq_multiplier hn lam
    have habs := TauCeti.randomTranspositionMultiplier_abs_le lam
    have hle1 : (TauCeti.randomTranspositionMultiplier lam : ℝ) ≤ 1 := (abs_le.mp habs).2
    have hup : charRatio lam ≤ 1 := by
      have h1 : ((n : ℝ) - 1) / (n : ℝ) * charRatio lam ≤ ((n : ℝ) - 1) / (n : ℝ) * 1 := by
        have : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
        linarith
      exact le_of_mul_le_mul_left h1 (div_pos hn1_pos hn_pos)
    have hup' : charRatio lam.conjugate ≤ 1 := by
      have hmul' := one_div_add_mul_charRatio_eq_multiplier hn lam.conjugate
      have hle1' : (TauCeti.randomTranspositionMultiplier lam.conjugate : ℝ) ≤ 1 :=
        (abs_le.mp (TauCeti.randomTranspositionMultiplier_abs_le lam.conjugate)).2
      have h1 : ((n : ℝ) - 1) / (n : ℝ) * charRatio lam.conjugate ≤
          ((n : ℝ) - 1) / (n : ℝ) * 1 := by
        have : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
        linarith
      exact le_of_mul_le_mul_left h1 (div_pos hn1_pos hn_pos)
    rw [charRatio_conjugate] at hup'
    exact abs_le.mpr ⟨by linarith, hup⟩
  · simp [charRatio_def, hn]

/-- The trivial representation $\lambda = (n)$ has character ratio $r((n)) = 1$ for $n \ge 2$. -/
@[simp]
theorem charRatio_indiscrete {n : ℕ} (hn : 2 ≤ n) :
    charRatio (Nat.Partition.indiscrete n) = 1 := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  rw [charRatio_eq_spechtChar_div (Nat.Partition.indiscrete n) huv,
    TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_indiscrete,
    TauCeti.spechtChar_indiscrete]
  simp

/-! ### 3. Diaconis–Shahshahani Three-Zone Partition $A_1 \sqcup A_2 \sqcup A_3$ -/

/-- The inner zone $A_1 = \{\lambda \vdash n : \lambda_1 \le n/3 \land \lambda'_1 \le n/3\}$. -/
def innerZone (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun lam ↦
    3 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n ∧
      3 * (YoungDiagram.ofPartition lam).colLen 0 ≤ n

/-- The mid zone $A_2 = \{\lambda \vdash n : (\frac{n}{3} < \lambda_1 \le \frac{n}{2} \land
\lambda'_1 \le \frac{n}{2}) \lor (\frac{n}{3} < \lambda'_1 \le \frac{n}{2} \land
\lambda_1 \le \frac{n}{2})\}$. -/
def midZone (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun lam ↦
    (n < 3 * (YoungDiagram.ofPartition lam).rowLen 0 ∧
        2 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n ∧
        2 * (YoungDiagram.ofPartition lam).colLen 0 ≤ n) ∨
      (n < 3 * (YoungDiagram.ofPartition lam).colLen 0 ∧
        2 * (YoungDiagram.ofPartition lam).colLen 0 ≤ n ∧
        2 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n)

/-- The outer zone $A_3 = \{\lambda \vdash n : \frac{n}{2} < \lambda_1 \lor \frac{n}{2} <
\lambda'_1\}$. -/
def outerZone (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun lam ↦
    n < 2 * (YoungDiagram.ofPartition lam).rowLen 0 ∨
      n < 2 * (YoungDiagram.ofPartition lam).colLen 0

/-- Membership characterization of `innerZone`. -/
@[simp]
theorem mem_innerZone_iff {n : ℕ} {lam : n.Partition} :
    lam ∈ innerZone n ↔
      3 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n ∧
        3 * (YoungDiagram.ofPartition lam).colLen 0 ≤ n := by
  simp [innerZone]

/-- Real-division membership characterization of `innerZone`. -/
theorem mem_innerZone_iff_real {n : ℕ} {lam : n.Partition} :
    lam ∈ innerZone n ↔
      ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) ≤ (n : ℝ) / 3 ∧
        ((YoungDiagram.ofPartition lam).colLen 0 : ℝ) ≤ (n : ℝ) / 3 := by
  rw [mem_innerZone_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega :
        (YoungDiagram.ofPartition lam).rowLen 0 * 3 ≤ n),
      by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega :
        (YoungDiagram.ofPartition lam).colLen 0 * 3 ≤ n)⟩
  · rintro ⟨h1, h2⟩
    rw [le_div_iff₀ (by norm_num)] at h1 h2
    exact ⟨by exact_mod_cast (by linarith :
        (3 : ℝ) * ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) ≤ (n : ℝ)),
      by exact_mod_cast (by linarith :
        (3 : ℝ) * ((YoungDiagram.ofPartition lam).colLen 0 : ℝ) ≤ (n : ℝ))⟩

/-- Part-count membership characterization of `innerZone`: $\lambda \in A_1 \iff 3\lambda_1 \le n
\land 3|\mathrm{parts}(\lambda)| \le n$. -/
theorem mem_innerZone_iff_parts {n : ℕ} {lam : n.Partition} :
    lam ∈ innerZone n ↔
      3 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n ∧ 3 * Multiset.card lam.parts ≤ n := by
  rw [mem_innerZone_iff, YoungDiagram.colLen_zero_ofPartition]

/-- Membership characterization of `midZone`. -/
@[simp]
theorem mem_midZone_iff {n : ℕ} {lam : n.Partition} :
    lam ∈ midZone n ↔
      (n < 3 * (YoungDiagram.ofPartition lam).rowLen 0 ∧
          2 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n ∧
          2 * (YoungDiagram.ofPartition lam).colLen 0 ≤ n) ∨
        (n < 3 * (YoungDiagram.ofPartition lam).colLen 0 ∧
          2 * (YoungDiagram.ofPartition lam).colLen 0 ≤ n ∧
          2 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) := by
  simp [midZone]

/-- Real-division membership characterization of `midZone`. -/
theorem mem_midZone_iff_real {n : ℕ} {lam : n.Partition} :
    lam ∈ midZone n ↔
      ((n : ℝ) / 3 < ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) ∧
          ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) ≤ (n : ℝ) / 2 ∧
          ((YoungDiagram.ofPartition lam).colLen 0 : ℝ) ≤ (n : ℝ) / 2) ∨
        ((n : ℝ) / 3 < ((YoungDiagram.ofPartition lam).colLen 0 : ℝ) ∧
          ((YoungDiagram.ofPartition lam).colLen 0 : ℝ) ≤ (n : ℝ) / 2 ∧
          ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) ≤ (n : ℝ) / 2) := by
  rw [mem_midZone_iff]
  have hlt3 (a : ℕ) : n < 3 * a ↔ (n : ℝ) / 3 < (a : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]; exact_mod_cast (by omega : n < 3 * a ↔ n < a * 3)
  have hle2 (a : ℕ) : 2 * a ≤ n ↔ (a : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 2 * a ≤ n ↔ a * 2 ≤ n)
  simp only [hlt3, hle2]

/-- Membership characterization of `outerZone`. -/
@[simp]
theorem mem_outerZone_iff {n : ℕ} {lam : n.Partition} :
    lam ∈ outerZone n ↔
      n < 2 * (YoungDiagram.ofPartition lam).rowLen 0 ∨
        n < 2 * (YoungDiagram.ofPartition lam).colLen 0 := by
  simp [outerZone]

/-- Real-division membership characterization of `outerZone`. -/
theorem mem_outerZone_iff_real {n : ℕ} {lam : n.Partition} :
    lam ∈ outerZone n ↔
      (n : ℝ) / 2 < ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) ∨
        (n : ℝ) / 2 < ((YoungDiagram.ofPartition lam).colLen 0 : ℝ) := by
  rw [mem_outerZone_iff]
  have hlt2 (a : ℕ) : n < 2 * a ↔ (n : ℝ) / 2 < (a : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]; exact_mod_cast (by omega : n < 2 * a ↔ n < a * 2)
  simp only [hlt2]

/-- `innerZone` and `midZone` are disjoint. -/
theorem disjoint_innerZone_midZone (n : ℕ) : Disjoint (innerZone n) (midZone n) := by
  rw [Finset.disjoint_left]
  intro lam h1 h2
  rw [mem_innerZone_iff] at h1
  rw [mem_midZone_iff] at h2
  omega

/-- `innerZone` and `outerZone` are disjoint. -/
theorem disjoint_innerZone_outerZone (n : ℕ) : Disjoint (innerZone n) (outerZone n) := by
  rw [Finset.disjoint_left]
  intro lam h1 h2
  rw [mem_innerZone_iff] at h1
  rw [mem_outerZone_iff] at h2
  omega

/-- `midZone` and `outerZone` are disjoint. -/
theorem disjoint_midZone_outerZone (n : ℕ) : Disjoint (midZone n) (outerZone n) := by
  rw [Finset.disjoint_left]
  intro lam h1 h2
  rw [mem_midZone_iff] at h1
  rw [mem_outerZone_iff] at h2
  omega

/-- The three zones cover all partitions of $n$:
$A_1 \cup A_2 \cup A_3 = \widehat{\mathfrak{S}_n}$. -/
theorem innerZone_union_midZone_union_outerZone (n : ℕ) :
    innerZone n ∪ midZone n ∪ outerZone n = Finset.univ := by
  ext lam
  simp only [Finset.mem_union, mem_innerZone_iff, mem_midZone_iff, mem_outerZone_iff,
    Finset.mem_univ, iff_true]
  omega

/-- `innerZone` is invariant under partition conjugation $\lambda \mapsto \lambda'$. -/
theorem conjugate_mem_innerZone_iff {n : ℕ} {lam : n.Partition} :
    lam.conjugate ∈ innerZone n ↔ lam ∈ innerZone n := by
  simp only [mem_innerZone_iff, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose, and_comm]

/-- For $n \ge 1$, the trivial partition $(n)$ lies in `outerZone n` (and hence outside
`innerZone n`). -/
theorem indiscrete_mem_outerZone {n : ℕ} (hn : 1 ≤ n) :
    Nat.Partition.indiscrete n ∈ outerZone n := by
  rw [mem_outerZone_iff]
  left
  have hrow : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
    have hcard := YoungDiagram.card_ofPartition (Nat.Partition.indiscrete n)
    have hcol : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen 0 ≤ 1 :=
      YoungDiagram.colLen_ofPartition_indiscrete_le_one n
    have hsum := YoungDiagram.card_eq_sum_range_rowLen
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) hcol
    simpa [hcard] using hsum.symm
  omega

/-- For $n \ge 1$, the trivial partition $(n)$ does not lie in `innerZone n`. -/
theorem indiscrete_not_mem_innerZone {n : ℕ} (hn : 1 ≤ n) :
    Nat.Partition.indiscrete n ∉ innerZone n :=
  Finset.disjoint_right.mp (disjoint_innerZone_outerZone n) (indiscrete_mem_outerZone hn)

/-! ### 4. Large-First-Row Set $S_M$ and First-Row Diagram Operations -/

/-- The subset $S_M = \{\lambda \vdash n : \lambda_1 \ge n - M\}$ of partitions of $n$ with large
first row. -/
def largeFirstRow (n M : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun lam ↦ n - M ≤ (YoungDiagram.ofPartition lam).rowLen 0

/-- Membership characterization of `largeFirstRow`. -/
@[simp]
theorem mem_largeFirstRow_iff {n M : ℕ} {lam : n.Partition} :
    lam ∈ largeFirstRow n M ↔ n - M ≤ (YoungDiagram.ofPartition lam).rowLen 0 := by
  simp [largeFirstRow]

/-- Subtraction-free membership characterization of `largeFirstRow`:
$\lambda \in S_M \iff n \le \lambda_1 + M$. -/
theorem mem_largeFirstRow_iff_le_add {n M : ℕ} {lam : n.Partition} :
    lam ∈ largeFirstRow n M ↔ n ≤ (YoungDiagram.ofPartition lam).rowLen 0 + M := by
  rw [mem_largeFirstRow_iff]; omega

/-- The trivial partition $(n)$ always belongs to $S_M$. -/
theorem indiscrete_mem_largeFirstRow (n M : ℕ) :
    Nat.Partition.indiscrete n ∈ largeFirstRow n M := by
  rw [mem_largeFirstRow_iff_le_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · have hrow : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
      have hcard := YoungDiagram.card_ofPartition (Nat.Partition.indiscrete n)
      have hcol : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen 0 ≤ 1 :=
        YoungDiagram.colLen_ofPartition_indiscrete_le_one n
      have hsum := YoungDiagram.card_eq_sum_range_rowLen
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) hcol
      simpa [hcard] using hsum.symm
    omega

/-- Row-shifted cell membership in `μ.insertRow m` when `μ.rowLen 0 ≤ m`:
`(i, j) ∈ μ.insertRow m` iff either `i = 0 ∧ j < m` or `0 < i ∧ (i - 1, j) ∈ μ`. -/
theorem mem_insertRow_iff_of_rowLen_le {m : ℕ} {μ : YoungDiagram} (hm : μ.rowLen 0 ≤ m)
    (c : ℕ × ℕ) :
    c ∈ μ.insertRow m ↔ (c.1 = 0 ∧ c.2 < m) ∨ (0 < c.1 ∧ (c.1 - 1, c.2) ∈ μ) := by
  rcases c with ⟨i, j⟩
  rcases i with _ | i
  · simp only [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_insertRow_zero_of_le hm,
      true_and, Nat.not_lt_zero, false_and, or_false]
  · simp only [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_insertRow_succ hm,
      Nat.succ_ne_zero, false_and, Nat.succ_pos, Nat.add_sub_cancel, true_and, false_or]

/-- Exact content-sum shift under `YoungDiagram.insertRow` when `μ.rowLen 0 ≤ m`:
$\mathrm{contentSum}(m, \mu) = \binom{m}{2} + \mathrm{contentSum}(\mu) - |\mu|$. -/
theorem contentSum_insertRow {m : ℕ} {μ : YoungDiagram} (hm : μ.rowLen 0 ≤ m) :
    (μ.insertRow m).contentSum = (m.choose 2 : ℤ) + μ.contentSum - (μ.card : ℤ) := by
  rw [YoungDiagram.contentSum_def, YoungDiagram.contentSum_def]
  have hcells : (μ.insertRow m).cells =
      ((Finset.range m).image fun j ↦ (0, j)) ∪ (μ.cells.image fun c ↦ (c.1 + 1, c.2)) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, mem_insertRow_iff_of_rowLen_le hm, Finset.mem_union,
      Finset.mem_image, Finset.mem_range]
    rcases i with _ | i
    · simp [Prod.mk.injEq]
    · simp only [Nat.succ_ne_zero, false_and, Nat.succ_pos, Nat.add_sub_cancel, true_and, false_or,
        Prod.mk.injEq, Nat.succ_inj]
      constructor
      · intro h; exact Or.inr ⟨(i, j), h, rfl, rfl⟩
      · rintro (⟨_, _, h0, _⟩ | ⟨⟨a, b⟩, hab, rfl, rfl⟩)
        · exact absurd h0 (Nat.succ_ne_zero _).symm
        · exact hab
  have hdisj : Disjoint ((Finset.range m).image fun j ↦ (0, j))
      (μ.cells.image fun c ↦ (c.1 + 1, c.2)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨c, _, heq⟩
    exact absurd (Prod.mk.inj heq).1 (Nat.succ_ne_zero _)
  rw [hcells, Finset.sum_union hdisj]
  have hrow0 : ∑ c ∈ (Finset.range m).image (fun j ↦ (0, j)), YoungDiagram.cellContent c =
      (m.choose 2 : ℤ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    have hsum_nat : ∑ j ∈ Finset.range m, j = m.choose 2 := by
      have h2 := Finset.sum_range_id_mul_two m
      have hch : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
      omega
    calc ∑ j ∈ Finset.range m, YoungDiagram.cellContent (0, j)
        = ∑ j ∈ Finset.range m, (j : ℤ) := Finset.sum_congr rfl fun j _ ↦ by
            simp [YoungDiagram.cellContent_def]
      _ = ((∑ j ∈ Finset.range m, j : ℕ) : ℤ) := by push_cast; rfl
      _ = (m.choose 2 : ℤ) := by rw [hsum_nat]
  have htail : ∑ c ∈ μ.cells.image (fun c ↦ (c.1 + 1, c.2)), YoungDiagram.cellContent c =
      ∑ c ∈ μ.cells, YoungDiagram.cellContent c - (μ.card : ℤ) := by
    rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ Prod.ext (Nat.succ.inj (Prod.mk.inj h).1)
      (Prod.mk.inj h).2)]
    calc ∑ c ∈ μ.cells, YoungDiagram.cellContent (c.1 + 1, c.2)
        = ∑ c ∈ μ.cells, (YoungDiagram.cellContent c - 1) := Finset.sum_congr rfl fun c _ ↦ by
            simp only [YoungDiagram.cellContent_def]; push_cast; ring
      _ = ∑ c ∈ μ.cells, YoungDiagram.cellContent c - (μ.cells.card : ℤ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ c ∈ μ.cells, YoungDiagram.cellContent c - (μ.card : ℤ) := rfl
  rw [hrow0, htail]
  ring

private lemma rowLen_zero_le_card_diagram (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rw [μ.rowLen_eq_card (i := 0)]
  exact Finset.card_le_card fun c hc ↦ (YoungDiagram.mem_cells c).mpr (μ.mem_row_iff.mp hc).1

/-- Partition $(n - j, \mu) \vdash n$ obtained by attaching a first row of length $n - j$ above a
partition $\mu \vdash j$, valid whenever $2j \le n$. -/
def attachFirstRow {j : ℕ} (n : ℕ) (μ : j.Partition) (hn : 2 * j ≤ n) : n.Partition :=
  have hcard : ((YoungDiagram.ofPartition μ).insertRow (n - j)).card = n := by
    rw [YoungDiagram.card_insertRow, YoungDiagram.card_ofPartition]; omega
  Equiv.cast (congrArg Nat.Partition hcard)
    (TauCeti.shapePartition ((YoungDiagram.ofPartition μ).insertRow (n - j)))

private lemma ofPartition_cast {a b : ℕ} (hab : a = b) (p : a.Partition) :
    YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition hab) p) =
      YoungDiagram.ofPartition p := by
  subst hab; rfl

/-- The Young diagram of `attachFirstRow n μ hn` is `(ofPartition μ).insertRow (n - j)`. -/
theorem ofPartition_attachFirstRow {j : ℕ} (n : ℕ) (μ : j.Partition) (hn : 2 * j ≤ n) :
    YoungDiagram.ofPartition (attachFirstRow n μ hn) =
      (YoungDiagram.ofPartition μ).insertRow (n - j) := by
  dsimp only [attachFirstRow]
  rw [ofPartition_cast (by rw [YoungDiagram.card_insertRow, YoungDiagram.card_ofPartition]; omega),
    TauCeti.ofPartition_shapePartition]

/-- First row length of `attachFirstRow n μ hn` is $n - j$. -/
theorem rowLen_ofPartition_attachFirstRow_zero {j : ℕ} (n : ℕ) (μ : j.Partition)
    (hn : 2 * j ≤ n) :
    (YoungDiagram.ofPartition (attachFirstRow n μ hn)).rowLen 0 = n - j := by
  have hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ n - j := by
    have := (rowLen_zero_le_card_diagram (YoungDiagram.ofPartition μ)).trans_eq
      (YoungDiagram.card_ofPartition μ)
    omega
  rw [ofPartition_attachFirstRow, YoungDiagram.rowLen_insertRow_zero_of_le hrow]

/-- Shifted row lengths of `attachFirstRow n μ hn` are the row lengths of `μ`. -/
theorem rowLen_ofPartition_attachFirstRow_succ {j : ℕ} (n : ℕ) (μ : j.Partition)
    (hn : 2 * j ≤ n) (i : ℕ) :
    (YoungDiagram.ofPartition (attachFirstRow n μ hn)).rowLen (i + 1) =
      (YoungDiagram.ofPartition μ).rowLen i := by
  have hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ n - j := by
    have := (rowLen_zero_le_card_diagram (YoungDiagram.ofPartition μ)).trans_eq
      (YoungDiagram.card_ofPartition μ)
    omega
  rw [ofPartition_attachFirstRow, YoungDiagram.rowLen_insertRow_succ hrow]

/-- Content sum of `attachFirstRow n μ hn`. -/
theorem contentSum_ofPartition_attachFirstRow {j : ℕ} (n : ℕ) (μ : j.Partition)
    (hn : 2 * j ≤ n) :
    (YoungDiagram.ofPartition (attachFirstRow n μ hn)).contentSum =
      ((n - j).choose 2 : ℤ) + (YoungDiagram.ofPartition μ).contentSum - (j : ℤ) := by
  have hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ n - j := by
    have := (rowLen_zero_le_card_diagram (YoungDiagram.ofPartition μ)).trans_eq
      (YoungDiagram.card_ofPartition μ)
    omega
  rw [ofPartition_attachFirstRow, contentSum_insertRow hrow, YoungDiagram.card_ofPartition]

/-- `attachFirstRow n` is injective on pairs `(j, μ)` with `2 * j ≤ n`. -/
theorem attachFirstRow_injective {j₁ j₂ n : ℕ} {μ₁ : j₁.Partition} {μ₂ : j₂.Partition}
    (hn₁ : 2 * j₁ ≤ n) (hn₂ : 2 * j₂ ≤ n)
    (heq : attachFirstRow n μ₁ hn₁ = attachFirstRow n μ₂ hn₂) :
    ∃ h : j₁ = j₂, Equiv.cast (congrArg Nat.Partition h) μ₁ = μ₂ := by
  have hrow := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).rowLen 0) heq
  simp only [rowLen_ofPartition_attachFirstRow_zero] at hrow
  have hj : j₁ = j₂ := by omega
  subst hj
  refine ⟨rfl, ?_⟩
  apply YoungDiagram.ofPartition_injective
  rw [ofPartition_cast rfl]
  have hrow₁ : (YoungDiagram.ofPartition μ₁).rowLen 0 ≤ n - j₁ := by
    have := (rowLen_zero_le_card_diagram (YoungDiagram.ofPartition μ₁)).trans_eq
      (YoungDiagram.card_ofPartition μ₁)
    omega
  have hrow₂ : (YoungDiagram.ofPartition μ₂).rowLen 0 ≤ n - j₁ := by
    have := (rowLen_zero_le_card_diagram (YoungDiagram.ofPartition μ₂)).trans_eq
      (YoungDiagram.card_ofPartition μ₂)
    omega
  have her := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).eraseFirstRow) heq
  simpa only [ofPartition_attachFirstRow,
    YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le hrow₁,
    YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le hrow₂] using her

/-- For $2M \le n$, membership in `largeFirstRow n M` is equivalent to being `attachFirstRow n μ`
for some $j \le M$ and $\mu \vdash j$. -/
theorem mem_largeFirstRow_iff_exists_attachFirstRow {n M : ℕ} (hM : 2 * M ≤ n)
    {lam : n.Partition} :
    lam ∈ largeFirstRow n M ↔
      ∃ (j : ℕ) (hj : j ≤ M) (μ : j.Partition),
        lam = attachFirstRow n μ (by omega) := by
  constructor
  · intro hlam
    rw [mem_largeFirstRow_iff] at hlam
    set r := n - (YoungDiagram.ofPartition lam).rowLen 0 with hr_def
    have hrow_le : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n :=
      (rowLen_zero_le_card_diagram _).trans_eq (YoungDiagram.card_ofPartition lam)
    have hrM : r ≤ M := by omega
    have hcard_er : (YoungDiagram.ofPartition lam).eraseFirstRow.card = r := by
      have h := YoungDiagram.card_eraseFirstRow_add_rowLen_zero (YoungDiagram.ofPartition lam)
      rw [YoungDiagram.card_ofPartition] at h
      omega
    let μ : r.Partition := Equiv.cast (congrArg Nat.Partition hcard_er)
      (TauCeti.shapePartition (YoungDiagram.ofPartition lam).eraseFirstRow)
    refine ⟨r, hrM, μ, ?_⟩
    apply YoungDiagram.ofPartition_injective
    rw [ofPartition_attachFirstRow]
    have hμ : YoungDiagram.ofPartition μ = (YoungDiagram.ofPartition lam).eraseFirstRow := by
      dsimp only [μ]; rw [ofPartition_cast hcard_er, TauCeti.ofPartition_shapePartition]
    rw [hμ, show n - r = (YoungDiagram.ofPartition lam).rowLen 0 by omega,
      YoungDiagram.insertRow_eraseFirstRow]
  · rintro ⟨j, hj, μ, rfl⟩
    rw [mem_largeFirstRow_iff, rowLen_ofPartition_attachFirstRow_zero]
    omega

end Papers.arxiv_2112_04655
