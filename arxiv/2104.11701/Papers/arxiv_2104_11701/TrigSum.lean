module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Deshouillers, Mehdi Hassani,
   Mohammad Nasiri-Zare, "On a question of Luca and Schinzel over Segal-Piatetski-Shapiro
   sequences", arXiv:2104.11701, https://arxiv.org/abs/2104.11701, DOI:
   https://doi.org/10.1007/s11139-022-00684-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.ErdosTuranKoksma
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ExponentialSum.HigherDeriv
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Normalized Box Discrepancy, Erdős–Turán–Koksma–Szüsz Inequality, and Fractional-Power Sums

This module formalizes Subsections 2.2 and 2.3 of Deshouillers, Hassani, and Nasiri-Zare
(`main.tex`), providing the normalized multidimensional box
discrepancy, the Erdős–Turán–Koksma–Szüsz inequality, the higher-derivative van der Corput bound
on dyadic intervals, and the uniform fractional-power trigonometric sum bound:
* the normalized extreme $L_\infty$ discrepancy `Papers.arxiv_2104_11701.boxDiscrepancy`
  (`D_N(X)`) with nonnegativity, unit upper bound, supremum formula over half-open axis boxes, and
  box-hitting criterion (Equation (3));
* the multidimensional Erdős–Turán–Koksma–Szüsz inequality
  `Papers.arxiv_2104_11701.boxDiscrepancy_le_etks` (Lemma 1);
* the higher-derivative dyadic van der Corput bound
  `Papers.arxiv_2104_11701.exists_const_vanDerCorput_dyadic` (Lemma 3);
* the saving exponent `Papers.arxiv_2104_11701.trigSavingExp` ($\theta(c) = 2^{-(c+2)}\|c\|$)
  and the uniform exponential-sum estimate for tuples of real powers
  `Papers.arxiv_2104_11701.exists_trigSum_rpow_tuple_le` (Lemma 2).

## Main declarations

- `Papers.arxiv_2104_11701.boxDiscrepancy`,
  `Papers.arxiv_2104_11701.boxDiscrepancy_def`,
  `Papers.arxiv_2104_11701.boxDiscrepancy_zero_card`,
  `Papers.arxiv_2104_11701.boxDiscrepancy_nonneg`,
  `Papers.arxiv_2104_11701.boxDiscrepancy_le_one`,
  `Papers.arxiv_2104_11701.boxDiscrepancy_eq_sSup`,
  `Papers.arxiv_2104_11701.exists_fract_mem_axisBox_of_boxDiscrepancy_lt`: normalized box
  discrepancy and its basic API and box-hitting criterion.
- `Papers.arxiv_2104_11701.boxDiscrepancy_le_etks`: normalized multidimensional
  Erdős–Turán–Koksma–Szüsz discrepancy inequality.
- `Papers.arxiv_2104_11701.exists_const_vanDerCorput_dyadic`: uniform absolute-constant
  higher-derivative van der Corput bound on dyadic intervals $(N, 2N]$.
- `Papers.arxiv_2104_11701.trigSavingExp`,
  `Papers.arxiv_2104_11701.trigSavingExp_def`,
  `Papers.arxiv_2104_11701.trigSavingExp_pos`,
  `Papers.arxiv_2104_11701.trigSavingExp_pos_of_one_lt`,
  `Papers.arxiv_2104_11701.trigSavingExp_lt_one`,
  `Papers.arxiv_2104_11701.exists_trigSum_rpow_tuple_le`: trigonometric saving exponent and
  uniform bound for dyadic sums of fractional powers.

## Source correspondence

`main.tex`:
- Subsection 2.2, Equation (3):
  `Papers.arxiv_2104_11701.boxDiscrepancy`,
  `Papers.arxiv_2104_11701.boxDiscrepancy_eq_sSup`,
  `Papers.arxiv_2104_11701.exists_fract_mem_axisBox_of_boxDiscrepancy_lt`.
- Subsection 2.2, Lemma 1, Equation (4):
  `Papers.arxiv_2104_11701.boxDiscrepancy_le_etks`.
- Subsection 2.3, Lemma 3, Equation (6):
  `Papers.arxiv_2104_11701.exists_const_vanDerCorput_dyadic`.
- Subsection 2.3, Lemma 2, Equation (5):
  `Papers.arxiv_2104_11701.trigSavingExp`,
  `Papers.arxiv_2104_11701.exists_trigSum_rpow_tuple_le`.

## Implementation notes

* In Equation (3), the ambient Euclidean space is $\mathbb{R}^s$ and $X =
  (x_1, \dots, x_N)$ is modeled as a finite tuple `Fin N → Fin s → ℝ` (`1 ≤ N` for the $1 / N$
  supremum representation in `boxDiscrepancy_eq_sSup`).
* In `boxDiscrepancy_le_etks` (Lemma 1), the inequality holds for all $s, K \in \mathbb{N}$
  with `1 ≤ N` (generalizing $s \ge 1$ and $K \ge 1$).
* In `exists_const_vanDerCorput_dyadic` (Lemma 3), the complex exponential sum on $(N, 2N]$ is
  bounded in norm `‖·‖` for $f \in C^{q+2}([N, 2N])$.
* In the proof of `exists_trigSum_rpow_tuple_le` (Lemma 2), when $\{c\} < 1 / 2$ one has
  $1 - \{c\} > \|c\|$, so the third-term exponent is bounded directly using $1 - \{c\} < 1$ (which
  keeps the exponent strictly below $1 - \theta(c)$ for every $q \ge 0$), proving the unmodified
  statement of the lemma.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2104_11701

/-! ### Subsection 2.2: Normalized Box Discrepancy and Erdős–Turán–Koksma–Szüsz Inequality -/

section Discrepancy

attribute [local instance] Classical.propDecidable

/-- Normalized extreme $L_\infty$ box discrepancy $D_N(X)$ of an $N$-tuple of points
$X : \mathrm{Fin}\,N \to \mathrm{Fin}\,s \to \mathbb{R}$, defined by dividing the unnormalized
extreme discrepancy of the coordinatewise fractional parts $\{X_n\}$ by $N$ (and $0$ when
$N = 0$). -/
noncomputable def boxDiscrepancy {s N : ℕ} (X : Fin N → Fin s → ℝ) : ℝ :=
  NumberTheory.Discrepancy.linfExtremeDiscrepancy (fun n i ↦ Int.fract (X n i)) / (N : ℝ)

/-- Defining equation for `Papers.arxiv_2104_11701.boxDiscrepancy`. -/
theorem boxDiscrepancy_def {s N : ℕ} (X : Fin N → Fin s → ℝ) :
    boxDiscrepancy X =
      NumberTheory.Discrepancy.linfExtremeDiscrepancy
        (fun n i ↦ Int.fract (X n i)) / (N : ℝ) := rfl

@[simp, grind =]
theorem boxDiscrepancy_zero_card {s : ℕ} (X : Fin 0 → Fin s → ℝ) :
    boxDiscrepancy X = 0 := by
  rw [boxDiscrepancy_def, Nat.cast_zero, div_zero]

/-- The normalized box discrepancy is always nonnegative. -/
theorem boxDiscrepancy_nonneg {s N : ℕ} (X : Fin N → Fin s → ℝ) :
    0 ≤ boxDiscrepancy X := by
  rw [boxDiscrepancy_def]
  exact div_nonneg (NumberTheory.Discrepancy.linfExtremeDiscrepancy_nonneg _) (Nat.cast_nonneg N)

/-- The normalized box discrepancy is at most $1$. -/
theorem boxDiscrepancy_le_one {s N : ℕ} (X : Fin N → Fin s → ℝ) :
    boxDiscrepancy X ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [boxDiscrepancy_def, div_le_one (Nat.cast_pos.mpr hN),
      NumberTheory.Discrepancy.linfExtremeDiscrepancy_def]
    refine csSup_le ⟨|NumberTheory.Discrepancy.localDiscrepancy
        (fun n i ↦ Int.fract (X n i)) (NumberTheory.Discrepancy.axisBox 0 0)|,
      0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
    rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    refine NumberTheory.Discrepancy.abs_localDiscrepancy_le _ ?_
    rw [NumberTheory.Discrepancy.volume_real_axisBox hab]
    exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hab i)) fun i _ ↦ by
      have ha0 : 0 ≤ a i := ha.1 i
      have hb1 : b i ≤ 1 := hb.2 i
      linarith

/-- For $N \ge 1$, the normalized box discrepancy equals the supremum over all axis-aligned boxes
$\prod_{i} [a_i, b_i) \subseteq [0, 1)^s$ ($0 \le a_i \le b_i \le 1$) of
$\bigl|N^{-1} \sum_{n} \mathbf{1}_{[a, b)}(\{X_n\}) - \prod_i (b_i - a_i)\bigr|$. -/
theorem boxDiscrepancy_eq_sSup {s N : ℕ} (hN : 1 ≤ N) (X : Fin N → Fin s → ℝ) :
    boxDiscrepancy X =
      sSup {r : ℝ | ∃ a ∈ Set.Icc (0 : Fin s → ℝ) 1, ∃ b ∈ Set.Icc (0 : Fin s → ℝ) 1,
        (∀ i, a i ≤ b i) ∧
        r = |(1 / (N : ℝ)) * ∑ n : Fin N,
          (if (fun i ↦ Int.fract (X n i)) ∈ NumberTheory.Discrepancy.axisBox a b
            then (1 : ℝ) else 0) - ∏ i : Fin s, (b i - a i)|} := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let P : Fin N → Fin s → ℝ := fun n i ↦ Int.fract (X n i)
  let S₁ : Set ℝ := {r : ℝ | ∃ a ∈ Set.Icc (0 : Fin s → ℝ) 1, ∃ b ∈ Set.Icc (0 : Fin s → ℝ) 1,
    (∀ i, a i ≤ b i) ∧
    r = |NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox a b)|}
  let S₂ : Set ℝ := {r : ℝ | ∃ a ∈ Set.Icc (0 : Fin s → ℝ) 1, ∃ b ∈ Set.Icc (0 : Fin s → ℝ) 1,
    (∀ i, a i ≤ b i) ∧ r = |(1 / (N : ℝ)) * ∑ n : Fin N,
      (if P n ∈ NumberTheory.Discrepancy.axisBox a b then (1 : ℝ) else 0) -
        ∏ i : Fin s, (b i - a i)|}
  have hterm (a b : Fin s → ℝ) (hab : ∀ i, a i ≤ b i) :
      |NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox a b)| /
          (N : ℝ) =
        |(1 / (N : ℝ)) * ∑ n : Fin N,
          (if P n ∈ NumberTheory.Discrepancy.axisBox a b then (1 : ℝ) else 0) -
            ∏ i : Fin s, (b i - a i)| := by
    have hdiv : ∀ x : ℝ, |x| / (N : ℝ) = |x / (N : ℝ)| := fun x ↦ by
      rw [abs_div, abs_of_pos hN_pos]
    rw [hdiv]
    congr 1
    rw [NumberTheory.Discrepancy.localDiscrepancy_def,
      NumberTheory.Discrepancy.cast_pointCount_eq_sum_indicator,
      NumberTheory.Discrepancy.volume_real_axisBox hab]
    have hsum : (∑ n : Fin N, (NumberTheory.Discrepancy.axisBox a b).indicator
        (1 : (Fin s → ℝ) → ℝ) (P n)) =
        ∑ n : Fin N, (if P n ∈ NumberTheory.Discrepancy.axisBox a b then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun n _ ↦ by
        by_cases hn : P n ∈ NumberTheory.Discrepancy.axisBox a b <;> simp [hn]
    rw [hsum]; field_simp [hN_pos.ne']
  have h0_mem : 0 ∈ Set.Icc (0 : Fin s → ℝ) 1 := ⟨le_rfl, fun _ ↦ zero_le_one⟩
  have hne1 : S₁.Nonempty := ⟨_, 0, h0_mem, 0, h0_mem, fun _ ↦ le_rfl, rfl⟩
  have hne2 : S₂.Nonempty := ⟨_, 0, h0_mem, 0, h0_mem, fun _ ↦ le_rfl, rfl⟩
  have hloc_le (a b : Fin s → ℝ) (ha : a ∈ Set.Icc (0 : Fin s → ℝ) 1)
      (hb : b ∈ Set.Icc (0 : Fin s → ℝ) 1) (hab : ∀ i, a i ≤ b i) :
      |NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox a b)| ≤
        (N : ℝ) := by
    refine NumberTheory.Discrepancy.abs_localDiscrepancy_le P ?_
    rw [NumberTheory.Discrepancy.volume_real_axisBox hab]
    exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hab i)) fun i _ ↦ by
      have ha0 : 0 ≤ a i := ha.1 i
      have hb1 : b i ≤ 1 := hb.2 i
      linarith
  have hbdd1 : BddAbove S₁ :=
    ⟨(N : ℝ), by rintro _ ⟨a, ha, b, hb, hab, rfl⟩; exact hloc_le a b ha hb hab⟩
  have hbdd2 : BddAbove S₂ := ⟨1, by
    rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    rw [← hterm a b hab, div_le_one hN_pos]
    exact hloc_le a b ha hb hab⟩
  rw [boxDiscrepancy_def, NumberTheory.Discrepancy.linfExtremeDiscrepancy_def]
  change sSup S₁ / (N : ℝ) = sSup S₂
  apply le_antisymm
  · rw [div_le_iff₀ hN_pos]
    refine csSup_le hne1 ?_
    rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    rw [← div_le_iff₀ hN_pos, hterm a b hab]
    exact le_csSup hbdd2 ⟨a, ha, b, hb, hab, rfl⟩
  · refine csSup_le hne2 ?_
    rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    rw [← hterm a b hab, div_le_iff₀ hN_pos, div_mul_cancel₀ _ hN_pos.ne']
    exact le_csSup hbdd1 ⟨a, ha, b, hb, hab, rfl⟩

/-- Box-hitting criterion: if $N \ge 1$, $a, b \in [0, 1]^s$ satisfy $a \le b$, and
$D_N(X) < \prod_{i=1}^s (b_i - a_i)$, then some fractional-part point $\{X_n\}$ lies in
$[a, b)$. -/
theorem exists_fract_mem_axisBox_of_boxDiscrepancy_lt {s N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Fin s → ℝ} {a b : Fin s → ℝ} (ha : a ∈ Set.Icc (0 : Fin s → ℝ) 1)
    (hb : b ∈ Set.Icc (0 : Fin s → ℝ) 1) (hab : ∀ i, a i ≤ b i)
    (hlt : boxDiscrepancy X < ∏ i : Fin s, (b i - a i)) :
    ∃ n : Fin N, (fun i ↦ Int.fract (X n i)) ∈ NumberTheory.Discrepancy.axisBox a b :=
  NumberTheory.Discrepancy.exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt
    hN ha hb hab hlt

/-- **Multidimensional Erdős–Turán–Koksma–Szüsz Inequality**: for $N \ge 1$, $s, K \in \mathbb{N}$,
and any $N$-tuple $X$ in $\mathbb{R}^s$,
$$D_N(X) \le \left(\frac{3}{2}\right)^s \left(\frac{2}{K + 1} +
  \sum_{0 < \|k\|_\infty \le K} \frac{1}{r(k)}
    \left|\frac{1}{N} \sum_{n} \mathrm{e}(k \cdot X_n)\right|\right).$$ -/
theorem boxDiscrepancy_le_etks {s N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin s → ℝ) (K : ℕ) :
    boxDiscrepancy X ≤
      (3 / 2 : ℝ) ^ s * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ NumberTheory.Discrepancy.freqBox s K,
          (1 / NumberTheory.Discrepancy.prodWeight k) *
            ‖(1 / (N : ℂ)) * ∑ n : Fin N,
              CircleMethod.stdExp (∑ i : Fin s, (k i : ℝ) * X n i)‖) :=
  NumberTheory.Discrepancy.linfExtremeDiscrepancy_fract_div_le_etks hN X K

end Discrepancy

/-! ### Subsection 2.3: Van der Corput Bound and Trigonometric Saving Exponent -/

section VanDerCorputAndSavingExp

/-- **Higher-derivative van der Corput bound on dyadic intervals $(N, 2N]$**: there exists an
absolute constant $C > 0$ such that for all $q, N \in \mathbb{N}$, $\lambda > 0$, $\alpha \ge 1$,
and $f \in C^{q+2}([N, 2N])$ satisfying $\lambda \le |f^{(q+2)}(t)| \le \alpha \lambda$ on
$[N, 2N]$,
$$\left|\sum_{n = N + 1}^{2N} \mathrm{e}(f(n))\right| \le C \left(
  N (\alpha^2 \lambda)^{\frac{1}{4 \cdot 2^q - 2}}
  + N^{1 - \frac{1}{2 \cdot 2^q}} \alpha^{\frac{1}{2 \cdot 2^q}}
  + N^{\left(\frac{2^q - 1}{2^q}\right)^2} \lambda^{-\frac{1}{2 \cdot 2^q}}
\right).$$ -/
theorem exists_const_vanDerCorput_dyadic :
    ∃ C : ℝ, 0 < C ∧ ∀ (q N : ℕ) (f : ℝ → ℝ) (lam α : ℝ),
      0 < lam → 1 ≤ α →
      ContDiffOn ℝ ((q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc (N : ℝ) (2 * (N : ℝ))) →
      (∀ t ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)),
        lam ≤ |iteratedDeriv (q + 2) f t| ∧ |iteratedDeriv (q + 2) f t| ≤ α * lam) →
      ‖∑ n ∈ Finset.Ioc N (2 * N), CircleMethod.stdExp (f n)‖ ≤
        C * ((N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * (2 : ℝ) ^ q - 2)) +
          (N : ℝ) ^ (1 - 1 / (2 * (2 : ℝ) ^ q)) * α ^ (1 / (2 * (2 : ℝ) ^ q)) +
          (N : ℝ) ^ ((((2 : ℝ) ^ q - 1) / (2 : ℝ) ^ q) ^ 2) *
            lam ^ (-1 / (2 * (2 : ℝ) ^ q))) :=
  CircleMethod.exists_const_norm_sum_Ioc_two_mul_stdExp_le_vanDerCorput

/-- Saving exponent $\theta(c) = 2^{-(c + 2)} \|c\|$ for fractional-power exponential sums. -/
noncomputable def trigSavingExp (c : ℝ) : ℝ := (2 : ℝ) ^ (-(c + 2)) * Real.distInt c

/-- Defining equation for `Papers.arxiv_2104_11701.trigSavingExp`. -/
theorem trigSavingExp_def (c : ℝ) :
    trigSavingExp c = (2 : ℝ) ^ (-(c + 2)) * Real.distInt c := rfl

/-- Positivity of `trigSavingExp c` when $c \notin \mathbb{Z}$. -/
theorem trigSavingExp_pos {c : ℝ} (hc : ∀ k : ℤ, c ≠ (k : ℝ)) : 0 < trigSavingExp c := by
  rw [trigSavingExp_def]
  refine mul_pos (Real.rpow_pos_of_pos two_pos _) ?_
  refine lt_of_le_of_ne (Real.distInt_nonneg c) (Ne.symm fun h0 ↦ ?_)
  obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
  exact hc m hm

/-- Positivity of `trigSavingExp c` for $c \in (1, \infty) \setminus \mathbb{N}$. -/
theorem trigSavingExp_pos_of_one_lt {c : ℝ} (hc : 1 < c) (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    0 < trigSavingExp c := by
  refine trigSavingExp_pos fun k hm ↦ ?_
  have hk_pos : (0 : ℤ) < k := by
    exact_mod_cast (hm ▸ (zero_lt_one.trans hc) : (0 : ℝ) < (k : ℝ))
  lift k to ℕ using hk_pos.le
  exact hc_nat k hm

/-- Upper bound $\theta(c) < 1$ for $1 < c$. -/
theorem trigSavingExp_lt_one {c : ℝ} (hc : 1 < c) : trigSavingExp c < 1 := by
  rw [trigSavingExp_def]
  have hpow : (2 : ℝ) ^ (-(c + 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hmul : (2 : ℝ) ^ (-(c + 2)) * Real.distInt c ≤ 1 * (1 / 2) :=
    mul_le_mul hpow (Real.distInt_le_half c) (Real.distInt_nonneg c) zero_le_one
  linarith

end VanDerCorputAndSavingExp

/-! ### Subsection 2.3: Uniform Fractional-Power Exponential Sum Bound -/

section TrigSumRpowTuple

private lemma fract_and_distInt_facts {c : ℝ} (hc : 1 < c) (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    1 ≤ ⌊c⌋₊ ∧
    Int.fract c = c - (⌊c⌋₊ : ℝ) ∧
    0 < Int.fract c ∧
    Int.fract c < 1 ∧
    0 < Real.distInt c ∧
    Real.distInt c ≤ 1 / 2 ∧
    Real.distInt c ≤ Int.fract c ∧
    Real.distInt c ≤ 1 - Int.fract c := by
  have hfl_ge1 : 1 ≤ ⌊c⌋₊ := Nat.floor_pos.mpr hc.le
  have hfl_int : ⌊c⌋ = (⌊c⌋₊ : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le (zero_le_one.trans hc.le),
      by exact_mod_cast Nat.lt_floor_add_one c⟩
  have hfr_eq : Int.fract c = c - (⌊c⌋₊ : ℝ) := by
    rw [Int.fract, hfl_int, Int.cast_natCast]
  have hfr_pos : 0 < Int.fract c := by
    refine lt_of_le_of_ne (Int.fract_nonneg c) (Ne.symm fun h0 ↦ ?_)
    have heq : c = (⌊c⌋₊ : ℝ) := by linarith
    exact hc_nat ⌊c⌋₊ heq
  have hfr_lt1 : Int.fract c < 1 := Int.fract_lt_one c
  have hdist_pos : 0 < Real.distInt c := by
    refine lt_of_le_of_ne (Real.distInt_nonneg c) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
    have hm_pos : (0 : ℤ) < m := by
      exact_mod_cast (hm ▸ (zero_lt_one.trans hc) : (0 : ℝ) < (m : ℝ))
    lift m to ℕ using hm_pos.le
    exact hc_nat m hm
  have hdist_half : Real.distInt c ≤ 1 / 2 := Real.distInt_le_half c
  have hdist_fr : Real.distInt c ≤ Int.fract c := by
    have h := Real.distInt_le_abs_sub_int c (⌊c⌋₊ : ℤ)
    rw [Int.cast_natCast, ← hfr_eq, abs_of_pos hfr_pos] at h
    exact h
  have hdist_1fr : Real.distInt c ≤ 1 - Int.fract c := by
    have h := Real.distInt_le_abs_sub_int c ((⌊c⌋₊ + 1 : ℕ) : ℤ)
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one,
      show c - ((⌊c⌋₊ : ℝ) + 1) = -(1 - Int.fract c) by linarith,
      abs_neg, abs_of_pos (sub_pos.mpr hfr_lt1)] at h
    exact h
  exact ⟨hfl_ge1, hfr_eq, hfr_pos, hfr_lt1, hdist_pos, hdist_half, hdist_fr, hdist_1fr⟩

private lemma contDiffOn_rpow_const_Icc {a b p : ℝ} (ha : 0 < a) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun t : ℝ ↦ t ^ p) (Set.Icc a b) :=
  fun _ ht ↦ (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le ha ht.1).ne').contDiffWithinAt

private lemma iteratedDeriv_rpow_const_of_pos :
    ∀ (m : ℕ) {p x : ℝ}, 0 < x →
      iteratedDeriv m (fun t : ℝ ↦ t ^ p) x =
        (∏ j ∈ Finset.range m, (p - (j : ℝ))) * x ^ (p - (m : ℝ))
  | 0, p, x, _ => by simp
  | m + 1, p, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t : ℝ ↦ t ^ p) =ᶠ[nhds x]
        fun t : ℝ ↦ (∏ j ∈ Finset.range m, (p - (j : ℝ))) * t ^ (p - (m : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_rpow_const_of_pos m ht
    rw [hev.deriv_eq,
      ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).deriv,
      Finset.prod_range_succ]
    have hexp : p - (m : ℝ) - 1 = p - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]
    ring

private lemma contDiffOn_rpow_tuple {k : ℕ} (c : ℝ) (a : Fin (k + 1) → ℝ)
    {N : ℕ} (hN : 1 ≤ N) (m : WithTop ℕ∞) :
    ContDiffOn ℝ m (fun t : ℝ ↦ ∑ ℓ : Fin (k + 1), a ℓ * t ^ (c - (ℓ.val : ℝ)))
      (Set.Icc (N : ℝ) (2 * (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ContDiffOn.sum fun ℓ _ ↦ ?_
  exact contDiffOn_const.mul (contDiffOn_rpow_const_Icc hN_pos m)

private lemma iteratedDeriv_rpow_tuple {k : ℕ} (c : ℝ) (a : Fin (k + 1) → ℝ)
    (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t : ℝ ↦ ∑ ℓ : Fin (k + 1), a ℓ * t ^ (c - (ℓ.val : ℝ))) x =
      ∑ ℓ : Fin (k + 1),
        a ℓ * (∏ j ∈ Finset.range m, (c - (ℓ.val : ℝ) - (j : ℝ))) *
          x ^ (c - (ℓ.val : ℝ) - (m : ℝ)) := by
  have hcd : ∀ ℓ ∈ (Finset.univ : Finset (Fin (k + 1))),
      ContDiffAt ℝ m (fun t : ℝ ↦ a ℓ * t ^ (c - (ℓ.val : ℝ))) x := fun ℓ _ ↦
    contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')
  have hsum_fn : (fun t : ℝ ↦ ∑ ℓ : Fin (k + 1), a ℓ * t ^ (c - (ℓ.val : ℝ))) =
      ∑ ℓ : Fin (k + 1), (fun t : ℝ ↦ a ℓ * t ^ (c - (ℓ.val : ℝ))) := by
    ext t
    simp
  rw [hsum_fn, iteratedDeriv_sum hcd]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_rpow_const_of_pos m hx]
  ring

private lemma rpow_le_max_one {x r : ℝ} (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    x ^ r ≤ max 1 x :=
  (Real.rpow_le_rpow hx (le_max_right 1 x) hr0).trans
    ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 x) hr1).trans_eq (Real.rpow_one _))

private lemma rpow_mul_const_rpow_le {N C r e₀ e₁ E : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hexp : e₀ + e₁ * r ≤ E) :
    N ^ e₀ * (C * N ^ e₁) ^ r ≤ max 1 C * N ^ E := by
  have hN_pos : 0 < N := by linarith
  have hC_bd : C ^ r ≤ max 1 C := rpow_le_max_one hC hr0 hr1
  calc N ^ e₀ * (C * N ^ e₁) ^ r
      = C ^ r * (N ^ e₀ * (N ^ e₁) ^ r) := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg hN_pos.le _)]; ring
    _ ≤ max 1 C * (N ^ e₀ * N ^ (e₁ * r)) := by
        rw [← Real.rpow_mul hN_pos.le]
        exact mul_le_mul_of_nonneg_right hC_bd (by positivity)
    _ = max 1 C * N ^ (e₀ + e₁ * r) := by rw [← Real.rpow_add hN_pos]
    _ ≤ max 1 C * N ^ E :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) (by positivity)

private lemma trigSavingExp_lt_div_eight {c : ℝ} (hc : 1 < c) (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    trigSavingExp c < Real.distInt c / 8 ∧ trigSavingExp c < 1 / 16 := by
  obtain ⟨_, _, _, _, hdist_pos, hdist_half, _, _⟩ := fract_and_distInt_facts hc hc_nat
  have hpow : (2 : ℝ) ^ (-(c + 2)) < 1 / 8 :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -(c + 2) < (-3 : ℝ))).trans_eq
      (by norm_num)
  have h1 : trigSavingExp c < Real.distInt c / 8 := by
    rw [trigSavingExp_def]; linarith [mul_lt_mul_of_pos_right hpow hdist_pos]
  exact ⟨h1, by linarith⟩

private lemma trigSum_rpow_fract_kusmin {N : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ))
    {fc lam₁ α₀ : ℝ} (hfr_pos : 0 < fc) (hfr_lt1 : fc < 1)
    (hlam₁_pos : 0 < lam₁) (hlam₁_quarter : lam₁ ≤ 1 / 4) (hα₀_ne : α₀ ≠ 0)
    (hderiv_bd : ∀ ξ : ℝ, (N : ℝ) ≤ ξ → ξ ≤ 2 * (N : ℝ) →
      lam₁ ≤ |α₀ * fc * ξ ^ (fc - 1)| ∧ |α₀ * fc * ξ ^ (fc - 1)| ≤ 1 / 4) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), CircleMethod.stdExp (α₀ * (n : ℝ) ^ fc)‖ ≤ 1 + 1 / lam₁ := by
  let g : ℝ → ℝ := fun t ↦ α₀ * t ^ fc
  let g' : ℝ → ℝ := fun t ↦ α₀ * fc * t ^ (fc - 1)
  have hstep_mvt : ∀ n ∈ Finset.Ico (N + 1) (2 * N),
      ∃ ξ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) = g' ξ := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < N + 1 by omega).trans_le hn.1
    have hcont : ContinuousOn g (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦
        Or.inl (lt_of_lt_of_le hn_pos ht.1).ne')
    have hdiff : ∀ t ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt g (g' t) t := fun t ht ↦
      ((Real.hasDerivAt_rpow_const (x := t) (p := fc)
        (Or.inl (lt_trans hn_pos ht.1).ne')).const_mul α₀).congr_deriv (by dsimp [g']; ring)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (n : ℝ) < (n : ℝ) + 1)
      hcont hdiff
    rw [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, div_one] at hslope
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    exact ⟨ξ, hξ, hslope.symm⟩
  have hlam₁_half : lam₁ ≤ 1 / 2 := hlam₁_quarter.trans (by norm_num)
  have hmvt_rpow : ∀ n₁ ∈ Finset.Ico (N + 1) (2 * N), ∀ n₂ ∈ Finset.Ico (N + 1) (2 * N),
      n₁ < n₂ → ∃ ξ₁ ξ₂ : ℝ, 0 < ξ₁ ∧ ξ₁ ≤ ξ₂ ∧
        g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) = g' ξ₁ ∧
        g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ) = g' ξ₂ := by
    intro n₁ hn₁ n₂ hn₂ hlt
    obtain ⟨ξ₁, hξ₁, hs₁⟩ := hstep_mvt n₁ hn₁
    obtain ⟨ξ₂, hξ₂, hs₂⟩ := hstep_mvt n₂ hn₂
    have hξ₁_pos : 0 < ξ₁ :=
      lt_trans (by exact_mod_cast (Nat.zero_lt_of_lt (Finset.mem_Ico.mp hn₁).1)) hξ₁.1
    have hξ₁₂ : ξ₁ ≤ ξ₂ := by
      have hn₁₂ : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hlt
      linarith [hξ₁.2, hξ₂.1]
    exact ⟨ξ₁, ξ₂, hξ₁_pos, hξ₁₂, hs₁, hs₂⟩
  have hξ_in_Icc : ∀ n ∈ Finset.Ico (N + 1) (2 * N), ∀ ξ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
      (N : ℝ) ≤ ξ ∧ ξ ≤ 2 * (N : ℝ) := by
    intro n hn ξ hξ; rw [Finset.mem_Ico] at hn
    exact ⟨le_trans (by exact_mod_cast (by omega : N ≤ n)) hξ.1.le,
      le_trans hξ.2.le (by exact_mod_cast (by omega : n + 1 ≤ 2 * N))⟩
  rcases lt_or_gt_of_ne hα₀_ne with hneg | hpos
  · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hlam₁_pos hlam₁_half
      (fun n hn ↦ ?_) (Or.inl fun n₁ hn₁ n₂ hn₂ hle ↦ ?_)
    · obtain ⟨ξ, hξ, hslope⟩ := hstep_mvt n hn
      obtain ⟨hξ_lo, hξ_hi⟩ := hξ_in_Icc n hn ξ hξ
      have hg'_neg : g' ξ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hfr_pos)
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hN_pos hξ_lo) _)
      obtain ⟨hlo, hhi⟩ := hderiv_bd ξ hξ_lo hξ_hi
      rw [show α₀ * fc * ξ ^ (fc - 1) = g' ξ from rfl, abs_of_neg hg'_neg] at hlo hhi
      rw [hslope, Int.cast_neg, Int.cast_one]
      exact ⟨by linarith, by linarith⟩
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · obtain ⟨ξ₁, ξ₂, hξ₁_pos, hξ₁₂, hs₁, hs₂⟩ := hmvt_rpow n₁ hn₁ n₂ hn₂ hlt
        rw [hs₁, hs₂]
        exact mul_le_mul_of_nonpos_left
          (Real.rpow_le_rpow_of_nonpos hξ₁_pos hξ₁₂ (by linarith))
          (mul_neg_of_neg_of_pos hneg hfr_pos).le
  · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hlam₁_pos hlam₁_half
      (fun n hn ↦ ?_) (Or.inr fun n₁ hn₁ n₂ hn₂ hle ↦ ?_)
    · obtain ⟨ξ, hξ, hslope⟩ := hstep_mvt n hn
      obtain ⟨hξ_lo, hξ_hi⟩ := hξ_in_Icc n hn ξ hξ
      have hg'_pos : 0 < g' ξ := mul_pos (mul_pos hpos hfr_pos)
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hN_pos hξ_lo) _)
      obtain ⟨hlo, hhi⟩ := hderiv_bd ξ hξ_lo hξ_hi
      rw [show α₀ * fc * ξ ^ (fc - 1) = g' ξ from rfl, abs_of_pos hg'_pos] at hlo hhi
      rw [hslope, Int.cast_zero, zero_add, zero_add]
      exact ⟨hlo, by linarith⟩
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · obtain ⟨ξ₁, ξ₂, hξ₁_pos, hξ₁₂, hs₁, hs₂⟩ := hmvt_rpow n₁ hn₁ n₂ hn₂ hlt
        rw [hs₁, hs₂]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hξ₁_pos hξ₁₂ (by linarith))
          (mul_pos hpos hfr_pos).le

private lemma trigSum_rpow_tuple_case1 {c : ℝ} (hc : 1 < c) (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    ∃ A₁ B₁ : ℝ, 0 < B₁ ∧ ∀ (N : ℕ), A₁ < (N : ℝ) →
      ∀ (a : Fin (⌊c⌋₊ + 1) → ℝ),
        (∀ ℓ : Fin (⌊c⌋₊ + 1), ℓ.val < ⌊c⌋₊ → a ℓ = 0) →
        a ⟨⌊c⌋₊, Nat.lt_succ_self _⟩ ≠ 0 →
        (∀ ℓ : Fin (⌊c⌋₊ + 1), a ℓ = 0 ∨
          ((N : ℝ) ^ (-Real.distInt c / 2) ≤ |a ℓ| ∧
            |a ℓ| ≤ (N : ℝ) ^ (Real.distInt c / 2))) →
        ‖∑ n ∈ Finset.Ioc N (2 * N),
            CircleMethod.stdExp
              (∑ ℓ : Fin (⌊c⌋₊ + 1), a ℓ * (n : ℝ) ^ (c - (ℓ.val : ℝ)))‖ ≤
          B₁ * (N : ℝ) ^ (1 - trigSavingExp c) := by
  obtain ⟨_, hfr_eq, hfr_pos, hfr_lt1, hdist_pos, _, _, hdist_1fr⟩ :=
    fract_and_distInt_facts hc hc_nat
  obtain ⟨hθ_lt_d8, _⟩ := trigSavingExp_lt_div_eight hc hc_nat
  have hθ_lt1 : trigSavingExp c < 1 := trigSavingExp_lt_one hc
  set δ : ℝ := Real.distInt c; set fc : ℝ := Int.fract c; set θ : ℝ := trigSavingExp c
  set A₁ : ℝ := max 3 ((4 : ℝ) ^ (2 / δ))
  set c₁ : ℝ := fc * (2 : ℝ) ^ (fc - 1)
  have hc₁_pos : 0 < c₁ := mul_pos hfr_pos (Real.rpow_pos_of_pos two_pos _)
  set B₁ : ℝ := 1 + c₁⁻¹
  refine ⟨A₁, B₁, by positivity, fun N hNA a hzero ha_ne ha_bd ↦ ?_⟩
  have hN3 : (3 : ℝ) < (N : ℝ) := (le_max_left 3 _).trans_lt hNA
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_neg_le : (N : ℝ) ^ (-δ / 2) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ^ (2 / δ) < (N : ℝ) := (le_max_right 3 _).trans_lt hNA
    have hr := Real.rpow_le_rpow (by positivity) h4.le (by positivity : 0 ≤ δ / 2)
    rw [← Real.rpow_mul (by positivity),
      show (2 / δ) * (δ / 2) = 1 by field_simp [hdist_pos.ne'], Real.rpow_one] at hr
    rw [show -δ / 2 = -(δ / 2) by ring, Real.rpow_neg hN_pos.le]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hN_pos _) (by norm_num)).mpr (by linarith)
  set ℓ₀ : Fin (⌊c⌋₊ + 1) := ⟨⌊c⌋₊, Nat.lt_succ_self _⟩
  have ha_sum_eq : ∀ t : ℝ,
      (∑ ℓ : Fin (⌊c⌋₊ + 1), a ℓ * t ^ (c - (ℓ.val : ℝ))) = a ℓ₀ * t ^ fc := fun t ↦ by
    rw [Finset.sum_eq_single ℓ₀]
    · rw [show c - (ℓ₀.val : ℝ) = fc from hfr_eq.symm]
    · intro ℓ _ hne
      have hlt : ℓ.val < ⌊c⌋₊ :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp ℓ.isLt) fun heq ↦ hne (Fin.ext heq)
      rw [hzero ℓ hlt, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ ℓ₀) hmem
  have ha_bd₀ : (N : ℝ) ^ (-δ / 2) ≤ |a ℓ₀| ∧ |a ℓ₀| ≤ (N : ℝ) ^ (δ / 2) :=
    (ha_bd ℓ₀).resolve_left ha_ne
  set lam₁ : ℝ := c₁ * (N : ℝ) ^ (-δ / 2 + fc - 1)
  have hlam₁_pos : 0 < lam₁ := mul_pos hc₁_pos (Real.rpow_pos_of_pos hN_pos _)
  have hN_hi_le : (N : ℝ) ^ (δ / 2 + fc - 1) ≤ (N : ℝ) ^ (-δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hlam₁_le_quarter : lam₁ ≤ 1 / 4 := by
    have ht_le : (N : ℝ) ^ (-δ / 2 + fc - 1) ≤ (N : ℝ) ^ (δ / 2 + fc - 1) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have h2_le1 : (2 : ℝ) ^ (fc - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have hc₁_le1 : c₁ ≤ 1 :=
      (mul_le_mul hfr_lt1.le h2_le1 (Real.rpow_nonneg zero_le_two _) zero_le_one).trans_eq
        (mul_one 1)
    calc lam₁ = c₁ * (N : ℝ) ^ (-δ / 2 + fc - 1) := rfl
      _ ≤ 1 * (N : ℝ) ^ (δ / 2 + fc - 1) :=
          mul_le_mul hc₁_le1 ht_le (Real.rpow_nonneg hN_pos.le _) zero_le_one
      _ ≤ 1 / 4 := by linarith
  have hg'_abs : ∀ ξ : ℝ, (N : ℝ) ≤ ξ → ξ ≤ 2 * (N : ℝ) →
      lam₁ ≤ |a ℓ₀ * fc * ξ ^ (fc - 1)| ∧ |a ℓ₀ * fc * ξ ^ (fc - 1)| ≤ 1 / 4 := by
    intro ξ hlo hhi
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hN_pos hlo
    rw [abs_mul, abs_mul, abs_of_pos hfr_pos, abs_of_pos (Real.rpow_pos_of_pos hξ_pos _)]
    have hrpow_lo : (2 * (N : ℝ)) ^ (fc - 1) ≤ ξ ^ (fc - 1) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hhi (by linarith)
    have hrpow_hi : ξ ^ (fc - 1) ≤ (N : ℝ) ^ (fc - 1) :=
      Real.rpow_le_rpow_of_nonpos hN_pos hlo (by linarith)
    refine ⟨?_, ?_⟩
    · calc lam₁ = (N : ℝ) ^ (-δ / 2) * fc * (2 * (N : ℝ)) ^ (fc - 1) := by
            dsimp [lam₁, c₁]
            rw [Real.mul_rpow zero_le_two hN_pos.le,
              show -δ / 2 + fc - 1 = (-δ / 2) + (fc - 1) by ring, Real.rpow_add hN_pos]; ring
        _ ≤ |a ℓ₀| * fc * ξ ^ (fc - 1) := by gcongr; exact ha_bd₀.1
    · calc |a ℓ₀| * fc * ξ ^ (fc - 1)
          ≤ (N : ℝ) ^ (δ / 2) * 1 * (N : ℝ) ^ (fc - 1) := by gcongr; exact ha_bd₀.2
        _ = (N : ℝ) ^ (δ / 2 + fc - 1) := by
            rw [mul_one, ← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ 1 / 4 := hN_hi_le.trans hN_neg_le
  have hkusmin := trigSum_rpow_fract_kusmin hN_pos hfr_pos hfr_lt1 hlam₁_pos hlam₁_le_quarter
    ha_ne hg'_abs
  have hone_le_Nθ : 1 ≤ (N : ℝ) ^ (1 - θ) := Real.one_le_rpow hN_ge1 (by linarith)
  have hinv_le : 1 / lam₁ ≤ c₁⁻¹ * (N : ℝ) ^ (1 - θ) := by
    rw [show 1 / lam₁ = c₁⁻¹ * (N : ℝ) ^ (δ / 2 + 1 - fc) by
      dsimp [lam₁]; rw [one_div, mul_inv, ← Real.rpow_neg hN_pos.le]; ring_nf]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (inv_nonneg.mpr hc₁_pos.le)
  have hsum_eq : (∑ n ∈ Finset.Ioc N (2 * N),
        CircleMethod.stdExp (∑ ℓ : Fin (⌊c⌋₊ + 1), a ℓ * (n : ℝ) ^ (c - (ℓ.val : ℝ)))) =
      ∑ n ∈ Finset.Ioc N (2 * N), CircleMethod.stdExp (a ℓ₀ * (n : ℝ) ^ fc) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [ha_sum_eq (n : ℝ)]
  rw [hsum_eq]
  calc ‖∑ n ∈ Finset.Ioc N (2 * N), CircleMethod.stdExp (a ℓ₀ * (n : ℝ) ^ fc)‖
      ≤ 1 + 1 / lam₁ := hkusmin
    _ ≤ (N : ℝ) ^ (1 - θ) + c₁⁻¹ * (N : ℝ) ^ (1 - θ) := add_le_add hone_le_Nθ hinv_le
    _ = B₁ * (N : ℝ) ^ (1 - θ) := by dsimp [B₁]; ring

private lemma trigSum_exp_T1 {c δ fc Q : ℝ} (hQ_ge1 : 1 ≤ Q) (hQ_le : Q ≤ (2 : ℝ) ^ (c - 1))
    (hdist_pos : 0 < δ) (hdist_1fr : δ ≤ 1 - fc) :
    1 + (δ / 2 + fc - 1) / (4 * Q - 2) ≤ 1 - (2 : ℝ) ^ (-(c + 2)) * δ := by
  have h4Q2_pos : 0 < 4 * Q - 2 := by linarith
  have h4Q_lt : 4 * Q - 2 < (2 : ℝ) ^ (c + 1) := by
    calc 4 * Q - 2 < 4 * Q := by linarith
      _ ≤ 4 * (2 : ℝ) ^ (c - 1) := by linarith
      _ = (2 : ℝ) ^ (c + 1) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]; congr 1; ring
  have hdiv_le : (-(δ / 2)) / (4 * Q - 2) ≤ (-(δ / 2)) / (2 : ℝ) ^ (c + 1) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) h4Q2_pos h4Q_lt.le
  have hθ_eq : (δ / 2) / (2 : ℝ) ^ (c + 1) = (2 : ℝ) ^ (-(c + 2)) * δ := by
    conv_rhs =>
      rw [show (-(c + 2) : ℝ) = -(c + 1) + -1 by ring, Real.rpow_add two_pos,
        Real.rpow_neg zero_le_two, Real.rpow_neg zero_le_two, Real.rpow_one]
    ring
  have hstep : (δ / 2 + fc - 1) / (4 * Q - 2) ≤ -(2 : ℝ) ^ (-(c + 2)) * δ := by
    calc (δ / 2 + fc - 1) / (4 * Q - 2)
        ≤ (-(δ / 2)) / (4 * Q - 2) :=
          div_le_div_of_nonneg_right (by linarith : δ / 2 + fc - 1 ≤ -(δ / 2)) h4Q2_pos.le
      _ ≤ (-(δ / 2)) / (2 : ℝ) ^ (c + 1) := hdiv_le
      _ = -(2 : ℝ) ^ (-(c + 2)) * δ := by rw [neg_div, hθ_eq]; ring
  linarith

private lemma trigSum_theta_le_inv_two_mul {c δ Q : ℝ} (hQ_pos : 0 < Q)
    (hQ_le : Q ≤ (2 : ℝ) ^ (c - 1)) (hdist_half : δ ≤ 1 / 2) :
    (2 : ℝ) ^ (-(c + 2)) * δ ≤ 1 / (2 * Q) := by
  have h2Q_pos : 0 < 2 * Q := by positivity
  have h2Q_le : 2 * Q ≤ (2 : ℝ) ^ c := by
    calc 2 * Q ≤ 2 * (2 : ℝ) ^ (c - 1) := by linarith
      _ = (2 : ℝ) ^ c := by
          conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add two_pos]; congr 1; ring
  have hinv_le : (2 : ℝ) ^ (-c) ≤ 1 / (2 * Q) := by
    rw [Real.rpow_neg zero_le_two, ← one_div]
    exact one_div_le_one_div_of_le h2Q_pos h2Q_le
  have hθ_le : (2 : ℝ) ^ (-(c + 2)) * δ ≤ (2 : ℝ) ^ (-c) := by
    rw [show (-(c + 2) : ℝ) = -2 + -c by ring, Real.rpow_add two_pos]
    calc (2 : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-c) * δ
        ≤ (2 : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-c) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hdist_half (by positivity)
      _ ≤ 1 * (2 : ℝ) ^ (-c) := by
          have hpow_nn : 0 ≤ (2 : ℝ) ^ (-c) := by positivity
          linarith [show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num]
      _ = (2 : ℝ) ^ (-c) := one_mul _
  exact hθ_le.trans hinv_le

private lemma trigSum_exp_T3 {δ fc θ : ℝ} {q : ℕ}
    (hθ_lt_16 : θ < 1 / 16) (hθ_le : θ ≤ 1 / (2 * (2 : ℝ) ^ q))
    (hdist_fr : δ ≤ fc) (hfr_pos : 0 < fc) :
    (((2 : ℝ) ^ q - 1) / (2 : ℝ) ^ q) ^ 2 + (δ / 2 + 1 - fc) / (2 * (2 : ℝ) ^ q) ≤ 1 - θ := by
  rcases eq_or_ne q 0 with rfl | hq_ne
  · norm_num; linarith
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_ne
    set Q : ℝ := (2 : ℝ) ^ q
    have hQ_ge2 : 2 ≤ Q := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ one_le_two hq1
    have hQ_pos : 0 < Q := by linarith
    have hid : 1 - (((Q - 1) / Q) ^ 2 + (δ / 2 + 1 - fc) / (2 * Q)) =
        (Q * (3 - δ / 2 + fc) - 2) / (2 * Q ^ 2) := by
      field_simp; ring
    have hnum_ge : 2 * Q ≤ Q * (3 - δ / 2 + fc) - 2 := by nlinarith
    have h1_sub : 1 / Q ≤ 1 - (((Q - 1) / Q) ^ 2 + (δ / 2 + 1 - fc) / (2 * Q)) := by
      rw [hid, le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (by positivity)]
      nlinarith
    have hθ_le_Q : θ ≤ 1 / Q :=
      hθ_le.trans (one_div_le_one_div_of_le hQ_pos (by linarith))
    linarith

private lemma dCoeff_abs_bounds {c : ℝ} (hc : 1 < c) {m : ℕ} (ℓ : Fin (⌊c⌋₊ + 1))
    (hm : m ≤ ⌊c⌋₊ + 1) :
    Real.distInt c ^ (⌊c⌋₊ + 1) ≤ |∏ j ∈ Finset.range m, (c - (ℓ.val : ℝ) - (j : ℝ))| ∧
      |∏ j ∈ Finset.range m, (c - (ℓ.val : ℝ) - (j : ℝ))| ≤ (3 * c + 1) ^ (⌊c⌋₊ + 1) := by
  have hfac_lo : ∀ j ∈ Finset.range m, Real.distInt c ≤ |c - (ℓ.val : ℝ) - (j : ℝ)| := fun j _ ↦ by
    have h := Real.distInt_le_abs_sub_int c ((ℓ.val + j : ℕ) : ℤ)
    rw [Int.cast_natCast, Nat.cast_add] at h
    rwa [show c - (ℓ.val : ℝ) - (j : ℝ) = c - ((ℓ.val : ℝ) + (j : ℝ)) by ring]
  have hfac_hi : ∀ j ∈ Finset.range m, |c - (ℓ.val : ℝ) - (j : ℝ)| ≤ 3 * c + 1 := fun j hj ↦ by
    have hℓc : (ℓ.val : ℝ) ≤ c :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp ℓ.isLt)).trans (Nat.floor_le (zero_le_one.trans hc.le))
    have hjc : (j : ℝ) ≤ c + 1 :=
      (Nat.cast_le.mpr ((Finset.mem_range.mp hj).le.trans hm)).trans
        (by push_cast; linarith [Nat.floor_le (zero_le_one.trans hc.le)])
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · calc Real.distInt c ^ (⌊c⌋₊ + 1)
        ≤ Real.distInt c ^ m :=
          pow_le_pow_of_le_one (Real.distInt_nonneg c)
            ((Real.distInt_le_half c).trans (by norm_num)) hm
      _ = ∏ _j ∈ Finset.range m, Real.distInt c := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range m, |c - (ℓ.val : ℝ) - (j : ℝ)| :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.distInt_nonneg c) hfac_lo
      _ = |∏ j ∈ Finset.range m, (c - (ℓ.val : ℝ) - (j : ℝ))| := (Finset.abs_prod _ _).symm
  · calc |∏ j ∈ Finset.range m, (c - (ℓ.val : ℝ) - (j : ℝ))|
        = ∏ j ∈ Finset.range m, |c - (ℓ.val : ℝ) - (j : ℝ)| := Finset.abs_prod _ _
      _ ≤ ∏ _j ∈ Finset.range m, (3 * c + 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hfac_hi
      _ = (3 * c + 1) ^ m := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ (3 * c + 1) ^ (⌊c⌋₊ + 1) := pow_le_pow_right₀ (by linarith) hm

private lemma trigSum_rpow_tuple_deriv_bounds {c : ℝ} (hc : 1 < c) {N : ℕ} (hN1 : 1 ≤ N)
    {ℓ₀ : Fin (⌊c⌋₊ + 1)} {q : ℕ} (hq_add : ℓ₀.val + (q + 2) = ⌊c⌋₊ + 1)
    {a : Fin (⌊c⌋₊ + 1) → ℝ} (hzero : ∀ ℓ : Fin (⌊c⌋₊ + 1), ℓ.val < ℓ₀.val → a ℓ = 0)
    (ha_bd : ∀ ℓ : Fin (⌊c⌋₊ + 1), a ℓ = 0 ∨
      ((N : ℝ) ^ (-Real.distInt c / 2) ≤ |a ℓ| ∧ |a ℓ| ≤ (N : ℝ) ^ (Real.distInt c / 2)))
    (hfr_eq : Int.fract c = c - (⌊c⌋₊ : ℝ)) (hfr_lt1 : Int.fract c < 1)
    (hdist_half : Real.distInt c ≤ 1 / 2)
    {c_lo : ℝ} (hc_lo_pos : 0 < c_lo)
    (hlam_lo : c_lo * (N : ℝ) ^ (-Real.distInt c / 2 + Int.fract c - 1) ≤
      (1 / 2) * |a ℓ₀| * |∏ j ∈ Finset.range (q + 2), (c - (ℓ₀.val : ℝ) - (j : ℝ))| *
        (2 * (N : ℝ)) ^ (Int.fract c - 1))
    (htail_ratio : (((⌊c⌋₊ : ℝ) + 1) * (3 * c + 1) ^ (⌊c⌋₊ + 1) / c_lo) *
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (N : ℝ) (2 * (N : ℝ))) :
    let lam := (1 / 2) * |a ℓ₀| * |∏ j ∈ Finset.range (q + 2), (c - (ℓ₀.val : ℝ) - (j : ℝ))| *
      (2 * (N : ℝ)) ^ (Int.fract c - 1)
    lam ≤ |iteratedDeriv (q + 2)
      (fun x ↦ ∑ ℓ : Fin (⌊c⌋₊ + 1), a ℓ * x ^ (c - (ℓ.val : ℝ))) t| ∧
    |iteratedDeriv (q + 2)
      (fun x ↦ ∑ ℓ : Fin (⌊c⌋₊ + 1), a ℓ * x ^ (c - (ℓ.val : ℝ))) t| ≤
      ((2 : ℝ) ^ (2 - Int.fract c) + 1) * lam := by
  intro lam
  let δ : ℝ := Real.distInt c; let fc : ℝ := Int.fract c
  let D_max : ℝ := (3 * c + 1) ^ (⌊c⌋₊ + 1)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht.1
  have hq_le : q + 2 ≤ ⌊c⌋₊ + 1 := by omega
  rw [iteratedDeriv_rpow_tuple c a (q + 2) ht_pos]
  let term : Fin (⌊c⌋₊ + 1) → ℝ := fun ℓ ↦
    a ℓ * (∏ j ∈ Finset.range (q + 2), (c - (ℓ.val : ℝ) - (j : ℝ))) *
      t ^ (c - (ℓ.val : ℝ) - ((q + 2 : ℕ) : ℝ))
  have hsplit : (∑ ℓ : Fin (⌊c⌋₊ + 1), term ℓ) =
      term ℓ₀ + ∑ ℓ ∈ Finset.univ.erase ℓ₀, term ℓ :=
    (Finset.add_sum_erase Finset.univ term (Finset.mem_univ ℓ₀)).symm
  have hlead_exp : c - (ℓ₀.val : ℝ) - ((q + 2 : ℕ) : ℝ) = fc - 1 := by
    have hcast : (ℓ₀.val : ℝ) + ((q + 2 : ℕ) : ℝ) = (⌊c⌋₊ : ℝ) + 1 := by exact_mod_cast hq_add
    linarith
  have hlead_lo : 2 * lam ≤ |term ℓ₀| := by
    dsimp [term]
    rw [hlead_exp, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    have ht_rpow : (2 * (N : ℝ)) ^ (fc - 1) ≤ t ^ (fc - 1) :=
      Real.rpow_le_rpow_of_nonpos ht_pos ht.2 (by linarith)
    rw [show 2 * lam = |a ℓ₀| * |∏ j ∈ Finset.range (q + 2), (c - (ℓ₀.val : ℝ) - (j : ℝ))| *
      (2 * (N : ℝ)) ^ (fc - 1) by dsimp [lam]; ring]
    exact mul_le_mul_of_nonneg_left ht_rpow (by positivity)
  have hlead_hi : |term ℓ₀| ≤ (2 : ℝ) ^ (2 - fc) * lam := by
    dsimp [term]
    rw [hlead_exp, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    have ht_rpow : t ^ (fc - 1) ≤ (N : ℝ) ^ (fc - 1) :=
      Real.rpow_le_rpow_of_nonpos hN_pos ht.1 (by linarith)
    have hN_eq : (N : ℝ) ^ (fc - 1) = (2 : ℝ) ^ (1 - fc) * (2 * (N : ℝ)) ^ (fc - 1) := by
      rw [Real.mul_rpow zero_le_two hN_pos.le, ← mul_assoc, ← Real.rpow_add two_pos,
        show (1 - fc) + (fc - 1) = 0 by ring, Real.rpow_zero, one_mul]
    have h2_eq : (2 : ℝ) ^ (2 - fc) * lam = |a ℓ₀| *
        |∏ j ∈ Finset.range (q + 2), (c - (ℓ₀.val : ℝ) - (j : ℝ))| *
        ((2 : ℝ) ^ (1 - fc) * (2 * (N : ℝ)) ^ (fc - 1)) := by
      dsimp [lam]
      have h2p : (2 : ℝ) ^ (2 - fc) * (1 / 2) = (2 : ℝ) ^ (1 - fc) := by
        rw [show (2 - fc : ℝ) = 1 + (1 - fc) by ring, Real.rpow_add two_pos, Real.rpow_one]; ring
      linear_combination |a ℓ₀| *
        |∏ j ∈ Finset.range (q + 2), (c - (ℓ₀.val : ℝ) - (j : ℝ))| *
        (2 * (N : ℝ)) ^ (fc - 1) * h2p
    rw [h2_eq, ← hN_eq]
    exact mul_le_mul_of_nonneg_left ht_rpow (by positivity)
  have htail_le : |∑ ℓ ∈ Finset.univ.erase ℓ₀, term ℓ| ≤ lam := by
    have hterm_le : ∀ ℓ ∈ Finset.univ.erase ℓ₀,
        |term ℓ| ≤ D_max * (N : ℝ) ^ (δ / 2 + fc - 2) := fun ℓ hℓ ↦ by
      have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
      rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hne) with hlt | hgt
      · rw [show term ℓ = 0 by simp [term, hzero ℓ hlt], abs_zero]; positivity
      · have hexp_le : c - (ℓ.val : ℝ) - ((q + 2 : ℕ) : ℝ) ≤ fc - 2 := by
          have h1 : (ℓ₀.val : ℝ) + 1 ≤ (ℓ.val : ℝ) := by exact_mod_cast hgt
          have h2 : (ℓ₀.val : ℝ) + ((q + 2 : ℕ) : ℝ) = (⌊c⌋₊ : ℝ) + 1 := by exact_mod_cast hq_add
          linarith
        have ha_ℓ : |a ℓ| ≤ (N : ℝ) ^ (δ / 2) :=
          (ha_bd ℓ).elim (fun h0 ↦ by rw [h0, abs_zero]; positivity) And.right
        have hd_ℓ : |∏ j ∈ Finset.range (q + 2), (c - (ℓ.val : ℝ) - (j : ℝ))| ≤ D_max :=
          (dCoeff_abs_bounds hc ℓ hq_le).2
        have ht_rpow : t ^ (c - (ℓ.val : ℝ) - ((q + 2 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (fc - 2) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hexp_le).trans
            (Real.rpow_le_rpow_of_nonpos hN_pos ht.1 (by linarith))
        dsimp [term]
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        calc |a ℓ| * |∏ j ∈ Finset.range (q + 2), (c - (ℓ.val : ℝ) - (j : ℝ))| *
              t ^ (c - (ℓ.val : ℝ) - ((q + 2 : ℕ) : ℝ))
            ≤ (N : ℝ) ^ (δ / 2) * D_max * (N : ℝ) ^ (fc - 2) := by gcongr
          _ = D_max * (N : ℝ) ^ (δ / 2 + fc - 2) := by
              rw [show δ / 2 + fc - 2 = (δ / 2) + (fc - 2) by ring, Real.rpow_add hN_pos]; ring
    have hcard_le : ((Finset.univ.erase ℓ₀ : Finset (Fin (⌊c⌋₊ + 1))).card : ℝ) ≤
        (⌊c⌋₊ : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.erase ℓ₀)).trans_eq (Fintype.card_fin _)
    have hpow_le : (N : ℝ) ^ (δ - 1) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc |∑ ℓ ∈ Finset.univ.erase ℓ₀, term ℓ|
        ≤ ∑ ℓ ∈ Finset.univ.erase ℓ₀, |term ℓ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ ∈ Finset.univ.erase ℓ₀, D_max * (N : ℝ) ^ (δ / 2 + fc - 2) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.univ.erase ℓ₀ : Finset (Fin (⌊c⌋₊ + 1))).card : ℝ) * D_max *
            (N : ℝ) ^ (δ / 2 + fc - 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((⌊c⌋₊ : ℝ) + 1) * D_max * (N : ℝ) ^ (δ / 2 + fc - 2) := by gcongr
      _ = c_lo * (N : ℝ) ^ (-δ / 2 + fc - 1) *
            ((((⌊c⌋₊ : ℝ) + 1) * D_max / c_lo) * (N : ℝ) ^ (δ - 1)) := by
          rw [show (N : ℝ) ^ (δ / 2 + fc - 2) =
              (N : ℝ) ^ (-δ / 2 + fc - 1) * (N : ℝ) ^ (δ - 1) by
            rw [← Real.rpow_add hN_pos]; congr 1; ring]
          field_simp [hc_lo_pos.ne']
      _ ≤ c_lo * (N : ℝ) ^ (-δ / 2 + fc - 1) *
            ((((⌊c⌋₊ : ℝ) + 1) * D_max / c_lo) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ ≤ c_lo * (N : ℝ) ^ (-δ / 2 + fc - 1) * 1 := by gcongr
      _ = c_lo * (N : ℝ) ^ (-δ / 2 + fc - 1) := mul_one _
      _ ≤ lam := hlam_lo
  change lam ≤ |∑ ℓ : Fin (⌊c⌋₊ + 1), term ℓ| ∧
    |∑ ℓ : Fin (⌊c⌋₊ + 1), term ℓ| ≤ ((2 : ℝ) ^ (2 - fc) + 1) * lam
  rw [hsplit]
  constructor
  · have htri := abs_sub_abs_le_abs_sub (term ℓ₀) (-(∑ ℓ ∈ Finset.univ.erase ℓ₀, term ℓ))
    rw [sub_neg_eq_add, abs_neg] at htri; linarith
  · calc |term ℓ₀ + ∑ ℓ ∈ Finset.univ.erase ℓ₀, term ℓ|
        ≤ |term ℓ₀| + |∑ ℓ ∈ Finset.univ.erase ℓ₀, term ℓ| := abs_add_le _ _
      _ ≤ (2 : ℝ) ^ (2 - fc) * lam + lam := add_le_add hlead_hi htail_le
      _ = ((2 : ℝ) ^ (2 - fc) + 1) * lam := by ring

private lemma trigSum_rpow_tuple_case2 {c : ℝ} (hc : 1 < c) (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    ∃ A₂ B₂ : ℝ, 0 < B₂ ∧ ∀ (N : ℕ), A₂ < (N : ℝ) →
      ∀ (ℓ₀ : Fin (⌊c⌋₊ + 1)), ℓ₀.val < ⌊c⌋₊ →
      ∀ (a : Fin (⌊c⌋₊ + 1) → ℝ), a ℓ₀ ≠ 0 →
        (∀ ℓ : Fin (⌊c⌋₊ + 1), ℓ.val < ℓ₀.val → a ℓ = 0) →
        (∀ ℓ : Fin (⌊c⌋₊ + 1), a ℓ = 0 ∨
          ((N : ℝ) ^ (-Real.distInt c / 2) ≤ |a ℓ| ∧
            |a ℓ| ≤ (N : ℝ) ^ (Real.distInt c / 2))) →
        ‖∑ n ∈ Finset.Ioc N (2 * N),
            CircleMethod.stdExp
              (∑ ℓ : Fin (⌊c⌋₊ + 1), a ℓ * (n : ℝ) ^ (c - (ℓ.val : ℝ)))‖ ≤
          B₂ * (N : ℝ) ^ (1 - trigSavingExp c) := by
  obtain ⟨C, hC_pos, hvdC⟩ := exists_const_vanDerCorput_dyadic
  obtain ⟨_, hfr_eq, hfr_pos, hfr_lt1, hdist_pos, hdist_half, hdist_fr, hdist_1fr⟩ :=
    fract_and_distInt_facts hc hc_nat
  obtain ⟨_, hθ_lt_16⟩ := trigSavingExp_lt_div_eight hc hc_nat
  set m₀ : ℕ := ⌊c⌋₊; set δ : ℝ := Real.distInt c
  set fc : ℝ := Int.fract c; set θ : ℝ := trigSavingExp c
  let D_max : ℝ := (3 * c + 1) ^ (m₀ + 1); let D_min : ℝ := δ ^ (m₀ + 1)
  have hD_min_pos : 0 < D_min := pow_pos hdist_pos _
  let c_lo : ℝ := (1 / 2) * D_min * (2 : ℝ) ^ (fc - 1)
  let c_hi : ℝ := (1 / 2) * D_max * (2 : ℝ) ^ (fc - 1)
  have hc_lo_pos : 0 < c_lo := by positivity
  let α : ℝ := (2 : ℝ) ^ (2 - fc) + 1
  have hα_ge1 : 1 ≤ α := by
    have : (0 : ℝ) < (2 : ℝ) ^ (2 - fc) := Real.rpow_pos_of_pos two_pos _; linarith
  let M₁ : ℝ := max 1 (α ^ 2 * c_hi); let M₃ : ℝ := max 1 c_lo⁻¹
  let tailConst : ℝ := ((m₀ : ℝ) + 1) * D_max / c_lo
  let A₂ : ℝ := max 3 (tailConst ^ 2); let B₂ : ℝ := C * (M₁ + α + M₃)
  have hB₂_pos : 0 < B₂ := by dsimp [B₂, M₁, M₃, α]; positivity
  refine ⟨A₂, B₂, hB₂_pos, fun N hNA ℓ₀ hℓ₀ a ha_ne hzero ha_bd ↦ ?_⟩
  have hN3 : (3 : ℝ) < (N : ℝ) := (le_max_left 3 _).trans_lt hNA
  have hN1 : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have htail_ratio : tailConst * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have hsq : tailConst ^ 2 < (N : ℝ) := (le_max_right 3 _).trans_lt hNA
    have hsqrt_le : tailConst ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hr := Real.rpow_le_rpow (sq_nonneg tailConst) hsq.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast tailConst 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hr
    rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hN_pos _)).mpr hsqrt_le
  set q : ℕ := m₀ - ℓ₀.val - 1
  have hq_add : ℓ₀.val + (q + 2) = m₀ + 1 := by omega
  have hq_le : q + 2 ≤ m₀ + 1 := by omega
  have hq_real : (q : ℝ) ≤ c - 1 := by
    have h1 : (q : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ m₀)
    linarith [Nat.floor_le (zero_le_one.trans hc.le)]
  set Q : ℝ := (2 : ℝ) ^ q
  have hQ_ge1 : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hQ_pos : 0 < Q := by linarith
  have hQ_le : Q ≤ (2 : ℝ) ^ (c - 1) := by
    rw [show Q = (2 : ℝ) ^ (q : ℝ) from (Real.rpow_natCast 2 q).symm]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hq_real
  have ha_bd₀ : (N : ℝ) ^ (-δ / 2) ≤ |a ℓ₀| ∧ |a ℓ₀| ≤ (N : ℝ) ^ (δ / 2) :=
    (ha_bd ℓ₀).resolve_left ha_ne
  set d₀ : ℝ := ∏ j ∈ Finset.range (q + 2), (c - (ℓ₀.val : ℝ) - (j : ℝ))
  have ⟨hd₀_lo, hd₀_hi⟩ := dCoeff_abs_bounds hc ℓ₀ hq_le
  set lam : ℝ := (1 / 2) * |a ℓ₀| * |d₀| * (2 * (N : ℝ)) ^ (fc - 1)
  have hlam_pos : 0 < lam :=
    mul_pos (mul_pos (mul_pos (by norm_num) (abs_pos.mpr ha_ne)) (lt_of_lt_of_le hD_min_pos hd₀_lo))
      (Real.rpow_pos_of_pos (by positivity) _)
  have h2N : (2 * (N : ℝ)) ^ (fc - 1) = (2 : ℝ) ^ (fc - 1) * (N : ℝ) ^ (fc - 1) :=
    Real.mul_rpow zero_le_two hN_pos.le
  have hlam_lo : c_lo * (N : ℝ) ^ (-δ / 2 + fc - 1) ≤ lam := by
    calc c_lo * (N : ℝ) ^ (-δ / 2 + fc - 1)
        = (1 / 2) * (N : ℝ) ^ (-δ / 2) * D_min * (2 * (N : ℝ)) ^ (fc - 1) := by
          rw [h2N, show -δ / 2 + fc - 1 = (-δ / 2) + (fc - 1) by ring, Real.rpow_add hN_pos]
          dsimp [c_lo]; ring
      _ ≤ (1 / 2) * |a ℓ₀| * |d₀| * (2 * (N : ℝ)) ^ (fc - 1) := by gcongr; exact ha_bd₀.1
  have hlam_hi : lam ≤ c_hi * (N : ℝ) ^ (δ / 2 + fc - 1) := by
    calc lam ≤ (1 / 2) * (N : ℝ) ^ (δ / 2) * D_max * (2 * (N : ℝ)) ^ (fc - 1) := by
          dsimp [lam]; gcongr; exact ha_bd₀.2
      _ = c_hi * (N : ℝ) ^ (δ / 2 + fc - 1) := by
          rw [h2N, show δ / 2 + fc - 1 = (δ / 2) + (fc - 1) by ring, Real.rpow_add hN_pos]
          dsimp [c_hi]; ring
  let f : ℝ → ℝ := fun t ↦ ∑ ℓ : Fin (m₀ + 1), a ℓ * t ^ (c - (ℓ.val : ℝ))
  have hraw := hvdC q N f lam α hlam_pos hα_ge1 (contDiffOn_rpow_tuple c a hN1 _)
    fun _ ht ↦ trigSum_rpow_tuple_deriv_bounds hc hN1 hq_add hzero ha_bd hfr_eq hfr_lt1
      hdist_half hc_lo_pos hlam_lo htail_ratio ht
  change ‖∑ n ∈ Finset.Ioc N (2 * N), CircleMethod.stdExp (f (n : ℝ))‖ ≤
      C * ((N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * Q - 2)) +
        (N : ℝ) ^ (1 - 1 / (2 * Q)) * α ^ (1 / (2 * Q)) +
        (N : ℝ) ^ (((Q - 1) / Q) ^ 2) * lam ^ (-1 / (2 * Q))) at hraw
  have h4Q2_pos : 0 < 4 * Q - 2 := by linarith
  have h2Q_pos : 0 < 2 * Q := by positivity
  have h4Q2_le1 : 1 / (4 * Q - 2) ≤ 1 := (div_le_one h4Q2_pos).mpr (by linarith)
  have h2Q_le1 : 1 / (2 * Q) ≤ 1 := (div_le_one h2Q_pos).mpr (by linarith)
  have hθ_le_inv2Q : θ ≤ 1 / (2 * Q) := trigSum_theta_le_inv_two_mul hQ_pos hQ_le hdist_half
  have hT1 : (N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * Q - 2)) ≤ M₁ * (N : ℝ) ^ (1 - θ) := by
    calc (N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * Q - 2))
        ≤ (N : ℝ) ^ (1 : ℝ) * ((α ^ 2 * c_hi) * (N : ℝ) ^ (δ / 2 + fc - 1)) ^
            (1 / (4 * Q - 2)) := by
          rw [Real.rpow_one, mul_assoc (α ^ 2) c_hi]; gcongr
      _ ≤ M₁ * (N : ℝ) ^ (1 - θ) :=
          rpow_mul_const_rpow_le hN_ge1 (by positivity) (by positivity) h4Q2_le1
            (by rw [mul_one_div]; exact trigSum_exp_T1 hQ_ge1 hQ_le hdist_pos hdist_1fr)
  have hT2 : (N : ℝ) ^ (1 - 1 / (2 * Q)) * α ^ (1 / (2 * Q)) ≤ α * (N : ℝ) ^ (1 - θ) := by
    have hα_bd : α ^ (1 / (2 * Q)) ≤ α := by
      simpa [max_eq_right hα_ge1] using
        rpow_le_max_one (x := α) (r := 1 / (2 * Q)) (by linarith) (by positivity) h2Q_le1
    rw [mul_comm α _]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) hα_bd
      (by positivity) (by positivity)
  have hT3 : (N : ℝ) ^ (((Q - 1) / Q) ^ 2) * lam ^ (-1 / (2 * Q)) ≤
      M₃ * (N : ℝ) ^ (1 - θ) := by
    have hlam_inv : lam⁻¹ ≤ c_lo⁻¹ * (N : ℝ) ^ (δ / 2 + 1 - fc) :=
      (inv_anti₀ (mul_pos hc_lo_pos (Real.rpow_pos_of_pos hN_pos _)) hlam_lo).trans_eq
        (by rw [mul_inv, ← Real.rpow_neg hN_pos.le]; ring_nf)
    calc (N : ℝ) ^ (((Q - 1) / Q) ^ 2) * lam ^ (-1 / (2 * Q))
        = (N : ℝ) ^ (((Q - 1) / Q) ^ 2) * (lam⁻¹) ^ (1 / (2 * Q)) := by
          rw [show -1 / (2 * Q) = -(1 / (2 * Q)) by ring, Real.rpow_neg hlam_pos.le,
            Real.inv_rpow hlam_pos.le]
      _ ≤ (N : ℝ) ^ (((Q - 1) / Q) ^ 2) *
            (c_lo⁻¹ * (N : ℝ) ^ (δ / 2 + 1 - fc)) ^ (1 / (2 * Q)) := by gcongr
      _ ≤ M₃ * (N : ℝ) ^ (1 - θ) :=
          rpow_mul_const_rpow_le hN_ge1 (by positivity) (by positivity) h2Q_le1
            (by rw [mul_one_div]
                exact trigSum_exp_T3 hθ_lt_16 hθ_le_inv2Q hdist_fr hfr_pos)
  calc ‖∑ n ∈ Finset.Ioc N (2 * N),
          CircleMethod.stdExp (∑ ℓ : Fin (m₀ + 1), a ℓ * (n : ℝ) ^ (c - (ℓ.val : ℝ)))‖
      = ‖∑ n ∈ Finset.Ioc N (2 * N), CircleMethod.stdExp (f (n : ℝ))‖ := rfl
    _ ≤ C * (M₁ * (N : ℝ) ^ (1 - θ) + α * (N : ℝ) ^ (1 - θ) + M₃ * (N : ℝ) ^ (1 - θ)) :=
        hraw.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT1 hT2) hT3) hC_pos.le)
    _ = B₂ * (N : ℝ) ^ (1 - θ) := by dsimp [B₂]; ring

/-- **Uniform exponential sum bound for tuples of real powers**: for every non-integer real
$c > 1$, there exist constants $A$ and $B > 0$ depending only on $c$ such that for every $N > A$
and every nonzero $(\lfloor c \rfloor + 1)$-tuple $(a_0, \dots, a_{\lfloor c \rfloor})$ satisfying
either $a_\ell = 0$ or $N^{-\|c\|/2} \le |a_\ell| \le N^{\|c\|/2}$ for each $\ell$,
$$\left|\sum_{n = N + 1}^{2N} \mathrm{e}\!\left(\sum_{\ell = 0}^{\lfloor c \rfloor}
  a_\ell n^{c - \ell}\right)\right| \le B N^{1 - \theta(c)},$$
where $\theta(c) = 2^{-(c+2)} \|c\|$. -/
theorem exists_trigSum_rpow_tuple_le {c : ℝ} (hc : 1 < c) (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    ∃ A B : ℝ, 0 < B ∧ ∀ (N : ℕ), A < (N : ℝ) →
      ∀ (a : Fin (⌊c⌋₊ + 1) → ℝ), a ≠ 0 →
        (∀ ℓ : Fin (⌊c⌋₊ + 1), a ℓ = 0 ∨
          ((N : ℝ) ^ (-Real.distInt c / 2) ≤ |a ℓ| ∧
            |a ℓ| ≤ (N : ℝ) ^ (Real.distInt c / 2))) →
        ‖∑ n ∈ Finset.Ioc N (2 * N),
            CircleMethod.stdExp
              (∑ ℓ : Fin (⌊c⌋₊ + 1), a ℓ * (n : ℝ) ^ (c - (ℓ.val : ℝ)))‖ ≤
          B * (N : ℝ) ^ (1 - trigSavingExp c) := by
  classical
  obtain ⟨A₁, B₁, hB₁_pos, hcase1⟩ := trigSum_rpow_tuple_case1 hc hc_nat
  obtain ⟨A₂, B₂, hB₂_pos, hcase2⟩ := trigSum_rpow_tuple_case2 hc hc_nat
  refine ⟨max A₁ A₂, max B₁ B₂, lt_of_lt_of_le hB₁_pos (le_max_left B₁ B₂),
    fun N hN a ha_ne ha_bd ↦ ?_⟩
  let S : Finset (Fin (⌊c⌋₊ + 1)) := Finset.univ.filter fun ℓ ↦ a ℓ ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp ha_ne
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ⟩⟩
  let ℓ₀ : Fin (⌊c⌋₊ + 1) := S.min' hS_ne
  have ha_ℓ₀ : a ℓ₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hzero : ∀ ℓ : Fin (⌊c⌋₊ + 1), ℓ.val < ℓ₀.val → a ℓ = 0 := fun ℓ hlt ↦ by_contra fun hne ↦
    Nat.not_lt.mpr (Fin.le_def.mp
      (Finset.min'_le S ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hne⟩))) hlt
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ℓ₀.isLt) with hlt | heq
  · exact (hcase2 N ((le_max_right A₁ A₂).trans_lt hN) ℓ₀ hlt a ha_ℓ₀ hzero ha_bd).trans
      (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  · have hzero' : ∀ ℓ : Fin (⌊c⌋₊ + 1), ℓ.val < ⌊c⌋₊ → a ℓ = 0 := fun ℓ h ↦
      hzero ℓ (by rw [heq]; exact h)
    have ha_end : a ⟨⌊c⌋₊, Nat.lt_succ_self _⟩ ≠ 0 := by
      have hfin_eq : ℓ₀ = ⟨⌊c⌋₊, Nat.lt_succ_self _⟩ := Fin.ext heq
      rwa [← hfin_eq]
    exact (hcase1 N ((le_max_left A₁ A₂).trans_lt hN) a hzero' ha_end ha_bd).trans
      (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) (Real.rpow_nonneg (Nat.cast_nonneg N) _))

end TrigSumRpowTuple

end Papers.arxiv_2104_11701
