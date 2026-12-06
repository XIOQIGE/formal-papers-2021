module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2103_13619.MechanicalWords
public import Papers.arxiv_2103_13619.TotientFareyCounting

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Balanced Word Counting, Yasutomi's Geometric Dissection, and Example 5

This module formalizes the exact counting of balanced binary words with prescribed slope and
intercept, Yasutomi's geometric dissection and intersection sets $P(m) = Q(m)$, the exact
box-counting formula, the classical total count of balanced words of length $n$, the worked
numerical example, and boundary-convention counterexamples.

## Main declarations

- `Papers.arxiv_2103_13619.balancedWordsInRegion`, `Papers.arxiv_2103_13619.balancedBoxCount`,
  `Papers.arxiv_2103_13619.coprimeFracSumStrict`,
  `Papers.arxiv_2103_13619.balancedWordsInRegionShift`,
  `Papers.arxiv_2103_13619.coprimeFracSum_rat`,
  `Papers.arxiv_2103_13619.coprimeFracSumStrict_rat`
- `Papers.arxiv_2103_13619.yasutomiP`, `Papers.arxiv_2103_13619.yasutomiQ`,
  `Papers.arxiv_2103_13619.yasutomiP_eq_yasutomiQ`,
  `Papers.arxiv_2103_13619.yasutomiPStrict`, `Papers.arxiv_2103_13619.yasutomiQStrict`,
  `Papers.arxiv_2103_13619.yasutomiPStrict_eq_yasutomiQStrict`,
  `Papers.arxiv_2103_13619.ncard_yasutomiQ`, `Papers.arxiv_2103_13619.ncard_yasutomiQStrict`
- `Papers.arxiv_2103_13619.lowerMechWord_eq_iff_cell`,
  `Papers.arxiv_2103_13619.balancedBoxCount_step`,
  `Papers.arxiv_2103_13619.balancedBoxCount_succ`,
  `Papers.arxiv_2103_13619.balancedBoxCount_eq_one_add_sum_strict`,
  `Papers.arxiv_2103_13619.balancedBoxCount_eq_one_add_sum_of_not_farey`,
  `Papers.arxiv_2103_13619.balancedBoxCount_one_eq_one_add_sum`,
  `Papers.arxiv_2103_13619.balancedBoxCount_eq_one_add_sum_of_irrational`,
  `Papers.arxiv_2103_13619.balancedBoxCount_one_one`,
  `Papers.arxiv_2103_13619.card_balancedWords`,
  `Papers.arxiv_2103_13619.abs_balancedBoxCount_sub_one_add_sum_le`
- `Papers.arxiv_2103_13619.coprimeFracSum_example`,
  `Papers.arxiv_2103_13619.balancedBoxCount_example`,
  `Papers.arxiv_2103_13619.balancedBoxCount_two_half_half_ne`,
  `Papers.arxiv_2103_13619.balancedBoxCount_one_zero_half_ne`,
  `Papers.arxiv_2103_13619.balancedBoxCount_shifted_example_ne`,
  `Papers.arxiv_2103_13619.yasutomiP_strict_c_omits_half`

## Source correspondence

- `BalancedWords4.tex`, Section 1 (lines 66–98) and Section 2
  (lines 190–304):
  - Total balanced word count Eq. (1) (`BalancedWords4.tex:66-71`):
    `Papers.arxiv_2103_13619.balancedBoxCount_one_one`,
    `Papers.arxiv_2103_13619.card_balancedWords`.
  - Box count $B(n, t, u)$ and Theorem 1 (`BalancedWords4.tex:76-98`):
    `Papers.arxiv_2103_13619.balancedWordsInRegion`,
    `Papers.arxiv_2103_13619.balancedBoxCount`,
    `Papers.arxiv_2103_13619.coprimeFracSumStrict`,
    `Papers.arxiv_2103_13619.balancedBoxCount_eq_one_add_sum_strict`,
    `Papers.arxiv_2103_13619.balancedBoxCount_eq_one_add_sum_of_not_farey`,
    `Papers.arxiv_2103_13619.abs_balancedBoxCount_sub_one_add_sum_le`.
  - Yasutomi geometric dissection and $P(m) = Q(m)$ (Section 2, `BalancedWords4.tex:190-270`,
    including Eq. (4) at `BalancedWords4.tex:197-200`):
    `Papers.arxiv_2103_13619.yasutomiP`, `Papers.arxiv_2103_13619.yasutomiQ`,
    `Papers.arxiv_2103_13619.yasutomiP_eq_yasutomiQ`,
    `Papers.arxiv_2103_13619.lowerMechWord_eq_iff_cell`,
    `Papers.arxiv_2103_13619.balancedBoxCount_step`.
  - Worked Example 5 (`BalancedWords4.tex:290-303`):
    `Papers.arxiv_2103_13619.coprimeFracSum_example`,
    `Papers.arxiv_2103_13619.balancedBoxCount_example`.

## Formalization Notes

1. **Boundary inequality in Theorem 1 (`BalancedWords4.tex:81-95`)**:
   When $t \in [0, 1]$ equals a Farey fraction $i / j$ with $0 \le i < j \le n$, $\gcd(i, j) = 1$,
   and $\langle m i / j \rangle < u$, the non-strict condition $i / j \le t$ in $A(m, t, u)$
   overcounts boundary points on the upper edge $y = t$ that do not split cells inside
   $[0, u) \times [0, t]$. The exact universal identity uses the strict condition $i / j < t$
   (`Papers.arxiv_2103_13619.balancedBoxCount_eq_one_add_sum_strict`), while the non-strict sum
   holds with equality off Farey fractions of denominator $\le n$
   (`Papers.arxiv_2103_13619.balancedBoxCount_eq_one_add_sum_of_not_farey`) and within error at
   most $n$ unconditionally (`Papers.arxiv_2103_13619.abs_balancedBoxCount_sub_one_add_sum_le`).
   Counterexamples: `Papers.arxiv_2103_13619.balancedBoxCount_two_half_half_ne`
   ($B(2, 1/2, 1/2) = 3 \ne 4$) and `Papers.arxiv_2103_13619.balancedBoxCount_one_zero_half_ne`
   ($B(1, 0, 1/2) = 1 \ne 2$).
2. **Coordinate and 1-indexing typo in Section 2 (line 195)**:
   Line 195 writes $\psi : (\rho, \alpha) \mapsto (s_n(1 - \alpha, \rho))_{n=1}^m$ instead of the
   0-indexed coding $(s_n(\alpha, \rho))_{n=0}^{m-1}$ matching the rotation coding on line 219 and
   Example 5. Evaluating the literal formula of line 195 on $[0, 0.59) \times [0.3, 1]$ at $m = 4$
   yields $13$ words instead of $B(4, 0.7, 0.59) = 12$
   (`Papers.arxiv_2103_13619.balancedBoxCount_shifted_example_ne`).
3. **Strict inequality $0 \le c < \ell$ in the definition of $P(m)$ (Section 2, line 254)**:
   Requiring $0 \le c < \ell$ excludes $y$-axis intersections ($\ell = 0, c = 0$) needed for
   fractions of denominator $m$ in $Q(m)$
   (`Papers.arxiv_2103_13619.yasutomiP_strict_c_omits_half`). Relaxing to $0 \le c \le \ell$
   restores $P(m) = Q(m)$ (`Papers.arxiv_2103_13619.yasutomiP_eq_yasutomiQ`).
-/

public section

open List Finset Set Real

namespace Papers.arxiv_2103_13619

/-! ### Section 1: Region Counting, Box Counting, and Strict Coprime Fraction Sums -/

section RegionAndBoxCounting

private lemma box_subset_unitSquare {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    Set.Ico (0 : ℝ) u ×ˢ Set.Icc (1 - t) 1 ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨x, α⟩ ⟨⟨hx0, hxu⟩, ⟨hα0, hα1⟩⟩
  exact ⟨⟨hx0, hxu.trans_le hu.2⟩, ⟨by linarith [ht.2], hα1⟩⟩

/-- The finite set of balanced binary words of length `n` realized as `lowerMechWord n p.2 p.1`
for some parameter pair `p = (ρ, α) ∈ W` (intercept `ρ = p.1`, slope `α = p.2`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def balancedWordsInRegion (n : ℕ) (W : Set (ℝ × ℝ)) : Finset (List Bool) :=
  have := Classical.propDecidable
  (balancedWords n).filter fun w ↦ ∃ p ∈ W, lowerMechWord n p.2 p.1 = w

/-- Definitional unfolding of `Papers.arxiv_2103_13619.balancedWordsInRegion`. -/
theorem balancedWordsInRegion_def (n : ℕ) (W : Set (ℝ × ℝ)) :
    balancedWordsInRegion n W =
      have := Classical.propDecidable
      (balancedWords n).filter fun w ↦ ∃ p ∈ W, lowerMechWord n p.2 p.1 = w := rfl

/-- Membership characterization for `Papers.arxiv_2103_13619.balancedWordsInRegion`. -/
@[simp, grind =]
theorem mem_balancedWordsInRegion {n : ℕ} {W : Set (ℝ × ℝ)} {w : List Bool} :
    w ∈ balancedWordsInRegion n W ↔
      w ∈ balancedWords n ∧ ∃ p ∈ W, lowerMechWord n p.2 p.1 = w := by
  classical
  rw [balancedWordsInRegion_def, Finset.mem_filter]

/-- For a region `W ⊆ [0, 1) × [0, 1]`, membership in `balancedWordsInRegion n W` is equivalent
to realization as `lowerMechWord n p.2 p.1` for some `p ∈ W`. -/
theorem mem_balancedWordsInRegion_of_subset {n : ℕ} {W : Set (ℝ × ℝ)}
    (hW : W ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) {w : List Bool} :
    w ∈ balancedWordsInRegion n W ↔ ∃ p ∈ W, lowerMechWord n p.2 p.1 = w := by
  rw [mem_balancedWordsInRegion]
  refine ⟨fun h ↦ h.2, fun ⟨p, hp, hpw⟩ ↦ ⟨?_, p, hp, hpw⟩⟩
  rw [mem_balancedWords_iff, ← hpw]
  exact ⟨length_lowerMechWord n p.2 p.1, isBalancedWord_lowerMechWord (hW hp).2 n p.1⟩

/-- Over the full parameter square `[0, 1) × [0, 1]`, `balancedWordsInRegion n` coincides with
`balancedWords n`. -/
theorem balancedWordsInRegion_unitSquare (n : ℕ) :
    balancedWordsInRegion n (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = balancedWords n := by
  ext w
  rw [mem_balancedWordsInRegion]
  refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, ?_⟩⟩
  rcases mem_balancedWords_iff.mp hw with ⟨hlen, hbal⟩
  obtain ⟨α, hα, ρ, hρ, hlow, _⟩ := (exists_mech_eq_of_isBalancedWord w).mp hbal
  exact ⟨(ρ, α), ⟨hρ, hα⟩, by simpa [hlen] using hlow.symm⟩

/-- For any nonempty region `W ⊆ [0, 1) × [0, 1]`, the only length-`0` word realized in `W` is the
empty word `[]`. -/
theorem balancedWordsInRegion_zero_of_nonempty {W : Set (ℝ × ℝ)}
    (hW : W ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (hne : W.Nonempty) :
    balancedWordsInRegion 0 W = {[]} := by
  ext w
  rw [mem_balancedWordsInRegion_of_subset hW, Finset.mem_singleton]
  constructor
  · rintro ⟨p, _, rfl⟩
    exact List.eq_nil_of_length_eq_zero (length_lowerMechWord 0 p.2 p.1)
  · rintro rfl
    rcases hne with ⟨p, hp⟩
    exact ⟨p, hp, List.eq_nil_of_length_eq_zero (length_lowerMechWord 0 p.2 p.1)⟩

/-- The box-counting function $B(n, t, u)$: cardinality of balanced binary words of length `n`
whose intercept lies in `[0, u)` and whose slope lies in `[1 - t, 1]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def balancedBoxCount (n : ℕ) (t u : ℝ) : ℕ :=
  (balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Icc (1 - t) 1)).card

/-- Definitional unfolding of `Papers.arxiv_2103_13619.balancedBoxCount`. -/
theorem balancedBoxCount_def (n : ℕ) (t u : ℝ) :
    balancedBoxCount n t u =
      (balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Icc (1 - t) 1)).card := rfl

/-- At `n = 0`, `balancedBoxCount 0 t u = 1` for all `t ∈ [0, 1]` and `u ∈ (0, 1]`. -/
theorem balancedBoxCount_zero {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) : balancedBoxCount 0 t u = 1 := by
  have hne : (Set.Ico (0 : ℝ) u ×ˢ Set.Icc (1 - t) 1).Nonempty :=
    ⟨(0, 1), ⟨⟨le_rfl, hu.1⟩, ⟨by linarith [ht.1], le_rfl⟩⟩⟩
  rw [balancedBoxCount_def,
    balancedWordsInRegion_zero_of_nonempty (box_subset_unitSquare ht hu) hne, Finset.card_singleton]

/-- At `t = 1` and `u = 1`, `balancedBoxCount n 1 1` equals `(balancedWords n).card`. -/
theorem balancedBoxCount_one_one_eq_card_balancedWords (n : ℕ) :
    balancedBoxCount n 1 1 = (balancedWords n).card := by
  rw [balancedBoxCount_def, sub_self, balancedWordsInRegion_unitSquare]

/-- Strict-inequality coprime fraction sum over `0 ≤ i < j ≤ m` with `Nat.Coprime i j`,
`i / j < t`, and `Int.fract (m * i / j) < u`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coprimeFracSumStrict (m : ℕ) (t u : ℝ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 m,
    ((Finset.range j).filter fun i ↦
      Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) < t ∧ Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card

/-- Definitional unfolding of `Papers.arxiv_2103_13619.coprimeFracSumStrict`. -/
theorem coprimeFracSumStrict_def (m : ℕ) (t u : ℝ) :
    coprimeFracSumStrict m t u =
      ∑ j ∈ Finset.Icc 1 m,
        ((Finset.range j).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) < t ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := rfl

/-- At `m = 0`, `Papers.arxiv_2103_13619.coprimeFracSumStrict 0 t u = 0`. -/
@[simp, grind =]
theorem coprimeFracSumStrict_zero (t u : ℝ) : coprimeFracSumStrict 0 t u = 0 := by
  simp [coprimeFracSumStrict_def]

/-- `coprimeFracSumStrict m t u` is bounded above by `coprimeFracSum m t u`. -/
theorem coprimeFracSumStrict_le_coprimeFracSum (m : ℕ) (t u : ℝ) :
    coprimeFracSumStrict m t u ≤ coprimeFracSum m t u := by
  rw [coprimeFracSumStrict_def, coprimeFracSum_def]
  refine Finset.sum_le_sum fun j _ ↦ Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1, hi.2.2.1.le, hi.2.2.2⟩

private lemma card_fareyHalfOpenFinset_filter_pred (m : ℕ) (P : ℝ → Prop) [DecidablePred P] :
    ((Rat.fareyHalfOpenFinset m).filter fun q : ℚ ↦ P (q : ℝ)).card =
      ∑ j ∈ Finset.Icc 1 m,
        ((Finset.range j).filter fun i ↦ Nat.Coprime i j ∧ P ((i : ℝ) / (j : ℝ))).card := by
  have hd : ∀ (j i : ℕ), 1 ≤ j → Nat.Coprime i j → ((i : ℚ) / (j : ℚ)).den = j := by
    intro j i hj hcop
    have h : (((i : ℤ) / (j : ℤ) : ℚ).den : ℤ) = (j : ℤ) :=
      Rat.den_div_eq_of_coprime (by exact_mod_cast hj) (by simpa using hcop)
    exact Int.ofNat_inj.mp (by simpa using h)
  have hbij :
      (Rat.fareyHalfOpenFinset m).filter (fun q : ℚ ↦ P (q : ℝ)) =
        (Finset.Icc 1 m).biUnion fun j ↦
          ((Finset.range j).filter fun i ↦
            Nat.Coprime i j ∧ P ((i : ℝ) / (j : ℝ))).image fun i : ℕ ↦ (i : ℚ) / (j : ℚ) := by
    ext q
    simp only [Finset.mem_filter, Rat.mem_fareyHalfOpenFinset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hq0, hq1⟩, hden⟩, hP⟩
      have hZ : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq0)
      have hqeq : ((q.num.natAbs : ℕ) : ℚ) / (q.den : ℚ) = q := by
        rw [← Int.cast_natCast, hZ, Rat.num_div_den]
      have hlt : q.num < (q.den : ℤ) := by
        have hltQ : (q.num : ℚ) / (q.den : ℚ) < 1 := by rwa [Rat.num_div_den]
        exact_mod_cast (div_lt_one (by exact_mod_cast q.pos)).mp hltQ
      have hcastR : ((q.num.natAbs : ℝ) / (q.den : ℝ)) = (q : ℝ) := by
        calc ((q.num.natAbs : ℝ) / (q.den : ℝ))
            = (((q.num.natAbs : ℚ) / (q.den : ℚ) : ℚ) : ℝ) := by push_cast; rfl
          _ = (q : ℝ) := by rw [hqeq]
      exact ⟨q.den, ⟨q.pos, hden⟩, q.num.natAbs, ⟨by omega, q.reduced, hcastR.symm ▸ hP⟩, hqeq⟩
    · rintro ⟨j, ⟨hj1, hjm⟩, i, ⟨hij, hcop, hP⟩, rfl⟩
      have hjQ : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hj1
      exact ⟨⟨⟨by positivity, (div_lt_one hjQ).mpr (by exact_mod_cast hij)⟩,
        (hd j i hj1 hcop).symm ▸ hjm⟩, by simpa using hP⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.mem_Icc.mp hj).1
    refine Finset.card_image_of_injOn fun i₁ _ i₂ _ heq ↦ ?_
    exact_mod_cast (by simpa [div_mul_cancel₀ _ hj0] using congrArg (· * (j : ℚ)) heq :
      (i₁ : ℚ) = (i₂ : ℚ))
  · intro j₁ hj₁ j₂ hj₂ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases Finset.mem_image.mp hr₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨i₂, hi₂, heq⟩
    have hd₁ := hd j₁ i₁ (Finset.mem_Icc.mp hj₁).1 (Finset.mem_filter.mp hi₁).2.1
    have hd₂ := hd j₂ i₂ (Finset.mem_Icc.mp hj₂).1 (Finset.mem_filter.mp hi₂).2.1
    have hdeq : ((i₂ : ℚ) / (j₂ : ℚ)).den = ((i₁ : ℚ) / (j₁ : ℚ)).den := congrArg Rat.den heq
    exact hne (by omega)

/-- Exact Farey-finset representation of `Papers.arxiv_2103_13619.coprimeFracSum`. -/
theorem card_fareyHalfOpenFinset_filter_le_fract (m : ℕ) (t u : ℝ) :
    ((Rat.fareyHalfOpenFinset m).filter fun q : ℚ ↦
        (q : ℝ) ≤ t ∧ Int.fract ((m : ℝ) * (q : ℝ)) < u).card =
      coprimeFracSum m t u := by
  have := card_fareyHalfOpenFinset_filter_pred m fun x ↦ x ≤ t ∧ Int.fract ((m : ℝ) * x) < u
  simpa [coprimeFracSum_def, mul_div_assoc, and_assoc] using this

/-- Exact Farey-finset representation of `Papers.arxiv_2103_13619.coprimeFracSumStrict`. -/
theorem card_fareyHalfOpenFinset_filter_lt_fract (m : ℕ) (t u : ℝ) :
    ((Rat.fareyHalfOpenFinset m).filter fun q : ℚ ↦
        (q : ℝ) < t ∧ Int.fract ((m : ℝ) * (q : ℝ)) < u).card =
      coprimeFracSumStrict m t u := by
  have := card_fareyHalfOpenFinset_filter_pred m fun x ↦ x < t ∧ Int.fract ((m : ℝ) * x) < u
  simpa [coprimeFracSumStrict_def, mul_div_assoc, and_assoc] using this

/-- For every `m`, `t`, `u`, the non-strict sum `coprimeFracSum m t u` exceeds the strict sum
`coprimeFracSumStrict m t u` by at most `1` (the unique rational equal to `t`, if present). -/
theorem coprimeFracSum_le_coprimeFracSumStrict_add_one (m : ℕ) (t u : ℝ) :
    coprimeFracSum m t u ≤ coprimeFracSumStrict m t u + 1 := by
  rw [← card_fareyHalfOpenFinset_filter_le_fract, ← card_fareyHalfOpenFinset_filter_lt_fract]
  set S_le := (Rat.fareyHalfOpenFinset m).filter fun q : ℚ ↦
    (q : ℝ) ≤ t ∧ Int.fract ((m : ℝ) * (q : ℝ)) < u
  set S_lt := (Rat.fareyHalfOpenFinset m).filter fun q : ℚ ↦
    (q : ℝ) < t ∧ Int.fract ((m : ℝ) * (q : ℝ)) < u
  set S_eq := (Rat.fareyHalfOpenFinset m).filter fun q : ℚ ↦
    (q : ℝ) = t ∧ Int.fract ((m : ℝ) * (q : ℝ)) < u
  have hunion : S_le = S_lt ∪ S_eq := by
    ext q
    simp only [S_le, S_lt, S_eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hq, hle, hfr⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hq, hlt, hfr⟩
      · exact Or.inr ⟨hq, heq, hfr⟩
    · rintro (⟨hq, hlt, hfr⟩ | ⟨hq, heq, hfr⟩)
      · exact ⟨hq, hlt.le, hfr⟩
      · exact ⟨hq, heq.le, hfr⟩
  have hcard_eq : S_eq.card ≤ 1 := Finset.card_le_one.mpr fun q₁ h₁ q₂ h₂ ↦
    Rat.cast_injective ((Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm)
  calc S_le.card = (S_lt ∪ S_eq).card := by rw [hunion]
    _ ≤ S_lt.card + S_eq.card := Finset.card_union_le S_lt S_eq
    _ ≤ S_lt.card + 1 := Nat.add_le_add_left hcard_eq _

/-- Off Farey fractions of denominator `≤ m`, `coprimeFracSumStrict m t u = coprimeFracSum m t u`.
-/
theorem coprimeFracSumStrict_eq_coprimeFracSum {m : ℕ} {t u : ℝ}
    (hnot : ∀ j ∈ Finset.Icc 1 m, ∀ i < j, Nat.Coprime i j → (i : ℝ) / (j : ℝ) ≠ t) :
    coprimeFracSumStrict m t u = coprimeFracSum m t u := by
  rw [coprimeFracSumStrict_def, coprimeFracSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hij, hcop, hlt, hfr⟩ ↦ ⟨hij, hcop, hlt.le, hfr⟩,
    fun ⟨hij, hcop, hle, hfr⟩ ↦ ⟨hij, hcop, lt_of_le_of_ne hle (hnot j hj i hij hcop), hfr⟩⟩

/-- At `t = 1`, `coprimeFracSumStrict m 1 u = coprimeFracSum m 1 u`. -/
@[simp, grind =]
theorem coprimeFracSumStrict_one_left (m : ℕ) (u : ℝ) :
    coprimeFracSumStrict m 1 u = coprimeFracSum m 1 u :=
  coprimeFracSumStrict_eq_coprimeFracSum fun _ hj _ hij _ ↦
    ne_of_lt ((div_lt_one (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1)).mpr (Nat.cast_lt.mpr hij))

private lemma fract_mul_div_nat (m i : ℕ) {j : ℕ} (hj : 0 < j) :
    Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) = ((m * i % j : ℕ) : ℝ) / (j : ℝ) := by
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hcast : (m : ℝ) * (i : ℝ) / (j : ℝ) =
      ((m * i % j : ℕ) : ℝ) / (j : ℝ) + ((m * i / j : ℕ) : ℤ) := by
    have hnum : (m : ℝ) * (i : ℝ) =
        (j : ℝ) * ((m * i / j : ℕ) : ℝ) + ((m * i % j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (m * i) j).symm
    rw [hnum, add_div, mul_div_cancel_left₀ _ hjR.ne', Int.cast_natCast, add_comm]
  rw [hcast, Int.fract_add_intCast, Int.fract_eq_self]
  exact ⟨by positivity, (div_lt_one hjR).mpr (Nat.cast_lt.mpr (Nat.mod_lt _ hj))⟩

/-- Computable `ℕ`-arithmetic evaluation of `coprimeFracSum m (a / b) (c / d)` for rational
parameters `a / b` and `c / d` with `0 < b` and `0 < d`. -/
theorem coprimeFracSum_rat (m a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    coprimeFracSum m ((a : ℝ) / (b : ℝ)) ((c : ℝ) / (d : ℝ)) =
      ∑ j ∈ Finset.Icc 1 m,
        ((Finset.range j).filter fun i ↦
          Nat.Coprime i j ∧ i * b ≤ a * j ∧ (m * i % j) * d < c * j).card := by
  rw [coprimeFracSum_def]
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card ?_
  have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hjpos
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, fract_mul_div_nat m i hjpos,
    div_le_div_iff₀ hjR hbR, div_lt_div_iff₀ hjR hdR]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by exact_mod_cast h3, by exact_mod_cast h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by exact_mod_cast h3, by exact_mod_cast h4⟩⟩

/-- Computable `ℕ`-arithmetic evaluation of `coprimeFracSumStrict m (a / b) (c / d)` for rational
parameters `a / b` and `c / d` with `0 < b` and `0 < d`. -/
theorem coprimeFracSumStrict_rat (m a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    coprimeFracSumStrict m ((a : ℝ) / (b : ℝ)) ((c : ℝ) / (d : ℝ)) =
      ∑ j ∈ Finset.Icc 1 m,
        ((Finset.range j).filter fun i ↦
          Nat.Coprime i j ∧ i * b < a * j ∧ (m * i % j) * d < c * j).card := by
  rw [coprimeFracSumStrict_def]
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card ?_
  have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hjpos
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, fract_mul_div_nat m i hjpos,
    div_lt_div_iff₀ hjR hbR, div_lt_div_iff₀ hjR hdR]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by exact_mod_cast h3, by exact_mod_cast h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by exact_mod_cast h3, by exact_mod_cast h4⟩⟩

end RegionAndBoxCounting

/-! ### Section 2: Yasutomi's Sets `P(m)` and `Q(m)` -/

section YasutomiSets

/-- Yasutomi's intersection-coordinate set $P(m)$ of $y$-coordinates where $x = m y - b$ meets
$x = \ell y - c$ in $[0, u) \times [0, t]$ (including the $y$-axis $\ell = 0, c = 0$, encoded
uniformly via $0 \le c \le \ell$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def yasutomiP (m : ℕ) (t u : ℝ) : Set ℝ :=
  {y : ℝ | ∃ b ℓ c : ℕ, b < m ∧ ℓ < m ∧ c ≤ ℓ ∧
    y = ((b : ℝ) - (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) ∧
    (b : ℝ) / (m : ℝ) ≤ y ∧ y < ((b : ℝ) + 1) / (m : ℝ) ∧
    y ≤ t ∧ ((ℓ : ℝ) * (b : ℝ) - (m : ℝ) * (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) < u}

/-- Definitional unfolding of `Papers.arxiv_2103_13619.yasutomiP`. -/
theorem yasutomiP_def (m : ℕ) (t u : ℝ) :
    yasutomiP m t u =
      {y : ℝ | ∃ b ℓ c : ℕ, b < m ∧ ℓ < m ∧ c ≤ ℓ ∧
        y = ((b : ℝ) - (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) ∧
        (b : ℝ) / (m : ℝ) ≤ y ∧ y < ((b : ℝ) + 1) / (m : ℝ) ∧
        y ≤ t ∧ ((ℓ : ℝ) * (b : ℝ) - (m : ℝ) * (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) < u} := rfl

/-- Yasutomi's Farey-fraction set $Q(m)$: rationals $q \in \mathbb{Q} \cap [0, 1)$ with
$q \le t$, $\{m q\} < u$, and $\mathrm{den}(q) \le m$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def yasutomiQ (m : ℕ) (t u : ℝ) : Set ℝ :=
  {y : ℝ | ∃ q : ℚ, (q : ℝ) = y ∧ 0 ≤ q ∧ q < 1 ∧ (q : ℝ) ≤ t ∧
    Int.fract ((m : ℝ) * (q : ℝ)) < u ∧ q.den ≤ m}

/-- Definitional unfolding of `Papers.arxiv_2103_13619.yasutomiQ`. -/
theorem yasutomiQ_def (m : ℕ) (t u : ℝ) :
    yasutomiQ m t u =
      {y : ℝ | ∃ q : ℚ, (q : ℝ) = y ∧ 0 ≤ q ∧ q < 1 ∧ (q : ℝ) ≤ t ∧
        Int.fract ((m : ℝ) * (q : ℝ)) < u ∧ q.den ≤ m} := rfl

/-- Strict-$t$ variant of `Papers.arxiv_2103_13619.yasutomiP` with $y < t$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def yasutomiPStrict (m : ℕ) (t u : ℝ) : Set ℝ :=
  {y : ℝ | ∃ b ℓ c : ℕ, b < m ∧ ℓ < m ∧ c ≤ ℓ ∧
    y = ((b : ℝ) - (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) ∧
    (b : ℝ) / (m : ℝ) ≤ y ∧ y < ((b : ℝ) + 1) / (m : ℝ) ∧
    y < t ∧ ((ℓ : ℝ) * (b : ℝ) - (m : ℝ) * (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) < u}

/-- Definitional unfolding of `Papers.arxiv_2103_13619.yasutomiPStrict`. -/
theorem yasutomiPStrict_def (m : ℕ) (t u : ℝ) :
    yasutomiPStrict m t u =
      {y : ℝ | ∃ b ℓ c : ℕ, b < m ∧ ℓ < m ∧ c ≤ ℓ ∧
        y = ((b : ℝ) - (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) ∧
        (b : ℝ) / (m : ℝ) ≤ y ∧ y < ((b : ℝ) + 1) / (m : ℝ) ∧
        y < t ∧ ((ℓ : ℝ) * (b : ℝ) - (m : ℝ) * (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) < u} := rfl

/-- Strict-$t$ variant of `Papers.arxiv_2103_13619.yasutomiQ` with $q < t$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def yasutomiQStrict (m : ℕ) (t u : ℝ) : Set ℝ :=
  {y : ℝ | ∃ q : ℚ, (q : ℝ) = y ∧ 0 ≤ q ∧ q < 1 ∧ (q : ℝ) < t ∧
    Int.fract ((m : ℝ) * (q : ℝ)) < u ∧ q.den ≤ m}

/-- Definitional unfolding of `Papers.arxiv_2103_13619.yasutomiQStrict`. -/
theorem yasutomiQStrict_def (m : ℕ) (t u : ℝ) :
    yasutomiQStrict m t u =
      {y : ℝ | ∃ q : ℚ, (q : ℝ) = y ∧ 0 ≤ q ∧ q < 1 ∧ (q : ℝ) < t ∧
        Int.fract ((m : ℝ) * (q : ℝ)) < u ∧ q.den ≤ m} := rfl

private lemma rat_den_div_le (a : ℤ) {d : ℕ} (hd : 0 < d) :
    ((a : ℚ) / (d : ℚ)).den ≤ d := by
  set q : ℚ := (a : ℚ) / (d : ℚ)
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hqd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have hmulZ : q.num * (d : ℤ) = a * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) * (d : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      calc (q.num : ℚ) * (d : ℚ)
          = ((q.num : ℚ) / (q.den : ℚ)) * (d : ℚ) * (q.den : ℚ) := by field_simp [hqd0]
        _ = q * (d : ℚ) * (q.den : ℚ) := by rw [Rat.num_div_den]
        _ = (a : ℚ) * (q.den : ℚ) := by rw [div_mul_cancel₀ _ hd0]
    exact_mod_cast h1
  have hnat : q.den ∣ q.num.natAbs * d := by
    refine ⟨a.natAbs, ?_⟩
    have h := congrArg Int.natAbs hmulZ
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    simpa [mul_comm] using h
  exact Nat.le_of_dvd hd (q.reduced.symm.dvd_of_dvd_mul_left hnat)

private lemma yasutomi_equiv_core (m : ℕ) (u : ℝ) (y : ℝ) :
    (∃ b ℓ c : ℕ, b < m ∧ ℓ < m ∧ c ≤ ℓ ∧
      y = ((b : ℝ) - (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) ∧
      (b : ℝ) / (m : ℝ) ≤ y ∧ y < ((b : ℝ) + 1) / (m : ℝ) ∧
      ((ℓ : ℝ) * (b : ℝ) - (m : ℝ) * (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) < u) ↔
    (∃ q : ℚ, (q : ℝ) = y ∧ 0 ≤ q ∧ q < 1 ∧
      Int.fract ((m : ℝ) * (q : ℝ)) < u ∧ q.den ≤ m) := by
  constructor
  · rintro ⟨b, ℓ, c, hbm, hℓm, _, hy_eq, hlo, hhi, hu_lt⟩
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hml_pos : 0 < m - ℓ := by omega
    have hmlR : (0 : ℝ) < (m : ℝ) - (ℓ : ℝ) := by
      have : (ℓ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hℓm; linarith
    set q : ℚ := (((b : ℤ) - (c : ℤ) : ℤ) : ℚ) / ((m - ℓ : ℕ) : ℚ)
    have hq_cast : (q : ℝ) = y := by
      rw [hy_eq]
      simp only [q, Rat.cast_div, Rat.cast_intCast, Nat.cast_sub hℓm.le]
      push_cast; rfl
    have hy0 : (0 : ℝ) ≤ y := le_trans (by positivity) hlo
    have hy1 : y < 1 := by
      have hbm1 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hbm
      calc y < ((b : ℝ) + 1) / (m : ℝ) := hhi
        _ ≤ (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hbm1 hmpos.le
        _ = 1 := div_self hmpos.ne'
    have hfl : ⌊(m : ℝ) * (q : ℝ)⌋ = (b : ℤ) := by
      rw [hq_cast, Int.floor_eq_iff]
      have h1 := (div_le_iff₀ hmpos).mp hlo
      have h2 := (lt_div_iff₀ hmpos).mp hhi
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfr_eq : Int.fract ((m : ℝ) * (q : ℝ)) =
        ((ℓ : ℝ) * (b : ℝ) - (m : ℝ) * (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) := by
      rw [Int.fract, hfl, Int.cast_natCast, hq_cast, hy_eq]
      field_simp [hmlR.ne']; ring
    exact ⟨q, hq_cast, by exact_mod_cast (hq_cast.symm ▸ hy0),
      by exact_mod_cast (hq_cast.symm ▸ hy1), hfr_eq.symm ▸ hu_lt,
      (rat_den_div_le _ hml_pos).trans (Nat.sub_le m ℓ)⟩
  · rintro ⟨q, rfl, hq0, hq1, hfr_lt, hden⟩
    have hd_pos : 0 < q.den := q.pos
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hd_pos hden)
    have hdR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hd_pos
    set d : ℕ := q.den
    set p : ℕ := q.num.natAbs
    have hpZ : (p : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq0)
    have hq_eq : (q : ℝ) = (p : ℝ) / (d : ℝ) := by
      rw [← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← hpZ]
      simp [d]
    have hq0R : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
    have hpd : p < d := by exact_mod_cast (div_lt_one hdR).mp (hq_eq ▸ hq1R)
    set b : ℕ := ⌊(m : ℝ) * (q : ℝ)⌋₊
    have hbm : b < m := (Nat.floor_lt (mul_nonneg hmR.le hq0R)).mpr (by nlinarith)
    have hb_le : (b : ℝ) ≤ (m : ℝ) * (q : ℝ) := Nat.floor_le (mul_nonneg hmR.le hq0R)
    have hb_lt : (m : ℝ) * (q : ℝ) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbd_le : b * d ≤ p * m := by
      have h3 := mul_le_mul_of_nonneg_right (hq_eq ▸ hb_le) hdR.le
      rw [mul_assoc, div_mul_cancel₀ _ hdR.ne'] at h3
      exact_mod_cast (show (b : ℝ) * (d : ℝ) ≤ (p : ℝ) * (m : ℝ) by linarith)
    have hpm_lt : p * m < (b + 1) * d := by
      have h3 := mul_lt_mul_of_pos_right (hq_eq ▸ hb_lt) hdR
      rw [mul_assoc, div_mul_cancel₀ _ hdR.ne'] at h3
      exact_mod_cast (show (p : ℝ) * (m : ℝ) < ((b : ℝ) + 1) * (d : ℝ) by linarith)
    have hpb : p ≤ b := by
      have := Nat.lt_of_mul_lt_mul_right
        (lt_of_lt_of_le hpm_lt (Nat.mul_le_mul_left (b + 1) hden))
      omega
    set ℓ : ℕ := m - d
    set c : ℕ := b - p
    have hcℓ : c ≤ ℓ := by
      have hident : (d : ℤ) * ((ℓ : ℤ) - (c : ℤ)) =
          ((m - d : ℕ) : ℤ) * ((d - p : ℕ) : ℤ) + ((p * m : ℕ) : ℤ) - ((b * d : ℕ) : ℤ) := by
        have hℓZ : (ℓ : ℤ) = (m : ℤ) - (d : ℤ) := by omega
        have hcZ : (c : ℤ) = (b : ℤ) - (p : ℤ) := by omega
        have hdpZ : ((d - p : ℕ) : ℤ) = (d : ℤ) - (p : ℤ) := by omega
        rw [hℓZ, hcZ, hdpZ]; push_cast; ring
      have hrhs : 0 ≤ (d : ℤ) * ((ℓ : ℤ) - (c : ℤ)) := by
        rw [hident]
        have h1 : (0 : ℤ) ≤ ((m - d : ℕ) : ℤ) * ((d - p : ℕ) : ℤ) := by positivity
        have h2 : ((b * d : ℕ) : ℤ) ≤ ((p * m : ℕ) : ℤ) := by exact_mod_cast hbd_le
        linarith
      have hsub := nonneg_of_mul_nonneg_right hrhs (show (0 : ℤ) < (d : ℤ) by exact_mod_cast hd_pos)
      omega
    have hml_eq : (m : ℝ) - (ℓ : ℝ) = (d : ℝ) := by
      have := Nat.cast_sub (R := ℝ) hden; dsimp [ℓ]; linarith
    have hbc_eq : (b : ℝ) - (c : ℝ) = (p : ℝ) := by
      have := Nat.cast_sub (R := ℝ) hpb; dsimp [c]; linarith
    have hq_rat : (q : ℝ) = ((b : ℝ) - (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) := by
      rw [hbc_eq, hml_eq, hq_eq]
    have hfl : ⌊(m : ℝ) * (q : ℝ)⌋ = (b : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hb_le, by exact_mod_cast hb_lt⟩
    have hfr_eq : ((ℓ : ℝ) * (b : ℝ) - (m : ℝ) * (c : ℝ)) / ((m : ℝ) - (ℓ : ℝ)) =
        Int.fract ((m : ℝ) * (q : ℝ)) := by
      rw [Int.fract, hfl, Int.cast_natCast, hq_rat]
      have hml0 : (m : ℝ) - (ℓ : ℝ) ≠ 0 := hml_eq ▸ hdR.ne'
      field_simp [hml0]; ring
    exact ⟨b, ℓ, c, hbm, by omega, hcℓ, hq_rat,
      (div_le_iff₀ hmR).mpr (by linarith), (lt_div_iff₀ hmR).mpr (by linarith),
      hfr_eq.symm ▸ hfr_lt⟩

/-- **Section 2 (`BalancedWords4.tex:250-268`)**: Yasutomi's set identity `P(m) = Q(m)` for all
`m : ℕ` and `t, u : ℝ`. -/
theorem yasutomiP_eq_yasutomiQ (m : ℕ) (t u : ℝ) : yasutomiP m t u = yasutomiQ m t u := by
  ext y
  rw [yasutomiP_def, yasutomiQ_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  have h := yasutomi_equiv_core m u y
  constructor
  · rintro ⟨b, ℓ, c, h1, h2, h3, h4, h5, h6, hle, h7⟩
    obtain ⟨q, rfl, hq0, hq1, hfr, hden⟩ := h.mp ⟨b, ℓ, c, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨q, rfl, hq0, hq1, hle, hfr, hden⟩
  · rintro ⟨q, rfl, hq0, hq1, hle, hfr, hden⟩
    obtain ⟨b, ℓ, c, h1, h2, h3, h4, h5, h6, h7⟩ := h.mpr ⟨q, rfl, hq0, hq1, hfr, hden⟩
    exact ⟨b, ℓ, c, h1, h2, h3, h4, h5, h6, hle, h7⟩

/-- **Section 2 (`BalancedWords4.tex:250-268`)**: strict-$t$ version of Yasutomi's set identity:
`yasutomiPStrict m t u = yasutomiQStrict m t u`. -/
theorem yasutomiPStrict_eq_yasutomiQStrict (m : ℕ) (t u : ℝ) :
    yasutomiPStrict m t u = yasutomiQStrict m t u := by
  ext y
  rw [yasutomiPStrict_def, yasutomiQStrict_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  have h := yasutomi_equiv_core m u y
  constructor
  · rintro ⟨b, ℓ, c, h1, h2, h3, h4, h5, h6, hlt, h7⟩
    obtain ⟨q, rfl, hq0, hq1, hfr, hden⟩ := h.mp ⟨b, ℓ, c, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨q, rfl, hq0, hq1, hlt, hfr, hden⟩
  · rintro ⟨q, rfl, hq0, hq1, hlt, hfr, hden⟩
    obtain ⟨b, ℓ, c, h1, h2, h3, h4, h5, h6, h7⟩ := h.mpr ⟨q, rfl, hq0, hq1, hfr, hden⟩
    exact ⟨b, ℓ, c, h1, h2, h3, h4, h5, h6, hlt, h7⟩

/-- The cardinality of `yasutomiQ m t u` equals `coprimeFracSum m t u`. -/
theorem ncard_yasutomiQ (m : ℕ) (t u : ℝ) :
    (yasutomiQ m t u).ncard = coprimeFracSum m t u := by
  set F := (Rat.fareyHalfOpenFinset m).filter fun q : ℚ ↦
    (q : ℝ) ≤ t ∧ Int.fract ((m : ℝ) * (q : ℝ)) < u
  have hset : yasutomiQ m t u = (fun q : ℚ ↦ (q : ℝ)) '' (F : Set ℚ) := by
    ext y
    simp only [yasutomiQ_def, F, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Rat.mem_fareyHalfOpenFinset]
    exact ⟨fun ⟨q, hqy, hq0, hq1, hle, hfr, hden⟩ ↦ ⟨q, ⟨⟨⟨hq0, hq1⟩, hden⟩, hle, hfr⟩, hqy⟩,
      fun ⟨q, ⟨⟨⟨hq0, hq1⟩, hden⟩, hle, hfr⟩, hqy⟩ ↦ ⟨q, hqy, hq0, hq1, hle, hfr, hden⟩⟩
  rw [hset, Set.ncard_image_of_injective _ Rat.cast_injective, Set.ncard_coe_finset]
  exact card_fareyHalfOpenFinset_filter_le_fract m t u

/-- The cardinality of `yasutomiQStrict m t u` equals `coprimeFracSumStrict m t u`. -/
theorem ncard_yasutomiQStrict (m : ℕ) (t u : ℝ) :
    (yasutomiQStrict m t u).ncard = coprimeFracSumStrict m t u := by
  set F := (Rat.fareyHalfOpenFinset m).filter fun q : ℚ ↦
    (q : ℝ) < t ∧ Int.fract ((m : ℝ) * (q : ℝ)) < u
  have hset : yasutomiQStrict m t u = (fun q : ℚ ↦ (q : ℝ)) '' (F : Set ℚ) := by
    ext y
    simp only [yasutomiQStrict_def, F, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Rat.mem_fareyHalfOpenFinset]
    exact ⟨fun ⟨q, hqy, hq0, hq1, hlt, hfr, hden⟩ ↦ ⟨q, ⟨⟨⟨hq0, hq1⟩, hden⟩, hlt, hfr⟩, hqy⟩,
      fun ⟨q, ⟨⟨⟨hq0, hq1⟩, hden⟩, hlt, hfr⟩, hqy⟩ ↦ ⟨q, hqy, hq0, hq1, hlt, hfr, hden⟩⟩
  rw [hset, Set.ncard_image_of_injective _ Rat.cast_injective, Set.ncard_coe_finset]
  exact card_fareyHalfOpenFinset_filter_lt_fract m t u

end YasutomiSets

/-! ### Section 3: Exact Cell Characterization and Yasutomi Recurrence -/

section CellAndRecurrence

private lemma take_lowerMechWord_eq_infSlice (n : ℕ) (α ρ : ℝ) {k : ℕ} (hk : k ≤ n) :
    (lowerMechWord n α ρ).take k = InfiniteWord.infSlice (lowerMechSeq α ρ) 0 k := by
  refine List.ext_getElem (by simp [hk]) fun r hr _ ↦ ?_
  simp only [List.length_take, length_lowerMechWord, min_eq_left hk] at hr
  rw [List.getElem_take, getElem_lowerMechWord, InfiniteWord.getElem_infSlice, zero_add]

private lemma countTrue_take_lowerMechWord {α ρ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) {n k : ℕ} (hk : k ≤ n) :
    (((lowerMechWord n α ρ).take k).countTrue : ℤ) = ⌊α * (k : ℝ) + ρ⌋ := by
  rw [take_lowerMechWord_eq_infSlice n α ρ hk, countTrue_infSlice_lowerMechSeq hα ρ 0 k]
  have hfl0 : ⌊ρ⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hρ.1, by simpa using hρ.2⟩
  simp [hfl0]

private lemma floor_one_sub_mul_add (x y : ℝ) (k : ℕ) :
    ⌊(1 - y) * (k : ℝ) + x⌋ = (k : ℤ) + ⌊x - (k : ℝ) * y⌋ := by
  have h : (1 - y) * (k : ℝ) + x = (x - (k : ℝ) * y) + ((k : ℤ) : ℝ) := by push_cast; ring
  rw [h, Int.floor_add_intCast, add_comm]

private lemma take_succ_countTrue (w : List Bool) {k : ℕ} (hk : k < w.length) :
    (w.take (k + 1)).countTrue = (w.take k).countTrue + if w[k] then 1 else 0 := by
  have h := take_countTrue_add w k 1
  have hslice : (w.drop k).take 1 = [w[k]] := by
    refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
    simp only [List.length_take, List.length_drop] at hr
    obtain rfl : r = 0 := by omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_singleton, Nat.add_zero]
  rw [hslice, List.countTrue_cons, List.countTrue_nil, zero_add] at h
  exact h

/-- **Exact cell characterization**: for `x ∈ [0, 1)` and `y ∈ [0, 1]`, the lower mechanical word
`lowerMechWord n (1 - y) x` equals `w` if and only if `w.length = n` and `(x, y)` satisfies the
cell inequalities `k * y - ℓ_k ≤ x < k * y - ℓ_k + 1` for every `1 ≤ k ≤ n`, where
`ℓ_k = k - (w.take k).countTrue`. -/
theorem lowerMechWord_eq_iff_cell {n : ℕ} {w : List Bool} {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    lowerMechWord n (1 - y) x = w ↔
      w.length = n ∧
        ∀ k ∈ Finset.Icc 1 n,
          (k : ℝ) * y - ((k - (w.take k).countTrue : ℕ) : ℝ) ≤ x ∧
            x < (k : ℝ) * y - ((k - (w.take k).countTrue : ℕ) : ℝ) + 1 := by
  have hα : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  constructor
  · rintro rfl
    refine ⟨length_lowerMechWord n (1 - y) x, fun k hk ↦ ?_⟩
    have hcnt := countTrue_take_lowerMechWord hα hx (Finset.mem_Icc.mp hk).2
    rw [floor_one_sub_mul_add] at hcnt
    have hle_k : ((lowerMechWord n (1 - y) x).take k).countTrue ≤ k :=
      (List.countTrue_le_length _).trans (List.length_take_le k _)
    have hfl : ⌊x - (k : ℝ) * y⌋ =
        -(((k - ((lowerMechWord n (1 - y) x).take k).countTrue : ℕ) : ℤ)) := by omega
    obtain ⟨h1, h2⟩ := Int.floor_eq_iff.mp hfl
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlen, hcell⟩
    have hfl : ∀ k ≤ n, ⌊(1 - y) * (k : ℝ) + x⌋ = ((w.take k).countTrue : ℤ) := by
      intro k hkn
      by_cases hk0 : k = 0
      · subst hk0
        have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx.1, by simpa using hx.2⟩
        simp [hfl0]
      · obtain ⟨h1, h2⟩ := hcell k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)
        have hle_k : (w.take k).countTrue ≤ k :=
          (List.countTrue_le_length _).trans (List.length_take_le k _)
        have hflxy : ⌊x - (k : ℝ) * y⌋ = -(((k - (w.take k).countTrue : ℕ) : ℤ)) := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
        rw [floor_one_sub_mul_add, hflxy]; omega
    refine List.ext_getElem (by rw [length_lowerMechWord, hlen]) fun k hk _ ↦ ?_
    rw [length_lowerMechWord] at hk
    rw [getElem_lowerMechWord, lowerMechSeq_apply, lowerMechInt_def,
      hfl (k + 1) hk, hfl k (by omega)]
    have hstep := take_succ_countTrue w (hlen.symm ▸ hk)
    cases hw : w[k]'(hlen.symm ▸ hk) <;> simp [hw] at hstep ⊢ <;> omega

private lemma lowerMechWord_eq_append_last {m : ℕ} (hm : 1 ≤ m) (α ρ : ℝ) :
    lowerMechWord m α ρ = lowerMechWord (m - 1) α ρ ++ [lowerMechSeq α ρ (m - 1)] := by
  refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
  rw [length_lowerMechWord] at hk
  rw [getElem_lowerMechWord]
  by_cases hkm : k < m - 1
  · rw [List.getElem_append_left (by simp [hkm]), getElem_lowerMechWord]
  · obtain rfl : k = m - 1 := by omega
    rw [List.getElem_append_right (by simp)]; simp

private lemma lowerMechSeq_last_eq_true_iff {m : ℕ} (hm : 1 ≤ m) {w' : List Bool}
    {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hw' : lowerMechWord (m - 1) (1 - y) x = w') :
    lowerMechSeq (1 - y) x (m - 1) = true ↔
      (m : ℝ) * y - (((m - 1) - w'.countTrue : ℕ) : ℝ) ≤ x := by
  have hα : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hcnt : (w'.countTrue : ℤ) = ⌊(1 - y) * ((m - 1 : ℕ) : ℝ) + x⌋ := by
    have h := countTrue_take_lowerMechWord hα hx (le_refl (m - 1))
    rwa [hw', List.take_of_length_le (by rw [← hw', length_lowerMechWord])] at h
  have hle : w'.countTrue ≤ m - 1 := hw' ▸ (List.countTrue_le_length _).trans (by simp)
  have hint : lowerMechInt (1 - y) x (m - 1) =
      1 + (((m - 1) - w'.countTrue : ℕ) : ℤ) + ⌊x - (m : ℝ) * y⌋ := by
    rw [lowerMechInt_def, show m - 1 + 1 = m by omega, floor_one_sub_mul_add, ← hcnt]; omega
  have hpair := lowerMechInt_mem_pair hα x (m - 1)
  rw [lowerMechSeq_apply, decide_eq_true_eq, hint]
  rw [hint, Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
  constructor
  · intro h
    have hleR := Int.le_floor.mp (show -((((m - 1) - w'.countTrue : ℕ) : ℤ)) ≤
      ⌊x - (m : ℝ) * y⌋ by omega)
    push_cast at hleR; linarith
  · intro hleR
    have hfl : -((((m - 1) - w'.countTrue : ℕ) : ℤ)) ≤ ⌊x - (m : ℝ) * y⌋ :=
      Int.le_floor.mpr (by push_cast; linarith)
    omega

private lemma card_balancedWordsInRegion_step_eq {m : ℕ} (hm : 1 ≤ m) {W : Set (ℝ × ℝ)}
    (hW : W ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    (balancedWordsInRegion m W).card =
      (balancedWordsInRegion (m - 1) W).card +
        ((balancedWordsInRegion (m - 1) W).filter fun w' ↦
          w' ++ [false] ∈ balancedWordsInRegion m W ∧
            w' ++ [true] ∈ balancedWordsInRegion m W).card := by
  set S₀ := balancedWordsInRegion (m - 1) W
  set S₁ := balancedWordsInRegion m W
  set F₀ := S₀.filter fun w' ↦ w' ++ [false] ∈ S₁
  set F₁ := S₀.filter fun w' ↦ w' ++ [true] ∈ S₁
  have hunion : F₀ ∪ F₁ = S₀ := by
    ext w'
    simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hw' ↦ ?_⟩
    obtain ⟨p, hp, hpw'⟩ := (mem_balancedWordsInRegion_of_subset hW).mp hw'
    have hmem : lowerMechWord m p.2 p.1 ∈ S₁ :=
      (mem_balancedWordsInRegion_of_subset hW).mpr ⟨p, hp, rfl⟩
    rw [lowerMechWord_eq_append_last hm, hpw'] at hmem
    cases hb : lowerMechSeq p.2 p.1 (m - 1) <;> rw [hb] at hmem
    · exact Or.inl ⟨hw', hmem⟩
    · exact Or.inr ⟨hw', hmem⟩
  have hinter : F₀ ∩ F₁ =
      S₀.filter (fun w' ↦ w' ++ [false] ∈ S₁ ∧ w' ++ [true] ∈ S₁) := by
    ext w'; simp only [F₀, F₁, Finset.mem_inter, Finset.mem_filter]; tauto
  have hS1 : S₁ = F₀.image (· ++ [false]) ∪ F₁.image (· ++ [true]) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image, F₀, F₁, Finset.mem_filter]
    refine ⟨fun hw ↦ ?_, fun h ↦ by rcases h with ⟨_, ⟨_, h⟩, rfl⟩ | ⟨_, ⟨_, h⟩, rfl⟩ <;> exact h⟩
    obtain ⟨p, hp, hpw⟩ := (mem_balancedWordsInRegion_of_subset hW).mp hw
    have hw' : lowerMechWord (m - 1) p.2 p.1 ∈ S₀ :=
      (mem_balancedWordsInRegion_of_subset hW).mpr ⟨p, hp, rfl⟩
    rw [lowerMechWord_eq_append_last hm] at hpw
    cases hb : lowerMechSeq p.2 p.1 (m - 1) <;> rw [hb] at hpw
    · exact Or.inl ⟨lowerMechWord (m - 1) p.2 p.1, ⟨hw', hpw.symm ▸ hw⟩, hpw⟩
    · exact Or.inr ⟨lowerMechWord (m - 1) p.2 p.1, ⟨hw', hpw.symm ▸ hw⟩, hpw⟩
  have hdisj : Disjoint (F₀.image (· ++ [false])) (F₁.image (· ++ [true])) := by
    rw [Finset.disjoint_left]
    rintro w h0 h1
    rcases Finset.mem_image.mp h0 with ⟨w₀, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨w₁, _, heq⟩
    simpa using List.append_inj_right' heq rfl
  calc S₁.card
      = (F₀.image (· ++ [false]) ∪ F₁.image (· ++ [true])).card := by rw [hS1]
    _ = (F₀.image (· ++ [false])).card + (F₁.image (· ++ [true])).card :=
        Finset.card_union_of_disjoint hdisj
    _ = F₀.card + F₁.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_right h),
          Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_right h)]
    _ = (F₀ ∪ F₁).card + (F₀ ∩ F₁).card := (Finset.card_union_add_card_inter F₀ F₁).symm
    _ = S₀.card + (S₀.filter fun w' ↦ w' ++ [false] ∈ S₁ ∧ w' ++ [true] ∈ S₁).card := by
        rw [hunion, hinter]

private noncomputable def yasutomiSplitWord (m : ℕ) (q : ℚ) : List Bool :=
  lowerMechWord (m - 1) (1 - (q : ℝ)) (Int.fract ((m : ℝ) * (q : ℝ)))

private noncomputable def minSplitY (m : ℕ) (hm : 1 ≤ m) (w' : List Bool) : ℝ :=
  let b : ℕ := (m - 1) - w'.countTrue
  ((Finset.range m).image fun k ↦
    ((b : ℝ) - ((k - (w'.take k).countTrue : ℕ) : ℝ)) / ((m - k : ℕ) : ℝ)).max'
      (Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr (by omega)))

private lemma b_of_yasutomiSplitWord {m : ℕ} (hm : 1 ≤ m) {q : ℚ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (m - 1) - (yasutomiSplitWord m q).countTrue = ⌊(m : ℝ) * (q : ℝ)⌋₊ := by
  set y : ℝ := (q : ℝ)
  set x : ℝ := Int.fract ((m : ℝ) * y)
  have hy0 : 0 ≤ y := Rat.cast_nonneg.mpr hq0
  have hy1 : y < 1 := by dsimp [y]; exact_mod_cast hq1
  have hα : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmy_nn : 0 ≤ (m : ℝ) * y := mul_nonneg (Nat.cast_nonneg m) hy0
  have hfl_nat : ⌊(m : ℝ) * y⌋ = (⌊(m : ℝ) * y⌋₊ : ℤ) :=
    (Int.natCast_floor_eq_floor hmy_nn).symm
  have hcnt : ((yasutomiSplitWord m q).countTrue : ℤ) =
      ⌊(1 - y) * ((m - 1 : ℕ) : ℝ) + x⌋ := by
    have h := countTrue_take_lowerMechWord hα
      ⟨Int.fract_nonneg ((m : ℝ) * y), Int.fract_lt_one _⟩ (le_refl (m - 1))
    rwa [List.take_of_length_le (by simp)] at h
  rw [floor_one_sub_mul_add] at hcnt
  have hx_sub : x - ((m - 1 : ℕ) : ℝ) * y = y - (⌊(m : ℝ) * y⌋₊ : ℝ) := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
    change (m : ℝ) * y - (⌊(m : ℝ) * y⌋ : ℝ) - _ = _
    rw [hfl_nat, hm1]; push_cast; ring
  have hfl_yb : ⌊x - ((m - 1 : ℕ) : ℝ) * y⌋ = -(⌊(m : ℝ) * y⌋₊ : ℤ) := by
    rw [hx_sub, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
  have hbm : ⌊(m : ℝ) * y⌋₊ < m := by
    rw [Nat.floor_lt hmy_nn]
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    nlinarith
  rw [hfl_yb] at hcnt; omega

private lemma minSplitY_yasutomiSplitWord {m : ℕ} (hm : 1 ≤ m) {q : ℚ}
    (hq : q ∈ Rat.fareyHalfOpenFinset m) :
    minSplitY m hm (yasutomiSplitWord m q) = (q : ℝ) := by
  rcases Rat.mem_fareyHalfOpenFinset.mp hq with ⟨⟨hq0, hq1⟩, hden⟩
  set y : ℝ := (q : ℝ)
  set x : ℝ := Int.fract ((m : ℝ) * y)
  set w' : List Bool := yasutomiSplitWord m q
  set b : ℕ := ⌊(m : ℝ) * y⌋₊
  have hy0 : 0 ≤ y := Rat.cast_nonneg.mpr hq0
  have hy1 : y < 1 := by dsimp [y]; exact_mod_cast hq1
  have hα : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx_eq : x = (m : ℝ) * y - (b : ℝ) := by
    have hfl : ⌊(m : ℝ) * y⌋ = (b : ℤ) :=
      (Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg m) hy0)).symm
    change (m : ℝ) * y - (⌊(m : ℝ) * y⌋ : ℝ) = _; rw [hfl]; simp
  have hb_eq : (m - 1) - w'.countTrue = b := b_of_yasutomiSplitWord hm hq0 hq1
  have hfl_k : ∀ k ∈ Finset.range m,
      -(((k - (w'.take k).countTrue : ℕ) : ℤ)) = ⌊x - (k : ℝ) * y⌋ := by
    intro k hk
    have hcnt := countTrue_take_lowerMechWord hα
      ⟨Int.fract_nonneg ((m : ℝ) * y), Int.fract_lt_one _⟩
      (show k ≤ m - 1 by have := Finset.mem_range.mp hk; omega)
    rw [floor_one_sub_mul_add] at hcnt
    have hle_k : (w'.take k).countTrue ≤ k :=
      (List.countTrue_le_length _).trans (List.length_take_le k _)
    change ((w'.take k).countTrue : ℤ) = (k : ℤ) + ⌊x - (k : ℝ) * y⌋ at hcnt
    omega
  set S_img := (Finset.range m).image fun k ↦
    ((((m - 1) - w'.countTrue : ℕ) : ℝ) - ((k - (w'.take k).countTrue : ℕ) : ℝ)) /
      ((m - k : ℕ) : ℝ)
  have hS_ne : S_img.Nonempty :=
    Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr (by omega))
  change S_img.max' hS_ne = y
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le S_img hS_ne _ fun r hr ↦ ?_
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    have hkm : k < m := Finset.mem_range.mp hk
    have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hleR : (-(((k - (w'.take k).countTrue : ℕ) : ℝ))) ≤ x - (k : ℝ) * y := by
      have hfl : ((⌊x - (k : ℝ) * y⌋ : ℤ) : ℝ) ≤ x - (k : ℝ) * y := Int.floor_le _
      rw [← hfl_k k hk] at hfl
      simpa using hfl
    rw [hb_eq, div_le_iff₀ hmk_pos, Nat.cast_sub hkm.le]
    linarith [hx_eq]
  · set k0 : ℕ := m - q.den
    have hk0 : k0 ∈ Finset.range m := Finset.mem_range.mpr (by have := q.pos; omega)
    have hdR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hq_num : (q.num : ℝ) / (q.den : ℝ) = y := by
      simpa using congrArg (fun r : ℚ ↦ (r : ℝ)) (Rat.num_div_den q)
    have hxk0 : x - (k0 : ℝ) * y = (q.num : ℝ) - (b : ℝ) := by
      have hk0_cast : (k0 : ℝ) = (m : ℝ) - (q.den : ℝ) := Nat.cast_sub hden
      have hqy : (q.den : ℝ) * y = (q.num : ℝ) := by rw [← hq_num, mul_div_cancel₀ _ hdR.ne']
      rw [hx_eq, hk0_cast]; linarith
    have hfl0 : ⌊x - (k0 : ℝ) * y⌋ = q.num - (b : ℤ) := by
      rw [hxk0, show (q.num : ℝ) - (b : ℝ) = ((q.num - (b : ℤ) : ℤ) : ℝ) by push_cast; rfl,
        Int.floor_intCast]
    have hlk0 := hfl_k k0 hk0
    rw [hfl0] at hlk0
    have hnum_eq :
        ((((m - 1) - w'.countTrue : ℕ) : ℝ) - ((k0 - (w'.take k0).countTrue : ℕ) : ℝ)) /
          ((m - k0 : ℕ) : ℝ) = y := by
      rw [hb_eq, show m - k0 = q.den by omega]
      have htop : (b : ℝ) - ((k0 - (w'.take k0).countTrue : ℕ) : ℝ) = (q.num : ℝ) := by
        exact_mod_cast (show (b : ℤ) - ((k0 - (w'.take k0).countTrue : ℕ) : ℤ) = q.num by omega)
      rw [htop, hq_num]
    exact hnum_eq ▸ Finset.le_max' S_img _ (Finset.mem_image.mpr ⟨k0, hk0, rfl⟩)

private lemma yasutomiSplitWord_mem_splitWords {m : ℕ} (hm : 1 ≤ m) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1)
    {q : ℚ} (hq : q ∈ (Rat.fareyHalfOpenFinset m).filter fun q : ℚ ↦
      (q : ℝ) < t ∧ Int.fract ((m : ℝ) * (q : ℝ)) < u) :
    let W := Set.Ico (0 : ℝ) u ×ˢ Set.Icc (1 - t) 1
    yasutomiSplitWord m q ∈ (balancedWordsInRegion (m - 1) W).filter fun w' ↦
      w' ++ [false] ∈ balancedWordsInRegion m W ∧ w' ++ [true] ∈ balancedWordsInRegion m W := by
  intro W
  rcases Finset.mem_filter.mp hq with ⟨hqF, hqt, hqfr⟩
  rcases Rat.mem_fareyHalfOpenFinset.mp hqF with ⟨⟨hq0, hq1⟩, hden⟩
  have hWsub := box_subset_unitSquare ht hu
  set y : ℝ := (q : ℝ)
  set x : ℝ := Int.fract ((m : ℝ) * y)
  set b : ℕ := ⌊(m : ℝ) * y⌋₊
  set w' : List Bool := yasutomiSplitWord m q
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hy0 : 0 ≤ y := Rat.cast_nonneg.mpr hq0
  have hy1 : y < 1 := by dsimp [y]; exact_mod_cast hq1
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have hx_eq : x = (m : ℝ) * y - (b : ℝ) := by
    have hfl : ⌊(m : ℝ) * y⌋ = (b : ℤ) :=
      (Int.natCast_floor_eq_floor (mul_nonneg hmR.le hy0)).symm
    change (m : ℝ) * y - (⌊(m : ℝ) * y⌋ : ℝ) = _; rw [hfl]; simp
  set ε : ℝ := min ((t - y) / 2)
    (min ((u - x) / (2 * (m : ℝ) + 2)) (1 / (2 * (m : ℝ) ^ 2)))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (div_pos (by linarith) (by positivity))
    (by positivity))
  have hε_t : ε ≤ (t - y) / 2 := min_le_left _ _
  have hε_u : ε ≤ (u - x) / (2 * (m : ℝ) + 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_m : ε ≤ 1 / (2 * (m : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  set y0 : ℝ := y + ε
  set x0 : ℝ := x + ((m : ℝ) - 1 / 2) * ε
  set x1 : ℝ := x + ((m : ℝ) + 1 / 2) * ε
  have hy0_mem : y0 ∈ Set.Icc (0 : ℝ) t := ⟨by dsimp [y0]; linarith, by dsimp [y0]; linarith⟩
  have hy0_Icc : y0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0_mem.1, hy0_mem.2.trans ht.2⟩
  have h2m_le : (2 * (m : ℝ) + 2) * ε ≤ u - x := by
    have hden0 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    calc (2 * (m : ℝ) + 2) * ε
        ≤ (2 * (m : ℝ) + 2) * ((u - x) / (2 * (m : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hε_u (by positivity)
      _ = u - x := mul_div_cancel₀ _ hden0
  have hx1_mem : x1 ∈ Set.Ico (0 : ℝ) u :=
    ⟨by dsimp [x1]; nlinarith, by dsimp [x1]; nlinarith⟩
  have hx0_mem : x0 ∈ Set.Ico (0 : ℝ) u :=
    ⟨by dsimp [x0]; nlinarith, lt_trans (by dsimp [x0, x1]; linarith) hx1_mem.2⟩
  have hme_lt : (m : ℝ) * ε < 1 / (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hε_m hmR.le
    have h2 : (m : ℝ) * (1 / (2 * (m : ℝ) ^ 2)) = 1 / (2 * (m : ℝ)) := by field_simp [hmR.ne']
    have h3 : 1 / (2 * (m : ℝ)) < 1 / (m : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hmR]; linarith
    linarith
  have hpre_pair : ∀ c : ℝ, (-1 / 2 : ℝ) ≤ c → c ≤ 1 / 2 →
      x + ((m : ℝ) + c) * ε ∈ Set.Ico (0 : ℝ) 1 →
      lowerMechWord (m - 1) (1 - y0) (x + ((m : ℝ) + c) * ε) = w' := by
    intro c hc1 hc2 hmem
    have hcell_w' := (lowerMechWord_eq_iff_cell (n := m - 1) (w := w')
      ⟨hx0, hx1⟩ ⟨hy0, hy1.le⟩).mp rfl
    rw [lowerMechWord_eq_iff_cell hmem hy0_Icc]
    refine ⟨hcell_w'.1, fun k hk ↦ ?_⟩
    have hkm1 : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
    have hcw := hcell_w'.2 k hk
    set lk : ℕ := k - (w'.take k).countTrue
    set z : ℝ := x - (k : ℝ) * y
    have hqy : y * (q.den : ℝ) = (q.num : ℝ) := by
      have h : (q.num : ℝ) / (q.den : ℝ) = y := by
        simpa using congrArg (fun r : ℚ ↦ (r : ℝ)) (Rat.num_div_den q)
      rw [← h, div_mul_cancel₀ _ hdR.ne']
    set a : ℤ := ((m - k : ℕ) : ℤ) * q.num - (b : ℤ) * (q.den : ℤ)
    have ha : z * (q.den : ℝ) = (a : ℝ) := by
      have hmk_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      dsimp only [z, a]; push_cast; rw [← hqy, hmk_cast, hx_eq]; ring
    have hlt_Z : a < (-(lk : ℤ) + 1) * (q.den : ℤ) := by
      have : (a : ℝ) < (-(lk : ℝ) + 1) * (q.den : ℝ) :=
        ha ▸ mul_lt_mul_of_pos_right (by linarith [hcw.2]) hdR
      exact_mod_cast this
    have hle_R : (a : ℝ) + 1 ≤ (-(lk : ℝ) + 1) * (q.den : ℝ) := by
      exact_mod_cast (show a + 1 ≤ (-(lk : ℤ) + 1) * (q.den : ℤ) by omega)
    have hgap : (1 : ℝ) / (m : ℝ) ≤ (-(lk : ℝ) + 1) - z :=
      (one_div_le_one_div_of_le hdR (Nat.cast_le.mpr hden)).trans
        ((div_le_iff₀ hdR).mpr (by linarith [ha]))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkm1R : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
    have hdiff : x + ((m : ℝ) + c) * ε - (k : ℝ) * y0 =
        z + ((m : ℝ) - (k : ℝ) + c) * ε := by dsimp [z, y0]; ring
    have hb1 : z < x + ((m : ℝ) + c) * ε - (k : ℝ) * y0 := by rw [hdiff]; nlinarith
    have hb2 : x + ((m : ℝ) + c) * ε - (k : ℝ) * y0 < z + 1 / (m : ℝ) := by
      rw [hdiff]; nlinarith
    exact ⟨by linarith [hcw.1], by linarith⟩
  have hw0 : lowerMechWord (m - 1) (1 - y0) x0 = w' := by
    have hx0_eq : x0 = x + ((m : ℝ) + (-1 / 2)) * ε := by dsimp [x0]; ring
    rw [hx0_eq]
    exact hpre_pair (-1 / 2) le_rfl (by norm_num) (hx0_eq ▸ ⟨hx0_mem.1, hx0_mem.2.trans_le hu.2⟩)
  have hw1 : lowerMechWord (m - 1) (1 - y0) x1 = w' :=
    hpre_pair (1 / 2) (by norm_num) le_rfl ⟨hx1_mem.1, hx1_mem.2.trans_le hu.2⟩
  have hb_eq : (m - 1) - w'.countTrue = b := b_of_yasutomiSplitWord hm hq0 hq1
  have hlast0 : lowerMechSeq (1 - y0) x0 (m - 1) = false := by
    rw [Bool.eq_false_iff, ne_eq,
      lowerMechSeq_last_eq_true_iff hm ⟨hx0_mem.1, hx0_mem.2.trans_le hu.2⟩ hy0_Icc hw0, hb_eq]
    dsimp [x0, y0]; linarith
  have hlast1 : lowerMechSeq (1 - y0) x1 (m - 1) = true := by
    rw [lowerMechSeq_last_eq_true_iff hm ⟨hx1_mem.1, hx1_mem.2.trans_le hu.2⟩ hy0_Icc hw1, hb_eq]
    dsimp [x1, y0]; linarith
  have hp0 : (x0, 1 - y0) ∈ W := ⟨hx0_mem, ⟨by linarith [hy0_mem.2], by linarith [hy0_mem.1]⟩⟩
  have hp1 : (x1, 1 - y0) ∈ W := ⟨hx1_mem, ⟨by linarith [hy0_mem.2], by linarith [hy0_mem.1]⟩⟩
  rw [Finset.mem_filter]
  refine ⟨(mem_balancedWordsInRegion_of_subset hWsub).mpr ⟨(x0, 1 - y0), hp0, hw0⟩,
    (mem_balancedWordsInRegion_of_subset hWsub).mpr ⟨(x0, 1 - y0), hp0,
      by rw [lowerMechWord_eq_append_last hm, hw0, hlast0]⟩,
    (mem_balancedWordsInRegion_of_subset hWsub).mpr ⟨(x1, 1 - y0), hp1,
      by rw [lowerMechWord_eq_append_last hm, hw1, hlast1]⟩⟩

private lemma exists_farey_of_mem_splitWords {m : ℕ} (hm : 1 ≤ m) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1) {w' : List Bool}
    (hw' : w' ∈ (balancedWordsInRegion (m - 1)
        (Set.Ico (0 : ℝ) u ×ˢ Set.Icc (1 - t) 1)).filter fun w' ↦
      w' ++ [false] ∈ balancedWordsInRegion m (Set.Ico (0 : ℝ) u ×ˢ Set.Icc (1 - t) 1) ∧
        w' ++ [true] ∈ balancedWordsInRegion m (Set.Ico (0 : ℝ) u ×ˢ Set.Icc (1 - t) 1)) :
    ∃ q ∈ (Rat.fareyHalfOpenFinset m).filter (fun q : ℚ ↦
        (q : ℝ) < t ∧ Int.fract ((m : ℝ) * (q : ℝ)) < u),
      yasutomiSplitWord m q = w' := by
  have hWsub := box_subset_unitSquare ht hu
  rcases Finset.mem_filter.mp hw' with ⟨hw'mem, hwf, hwt⟩
  have hw'_len : w'.length = m - 1 :=
    (mem_balancedWords_iff.mp (mem_balancedWordsInRegion.mp hw'mem).1).1
  obtain ⟨⟨x0, α0⟩, ⟨hx0u, hα0t⟩, h0eq⟩ := (mem_balancedWordsInRegion_of_subset hWsub).mp hwf
  obtain ⟨⟨x1, α1⟩, ⟨hx1u, hα1t⟩, h1eq⟩ := (mem_balancedWordsInRegion_of_subset hWsub).mp hwt
  set y0 : ℝ := 1 - α0
  set y1 : ℝ := 1 - α1
  have hy0_t : y0 ∈ Set.Icc (0 : ℝ) t := ⟨by linarith [hα0t.2], by linarith [hα0t.1]⟩
  have hy1_t : y1 ∈ Set.Icc (0 : ℝ) t := ⟨by linarith [hα1t.2], by linarith [hα1t.1]⟩
  have hx0_1 : x0 ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0u.1, hx0u.2.trans_le hu.2⟩
  have hx1_1 : x1 ∈ Set.Ico (0 : ℝ) 1 := ⟨hx1u.1, hx1u.2.trans_le hu.2⟩
  have hsplit_ext : ∀ (x α : ℝ) (bit : Bool), lowerMechWord m α x = w' ++ [bit] →
      lowerMechWord (m - 1) (1 - (1 - α)) x = w' ∧ lowerMechSeq (1 - (1 - α)) x (m - 1) = bit := by
    intro x α bit heq
    have hpre : lowerMechWord (m - 1) α x = w' := by
      have h := congrArg (List.take (m - 1)) heq
      rwa [lowerMechWord_eq_append_last hm, List.take_left' (by simp),
        List.take_left' hw'_len] at h
    rw [lowerMechWord_eq_append_last hm, hpre] at heq
    have hbit : lowerMechSeq α x (m - 1) = bit := by simpa using List.append_inj_right' heq rfl
    simpa [sub_sub_cancel] using And.intro hpre hbit
  obtain ⟨hw0_pre, h0_last⟩ := hsplit_ext x0 α0 false h0eq
  obtain ⟨hw1_pre, h1_last⟩ := hsplit_ext x1 α1 true h1eq
  set b : ℕ := (m - 1) - w'.countTrue
  have h0_lt : x0 < (m : ℝ) * y0 - (b : ℝ) := by
    by_contra hge
    have h := (lowerMechSeq_last_eq_true_iff hm hx0_1 ⟨hy0_t.1, hy0_t.2.trans ht.2⟩ hw0_pre).mpr
      (not_lt.mp hge)
    rw [h0_last] at h; exact Bool.false_ne_true h
  have h1_ge : (m : ℝ) * y1 - (b : ℝ) ≤ x1 :=
    (lowerMechSeq_last_eq_true_iff hm hx1_1 ⟨hy1_t.1, hy1_t.2.trans ht.2⟩ hw1_pre).mp h1_last
  have hcell_of : ∀ (x y : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      lowerMechWord (m - 1) (1 - y) x = w' →
      ∀ k ∈ Finset.range m,
        (k : ℝ) * y - ((k - (w'.take k).countTrue : ℕ) : ℝ) ≤ x ∧
          x < (k : ℝ) * y - ((k - (w'.take k).countTrue : ℕ) : ℝ) + 1 := by
    intro x y hx hy hpre k hk
    by_cases hk0 : k = 0
    · subst hk0; simpa using hx
    · exact ((lowerMechWord_eq_iff_cell hx hy).mp hpre).2 k
        (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
  have hcell0 := hcell_of x0 y0 hx0_1 ⟨hy0_t.1, hy0_t.2.trans ht.2⟩ hw0_pre
  have hcell1 := hcell_of x1 y1 hx1_1 ⟨hy1_t.1, hy1_t.2.trans ht.2⟩ hw1_pre
  set d0 : ℝ := (m : ℝ) * y0 - (b : ℝ) - x0
  set d1 : ℝ := x1 - ((m : ℝ) * y1 - (b : ℝ))
  have hd0 : 0 < d0 := by dsimp [d0]; linarith
  have hd1 : 0 ≤ d1 := by dsimp [d1]; linarith
  have hden_pos : 0 < d0 + d1 := by linarith
  set lam : ℝ := d1 / (d0 + d1)
  have hlam0 : 0 ≤ lam := div_nonneg hd1 hden_pos.le
  have h1mlam : 1 - lam = d0 / (d0 + d1) := by dsimp [lam]; field_simp [hden_pos.ne']; ring
  have h1mlam_pos : 0 < 1 - lam := h1mlam ▸ div_pos hd0 hden_pos
  set xm : ℝ := lam * x0 + (1 - lam) * x1
  set ym : ℝ := lam * y0 + (1 - lam) * y1
  have hxm_line : xm = (m : ℝ) * ym - (b : ℝ) := by
    have h1 : xm - ((m : ℝ) * ym - (b : ℝ)) = lam * (-d0) + (1 - lam) * d1 := by
      dsimp [xm, ym, d0, d1]; ring
    rw [h1mlam] at h1
    have h2 : lam * (-d0) + d0 / (d0 + d1) * d1 = 0 := by
      dsimp [lam]; field_simp [hden_pos.ne']; ring
    linarith
  have hxm_u : xm < u := by
    have h1 := mul_le_mul_of_nonneg_left hx0u.2.le hlam0
    have h2 := mul_lt_mul_of_pos_left hx1u.2 h1mlam_pos
    dsimp [xm]; linarith
  have hcellm : ∀ k ∈ Finset.range m,
      (k : ℝ) * ym - ((k - (w'.take k).countTrue : ℕ) : ℝ) ≤ xm ∧
        xm < (k : ℝ) * ym - ((k - (w'.take k).countTrue : ℕ) : ℝ) + 1 := fun k hk ↦ by
    obtain ⟨h0a, h0b⟩ := hcell0 k hk
    obtain ⟨h1a, h1b⟩ := hcell1 k hk
    exact ⟨by have := mul_le_mul_of_nonneg_left h0a hlam0
              have := mul_le_mul_of_nonneg_left h1a h1mlam_pos.le
              dsimp [xm, ym]; linarith,
           by have := mul_le_mul_of_nonneg_left h0b.le hlam0
              have := mul_lt_mul_of_pos_left h1b h1mlam_pos
              dsimp [xm, ym]; linarith⟩
  set S_img := (Finset.range m).image fun k ↦
    ((b : ℝ) - ((k - (w'.take k).countTrue : ℕ) : ℝ)) / ((m - k : ℕ) : ℝ)
  have hS_ne : S_img.Nonempty :=
    Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr (by omega))
  set ys : ℝ := S_img.max' hS_ne
  rcases Finset.mem_image.mp (Finset.max'_mem S_img hS_ne) with ⟨ks, hks, hks_eq⟩
  have hks_lt : ks < m := Finset.mem_range.mp hks
  set q : ℚ := (((b : ℤ) - ((ks - (w'.take ks).countTrue : ℕ) : ℤ) : ℤ) : ℚ) /
    ((m - ks : ℕ) : ℚ)
  have hq_cast : (q : ℝ) = ys := by
    dsimp only [ys]
    rw [← hks_eq]
    simp only [q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    push_cast; rfl
  have hbm_le_ys : (b : ℝ) / (m : ℝ) ≤ ys := Finset.le_max' S_img _
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)
  have hys_nn : 0 ≤ ys := le_trans (by positivity) hbm_le_ys
  have hys_lt_y0 : ys < y0 := (Finset.max'_lt_iff S_img hS_ne).mpr fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    have hkm : k < m := Finset.mem_range.mp hk
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega)), Nat.cast_sub hkm.le]
    linarith [(hcell0 k hk).1, h0_lt]
  have hys_le_ym : ys ≤ ym := Finset.max'_le S_img hS_ne _ fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    have hkm : k < m := Finset.mem_range.mp hk
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega)), Nat.cast_sub hkm.le]
    linarith [(hcellm k hk).1, hxm_line]
  have hys_lt_t : ys < t := lt_of_lt_of_le hys_lt_y0 hy0_t.2
  have hys_lt_1 : ys < 1 := lt_of_lt_of_le hys_lt_t ht.2
  set xs : ℝ := (m : ℝ) * ys - (b : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hxs_nn : 0 ≤ xs := by have := (div_le_iff₀ hmR).mp hbm_le_ys; dsimp [xs]; linarith
  have hxs_u : xs < u := by
    have hle : xs ≤ xm := by
      dsimp [xs]; rw [hxm_line]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hys_le_ym hmR.le) _
    exact lt_of_le_of_lt hle hxm_u
  have hxs_1 : xs < 1 := lt_of_lt_of_le hxs_u hu.2
  have hfr_eq : Int.fract ((m : ℝ) * (q : ℝ)) = xs := by
    rw [hq_cast, Int.fract]
    have hfl : ⌊(m : ℝ) * ys⌋ = (b : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; dsimp [xs] at hxs_nn; linarith,
        by push_cast; dsimp [xs] at hxs_1; linarith⟩
    rw [hfl]; dsimp [xs]; simp
  refine ⟨q, Finset.mem_filter.mpr ⟨Rat.mem_fareyHalfOpenFinset.mpr
    ⟨⟨by exact_mod_cast (hq_cast.symm ▸ hys_nn), by exact_mod_cast (hq_cast.symm ▸ hys_lt_1)⟩,
      (rat_den_div_le _ (by omega : 0 < m - ks)).trans (Nat.sub_le m ks)⟩,
    hq_cast.symm ▸ hys_lt_t, hfr_eq.symm ▸ hxs_u⟩, ?_⟩
  rw [yasutomiSplitWord, hfr_eq, hq_cast,
    lowerMechWord_eq_iff_cell ⟨hxs_nn, hxs_1⟩ ⟨hys_nn, hys_lt_1.le⟩]
  refine ⟨hw'_len, fun k hk ↦ ?_⟩
  have hkr : k ∈ Finset.range m := Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hkm : k < m := Finset.mem_range.mp hkr
  have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmk_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm.le
  constructor
  · have hle : ((b : ℝ) - ((k - (w'.take k).countTrue : ℕ) : ℝ)) / ((m - k : ℕ) : ℝ) ≤ ys :=
      Finset.le_max' S_img _ (Finset.mem_image.mpr ⟨k, hkr, rfl⟩)
    rw [div_le_iff₀ hmk_pos, hmk_cast] at hle
    dsimp [xs]; linarith
  · have h1 := mul_le_mul_of_nonneg_left hys_le_ym hmk_pos.le
    rw [hmk_cast] at h1
    have h2 := (hcellm k hkr).2
    dsimp [xs]; linarith

/-- **Yasutomi step recurrence**: for every `1 ≤ m`, `t ∈ [0, 1]`, and `u ∈ (0, 1]`,
`balancedBoxCount m t u = balancedBoxCount (m - 1) t u + coprimeFracSumStrict m t u`. -/
theorem balancedBoxCount_step {m : ℕ} (hm : 1 ≤ m) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    balancedBoxCount m t u = balancedBoxCount (m - 1) t u + coprimeFracSumStrict m t u := by
  rw [balancedBoxCount_def, balancedBoxCount_def,
    card_balancedWordsInRegion_step_eq hm (box_subset_unitSquare ht hu),
    ← card_fareyHalfOpenFinset_filter_lt_fract]
  congr 1
  refine (Finset.card_bij (fun q _ ↦ yasutomiSplitWord m q)
    (fun q hq ↦ yasutomiSplitWord_mem_splitWords hm ht hu hq)
    (fun q₁ h₁ q₂ h₂ heq ↦ ?_)
    (fun w' hw' ↦ by
      obtain ⟨q, hq, heq⟩ := exists_farey_of_mem_splitWords hm ht hu hw'
      exact ⟨q, hq, heq⟩)).symm
  have h1 := minSplitY_yasutomiSplitWord hm (Finset.mem_filter.mp h₁).1
  have h2 := minSplitY_yasutomiSplitWord hm (Finset.mem_filter.mp h₂).1
  rw [heq] at h1
  exact Rat.cast_injective (h1.symm.trans h2)

/-- Successor form of the Yasutomi step recurrence for all `m : ℕ`, `t ∈ [0, 1]`, `u ∈ (0, 1]`. -/
theorem balancedBoxCount_succ (m : ℕ) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    balancedBoxCount (m + 1) t u =
      balancedBoxCount m t u + coprimeFracSumStrict (m + 1) t u := by
  simpa using balancedBoxCount_step (Nat.succ_pos m) ht hu

end CellAndRecurrence

/-! ### Section 4: Exact Box-Counting Formulas, Total Count, and Error Bound -/

section MainCountingTheorems

/-- **Theorem 1 (repaired strict identity, `BalancedWords4.tex:81-95`)**: for all `n : ℕ`,
`t ∈ [0, 1]`, and `u ∈ (0, 1]`, `B(n, t, u) = 1 + ∑ m ∈ Icc 1 n, coprimeFracSumStrict m t u`. -/
theorem balancedBoxCount_eq_one_add_sum_strict (n : ℕ) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    balancedBoxCount n t u = 1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSumStrict m t u := by
  induction n with
  | zero => simp [balancedBoxCount_zero ht hu]
  | succ n ih =>
    rw [balancedBoxCount_succ n ht hu, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    change 1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSumStrict m t u +
        coprimeFracSumStrict (n + 1) t u =
      1 + (∑ m ∈ Finset.Icc 1 n, coprimeFracSumStrict m t u + coprimeFracSumStrict (n + 1) t u)
    omega

/-- **Theorem 1 off Farey fractions of denominator `≤ n` (`BalancedWords4.tex:81-95`)**: if
`t ∈ [0, 1]`, `u ∈ (0, 1]`, and `t` is not equal to any reduced fraction `i / j` with
`0 ≤ i < j ≤ n`, then `B(n, t, u) = 1 + ∑ m ∈ Icc 1 n, A(m, t, u)`. -/
theorem balancedBoxCount_eq_one_add_sum_of_not_farey (n : ℕ) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1)
    (hnot : ∀ j ∈ Finset.Icc 1 n, ∀ i < j, Nat.Coprime i j → (i : ℝ) / (j : ℝ) ≠ t) :
    balancedBoxCount n t u = 1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u := by
  rw [balancedBoxCount_eq_one_add_sum_strict n ht hu]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦
    coprimeFracSumStrict_eq_coprimeFracSum fun j hj i hij hcop ↦
      hnot j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hm).2⟩) i hij hcop

/-- **Theorem 1 at `t = 1` (`BalancedWords4.tex:81-95`)**: for `u ∈ (0, 1]`,
`B(n, 1, u) = 1 + ∑ m ∈ Icc 1 n, A(m, 1, u)` unconditionally. -/
theorem balancedBoxCount_one_eq_one_add_sum (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    balancedBoxCount n 1 u = 1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m 1 u := by
  rw [balancedBoxCount_eq_one_add_sum_strict n ⟨zero_le_one, le_rfl⟩ hu]
  simp

/-- **Theorem 1 for irrational slope (`BalancedWords4.tex:81-95`)**: for any irrational
`t ∈ [0, 1]` and `u ∈ (0, 1]`, `B(n, t, u) = 1 + ∑ m ∈ Icc 1 n, A(m, t, u)` for every `n : ℕ`. -/
theorem balancedBoxCount_eq_one_add_sum_of_irrational (n : ℕ) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hirr : Irrational t) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    balancedBoxCount n t u = 1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u :=
  balancedBoxCount_eq_one_add_sum_of_not_farey n ht hu fun j _ i _ _ heq ↦
    hirr.ne_rat ((i : ℚ) / (j : ℚ)) (by simpa using heq.symm)

/-- **Eq. (1) (`BalancedWords4.tex:68-71`)**: total balanced-word box count at `t = 1, u = 1`:
`B(n, 1, 1) = 1 + ∑ k ∈ Icc 1 n, (n + 1 - k) * φ(k)`. -/
theorem balancedBoxCount_one_one (n : ℕ) :
    balancedBoxCount n 1 1 = 1 + ∑ k ∈ Finset.Icc 1 n, (n + 1 - k) * Nat.totient k := by
  rw [balancedBoxCount_one_eq_one_add_sum n ⟨zero_lt_one, le_rfl⟩]
  simp_rw [coprimeFracSum_one_one]
  exact one_add_sum_totientSummatory n

/-- **Eq. (1) (`BalancedWords4.tex:68-71`)**: exact formula for the number of balanced binary words
of length `n`: `#(balancedWords n) = 1 + ∑ k ∈ Icc 1 n, (n + 1 - k) * φ(k)`. -/
theorem card_balancedWords (n : ℕ) :
    (balancedWords n).card = 1 + ∑ k ∈ Finset.Icc 1 n, (n + 1 - k) * Nat.totient k := by
  rw [← balancedBoxCount_one_one_eq_card_balancedWords, balancedBoxCount_one_one]

/-- **Universal error bound for Theorem 1 (`BalancedWords4.tex:81-95`)**: for all `n : ℕ`,
`t ∈ [0, 1]`, and `u ∈ (0, 1]`, `|B(n, t, u) - (1 + ∑ m ∈ Icc 1 n, A(m, t, u))| ≤ n`. -/
theorem abs_balancedBoxCount_sub_one_add_sum_le (n : ℕ) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    |(balancedBoxCount n t u : ℝ) -
        (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t u : ℝ))| ≤ (n : ℝ) := by
  rw [balancedBoxCount_eq_one_add_sum_strict n ht hu]
  have hlo : ∑ m ∈ Finset.Icc 1 n, coprimeFracSumStrict m t u ≤
      ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u :=
    Finset.sum_le_sum fun m _ ↦ coprimeFracSumStrict_le_coprimeFracSum m t u
  have hhi : ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u ≤
      ∑ m ∈ Finset.Icc 1 n, coprimeFracSumStrict m t u + n := by
    calc ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u
        ≤ ∑ m ∈ Finset.Icc 1 n, (coprimeFracSumStrict m t u + 1) :=
          Finset.sum_le_sum fun m _ ↦ coprimeFracSum_le_coprimeFracSumStrict_add_one m t u
      _ = ∑ m ∈ Finset.Icc 1 n, coprimeFracSumStrict m t u + n := by
          rw [Finset.sum_add_distrib]; simp
  have hloR : (∑ m ∈ Finset.Icc 1 n, (coprimeFracSumStrict m t u : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t u : ℝ) := by exact_mod_cast hlo
  have hhiR : (∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t u : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 n, (coprimeFracSumStrict m t u : ℝ) + (n : ℝ) := by exact_mod_cast hhi
  push_cast; rw [abs_le]; exact ⟨by linarith, by linarith⟩

end MainCountingTheorems

/-! ### Section 5: Worked Numerical Example and Boundary-Convention Counterexamples -/

section ExamplesAndCounterexamples

private lemma coprimeFracSum_example_eq (m : ℕ) :
    coprimeFracSum m (7 / 10 : ℝ) (59 / 100 : ℝ) =
      ∑ j ∈ Finset.Icc 1 m,
        ((Finset.range j).filter fun i ↦
          Nat.Coprime i j ∧ i * 10 ≤ 7 * j ∧ (m * i % j) * 100 < 59 * j).card := by
  simpa using coprimeFracSum_rat m 7 10 59 100 (by decide) (by decide)

private lemma not_farey_seven_tenths {n : ℕ} (hn : n ≤ 8) :
    ∀ j ∈ Finset.Icc 1 n, ∀ i < j, Nat.Coprime i j → (i : ℝ) / (j : ℝ) ≠ (7 / 10 : ℝ) := by
  intro j hj i _ _ heq
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ 8 := (Finset.mem_Icc.mp hj).2.trans hn
  have hcrossR : (i : ℝ) * 10 = 7 * (j : ℝ) := by
    have := (div_eq_div_iff (Nat.cast_pos.mpr hj1).ne' (by norm_num : (10 : ℝ) ≠ 0)).mp heq
    linarith
  have hcross : i * 10 = 7 * j := by exact_mod_cast hcrossR
  omega

/-- **Example 5 (`BalancedWords4.tex:290-303`)**: worked numerical values of `A(m, 7/10, 59/100)`
for `m = 1, ..., 8`: `[1, 2, 4, 4, 7, 8, 10, 13]`. -/
theorem coprimeFracSum_example :
    (List.range 8).map (fun k ↦ coprimeFracSum (k + 1) (7 / 10 : ℝ) (59 / 100 : ℝ)) =
      [1, 2, 4, 4, 7, 8, 10, 13] := by
  simp only [coprimeFracSum_example_eq]; decide

/-- **Example 5 (`BalancedWords4.tex:290-303`)**: worked value `B(8, 7/10, 59/100) = 50`. -/
theorem balancedBoxCount_example :
    balancedBoxCount 8 (7 / 10 : ℝ) (59 / 100 : ℝ) = 50 := by
  rw [balancedBoxCount_eq_one_add_sum_of_not_farey 8 (by norm_num) (by norm_num)
    (not_farey_seven_tenths le_rfl)]
  simp only [coprimeFracSum_example_eq]; decide

/-- **Counterexample to non-strict `i/j ≤ t` in Theorem 1 (`BalancedWords4.tex:81-95`)**:
at `n = 2, t = 1/2, u = 1/2`, `B(2, 1/2, 1/2) = 3`, whereas
`1 + ∑ m ∈ Icc 1 2, A(m, 1/2, 1/2) = 4`. -/
theorem balancedBoxCount_two_half_half_ne :
    balancedBoxCount 2 (1 / 2 : ℝ) (1 / 2 : ℝ) = 3 ∧
      1 + ∑ m ∈ Finset.Icc 1 2, coprimeFracSum m (1 / 2 : ℝ) (1 / 2 : ℝ) = 4 := by
  have hs : ∀ m : ℕ, coprimeFracSumStrict m (1 / 2 : ℝ) (1 / 2 : ℝ) =
      ∑ j ∈ Finset.Icc 1 m, ((Finset.range j).filter fun i ↦
        Nat.Coprime i j ∧ i * 2 < 1 * j ∧ (m * i % j) * 2 < 1 * j).card := fun m ↦ by
    simpa using coprimeFracSumStrict_rat m 1 2 1 2 (by decide) (by decide)
  have hns : ∀ m : ℕ, coprimeFracSum m (1 / 2 : ℝ) (1 / 2 : ℝ) =
      ∑ j ∈ Finset.Icc 1 m, ((Finset.range j).filter fun i ↦
        Nat.Coprime i j ∧ i * 2 ≤ 1 * j ∧ (m * i % j) * 2 < 1 * j).card := fun m ↦ by
    simpa using coprimeFracSum_rat m 1 2 1 2 (by decide) (by decide)
  exact ⟨by rw [balancedBoxCount_eq_one_add_sum_strict 2 (by norm_num) (by norm_num)]
            simp only [hs]; decide,
         by simp only [hns]; decide⟩

/-- **Counterexample to non-strict `i/j ≤ t` in Theorem 1 (`BalancedWords4.tex:81-95`)**:
at `n = 1, t = 0, u = 1/2`, `B(1, 0, 1/2) = 1`, whereas
`1 + ∑ m ∈ Icc 1 1, A(m, 0, 1/2) = 2`. -/
theorem balancedBoxCount_one_zero_half_ne :
    balancedBoxCount 1 (0 : ℝ) (1 / 2 : ℝ) = 1 ∧
      1 + ∑ m ∈ Finset.Icc 1 1, coprimeFracSum m (0 : ℝ) (1 / 2 : ℝ) = 2 := by
  have hs : ∀ m : ℕ, coprimeFracSumStrict m (0 : ℝ) (1 / 2 : ℝ) =
      ∑ j ∈ Finset.Icc 1 m, ((Finset.range j).filter fun i ↦
        Nat.Coprime i j ∧ i * 1 < 0 * j ∧ (m * i % j) * 2 < 1 * j).card := fun m ↦ by
    simpa using coprimeFracSumStrict_rat m 0 1 1 2 (by decide) (by decide)
  have hns : ∀ m : ℕ, coprimeFracSum m (0 : ℝ) (1 / 2 : ℝ) =
      ∑ j ∈ Finset.Icc 1 m, ((Finset.range j).filter fun i ↦
        Nat.Coprime i j ∧ i * 1 ≤ 0 * j ∧ (m * i % j) * 2 < 1 * j).card := fun m ↦ by
    simpa using coprimeFracSum_rat m 0 1 1 2 (by decide) (by decide)
  exact ⟨by rw [balancedBoxCount_eq_one_add_sum_strict 1 (by norm_num) (by norm_num)]
            simp only [hs]; decide,
         by simp only [hns]; decide⟩

/-- The finite set of balanced binary words of length `n` realized by the 1-indexed shifted coding
`(s_k(1 - α, ρ))_{k=1}^n = lowerMechWordShift n (1 - p.2) p.1` for `p = (ρ, α) ∈ W`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def balancedWordsInRegionShift (n : ℕ) (W : Set (ℝ × ℝ)) : Finset (List Bool) :=
  have := Classical.propDecidable
  (balancedWords n).filter fun w ↦ ∃ p ∈ W, lowerMechWordShift n (1 - p.2) p.1 = w

/-- Definitional unfolding of `Papers.arxiv_2103_13619.balancedWordsInRegionShift`. -/
theorem balancedWordsInRegionShift_def (n : ℕ) (W : Set (ℝ × ℝ)) :
    balancedWordsInRegionShift n W =
      have := Classical.propDecidable
      (balancedWords n).filter fun w ↦ ∃ p ∈ W, lowerMechWordShift n (1 - p.2) p.1 = w := rfl

/-- Membership characterization for `Papers.arxiv_2103_13619.balancedWordsInRegionShift`. -/
@[simp, grind =]
theorem mem_balancedWordsInRegionShift {n : ℕ} {W : Set (ℝ × ℝ)} {w : List Bool} :
    w ∈ balancedWordsInRegionShift n W ↔
      w ∈ balancedWords n ∧ ∃ p ∈ W, lowerMechWordShift n (1 - p.2) p.1 = w := by
  classical
  rw [balancedWordsInRegionShift_def, Finset.mem_filter]

private lemma mem_shifted_four (ρ α : ℝ) (f₁ f₂ f₃ f₄ f₅ : ℤ) {w : List Bool}
    (h : ρ ∈ Set.Ico (0 : ℝ) (59 / 100) ∧ α ∈ Set.Icc (1 - 7 / 10 : ℝ) 1 ∧
      ((f₁ : ℝ) ≤ (1 - α) * 1 + ρ ∧ (1 - α) * 1 + ρ < (f₁ : ℝ) + 1) ∧
      ((f₂ : ℝ) ≤ (1 - α) * 2 + ρ ∧ (1 - α) * 2 + ρ < (f₂ : ℝ) + 1) ∧
      ((f₃ : ℝ) ≤ (1 - α) * 3 + ρ ∧ (1 - α) * 3 + ρ < (f₃ : ℝ) + 1) ∧
      ((f₄ : ℝ) ≤ (1 - α) * 4 + ρ ∧ (1 - α) * 4 + ρ < (f₄ : ℝ) + 1) ∧
      ((f₅ : ℝ) ≤ (1 - α) * 5 + ρ ∧ (1 - α) * 5 + ρ < (f₅ : ℝ) + 1))
    (hw : [decide (f₂ - f₁ = 1), decide (f₃ - f₂ = 1), decide (f₄ - f₃ = 1),
      decide (f₅ - f₄ = 1)] = w) :
    ∃ p ∈ Set.Ico (0 : ℝ) (59 / 100) ×ˢ Set.Icc (1 - 7 / 10 : ℝ) 1,
      lowerMechWordShift 4 (1 - p.2) p.1 = w := by
  rcases h with ⟨hρ, hα, h1, h2, h3, h4, h5⟩
  refine ⟨(ρ, α), ⟨hρ, hα⟩, ?_⟩
  rw [← hw, lowerMechWordShift_def]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, zero_add,
    Nat.reduceAdd, lowerMechSeq_apply, lowerMechInt_def]
  have hf1 : ⌊(1 - α) * ((1 : ℕ) : ℝ) + ρ⌋ = f₁ := by simpa using Int.floor_eq_iff.mpr h1
  have hf2 : ⌊(1 - α) * ((2 : ℕ) : ℝ) + ρ⌋ = f₂ := by simpa using Int.floor_eq_iff.mpr h2
  have hf3 : ⌊(1 - α) * ((3 : ℕ) : ℝ) + ρ⌋ = f₃ := by simpa using Int.floor_eq_iff.mpr h3
  have hf4 : ⌊(1 - α) * ((4 : ℕ) : ℝ) + ρ⌋ = f₄ := by simpa using Int.floor_eq_iff.mpr h4
  have hf5 : ⌊(1 - α) * ((5 : ℕ) : ℝ) + ρ⌋ = f₅ := by simpa using Int.floor_eq_iff.mpr h5
  rw [hf1, hf2, hf3, hf4, hf5]

/-- **Counterexample for the 1-indexed `(s_k(1 - α, ρ))_{k=1}^m` coding
(`BalancedWords4.tex:195`)**: at `m = 4`, `t = 7/10`, `u = 59/100`, the shifted map produces `13`
balanced words on `[0, 59/100) × [1 - 7/10, 1]`, whereas `B(4, 7/10, 59/100) = 12`. -/
theorem balancedBoxCount_shifted_example_ne :
    (balancedWordsInRegionShift 4
        (Set.Ico (0 : ℝ) (59 / 100) ×ˢ Set.Icc (1 - 7 / 10 : ℝ) 1)).card = 13 ∧
      balancedBoxCount 4 (7 / 10 : ℝ) (59 / 100 : ℝ) = 12 := by
  constructor
  · set W := Set.Ico (0 : ℝ) (59 / 100) ×ˢ Set.Icc (1 - 7 / 10 : ℝ) 1
    have hset : balancedWordsInRegionShift 4 W =
        (balancedWords 4).erase [true, true, true, true] := by
      ext w
      rw [mem_balancedWordsInRegionShift, Finset.mem_erase]
      constructor
      · rintro ⟨hw, ⟨ρ, α⟩, ⟨_, hα⟩, hshift⟩
        refine ⟨?_, hw⟩
        rintro rfl
        have hβ : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have hslice : lowerMechWordShift 4 (1 - α) ρ =
            InfiniteWord.infSlice (lowerMechSeq (1 - α) ρ) 1 4 := by
          refine List.ext_getElem (by simp [lowerMechWordShift_def]) fun r hr _ ↦ ?_
          simp only [lowerMechWordShift_def, List.getElem_ofFn, InfiniteWord.getElem_infSlice]
          congr 1; omega
        have hcnt := countTrue_infSlice_lowerMechSeq hβ ρ 1 4
        rw [← hslice, hshift] at hcnt
        have hfour : (([true, true, true, true] : List Bool).countTrue : ℤ) = 4 := by decide
        rw [hfour] at hcnt
        have hle4 : (4 : ℝ) = (⌊(1 - α) * 5 + ρ⌋ : ℝ) - (⌊(1 - α) + ρ⌋ : ℝ) := by
          have h : (4 : ℝ) = (⌊(1 - α) * ((1 + 4 : ℕ) : ℝ) + ρ⌋ : ℝ) -
              (⌊(1 - α) * ((1 : ℕ) : ℝ) + ρ⌋ : ℝ) := by exact_mod_cast hcnt
          simpa [Nat.cast_add] using h
        have h1 := Int.floor_le ((1 - α) * 5 + ρ)
        have h2 := Int.lt_floor_add_one ((1 - α) + ρ)
        linarith [hα.1]
      · rintro ⟨hne, hw⟩
        refine ⟨hw, ?_⟩
        have heq : (balancedWords 4).erase [true, true, true, true] =
            {[false, false, false, false], [false, false, false, true],
              [false, false, true, false], [false, true, false, false],
              [false, true, false, true], [false, true, true, false],
              [false, true, true, true], [true, false, false, false],
              [true, false, false, true], [true, false, true, false],
              [true, false, true, true], [true, true, false, true],
              [true, true, true, false]} := by decide
        have hmem_list := Finset.mem_erase.mpr ⟨hne, hw⟩
        rw [heq] at hmem_list
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_list
        rcases hmem_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl
        · exact mem_shifted_four 0 (81 / 100) 0 0 0 0 0 (by norm_num) rfl
        · exact mem_shifted_four 0 (19 / 25) 0 0 0 0 1 (by norm_num) rfl
        · exact mem_shifted_four (51 / 100) (51 / 100) 1 1 1 2 2 (by norm_num) rfl
        · exact mem_shifted_four (53 / 100) (51 / 100) 1 1 2 2 2 (by norm_num) rfl
        · exact mem_shifted_four (17 / 50) (17 / 50) 1 1 2 2 3 (by norm_num) rfl
        · exact mem_shifted_four (3 / 10) (3 / 10) 1 1 2 3 3 (by norm_num) rfl
        · exact mem_shifted_four (1 / 2) (3 / 10) 1 1 2 3 4 (by norm_num) rfl
        · exact mem_shifted_four (17 / 50) (67 / 100) 0 1 1 1 1 (by norm_num) rfl
        · exact mem_shifted_four (1 / 50) (51 / 100) 0 1 1 1 2 (by norm_num) rfl
        · exact mem_shifted_four 0 (41 / 100) 0 1 1 2 2 (by norm_num) rfl
        · exact mem_shifted_four 0 (17 / 50) 0 1 1 2 3 (by norm_num) rfl
        · exact mem_shifted_four 0 (3 / 10) 0 1 2 2 3 (by norm_num) rfl
        · exact mem_shifted_four (1 / 5) (3 / 10) 0 1 2 3 3 (by norm_num) rfl
    rw [hset]; decide
  · rw [balancedBoxCount_eq_one_add_sum_of_not_farey 4 (by norm_num) (by norm_num)
      (not_farey_seven_tenths (by decide))]
    simp only [coprimeFracSum_example_eq]; decide

/-- **Counterexample for the strict `0 ≤ c < ℓ` condition in Yasutomi's set `P(m)`
(`BalancedWords4.tex:253-256`)**: `(1 / 2 : ℝ) ∈ yasutomiQ 2 1 1`, yet no `b, ℓ, c : ℕ` with
`b < 2`, `ℓ < 2`, `c < ℓ` satisfies `((b : ℝ) - (c : ℝ)) / ((2 : ℝ) - (ℓ : ℝ)) = 1 / 2`. -/
theorem yasutomiP_strict_c_omits_half :
    (1 / 2 : ℝ) ∈ yasutomiQ 2 1 1 ∧
      ¬ ∃ b ℓ c : ℕ, b < 2 ∧ ℓ < 2 ∧ c < ℓ ∧
        ((b : ℝ) - (c : ℝ)) / ((2 : ℝ) - (ℓ : ℝ)) = 1 / 2 := by
  constructor
  · rw [yasutomiQ_def]
    refine ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
    have h : ((2 : ℕ) : ℝ) * ((1 / 2 : ℚ) : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
    rw [h, Int.fract_intCast]; norm_num
  · rintro ⟨b, ℓ, c, hb, hℓ, hcℓ, heq⟩
    obtain rfl : ℓ = 1 := by omega
    obtain rfl : c = 0 := by omega
    interval_cases b <;> norm_num at heq

end ExamplesAndCounterexamples

end Papers.arxiv_2103_13619
