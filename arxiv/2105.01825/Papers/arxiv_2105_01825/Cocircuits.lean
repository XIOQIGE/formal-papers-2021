module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph P. S. Kung, "Inconsequential results
   on the Merino-Welsh conjecture for Tutte polynomials", arXiv:2105.01825,
   https://arxiv.org/abs/2105.01825, DOI: https://doi.org/10.1016/j.aam.2025.102866. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.MerinoWelsh

/-!
# Cocircuit Lower Bounds for the Merino–Welsh Inequality

Formalizes the cocircuit characterizations, Lemma 3.2, and Theorem 3.1 (``) of
Section 3 (``) of Kung (`arXiv:2105.01825`), proving Theorem 3.1
unconditionally for finite matroids of arbitrary rank `r : ℕ` whose cocircuits all have size at
least `r + 1`, together with the corrected binomial identity of Lemma 3.2 (`1 ≤ r`, index
`\binom{r + j - 1}{j}`, `y = 2`), compiling counterexamples to the printed Lemma 3.2 discrepancies
and to the intermediate proof inequality `2^{n - 1} ≥ 2 \binom{n}{r}`, and non-vacuity and
sharpness witnesses. (Proposition 3.3 on loop conditions is formalized in
`Papers.arxiv_2105_01825.LoopBounds`.)

## Main declarations

- `Papers.arxiv_2105_01825.isCocircuit_iff_compl_isFlat_rk_add_one_eq_rank`,
  `Papers.arxiv_2105_01825.dual_loopless_iff_forall_not_singleton_isCocircuit`,
  `Papers.arxiv_2105_01825.dual_loopless_iff_forall_two_le_isCocircuit`: hyperplane–cocircuit
  characterization and isthmus-free matroids as matroids with no size-`1` cocircuits
  (`main.tex:191`).
- `Papers.arxiv_2105_01825.two_pow_sum_binom_eq`,
  `Papers.arxiv_2105_01825.int_two_pow_sum_binom_eq`,
  `Papers.arxiv_2105_01825.two_pow_sum_binom_four_example`: repaired Lemma 3.2 binomial identity
  for `1 ≤ r` and `y = 2`, plus the `r = 4` numerical example (`main.tex:209`).
- `Papers.arxiv_2105_01825.lemma_three_two_lhs_typo_counterexample`,
  `Papers.arxiv_2105_01825.lemma_three_two_variable_y_counterexample`: counterexamples to the
  two discrepancies in the printed Lemma 3.2.
- `Papers.arxiv_2105_01825.eval_zero_two_ge_pow_of_forall_isCocircuit`,
  `Papers.arxiv_2105_01825.merinoWelshIneq_of_forall_isCocircuit`: Theorem 3.1
  (``) for all `M.rank : ℕ`.
- `Papers.arxiv_2105_01825.cocircuits_proof_binom_counterexamples`: the seven positive-rank
  loopless coloopless pairs at which `unif r n` satisfies all hypotheses of Theorem 3.1 yet
  `2 ^ (n - 1) < 2 * Nat.choose n r`.
- `Papers.arxiv_2105_01825.unif_two_four_cocircuits_witness`,
  `Papers.arxiv_2105_01825.unif_three_six_cocircuits_witness`,
  `Papers.arxiv_2105_01825.sum_unif_two_four_zero_one_cocircuits_witness`,
  `Papers.arxiv_2105_01825.cocircuits_min_size_sharpness_witness`: non-vacuity and sharpness
  witnesses for Theorem 3.1.

## Source correspondence

In `main.tex` (Section 3, ``):
- Cocircuit flat-complement and isthmus-free characterizations (`main.tex:191`):
  `isCocircuit_iff_compl_isFlat_rk_add_one_eq_rank`,
  `dual_loopless_iff_forall_not_singleton_isCocircuit`,
  `dual_loopless_iff_forall_two_le_isCocircuit`.
- `` (Theorem 3.1, `main.tex:193–195`):
  `eval_zero_two_ge_pow_of_forall_isCocircuit`, `merinoWelshIneq_of_forall_isCocircuit`.
- Lemma 3.2 and `r = 4` example (`main.tex:199–210`): `two_pow_sum_binom_eq`,
  `int_two_pow_sum_binom_eq`, `two_pow_sum_binom_four_example`.
- High-`y`-degree Tutte expansion (`main.tex:212–216`):
  `Matroid.tuttePoly_eq_sum_y_pow_add_of_forall_isCocircuit` and
  `Matroid.aeval_sum_le_aeval_zero_left_of_forall_isCocircuit` (imported from
  `PaperLib.Combinatorics.Matroid.TutteEval`).

## Formalization Notes
- Lemma 3.2 (`main.tex:199–205`) prints `\binom{r - j - 1}{j}` instead of `\binom{r + j - 1}{j}`
  and leaves `y` uninstantiated on the left-hand side while equating to `2^{2r - 2}`.
- Theorem 3.1 holds as stated, but the intermediate inequality `2^{n - 1} ≥ 2 \binom{n}{r}` under
  `n ≥ 2r` (`main.tex:220`) fails at seven positive-rank loopless coloopless pairs realized by
  uniform matroids `unif r n`.
-/

public section

namespace Papers.arxiv_2105_01825

open Matroid Set Function

/-! ### 1. Cocircuit Characterizations via Flats and Isthmuses -/

section CocircuitCharacterization

variable {α : Type*} {M : Matroid α}

/-- In a finite-rank matroid `M`, `K` is a cocircuit if and only if `K` is the ground-set
complement `M.E \ F` of a flat `F` satisfying `M.rk F + 1 = M.rank`. -/
theorem isCocircuit_iff_compl_isFlat_rk_add_one_eq_rank [RankFinite M] {K : Set α} :
    M.IsCocircuit K ↔ ∃ F, M.IsFlat F ∧ M.rk F + 1 = M.rank ∧ K = M.E \ F := by
  rw [isCocircuit_iff_compl_isHyperplane, isHyperplane_iff_rk_add_one_eq_rank]
  constructor
  · rintro ⟨⟨hF, hrk⟩, hKE⟩
    exact ⟨M.E \ K, hF, hrk, (sdiff_sdiff_cancel_left hKE).symm⟩
  · rintro ⟨F, hF, hrk, rfl⟩
    rw [sdiff_sdiff_cancel_left hF.subset_ground]
    exact ⟨⟨hF, hrk⟩, sdiff_subset⟩

/-- A matroid `M` is coloopless (`M✶.Loopless`) if and only if no singleton `{e}` is a
cocircuit of `M`. -/
theorem dual_loopless_iff_forall_not_singleton_isCocircuit :
    M✶.Loopless ↔ ∀ e : α, ¬ M.IsCocircuit {e} := by
  rw [loopless_iff_forall_not_isLoop]
  refine ⟨fun h e hK ↦ h e (hK.subset_ground rfl) (singleton_isCircuit.mp hK), fun h e _ hl ↦
    h e (singleton_isCircuit.mpr hl)⟩

/-- A finite matroid `M` is coloopless (`M✶.Loopless`) if and only if every cocircuit of `M`
has at least `2` elements. -/
theorem dual_loopless_iff_forall_two_le_isCocircuit [M.Finite] :
    M✶.Loopless ↔ ∀ K : Set α, M.IsCocircuit K → 2 ≤ K.ncard := by
  rw [loopless_iff_forall_isCircuit]
  constructor
  · intro h K hK
    have hnt : K.Nontrivial := h K hK
    have hfin : K.Finite := M.set_finite K hK.subset_ground
    have hlt : 1 < K.encard := one_lt_encard_iff_nontrivial.mpr hnt
    rw [← hfin.cast_ncard_eq, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_lt] at hlt
    exact hlt
  · intro h K hK
    have hle := h K hK
    have hfin : K.Finite := M.set_finite K hK.subset_ground
    refine one_lt_encard_iff_nontrivial.mp ?_
    rw [← hfin.cast_ncard_eq, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_lt]
    omega

end CocircuitCharacterization

/-! ### 2. Lemma 3.2 Binomial Identity and Printed-Statement Counterexamples -/

section LemmaThreeTwo

private def binomPow2Sum (a b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (b + 1), Nat.choose (a + j) j * 2 ^ (b - j)

private lemma binomPow2Sum_zero_right (a : ℕ) : binomPow2Sum a 0 = 1 := by
  simp [binomPow2Sum]

private lemma binomPow2Sum_zero_left (b : ℕ) : binomPow2Sum 0 b = 2 ^ (b + 1) - 1 := by
  rw [binomPow2Sum]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ']
    have hrew : ∑ x ∈ Finset.range (b + 1),
        Nat.choose (0 + (x + 1)) (x + 1) * 2 ^ (b + 1 - (x + 1)) =
        ∑ j ∈ Finset.range (b + 1), Nat.choose (0 + j) j * 2 ^ (b - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.zero_add, Nat.choose_self]
      rw [show b + 1 - (j + 1) = b - j by omega]
    rw [hrew, ih]
    simp only [Nat.zero_add, Nat.choose_self, Nat.sub_zero, one_mul]
    have hp : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ' 2 (b + 1)]
    omega

private lemma binomPow2Sum_succ_succ (a b : ℕ) :
    binomPow2Sum (a + 1) (b + 1) = binomPow2Sum a (b + 1) + binomPow2Sum (a + 1) b := by
  rw [binomPow2Sum, Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.sub_zero, one_mul]
  have hpascal :
      ∑ k ∈ Finset.range (b + 1),
          Nat.choose (a + 1 + (k + 1)) (k + 1) * 2 ^ (b + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (b + 1), Nat.choose (a + 1 + k) (k + 1) * 2 ^ (b - k)) +
          ∑ k ∈ Finset.range (b + 1), Nat.choose (a + 1 + k) k * 2 ^ (b - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : Nat.choose (a + 1 + (k + 1)) (k + 1) =
        Nat.choose (a + 1 + k) (k + 1) + Nat.choose (a + 1 + k) k := by
      rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega, Nat.choose_succ_succ, add_comm]
    rw [hc, show b + 1 - (k + 1) = b - k by omega, add_mul]
  rw [hpascal]
  have hleft :
      2 ^ (b + 1) + ∑ k ∈ Finset.range (b + 1), Nat.choose (a + 1 + k) (k + 1) * 2 ^ (b - k) =
        binomPow2Sum a (b + 1) := by
    conv_rhs =>
      rw [binomPow2Sum, Finset.sum_range_succ', add_comm]
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.sub_zero, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show a + (k + 1) = a + 1 + k by omega, show b + 1 - (k + 1) = b - k by omega]
  have hright :
      ∑ k ∈ Finset.range (b + 1), Nat.choose (a + 1 + k) k * 2 ^ (b - k) =
        binomPow2Sum (a + 1) b := rfl
  calc
    (∑ k ∈ Finset.range (b + 1), Nat.choose (a + 1 + k) (k + 1) * 2 ^ (b - k)) +
        (∑ k ∈ Finset.range (b + 1), Nat.choose (a + 1 + k) k * 2 ^ (b - k)) +
        2 ^ (b + 1)
      = (2 ^ (b + 1) +
          ∑ k ∈ Finset.range (b + 1), Nat.choose (a + 1 + k) (k + 1) * 2 ^ (b - k)) +
          ∑ k ∈ Finset.range (b + 1), Nat.choose (a + 1 + k) k * 2 ^ (b - k) := by omega
    _ = binomPow2Sum a (b + 1) + binomPow2Sum (a + 1) b := by rw [hleft, hright]

private lemma binomPow2Sum_add_symm :
    ∀ s a b : ℕ, a + b = s → binomPow2Sum a b + binomPow2Sum b a = 2 ^ (a + b + 1) := by
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    simp [binomPow2Sum_zero_right]
  | succ s ih =>
    intro a b hab
    cases a with
    | zero =>
      rw [binomPow2Sum_zero_left, binomPow2Sum_zero_right]
      have hp : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
      simp only [Nat.zero_add]
      omega
    | succ a =>
      cases b with
      | zero =>
        rw [binomPow2Sum_zero_right, binomPow2Sum_zero_left]
        have hp : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
        simp only [Nat.add_zero]
        omega
      | succ b =>
        rw [binomPow2Sum_succ_succ, binomPow2Sum_succ_succ]
        have h1 := ih a (b + 1) (by omega)
        have h2 := ih (a + 1) b (by omega)
        rw [show a + (b + 1) + 1 = a + b + 2 by omega] at h1
        rw [show a + 1 + b + 1 = a + b + 2 by omega] at h2
        rw [show a + 1 + (b + 1) + 1 = (a + b + 2) + 1 by omega, pow_succ]
        omega

/-- Binomial identity (`ℕ` form): for every `r ≥ 1`,
`∑ j ∈ Finset.range r, Nat.choose (r + j - 1) j * 2 ^ (r - 1 - j) = 2 ^ (2 * r - 2)`. -/
theorem two_pow_sum_binom_eq {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range r, Nat.choose (r + j - 1) j * 2 ^ (r - 1 - j) = 2 ^ (2 * r - 2) := by
  have hsym := binomPow2Sum_add_symm (2 * (r - 1)) (r - 1) (r - 1) (by omega)
  have hsum : binomPow2Sum (r - 1) (r - 1) =
      ∑ j ∈ Finset.range r, Nat.choose (r + j - 1) j * 2 ^ (r - 1 - j) := by
    rw [binomPow2Sum, show r - 1 + 1 = r by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show r - 1 + j = r + j - 1 by omega]
  rw [hsum, show r - 1 + (r - 1) + 1 = (2 * r - 2) + 1 by omega, pow_succ] at hsym
  omega

/-- Binomial identity (`ℤ` form): for every `r ≥ 1`,
`∑ j ∈ Finset.range r, (Nat.choose (r + j - 1) j : ℤ) * (2 : ℤ) ^ (r - 1 - j) =
  (2 : ℤ) ^ (2 * r - 2)`. -/
theorem int_two_pow_sum_binom_eq {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range r, (Nat.choose (r + j - 1) j : ℤ) * (2 : ℤ) ^ (r - 1 - j) =
      (2 : ℤ) ^ (2 * r - 2) := by
  exact_mod_cast two_pow_sum_binom_eq hr

/-- Verification of the `r = 4` numerical evaluation:
`C(6, 3) · 2^0 + C(5, 2) · 2^1 + C(4, 1) · 2^2 + C(3, 0) · 2^3 = 64 = 2^6`. -/
theorem two_pow_sum_binom_four_example :
    ∑ j ∈ Finset.range 4, Nat.choose (4 + j - 1) j * 2 ^ (4 - 1 - j) = 64 ∧
      Nat.choose 6 3 * 2 ^ 0 + Nat.choose 5 2 * 2 ^ 1 + Nat.choose 4 1 * 2 ^ 2 +
        Nat.choose 3 0 * 2 ^ 3 = 64 ∧
      (64 : ℕ) = 2 ^ (2 * 4 - 2) :=
  ⟨two_pow_sum_binom_eq (r := 4) (by omega), by decide, by decide⟩

/-- Counterexample showing the downward-shifted `Nat.choose (r - j - 1) j` index does not sum to
`2 ^ (2 * r - 2)`: at `r = 2`, `∑ j ∈ Finset.range 2, C(2 - j - 1, j) * 2^(2 - 1 - j) = 2 ≠ 4`.
-/
theorem lemma_three_two_lhs_typo_counterexample :
    ∑ j ∈ Finset.range 2, Nat.choose (2 - j - 1) j * 2 ^ (2 - 1 - j) ≠ 2 ^ (2 * 2 - 2) := by
  decide

/-- Counterexample showing the binomial evaluation at `2 ^ (2 * r - 2)` requires `y = 2`: at
`r = 2, y = 1`, the sum equals `3 ≠ 4`. -/
theorem lemma_three_two_variable_y_counterexample :
    (∑ j ∈ Finset.range 2, (Nat.choose (2 + j - 1) j : ℤ) * (1 : ℤ) ^ (2 - 1 - j)) ≠
      (2 : ℤ) ^ (2 * 2 - 2) := by
  decide

end LemmaThreeTwo

/-! ### 3. Theorem 3.1 (``) and Binomial Counterexamples -/

section CocircuitsTheorem

/-- Binomial upper bound `2 * Nat.choose m r ≤ 2 ^ m` for every `m ≥ 1` and `r : ℕ`. -/
theorem two_mul_choose_le_two_pow {m r : ℕ} (hm : 1 ≤ m) :
    2 * Nat.choose m r ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction generalizing r with
  | base =>
    cases r with
    | zero => decide
    | succ r =>
      cases r with
      | zero => decide
      | succ r => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)]
  | succ m hm ih =>
    cases r with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one]
      have h2 : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    | succ r =>
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, mul_add, pow_succ]
      have h1 := ih (r := r)
      have h2 := ih (r := r + 1)
      omega

private lemma two_mul_choose_two_mul_le_two_pow {r : ℕ} (hr : 5 ≤ r) :
    2 * Nat.choose (2 * r) r ≤ 2 ^ (2 * r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hsplit : Nat.choose (2 * (r + 1)) (r + 1) =
        2 * Nat.choose (2 * r + 1) (r + 1) := by
      have hsym : Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 1) (r + 1) := by
        rw [← Nat.choose_symm (by omega : r ≤ 2 * r + 1)]
        congr 1
        omega
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
      ring
    have hsucc := Nat.add_one_mul_choose_eq (2 * r) r
    have hmul : (r + 1) * (2 * Nat.choose (2 * (r + 1)) (r + 1)) =
        2 * (2 * r + 1) * (2 * Nat.choose (2 * r) r) := by
      rw [hsplit]
      linarith
    have hstep : (r + 1) * (2 * Nat.choose (2 * (r + 1)) (r + 1)) ≤
        (r + 1) * 2 ^ (2 * (r + 1) - 1) := by
      rw [hmul]
      calc 2 * (2 * r + 1) * (2 * Nat.choose (2 * r) r)
          ≤ 2 * (2 * r + 1) * 2 ^ (2 * r - 1) := Nat.mul_le_mul_left _ ih
        _ ≤ 4 * (r + 1) * 2 ^ (2 * r - 1) := by
            refine Nat.mul_le_mul_right _ (by omega)
        _ = (r + 1) * (4 * 2 ^ (2 * r - 1)) := by ring
        _ = (r + 1) * 2 ^ (2 * (r + 1) - 1) := by
            rw [show 2 * (r + 1) - 1 = (2 * r - 1) + 2 by omega, pow_add]
            ring
    exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos r)

private lemma two_mul_choose_le_two_pow_sub_one_step {r n : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ n)
    (hn : 2 * Nat.choose n r ≤ 2 ^ (n - 1)) : 2 * Nat.choose (n + 1) r ≤ 2 ^ n := by
  have h1 := Nat.add_one_mul_choose_eq n (n - r)
  have hcs1 : Nat.choose n (n - r) = Nat.choose n r := Nat.choose_symm (by omega)
  have hcs2 : Nat.choose (n + 1) (n - r + 1) = Nat.choose (n + 1) r := by
    rw [show n - r + 1 = (n + 1) - r by omega]
    exact Nat.choose_symm (by omega)
  rw [hcs1, hcs2, show n - r + 1 = n + 1 - r by omega] at h1
  have hpos : 0 < n + 1 - r := by omega
  have hmul : (n + 1 - r) * (2 * Nat.choose (n + 1) r) ≤ (n + 1 - r) * 2 ^ n := by
    calc (n + 1 - r) * (2 * Nat.choose (n + 1) r)
        = (n + 1) * (2 * Nat.choose n r) := by linarith
      _ ≤ (n + 1) * 2 ^ (n - 1) := Nat.mul_le_mul_left _ hn
      _ ≤ 2 * (n + 1 - r) * 2 ^ (n - 1) := by
          refine Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1 - r) * (2 * 2 ^ (n - 1)) := by ring
      _ = (n + 1 - r) * 2 ^ n := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Upward propagation of `2 * Nat.choose n r ≤ 2 ^ (n - 1)` from a base value `n₀ ≥ 2r`. -/
theorem two_mul_choose_le_two_pow_sub_one_of_base {r n₀ n : ℕ} (hr : 1 ≤ r)
    (hn₀ : 2 * r ≤ n₀) (hbase : 2 * Nat.choose n₀ r ≤ 2 ^ (n₀ - 1)) (hle : n₀ ≤ n) :
    2 * Nat.choose n r ≤ 2 ^ (n - 1) := by
  induction n, hle using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    exact two_mul_choose_le_two_pow_sub_one_step hr (by omega) ih

private lemma two_mul_choose_le_two_pow_add_two_pow_sub_one {r n : ℕ} (hr : 1 ≤ r)
    (h2r : 2 * r ≤ n) : 2 * Nat.choose n r ≤ 2 ^ r + 2 ^ (n - 1) := by
  by_cases hr5 : 5 ≤ r
  · have h := two_mul_choose_le_two_pow_sub_one_of_base hr le_rfl
      (two_mul_choose_two_mul_le_two_pow hr5) h2r
    exact h.trans (Nat.le_add_left _ _)
  · have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · by_cases hn4 : 4 ≤ n
      · have h := two_mul_choose_le_two_pow_sub_one_of_base (by omega) (by omega : 2 * 1 ≤ 4)
          (by decide) hn4
        exact h.trans (Nat.le_add_left _ _)
      · have hn23 : n = 2 ∨ n = 3 := by omega
        rcases hn23 with rfl | rfl <;> decide
    · by_cases hn6 : 6 ≤ n
      · have h := two_mul_choose_le_two_pow_sub_one_of_base (by omega) (by omega : 2 * 2 ≤ 6)
          (by decide) hn6
        exact h.trans (Nat.le_add_left _ _)
      · have hn45 : n = 4 ∨ n = 5 := by omega
        rcases hn45 with rfl | rfl <;> decide
    · by_cases hn8 : 8 ≤ n
      · have h := two_mul_choose_le_two_pow_sub_one_of_base (by omega) (by omega : 2 * 3 ≤ 8)
          (by decide) hn8
        exact h.trans (Nat.le_add_left _ _)
      · have hn67 : n = 6 ∨ n = 7 := by omega
        rcases hn67 with rfl | rfl <;> decide
    · by_cases hn9 : 9 ≤ n
      · have h := two_mul_choose_le_two_pow_sub_one_of_base (by omega) (by omega : 2 * 4 ≤ 9)
          (by decide) hn9
        exact h.trans (Nat.le_add_left _ _)
      · have hn8 : n = 8 := by omega
        subst hn8
        decide

/-- **Cocircuit Lower Bound on `T_M(0, 2)`**: if `M` is finite, `1 ≤ M.rank`, and every cocircuit
of `M` has size at least `M.rank + 1`, then `2 * M.rank ≤ M.E.ncard` and
`(2 : ℤ) ^ (M.E.ncard - 1) ≤ MvPolynomial.eval ![0, 2] M.tuttePoly`. -/
theorem eval_zero_two_ge_pow_of_forall_isCocircuit {α : Type*} (M : Matroid α) [M.Finite]
    (hr : 1 ≤ M.rank) (hK : ∀ K, M.IsCocircuit K → M.rank + 1 ≤ K.ncard) :
    2 * M.rank ≤ M.E.ncard ∧ (2 : ℤ) ^ (M.E.ncard - 1) ≤ MvPolynomial.eval ![0, 2] M.tuttePoly := by
  have hn : 2 * M.rank ≤ M.E.ncard := by
    have h := rank_add_sub_one_le_ncard_of_forall_isCocircuit hr hK
    omega
  refine ⟨hn, ?_⟩
  have hsum := aeval_sum_le_aeval_zero_left_of_forall_isCocircuit (R := ℤ) (M := M) hr
    (by omega : 2 ≤ M.rank + 1) hK (y := (2 : ℤ)) (by norm_num)
  rw [Nat.add_sub_cancel, MvPolynomial.aeval_eq_eval] at hsum
  have hfactor :
      ∑ j ∈ Finset.range M.rank,
          (Nat.choose (M.rank + j - 1) j : ℤ) * (2 : ℤ) ^ (M.E.ncard - M.rank - j) =
        (2 : ℤ) ^ (M.E.ncard - 2 * M.rank + 1) *
          ∑ j ∈ Finset.range M.rank,
            (Nat.choose (M.rank + j - 1) j : ℤ) * (2 : ℤ) ^ (M.rank - 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j < M.rank := Finset.mem_range.mp hj
    have hexp : M.E.ncard - M.rank - j = (M.E.ncard - 2 * M.rank + 1) + (M.rank - 1 - j) := by
      omega
    rw [hexp, pow_add]
    ring
  rw [hfactor, int_two_pow_sum_binom_eq hr, ← pow_add,
    show (M.E.ncard - 2 * M.rank + 1) + (2 * M.rank - 2) = M.E.ncard - 1 by omega] at hsum
  exact hsum

/-- **Cocircuit Criterion for the Merino–Welsh Inequality**: if every cocircuit in a finite
matroid `M` has at least `M.rank + 1` elements, then `M` satisfies `Matroid.MerinoWelshIneq`
(unconditionally for all `M.rank : ℕ`). -/
theorem merinoWelshIneq_of_forall_isCocircuit {α : Type*} (M : Matroid α) [M.Finite]
    (hK : ∀ K, M.IsCocircuit K → M.rank + 1 ≤ K.ncard) : M.MerinoWelshIneq := by
  by_cases hr0 : M.rank = 0
  · exact merinoWelshIneq_of_rank_eq_zero hr0
  · have hr1 : 1 ≤ M.rank := Nat.one_le_iff_ne_zero.mpr hr0
    obtain ⟨h2r, h02⟩ := eval_zero_two_ge_pow_of_forall_isCocircuit M hr1 hK
    by_cases hll : M.Loopless
    · have h20 := pow_rank_le_aeval_zero_right M (R := ℤ) (x := 2) (by norm_num)
      rw [MvPolynomial.aeval_eq_eval] at h20
      have h11 := eval_one_one_tuttePoly_le_choose (M := M)
      have hcomb : (2 * Nat.choose M.E.ncard M.rank : ℤ) ≤
          (2 : ℤ) ^ M.rank + (2 : ℤ) ^ (M.E.ncard - 1) := by
        exact_mod_cast two_mul_choose_le_two_pow_add_two_pow_sub_one hr1 h2r
      rw [merinoWelshIneq_iff]
      omega
    · rw [loopless_iff_forall_not_isLoop] at hll
      push Not at hll
      obtain ⟨e, _, he_loop⟩ := hll
      have hloops_pos : 1 ≤ M.loops.ncard := by
        have hsub : {e} ⊆ M.loops := singleton_subset_iff.mpr he_loop
        have hfin : M.loops.Finite := M.ground_finite.subset M.loops_subset_ground
        have hle := ncard_le_ncard hsub hfin
        rwa [ncard_singleton] at hle
      have h11 := eval_one_one_tuttePoly_le_choose_sdiff_loops M
      have hch_mono : Nat.choose (M.E.ncard - M.loops.ncard) M.rank ≤
          Nat.choose (M.E.ncard - 1) M.rank :=
        Nat.choose_le_choose M.rank (by omega)
      have hbin : (2 * Nat.choose (M.E.ncard - 1) M.rank : ℤ) ≤ (2 : ℤ) ^ (M.E.ncard - 1) := by
        exact_mod_cast two_mul_choose_le_two_pow (by omega : 1 ≤ M.E.ncard - 1)
      have h11_bound : 2 * MvPolynomial.eval ![1, 1] M.tuttePoly ≤
          MvPolynomial.eval ![0, 2] M.tuttePoly := by
        have hc : (Nat.choose (M.E.ncard - M.loops.ncard) M.rank : ℤ) ≤
            (Nat.choose (M.E.ncard - 1) M.rank : ℤ) := by exact_mod_cast hch_mono
        omega
      exact merinoWelshIneq_of_eval_zero_left h11_bound

/-- Every cocircuit of `unif r n` (`r ≤ n`) has cardinality `n - r + 1`. -/
theorem unif_cocircuit_ncard_eq {r n : ℕ} (hrn : r ≤ n) {K : Set (Fin n)}
    (hK : (unif r n).IsCocircuit K) : K.ncard = n - r + 1 := by
  have hK' : (unif (n - r) n).IsCircuit K := by
    have hd : (unif r n)✶ = unif (n - r) n := unif_dual_eq hrn
    change (unif r n)✶.IsCircuit K at hK
    rwa [hd] at hK
  rw [unif_isCircuit_iff] at hK'
  have hfin : K.Finite := Set.toFinite K
  rw [← hfin.cast_ncard_eq, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hK'
  exact hK'

/-- Counterexamples on uniform matroids `unif r n` showing the binomial inequality
`2^{n - 1} ≥ 2 \binom{n}{r}` under `n ≥ 2r` fails at the seven positive-rank loopless coloopless
pairs `{(1, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 8)}`, even though every such
`unif r n` has all cocircuits of size at least `r + 1`. -/
theorem cocircuits_proof_binom_counterexamples :
    ∀ p ∈ ([(1, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 8)] : List (ℕ × ℕ)),
      (unif p.1 p.2).Loopless ∧ (unif p.1 p.2)✶.Loopless ∧
        (unif p.1 p.2).rank = p.1 ∧ (unif p.1 p.2).E.ncard = p.2 ∧ 2 * p.1 ≤ p.2 ∧
        (∀ K, (unif p.1 p.2).IsCocircuit K → (unif p.1 p.2).rank + 1 ≤ K.ncard) ∧
        2 ^ (p.2 - 1) < 2 * Nat.choose p.2 p.1 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine ⟨by rw [unif_loopless_iff]; decide,
        by rw [unif_dual_loopless_iff (by decide)]; decide,
        by rw [unif_rank_eq]; decide, by rw [unif_ground, ncard_univ, Nat.card_fin],
        by decide, fun K hK ↦ ?_, by decide⟩
      have hc := unif_cocircuit_ncard_eq (by decide) hK
      rw [unif_rank_eq]
      omega

end CocircuitsTheorem

/-! ### 4. Non-Vacuity and Sharpness Witnesses for Cocircuit Bounds -/

section CocircuitWitnesses

private lemma unif_self_indep (k : ℕ) (J : Set (Fin k)) : (unif k k).Indep J := by
  rw [unif_indep_iff]
  exact (encard_mono (subset_univ J)).trans_eq
    (by rw [← Set.finite_univ.cast_ncard_eq, ncard_univ, Nat.card_fin])

private lemma sum_unif_zero_isCocircuit_ncard_eq {α : Type*} (M : Matroid α) (k : ℕ)
    {K : Set (α ⊕ Fin k)} (hK : (M.sum (unif 0 k)).IsCocircuit K) :
    ∃ K' : Set α, M.IsCocircuit K' ∧ K.ncard = K'.ncard := by
  have hKc : (M✶.sum (unif k k)).IsCircuit K := by
    have hd : (M.sum (unif 0 k))✶ = M✶.sum (unif k k) := by
      rw [sum_dual_eq, unif_dual_eq (Nat.zero_le k), Nat.sub_zero]
    change (M.sum (unif 0 k))✶.IsCircuit K at hK
    rwa [hd] at hK
  have hno_inr : ∀ b : Fin k, Sum.inr b ∉ K := by
    intro b hmem
    let K' : Set (α ⊕ Fin k) := K \ {Sum.inr b}
    have hK'_ss : K' ⊂ K := sdiff_singleton_ssubset.mpr hmem
    have hK'_ind : (M✶.sum (unif k k)).Indep K' := hKc.ssubset_indep hK'_ss
    have hK'_inl : Sum.inl ⁻¹' K' = Sum.inl ⁻¹' K := by
      ext a
      simp [K']
    rw [sum_indep_iff, hK'_inl] at hK'_ind
    exact hKc.not_indep ((sum_indep_iff _ _).mpr ⟨hK'_ind.1, unif_self_indep k _⟩)
  have hK_eq_img : K = Sum.inl '' (Sum.inl ⁻¹' K) := by
    ext x
    cases x with
    | inl a => simp
    | inr b => simp [hno_inr b]
  have hpre_sub : Sum.inl ⁻¹' K ⊆ M✶.E := fun a ha ↦ by
    have hmem := hKc.subset_ground ha
    simpa using hmem
  have hpre_dep : ¬ M✶.Indep (Sum.inl ⁻¹' K) := fun hind ↦
    hKc.not_indep ((sum_indep_iff _ _).mpr ⟨hind, unif_self_indep k _⟩)
  have hpre_min : ∀ I, M✶.Dep I → I ⊆ Sum.inl ⁻¹' K → Sum.inl ⁻¹' K ⊆ I := by
    intro I hI hIK
    by_contra hnot
    have hss : Sum.inl '' I ⊂ K := by
      rw [hK_eq_img]
      refine ssubset_iff_subset_ne.mpr ⟨image_mono hIK, fun hEq ↦ hnot ?_⟩
      have hpre := congr_arg (Sum.inl ⁻¹' ·) hEq
      simp only [preimage_image_eq _ Sum.inl_injective] at hpre
      exact hpre.symm.subset
    have hind := hKc.ssubset_indep hss
    rw [sum_indep_iff, preimage_image_eq _ Sum.inl_injective] at hind
    exact hI.not_indep hind.1
  have hK' : M.IsCocircuit (Sum.inl ⁻¹' K) :=
    isCircuit_def.mpr ⟨dep_iff.mpr ⟨hpre_dep, hpre_sub⟩, hpre_min⟩
  refine ⟨Sum.inl ⁻¹' K, hK', ?_⟩
  conv_lhs => rw [hK_eq_img]
  exact ncard_image_of_injective _ Sum.inl_injective

/-- Positive boundary witness: `unif 2 4` has rank `2`, every cocircuit of size `3 ≥ 2 + 1`, and
satisfies `2^(4 - 1) = 8 ≤ T(0, 2)` and `MerinoWelshIneq`. -/
theorem unif_two_four_cocircuits_witness :
    (unif 2 4).rank = 2 ∧
      (∀ K, (unif 2 4).IsCocircuit K → (unif 2 4).rank + 1 ≤ K.ncard) ∧
      (2 : ℤ) ^ ((unif 2 4).E.ncard - 1) ≤ MvPolynomial.eval ![0, 2] (unif 2 4).tuttePoly ∧
      (unif 2 4).MerinoWelshIneq := by
  have hrk : (unif 2 4).rank = 2 := by rw [unif_rank_eq]; decide
  have hK : ∀ K, (unif 2 4).IsCocircuit K → (unif 2 4).rank + 1 ≤ K.ncard := fun K hK ↦ by
    have hc := unif_cocircuit_ncard_eq (by omega : 2 ≤ 4) hK
    omega
  exact ⟨hrk, hK, (eval_zero_two_ge_pow_of_forall_isCocircuit _ (by omega) hK).2,
    merinoWelshIneq_of_forall_isCocircuit _ hK⟩

/-- Positive witness: `unif 3 6` has rank `3`, every cocircuit of size `4 ≥ 3 + 1`, and satisfies
`2^(6 - 1) = 32 ≤ T(0, 2)` and `MerinoWelshIneq`. -/
theorem unif_three_six_cocircuits_witness :
    (unif 3 6).rank = 3 ∧
      (∀ K, (unif 3 6).IsCocircuit K → (unif 3 6).rank + 1 ≤ K.ncard) ∧
      (2 : ℤ) ^ ((unif 3 6).E.ncard - 1) ≤ MvPolynomial.eval ![0, 2] (unif 3 6).tuttePoly ∧
      (unif 3 6).MerinoWelshIneq := by
  have hrk : (unif 3 6).rank = 3 := by rw [unif_rank_eq]; decide
  have hK : ∀ K, (unif 3 6).IsCocircuit K → (unif 3 6).rank + 1 ≤ K.ncard := fun K hK ↦ by
    have hc := unif_cocircuit_ncard_eq (by omega : 3 ≤ 6) hK
    omega
  exact ⟨hrk, hK, (eval_zero_two_ge_pow_of_forall_isCocircuit _ (by omega) hK).2,
    merinoWelshIneq_of_forall_isCocircuit _ hK⟩

/-- Positive non-loopless cocircuit witness: `(unif 2 4).sum (unif 0 1)` has a loop, rank `2`,
and every cocircuit of size `3 ≥ 2 + 1`, and satisfies `2^(5 - 1) ≤ T(0, 2)` and
`MerinoWelshIneq`. -/
theorem sum_unif_two_four_zero_one_cocircuits_witness :
    let M := (unif 2 4).sum (unif 0 1)
    ¬ M.Loopless ∧ M.rank = 2 ∧ M.E.ncard = 5 ∧
      (∀ K, M.IsCocircuit K → M.rank + 1 ≤ K.ncard) ∧
      (2 : ℤ) ^ (M.E.ncard - 1) ≤ MvPolynomial.eval ![0, 2] M.tuttePoly ∧
      M.MerinoWelshIneq := by
  intro M
  have hnll : ¬ M.Loopless := by
    change ¬ ((unif 2 4).sum (unif 0 1)).Loopless
    rw [sum_loopless_iff]
    rintro ⟨_, h0⟩
    exact unif_zero_one_isLoop.2 h0
  have hrk : M.rank = 2 := by
    change ((unif 2 4).sum (unif 0 1)).rank = 2
    rw [sum_rank_eq, unif_rank_eq, unif_rank_eq]
    decide
  have hcard : M.E.ncard = 5 := by
    change ((unif 2 4).sum (unif 0 1)).E.ncard = 5
    rw [sum_ncard_ground, unif_ground, unif_ground, ncard_univ, ncard_univ,
      Nat.card_fin, Nat.card_fin]
  have hK : ∀ K, M.IsCocircuit K → M.rank + 1 ≤ K.ncard := fun K hK ↦ by
    obtain ⟨K', hK', hcard'⟩ := sum_unif_zero_isCocircuit_ncard_eq (unif 2 4) 1 hK
    have hc := unif_cocircuit_ncard_eq (by omega : 2 ≤ 4) hK'
    omega
  exact ⟨hnll, hrk, hcard, hK, (eval_zero_two_ge_pow_of_forall_isCocircuit M (by omega) hK).2,
    merinoWelshIneq_of_forall_isCocircuit M hK⟩

/-- Sharpness witness for the `M.rank + 1` cocircuit lower bound: `(unif 2 3).sum (unif 0 1)` has
rank `2`, every cocircuit of size `2 = M.rank`, yet fails `MerinoWelshIneq`; and
`(unif 1 3).sum (unif 1 1)` is loopless of rank `2`, has a cocircuit of size `1`, and fails
`MerinoWelshIneq`. -/
theorem cocircuits_min_size_sharpness_witness :
    let M₁ := (unif 2 3).sum (unif 0 1)
    let M₂ := (unif 1 3).sum (unif 1 1)
    (M₁.rank = 2 ∧ (∀ K, M₁.IsCocircuit K → M₁.rank ≤ K.ncard) ∧ ¬ M₁.MerinoWelshIneq) ∧
      (M₂.Loopless ∧ M₂.rank = 2 ∧ (∃ K, M₂.IsCocircuit K ∧ K.ncard = 1) ∧
        ¬ M₂.MerinoWelshIneq) := by
  intro M₁ M₂
  have hrk1 : M₁.rank = 2 := by
    change ((unif 2 3).sum (unif 0 1)).rank = 2
    rw [sum_rank_eq, unif_rank_eq, unif_rank_eq]
    decide
  have hK1 : ∀ K, M₁.IsCocircuit K → M₁.rank ≤ K.ncard := fun K hK ↦ by
    obtain ⟨K', hK', hcard'⟩ := sum_unif_zero_isCocircuit_ncard_eq (unif 2 3) 1 hK
    have hc := unif_cocircuit_ncard_eq (by omega : 2 ≤ 3) hK'
    omega
  have hll2 : M₂.Loopless := by
    change ((unif 1 3).sum (unif 1 1)).Loopless
    rw [sum_loopless_iff, unif_loopless_iff, unif_loopless_iff]
    omega
  have hrk2 : M₂.rank = 2 := by
    change ((unif 1 3).sum (unif 1 1)).rank = 2
    rw [sum_rank_eq, unif_rank_eq, unif_rank_eq]
    decide
  have hcoc2 : ∃ K, M₂.IsCocircuit K ∧ K.ncard = 1 := by
    refine ⟨{(Sum.inr (0 : Fin 1) : Fin 3 ⊕ Fin 1)}, ?_, ncard_singleton _⟩
    change ((unif 1 3).sum (unif 1 1))✶.IsCircuit {Sum.inr 0}
    rw [sum_dual_eq, singleton_isCircuit, ← singleton_dep, dep_iff, sum_indep_iff, sum_ground]
    refine ⟨fun hind ↦ ?_, singleton_subset_iff.mpr (Or.inr ⟨(0 : Fin 1), mem_univ _, rfl⟩)⟩
    have hpre : Sum.inr ⁻¹' ({Sum.inr (0 : Fin 1)} : Set (Fin 3 ⊕ Fin 1)) = {0} := by
      ext y; simp
    rw [hpre, indep_singleton] at hind
    exact (unif_one_one_isColoop.1.dual_isLoop).not_isNonloop hind.2
  exact ⟨⟨hrk1, hK1, not_merinoWelshIneq_sum_unif_two_three_zero_one.2.2⟩,
    ⟨hll2, hrk2, hcoc2, not_merinoWelshIneq_sum_unif_one_three_one_one.2.2⟩⟩

end CocircuitWitnesses

end Papers.arxiv_2105_01825
