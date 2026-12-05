module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2108_01642.BohrHamming
public import Papers.arxiv_2108_01642.PieceAssembly

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples for Compiled Proof-Step Discrepancies and Recurrence Benchmarks

Self-contained genuine-carrier counterexamples for the four compiled proof-step discrepancies in
John T. Griesmer, *Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example* (`arXiv:2108.01642v4`), together with sharpness and non-vacuity
benchmarks for integer density, chromatic, and Bohr recurrence predicates, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01642.not_isFinBlockNonrecurrent_rightTrim_negSingleton`:
  concrete counterexample ($S = \{-1\}$, $A = 2\mathbb{Z}$, $\delta = 1/4$, $k = 1$, $m = 10$,
  $t = 0$) showing that one-sided right-trimming $B = (A - t) \cap [0, m - 2k)$ does not satisfy
  $B + S \subseteq [0, m)$ when $S$ contains negative integers.
- `Papers.arxiv_2108_01642.not_isFinBlockNonrecurrent_singleton_one_zero_two`:
  the base-case triple $S_1 = \{1\}$, $C_1 = \{0\}$, $m_1 = 2$ satisfies items (i) and (iii) and
  the one-step inclusion $C_1 + S_1 \subseteq [0, 2)$, while $2 \in C_1 + S_1 + S_1$ lies outside
  $[0, 2)$, refuting `IsFinBlockNonrecurrent`.
- `Papers.arxiv_2108_01642.not_isFinBlockNonrecurrent_Ico_sub_one_two_mul`,
  `Papers.arxiv_2108_01642.exists_infinite_sub_mem_not_isFinBlockNonrecurrent_base`:
  for every $\delta \in (0, 1/2)$ and $t \in \mathbb{Z}$ with $t > (1/2 - \delta)^{-1}$ (and
  concretely $E = \mathbb{Z}$, $\delta = 1/4$, $t = 5 \in E - E$), the base-case triple
  $S_1 = \{t\}$, $C_1 = [0, t - 1)$, $m_1 = 2t$ has $3 \le t$ and $2t \in C_1 + S_1 + S_1$,
  refuting $C_1 + S_1 + S_1 \subseteq [0, 2t)$ and `IsFinBlockNonrecurrent`.
- `Papers.arxiv_2108_01642.not_dense_and_empty_preimage_dyadicBoxUnion_zero`:
  at $d = 1$, $\delta = 1/4$, $R = \{1/2\} \subseteq G_1$, $A = \{0\} \subseteq G_1$,
  $\varepsilon' = 1/16$, $B = A_{\varepsilon'}^\square$, and $\alpha = 0 \in \mathbb{T}^1$, all
  hypotheses of the dyadic thickening step hold while $\mathbb{Z}\alpha = \{0\}$ is not dense in
  $\mathbb{T}^1$ and $\{n \in \mathbb{Z} : n\alpha \in B\} = \varnothing$ has upper density $0$.
- `Papers.arxiv_2108_01642.isDensityRecurrent_singleton_zero`,
  `Papers.arxiv_2108_01642.isBohrRecurrent_singleton_zero`,
  `Papers.arxiv_2108_01642.isChromaticRecurrentK_one_singleton_one`,
  `Papers.arxiv_2108_01642.not_isChromaticRecurrentK_two_singleton_one`,
  `Papers.arxiv_2108_01642.not_isChromaticRecurrent_singleton_one`,
  `Papers.arxiv_2108_01642.not_isDensityRecurrent_singleton_one`:
  sharpness benchmarks separating $0 \in S$, $1$-chromatic recurrence, $2$-chromatic recurrence,
  full chromatic recurrence, and density recurrence on $\mathbb{Z}$.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`:

- Proof of Lemma 3.4 (`main.tex`, lines 349--352):
  `not_isFinBlockNonrecurrent_rightTrim_negSingleton`.
- Proof of Theorem 1.1 (`main.tex`, line 462):
  `not_isFinBlockNonrecurrent_singleton_one_zero_two`.
- Proof of Theorem 1.2 (`main.tex`, line 492):
  `not_isFinBlockNonrecurrent_Ico_sub_one_two_mul`,
  `exists_infinite_sub_mem_not_isFinBlockNonrecurrent_base`.
- Proof of Lemma 4.5 invoking Lemma 4.4 (`main.tex`, lines 597--599):
  `not_dense_and_empty_preimage_dyadicBoxUnion_zero`.

## Formalization notes

Verifies on genuine carriers under all standing and local hypotheses of `arXiv:2108.01642v4` each
of the four proof-step discrepancies documented in `README.md` (`## Formalization Notes`):

1. One-sided right-trimming $B = (A - t) \cap [m - 2k]$ in the proof of Lemma 3.4
   (lines 349--352) omits left-trimming when $S \subseteq \mathbb{Z}$ contains negative integers.
2. The base-case choice $S_1 = \{1\}$, $C_1 = \{0\}$, $m_1 = 2$ in the proof of Theorem 1.1
   (line 462) gives $C_1 + S_1 + S_1 = \{2\} \not\subseteq \{0, 1\}$; the repaired base block
   takes $m_1 = 2N + 1$ and $C_1 = \{0, 2, \dots, 2(N - 1)\}$ with $\delta(2N + 1) < N$.
3. The base-case choice $S_1 = \{t\}$, $C_1 = [t - 1]$, $m_1 = 2t$ in the proof of Theorem 1.2
   (line 492) has $2t \in C_1 + S_1 + S_1 \setminus [2t]$ whenever $t > (1/2 - \delta)^{-1}$ with
   $\delta \in (0, 1/2)$; the repaired base block takes $m_1 = (2N + 1)t$ and
   $C_1 = \bigcup_{q=0}^{N-1} (2qt + \{0, \dots, t - 1\})$ with $\delta(2N + 1) < N$.
4. The proof of Lemma 4.5 (lines 597--599) invokes Lemma 4.4 without assuming that
   $\mathbb{Z}\bm\alpha$ is dense in $\mathbb{T}^d$; at $\bm\alpha = 0$,
   $\mathbb{Z}\bm\alpha = \{0\}$ is neither dense nor visits $B = A_{\varepsilon'}^\square$ when
   $0 \notin A + I_{\varepsilon'}^d$, so a Haar-averaged translate $B - y_0$ (or passing to
   $\overline{\mathbb{Z}\bm\alpha}$) is needed.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2108_01642

/-! ### 1. Right-Trimming with Negative Shifts -/

section RightTrimCounterexample

private lemma intPrefixCard_even (N : ℕ) :
    intPrefixCard {z : ℤ | (2 : ℤ) ∣ z} N = N / 2 := by
  classical
  rw [intPrefixCard_eq_card_filter]
  have himg : (Finset.Icc 1 (N / 2)).image (fun k : ℕ ↦ 2 * k) =
      (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ∈ {z : ℤ | (2 : ℤ) ∣ z}) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨(k : ℤ), by push_cast; ring⟩⟩
    · rintro ⟨⟨hn1, hn2⟩, ⟨z, hz⟩⟩
      have hdiv : 2 ∣ n := by
        have : (2 : ℤ) ∣ (n : ℤ) := ⟨z, hz⟩
        exact_mod_cast this
      obtain ⟨k, rfl⟩ := hdiv
      exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
  simp

private lemma intUpperDensity_even :
    intUpperDensity {z : ℤ | (2 : ℤ) ∣ z} = 1 / 2 := by
  have hle : intUpperDensity {z : ℤ | (2 : ℤ) ∣ z} ≤ 1 / 2 := by
    rw [intUpperDensity_def]
    refine Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hcard : Dynamics.prefixCardIcc {n : ℕ | (n : ℤ) ∈ {z : ℤ | (2 : ℤ) ∣ z}} N = N / 2 := by
      simpa [intPrefixCard_def] using intPrefixCard_even N
    change (Dynamics.prefixCardIcc {n : ℕ | (n : ℤ) ∈ {z : ℤ | (2 : ℤ) ∣ z}} N : ℝ) / (N : ℝ) ≤
      1 / 2
    rw [hcard]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ hNpos]
    have hnat : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
    have hreal : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hge : (1 / 2 : ℝ) ≤ intUpperDensity {z : ℤ | (2 : ℤ) ∣ z} := by
    rw [intUpperDensity_def]
    have hseq : Tendsto (fun k : ℕ ↦ 2 * (k + 1)) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * (k + 1) by omega) tendsto_id
    refine Dynamics.le_upperNaturalDensity_of_le_liminf_subseq_Icc hseq ?_
    have heq : (fun k : ℕ ↦
        (Dynamics.prefixCardIcc {n : ℕ | (n : ℤ) ∈ {z : ℤ | (2 : ℤ) ∣ z}} (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1) : ℕ) : ℝ)) = fun _ : ℕ ↦ (1 / 2 : ℝ) := by
      ext k
      rw [← intPrefixCard_def {z : ℤ | (2 : ℤ) ∣ z} (2 * (k + 1)), intPrefixCard_even]
      have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
      rw [hdiv]
      push_cast
      have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [heq, liminf_const]
  exact le_antisymm hle hge

private lemma even_sub_zero_inter_Ico_ten :
    (({z : ℤ | (2 : ℤ) ∣ z} - ({0} : Set ℤ)) ∩ Set.Ico 0 10) =
      (({0, 2, 4, 6, 8} : Finset ℤ) : Set ℤ) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sub, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Set.mem_Ico, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff]
  constructor
  · rintro ⟨⟨k, ⟨m, rfl⟩, y, rfl, rfl⟩, hx0, hx10⟩
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, ⟨0, rfl⟩, 0, rfl, rfl⟩, by omega, by omega⟩
    · exact ⟨⟨2, ⟨1, rfl⟩, 0, rfl, rfl⟩, by omega, by omega⟩
    · exact ⟨⟨4, ⟨2, rfl⟩, 0, rfl, rfl⟩, by omega, by omega⟩
    · exact ⟨⟨6, ⟨3, rfl⟩, 0, rfl, rfl⟩, by omega, by omega⟩
    · exact ⟨⟨8, ⟨4, rfl⟩, 0, rfl, rfl⟩, by omega, by omega⟩

private lemma even_sub_zero_inter_Ico_eight :
    (({z : ℤ | (2 : ℤ) ∣ z} - ({0} : Set ℤ)) ∩ Set.Ico 0 (10 - 2 * 1)) =
      (({0, 2, 4, 6} : Finset ℤ) : Set ℤ) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sub, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Set.mem_Ico, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff]
  constructor
  · rintro ⟨⟨k, ⟨m, rfl⟩, y, rfl, rfl⟩, hx0, hx8⟩
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, ⟨0, rfl⟩, 0, rfl, rfl⟩, by omega, by omega⟩
    · exact ⟨⟨2, ⟨1, rfl⟩, 0, rfl, rfl⟩, by omega, by omega⟩
    · exact ⟨⟨4, ⟨2, rfl⟩, 0, rfl, rfl⟩, by omega, by omega⟩
    · exact ⟨⟨6, ⟨3, rfl⟩, 0, rfl, rfl⟩, by omega, by omega⟩

/-- Concrete genuine-carrier counterexample showing that for $S = \{-1\}$, $A = 2\mathbb{Z}$,
$\delta = 1/4$, $k = 1$, $m = 10$, and $t = 0$, every standing and local hypothesis of the
finite-block witness construction holds, yet the one-sided right-trimmed slice
$B = (A - \{0\}) \cap [0, 10 - 2 \cdot 1)$ has $-1 \in B + S$ outside $[0, 10)$ and therefore does
not satisfy `IsFinBlockNonrecurrent (1 / 4) S B 10`. -/
theorem not_isFinBlockNonrecurrent_rightTrim_negSingleton :
    let S : Set ℤ := {-1}
    let A : Set ℤ := {z : ℤ | (2 : ℤ) ∣ z}
    let B : Set ℤ := (A - {0}) ∩ Set.Ico 0 (10 - 2 * 1)
    S.Finite ∧
      (∀ n ∈ S, |n| ≤ (1 : ℤ)) ∧
      intUpperDensity A = 1 / 2 ∧
      (1 / 4 : ℝ) < intUpperDensity A ∧
      Disjoint (A - A) S ∧
      IsIntNonrecurrent (1 / 4) S ∧
      (1 / 4 : ℝ) * 10 < intUpperDensity A * 10 - 2 * 1 ∧
      intUpperDensity A * 10 ≤ (((A - {0}) ∩ Set.Ico 0 10).ncard : ℝ) ∧
      (1 / 4 : ℝ) * 10 < (B.ncard : ℝ) ∧
      (-1 : ℤ) ∈ B + S ∧
      (-1 : ℤ) ∉ Set.Ico (0 : ℤ) 10 ∧
      ¬ (B + S ⊆ Set.Ico (0 : ℤ) 10) ∧
      ¬ IsFinBlockNonrecurrent (1 / 4) S B 10 := by
  dsimp only
  have hdisj : Disjoint ({z : ℤ | (2 : ℤ) ∣ z} - {z : ℤ | (2 : ℤ) ∣ z}) ({-1} : Set ℤ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨ka, rfl⟩, b, ⟨kb, rfl⟩, rfl⟩ hmem
    rw [Set.mem_singleton_iff] at hmem
    dsimp only at hmem
    omega
  have hlt_dens : (1 / 4 : ℝ) < intUpperDensity {z : ℤ | (2 : ℤ) ∣ z} := by
    rw [intUpperDensity_even]
    norm_num
  have hcard10 : (({z : ℤ | (2 : ℤ) ∣ z} - {0}) ∩ Set.Ico 0 10).ncard = 5 := by
    rw [even_sub_zero_inter_Ico_ten, Set.ncard_coe_finset]
    decide
  have hcard8 : (({z : ℤ | (2 : ℤ) ∣ z} - {0}) ∩ Set.Ico 0 (10 - 2 * 1)).ncard = 4 := by
    rw [even_sub_zero_inter_Ico_eight, Set.ncard_coe_finset]
    decide
  have hneg1_mem :
      (-1 : ℤ) ∈ (({z : ℤ | (2 : ℤ) ∣ z} - {0}) ∩ Set.Ico 0 (10 - 2 * 1)) + ({-1} : Set ℤ) := by
    refine Set.mem_add.mpr ⟨0, ?_, -1, Set.mem_singleton (-1), by omega⟩
    exact ⟨⟨0, ⟨0, rfl⟩, 0, rfl, sub_zero 0⟩, by simp⟩
  have hneg1_notMem : (-1 : ℤ) ∉ Set.Ico (0 : ℤ) 10 := by simp
  have hnot_sub :
      ¬ (((({z : ℤ | (2 : ℤ) ∣ z} - {0}) ∩ Set.Ico 0 (10 - 2 * 1)) + ({-1} : Set ℤ)) ⊆
        Set.Ico (0 : ℤ) 10) := fun hsub ↦ hneg1_notMem (hsub hneg1_mem)
  refine ⟨Set.finite_singleton (-1), ?_, intUpperDensity_even, hlt_dens, hdisj,
    (isIntNonrecurrent_def (1 / 4) {-1}).mpr ⟨_, hlt_dens, hdisj⟩, ?_, ?_, ?_,
    hneg1_mem, hneg1_notMem, hnot_sub, ?_⟩
  · intro n hn
    rw [Set.mem_singleton_iff.mp hn]
    norm_num
  · rw [intUpperDensity_even]
    norm_num
  · rw [intUpperDensity_even, hcard10]
    norm_num
  · rw [hcard8]
    norm_num
  · rw [isFinBlockNonrecurrent_iff]
    rintro ⟨-, -, -, hBS, -⟩
    exact hnot_sub hBS

end RightTrimCounterexample

/-! ### 2. Base Case $S_1 = \{1\}$, $C_1 = \{0\}$, $m_1 = 2$ -/

section SingletonOneBaseCase

/-- The singleton $\{1\} \subseteq \mathbb{Z}$ is $1$-chromatically recurrent. -/
theorem isChromaticRecurrentK_one_singleton_one :
    IsChromaticRecurrentK 1 ({1} : Set ℤ) := by
  rw [isChromaticRecurrentK_def]
  intro f
  exact ⟨0, 1, Subsingleton.elim (f 0) (f 1), by simp⟩

/-- For every $\delta < 1/2$, the triple $S_1 = \{1\}$, $C_1 = \{0\}$, $m_1 = 2$ satisfies
$1$-chromatic recurrence of $S_1$, $C_1 \subseteq [0, 2)$, $C_1 + S_1 \subseteq [0, 2)$,
$|C_1| > 2\delta$, and $(C_1 - C_1) \cap S_1 = \varnothing$, yet $2 \in C_1 + S_1 + S_1$ lies
outside $[0, 2)$, so `IsFinBlockNonrecurrent δ {1} {0} 2` does not hold. -/
theorem not_isFinBlockNonrecurrent_singleton_one_zero_two {δ : ℝ} (hδ : δ < 1 / 2) :
    IsChromaticRecurrentK 1 ({1} : Set ℤ) ∧
      ({0} : Set ℤ) ⊆ Set.Ico 0 (2 : ℤ) ∧
      ({0} : Set ℤ) + ({1} : Set ℤ) ⊆ Set.Ico 0 (2 : ℤ) ∧
      δ * (2 : ℝ) < (({0} : Set ℤ).ncard : ℝ) ∧
      Disjoint (({0} : Set ℤ) - ({0} : Set ℤ)) ({1} : Set ℤ) ∧
      (2 : ℤ) ∈ ({0} : Set ℤ) + ({1} : Set ℤ) + ({1} : Set ℤ) ∧
      (2 : ℤ) ∉ Set.Ico (0 : ℤ) 2 ∧
      ¬ (({0} : Set ℤ) + ({1} : Set ℤ) + ({1} : Set ℤ) ⊆ Set.Ico 0 (2 : ℤ)) ∧
      ¬ IsFinBlockNonrecurrent δ ({1} : Set ℤ) ({0} : Set ℤ) 2 := by
  have hmem2 : (2 : ℤ) ∈ ({0} : Set ℤ) + ({1} : Set ℤ) + ({1} : Set ℤ) := by
    refine Set.mem_add.mpr ⟨1, ?_, 1, Set.mem_singleton 1, by omega⟩
    exact Set.mem_add.mpr ⟨0, Set.mem_singleton 0, 1, Set.mem_singleton 1, by omega⟩
  have hnot2 : (2 : ℤ) ∉ Set.Ico (0 : ℤ) 2 := by simp
  have hnot_sub : ¬ (({0} : Set ℤ) + ({1} : Set ℤ) + ({1} : Set ℤ) ⊆ Set.Ico 0 (2 : ℤ)) :=
    fun h ↦ hnot2 (h hmem2)
  refine ⟨isChromaticRecurrentK_one_singleton_one, ?_, ?_, ?_, ?_, hmem2, hnot2, hnot_sub, ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    simp
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    simp
  · rw [Set.ncard_singleton]
    push_cast
    linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨a, ha, b, hb, rfl⟩ h1
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb,
      Set.mem_singleton_iff] at h1
    dsimp only at h1
    omega
  · rw [isFinBlockNonrecurrent_iff]
    rintro ⟨-, -, -, -, hCSS⟩
    exact hnot_sub hCSS

end SingletonOneBaseCase

/-! ### 3. Difference-Set Base Case $S_1 = \{t\}$, $C_1 = [0, t - 1)$, $m_1 = 2t$ -/

section DifferenceSetBaseCase

/-- For every $\delta \in (0, 1/2)$ and every $t \in \mathbb{Z}$ with $(1/2 - \delta)^{-1} < t$,
one has $3 \le t$, $0 \in [0, t - 1)$, $|[0, t - 1)| > \delta \cdot (2t)$, and
$2t \in [0, t - 1) + \{t\} + \{t\} \setminus [0, 2t)$, so
`IsFinBlockNonrecurrent δ {t} (Set.Ico 0 (t - 1)) (2 * t.toNat)` does not hold. -/
theorem not_isFinBlockNonrecurrent_Ico_sub_one_two_mul {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {t : ℤ} (ht : (1 / 2 - δ)⁻¹ < (t : ℝ)) :
    3 ≤ t ∧
      (0 : ℤ) ∈ Set.Ico 0 (t - 1) ∧
      δ * ((2 * t.toNat : ℕ) : ℝ) < ((Set.Ico 0 (t - 1)).ncard : ℝ) ∧
      (2 * t : ℤ) ∈ Set.Ico 0 (t - 1) + ({t} : Set ℤ) + ({t} : Set ℤ) ∧
      (2 * t : ℤ) ∉ Set.Ico (0 : ℤ) (2 * t) ∧
      ¬ IsFinBlockNonrecurrent δ ({t} : Set ℤ) (Set.Ico 0 (t - 1)) (2 * t.toNat) := by
  rcases hδ with ⟨hδ₀, hδ₁⟩
  have hsub_pos : 0 < 1 / 2 - δ := by linarith
  have h2_lt_inv : (2 : ℝ) < (1 / 2 - δ)⁻¹ :=
    (lt_inv_comm₀ (by positivity) hsub_pos).mpr (by linarith)
  have ht_gt2 : (2 : ℝ) < (t : ℝ) := h2_lt_inv.trans ht
  have ht3 : 3 ≤ t := by
    have : (2 : ℤ) < t := by exact_mod_cast ht_gt2
    omega
  have h0_mem : (0 : ℤ) ∈ Set.Ico 0 (t - 1) := ⟨le_rfl, by omega⟩
  have hcard : (Set.Ico 0 (t - 1)).ncard = (t - 1).toNat := by
    have heq : Set.Ico 0 (t - 1) = ((Finset.Ico 0 (t - 1) : Finset ℤ) : Set ℤ) := by ext x; simp
    rw [heq, Set.ncard_coe_finset, Int.card_Ico, sub_zero]
  have hdineq : δ * ((2 * t.toNat : ℕ) : ℝ) < ((Set.Ico 0 (t - 1)).ncard : ℝ) := by
    rw [hcard]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    have hmul : 1 < (t : ℝ) * (1 / 2 - δ) := by
      simpa [mul_comm] using (inv_lt_iff_one_lt_mul₀' hsub_pos).mp ht
    have htoNat_t : ((2 * t.toNat : ℕ) : ℝ) = 2 * (t : ℝ) := by
      have : ((2 * t.toNat : ℕ) : ℤ) = 2 * t := by omega
      exact_mod_cast this
    have htoNat_sub : (((t - 1).toNat : ℕ) : ℝ) = (t : ℝ) - 1 := by
      have : (((t - 1).toNat : ℕ) : ℤ) = t - 1 := by omega
      exact_mod_cast this
    rw [htoNat_t, htoNat_sub]
    nlinarith
  have h2t_mem : (2 * t : ℤ) ∈ Set.Ico 0 (t - 1) + ({t} : Set ℤ) + ({t} : Set ℤ) := by
    refine Set.mem_add.mpr ⟨t, ?_, t, Set.mem_singleton t, by omega⟩
    exact Set.mem_add.mpr ⟨0, h0_mem, t, Set.mem_singleton t, by omega⟩
  have h2t_notMem : (2 * t : ℤ) ∉ Set.Ico (0 : ℤ) (2 * t) := by simp
  refine ⟨ht3, h0_mem, hdineq, h2t_mem, h2t_notMem, ?_⟩
  rw [isFinBlockNonrecurrent_iff]
  rintro ⟨-, -, -, -, hCSS⟩
  have hm_eq : ((2 * t.toNat : ℕ) : ℤ) = 2 * t := by omega
  rw [hm_eq] at hCSS
  exact h2t_notMem (hCSS h2t_mem)

/-- Concrete witness $E = \mathbb{Z}$, $\delta = 1/4$, and $t = 5 \in E - E$ satisfying all
hypotheses of the difference-set base case ($E$ infinite, $\delta \in (0, 1/2)$,
$(1/2 - \delta)^{-1} < t$, $1$-chromatic recurrence, disjointness $(C_1 - C_1) \cap \{t\} =
\varnothing$, and $C_1 + \{t\} \subseteq [0, 2t)$) while failing
`IsFinBlockNonrecurrent (1 / 4) {t} (Set.Ico 0 (t - 1)) (2 * t.toNat)`. -/
theorem exists_infinite_sub_mem_not_isFinBlockNonrecurrent_base :
    ∃ (E : Set ℤ) (t : ℤ),
      E.Infinite ∧
        (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        t ∈ E - E ∧
        (1 / 2 - (1 / 4 : ℝ))⁻¹ < (t : ℝ) ∧
        IsChromaticRecurrentK 1 ({t} : Set ℤ) ∧
        Disjoint (Set.Ico 0 (t - 1) - Set.Ico 0 (t - 1)) ({t} : Set ℤ) ∧
        Set.Ico 0 (t - 1) + ({t} : Set ℤ) ⊆ Set.Ico 0 (2 * t) ∧
        ¬ IsFinBlockNonrecurrent (1 / 4) ({t} : Set ℤ) (Set.Ico 0 (t - 1)) (2 * t.toNat) := by
  refine ⟨Set.univ, 5, Set.infinite_univ, ⟨by norm_num, by norm_num⟩, ?_, by norm_num, ?_, ?_, ?_,
    (not_isFinBlockNonrecurrent_Ico_sub_one_two_mul ⟨by norm_num, by norm_num⟩
      (t := 5) (by norm_num)).2.2.2.2.2⟩
  · exact Set.mem_sub.mpr ⟨5, Set.mem_univ 5, 0, Set.mem_univ 0, by omega⟩
  · rw [isChromaticRecurrentK_def]
    intro f
    exact ⟨0, 5, Subsingleton.elim (f 0) (f 5), by simp⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, ha, b, hb, rfl⟩ h5
    simp only [Set.mem_Ico, Set.mem_singleton_iff] at ha hb h5
    omega
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_Ico, Set.mem_singleton_iff] at ha hb ⊢
    omega

end DifferenceSetBaseCase

/-! ### 4. Nondense Zero Orbit on the One-Dimensional Torus -/

section ZeroOrbitCounterexample

private lemma coe_allHalves_one_ne_zero :
    ((allHalves 1 : dyadicTorusSubgroup 1) : UnitAddTorus (Fin 1)) ≠ 0 := by
  intro h
  have h0 : ((allHalves 1 : dyadicTorusSubgroup 1) : UnitAddTorus (Fin 1)) 0 = 0 :=
    congr_fun h 0
  rw [coe_allHalves_apply] at h0
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (QuotientAddGroup.eq_iff_sub_mem.mp h0)
  simp only [zsmul_eq_mul, mul_one, sub_zero] at hk
  have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
  omega

private lemma allHalves_one_ne_zero : allHalves 1 ≠ (0 : dyadicTorusSubgroup 1) := by
  intro h
  exact coe_allHalves_one_ne_zero (congrArg Subtype.val h)

/-- At $d = 1$, $\delta = 1/4$, $R = \{\mathbf{1/2}\} \subseteq G_1$, $A = \{0\} \subseteq G_1$,
$\varepsilon' = 1/16$, $B = A_{\varepsilon'}^\square$, and $\alpha = 0 \in \mathbb{T}^1$, the set
$R$ is $(1/4)$-nonrecurrent in $G_1$, $B$ is a finite disjoint union of torus boxes with Haar
measure $\mu(B) = 3/8 > 1/4$ and $B \cap (B + (R + V_\varepsilon)) = \varnothing$ for all
sufficiently small $\varepsilon > 0$, yet $\mathbb{Z}\alpha = \{0\}$ is not dense in
$\mathbb{T}^1$ and the untranslated return-time set $\{n \in \mathbb{Z} : n\alpha \in B\}$ is
empty and has upper asymptotic density $0$. -/
theorem not_dense_and_empty_preimage_dyadicBoxUnion_zero :
    let R : Set (dyadicTorusSubgroup 1) := {allHalves 1}
    let A : Finset (dyadicTorusSubgroup 1) := {0}
    let B : Set (UnitAddTorus (Fin 1)) :=
      dyadicBoxUnion (1 / 16) (A : Set (dyadicTorusSubgroup 1))
    let α : UnitAddTorus (Fin 1) := 0
    IsFinNonrecurrent (1 / 4) R ∧
      IsFiniteDisjointUnionOfBoxes B ∧
      volume.real B = 3 / 8 ∧
      (1 / 4 : ℝ) < volume.real B ∧
      (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        Disjoint B
          (B + (((↑) : dyadicTorusSubgroup 1 → UnitAddTorus (Fin 1)) '' R +
            torusZeroBall 1 ε))) ∧
      ¬ Dense (Set.range fun n : ℤ ↦ n • α) ∧
      {n : ℤ | n • α ∈ B} = ∅ ∧
      intUpperDensity {n : ℤ | n • α ∈ B} = 0 := by
  dsimp only
  let R : Set (dyadicTorusSubgroup 1) := {allHalves 1}
  let A : Finset (dyadicTorusSubgroup 1) := {0}
  let B : Set (UnitAddTorus (Fin 1)) :=
    dyadicBoxUnion (1 / 16) (A : Set (dyadicTorusSubgroup 1))
  have hAR : Disjoint (A : Set (dyadicTorusSubgroup 1)) ((A : Set _) + R) := by
    rw [Set.disjoint_left]
    rintro a ha ⟨a', ha', r, hr, rfl⟩
    simp only [A, R, Finset.coe_singleton, Set.mem_singleton_iff] at ha ha' hr
    subst a' r
    rw [zero_add] at ha
    exact allHalves_one_ne_zero ha
  have hR_nonrec : IsFinNonrecurrent (1 / 4) R := by
    rw [isFinNonrecurrent_def]
    refine ⟨A, ?_, ?_⟩
    · rw [card_dyadicTorusSubgroup 1]
      simp [A]
      norm_num
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hx, y, hy, rfl⟩ hr
      simp only [A, R, Finset.coe_singleton, Set.mem_singleton_iff] at hx hy hr
      subst x y
      rw [sub_self] at hr
      exact allHalves_one_ne_zero hr.symm
  have hB_boxes : IsFiniteDisjointUnionOfBoxes B :=
    isFiniteDisjointUnionOfBoxes_dyadicBoxUnion (by norm_num) _
  have hB_vol : volume.real B = 3 / 8 := by
    rw [volume_real_dyadicBoxUnion (by norm_num) (by norm_num) A]
    simp [A]
    norm_num
  have hdisj_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Disjoint B
        (B + (((↑) : dyadicTorusSubgroup 1 → UnitAddTorus (Fin 1)) '' R +
          torusZeroBall 1 ε)) := by
    let K : Set (UnitAddTorus (Fin 1)) :=
      B + ((↑) : dyadicTorusSubgroup 1 → UnitAddTorus (Fin 1)) '' R
    have hB_compact : IsCompact B := isCompact_dyadicBoxUnion (1 / 16) _
    have hK_compact : IsCompact K := hB_compact.add (((Set.toFinite R).image _).isCompact)
    have hBK_disj : Disjoint B K := disjoint_dyadicBoxUnion_add_of_disjoint (by norm_num) hAR
    have hsub_eq : B - K =
        (fun p : UnitAddTorus (Fin 1) × UnitAddTorus (Fin 1) ↦ p.1 - p.2) '' (B ×ˢ K) := by
      ext z; simp [Set.mem_sub]
    have hsub_closed : IsClosed (B - K) := by
      rw [hsub_eq]
      exact ((hB_compact.prod hK_compact).image (continuous_fst.sub continuous_snd)).isClosed
    have h0_notMem : (0 : UnitAddTorus (Fin 1)) ∉ B - K := by
      rintro ⟨b, hbB, k, hkK, hbk⟩
      exact Set.disjoint_left.mp hBK_disj hbB (sub_eq_zero.mp hbk ▸ hkK)
    obtain ⟨ε₀, hε₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hsub_closed.isOpen_compl 0 h0_notMem
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hε₀_pos)] with ε hε_pos hε_lt
    rw [← add_assoc, Set.disjoint_left]
    rintro b hbB ⟨k, hkK, v, hv, rfl⟩
    rw [torusZeroBall_eq_ball hε_pos] at hv
    exact hball_sub (Metric.ball_subset_ball hε_lt.le hv)
      ⟨k + v, hbB, k, hkK, add_sub_cancel_left k v⟩
  have hnot_dense : ¬ Dense (Set.range fun n : ℤ ↦ n • (0 : UnitAddTorus (Fin 1))) := by
    intro hdense
    have hrange : (Set.range fun n : ℤ ↦ n • (0 : UnitAddTorus (Fin 1))) = {0} := by
      ext x
      simp
    have hcl : closure ({0} : Set (UnitAddTorus (Fin 1))) = Set.univ := by
      rw [← hrange]
      exact hdense.closure_eq
    rw [isClosed_singleton.closure_eq] at hcl
    have hmem : ((allHalves 1 : dyadicTorusSubgroup 1) : UnitAddTorus (Fin 1)) ∈
        ({0} : Set (UnitAddTorus (Fin 1))) := hcl ▸ Set.mem_univ _
    exact coe_allHalves_one_ne_zero (Set.mem_singleton_iff.mp hmem)
  have hempty : {n : ℤ | n • (0 : UnitAddTorus (Fin 1)) ∈ B} = ∅ := by
    ext n
    simp only [zsmul_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h0B
    dsimp only [B] at h0B
    rw [dyadicBoxUnion_def, shrunkHalfCube_def] at h0B
    obtain ⟨_, ⟨t, htA, rfl⟩, u, hu, htu⟩ := h0B
    simp only [A, Finset.coe_singleton, Set.mem_singleton_iff] at htA
    subst t
    rw [AddSubgroup.coe_zero] at htu
    have hu0 : u = 0 := by simpa using htu
    subst hu0
    have hcoord := (mem_closedTorusBox.mp hu) 0
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := mem_closedCircleInterval.mp hcoord
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq_iff_sub_mem.mp hr0)
    simp only [zsmul_eq_mul, mul_one, sub_zero] at hk
    have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have hk_lt : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  refine ⟨hR_nonrec, hB_boxes, hB_vol, by linarith, hdisj_ev, hnot_dense, hempty, ?_⟩
  rw [hempty, intUpperDensity_empty]

end ZeroOrbitCounterexample

/-! ### 5. Sharpness and Non-Vacuity Benchmarks for Recurrence Predicates -/

section RecurrenceBenchmarks

/-- The singleton $\{0\} \subseteq \mathbb{Z}$ is density recurrent. -/
theorem isDensityRecurrent_singleton_zero : IsDensityRecurrent ({0} : Set ℤ) := by
  rw [isDensityRecurrent_def]
  intro A hA
  obtain ⟨a, ha⟩ := (infinite_of_intUpperDensity_pos hA).nonempty
  exact ⟨0, Set.mem_sub.mpr ⟨a, ha, a, ha, sub_self a⟩, Set.mem_singleton 0⟩

/-- The singleton $\{0\} \subseteq \mathbb{Z}$ is Bohr recurrent. -/
theorem isBohrRecurrent_singleton_zero : IsBohrRecurrent ({0} : Set ℤ) := by
  rw [isBohrRecurrent_def]
  intro d α ε hε
  refine ⟨0, Set.mem_singleton 0, fun j ↦ ?_⟩
  simp [hε]

/-- The singleton $\{1\} \subseteq \mathbb{Z}$ is not $2$-chromatically recurrent, as witnessed by
the parity $2$-coloring $n \mapsto n \bmod 2$. -/
theorem not_isChromaticRecurrentK_two_singleton_one :
    ¬ IsChromaticRecurrentK 2 ({1} : Set ℤ) := by
  rw [isChromaticRecurrentK_def]
  intro h
  obtain ⟨a, b, hab, hba⟩ := h (fun n : ℤ ↦ if (2 : ℤ) ∣ n then (0 : Fin 2) else 1)
  rw [Set.mem_singleton_iff] at hba
  have hb : b = a + 1 := by omega
  subst hb
  by_cases ha : (2 : ℤ) ∣ a
  · have hna : ¬ (2 : ℤ) ∣ (a + 1) := by omega
    simp [ha, hna] at hab
  · have ha1 : (2 : ℤ) ∣ (a + 1) := by omega
    simp [ha, ha1] at hab

/-- The singleton $\{1\} \subseteq \mathbb{Z}$ is not chromatically recurrent. -/
theorem not_isChromaticRecurrent_singleton_one :
    ¬ IsChromaticRecurrent ({1} : Set ℤ) := by
  rw [isChromaticRecurrent_def]
  intro h
  exact not_isChromaticRecurrentK_two_singleton_one (h 2)

/-- The singleton $\{1\} \subseteq \mathbb{Z}$ is not density recurrent. -/
theorem not_isDensityRecurrent_singleton_one :
    ¬ IsDensityRecurrent ({1} : Set ℤ) :=
  fun h ↦ not_isChromaticRecurrent_singleton_one h.isChromaticRecurrent

end RecurrenceBenchmarks

end Papers.arxiv_2108_01642
