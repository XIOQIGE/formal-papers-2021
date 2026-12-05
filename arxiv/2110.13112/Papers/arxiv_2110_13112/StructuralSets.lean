module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hester Graves, "The Minimal Euclidean
   Function on the Gaussian Integers", arXiv:2110.13112, https://arxiv.org/abs/2110.13112.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.EuclideanDomain.GaussianInt

import Mathlib.Tactic.FinCases

/-!
# Structural Sets and Octagonal Decompositions on the Gaussian Integers

This module formalizes Lenstra's characterization of Motzkin's minimal Euclidean function
$\phi_{\mathbb{Z}[i]}$ via the base-$(1 + i)$ digit-ball sets $B_n$
(`GaussianInt.baseOnePlusISet`), together with the closedness properties and octagonal
decompositions from the Introduction and Section 2 of Hester Graves, *The Minimal Euclidean
Function on the Gaussian Integers* (`arXiv:2110.13112`):

- **Lenstra's filtration identity**: preimages $\phi_{\mathbb{Z}[i]}^{-1}([0, n]) = B_n$,
  sublevel equivalence $\phi_{\mathbb{Z}[i]}(z) \le n \iff z \in B_n$, the infimum formula
  $\phi_{\mathbb{Z}[i]}(z) = \inf \{n \in \mathbb{N} \mid z \in B_n\}$, and the concrete
  example $\phi_{\mathbb{Z}[i]}(5) = 3$ via $5 \in B_4$, $5 \in B_3$, and $5 \notin B_2$.
- **Closedness and nestedness**: invariance of $B_n$, the octagonal snowflakes $S_n$
  (`GaussianInt.snowflakeSet`), and the doilies $D_n$ (`GaussianInt.doilySet`) under complex
  conjugation and unit multiplication (and full $B_0$-multiplication for $B_n$), scaling by
  $(1 + i)^j$ and division by $2^j$, and nestedness.
- **Snowflake decomposition**: explicit enumeration of $B_0 \setminus \{0\}$ and
  $B_1 \setminus \{0\}$, identification with $S_0$ and $S_1$, and the disjoint decomposition
  $B_n \setminus \{0\} = \bigsqcup_{j=0}^{\lfloor n/2 \rfloor} 2^j S_{n - 2j}$.
- **Doily decomposition and source erratum**: characterization of $D_n$, the disjoint partition
  $S_n = D_n \sqcup (1 + i) D_{n-1}$ ($n \ge 1$), the doily decomposition
  $B_n \setminus \{0\} = \bigsqcup_{j=0}^n (1 + i)^j D_{n - j}$, and a formal counterexample at
  $0 \in \mathbb{Z}[i]$ to the displayed formula $B_n = \coprod_{j=0}^n (1+i)^j D_{n-j}$ in the
  source.

## Main declarations

- `Papers.arxiv_2110_13112.lenstra_preimage_Iic_eq`,
  `Papers.arxiv_2110_13112.lenstra_le_iff`,
  `Papers.arxiv_2110_13112.minimalEuclideanFunction_eq_sInf_baseOnePlusISet`:
  Lenstra's characterization of $\phi_{\mathbb{Z}[i]}$ via $B_n$.
- `Papers.arxiv_2110_13112.five_mem_B4`, `Papers.arxiv_2110_13112.five_mem_B3`,
  `Papers.arxiv_2110_13112.five_not_mem_B2`,
  `Papers.arxiv_2110_13112.phi_five_eq_three`: verification that $\phi_{\mathbb{Z}[i]}(5) = 3$.
- `Papers.arxiv_2110_13112.baseOnePlusISet_conj_closed`,
  `Papers.arxiv_2110_13112.baseOnePlusISet_mul_B0_closed`,
  `Papers.arxiv_2110_13112.baseOnePlusISet_mul_one_add_i_pow`,
  `Papers.arxiv_2110_13112.baseOnePlusISet_div_two_pow`:
  structural closedness properties of $B_n$.
- `Papers.arxiv_2110_13112.snowflakeSet_conj_closed`,
  `Papers.arxiv_2110_13112.snowflakeSet_unit_closed`,
  `Papers.arxiv_2110_13112.snowflakeSet_mono_nested`:
  symmetries and nestedness of $S_n$.
- `Papers.arxiv_2110_13112.doilySet_eq_snowflakeSet_not_one_add_i_dvd`,
  `Papers.arxiv_2110_13112.doilySet_conj_closed`,
  `Papers.arxiv_2110_13112.doilySet_unit_closed`,
  `Papers.arxiv_2110_13112.doilySet_mono_nested`:
  characterization, symmetries, and nestedness of $D_n$.
- `Papers.arxiv_2110_13112.snowflakeSet_def_paper`,
  `Papers.arxiv_2110_13112.mainresult`,
  `Papers.arxiv_2110_13112.mainresult_pairwiseDisjoint`:
  octagonal snowflake definition and disjoint decomposition of $B_n \setminus \{0\}$.
- `Papers.arxiv_2110_13112.doilySet_def_paper`,
  `Papers.arxiv_2110_13112.snowflakes_and_doilies`,
  `Papers.arxiv_2110_13112.snowflakes_and_doilies_disjoint`,
  `Papers.arxiv_2110_13112.doily_mainresult`,
  `Papers.arxiv_2110_13112.doily_mainresult_pairwiseDisjoint`,
  `Papers.arxiv_2110_13112.erratum_doily_mainresult_counterexample`:
  doily decomposition of $S_n$ and $B_n \setminus \{0\}$, plus the counterexample at $0$.

## Source correspondence

Cites `main.tex` (`arXiv:2110.13112v1`):

- Equation `` (lines 151–153) and lines 159–163:
  `baseOnePlusISet_def_paper`, `lenstra_preimage_Iic_eq`, `lenstra_le_iff`,
  `minimalEuclideanFunction_eq_sInf_baseOnePlusISet`, `five_mem_B4`, `five_mem_B3`,
  `five_not_mem_B2`, `phi_five_eq_three`.
- Section 2, lines 217–219: `baseOnePlusISet_zero_eq`, `baseOnePlusISet_conj_closed`,
  `baseOnePlusISet_mul_B0_closed`, `baseOnePlusISet_mul_one_add_i_pow`,
  `baseOnePlusISet_div_two_pow`.
- Section 2, Definition `` (lines 228–232) and lines 430–434:
  `snowflakeSet_def_paper`, `snowflakeSet_conj_closed`, `snowflakeSet_unit_closed`,
  `snowflakeSet_mono_nested`, `snowflakeSet_zero_one_two_nested`,
  `snowflakeSet_zero_one_two_strictNested`.
- Section 2, Theorem `` (lines 437–448):
  `baseOnePlusISet_zero_sdiff_zero_eq`, `baseOnePlusISet_zero_sdiff_zero_eq_S0`,
  `baseOnePlusISet_one_sdiff_zero_eq`, `baseOnePlusISet_one_sdiff_zero_eq_S1`,
  `mainresult`, `mainresult_pairwiseDisjoint`.
- Section 2.1, Definition `` (lines 658–661) and lines 814–816:
  `doilySet_def_paper`, `doilySet_eq_snowflakeSet_not_one_add_i_dvd`, `doilySet_mono_nested`,
  `doilySet_conj_closed`, `doilySet_unit_closed`.
- Section 2.1, Lemma `` (lines 818–820):
  `snowflakes_and_doilies`, `snowflakes_and_doilies_disjoint`.
- Section 2.1, Theorem `` (lines 932–934):
  `doily_mainresult`, `doily_mainresult_pairwiseDisjoint`,
  `erratum_doily_mainresult_counterexample`.

## Formalization Notes

- In `main.tex` (`arXiv:2110.13112v1`), line 933 (the displayed
  equation of ``) writes $B_n = \coprod_{j=0}^n (1+i)^j D_{n-j}$,
  omitting `\setminus 0` on the left-hand side (the preceding sentence on line 932 correctly
  states $B_n \setminus 0$). Since $0 \in B_n$ while $0 \notin (1+i)^j D_{n-j}$ for every
  $j \le n$, the displayed equality fails at $0 \in \mathbb{Z}[i]$ for all $n \in \mathbb{N}$
  (`erratum_doily_mainresult_counterexample`); the true statement is
  $B_n \setminus \{0\} = \bigsqcup_{j=0}^n (1+i)^j D_{n-j}$ (`doily_mainresult`).
- Similarly, in the proof of `` at lines 448 and 450, the text writes
  $B_0 = S_0$, $B_1 = S_1$, and $B_{2k} = S_{2k}$ (the last also omitting the full union over
  $j \ge 1$) while proving the decomposition for $B_n \setminus \{0\}$, and Figure 5
  (lines 941 and 1041) labels $B_3 \setminus \{0\}$ as $B_3$.
-/

@[expose] public section

namespace Papers.arxiv_2110_13112

open GaussianInt EuclideanDomain Zsqrtd

/-! ### Lenstra's characterization and $\phi_{\mathbb{Z}[i]}(5) = 3$ -/

/-- Explicit base-$(1 + i)$ digit-sum characterization of $B_n$ using digits
$\{0, \pm 1, \pm i\}$. -/
theorem baseOnePlusISet_def_paper (n : ℕ) (z : GaussianInt) :
    z ∈ baseOnePlusISet n ↔
      ∃ v : Fin (n + 1) → GaussianInt,
        (∀ j, v j ∈ ({0, 1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Set GaussianInt)) ∧
          z = ∑ j : Fin (n + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) :=
  Iff.rfl

/-- Lenstra's sublevel preimage formula:
$\phi_{\mathbb{Z}[i]}^{-1}([0, n]) = B_n$ for every $n \in \mathbb{N}$. -/
theorem lenstra_preimage_Iic_eq (n : ℕ) :
    (minimalEuclideanFunction GaussianInt) ⁻¹' Set.Iic n = baseOnePlusISet n := by
  ext z
  exact minimalEuclideanFunction_gaussianInt_le_iff z n

/-- Sublevel equivalence for $\phi_{\mathbb{Z}[i]}$:
$\phi_{\mathbb{Z}[i]}(z) \le n \iff z \in B_n$ for all $z \in \mathbb{Z}[i]$ and
$n \in \mathbb{N}$. -/
theorem lenstra_le_iff (z : GaussianInt) (n : ℕ) :
    minimalEuclideanFunction GaussianInt z ≤ n ↔ z ∈ baseOnePlusISet n :=
  minimalEuclideanFunction_gaussianInt_le_iff z n

/-- Minimal Euclidean function formula in terms of the filtration $B_n$:
$\phi_{\mathbb{Z}[i]}(z) = \inf \{ n \in \mathbb{N} \mid z \in B_n \}$. -/
theorem minimalEuclideanFunction_eq_sInf_baseOnePlusISet (z : GaussianInt) :
    minimalEuclideanFunction GaussianInt z = sInf {n : ℕ | z ∈ baseOnePlusISet n} :=
  minimalEuclideanFunction_gaussianInt_eq_sInf z

/-- Witness $5 = -(1 + i)^4 + 1 \in B_4$. -/
theorem five_mem_B4 : (5 : GaussianInt) ∈ baseOnePlusISet 4 := by
  let v : Fin 5 → GaussianInt := fun j ↦
    if (j : ℕ) = 0 then 1 else if (j : ℕ) = 4 then -1 else 0
  have h5 : (5 : GaussianInt) = -((⟨1, 1⟩ : GaussianInt) ^ 4) + 1 := by decide
  refine ⟨v, fun j ↦ by fin_cases j <;> simp [v], ?_⟩
  rw [h5]
  decide

/-- Witness $5 = -i ((1 + i)^3 + (1 + i)^2 + (1 + i) + 1) \in B_3$. -/
theorem five_mem_B3 : (5 : GaussianInt) ∈ baseOnePlusISet 3 := by
  let v : Fin 4 → GaussianInt := fun _ ↦ ⟨0, -1⟩
  have h5 : (5 : GaussianInt) =
      (⟨0, -1⟩ : GaussianInt) *
        ((⟨1, 1⟩ : GaussianInt) ^ 3 + (⟨1, 1⟩ : GaussianInt) ^ 2 + ⟨1, 1⟩ + 1) := by
    decide
  refine ⟨v, fun _ ↦ by simp [v, isUnit_iff_eq], ?_⟩
  rw [h5]
  decide

/-- Non-membership $5 \notin B_2$. -/
theorem five_not_mem_B2 : (5 : GaussianInt) ∉ baseOnePlusISet 2 := by
  intro hmem
  have ho := (mem_octagonalBound_iff 2 5).mp (mem_octagonalBound_of_mem_baseOnePlusISet hmem)
  revert ho
  decide

/-- Concrete evaluation $\phi_{\mathbb{Z}[i]}(5) = 3$. -/
theorem phi_five_eq_three : minimalEuclideanFunction GaussianInt 5 = 3 := by
  have hle : minimalEuclideanFunction GaussianInt 5 ≤ 3 :=
    (lenstra_le_iff 5 3).mpr five_mem_B3
  have hnot : ¬ (minimalEuclideanFunction GaussianInt 5 ≤ 2) :=
    fun h ↦ five_not_mem_B2 ((lenstra_le_iff 5 2).mp h)
  omega

/-! ### Closedness, symmetries, and nestedness of $B_n$, $S_n$, and $D_n$ -/

/-- Explicit description of $B_0$: $B_0 = \{0, \pm 1, \pm i\}$. -/
theorem baseOnePlusISet_zero_eq :
    baseOnePlusISet 0 = {0, 1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := by
  ext z
  exact mem_baseOnePlusISet_zero_iff z

/-- For every $n \in \mathbb{N}$, $B_n$ is closed under complex conjugation. -/
theorem baseOnePlusISet_conj_closed (n : ℕ) {z : GaussianInt}
    (hz : z ∈ baseOnePlusISet n) : star z ∈ baseOnePlusISet n :=
  (star_mem_baseOnePlusISet_iff n z).mpr hz

/-- For every $n \in \mathbb{N}$, $B_n$ is closed under multiplication by any element of
$B_0 = \{0, \pm 1, \pm i\}$. -/
theorem baseOnePlusISet_mul_B0_closed (n : ℕ) {z v : GaussianInt}
    (hz : z ∈ baseOnePlusISet n) (hv : v ∈ baseOnePlusISet 0) :
    v * z ∈ baseOnePlusISet n := by
  rw [mem_baseOnePlusISet_zero_iff, mem_baseDigits_iff] at hv
  rcases hv with rfl | hu
  · simp [zero_mem_baseOnePlusISet]
  · exact (unit_mul_mem_baseOnePlusISet_iff hu n z).mpr hz

/-- Nestedness of the filtration $B_n$: $m \le n \implies B_m \subseteq B_n$. -/
theorem baseOnePlusISet_mono_nested {m n : ℕ} (hmn : m ≤ n) :
    baseOnePlusISet m ⊆ baseOnePlusISet n :=
  baseOnePlusISet_mono hmn

/-- Multiplying an element of $B_n$ by $(1 + i)^j$ lands in $B_{n + j}$. -/
theorem baseOnePlusISet_mul_one_add_i_pow (n j : ℕ) {z : GaussianInt}
    (hz : z ∈ baseOnePlusISet n) :
    (⟨1, 1⟩ : GaussianInt) ^ j * z ∈ baseOnePlusISet (n + j) :=
  one_add_i_pow_mul_mem_baseOnePlusISet hz

/-- Dividing an element $a + bi \in B_n$ with $2^j \mid a$ and $2^j \mid b$ by $2^j$ lands in
$B_{n - 2j}$. -/
theorem baseOnePlusISet_div_two_pow {n j : ℕ} {a b : ℤ}
    (hmem : (⟨a, b⟩ : GaussianInt) ∈ baseOnePlusISet n)
    (ha : (2 : ℤ) ^ j ∣ a) (hb : (2 : ℤ) ^ j ∣ b) :
    (⟨a / (2 : ℤ) ^ j, b / (2 : ℤ) ^ j⟩ : GaussianInt) ∈ baseOnePlusISet (n - 2 * j) := by
  rcases eq_or_ne (⟨a, b⟩ : GaussianInt) 0 with h0 | hz
  · have ha0 : a = 0 := congrArg Zsqrtd.re h0
    have hb0 : b = 0 := congrArg Zsqrtd.im h0
    subst ha0 hb0
    have hzero : (⟨0 / (2 : ℤ) ^ j, 0 / (2 : ℤ) ^ j⟩ : GaussianInt) = 0 := by ext <;> simp
    rw [hzero]
    exact zero_mem_baseOnePlusISet (n - 2 * j)
  · have hj_le : j ≤ GaussianInt.twoVal ⟨a, b⟩ :=
      (two_pow_dvd_iff_le_twoVal hz j).mp
        ((two_pow_dvd_iff j (⟨a, b⟩ : GaussianInt)).mpr ⟨ha, hb⟩)
    have htv := two_mul_twoVal_le_of_mem_baseOnePlusISet hmem
    have hj : 2 * j ≤ n := by omega
    let z' : GaussianInt := ⟨a / (2 : ℤ) ^ j, b / (2 : ℤ) ^ j⟩
    have hmul : (2 : GaussianInt) ^ j * z' = ⟨a, b⟩ := by
      have hpow : (2 : GaussianInt) ^ j = (((2 : ℤ) ^ j : ℤ) : GaussianInt) := by
        push_cast; rfl
      rw [hpow]
      ext
      · simp only [z', Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, mul_zero,
          add_zero]
        exact Int.mul_ediv_cancel' ha
      · simp only [z', Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero]
        exact Int.mul_ediv_cancel' hb
    have hmem' : (2 : GaussianInt) ^ j * z' ∈ baseOnePlusISet n := by
      rw [hmul]
      exact hmem
    exact div_two_pow_mem_baseOnePlusISet hmem' hj

/-- For every $n \in \mathbb{N}$, the snowflake $S_n$ is closed under complex conjugation. -/
theorem snowflakeSet_conj_closed (n : ℕ) {z : GaussianInt}
    (hz : z ∈ snowflakeSet n) : star z ∈ snowflakeSet n :=
  (star_mem_snowflakeSet_iff n z).mpr hz

/-- For every $n \in \mathbb{N}$, the snowflake $S_n$ is closed under multiplication by units of
$\mathbb{Z}[i]$. -/
theorem snowflakeSet_unit_closed (n : ℕ) {u z : GaussianInt} (hu : IsUnit u)
    (hz : z ∈ snowflakeSet n) : u * z ∈ snowflakeSet n :=
  (unit_mul_mem_snowflakeSet_iff hu n z).mpr hz

/-- Nestedness of the octagonal snowflakes: $m \le n \implies S_m \subseteq S_n$. -/
theorem snowflakeSet_mono_nested {m n : ℕ} (hmn : m ≤ n) :
    snowflakeSet m ⊆ snowflakeSet n :=
  snowflakeSet_mono hmn

/-- Initial nestedness $S_0 \subseteq S_1 \subseteq S_2$. -/
theorem snowflakeSet_zero_one_two_nested :
    snowflakeSet 0 ⊆ snowflakeSet 1 ∧ snowflakeSet 1 ⊆ snowflakeSet 2 :=
  ⟨snowflakeSet_mono (by omega), snowflakeSet_mono (by omega)⟩

/-- Strict initial nestedness $S_0 \subsetneq S_1 \subsetneq S_2$. -/
theorem snowflakeSet_zero_one_two_strictNested :
    snowflakeSet 0 ⊂ snowflakeSet 1 ∧ snowflakeSet 1 ⊂ snowflakeSet 2 := by
  refine ⟨⟨snowflakeSet_mono (by omega), fun h ↦ ?_⟩,
    ⟨snowflakeSet_mono (by omega), fun h ↦ ?_⟩⟩
  · have h11 : (⟨1, 1⟩ : GaussianInt) ∈ snowflakeSet 1 := by
      rw [mem_snowflakeSet_def]; decide
    have h0 := h h11
    rw [snowflakeSet_zero_eq] at h0
    revert h0; decide
  · have h31 : (⟨3, 1⟩ : GaussianInt) ∈ snowflakeSet 2 := by
      rw [mem_snowflakeSet_def]; decide
    have h1 := h h31
    rw [mem_snowflakeSet_def] at h1
    revert h1; decide

/-- The doily $D_n$ is the subset of elements of $S_n$ not divisible by $1 + i$. -/
theorem doilySet_eq_snowflakeSet_not_one_add_i_dvd (n : ℕ) :
    doilySet n = {z ∈ snowflakeSet n | ¬ (⟨1, 1⟩ : GaussianInt) ∣ z} := by
  ext z
  exact mem_doilySet_iff_mem_snowflakeSet n z

/-- For every $n \in \mathbb{N}$, the doily $D_n$ is closed under complex conjugation. -/
theorem doilySet_conj_closed (n : ℕ) {z : GaussianInt}
    (hz : z ∈ doilySet n) : star z ∈ doilySet n :=
  (star_mem_doilySet_iff n z).mpr hz

/-- For every $n \in \mathbb{N}$, the doily $D_n$ is closed under multiplication by units of
$\mathbb{Z}[i]$. -/
theorem doilySet_unit_closed (n : ℕ) {u z : GaussianInt} (hu : IsUnit u)
    (hz : z ∈ doilySet n) : u * z ∈ doilySet n :=
  (unit_mul_mem_doilySet_iff hu n z).mpr hz

/-- Nestedness of the doilies: $m \le n \implies D_m \subseteq D_n$. -/
theorem doilySet_mono_nested {m n : ℕ} (hmn : m ≤ n) :
    doilySet m ⊆ doilySet n :=
  doilySet_mono hmn

/-! ### Octagonal snowflakes and Graves' snowflake decomposition -/

/-- Coordinate definition of the $n$-th octagonal snowflake $S_n$:
$z \in S_n$ iff $z \ne 0$, $2 \nmid \gcd(\mathrm{Re}(z), \mathrm{Im}(z))$,
$|\mathrm{Re}(z)| \le w_n - 2$, $|\mathrm{Im}(z)| \le w_n - 2$, and
$|\mathrm{Re}(z)| + |\mathrm{Im}(z)| \le w_{n+1} - 3$. -/
theorem snowflakeSet_def_paper (n : ℕ) (z : GaussianInt) :
    z ∈ snowflakeSet n ↔
      z ≠ 0 ∧ ¬ (2 ∣ Int.gcd z.re z.im) ∧
        |z.re| ≤ (wSeq n : ℤ) - 2 ∧ |z.im| ≤ (wSeq n : ℤ) - 2 ∧
        |z.re| + |z.im| ≤ (wSeq (n + 1) : ℤ) - 3 :=
  mem_snowflakeSet_def n z

/-- Explicit enumeration of $B_0 \setminus \{0\} = \{\pm 1, \pm i\}$. -/
theorem baseOnePlusISet_zero_sdiff_zero_eq :
    baseOnePlusISet 0 \ {0} = {1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_baseOnePlusISet_zero_iff,
    mem_baseDigits_iff, isUnit_iff_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl, hz⟩
    · exact absurd rfl hz
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨?_, by decide⟩ <;> simp

/-- Base identity $B_0 \setminus \{0\} = S_0$. -/
theorem baseOnePlusISet_zero_sdiff_zero_eq_S0 :
    baseOnePlusISet 0 \ {0} = snowflakeSet 0 := by
  rw [baseOnePlusISet_zero_sdiff_zero_eq, snowflakeSet_zero_eq]

private lemma snowflakeSet_one_eq :
    snowflakeSet 1 =
      {1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩,
        ⟨2, 1⟩, ⟨2, -1⟩, ⟨-2, 1⟩, ⟨-2, -1⟩, ⟨1, 2⟩, ⟨1, -2⟩, ⟨-1, 2⟩, ⟨-1, -2⟩} := by
  ext z
  rw [snowflakeSet_def_paper]
  have hw1 : (wSeq 1 : ℤ) = 4 := rfl
  have hw2 : (wSeq (1 + 1) : ℤ) = 6 := rfl
  rw [hw1, hw2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rcases z with ⟨x, y⟩
    rintro ⟨hz0, hgcd, hre, him, hl1⟩
    simp only at hz0 hgcd hre him hl1
    rw [abs_le] at hre him
    have hx : x = 0 ∨ (x = 1 ∨ x = -1) ∨ (x = 2 ∨ x = -2) := by omega
    rcases hx with rfl | (rfl | rfl) | (rfl | rfl)
    · have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hgcd; decide
      · decide
      · exact absurd rfl hz0
      · decide
      · exfalso; revert hgcd; decide
    · have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1 : |y| ≤ 1 := by
        have habs : |(2 : ℤ)| = 2 := by decide
        omega
      rw [abs_le] at h1
      have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
      rcases hy with rfl | rfl | rfl
      · decide
      · exfalso; revert hgcd; decide
      · decide
    · have h1 : |y| ≤ 1 := by
        have habs : |(-2 : ℤ)| = 2 := by decide
        omega
      rw [abs_le] at h1
      have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
      rcases hy with rfl | rfl | rfl
      · decide
      · exfalso; revert hgcd; decide
      · decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Base identity $B_1 \setminus \{0\} = S_1$. -/
theorem baseOnePlusISet_one_sdiff_zero_eq_S1 :
    baseOnePlusISet 1 \ {0} = snowflakeSet 1 := by
  have h := baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet 1
  simpa [Finset.range_one] using h

/-- Explicit enumeration of the 16 elements of
$B_1 \setminus \{0\} = \{\pm 1, \pm i, \pm 1 \pm i, \pm 2 \pm i, \pm 1 \pm 2i\}$. -/
theorem baseOnePlusISet_one_sdiff_zero_eq :
    baseOnePlusISet 1 \ {0} =
      {1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩,
        ⟨2, 1⟩, ⟨2, -1⟩, ⟨-2, 1⟩, ⟨-2, -1⟩, ⟨1, 2⟩, ⟨1, -2⟩, ⟨-1, 2⟩, ⟨-1, -2⟩} := by
  rw [baseOnePlusISet_one_sdiff_zero_eq_S1, snowflakeSet_one_eq]

/-- **Snowflake Decomposition**: for every $n \in \mathbb{N}$,
$B_n \setminus \{0\} = \bigcup_{j=0}^{\lfloor n/2 \rfloor} 2^j S_{n - 2j}$. -/
theorem mainresult (n : ℕ) :
    baseOnePlusISet n \ {0} =
      ⋃ j ∈ Finset.range (n / 2 + 1),
        (fun z : GaussianInt ↦ (2 : GaussianInt) ^ j * z) '' snowflakeSet (n - 2 * j) :=
  baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet n

/-- Pairwise disjointness of the strata $\{2^j S_{n - 2j}\}_{j=0}^{\lfloor n/2 \rfloor}$ in
the snowflake decomposition of $B_n \setminus \{0\}$. -/
theorem mainresult_pairwiseDisjoint (n : ℕ) :
    (Finset.range (n / 2 + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ (fun z : GaussianInt ↦ (2 : GaussianInt) ^ j * z) '' snowflakeSet (n - 2 * j)) :=
  pairwiseDisjoint_two_pow_mul_snowflakeSet n

/-! ### Doilies, snowflake–doily decomposition, and doily main theorem -/

/-- Coordinate definition of the $n$-th doily $D_n$:
$z \in D_n$ iff $2 \nmid (\mathrm{Re}(z) + \mathrm{Im}(z))$,
$|\mathrm{Re}(z)| \le w_n - 2$, $|\mathrm{Im}(z)| \le w_n - 2$, and
$|\mathrm{Re}(z)| + |\mathrm{Im}(z)| \le w_{n+1} - 3$. -/
theorem doilySet_def_paper (n : ℕ) (z : GaussianInt) :
    z ∈ doilySet n ↔
      ¬ ((2 : ℤ) ∣ z.re + z.im) ∧
        |z.re| ≤ (wSeq n : ℤ) - 2 ∧ |z.im| ≤ (wSeq n : ℤ) - 2 ∧
        |z.re| + |z.im| ≤ (wSeq (n + 1) : ℤ) - 3 :=
  mem_doilySet_def n z

/-- For every $n \ge 1$, $S_n = D_n \cup (1 + i) D_{n - 1}$. -/
theorem snowflakes_and_doilies {n : ℕ} (hn : 1 ≤ n) :
    snowflakeSet n = doilySet n ∪ (fun d : GaussianInt ↦ ⟨1, 1⟩ * d) '' doilySet (n - 1) :=
  snowflakeSet_eq_doilySet_union hn

/-- Disjointness of $D_n$ and $(1 + i) D_{n - 1}$ for every $n \in \mathbb{N}$. -/
theorem snowflakes_and_doilies_disjoint (n : ℕ) :
    Disjoint (doilySet n) ((fun d : GaussianInt ↦ ⟨1, 1⟩ * d) '' doilySet (n - 1)) :=
  disjoint_doilySet_one_add_i_mul n

/-- **Doily Decomposition**: for every $n \in \mathbb{N}$,
$B_n \setminus \{0\} = \bigcup_{j=0}^n (1 + i)^j D_{n - j}$. -/
theorem doily_mainresult (n : ℕ) :
    baseOnePlusISet n \ {0} =
      ⋃ j ∈ Finset.range (n + 1),
        (fun d : GaussianInt ↦ (⟨1, 1⟩ : GaussianInt) ^ j * d) '' doilySet (n - j) :=
  baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet n

/-- Pairwise disjointness of the strata $\{(1 + i)^j D_{n - j}\}_{j=0}^n$ in the doily
decomposition of $B_n \setminus \{0\}$. -/
theorem doily_mainresult_pairwiseDisjoint (n : ℕ) :
    (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ (fun d : GaussianInt ↦ (⟨1, 1⟩ : GaussianInt) ^ j * d) '' doilySet (n - j)) :=
  pairwiseDisjoint_one_add_i_pow_mul_doilySet n

/-- Counterexample at $0 \in \mathbb{Z}[i]$ to the displayed formula
$B_n = \coprod_{j=0}^n (1 + i)^j D_{n - j}$ in the source: $0 \in B_n$ for all $n \in \mathbb{N}$,
whereas $0 \notin \bigcup_{j=0}^n (1 + i)^j D_{n - j}$. -/
theorem erratum_doily_mainresult_counterexample (n : ℕ) :
    (0 : GaussianInt) ∈ baseOnePlusISet n ∧
      (0 : GaussianInt) ∉
        ⋃ j ∈ Finset.range (n + 1),
          (fun d : GaussianInt ↦ (⟨1, 1⟩ : GaussianInt) ^ j * d) '' doilySet (n - j) := by
  refine ⟨zero_mem_baseOnePlusISet n, ?_⟩
  intro hmem
  have hdiff := (doily_mainresult n).symm.subset hmem
  exact hdiff.2 rfl

end Papers.arxiv_2110_13112
