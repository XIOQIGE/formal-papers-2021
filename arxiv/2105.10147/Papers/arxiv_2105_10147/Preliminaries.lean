module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingsheng Shen, Yang Yang, Zhengchun Zhou,
   "New Construction of Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence
   Sets", arXiv:2105.10147 (v1), https://arxiv.org/abs/2105.10147. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.PathConstruction
public import Mathlib.Data.ZMod.Units

/-!
# Preliminaries for Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence Sets

Formalizes Section 2 of Bingsheng Shen, Yang Yang, and Zhengchun Zhou,
*New Construction of Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence Sets*
(`arXiv:2105.10147v1`):

* Sequence operations over $\mathbb{Z}_q$: interleaving $\mathcal{I}(\mathbf{a}, \mathbf{b})$,
  modular phase shift $\mathbf{a} \oplus d$, concatenation $\mathbf{a} \mid \mathbf{b}$, additive
  negation $-\mathbf{a}$, and even-alphabet phase negation $\mathbf{a} \oplus (q / 2)$.
* Aperiodic cross-correlation and auto-correlation functions $R_{\mathbf{a}, \mathbf{b}}(\tau)$
  and $R_{\mathbf{A}, \mathbf{B}}(\tau)$ via $q$-th roots of unity $\xi = e^{2\pi i / q}$, bridged
  to `PaperLib.InformationTheory.aperiodicCrossCorr` and `PaperLib.InformationTheory.codeCrossCorr`.
* Complementary sequence sets (`IsCSS`), even-shift complementary sequence sets (`IsESCSS`),
  Z-complementary code sets (`IsZCCS`), mutually orthogonal complementary sequence sets (`IsMOCSS`),
  and complete complementary codes (`IsCCC`), bridged to `PaperLib.InformationTheory.IsTypeIZCCS`,
  `PaperLib.InformationTheory.IsCompleteComplementaryCode`, and
  `PaperLib.InformationTheory.IsGolayComplementarySet`.
* Family-size upper bounds: Suehiro–Hatori bound $M \le N$ for MOCSS (`mocss_card_le`), tight
  Feng–Fan–Zhou bound $M Z \le N L$ (`zccs_mul_le`) and $M \le N (L / Z)$ when $Z \mid L$
  (`zccs_card_le_of_dvd`), together with an explicit $6$-ary $(3, 2, 3, 2)$-ZCCS counterexample
  (`lemma2Counterexample_isZCCS`, `lemma2Counterexample_refutes_floor_bound`) refuting
  $M \le N \lfloor L / Z \rfloor$ when $Z \nmid L$ and $N \ge 2$.
* Little-endian base-$q$ representation $x = \sum_{k=0}^{m-1} x_k q^k$ (`littleEndianDigit`,
  `littleEndianDigitEquiv`, `littleEndianSplitEquiv`), extended Boolean function sequences
  (`ebfSeq`), and concrete verification of the $q = 3, m = 2$ example.

## Main declarations

* `Papers.arxiv_2105_10147.interleaveSeq`, `Papers.arxiv_2105_10147.shiftSeq`,
  `Papers.arxiv_2105_10147.concatSeq`, `Papers.arxiv_2105_10147.negSeq`,
  `Papers.arxiv_2105_10147.halfShiftSeq`
* `Papers.arxiv_2105_10147.seqChar`, `Papers.arxiv_2105_10147.codeChar`,
  `Papers.arxiv_2105_10147.seqCrossCorr`, `Papers.arxiv_2105_10147.seqAutoCorr`,
  `Papers.arxiv_2105_10147.setCrossCorr`, `Papers.arxiv_2105_10147.setAutoCorr`
* `Papers.arxiv_2105_10147.IsCSS`, `Papers.arxiv_2105_10147.IsESCSS`,
  `Papers.arxiv_2105_10147.IsZCCS`, `Papers.arxiv_2105_10147.IsMOCSS`,
  `Papers.arxiv_2105_10147.IsCCC`
* `Papers.arxiv_2105_10147.mocss_card_le`, `Papers.arxiv_2105_10147.zccs_mul_le`,
  `Papers.arxiv_2105_10147.zccs_card_le_of_dvd`,
  `Papers.arxiv_2105_10147.lemma2Counterexample_isZCCS`,
  `Papers.arxiv_2105_10147.lemma2Counterexample_refutes_floor_bound`
* `Papers.arxiv_2105_10147.littleEndianDigit`,
  `Papers.arxiv_2105_10147.littleEndianDigitEquiv`,
  `Papers.arxiv_2105_10147.littleEndianSplitEquiv`,
  `Papers.arxiv_2105_10147.ebfSeq`

## Source correspondence

* Section 2.1 (`Definitions 1–5`, Eq. (2), `Lemmas 1–2` / Eq. (7)):
  `seqCrossCorr`, `seqCrossCorr_neg`, `setCrossCorr`, `IsCSS`, `IsESCSS`, `IsZCCS`, `IsMOCSS`,
  `IsCCC`, `mocss_card_le`, `zccs_mul_le`, `zccs_card_le_of_dvd`.
* Section 2.2 (`Extended Boolean function`, `Example 1`):
  `littleEndianDigit`, `littleEndianDigitEquiv`, `ebfSeq`, `example1_x1`, `example1_x2`,
  `example1_x1_mul_x2_add_one`.
-/

@[expose] public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2105_10147

/-! ### Sequence Operations over `ZMod q` -/

section SequenceOperations

/-- Interleaved sequence $\mathcal{I}(\mathbf{a}, \mathbf{b}) = (a_0, b_0, a_1, b_1, \dots,
a_{L - 1}, b_{L - 1})$ of two length-$L$ sequences over $\mathbb{Z}_q$. -/
def interleaveSeq {q L : ℕ} (a b : Fin L → ZMod q) : Fin (2 * L) → ZMod q :=
  fun i ↦ if i.val % 2 = 0 then a ⟨i.val / 2, by omega⟩ else b ⟨i.val / 2, by omega⟩

/-- Definitional formula for `interleaveSeq`. -/
theorem interleaveSeq_def {q L : ℕ} (a b : Fin L → ZMod q) :
    interleaveSeq a b =
      fun i ↦ if i.val % 2 = 0 then a ⟨i.val / 2, by omega⟩ else b ⟨i.val / 2, by omega⟩ := rfl

/-- Evaluation of `interleaveSeq` at an even index $2 i$. -/
@[simp, grind =]
theorem interleaveSeq_two_mul {q L : ℕ} (a b : Fin L → ZMod q) (i : Fin L) :
    interleaveSeq a b ⟨2 * i.val, by omega⟩ = a i := by
  simp only [interleaveSeq, Nat.mul_mod_right, ↓reduceIte]
  congr 1
  ext
  dsimp only
  omega

/-- Evaluation of `interleaveSeq` at an odd index $2 i + 1$. -/
@[simp, grind =]
theorem interleaveSeq_two_mul_add_one {q L : ℕ} (a b : Fin L → ZMod q) (i : Fin L) :
    interleaveSeq a b ⟨2 * i.val + 1, by omega⟩ = b i := by
  have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
  simp only [interleaveSeq, ite_eq_right hmod]
  congr 1
  ext
  dsimp only
  omega

/-- Modular constant shift $\mathbf{a} \oplus d = (a_0 + d, \dots, a_{L - 1} + d)$ over
$\mathbb{Z}_q$. -/
def shiftSeq {q L : ℕ} (a : Fin L → ZMod q) (d : ZMod q) : Fin L → ZMod q :=
  fun i ↦ a i + d

/-- Definitional formula for `shiftSeq`. -/
theorem shiftSeq_def {q L : ℕ} (a : Fin L → ZMod q) (d : ZMod q) :
    shiftSeq a d = fun i ↦ a i + d := rfl

/-- Evaluation of `shiftSeq`. -/
@[simp, grind =]
theorem shiftSeq_apply {q L : ℕ} (a : Fin L → ZMod q) (d : ZMod q) (i : Fin L) :
    shiftSeq a d i = a i + d := rfl

/-- Concatenation $\mathbf{a} \mid \mathbf{b} = (a_0, \dots, a_{L_1 - 1}, b_0, \dots, b_{L_2 - 1})$
of two sequences over $\mathbb{Z}_q$. -/
def concatSeq {q L₁ L₂ : ℕ} (a : Fin L₁ → ZMod q) (b : Fin L₂ → ZMod q) :
    Fin (L₁ + L₂) → ZMod q :=
  Fin.append a b

/-- Definitional formula for `concatSeq`. -/
theorem concatSeq_def {q L₁ L₂ : ℕ} (a : Fin L₁ → ZMod q) (b : Fin L₂ → ZMod q) :
    concatSeq a b = Fin.append a b := rfl

/-- Evaluation of `concatSeq` on the left prefix `Fin.castAdd L₂ i`. -/
@[simp, grind =]
theorem concatSeq_castAdd {q L₁ L₂ : ℕ} (a : Fin L₁ → ZMod q) (b : Fin L₂ → ZMod q)
    (i : Fin L₁) :
    concatSeq a b (Fin.castAdd L₂ i) = a i :=
  Fin.append_left a b i

/-- Evaluation of `concatSeq` on the right suffix `Fin.natAdd L₁ j`. -/
@[simp, grind =]
theorem concatSeq_natAdd {q L₁ L₂ : ℕ} (a : Fin L₁ → ZMod q) (b : Fin L₂ → ZMod q)
    (j : Fin L₂) :
    concatSeq a b (Fin.natAdd L₁ j) = b j :=
  Fin.append_right a b j

/-- Entrywise additive inverse $-\mathbf{a}$ over $\mathbb{Z}_q$. -/
def negSeq {q L : ℕ} (a : Fin L → ZMod q) : Fin L → ZMod q :=
  fun i ↦ -a i

/-- Definitional formula for `negSeq`. -/
theorem negSeq_def {q L : ℕ} (a : Fin L → ZMod q) :
    negSeq a = fun i ↦ -a i := rfl

/-- Evaluation of `negSeq`. -/
@[simp, grind =]
theorem negSeq_apply {q L : ℕ} (a : Fin L → ZMod q) (i : Fin L) :
    negSeq a i = -a i := rfl

/-- Half-alphabet phase negation $\mathbf{a} \oplus (q / 2)$ over $\mathbb{Z}_q$ (which negates
complex roots of unity $\xi^{a_i + q / 2} = -\xi^{a_i}$ when $q$ is even). -/
def halfShiftSeq (q : ℕ) {L : ℕ} (a : Fin L → ZMod q) : Fin L → ZMod q :=
  shiftSeq a ((q / 2 : ℕ) : ZMod q)

/-- Definitional formula for `halfShiftSeq`. -/
theorem halfShiftSeq_def (q : ℕ) {L : ℕ} (a : Fin L → ZMod q) :
    halfShiftSeq q a = shiftSeq a ((q / 2 : ℕ) : ZMod q) := rfl

/-- Evaluation of `halfShiftSeq`. -/
@[simp, grind =]
theorem halfShiftSeq_apply (q : ℕ) {L : ℕ} (a : Fin L → ZMod q) (i : Fin L) :
    halfShiftSeq q a i = a i + ((q / 2 : ℕ) : ZMod q) := rfl

end SequenceOperations

/-! ### Complex Root-of-Unity Lift and Aperiodic Correlations -/

section AperiodicCorrelation

/-- Complex root-of-unity sequence $\xi^{\mathbf{a}} \in \mathbb{C}^L$ with $\xi = e^{2\pi i / q}$
associated to $\mathbf{a} \in \mathbb{Z}_q^L$. -/
noncomputable def seqChar (q : ℕ) (hq : 0 < q) {L : ℕ} (a : Fin L → ZMod q) : Fin L → ℂ :=
  fun i ↦ InformationTheory.rootOfUnity q hq (a i)

/-- Definitional formula for `seqChar`. -/
theorem seqChar_def (q : ℕ) (hq : 0 < q) {L : ℕ} (a : Fin L → ZMod q) :
    seqChar q hq a = fun i ↦ InformationTheory.rootOfUnity q hq (a i) := rfl

/-- Evaluation of `seqChar`. -/
@[simp, grind =]
theorem seqChar_apply (q : ℕ) (hq : 0 < q) {L : ℕ} (a : Fin L → ZMod q) (i : Fin L) :
    seqChar q hq a i = InformationTheory.rootOfUnity q hq (a i) := rfl

/-- Unit modulus $\lvert (\xi^{\mathbf{a}})_i \rvert = 1$ for every entry of `seqChar`. -/
theorem norm_seqChar (q : ℕ) (hq : 0 < q) {L : ℕ} (a : Fin L → ZMod q) (i : Fin L) :
    ‖seqChar q hq a i‖ = 1 :=
  InformationTheory.norm_rootOfUnity hq (a i)

/-- Phase-negation identity $\xi^{a + q / 2} = -\xi^a$ when $2 \mid q$ and $0 < q$. -/
theorem rootOfUnity_add_half {q : ℕ} (hq : 0 < q) (heven : 2 ∣ q) (x : ZMod q) :
    InformationTheory.rootOfUnity q hq (x + ((q / 2 : ℕ) : ZMod q)) =
      -InformationTheory.rootOfUnity q hq x := by
  rw [InformationTheory.rootOfUnity_add hq]
  have hmul : (((q / 2 : ℕ) : ZMod q)) = ((q / 2 : ℕ) : ZMod q) * ((1 : ℤ) : ZMod q) := by
    simp
  have hexp : InformationTheory.rootOfUnity q hq ((q / 2 : ℕ) : ZMod q) = -1 := by
    rw [hmul, InformationTheory.rootOfUnity_mul_div two_pos hq heven 1,
      InformationTheory.rootOfUnity_intCast two_pos 1]
    have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hexp, mul_neg_one]

/-- Complex root-of-unity matrix $\xi^{\mathbf{A}} \in \mathbb{C}^{N \times L}$ associated to an
$(N, L)$-sequence set $\mathbf{A}$ over $\mathbb{Z}_q$. -/
noncomputable def codeChar (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) (ZMod q)) : Matrix (Fin N) (Fin L) ℂ :=
  Matrix.of fun n i ↦ InformationTheory.rootOfUnity q hq (A n i)

/-- Definitional formula for `codeChar`. -/
theorem codeChar_def (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) (ZMod q)) :
    codeChar q hq A = Matrix.of fun n i ↦ InformationTheory.rootOfUnity q hq (A n i) := rfl

/-- Evaluation of `codeChar`. -/
@[simp, grind =]
theorem codeChar_apply (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) (ZMod q)) (n : Fin N) (i : Fin L) :
    codeChar q hq A n i = InformationTheory.rootOfUnity q hq (A n i) := rfl

/-- Unit modulus $\lvert (\xi^{\mathbf{A}})_{n, i} \rvert = 1$ for every entry of `codeChar`. -/
theorem norm_codeChar (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) (ZMod q)) (n : Fin N) (i : Fin L) :
    ‖codeChar q hq A n i‖ = 1 :=
  InformationTheory.norm_rootOfUnity hq (A n i)

/-- Aperiodic cross-correlation function (ACCF) $R_{\mathbf{a}, \mathbf{b}}(\tau)$ of two
length-$L$ $q$-ary sequences $\mathbf{a}, \mathbf{b} \in \mathbb{Z}_q^L$. -/
noncomputable def seqCrossCorr (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a b : Fin L → ZMod q) (τ : ℤ) : ℂ :=
  InformationTheory.aperiodicCrossCorr (seqChar q hq a) (seqChar q hq b) (-τ)

/-- Definitional formula for `seqCrossCorr`. -/
theorem seqCrossCorr_def (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a b : Fin L → ZMod q) (τ : ℤ) :
    seqCrossCorr q hq a b τ =
      InformationTheory.aperiodicCrossCorr (seqChar q hq a) (seqChar q hq b) (-τ) := rfl

/-- Representation of `seqCrossCorr` as a sum over all index pairs $(i, j) \in \{0, \dots,
L - 1\}^2$ satisfying $j - i = \tau$. -/
theorem seqCrossCorr_eq_sum_pairs (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a b : Fin L → ZMod q) (τ : ℤ) :
    seqCrossCorr q hq a b τ =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin L × Fin L ↦ (ij.2 : ℤ) - (ij.1 : ℤ) = τ),
        InformationTheory.rootOfUnity q hq (a ij.1 - b ij.2) := by
  rw [seqCrossCorr_def, InformationTheory.aperiodicCrossCorr_eq_sum_diffPairs]
  refine Finset.sum_congr ?_ fun ij _ ↦ ?_
  · ext ij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · simp only [seqChar_apply, InformationTheory.rootOfUnity_mul_star hq]

/-- Explicit piecewise formula for `seqCrossCorr`:
$\sum_{i = 0}^{L - 1 - \tau} \xi^{a_i - b_{i + \tau}}$ for $0 \le \tau \le L - 1$,
$\sum_{i = 0}^{L - 1 + \tau} \xi^{a_{i - \tau} - b_i}$ for $1 - L \le \tau \le -1$, and $0$
otherwise. -/
theorem seqCrossCorr_eq_ite (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a b : Fin L → ZMod q) (τ : ℤ) :
    seqCrossCorr q hq a b τ =
      if 0 ≤ τ then
        ∑ i : Fin L,
          if h : i.val + τ.natAbs < L then
            InformationTheory.rootOfUnity q hq (a i - b ⟨i.val + τ.natAbs, h⟩)
          else 0
      else
        ∑ i : Fin L,
          if h : i.val + τ.natAbs < L then
            InformationTheory.rootOfUnity q hq (a ⟨i.val + τ.natAbs, h⟩ - b i)
          else 0 := by
  rw [seqCrossCorr_def]
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · have hnegPos : 0 ≤ -τ := by omega
    have hnot : ¬ (0 ≤ τ) := by omega
    rw [InformationTheory.aperiodicCrossCorr_of_nonneg _ _ hnegPos, ite_eq_right hnot]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : (-τ).natAbs = τ.natAbs := Int.natAbs_neg τ
    simp only [habs, seqChar_apply, InformationTheory.rootOfUnity_mul_star hq]
  · simp only [neg_zero, InformationTheory.aperiodicCrossCorr_zero, le_refl, ↓reduceIte,
      Int.natAbs_zero, add_zero, Fin.isLt, ↓reduceDIte, Fin.eta, seqChar_apply,
      InformationTheory.rootOfUnity_mul_star hq]
  · have hnegLt : -τ < 0 := by omega
    have hnonneg : 0 ≤ τ := by omega
    rw [InformationTheory.aperiodicCrossCorr_of_neg _ _ hnegLt, ite_eq_left hnonneg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : (-τ).natAbs = τ.natAbs := Int.natAbs_neg τ
    simp only [habs, seqChar_apply, InformationTheory.rootOfUnity_mul_star hq]

/-- Vanishing of `seqCrossCorr` when $\lvert \tau \rvert \ge L$. -/
theorem seqCrossCorr_eq_zero_of_le (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a b : Fin L → ZMod q) {τ : ℤ} (hτ : (L : ℤ) ≤ |τ|) :
    seqCrossCorr q hq a b τ = 0 := by
  rw [seqCrossCorr_def]
  exact InformationTheory.aperiodicCrossCorr_eq_zero_of_le _ _ (by simpa [abs_neg] using hτ)

/-- Conjugate reflection symmetry $R_{\mathbf{b}, \mathbf{a}}(-\tau) = R_{\mathbf{a},
\mathbf{b}}^*(\tau)$. -/
theorem seqCrossCorr_neg (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a b : Fin L → ZMod q) (τ : ℤ) :
    seqCrossCorr q hq b a (-τ) = star (seqCrossCorr q hq a b τ) := by
  simp only [seqCrossCorr_def]
  exact InformationTheory.aperiodicCrossCorr_neg (seqChar q hq b) (seqChar q hq a) (-τ)

/-- Zero-lag cross-correlation $R_{\mathbf{a}, \mathbf{b}}(0) = \sum_{i = 0}^{L - 1}
\xi^{a_i - b_i}$. -/
@[simp, grind =]
theorem seqCrossCorr_zero (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a b : Fin L → ZMod q) :
    seqCrossCorr q hq a b 0 =
      ∑ i : Fin L, InformationTheory.rootOfUnity q hq (a i - b i) := by
  simp only [seqCrossCorr_def, neg_zero, InformationTheory.aperiodicCrossCorr_zero, seqChar_apply,
    InformationTheory.rootOfUnity_mul_star hq]

/-- Aperiodic auto-correlation function (AACF) $R_{\mathbf{a}}(\tau) := R_{\mathbf{a},
\mathbf{a}}(\tau)$ of a length-$L$ $q$-ary sequence $\mathbf{a}$. -/
noncomputable def seqAutoCorr (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a : Fin L → ZMod q) (τ : ℤ) : ℂ :=
  seqCrossCorr q hq a a τ

/-- Definitional formula for `seqAutoCorr`. -/
theorem seqAutoCorr_def (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a : Fin L → ZMod q) (τ : ℤ) :
    seqAutoCorr q hq a τ = seqCrossCorr q hq a a τ := rfl

/-- Reduction of `seqAutoCorr` to `seqCrossCorr`. -/
@[simp, grind =]
theorem seqAutoCorr_apply (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a : Fin L → ZMod q) (τ : ℤ) :
    seqAutoCorr q hq a τ = seqCrossCorr q hq a a τ := rfl

/-- Zero-lag auto-correlation $R_{\mathbf{a}}(0) = L$ for any $q$-ary sequence of length $L$. -/
theorem seqAutoCorr_zero (q : ℕ) (hq : 0 < q) {L : ℕ} (a : Fin L → ZMod q) :
    seqAutoCorr q hq a 0 = (L : ℂ) := by
  simp [seqAutoCorr_apply, sub_self, InformationTheory.rootOfUnity_zero]

/-- Conjugate reflection symmetry $R_{\mathbf{a}}(-\tau) = R_{\mathbf{a}}^*(\tau)$. -/
theorem seqAutoCorr_neg (q : ℕ) (hq : 0 < q) {L : ℕ} (a : Fin L → ZMod q) (τ : ℤ) :
    seqAutoCorr q hq a (-τ) = star (seqAutoCorr q hq a τ) :=
  seqCrossCorr_neg q hq a a τ

/-- Aperiodic cross-correlation function (ACCF) $R_{\mathbf{A}, \mathbf{B}}(\tau) =
\sum_{n = 0}^{N - 1} R_{\mathbf{a}_n, \mathbf{b}_n}(\tau)$ between two $(N, L)$-sequence sets
$\mathbf{A}, \mathbf{B}$ over $\mathbb{Z}_q$. -/
noncomputable def setCrossCorr (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A B : Matrix (Fin N) (Fin L) (ZMod q)) (τ : ℤ) : ℂ :=
  InformationTheory.codeCrossCorr (codeChar q hq A) (codeChar q hq B) (-τ)

/-- Definitional formula for `setCrossCorr`. -/
theorem setCrossCorr_def (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A B : Matrix (Fin N) (Fin L) (ZMod q)) (τ : ℤ) :
    setCrossCorr q hq A B τ =
      InformationTheory.codeCrossCorr (codeChar q hq A) (codeChar q hq B) (-τ) := rfl

/-- Row-sum expansion $R_{\mathbf{A}, \mathbf{B}}(\tau) = \sum_{n = 0}^{N - 1}
R_{\mathbf{a}_n, \mathbf{b}_n}(\tau)$ of `setCrossCorr`. -/
@[simp, grind =]
theorem setCrossCorr_eq_sum_rows (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A B : Matrix (Fin N) (Fin L) (ZMod q)) (τ : ℤ) :
    setCrossCorr q hq A B τ = ∑ n : Fin N, seqCrossCorr q hq (A n) (B n) τ := by
  rw [setCrossCorr_def, InformationTheory.codeCrossCorr_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rfl

/-- Vanishing of `setCrossCorr` when $\lvert \tau \rvert \ge L$. -/
theorem setCrossCorr_eq_zero_of_le (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A B : Matrix (Fin N) (Fin L) (ZMod q)) {τ : ℤ} (hτ : (L : ℤ) ≤ |τ|) :
    setCrossCorr q hq A B τ = 0 := by
  rw [setCrossCorr_eq_sum_rows]
  exact Finset.sum_eq_zero fun n _ ↦ seqCrossCorr_eq_zero_of_le q hq (A n) (B n) hτ

/-- Conjugate reflection symmetry $R_{\mathbf{B}, \mathbf{A}}(-\tau) =
R_{\mathbf{A}, \mathbf{B}}^*(\tau)$. -/
theorem setCrossCorr_neg (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A B : Matrix (Fin N) (Fin L) (ZMod q)) (τ : ℤ) :
    setCrossCorr q hq B A (-τ) = star (setCrossCorr q hq A B τ) := by
  simp only [setCrossCorr_def]
  exact InformationTheory.codeCrossCorr_neg (codeChar q hq B) (codeChar q hq A) (-τ)

/-- Aperiodic auto-correlation function (AACF) $R_{\mathbf{A}}(\tau) := R_{\mathbf{A},
\mathbf{A}}(\tau)$ of an $(N, L)$-sequence set $\mathbf{A}$ over $\mathbb{Z}_q$. -/
noncomputable def setAutoCorr (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) (ZMod q)) (τ : ℤ) : ℂ :=
  setCrossCorr q hq A A τ

/-- Definitional formula for `setAutoCorr`. -/
theorem setAutoCorr_def (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) (ZMod q)) (τ : ℤ) :
    setAutoCorr q hq A τ = setCrossCorr q hq A A τ := rfl

/-- Reduction of `setAutoCorr` to `setCrossCorr`. -/
@[simp, grind =]
theorem setAutoCorr_apply (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) (ZMod q)) (τ : ℤ) :
    setAutoCorr q hq A τ = setCrossCorr q hq A A τ := rfl

/-- Zero-lag auto-correlation $R_{\mathbf{A}}(0) = N L$ for an $(N, L)$-sequence set $\mathbf{A}$
over $\mathbb{Z}_q$. -/
theorem setAutoCorr_zero (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) (ZMod q)) :
    setAutoCorr q hq A 0 = (N : ℂ) * (L : ℂ) := by
  simp [setAutoCorr_apply, setCrossCorr_eq_sum_rows]

/-- Conjugate reflection symmetry $R_{\mathbf{A}}(-\tau) = R_{\mathbf{A}}^*(\tau)$. -/
theorem setAutoCorr_neg (q : ℕ) (hq : 0 < q) {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) (ZMod q)) (τ : ℤ) :
    setAutoCorr q hq A (-τ) = star (setAutoCorr q hq A τ) :=
  setCrossCorr_neg q hq A A τ

end AperiodicCorrelation

/-! ### CSS, ESCSS, ZCCS, MOCSS, and CCC Predicates and Layer-3 Bridges -/

section CodePredicates

/-- An $(N, L)$-sequence set $\mathbf{A}$ over $\mathbb{Z}_q$ is a complementary sequence set (CSS)
if $R_{\mathbf{A}}(\tau) = 0$ for all $\tau \neq 0$. -/
def IsCSS (q : ℕ) (hq : 0 < q) (N L : ℕ)
    (A : Matrix (Fin N) (Fin L) (ZMod q)) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → setAutoCorr q hq A τ = 0

/-- Definitional characterization of `IsCSS`. -/
theorem isCSS_def (q : ℕ) (hq : 0 < q) (N L : ℕ)
    (A : Matrix (Fin N) (Fin L) (ZMod q)) :
    IsCSS q hq N L A ↔ ∀ τ : ℤ, τ ≠ 0 → setAutoCorr q hq A τ = 0 := Iff.rfl

/-- Reduction of `IsCSS` to strictly positive shifts $\tau > 0$ via conjugate reflection
symmetry. -/
theorem isCSS_of_pos (q : ℕ) (hq : 0 < q) {N L : ℕ}
    {A : Matrix (Fin N) (Fin L) (ZMod q)}
    (hpos : ∀ τ : ℤ, 0 < τ → setAutoCorr q hq A τ = 0) :
    IsCSS q hq N L A := by
  intro τ hτ
  rcases lt_trichotomy τ 0 with hneg | rfl | hgt
  · rw [← neg_neg τ, setAutoCorr_neg, hpos (-τ) (by omega), star_zero]
  · exact (hτ rfl).elim
  · exact hpos τ hgt

/-- Equivalence between `IsCSS` and `InformationTheory.IsGolayComplementarySet` on the lifted
complex phase rows when $1 \le N$. -/
theorem isCSS_iff_isGolayComplementarySet (q : ℕ) (hq : 0 < q) {N L : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin L) (ZMod q)) :
    IsCSS q hq N L A ↔
      InformationTheory.IsGolayComplementarySet N L (fun n ↦ seqChar q hq (A n)) := by
  rw [isCSS_def, InformationTheory.isGolayComplementarySet_def]
  refine ⟨fun h ↦ ⟨hN, fun τ hτ ↦ ?_⟩, fun ⟨_, h⟩ τ hτ ↦ ?_⟩
  · have hneg := h (-τ) (neg_ne_zero.mpr hτ)
    simpa [setAutoCorr_apply, setCrossCorr_eq_sum_rows, seqAutoCorr_apply, seqCrossCorr_def]
      using hneg
  · have hneg := h (-τ) (neg_ne_zero.mpr hτ)
    simpa [setAutoCorr_apply, setCrossCorr_eq_sum_rows, seqAutoCorr_apply, seqCrossCorr_def]
      using hneg

/-- An $(N, L)$-sequence set $\mathbf{A}$ over $\mathbb{Z}_q$ is an even-shift complementary
sequence set (ESCSS) if $R_{\mathbf{A}}(\tau) = 0$ for all even integers $1 < \lvert \tau \rvert
\le L - 1$. -/
def IsESCSS (q : ℕ) (hq : 0 < q) (N L : ℕ)
    (A : Matrix (Fin N) (Fin L) (ZMod q)) : Prop :=
  ∀ τ : ℤ, Even τ → 1 < |τ| → |τ| ≤ (L : ℤ) - 1 → setAutoCorr q hq A τ = 0

/-- Definitional characterization of `IsESCSS`. -/
theorem isESCSS_def (q : ℕ) (hq : 0 < q) (N L : ℕ)
    (A : Matrix (Fin N) (Fin L) (ZMod q)) :
    IsESCSS q hq N L A ↔
      ∀ τ : ℤ, Even τ → 1 < |τ| → |τ| ≤ (L : ℤ) - 1 → setAutoCorr q hq A τ = 0 := Iff.rfl

/-- Equivalence of `IsESCSS` with vanishing of $R_{\mathbf{A}}(\tau)$ for all non-zero even
integers $\tau \neq 0$ (since $\lvert \tau \rvert \ge 2$ for every non-zero even integer and
$R_{\mathbf{A}}(\tau) = 0$ for $\lvert \tau \rvert \ge L$). -/
theorem isESCSS_iff_even_ne_zero (q : ℕ) (hq : 0 < q) (N L : ℕ)
    (A : Matrix (Fin N) (Fin L) (ZMod q)) :
    IsESCSS q hq N L A ↔ ∀ τ : ℤ, Even τ → τ ≠ 0 → setAutoCorr q hq A τ = 0 := by
  rw [isESCSS_def]
  constructor
  · intro h τ heven hne
    by_cases hle : |τ| ≤ (L : ℤ) - 1
    · rcases heven with ⟨k, rfl⟩
      have habs : 1 < |k + k| := by
        rcases abs_cases (k + k) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      exact h (k + k) ⟨k, rfl⟩ habs hle
    · exact setCrossCorr_eq_zero_of_le q hq A A (by omega)
  · intro h τ heven hgt _
    have hne : τ ≠ 0 := by
      rcases abs_cases τ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    exact h τ heven hne

/-- A family $\mathcal{A} = \{\mathbf{A}_0, \dots, \mathbf{A}_{M - 1}\}$ of $M$ matrices of size
$N \times L$ over $\mathbb{Z}_q$ is an $(M, N, L, Z)$-ZCCS if $R_{\mathbf{A}_i, \mathbf{A}_i}(0)
= N L$, $R_{\mathbf{A}_i, \mathbf{A}_i}(\tau) = 0$ for $1 \le \lvert \tau \rvert \le Z - 1$, and
$R_{\mathbf{A}_i, \mathbf{A}_j}(\tau) = 0$ for $i \neq j$ and $0 \le \lvert \tau \rvert \le
Z - 1$. -/
def IsZCCS (q : ℕ) (hq : 0 < q) (M N L Z : ℕ)
    (A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)) : Prop :=
  (∀ i : Fin M, setAutoCorr q hq (A i) 0 = (N : ℂ) * (L : ℂ)) ∧
    (∀ (i : Fin M) (τ : ℤ),
      1 ≤ |τ| → |τ| ≤ (Z : ℤ) - 1 → setAutoCorr q hq (A i) τ = 0) ∧
    (∀ (i j : Fin M) (τ : ℤ),
      i ≠ j → 0 ≤ |τ| → |τ| ≤ (Z : ℤ) - 1 → setCrossCorr q hq (A i) (A j) τ = 0)

/-- Definitional characterization of `IsZCCS`. -/
theorem isZCCS_def (q : ℕ) (hq : 0 < q) (M N L Z : ℕ)
    (A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)) :
    IsZCCS q hq M N L Z A ↔
      (∀ i : Fin M, setAutoCorr q hq (A i) 0 = (N : ℂ) * (L : ℂ)) ∧
        (∀ (i : Fin M) (τ : ℤ),
          1 ≤ |τ| → |τ| ≤ (Z : ℤ) - 1 → setAutoCorr q hq (A i) τ = 0) ∧
        (∀ (i j : Fin M) (τ : ℤ),
          i ≠ j → 0 ≤ |τ| → |τ| ≤ (Z : ℤ) - 1 → setCrossCorr q hq (A i) (A j) τ = 0) :=
  Iff.rfl

/-- Unified characterization of `IsZCCS` when $1 \le Z$: $R_{\mathbf{A}_i, \mathbf{A}_j}(\tau)$
equals $N L$ if $i = j \wedge \tau = 0$, and $0$ whenever $\lvert \tau \rvert \le Z - 1$ and
$\neg(i = j \wedge \tau = 0)$. -/
theorem isZCCS_iff_unified (q : ℕ) (hq : 0 < q) (M N L Z : ℕ) (hZ : 1 ≤ Z)
    (A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)) :
    IsZCCS q hq M N L Z A ↔
      ∀ (i j : Fin M) (τ : ℤ), |τ| ≤ (Z : ℤ) - 1 →
        setCrossCorr q hq (A i) (A j) τ =
          if i = j ∧ τ = 0 then (N : ℂ) * (L : ℂ) else 0 := by
  rw [isZCCS_def]
  constructor
  · rintro ⟨hself0, hselfPos, hcross⟩ i j τ hτ
    by_cases hij : i = j
    · subst hij
      by_cases hτ0 : τ = 0
      · subst hτ0
        simp only [and_self, ↓reduceIte]
        exact hself0 i
      · have hne : ¬ (i = i ∧ τ = 0) := fun h ↦ hτ0 h.2
        rw [ite_eq_right hne]
        exact hselfPos i τ (Int.one_le_abs hτ0) hτ
    · have hne : ¬ (i = j ∧ τ = 0) := fun h ↦ hij h.1
      rw [ite_eq_right hne]
      exact hcross i j τ hij (abs_nonneg τ) hτ
  · intro h
    refine ⟨fun i ↦ ?_, fun i τ h1 h2 ↦ ?_, fun i j τ hij _ h2 ↦ ?_⟩
    · have h0 := h i i 0 (by simp; omega)
      simp only [and_self, ↓reduceIte] at h0
      exact h0
    · have hne : ¬ (i = i ∧ τ = 0) := by
        rcases abs_cases τ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
      have ht := h i i τ h2
      rwa [ite_eq_right hne] at ht
    · have hne : ¬ (i = j ∧ τ = 0) := fun h0 ↦ hij h0.1
      have ht := h i j τ h2
      rwa [ite_eq_right hne] at ht

/-- Equivalence between `IsZCCS` and `InformationTheory.IsTypeIZCCS` when $1 \le Z$. -/
theorem isZCCS_iff_isTypeIZCCS (q : ℕ) (hq : 0 < q) (M N L Z : ℕ) (hZ : 1 ≤ Z)
    (A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)) :
    IsZCCS q hq M N L Z A ↔
      InformationTheory.IsTypeIZCCS M N Z L (fun m ↦ codeChar q hq (A m)) := by
  rw [isZCCS_iff_unified q hq M N L Z hZ, InformationTheory.isTypeIZCCS_def]
  constructor
  · intro h
    refine ⟨fun s t ↦ ?_, fun s t τ h1 h2 ↦ ?_⟩
    · have h0 := h s t 0 (by simp; omega)
      by_cases hst : s = t
      · subst hst
        simp only [and_self, ↓reduceIte, setCrossCorr_def, neg_zero] at h0
        simpa only [↓reduceIte, mul_comm] using h0
      · have hne : ¬ (s = t ∧ (0 : ℤ) = 0) := fun h0' ↦ hst h0'.1
        rw [ite_eq_right hne, setCrossCorr_def, neg_zero] at h0
        simpa only [ite_eq_right hst] using h0
    · have hneg := h s t (-τ) (by rw [abs_neg]; omega)
      have hne : ¬ (s = t ∧ -τ = 0) := by
        rcases abs_cases τ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
      rw [ite_eq_right hne, setCrossCorr_def, neg_neg] at hneg
      exact hneg
  · rintro ⟨h0, hpos⟩ i j τ hτ
    by_cases hτ0 : τ = 0
    · subst hτ0
      have hs := h0 i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte] at hs
        simp only [and_self, ↓reduceIte, setCrossCorr_def, neg_zero, hs, mul_comm]
      · have hne : ¬ (i = j ∧ (0 : ℤ) = 0) := fun h0' ↦ hij h0'.1
        rw [ite_eq_right hij] at hs
        rw [ite_eq_right hne, setCrossCorr_def, neg_zero]
        exact hs
    · have hne : ¬ (i = j ∧ τ = 0) := fun h0' ↦ hτ0 h0'.2
      rw [ite_eq_right hne, setCrossCorr_def]
      exact hpos i j (-τ) (by rw [abs_neg]; exact Int.one_le_abs hτ0) (by rw [abs_neg]; omega)

/-- An $(M, N, L)$-mutually orthogonal complementary sequence set (MOCSS) is an $(M, N, L,
L)$-ZCCS. -/
def IsMOCSS (q : ℕ) (hq : 0 < q) (M N L : ℕ)
    (A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)) : Prop :=
  IsZCCS q hq M N L L A

/-- Definitional characterization of `IsMOCSS`. -/
theorem isMOCSS_def (q : ℕ) (hq : 0 < q) (M N L : ℕ)
    (A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)) :
    IsMOCSS q hq M N L A ↔ IsZCCS q hq M N L L A := Iff.rfl

/-- Characterization of `IsMOCSS` across all integer shifts $\tau \in \mathbb{Z}$:
$R_{\mathbf{A}_i, \mathbf{A}_j}(\tau) = N L \cdot \delta_{i, j} \delta_{\tau, 0}$. -/
theorem isMOCSS_iff_forall (q : ℕ) (hq : 0 < q) (M N L : ℕ)
    (A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)) :
    IsMOCSS q hq M N L A ↔
      ∀ (i j : Fin M) (τ : ℤ),
        setCrossCorr q hq (A i) (A j) τ =
          if i = j ∧ τ = 0 then (N : ℂ) * (L : ℂ) else 0 := by
  rw [isMOCSS_def, isZCCS_def]
  constructor
  · rintro ⟨hself0, hselfPos, hcross⟩ i j τ
    by_cases hlt : |τ| ≤ (L : ℤ) - 1
    · by_cases hij : i = j
      · subst hij
        by_cases hτ0 : τ = 0
        · subst hτ0
          simp only [and_self, ↓reduceIte]
          exact hself0 i
        · have hne : ¬ (i = i ∧ τ = 0) := fun h ↦ hτ0 h.2
          rw [ite_eq_right hne]
          exact hselfPos i τ (Int.one_le_abs hτ0) hlt
      · have hne : ¬ (i = j ∧ τ = 0) := fun h ↦ hij h.1
        rw [ite_eq_right hne]
        exact hcross i j τ hij (abs_nonneg τ) hlt
    · have hle : (L : ℤ) ≤ |τ| := by omega
      by_cases h0 : i = j ∧ τ = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        exact hself0 i
      · rw [ite_eq_right h0]
        exact setCrossCorr_eq_zero_of_le q hq (A i) (A j) hle
  · intro h
    refine ⟨fun i ↦ ?_, fun i τ h1 _ ↦ ?_, fun i j τ hij _ _ ↦ ?_⟩
    · have h0 := h i i 0
      simp only [and_self, ↓reduceIte] at h0
      exact h0
    · have hne : ¬ (i = i ∧ τ = 0) := by
        rcases abs_cases τ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
      have ht := h i i τ
      rwa [ite_eq_right hne] at ht
    · have hne : ¬ (i = j ∧ τ = 0) := fun h0 ↦ hij h0.1
      have ht := h i j τ
      rwa [ite_eq_right hne] at ht

/-- Reduction of `IsMOCSS` to non-negative shifts $\tau \ge 0$ via conjugate reflection
symmetry. -/
theorem isMOCSS_of_nonneg (q : ℕ) (hq : 0 < q) {M N L : ℕ}
    {A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)}
    (hnonneg : ∀ (i j : Fin M) (τ : ℤ), 0 ≤ τ →
      setCrossCorr q hq (A i) (A j) τ =
        if i = j ∧ τ = 0 then (N : ℂ) * (L : ℂ) else 0) :
    IsMOCSS q hq M N L A := by
  rw [isMOCSS_iff_forall]
  intro i j τ
  by_cases hτ : 0 ≤ τ
  · exact hnonneg i j τ hτ
  · have hpos : 0 ≤ -τ := by omega
    have hne : ¬ (i = j ∧ τ = 0) := fun h ↦ hτ (by omega)
    have hne' : ¬ (j = i ∧ -τ = 0) := fun h ↦ hτ (by omega)
    rw [ite_eq_right hne]
    have hsym := setCrossCorr_neg q hq (A j) (A i) (-τ)
    rw [neg_neg] at hsym
    rw [hsym, hnonneg j i (-τ) hpos, ite_eq_right hne', star_zero]

/-- An $(M, L)$-complete complementary code (CCC) is an $(M, M, L)$-MOCSS. -/
def IsCCC (q : ℕ) (hq : 0 < q) (M L : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L) (ZMod q)) : Prop :=
  IsMOCSS q hq M M L A

/-- Definitional characterization of `IsCCC`. -/
theorem isCCC_def (q : ℕ) (hq : 0 < q) (M L : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L) (ZMod q)) :
    IsCCC q hq M L A ↔ IsMOCSS q hq M M L A := Iff.rfl

/-- Characterization of `IsCCC` across all integer shifts $\tau \in \mathbb{Z}$. -/
theorem isCCC_iff_forall (q : ℕ) (hq : 0 < q) (M L : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L) (ZMod q)) :
    IsCCC q hq M L A ↔
      ∀ (i j : Fin M) (τ : ℤ),
        setCrossCorr q hq (A i) (A j) τ =
          if i = j ∧ τ = 0 then (M : ℂ) * (L : ℂ) else 0 :=
  isMOCSS_iff_forall q hq M M L A

/-- Equivalence between `IsCCC` and `InformationTheory.IsCompleteComplementaryCode`. -/
theorem isCCC_iff_isCompleteComplementaryCode (q : ℕ) (hq : 0 < q) (M L : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L) (ZMod q)) :
    IsCCC q hq M L A ↔
      InformationTheory.IsCompleteComplementaryCode M M L (fun m ↦ codeChar q hq (A m)) := by
  rw [isCCC_iff_forall, InformationTheory.isCompleteComplementaryCode_def]
  refine ⟨fun h ↦ ⟨rfl, fun s t τ ↦ ?_⟩, fun ⟨_, h⟩ i j τ ↦ ?_⟩
  · have hneg := h s t (-τ)
    have hiff : (s = t ∧ -τ = 0) ↔ (s = t ∧ τ = 0) := by omega
    rw [setCrossCorr_def, neg_neg] at hneg
    simpa only [hiff, mul_comm] using hneg
  · have hneg := h i j (-τ)
    have hiff : (i = j ∧ -τ = 0) ↔ (i = j ∧ τ = 0) := by omega
    rw [setCrossCorr_def]
    simpa only [hiff, mul_comm] using hneg

end CodePredicates

/-! ### Family-Size Upper Bounds and Lemma 2 Counterexample -/

section FamilySizeBounds

/-- Elementary Bessel inequality on `Fin ι → Fin κ → ℂ`: if $w : \iota \to \kappa \to \mathbb{C}$
satisfies $\sum_{j \in \kappa} w(i, j) \overline{w(i', j)} = C \cdot \delta_{i, i'}$ for some
real $C > 0$, then for every $j_0 \in \kappa$, $\sum_{i \in \iota} \mathrm{normSq}(w(i, j_0))
\le C$. -/
private lemma bessel_coord_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (w : ι → κ → ℂ) (C : ℝ) (hC : 0 < C)
    (horth : ∀ i i' : ι, (∑ j : κ, w i j * star (w i' j)) = if i = i' then (C : ℂ) else 0)
    (j₀ : κ) :
    ∑ i : ι, Complex.normSq (w i j₀) ≤ C := by
  classical
  let v : ι → ℂ := fun i ↦ star (w i j₀)
  let u : κ → ℂ := fun j ↦ (if j = j₀ then (C : ℂ) else 0) - ∑ i : ι, v i * w i j
  have hnonneg : 0 ≤ ∑ j : κ, Complex.normSq (u j) :=
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (u j)
  have hexpand :
      ((∑ j : κ, Complex.normSq (u j) : ℝ) : ℂ) =
        ((C : ℂ) * ((C : ℂ) - ∑ i : ι, ((Complex.normSq (w i j₀) : ℝ) : ℂ))) := by
    have hconj : ∀ j : κ, ((Complex.normSq (u j) : ℝ) : ℂ) = u j * star (u j) := by
      intro j
      change ((Complex.normSq (u j) : ℝ) : ℂ) = u j * starRingEnd ℂ (u j)
      exact (Complex.mul_conj (u j)).symm
    rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun j _ ↦ hconj j)]
    have hmul : ∀ j : κ, u j * star (u j) =
        ((if j = j₀ then (C : ℂ) else 0) * star (if j = j₀ then (C : ℂ) else 0)) -
        ((if j = j₀ then (C : ℂ) else 0) * ∑ i : ι, star (v i) * star (w i j)) -
        ((∑ i : ι, v i * w i j) * star (if j = j₀ then (C : ℂ) else 0)) +
        ∑ i : ι, ∑ i' : ι, (v i * star (v i')) * (w i j * star (w i' j)) := by
      intro j
      simp only [u, Complex.star_def, map_sub, map_sum, map_mul]
      rw [sub_mul, mul_sub, mul_sub]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      have hterm : ∀ i i' : ι,
          v i * w i j * (starRingEnd ℂ (v i') * starRingEnd ℂ (w i' j)) =
            v i * starRingEnd ℂ (v i') * (w i j * starRingEnd ℂ (w i' j)) := fun i i' ↦ by ring
      have hsum :
          (∑ x : ι, ∑ x_1 : ι, v x * w x j * (starRingEnd ℂ (v x_1) * starRingEnd ℂ (w x_1 j))) =
            ∑ x : ι, ∑ x_1 : ι,
              v x * starRingEnd ℂ (v x_1) * (w x j * starRingEnd ℂ (w x_1 j)) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ hterm x x_1
      rw [Finset.sum_comm, hsum]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hmul j)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ j : κ, (if j = j₀ then (C : ℂ) else 0) * star (if j = j₀ then (C : ℂ) else 0)) =
        (C : ℂ) * (C : ℂ) := by
      have hif : ∀ j : κ,
          (if j = j₀ then (C : ℂ) else 0) * star (if j = j₀ then (C : ℂ) else 0) =
            if j = j₀ then (C : ℂ) * (C : ℂ) else 0 := fun j ↦ by
        by_cases hj : j = j₀ <;> simp [hj]
      rw [Finset.sum_congr rfl (fun j _ ↦ hif j), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ j₀)]
    have h2 : (∑ j : κ, (if j = j₀ then (C : ℂ) else 0) * ∑ i : ι, star (v i) * star (w i j)) =
        (C : ℂ) * ∑ i : ι, ((Complex.normSq (w i j₀) : ℝ) : ℂ) := by
      have hif : ∀ j : κ,
          ((if j = j₀ then (C : ℂ) else 0) * ∑ i : ι, star (v i) * star (w i j)) =
            if j = j₀ then (C : ℂ) * ∑ i : ι, star (v i) * star (w i j₀) else 0 := fun j ↦ by
        by_cases hj : j = j₀ <;> simp [hj]
      rw [Finset.sum_congr rfl (fun j _ ↦ hif j), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ j₀)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change starRingEnd ℂ (starRingEnd ℂ (w i j₀)) * starRingEnd ℂ (w i j₀) =
        ((Complex.normSq (w i j₀) : ℝ) : ℂ)
      rw [Complex.conj_conj, Complex.mul_conj]
    have h3 : (∑ j : κ, (∑ i : ι, v i * w i j) * star (if j = j₀ then (C : ℂ) else 0)) =
        (C : ℂ) * ∑ i : ι, ((Complex.normSq (w i j₀) : ℝ) : ℂ) := by
      have hif : ∀ j : κ,
          ((∑ i : ι, v i * w i j) * star (if j = j₀ then (C : ℂ) else 0)) =
            if j = j₀ then (C : ℂ) * ∑ i : ι, v i * w i j₀ else 0 := fun j ↦ by
        by_cases hj : j = j₀ <;> simp [hj, mul_comm]
      rw [Finset.sum_congr rfl (fun j _ ↦ hif j), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ j₀)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change starRingEnd ℂ (w i j₀) * w i j₀ = ((Complex.normSq (w i j₀) : ℝ) : ℂ)
      rw [mul_comm, Complex.mul_conj]
    have h4 : (∑ j : κ, ∑ i : ι, ∑ i' : ι, (v i * star (v i')) * (w i j * star (w i' j))) =
        (C : ℂ) * ∑ i : ι, ((Complex.normSq (w i j₀) : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      have hswap : ∀ i : ι,
          (∑ j : κ, ∑ i' : ι, (v i * star (v i')) * (w i j * star (w i' j))) =
            ∑ i' : ι, (v i * star (v i')) * ∑ j : κ, w i j * star (w i' j) := by
        intro i
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i' _ ↦ (Finset.mul_sum ..).symm
      rw [Finset.sum_congr rfl (fun i _ ↦ hswap i)]
      have hdiag : ∀ i : ι,
          (∑ i' : ι, (v i * star (v i')) * ∑ j : κ, w i j * star (w i' j)) =
            (C : ℂ) * ((Complex.normSq (w i j₀) : ℝ) : ℂ) := by
        intro i
        have hinner : ∀ i' : ι,
            (v i * star (v i')) * (∑ j : κ, w i j * star (w i' j)) =
              if i' = i then (C : ℂ) * ((Complex.normSq (w i j₀) : ℝ) : ℂ) else 0 := by
          intro i'
          rw [horth i i']
          by_cases hii : i = i'
          · subst hii
            rw [ite_eq_left rfl, ite_eq_left rfl]
            change (starRingEnd ℂ (w i j₀) * starRingEnd ℂ (starRingEnd ℂ (w i j₀))) * (C : ℂ) =
              (C : ℂ) * ((Complex.normSq (w i j₀) : ℝ) : ℂ)
            rw [Complex.conj_conj, mul_comm (starRingEnd ℂ (w i j₀)) (w i j₀), Complex.mul_conj,
              mul_comm]
          · have hii' : i' ≠ i := fun h ↦ hii h.symm
            rw [ite_eq_right hii, ite_eq_right hii', mul_zero]
        rw [Finset.sum_congr rfl (fun i' _ ↦ hinner i'), Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ i)]
      rw [Finset.sum_congr rfl (fun i _ ↦ hdiag i), ← Finset.mul_sum]
    rw [h1, h2, h3, h4]
    ring
  have hre := congrArg Complex.re hexpand
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.sub_re, Complex.re_sum,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hre] at hnonneg
  nlinarith

/-- Shifted code vector $w((m, k), (n, t)) \in \mathbb{C}$ on $\mathrm{Fin}\, N \times
\mathrm{Fin}\, (L + Z - 1)$ used in the ZCCS family-size bound. -/
private noncomputable def shiftedZCCSVec (q : ℕ) (hq : 0 < q) {M N L Z : ℕ}
    (A : Fin M → Matrix (Fin N) (Fin L) (ZMod q))
    (mk : Fin M × Fin Z) (nt : Fin N × Fin (L + Z - 1)) : ℂ :=
  if h : mk.2.val ≤ nt.2.val ∧ nt.2.val < mk.2.val + L then
    InformationTheory.rootOfUnity q hq (A mk.1 nt.1 ⟨nt.2.val - mk.2.val, by omega⟩)
  else 0

private lemma shiftedZCCSVec_bounds {q M N L Z : ℕ} {hq : 0 < q}
    {A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)} {m m' : Fin M} {k k' : Fin Z}
    {n : Fin N} {t : Fin (L + Z - 1)}
    (hne : shiftedZCCSVec q hq A (m, k) (n, t) * star (shiftedZCCSVec q hq A (m', k') (n, t)) ≠ 0) :
    (k.val ≤ t.val ∧ t.val < k.val + L) ∧ (k'.val ≤ t.val ∧ t.val < k'.val + L) := by
  by_cases h1 : k.val ≤ t.val ∧ t.val < k.val + L
  · by_cases h2 : k'.val ≤ t.val ∧ t.val < k'.val + L
    · exact ⟨h1, h2⟩
    · exfalso; apply hne; simp [shiftedZCCSVec, h2]
  · exfalso; apply hne; simp [shiftedZCCSVec, h1]

private lemma shiftedZCCSVec_inner (q : ℕ) (hq : 0 < q) {M N L Z : ℕ} (hZ : 1 ≤ Z)
    (A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)) (mk mk' : Fin M × Fin Z) :
    (∑ nt : Fin N × Fin (L + Z - 1),
      shiftedZCCSVec q hq A mk nt * star (shiftedZCCSVec q hq A mk' nt)) =
      setCrossCorr q hq (A mk.1) (A mk'.1) ((mk.2 : ℤ) - (mk'.2 : ℤ)) := by
  classical
  rcases mk with ⟨m, k⟩
  rcases mk' with ⟨m', k'⟩
  rw [Fintype.sum_prod_type, setCrossCorr_eq_sum_rows]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [seqCrossCorr_eq_sum_pairs]
  refine Finset.sum_bij_ne_zero
    (fun t _ hne ↦ ⟨⟨t.val - k.val, by have h := shiftedZCCSVec_bounds hne; omega⟩,
      ⟨t.val - k'.val, by have h := shiftedZCCSVec_bounds hne; omega⟩⟩)
    (fun t _ hne ↦ ?_)
    (fun t₁ _ hne₁ t₂ _ hne₂ heq ↦ ?_)
    (fun ij hij _ ↦ ?_)
    (fun t _ hne ↦ ?_)
  · have h := shiftedZCCSVec_bounds hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · have h1 := shiftedZCCSVec_bounds hne₁
    have h2 := shiftedZCCSVec_bounds hne₂
    have hv : t₁.val - k.val = t₂.val - k.val := congrArg (Fin.val ∘ Prod.fst) heq
    ext
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hkLt : k.val < Z := k.isLt
    have hij1 : ij.1.val < L := ij.1.isLt
    have hij2 : ij.2.val < L := ij.2.isLt
    have htLt : k.val + ij.1.val < L + Z - 1 := by omega
    refine ⟨⟨k.val + ij.1.val, htLt⟩, Finset.mem_univ _, ?_, ?_⟩
    · have hk1 : k.val ≤ k.val + ij.1.val ∧ k.val + ij.1.val < k.val + L := by omega
      have hk2 : k'.val ≤ k.val + ij.1.val ∧ k.val + ij.1.val < k'.val + L := by omega
      simp only [shiftedZCCSVec, dite_eq_left hk1, dite_eq_left hk2,
        InformationTheory.rootOfUnity_mul_star hq]
      exact norm_ne_zero_iff.mp (by rw [InformationTheory.norm_rootOfUnity]; exact one_ne_zero)
    · ext <;> simp; omega
  · have h := shiftedZCCSVec_bounds hne
    simp only [shiftedZCCSVec, dite_eq_left h.1, dite_eq_left h.2,
      InformationTheory.rootOfUnity_mul_star hq]

/-- Tight Feng–Fan–Zhou family-size bound: for any $(M, N, L, Z)$-ZCCS with $1 \le N$ and
$1 \le Z \le L$, the parameters satisfy $M Z \le N L$. -/
theorem zccs_mul_le (q : ℕ) (hq : 0 < q) {M N L Z : ℕ}
    (hN : 1 ≤ N) (hZ : 1 ≤ Z) (hZL : Z ≤ L)
    {A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)}
    (hZCCS : IsZCCS q hq M N L Z A) :
    M * Z ≤ N * L := by
  have hL : 1 ≤ L := le_trans hZ hZL
  have hunif := (isZCCS_iff_unified q hq M N L Z hZ A).mp hZCCS
  have horth : ∀ mk mk' : Fin M × Fin Z,
      (∑ nt : Fin N × Fin (L + Z - 1),
        shiftedZCCSVec q hq A mk nt * star (shiftedZCCSVec q hq A mk' nt)) =
      if mk = mk' then (((N * L : ℕ) : ℝ) : ℂ) else 0 := by
    intro mk mk'
    rw [shiftedZCCSVec_inner q hq hZ A mk mk']
    have hlt1 : mk.2.val < Z := mk.2.isLt
    have hlt2 : mk'.2.val < Z := mk'.2.isLt
    have hτ : |(mk.2 : ℤ) - (mk'.2 : ℤ)| ≤ (Z : ℤ) - 1 :=
      abs_sub_le_iff.mpr ⟨by omega, by omega⟩
    rw [hunif mk.1 mk'.1 ((mk.2 : ℤ) - (mk'.2 : ℤ)) hτ]
    have hiff : (mk.1 = mk'.1 ∧ (mk.2 : ℤ) - (mk'.2 : ℤ) = 0) ↔ mk = mk' := by
      rcases mk with ⟨m, k⟩
      rcases mk' with ⟨m', k'⟩
      simp only [Prod.mk.injEq, and_congr_right_iff]
      intro _
      exact ⟨fun hk ↦ Fin.ext (by omega), fun hk ↦ by subst hk; omega⟩
    by_cases hmk : mk = mk'
    · subst hmk
      simp [Nat.cast_mul]
    · have hne : ¬ (mk.1 = mk'.1 ∧ (mk.2 : ℤ) - (mk'.2 : ℤ) = 0) := fun h ↦ hmk (hiff.mp h)
      rw [ite_eq_right hne, ite_eq_right hmk]
  have hC : (0 : ℝ) < ((N * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hN hL)
  have ht0 : Z - 1 < L + Z - 1 := by omega
  have hslot : ∀ n : Fin N,
      ∑ mk : Fin M × Fin Z, Complex.normSq (shiftedZCCSVec q hq A mk (n, ⟨Z - 1, ht0⟩)) ≤
        ((N * L : ℕ) : ℝ) :=
    fun n ↦ bessel_coord_le (shiftedZCCSVec q hq A) ((N * L : ℕ) : ℝ) hC horth (n, ⟨Z - 1, ht0⟩)
  have hnorm1 : ∀ (n : Fin N) (mk : Fin M × Fin Z),
      Complex.normSq (shiftedZCCSVec q hq A mk (n, ⟨Z - 1, ht0⟩)) = 1 := by
    intro n mk
    have hkLt : mk.2.val < Z := mk.2.isLt
    have hcond : mk.2.val ≤ (⟨Z - 1, ht0⟩ : Fin (L + Z - 1)).val ∧
        (⟨Z - 1, ht0⟩ : Fin (L + Z - 1)).val < mk.2.val + L := by
      simp only
      omega
    simp only [shiftedZCCSVec, dite_eq_left hcond]
    rw [Complex.normSq_eq_norm_sq, InformationTheory.norm_rootOfUnity, one_pow]
  have hsumN : (∑ _n : Fin N, ((M * Z : ℕ) : ℝ)) ≤ ∑ _n : Fin N, ((N * L : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hleft : (∑ mk : Fin M × Fin Z,
        Complex.normSq (shiftedZCCSVec q hq A mk (n, ⟨Z - 1, ht0⟩))) = ((M * Z : ℕ) : ℝ) := by
      simp [hnorm1]
    rw [← hleft]
    exact hslot n
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsumN
  have hnat : N * (M * Z) ≤ N * (N * L) := by exact_mod_cast hsumN
  exact Nat.le_of_mul_le_mul_left hnat hN

/-- Division form of the tight ZCCS bound: for any $(M, N, L, Z)$-ZCCS with $1 \le N$ and
$1 \le Z \le L$, $M \le (N * L) / Z$. -/
theorem zccs_card_le_div (q : ℕ) (hq : 0 < q) {M N L Z : ℕ}
    (hN : 1 ≤ N) (hZ : 1 ≤ Z) (hZL : Z ≤ L)
    {A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)}
    (hZCCS : IsZCCS q hq M N L Z A) :
    M ≤ (N * L) / Z :=
  (Nat.le_div_iff_mul_le hZ).mpr (zccs_mul_le q hq hN hZ hZL hZCCS)

/-- Divisible case of the ZCCS bound: when $Z \mid L$ with $1 \le N$, $1 \le Z$, and $1 \le L$,
any $(M, N, L, Z)$-ZCCS satisfies $M \le N * (L / Z)$. -/
theorem zccs_card_le_of_dvd (q : ℕ) (hq : 0 < q) {M N L Z : ℕ}
    (hN : 1 ≤ N) (hZ : 1 ≤ Z) (hL : 1 ≤ L) (hdvd : Z ∣ L)
    {A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)}
    (hZCCS : IsZCCS q hq M N L Z A) :
    M ≤ N * (L / Z) := by
  have hZL : Z ≤ L := Nat.le_of_dvd hL hdvd
  have hdiv := zccs_card_le_div q hq hN hZ hZL hZCCS
  rwa [Nat.mul_div_assoc N hdvd] at hdiv

/-- Suehiro–Hatori bound: for any $(M, N, L)$-MOCSS with $1 \le N$ and $1 \le L$, the family size
satisfies $M \le N$. -/
theorem mocss_card_le (q : ℕ) (hq : 0 < q) {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {A : Fin M → Matrix (Fin N) (Fin L) (ZMod q)}
    (hMOCSS : IsMOCSS q hq M N L A) :
    M ≤ N := by
  have h := zccs_card_le_of_dvd q hq hN hL hL dvd_rfl hMOCSS
  rwa [Nat.div_self hL, mul_one] at h

/-- Explicit $6$-ary $(3, 2, 3, 2)$-ZCCS code family refuting the unguarded $M \le N \lfloor L /
Z \rfloor$ bound when $Z \nmid L$ and $N \ge 2$. -/
def lemma2Counterexample : Fin 3 → Matrix (Fin 2) (Fin 3) (ZMod 6)
  | ⟨0, _⟩ => Matrix.of fun r c ↦ match r.val, c.val with
    | 0, _ => 0
    | _, 1 => 0
    | _, _ => 3
  | ⟨1, _⟩ => Matrix.of fun r c ↦ match r.val, c.val with
    | 0, 0 => 2
    | 0, 1 => 0
    | 0, _ => 4
    | _, 0 => 5
    | _, 1 => 0
    | _, _ => 1
  | ⟨2, _⟩ => Matrix.of fun r c ↦ match r.val, c.val with
    | 0, 0 => 4
    | 0, 1 => 0
    | 0, _ => 2
    | _, 0 => 1
    | _, 1 => 0
    | _, _ => 5

private lemma sixth_root_sq :
    InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6) ^ 2 =
      InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6) - 1 := by
  set ω := InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6)
  have h3 : ω ^ 3 = -1 := by
    have hmul : ω ^ 3 = InformationTheory.rootOfUnity 6 (by omega)
        (((6 / 2 : ℕ) : ZMod 6) * ((1 : ℤ) : ZMod 6)) := by
      rw [← InformationTheory.rootOfUnity_natCast_mul (by omega) 3 1]
      rfl
    rw [hmul, InformationTheory.rootOfUnity_mul_div two_pos (by omega) (by decide) 1,
      InformationTheory.rootOfUnity_intCast two_pos 1]
    have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have hne : ω + 1 ≠ 0 := by
    have hre : ω.re = 1 / 2 := by
      have hexp : ω = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ω]
        rw [show (1 : ZMod 6) = ((1 : ℤ) : ZMod 6) from rfl,
          InformationTheory.rootOfUnity_intCast (by omega) 1]
        congr 1
        push_cast
        ring
      rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
    linarith
  have hfac : (ω + 1) * (ω ^ 2 - ω + 1) = 0 := by
    calc (ω + 1) * (ω ^ 2 - ω + 1) = ω ^ 3 + 1 := by ring
      _ = -1 + 1 := by rw [h3]
      _ = 0 := by ring
  have hquad := (mul_eq_zero.mp hfac).resolve_left hne
  exact eq_sub_of_add_eq (show ω ^ 2 + 1 = ω from by linear_combination hquad)

private lemma rootOfUnity_six_eq_pow (x : ZMod 6) :
    InformationTheory.rootOfUnity 6 (by omega) x =
      InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6) ^ x.val := by
  have hx : ((x.val : ℕ) : ZMod 6) * (1 : ZMod 6) = x := by
    rw [mul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [← hx]
  exact InformationTheory.rootOfUnity_natCast_mul (by omega) x.val 1

private def countSixDiff (m₁ m₂ : Fin 3) (τ : ℤ) (r : Fin 6) : ℕ :=
  (Finset.univ.filter (fun nij : Fin 2 × Fin 3 × Fin 3 ↦
    (nij.2.2 : ℤ) - (nij.2.1 : ℤ) = τ ∧
      (lemma2Counterexample m₁ nij.1 nij.2.1 -
        lemma2Counterexample m₂ nij.1 nij.2.2).val = r.val)).card

private lemma setCrossCorr_six_eq_count (m₁ m₂ : Fin 3) (τ : ℤ) :
    setCrossCorr 6 (by omega) (lemma2Counterexample m₁) (lemma2Counterexample m₂) τ =
      ∑ r : Fin 6, ((countSixDiff m₁ m₂ τ r : ℕ) : ℂ) *
        InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6) ^ r.val := by
  classical
  rw [setCrossCorr_eq_sum_rows]
  have hseq : ∀ n : Fin 2,
      seqCrossCorr 6 (by omega) (lemma2Counterexample m₁ n) (lemma2Counterexample m₂ n) τ =
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin 3 × Fin 3 ↦ (ij.2 : ℤ) - (ij.1 : ℤ) = τ),
          InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6) ^
            (lemma2Counterexample m₁ n ij.1 - lemma2Counterexample m₂ n ij.2).val := by
    intro n
    rw [seqCrossCorr_eq_sum_pairs]
    exact Finset.sum_congr rfl fun ij _ ↦ rootOfUnity_six_eq_pow _
  simp_rw [hseq, Finset.sum_filter]
  rw [← Fintype.sum_prod_type (f := fun nij : Fin 2 × Fin 3 × Fin 3 ↦
    if (nij.2.2 : ℤ) - (nij.2.1 : ℤ) = τ then
      InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6) ^
        (lemma2Counterexample m₁ nij.1 nij.2.1 - lemma2Counterexample m₂ nij.1 nij.2.2).val
    else 0)]
  let g : Fin 2 × Fin 3 × Fin 3 → Fin 6 := fun nij ↦
    ⟨(lemma2Counterexample m₁ nij.1 nij.2.1 -
      lemma2Counterexample m₂ nij.1 nij.2.2).val, ZMod.val_lt _⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 6)))
    (g := g) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_filter]
  have hterm : ∀ nij : Fin 2 × Fin 3 × Fin 3,
      (if g nij = r then
        (if (nij.2.2 : ℤ) - (nij.2.1 : ℤ) = τ then
          InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6) ^
            (lemma2Counterexample m₁ nij.1 nij.2.1 -
              lemma2Counterexample m₂ nij.1 nij.2.2).val else 0) else 0) =
      if (nij.2.2 : ℤ) - (nij.2.1 : ℤ) = τ ∧
          (lemma2Counterexample m₁ nij.1 nij.2.1 -
            lemma2Counterexample m₂ nij.1 nij.2.2).val = r.val then
        InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6) ^ r.val else 0 := by
    intro nij
    by_cases h1 : (nij.2.2 : ℤ) - (nij.2.1 : ℤ) = τ <;>
      by_cases h2 : (lemma2Counterexample m₁ nij.1 nij.2.1 -
        lemma2Counterexample m₂ nij.1 nij.2.2).val = r.val <;>
      simp [g, Fin.ext_iff, h1, h2]
  rw [Finset.sum_congr rfl (fun nij _ ↦ hterm nij), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, countSixDiff]

private lemma lemma2Counterexample_check :
    ∀ (i j t : Fin 3),
      let τ : ℤ := (t.val : ℤ) - 1
      let c := fun r : Fin 6 ↦ countSixDiff i j τ r
      (c 0 : ℤ) - (c 2 : ℤ) - (c 3 : ℤ) + (c 5 : ℤ) =
        (if i = j ∧ τ = 0 then 6 else 0) ∧
      (c 1 : ℤ) + (c 2 : ℤ) - (c 4 : ℤ) - (c 5 : ℤ) = 0 := by
  decide

/-- `lemma2Counterexample` is a valid $6$-ary $(3, 2, 3, 2)$-ZCCS. -/
theorem lemma2Counterexample_isZCCS :
    IsZCCS 6 (by omega) 3 2 3 2 lemma2Counterexample := by
  rw [isZCCS_iff_unified 6 (by omega) 3 2 3 2 (by omega)]
  set ω := InformationTheory.rootOfUnity 6 (by omega) (1 : ZMod 6)
  have hω2 : ω ^ 2 = ω - 1 := sixth_root_sq
  have hω3 : ω ^ 3 = -1 := by
    calc ω ^ 3 = ω * ω ^ 2 := by ring
      _ = ω * (ω - 1) := by rw [hω2]
      _ = ω ^ 2 - ω := by ring
      _ = (ω - 1) - ω := by rw [hω2]
      _ = -1 := by ring
  have hω4 : ω ^ 4 = -ω := by rw [show ω ^ 4 = ω ^ 3 * ω from by ring, hω3]; ring
  have hω5 : ω ^ 5 = 1 - ω := by rw [show ω ^ 5 = ω ^ 3 * ω ^ 2 from by ring, hω3, hω2]; ring
  intro i j τ hτ
  have ⟨hτ1, hτ2⟩ := abs_le.mp hτ
  let t : Fin 3 := ⟨(τ + 1).toNat, by omega⟩
  have ht : τ = (t.val : ℤ) - 1 := by
    simp only [t]
    omega
  rw [ht, setCrossCorr_six_eq_count, Fin.sum_univ_six]
  let c : Fin 6 → ℂ := fun r ↦ ((countSixDiff i j ((t.val : ℤ) - 1) r : ℕ) : ℂ)
  change c 0 * ω ^ 0 + c 1 * ω ^ 1 + c 2 * ω ^ 2 + c 3 * ω ^ 3 + c 4 * ω ^ 4 + c 5 * ω ^ 5 = _
  rw [pow_zero, pow_one, hω2, hω3, hω4, hω5]
  have hchk := lemma2Counterexample_check i j t
  have h1 : c 0 - c 2 - c 3 + c 5 =
      if i = j ∧ (t.val : ℤ) - 1 = 0 then (2 : ℂ) * (3 : ℂ) else 0 := by
    have h1Z := hchk.1
    by_cases hij : i = j ∧ (t.val : ℤ) - 1 = 0
    · rw [ite_eq_left hij] at h1Z ⊢
      have hC := congrArg (Int.cast : ℤ → ℂ) h1Z
      push_cast at hC
      linear_combination hC
    · rw [ite_eq_right hij] at h1Z ⊢
      have hC := congrArg (Int.cast : ℤ → ℂ) h1Z
      push_cast at hC
      exact hC
  have h2 : c 1 + c 2 - c 4 - c 5 = 0 := by
    have hC := congrArg (Int.cast : ℤ → ℂ) hchk.2
    push_cast at hC
    exact hC
  calc
    c 0 * 1 + c 1 * ω + c 2 * (ω - 1) + c 3 * -1 + c 4 * -ω + c 5 * (1 - ω)
      = (c 0 - c 2 - c 3 + c 5) + (c 1 + c 2 - c 4 - c 5) * ω := by ring
    _ = (if i = j ∧ (t.val : ℤ) - 1 = 0 then (2 : ℂ) * (3 : ℂ) else 0) + 0 * ω := by
        rw [h1, h2]
    _ = if i = j ∧ (t.val : ℤ) - 1 = 0 then (2 : ℂ) * (3 : ℂ) else 0 := by ring

/-- `lemma2Counterexample` is a $6$-ary $(3, 2, 3, 2)$-ZCCS with family size $M = 3 > 2 =
N \lfloor L / Z \rfloor$, refuting the unguarded bound $M \le N \lfloor L / Z \rfloor$ when
$Z \nmid L$ and $N \ge 2$. -/
theorem lemma2Counterexample_refutes_floor_bound :
    IsZCCS 6 (by omega) 3 2 3 2 lemma2Counterexample ∧ ¬ (3 ≤ 2 * (3 / 2)) :=
  ⟨lemma2Counterexample_isZCCS, by decide⟩

end FamilySizeBounds

/-! ### Little-Endian Base-`q` Radix Coordinates and Extended Boolean Functions -/

section ExtendedBooleanFunctions

/-- Little-endian base-$q$ digit $x_k := \lfloor x / q^k \rfloor \bmod q \in \{0, \dots, q - 1\}$
for $x \in \{0, \dots, q^m - 1\}$ and $k \in \{0, \dots, m - 1\}$. -/
def littleEndianDigit (q m : ℕ) (hq : 0 < q) (x : Fin (q ^ m)) (k : Fin m) : Fin q :=
  ⟨(x.val / q ^ k.val) % q, Nat.mod_lt _ hq⟩

/-- Definitional formula for `littleEndianDigit`. -/
theorem littleEndianDigit_def (q m : ℕ) (hq : 0 < q) (x : Fin (q ^ m)) (k : Fin m) :
    littleEndianDigit q m hq x k = ⟨(x.val / q ^ k.val) % q, Nat.mod_lt _ hq⟩ := rfl

/-- Underlying natural number value of `littleEndianDigit`. -/
@[simp, grind =]
theorem littleEndianDigit_val (q m : ℕ) (hq : 0 < q) (x : Fin (q ^ m)) (k : Fin m) :
    (littleEndianDigit q m hq x k).val = (x.val / q ^ k.val) % q := rfl

/-- Little-endian positional reconstruction $x = \sum_{k = 0}^{m - 1} x_k q^k$. -/
theorem sum_littleEndianDigit_mul_pow (q m : ℕ) (hq : 0 < q) (x : Fin (q ^ m)) :
    ∑ k : Fin m, (littleEndianDigit q m hq x k).val * q ^ k.val = x.val := by
  induction m with
  | zero =>
    have hx : x.val < 1 := by simpa using x.isLt
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hqLt : x.val / q < q ^ m := by
      rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]
      exact x.isLt
    let x' : Fin (q ^ m) := ⟨x.val / q, hqLt⟩
    have hhead :
        (littleEndianDigit q (m + 1) hq x 0).val * q ^ (0 : Fin (m + 1)).val = x.val % q := by
      simp
    have htail : ∀ k : Fin m,
        (littleEndianDigit q (m + 1) hq x k.succ).val * q ^ k.succ.val =
          q * ((littleEndianDigit q m hq x' k).val * q ^ k.val) := by
      intro k
      simp only [littleEndianDigit_val, Fin.val_succ, x']
      have hpow : q ^ (k.val + 1) = q * q ^ k.val := pow_succ' q k.val
      rw [hpow, ← Nat.div_div_eq_div_mul]
      ring
    rw [hhead, Finset.sum_congr rfl (fun k _ ↦ htail k), ← Finset.mul_sum, ih x']
    dsimp [x']
    exact Nat.mod_add_div x.val q

/-- Strict upper bound $\sum_{k = 0}^{m - 1} d_k q^k < q^m$ for any base-$q$ digit tuple
$d \in \{0, \dots, q - 1\}^m$. -/
theorem sum_fin_mul_pow_lt (q m : ℕ) (d : Fin m → Fin q) :
    ∑ k : Fin m, (d k).val * q ^ k.val < q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hhead : (d 0).val * q ^ (0 : Fin (m + 1)).val = (d 0).val := by simp
    have htail : (∑ k : Fin m, (d k.succ).val * q ^ k.succ.val) =
        q * ∑ k : Fin m, (d k.succ).val * q ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_succ, pow_succ]
      ring
    rw [hhead, htail, pow_succ]
    have hih := ih (fun k ↦ d k.succ)
    have hd0 : (d 0).val < q := (d 0).isLt
    nlinarith

/-- Little-endian base-$q$ digit bijection `Fin (q ^ m) ≃ (Fin m → Fin q)`. -/
def littleEndianDigitEquiv (q m : ℕ) (hq : 0 < q) : Fin (q ^ m) ≃ (Fin m → Fin q) where
  toFun := littleEndianDigit q m hq
  invFun d := ⟨∑ k : Fin m, (d k).val * q ^ k.val, sum_fin_mul_pow_lt q m d⟩
  left_inv x := Fin.ext (sum_littleEndianDigit_mul_pow q m hq x)
  right_inv d := by
    induction m with
    | zero =>
      ext k
      exact k.elim0
    | succ m ih =>
      have hdivEq : (∑ k : Fin (m + 1), (d k).val * q ^ k.val) / q =
          ∑ k : Fin m, (d k.succ).val * q ^ k.val := by
        rw [Fin.sum_univ_succ]
        have h0 : (d 0).val * q ^ (0 : Fin (m + 1)).val = (d 0).val := by simp
        have hsucc : (∑ k : Fin m, (d k.succ).val * q ^ k.succ.val) =
            (∑ k : Fin m, (d k.succ).val * q ^ k.val) * q := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Fin.val_succ, pow_succ]
          ring
        rw [h0, hsucc, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (d 0).isLt, zero_add]
      ext k
      cases k using Fin.cases with
      | zero =>
        simp only [littleEndianDigit_val, Fin.val_zero, pow_zero, Nat.div_one]
        rw [Fin.sum_univ_succ]
        have h0 : (d 0).val * q ^ (0 : Fin (m + 1)).val = (d 0).val := by simp
        have hsucc : (∑ k : Fin m, (d k.succ).val * q ^ k.succ.val) =
            (∑ k : Fin m, (d k.succ).val * q ^ k.val) * q := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.val_succ, pow_succ]
          ring
        rw [h0, hsucc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (d 0).isLt]
      | succ k =>
        simp only [littleEndianDigit_val, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
          hdivEq]
        have hih := congrArg (fun f ↦ (f k).val) (ih (fun j ↦ d j.succ))
        simpa [littleEndianDigit_val] using hih

/-- Forward application of `littleEndianDigitEquiv`. -/
@[simp, grind =]
theorem littleEndianDigitEquiv_apply (q m : ℕ) (hq : 0 < q) (x : Fin (q ^ m)) :
    littleEndianDigitEquiv q m hq x = littleEndianDigit q m hq x := rfl

/-- Underlying natural number value of `(littleEndianDigitEquiv q m hq).symm d`. -/
@[simp, grind =]
theorem littleEndianDigitEquiv_symm_val (q m : ℕ) (hq : 0 < q) (d : Fin m → Fin q) :
    ((littleEndianDigitEquiv q m hq).symm d).val = ∑ k : Fin m, (d k).val * q ^ k.val := rfl

/-- Extensionality for `Fin (q ^ m)` via `littleEndianDigit`. -/
theorem eq_of_littleEndianDigit_eq {q m : ℕ} (hq : 0 < q) {x y : Fin (q ^ m)}
    (h : ∀ k : Fin m, littleEndianDigit q m hq x k = littleEndianDigit q m hq y k) :
    x = y :=
  (littleEndianDigitEquiv q m hq).injective (funext h)

/-- Single-digit modular shift of a little-endian base-$q$ tuple at coordinate
$k \in \mathrm{Fin}\, m$. -/
def shiftDigitTuple (q m : ℕ) (hq : 0 < q) (k : Fin m) (δ : ZMod q)
    (d : Fin m → Fin q) : Fin m → Fin q :=
  Function.update d k ⟨((d k).val + δ.val) % q, Nat.mod_lt _ hq⟩

/-- Evaluation of `shiftDigitTuple` at the shifted coordinate $k$. -/
@[simp, grind =]
theorem shiftDigitTuple_self (q m : ℕ) (hq : 0 < q) (k : Fin m) (δ : ZMod q)
    (d : Fin m → Fin q) :
    ((shiftDigitTuple q m hq k δ d k).val : ZMod q) = ((d k).val : ZMod q) + δ := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  simp only [shiftDigitTuple, Function.update_self]
  rw [ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- Evaluation of `shiftDigitTuple` at an unchanged coordinate $j \neq k$. -/
@[simp, grind =]
theorem shiftDigitTuple_of_ne (q m : ℕ) (hq : 0 < q) {j k : Fin m} (hjk : j ≠ k)
    (δ : ZMod q) (d : Fin m → Fin q) :
    shiftDigitTuple q m hq k δ d j = d j :=
  Function.update_of_ne hjk _ d

/-- Little-endian radix splitting `Fin (q ^ (a + b)) ≃ Fin (q ^ a) × Fin (q ^ b)` sending
$x = x_{\mathrm{low}} + x_{\mathrm{high}} q^a$ to $(x_{\mathrm{low}}, x_{\mathrm{high}})$. -/
def littleEndianSplitEquiv (q a b : ℕ) (hq : 0 < q) :
    Fin (q ^ (a + b)) ≃ Fin (q ^ a) × Fin (q ^ b) where
  toFun x :=
    (⟨x.val % q ^ a, Nat.mod_lt _ (pow_pos hq a)⟩,
     ⟨x.val / q ^ a, by
       rw [Nat.div_lt_iff_lt_mul (pow_pos hq a)]
       calc x.val < q ^ (a + b) := x.isLt
         _ = q ^ b * q ^ a := by rw [pow_add, mul_comm]⟩)
  invFun xy :=
    ⟨xy.1.val + xy.2.val * q ^ a, by
      have h1 : xy.1.val < q ^ a := xy.1.isLt
      have h2 : xy.2.val < q ^ b := xy.2.isLt
      rw [pow_add]
      nlinarith⟩
  left_inv x := Fin.ext (by simpa [mul_comm] using Nat.mod_add_div x.val (q ^ a))
  right_inv xy := by
    rcases xy with ⟨x₁, x₂⟩
    ext
    · simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x₁.isLt]
    · simp only [Nat.add_mul_div_right _ _ (pow_pos hq a), Nat.div_eq_of_lt x₁.isLt, zero_add]

/-- Lower $a$ digits of $x \in \mathrm{Fin}\, (q^{a + b})$ under `littleEndianSplitEquiv`. -/
@[simp, grind =]
theorem littleEndianDigit_split_fst (q a b : ℕ) (hq : 0 < q)
    (x : Fin (q ^ (a + b))) (k : Fin a) :
    littleEndianDigit q a hq (littleEndianSplitEquiv q a b hq x).1 k =
      littleEndianDigit q (a + b) hq x (Fin.castAdd b k) := by
  ext
  change (x.val % q ^ a) / q ^ k.val % q = x.val / q ^ k.val % q
  have hk : k.val < a := k.isLt
  have hpow : q ^ a = q ^ k.val * q ^ (a - k.val) := by
    rw [← pow_add]
    congr 1
    omega
  have hexp : a - k.val = (a - k.val - 1) + 1 := by omega
  have hqpow : q ^ (a - k.val) = q ^ (a - k.val - 1) * q := by
    conv_lhs => rw [hexp, pow_succ]
  have hsplit : x.val = x.val % q ^ a + q ^ a * (x.val / q ^ a) :=
    (Nat.mod_add_div x.val (q ^ a)).symm
  have hdiv : x.val / q ^ k.val =
      (x.val % q ^ a) / q ^ k.val + q ^ (a - k.val) * (x.val / q ^ a) := by
    calc x.val / q ^ k.val
        = (x.val % q ^ a + q ^ a * (x.val / q ^ a)) / q ^ k.val := by rw [← hsplit]
      _ = (x.val % q ^ a + q ^ k.val * (q ^ (a - k.val) * (x.val / q ^ a))) / q ^ k.val := by
          rw [hpow, mul_assoc]
      _ = (x.val % q ^ a) / q ^ k.val + q ^ (a - k.val) * (x.val / q ^ a) :=
          Nat.add_mul_div_left _ _ (pow_pos hq k.val)
  rw [hdiv, hqpow, mul_right_comm, Nat.add_mul_mod_self_right]

/-- Upper $b$ digits of $x \in \mathrm{Fin}\, (q^{a + b})$ under `littleEndianSplitEquiv`. -/
@[simp, grind =]
theorem littleEndianDigit_split_snd (q a b : ℕ) (hq : 0 < q)
    (x : Fin (q ^ (a + b))) (k : Fin b) :
    littleEndianDigit q b hq (littleEndianSplitEquiv q a b hq x).2 k =
      littleEndianDigit q (a + b) hq x (Fin.natAdd a k) := by
  ext
  change (x.val / q ^ a) / q ^ k.val % q = x.val / q ^ (a + k.val) % q
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- Associated length-$q^m$ sequence $\mathbf{f} = (f_0, \dots, f_{q^m - 1})$ of an extended
Boolean function $f : \mathbb{Z}_q^m \to \mathbb{Z}_q$. -/
def ebfSeq (q m : ℕ) (hq : 0 < q) (f : (Fin m → ZMod q) → ZMod q) : Fin (q ^ m) → ZMod q :=
  fun x ↦ f (fun k ↦ ((littleEndianDigit q m hq x k).val : ZMod q))

/-- Definitional formula for `ebfSeq`. -/
theorem ebfSeq_def (q m : ℕ) (hq : 0 < q) (f : (Fin m → ZMod q) → ZMod q) :
    ebfSeq q m hq f = fun x ↦ f (fun k ↦ ((littleEndianDigit q m hq x k).val : ZMod q)) := rfl

/-- Evaluation of `ebfSeq` at $x \in \mathrm{Fin}\, (q^m)$. -/
@[simp, grind =]
theorem ebfSeq_apply (q m : ℕ) (hq : 0 < q) (f : (Fin m → ZMod q) → ZMod q) (x : Fin (q ^ m)) :
    ebfSeq q m hq f x = f (fun k ↦ ((littleEndianDigit q m hq x k).val : ZMod q)) := rfl

/-- Verification for $q = 3, m = 2$ of the coordinate sequence
$\mathbf{x}_1 = (0, 1, 2, 0, 1, 2, 0, 1, 2)$. -/
theorem example1_x1 :
    ebfSeq 3 2 (by omega) (fun x ↦ x 0) = ![0, 1, 2, 0, 1, 2, 0, 1, 2] := by
  decide

/-- Verification for $q = 3, m = 2$ of the coordinate sequence
$\mathbf{x}_2 = (0, 0, 0, 1, 1, 1, 2, 2, 2)$. -/
theorem example1_x2 :
    ebfSeq 3 2 (by omega) (fun x ↦ x 1) = ![0, 0, 0, 1, 1, 1, 2, 2, 2] := by
  decide

/-- Verification for $q = 3, m = 2$ of the quadratic extended Boolean sequence
$\mathbf{x}_1 \mathbf{x}_2 + \mathbf{1} = (1, 1, 1, 1, 2, 0, 1, 0, 2)$. -/
theorem example1_x1_mul_x2_add_one :
    ebfSeq 3 2 (by omega) (fun x ↦ x 0 * x 1 + 1) = ![1, 1, 1, 1, 2, 0, 1, 0, 2] := by
  decide

end ExtendedBooleanFunctions

end Papers.arxiv_2105_10147
