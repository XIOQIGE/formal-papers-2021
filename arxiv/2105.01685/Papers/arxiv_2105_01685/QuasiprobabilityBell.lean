module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Morris, Lukas J. Fiderer, Ben
   Lang, Daniel Goldwater, "Witnessing Bell violations through probabilistic negativity",
   arXiv:2105.01685 (v1), https://arxiv.org/abs/2105.01685, DOI:
   https://doi.org/10.1103/PhysRevA.105.032202. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01685.Defs

/-!
# Quasiprobabilistic CHSH Inequality and Negativity Witnesses

Two-setting quasiprobabilistic Bell inequality (Theorem 1 of Morris, Fiderer, Lang, and Goldwater,
`arXiv:2105.01685v1`), negativity witnesses $\mathcal{N}_\pm, \mathcal{N}, \mathcal{N}'$,
non-faithfulness of $\mathcal{N}$, faithfulness of $\mathcal{N}'$, the observable-validity cap
$4$, and the Tsirelson negativity requirement $2(\sqrt{2} - 1)$.

## Main declarations

* `Papers.arxiv_2105_01685.chshWitnessBranch`, `Papers.arxiv_2105_01685.chshWitness`,
  `Papers.arxiv_2105_01685.chshWitnessStd`: branch witnesses $\mathcal{N}_\pm(\tilde{P}_\Lambda)$
  and adaptive witness $\mathcal{N}(\tilde{P}_\Lambda)$.
* `Papers.arxiv_2105_01685.chshWitnessBranch_nonneg`,
  `Papers.arxiv_2105_01685.chshWitness_nonneg`,
  `Papers.arxiv_2105_01685.isNegativityWitness_chshWitness`,
  `Papers.arxiv_2105_01685.isNegativityWitness_chshWitnessStd`: nonnegativity and witness
  validity.
* `Papers.arxiv_2105_01685.abs_chshExpr_le_two_add_chshWitness`,
  `Papers.arxiv_2105_01685.abs_chshScore_le_two_add_chshWitnessStd`: Theorem 1
  (``), $\lvert E(0_A, 0_B) - E(0_A, 1_B) + E(1_A, 0_B) + E(1_A, 1_B) \rvert
  \le 2 + \mathcal{N}(\tilde{P}_\Lambda)$.
* `Papers.arxiv_2105_01685.not_isFaithfulNegativityWitness_chshWitnessStd`: non-faithfulness of
  $\mathcal{N}$ on $\tilde{\mathcal{P}} \setminus \mathcal{P}$.
* `Papers.arxiv_2105_01685.faithfulNegativityWitness`,
  `Papers.arxiv_2105_01685.isFaithfulNegativityWitness_faithfulNegativityWitness`,
  `Papers.arxiv_2105_01685.chshWitness_le_faithfulNegativityWitness`,
  `Papers.arxiv_2105_01685.abs_chshScore_le_two_add_faithfulNegativityWitness`: faithful witness
  $\mathcal{N}'(\tilde{P}_\Lambda) = \sum_{\lambda_A, \lambda_B}
  4(\lvert \tilde{P}_\Lambda \rvert - \tilde{P}_\Lambda)$ and the looser bound
  $2 + \mathcal{N}'(\tilde{P}_\Lambda)$.
* `Papers.arxiv_2105_01685.abs_chshScore_le_four_of_isCondProbDist_quasiHVProb`,
  `Papers.arxiv_2105_01685.two_add_eq_two_sqrt_two_iff`: observable-probability cap $4$ and
  Tsirelson negativity equivalence $2 + \mathcal{N} = 2\sqrt{2} \iff \mathcal{N} = 2(\sqrt{2} - 1)$.

## Source correspondence

Corresponds to Section 3 (Theorem 1 ``, Equation `\eqref{equ:quasi_CHSH2}`,
faithful witness $\mathcal{N}'$, observable validity bound $4$, and Tsirelson negativity
$2(\sqrt{2} - 1)$) and Appendix A (``, Equations `\eqref{eq:same_sign}`–
`\eqref{eq:almost_there}`) of `arXiv:2105.01685v1`, verified under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01685

open ProbabilityTheory
open scoped BigOperators

/-! ### Negativity Witnesses $\mathcal{N}_\pm$ and $\mathcal{N}$ -/

/-- Branch negativity witness $\mathcal{N}_\pm(\tilde{P}_\Lambda)$ for sign parameter
$s \in \{-1, +1\}$:
$\sum_{\lambda_A, \lambda_B} \bigl[2 + s\bigl(\langle A \rangle_{\lambda_A}^{a_1}
\langle B \rangle_{\lambda_B}^{b_1} + \langle A \rangle_{\lambda_A}^{a_1}
\langle B \rangle_{\lambda_B}^{b_0}\bigr)\bigr]
(\lvert \tilde{P}_\Lambda(\lambda_A, \lambda_B) \rvert - \tilde{P}_\Lambda(\lambda_A, \lambda_B))$.
-/
def chshWitnessBranch {XA XB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → Bool → ℝ) (PB : XB → ΛB → Bool → ℝ)
    (a₁ : XA) (b₀ b₁ : XB) (sgn : ℝ) (pΛ : ΛA × ΛB → ℝ) : ℝ :=
  ∑ l : ΛA × ΛB,
    (2 + sgn * (localExpectation PA a₁ l.1 * localExpectation PB b₁ l.2 +
      localExpectation PA a₁ l.1 * localExpectation PB b₀ l.2)) *
    (|pΛ l| - pΛ l)

/-- Definitional unfolding of `chshWitnessBranch`. -/
lemma chshWitnessBranch_def {XA XB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → Bool → ℝ) (PB : XB → ΛB → Bool → ℝ)
    (a₁ : XA) (b₀ b₁ : XB) (sgn : ℝ) (pΛ : ΛA × ΛB → ℝ) :
    chshWitnessBranch PA PB a₁ b₀ b₁ sgn pΛ =
      ∑ l : ΛA × ΛB,
        (2 + sgn * (localExpectation PA a₁ l.1 * localExpectation PB b₁ l.2 +
          localExpectation PA a₁ l.1 * localExpectation PB b₀ l.2)) *
        (|pΛ l| - pΛ l) := by rfl

/-- Adaptive CHSH negativity witness $\mathcal{N}(\tilde{P}_\Lambda)$ selecting $\mathcal{N}_+$
when $E(a_1, b_0) + E(a_1, b_1) < 0$ and $\mathcal{N}_-$ otherwise. -/
noncomputable def chshWitness {XA XB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → Bool → ℝ) (PB : XB → ΛB → Bool → ℝ)
    (a₁ : XA) (b₀ b₁ : XB) (pΛ : ΛA × ΛB → ℝ) : ℝ :=
  if bellCorrelation (quasiHVProb PA PB pΛ) a₁ b₀ +
      bellCorrelation (quasiHVProb PA PB pΛ) a₁ b₁ < 0 then
    chshWitnessBranch PA PB a₁ b₀ b₁ 1 pΛ
  else
    chshWitnessBranch PA PB a₁ b₀ b₁ (-1) pΛ

/-- Definitional unfolding of `chshWitness`. -/
lemma chshWitness_def {XA XB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → Bool → ℝ) (PB : XB → ΛB → Bool → ℝ)
    (a₁ : XA) (b₀ b₁ : XB) (pΛ : ΛA × ΛB → ℝ) :
    chshWitness PA PB a₁ b₀ b₁ pΛ =
      if bellCorrelation (quasiHVProb PA PB pΛ) a₁ b₀ +
          bellCorrelation (quasiHVProb PA PB pΛ) a₁ b₁ < 0 then
        chshWitnessBranch PA PB a₁ b₀ b₁ 1 pΛ
      else
        chshWitnessBranch PA PB a₁ b₀ b₁ (-1) pΛ := by rfl

/-- Standard two-setting CHSH negativity witness $\mathcal{N}(\tilde{P}_\Lambda)$ for settings
$0, 1 \in \mathrm{Fin}\,2$. -/
noncomputable def chshWitnessStd {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin 2 → ΛA → Bool → ℝ) (PB : Fin 2 → ΛB → Bool → ℝ)
    (pΛ : ΛA × ΛB → ℝ) : ℝ :=
  chshWitness PA PB 1 0 1 pΛ

/-- Definitional unfolding of `chshWitnessStd`. -/
lemma chshWitnessStd_def {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin 2 → ΛA → Bool → ℝ) (PB : Fin 2 → ΛB → Bool → ℝ)
    (pΛ : ΛA × ΛB → ℝ) :
    chshWitnessStd PA PB pΛ = chshWitness PA PB 1 0 1 pΛ := by rfl

private lemma abs_mul_le_one_of_abs_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x * y| ≤ 1 := by
  rw [abs_mul]
  calc |x| * |y| ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg y) zero_le_one
    _ = 1 := one_mul 1

private lemma one_add_mul_nonneg_of_abs_le_one {s x y : ℝ}
    (hs : |s| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ 1 + s * (x * y) := by
  have h1 : |s * (x * y)| ≤ 1 :=
    abs_mul_le_one_of_abs_le_one hs (abs_mul_le_one_of_abs_le_one hx hy)
  linarith [(abs_le.mp h1).1]

/-- For every sign $s$ with $\lvert s \rvert \le 1$, the branch witness
$\mathcal{N}_s(\tilde{P}_\Lambda)$ is nonnegative. -/
theorem chshWitnessBranch_nonneg {XA XB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → Bool → ℝ} {PB : XB → ΛB → Bool → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (a₁ : XA) (b₀ b₁ : XB) {sgn : ℝ} (hsgn : |sgn| ≤ 1) (pΛ : ΛA × ΛB → ℝ) :
    0 ≤ chshWitnessBranch PA PB a₁ b₀ b₁ sgn pΛ := by
  rw [chshWitnessBranch_def]
  refine Finset.sum_nonneg fun l _ ↦ mul_nonneg ?_ (sub_nonneg.mpr (le_abs_self (pΛ l)))
  have h1 := one_add_mul_nonneg_of_abs_le_one hsgn
    (abs_localExpectation_le_one hPA a₁ l.1) (abs_localExpectation_le_one hPB b₁ l.2)
  have h2 := one_add_mul_nonneg_of_abs_le_one hsgn
    (abs_localExpectation_le_one hPA a₁ l.1) (abs_localExpectation_le_one hPB b₀ l.2)
  linarith

/-- The adaptive CHSH witness $\mathcal{N}(\tilde{P}_\Lambda)$ is always nonnegative. -/
theorem chshWitness_nonneg {XA XB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → Bool → ℝ} {PB : XB → ΛB → Bool → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (a₁ : XA) (b₀ b₁ : XB) (pΛ : ΛA × ΛB → ℝ) :
    0 ≤ chshWitness PA PB a₁ b₀ b₁ pΛ := by
  rw [chshWitness_def]
  split_ifs
  · exact chshWitnessBranch_nonneg hPA hPB a₁ b₀ b₁ (by norm_num) pΛ
  · exact chshWitnessBranch_nonneg hPA hPB a₁ b₀ b₁ (by norm_num) pΛ

/-- Standard two-setting CHSH witness $\mathcal{N}(\tilde{P}_\Lambda)$ is nonnegative. -/
theorem chshWitnessStd_nonneg {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : Fin 2 → ΛA → Bool → ℝ} {PB : Fin 2 → ΛB → Bool → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (pΛ : ΛA × ΛB → ℝ) :
    0 ≤ chshWitnessStd PA PB pΛ := by
  rw [chshWitnessStd_def]
  exact chshWitness_nonneg hPA hPB 1 0 1 pΛ

/-- Each branch witness $\mathcal{N}_s$ vanishes on all classical probability distributions
$P \in \mathcal{P}$. -/
theorem isNegativityWitness_chshWitnessBranch {XA XB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → Bool → ℝ) (PB : XB → ΛB → Bool → ℝ)
    (a₁ : XA) (b₀ b₁ : XB) (sgn : ℝ) :
    IsNegativityWitness (chshWitnessBranch PA PB a₁ b₀ b₁ sgn) := by
  rw [isNegativityWitness_iff]
  intro p hp
  rw [chshWitnessBranch_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [abs_of_nonneg (hp.nonneg l), sub_self, mul_zero]

/-- The adaptive CHSH witness $\mathcal{N}$ vanishes on every nonnegative probability distribution
$P \in \mathcal{P}$. -/
theorem isNegativityWitness_chshWitness {XA XB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → Bool → ℝ) (PB : XB → ΛB → Bool → ℝ)
    (a₁ : XA) (b₀ b₁ : XB) :
    IsNegativityWitness (chshWitness PA PB a₁ b₀ b₁) := by
  rw [isNegativityWitness_iff]
  intro p hp
  rw [chshWitness_def]
  split_ifs
  · exact (isNegativityWitness_iff _).mp (isNegativityWitness_chshWitnessBranch PA PB a₁ b₀ b₁ 1)
      p hp
  · exact (isNegativityWitness_iff _).mp
      (isNegativityWitness_chshWitnessBranch PA PB a₁ b₀ b₁ (-1)) p hp

/-- The standard two-setting CHSH witness $\mathcal{N}$ is a negativity witness. -/
theorem isNegativityWitness_chshWitnessStd {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin 2 → ΛA → Bool → ℝ) (PB : Fin 2 → ΛB → Bool → ℝ) :
    IsNegativityWitness (chshWitnessStd PA PB) := by
  rw [isNegativityWitness_iff]
  intro p hp
  rw [chshWitnessStd_def]
  exact (isNegativityWitness_iff _).mp (isNegativityWitness_chshWitness PA PB 1 0 1) p hp

/-! ### Proof of the Quasiprobabilistic CHSH Inequality -/

/-- Branch bound for quasiprobabilistic correlations: for any sign $s$ with $\lvert s \rvert \le 1$,
$\lvert E(a_0, b_0) - E(a_0, b_1) \rvert \le 2 + s(E(a_1, b_0) + E(a_1, b_1)) +
\mathcal{N}_s(\tilde{P}_\Lambda)$. -/
theorem abs_diff_bellCorrelation_le_branch {XA XB ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → Bool → ℝ} {PB : XB → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ) (a₀ a₁ : XA) (b₀ b₁ : XB)
    {sgn : ℝ} (hsgn_abs : |sgn| ≤ 1) :
    |bellCorrelation (quasiHVProb PA PB pΛ) a₀ b₀ -
        bellCorrelation (quasiHVProb PA PB pΛ) a₀ b₁| ≤
      2 + sgn * (bellCorrelation (quasiHVProb PA PB pΛ) a₁ b₀ +
        bellCorrelation (quasiHVProb PA PB pΛ) a₁ b₁) +
      chshWitnessBranch PA PB a₁ b₀ b₁ sgn pΛ := by
  simp_rw [bellCorrelation_quasiHVProb]
  let A₀ : ΛA → ℝ := localExpectation PA a₀
  let A₁ : ΛA → ℝ := localExpectation PA a₁
  let B₀ : ΛB → ℝ := localExpectation PB b₀
  let B₁ : ΛB → ℝ := localExpectation PB b₁
  have hdecomp :
      (∑ l : ΛA × ΛB, A₀ l.1 * B₀ l.2 * pΛ l) - (∑ l : ΛA × ΛB, A₀ l.1 * B₁ l.2 * pΛ l) =
        (∑ l : ΛA × ΛB, A₀ l.1 * B₀ l.2 * (1 + sgn * (A₁ l.1 * B₁ l.2)) * pΛ l) -
          (∑ l : ΛA × ΛB, A₀ l.1 * B₁ l.2 * (1 + sgn * (A₁ l.1 * B₀ l.2)) * pΛ l) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hdecomp]
  have htri := abs_sub
    (∑ l : ΛA × ΛB, A₀ l.1 * B₀ l.2 * (1 + sgn * (A₁ l.1 * B₁ l.2)) * pΛ l)
    (∑ l : ΛA × ΛB, A₀ l.1 * B₁ l.2 * (1 + sgn * (A₁ l.1 * B₀ l.2)) * pΛ l)
  have hterm1 :
      |∑ l : ΛA × ΛB, A₀ l.1 * B₀ l.2 * (1 + sgn * (A₁ l.1 * B₁ l.2)) * pΛ l| ≤
        ∑ l : ΛA × ΛB, (1 + sgn * (A₁ l.1 * B₁ l.2)) * |pΛ l| := by
    calc |∑ l : ΛA × ΛB, A₀ l.1 * B₀ l.2 * (1 + sgn * (A₁ l.1 * B₁ l.2)) * pΛ l|
        ≤ ∑ l : ΛA × ΛB, |A₀ l.1 * B₀ l.2 * (1 + sgn * (A₁ l.1 * B₁ l.2)) * pΛ l| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : ΛA × ΛB, |A₀ l.1 * B₀ l.2| * |1 + sgn * (A₁ l.1 * B₁ l.2)| * |pΛ l| := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [abs_mul, abs_mul]
      _ ≤ ∑ l : ΛA × ΛB, 1 * (1 + sgn * (A₁ l.1 * B₁ l.2)) * |pΛ l| := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hab : |A₀ l.1 * B₀ l.2| ≤ 1 :=
              abs_mul_le_one_of_abs_le_one (abs_localExpectation_le_one hPA a₀ l.1)
                (abs_localExpectation_le_one hPB b₀ l.2)
            have hpos : 0 ≤ 1 + sgn * (A₁ l.1 * B₁ l.2) :=
              one_add_mul_nonneg_of_abs_le_one hsgn_abs (abs_localExpectation_le_one hPA a₁ l.1)
                (abs_localExpectation_le_one hPB b₁ l.2)
            rw [abs_of_nonneg hpos]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hab hpos) (abs_nonneg (pΛ l))
      _ = ∑ l : ΛA × ΛB, (1 + sgn * (A₁ l.1 * B₁ l.2)) * |pΛ l| := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [one_mul]
  have hterm2 :
      |∑ l : ΛA × ΛB, A₀ l.1 * B₁ l.2 * (1 + sgn * (A₁ l.1 * B₀ l.2)) * pΛ l| ≤
        ∑ l : ΛA × ΛB, (1 + sgn * (A₁ l.1 * B₀ l.2)) * |pΛ l| := by
    calc |∑ l : ΛA × ΛB, A₀ l.1 * B₁ l.2 * (1 + sgn * (A₁ l.1 * B₀ l.2)) * pΛ l|
        ≤ ∑ l : ΛA × ΛB, |A₀ l.1 * B₁ l.2 * (1 + sgn * (A₁ l.1 * B₀ l.2)) * pΛ l| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : ΛA × ΛB, |A₀ l.1 * B₁ l.2| * |1 + sgn * (A₁ l.1 * B₀ l.2)| * |pΛ l| := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [abs_mul, abs_mul]
      _ ≤ ∑ l : ΛA × ΛB, 1 * (1 + sgn * (A₁ l.1 * B₀ l.2)) * |pΛ l| := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hab : |A₀ l.1 * B₁ l.2| ≤ 1 :=
              abs_mul_le_one_of_abs_le_one (abs_localExpectation_le_one hPA a₀ l.1)
                (abs_localExpectation_le_one hPB b₁ l.2)
            have hpos : 0 ≤ 1 + sgn * (A₁ l.1 * B₀ l.2) :=
              one_add_mul_nonneg_of_abs_le_one hsgn_abs (abs_localExpectation_le_one hPA a₁ l.1)
                (abs_localExpectation_le_one hPB b₀ l.2)
            rw [abs_of_nonneg hpos]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hab hpos) (abs_nonneg (pΛ l))
      _ = ∑ l : ΛA × ΛB, (1 + sgn * (A₁ l.1 * B₀ l.2)) * |pΛ l| := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [one_mul]
  have hsum_abs :
      (∑ l : ΛA × ΛB, (1 + sgn * (A₁ l.1 * B₁ l.2)) * |pΛ l|) +
        (∑ l : ΛA × ΛB, (1 + sgn * (A₁ l.1 * B₀ l.2)) * |pΛ l|) =
        (∑ l : ΛA × ΛB, (2 + sgn * (A₁ l.1 * B₁ l.2 + A₁ l.1 * B₀ l.2)) * pΛ l) +
          chshWitnessBranch PA PB a₁ b₀ b₁ sgn pΛ := by
    rw [chshWitnessBranch_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hsum_p :
      (∑ l : ΛA × ΛB, (2 + sgn * (A₁ l.1 * B₁ l.2 + A₁ l.1 * B₀ l.2)) * pΛ l) =
        2 + sgn * ((∑ l : ΛA × ΛB, A₁ l.1 * B₀ l.2 * pΛ l) +
          (∑ l : ΛA × ΛB, A₁ l.1 * B₁ l.2 * pΛ l)) := by
    have hp1 : (∑ l : ΛA × ΛB, 2 * pΛ l) = 2 := by
      rw [← Finset.mul_sum, hpΛ.sum_eq_one, mul_one]
    calc (∑ l : ΛA × ΛB, (2 + sgn * (A₁ l.1 * B₁ l.2 + A₁ l.1 * B₀ l.2)) * pΛ l)
        = (∑ l : ΛA × ΛB, 2 * pΛ l) +
            ∑ l : ΛA × ΛB, (sgn * (A₁ l.1 * B₀ l.2) * pΛ l +
              sgn * (A₁ l.1 * B₁ l.2) * pΛ l) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
      _ = 2 + ((∑ l : ΛA × ΛB, sgn * (A₁ l.1 * B₀ l.2) * pΛ l) +
            (∑ l : ΛA × ΛB, sgn * (A₁ l.1 * B₁ l.2) * pΛ l)) := by
          rw [hp1, Finset.sum_add_distrib]
      _ = 2 + sgn * ((∑ l : ΛA × ΛB, A₁ l.1 * B₀ l.2 * pΛ l) +
            (∑ l : ΛA × ΛB, A₁ l.1 * B₁ l.2 * pΛ l)) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          ring
  linarith

/-- Strengthened sum-of-moduli CHSH inequality:
$\lvert E(a_0, b_0) - E(a_0, b_1) \rvert + \lvert E(a_1, b_0) + E(a_1, b_1) \rvert \le
2 + \mathcal{N}(\tilde{P}_\Lambda)$. -/
theorem abs_diff_add_abs_sum_le_two_add_chshWitness {XA XB ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → Bool → ℝ} {PB : XB → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ) (a₀ a₁ : XA) (b₀ b₁ : XB) :
    |bellCorrelation (quasiHVProb PA PB pΛ) a₀ b₀ -
        bellCorrelation (quasiHVProb PA PB pΛ) a₀ b₁| +
      |bellCorrelation (quasiHVProb PA PB pΛ) a₁ b₀ +
        bellCorrelation (quasiHVProb PA PB pΛ) a₁ b₁| ≤
      2 + chshWitness PA PB a₁ b₀ b₁ pΛ := by
  let E := bellCorrelation (quasiHVProb PA PB pΛ)
  rw [chshWitness_def]
  split_ifs with hneg
  · have hbr := abs_diff_bellCorrelation_le_branch hPA hPB hpΛ a₀ a₁ b₀ b₁
      (sgn := 1) (by norm_num)
    have habs : |E a₁ b₀ + E a₁ b₁| = -(E a₁ b₀ + E a₁ b₁) := abs_of_neg hneg
    dsimp [E] at habs ⊢
    linarith
  · have hbr := abs_diff_bellCorrelation_le_branch hPA hPB hpΛ a₀ a₁ b₀ b₁
      (sgn := -1) (by norm_num)
    have habs : |E a₁ b₀ + E a₁ b₁| = E a₁ b₀ + E a₁ b₁ := abs_of_nonneg (not_lt.mp hneg)
    dsimp [E] at habs ⊢
    linarith

/-- Four-setting quasiprobabilistic Bell inequality: for any $\lambda$-local probability
distributions $P_A, P_B$ and any quasiprobability distribution $\tilde{P}_\Lambda$,
$\lvert E(a_0, b_0) - E(a_0, b_1) + E(a_1, b_0) + E(a_1, b_1) \rvert \le 2 +
\mathcal{N}(\tilde{P}_\Lambda)$. -/
theorem abs_chshExpr_le_two_add_chshWitness {XA XB ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → Bool → ℝ} {PB : XB → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ) (a₀ a₁ : XA) (b₀ b₁ : XB) :
    |chshExpr (bellCorrelation (quasiHVProb PA PB pΛ)) a₀ a₁ b₀ b₁| ≤
      2 + chshWitness PA PB a₁ b₀ b₁ pΛ := by
  let E := bellCorrelation (quasiHVProb PA PB pΛ)
  have htri : |chshExpr E a₀ a₁ b₀ b₁| ≤ |E a₀ b₀ - E a₀ b₁| + |E a₁ b₀ + E a₁ b₁| := by
    rw [chshExpr_def]
    have hrew : E a₀ b₀ - E a₀ b₁ + E a₁ b₀ + E a₁ b₁ =
        (E a₀ b₀ - E a₀ b₁) + (E a₁ b₀ + E a₁ b₁) := by
      ring
    rw [hrew]
    exact abs_add_le _ _
  exact htri.trans (abs_diff_add_abs_sum_le_two_add_chshWitness hPA hPB hpΛ a₀ a₁ b₀ b₁)

/-- Quasiprobabilistic CHSH inequality: for any $\lambda$-local probability distributions $P_A, P_B$
and any quasiprobability distribution $\tilde{P}_\Lambda$,
$\lvert E(0_A, 0_B) - E(0_A, 1_B) + E(1_A, 0_B) + E(1_A, 1_B) \rvert \le 2 +
\mathcal{N}(\tilde{P}_\Lambda)$. -/
theorem abs_chshScore_le_two_add_chshWitnessStd {ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB]
    {PA : Fin 2 → ΛA → Bool → ℝ} {PB : Fin 2 → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ) :
    |chshScore (bellCorrelation (quasiHVProb PA PB pΛ))| ≤ 2 + chshWitnessStd PA PB pΛ := by
  rw [chshScore_eq_chshExpr, chshWitnessStd_def]
  exact abs_chshExpr_le_two_add_chshWitness hPA hPB hpΛ 0 1 0 1

/-! ### Non-Faithfulness of $\mathcal{N}$ and Faithful Witness $\mathcal{N}'$ -/

/-- Non-faithfulness of $\mathcal{N}$: there exist $\lambda$-local probability distributions
$P_A, P_B$ and a strictly quasiprobabilistic distribution
$\tilde{P}_\Lambda \in \tilde{\mathcal{P}} \setminus \mathcal{P}$ inducing a valid conditional
probability table with $\mathcal{N}(\tilde{P}_\Lambda) = 0$. -/
theorem not_isFaithfulNegativityWitness_chshWitnessStd :
    ∃ (PA : Fin 2 → Fin 2 → Bool → ℝ) (PB : Fin 2 → Fin 2 → Bool → ℝ)
      (pΛ : Fin 2 × Fin 2 → ℝ),
      (∀ xA lA, IsProbDist (PA xA lA)) ∧
      (∀ xB lB, IsProbDist (PB xB lB)) ∧
      IsQuasiprobability pΛ ∧
      ¬ IsProbDist pΛ ∧
      IsCondProbDist (quasiHVProb PA PB pΛ) ∧
      chshWitnessStd PA PB pΛ = 0 ∧
      ¬ IsFaithfulNegativityWitness (chshWitnessStd PA PB) := by
  let detPlus : Bool → ℝ := fun y ↦ if y then 1 else 0
  let PA : Fin 2 → Fin 2 → Bool → ℝ := fun _ _ ↦ detPlus
  let PB : Fin 2 → Fin 2 → Bool → ℝ := fun _ _ ↦ detPlus
  let pΛ : Fin 2 × Fin 2 → ℝ := fun l ↦
    if l = (0, 0) then 1 else if l = (0, 1) then 1 else if l = (1, 0) then -1 else 0
  have hdet : IsProbDist detPlus := by
    rw [isProbDist_iff]
    exact ⟨fun y ↦ by cases y <;> simp [detPlus], by simp [detPlus]⟩
  have hPA : ∀ xA lA, IsProbDist (PA xA lA) := fun _ _ ↦ hdet
  have hPB : ∀ xB lB, IsProbDist (PB xB lB) := fun _ _ ↦ hdet
  have hpΛ : IsQuasiprobability pΛ := by
    rw [isQuasiprobability_iff, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, pΛ]
  have hnot : ¬ IsProbDist pΛ := by
    intro h
    have hneg : 0 ≤ pΛ (1, 0) := h.nonneg (1, 0)
    simp [pΛ] at hneg
    linarith
  have hvalid : IsCondProbDist (quasiHVProb PA PB pΛ) := by
    rw [quasiHVProb_isCondProbDist_iff hPA hPB hpΛ]
    intro xA xB yA yB
    have hconst : quasiHVProb PA PB pΛ xA xB yA yB = detPlus yA * detPlus yB := by
      simp only [quasiHVProb_apply, PA, PB, ← Finset.mul_sum, hpΛ.sum_eq_one, mul_one]
    rw [hconst]
    exact mul_nonneg (hdet.nonneg yA) (hdet.nonneg yB)
  have hw0 : chshWitnessStd PA PB pΛ = 0 := by
    rw [chshWitnessStd_def, chshWitness_def]
    have hE :
        bellCorrelation (quasiHVProb PA PB pΛ) 1 0 +
          bellCorrelation (quasiHVProb PA PB pΛ) 1 1 = 2 := by
      simp_rw [bellCorrelation_quasiHVProb, localExpectation_apply]
      simp [PA, PB, detPlus, Fintype.sum_prod_type, Fin.sum_univ_two, pΛ]
      norm_num
    rw [hE]
    split_ifs with hlt
    · exfalso; linarith
    · rw [chshWitnessBranch_def]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hA : localExpectation PA 1 l.1 = 1 := by simp [PA, detPlus]
      have hB0 : localExpectation PB 0 l.2 = 1 := by simp [PB, detPlus]
      have hB1 : localExpectation PB 1 l.2 = 1 := by simp [PB, detPlus]
      rw [hA, hB0, hB1]
      ring
  refine ⟨PA, PB, pΛ, hPA, hPB, hpΛ, hnot, hvalid, hw0, fun hf ↦ ?_⟩
  rw [isFaithfulNegativityWitness_iff] at hf
  have hpos := hf.2 pΛ hpΛ hnot
  linarith

/-- Faithful negativity witness
$\mathcal{N}'(\tilde{P}_\Lambda) := \sum_{\omega} 4\bigl(\lvert \tilde{P}_\Lambda(\omega) \rvert -
\tilde{P}_\Lambda(\omega)\bigr)$. -/
def faithfulNegativityWitness {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, 4 * (|p ω| - p ω)

/-- Definitional unfolding of `faithfulNegativityWitness`. -/
lemma faithfulNegativityWitness_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    faithfulNegativityWitness p = ∑ ω : Ω, 4 * (|p ω| - p ω) := by rfl

/-- The witness $\mathcal{N}'$ is always nonnegative. -/
theorem faithfulNegativityWitness_nonneg {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    0 ≤ faithfulNegativityWitness p := by
  rw [faithfulNegativityWitness_def]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr (le_abs_self (p ω)))

/-- $\mathcal{N}'$ is a faithful negativity witness: $\mathcal{N}'(P) = 0$ for all
$P \in \mathcal{P}$ and $\mathcal{N}'(P) > 0$ for all
$P \in \tilde{\mathcal{P}} \setminus \mathcal{P}$. -/
theorem isFaithfulNegativityWitness_faithfulNegativityWitness (Ω : Type*) [Fintype Ω] :
    IsFaithfulNegativityWitness (faithfulNegativityWitness (Ω := Ω)) := by
  rw [isFaithfulNegativityWitness_iff, isNegativityWitness_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp hnot ↦ ?_⟩
  · rw [faithfulNegativityWitness_def]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    rw [abs_of_nonneg (hp.nonneg ω), sub_self, mul_zero]
  · rw [isProbDist_iff, not_and] at hnot
    have hnot_nonneg : ¬ ∀ ω, 0 ≤ p ω := fun hnonneg ↦ hnot hnonneg hp.sum_eq_one
    push Not at hnot_nonneg
    obtain ⟨ω₀, hω₀⟩ := hnot_nonneg
    rw [faithfulNegativityWitness_def]
    have hsingle :
        4 * (|p ω₀| - p ω₀) ≤ ∑ ω : Ω, 4 * (|p ω| - p ω) :=
      Finset.single_le_sum
        (fun ω _ ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr (le_abs_self (p ω))))
        (Finset.mem_univ ω₀)
    have hpos : 0 < 4 * (|p ω₀| - p ω₀) := by
      rw [abs_of_neg hω₀]
      linarith
    linarith

/-- For every choice of $\lambda$-local distributions, the adaptive witness $\mathcal{N}$ is
bounded above by the faithful witness $\mathcal{N}'$. -/
theorem chshWitness_le_faithfulNegativityWitness {XA XB ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → Bool → ℝ} {PB : XB → ΛB → Bool → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (a₁ : XA) (b₀ b₁ : XB) (pΛ : ΛA × ΛB → ℝ) :
    chshWitness PA PB a₁ b₀ b₁ pΛ ≤ faithfulNegativityWitness pΛ := by
  have hbranch (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
      chshWitnessBranch PA PB a₁ b₀ b₁ sgn pΛ ≤ faithfulNegativityWitness pΛ := by
    rw [chshWitnessBranch_def, faithfulNegativityWitness_def]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hdiff : 0 ≤ |pΛ l| - pΛ l := sub_nonneg.mpr (le_abs_self (pΛ l))
    have h1 : sgn * (localExpectation PA a₁ l.1 * localExpectation PB b₁ l.2) ≤ 1 := by
      have hab := abs_mul_le_one_of_abs_le_one hsgn
        (abs_mul_le_one_of_abs_le_one (abs_localExpectation_le_one hPA a₁ l.1)
          (abs_localExpectation_le_one hPB b₁ l.2))
      exact (abs_le.mp hab).2
    have h2 : sgn * (localExpectation PA a₁ l.1 * localExpectation PB b₀ l.2) ≤ 1 := by
      have hab := abs_mul_le_one_of_abs_le_one hsgn
        (abs_mul_le_one_of_abs_le_one (abs_localExpectation_le_one hPA a₁ l.1)
          (abs_localExpectation_le_one hPB b₀ l.2))
      exact (abs_le.mp hab).2
    have hcoeff :
        2 + sgn * (localExpectation PA a₁ l.1 * localExpectation PB b₁ l.2 +
          localExpectation PA a₁ l.1 * localExpectation PB b₀ l.2) ≤ 4 := by
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff hdiff
  rw [chshWitness_def]
  split_ifs
  · exact hbranch 1 (by norm_num)
  · exact hbranch (-1) (by norm_num)

/-- Faithful-witness CHSH bound:
$\lvert E(0_A, 0_B) - E(0_A, 1_B) + E(1_A, 0_B) + E(1_A, 1_B) \rvert \le 2 +
\mathcal{N}'(\tilde{P}_\Lambda)$. -/
theorem abs_chshScore_le_two_add_faithfulNegativityWitness {ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB]
    {PA : Fin 2 → ΛA → Bool → ℝ} {PB : Fin 2 → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ) :
    |chshScore (bellCorrelation (quasiHVProb PA PB pΛ))| ≤
      2 + faithfulNegativityWitness pΛ := by
  have h1 := abs_chshScore_le_two_add_chshWitnessStd hPA hPB hpΛ
  have h2 := chshWitness_le_faithfulNegativityWitness hPA hPB 1 0 1 pΛ
  rw [← chshWitnessStd_def] at h2
  linarith

/-! ### Observable-Validity Cap $4$ and Tsirelson Negativity $2(\sqrt{2} - 1)$ -/

/-- Any valid conditional probability distribution over binary outcomes has CHSH score at most $4$.
-/
theorem abs_chshScore_le_four_of_isCondProbDist {P : Fin 2 → Fin 2 → Bool → Bool → ℝ}
    (hvalid : IsCondProbDist P) :
    |chshScore (bellCorrelation P)| ≤ 4 := by
  rw [chshScore_def]
  have h00 := abs_bellCorrelation_le_one hvalid 0 0
  have h01 := abs_bellCorrelation_le_one hvalid 0 1
  have h10 := abs_bellCorrelation_le_one hvalid 1 0
  have h11 := abs_bellCorrelation_le_one hvalid 1 1
  have htri1 := abs_add_le
    (bellCorrelation P 0 0 - bellCorrelation P 0 1 + bellCorrelation P 1 0)
    (bellCorrelation P 1 1)
  have htri2 := abs_add_le
    (bellCorrelation P 0 0 - bellCorrelation P 0 1)
    (bellCorrelation P 1 0)
  have htri3 := abs_sub (bellCorrelation P 0 0) (bellCorrelation P 0 1)
  linarith

/-- Whenever a quasiprobabilistic hidden-variable model induces a valid observable conditional
probability distribution $P(y_A, y_B \mid x_A, x_B) \in [0, 1]$, its CHSH score is capped by $4$.
-/
theorem abs_chshScore_le_four_of_isCondProbDist_quasiHVProb {ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB]
    {PA : Fin 2 → ΛA → Bool → ℝ} {PB : Fin 2 → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hvalid : IsCondProbDist (quasiHVProb PA PB pΛ)) :
    |chshScore (bellCorrelation (quasiHVProb PA PB pΛ))| ≤ 4 :=
  abs_chshScore_le_four_of_isCondProbDist hvalid

/-- The saturated quasiprobabilistic CHSH bound $2 + w$ equals the quantum Tsirelson bound
$2\sqrt{2}$ if and only if $w = 2(\sqrt{2} - 1)$, and this Tsirelson negativity lies in $(0, 2]$.
-/
theorem two_add_eq_two_sqrt_two_iff (w : ℝ) :
    (2 + w = 2 * Real.sqrt 2 ↔ w = 2 * (Real.sqrt 2 - 1)) ∧
      0 < 2 * (Real.sqrt 2 - 1) ∧ 2 * (Real.sqrt 2 - 1) ≤ 2 := by
  have h1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, by linarith, by linarith⟩

end Papers.arxiv_2105_01685
