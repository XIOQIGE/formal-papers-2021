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

public import Papers.arxiv_2105_01685.ChainedBell
public import Papers.arxiv_2105_01685.SaturationCHSH

/-!
# Saturation of the $n$-Setting Quasiprobabilistic Chained Bell Inequality

Explicit four-point shared-hidden-variable quasiprobability family saturating the $n$-setting
quasiprobabilistic chained Bell inequality
$\lvert S_n \rvert \le 2n - 2 + \mathcal{N}_n(\tilde{P}_\Lambda)$ for every $n \ge 2$ and every
target negativity $0 \le w \le 2$ up to the observable-validity and no-signalling cap $2n$.

## Main declarations

* `Papers.arxiv_2105_01685.localChainedScore`,
  `Papers.arxiv_2105_01685.chainedBellScore_diagQuasiHV`,
  `Papers.arxiv_2105_01685.abs_localChainedScore_le_two_mul_sub_two`: single-hidden-variable
  local chained Bell scores $\mathcal{M}_n(\lambda)$, diagonal weighted-sum decomposition of the
  observable chained Bell score, and local bound $\lvert \mathcal{M}_n(\lambda) \rvert \le 2n - 2$.
* `Papers.arxiv_2105_01685.satSignAN`, `Papers.arxiv_2105_01685.satSignBN`,
  `Papers.arxiv_2105_01685.satPAN`, `Papers.arxiv_2105_01685.satPBN`: the four deterministic
  $n$-setting classical local strategies with local chained scores $2n - 2$ for
  $\lambda \in \{0, 1, 2\}$ and $2n - 6$ for $\lambda = 3$.
* `Papers.arxiv_2105_01685.isCondProbDist_satN_iff`,
  `Papers.arxiv_2105_01685.isCondProbDist_satN_iff_le_two`: exact observable-validity
  characterization $-4 \le w \le 2$ (and $w \le 2$ for $w \ge 0$) for all $n \ge 2$.
* `Papers.arxiv_2105_01685.chainedWitness_satModelN`,
  `Papers.arxiv_2105_01685.printedChainedWitness_satModelN`,
  `Papers.arxiv_2105_01685.chainedBellScore_satModelN`,
  `Papers.arxiv_2105_01685.exists_saturating_chained_model`: exact evaluation of both the
  repaired and printed chained negativity witnesses to $w$, exact chained score $2n - 2 + w$, and
  uniform saturation across all $n \ge 2$ and $w \in [0, 2]$.

## Source correspondence

Corresponds to Section 3 (saturation remark following Theorem 2 ``) and
Appendix C (``, Equations `\eqref{eq:quasi_exmaple_n}`,
`\eqref{equ:quasi_n_measurement}`, `\eqref{equ:n-measuremnt_example}`, and the step-witness
evaluation) of Benjamin Morris, Lukas J. Fiderer, Ben Lang, and Daniel Goldwater, *Witnessing Bell
violations through probabilistic negativity* (`arXiv:2105.01685v1`), verified under standard Lean
axioms.

## Formalization Notes

In Equation `(C2)` of Appendix C (``, lines 637–639), the
single-hidden-variable local score $\mathcal{M}(\lambda)$ prints Bob's local expectations with
label $A$
($\langle A \rangle_\lambda^{i_B}$, $\langle A \rangle_\lambda^{(i-1)_B}$,
$\langle A \rangle_\lambda^{(n-1)_B}$) instead of $\langle B \rangle_\lambda^{\dots}$; this is a
notational typo in the display formula, as the surrounding prose and four deterministic strategies
in `\eqref{equ:n-measuremnt_example}` assign separate strategies to Alice and Bob. For this
four-strategy family, both $E(0_A, x_B) + E(0_A, (x-1)_B) \ge 0$ and
$E(x_A, x_B) + E(x_A, (x-1)_B) \ge 0$ hold for every $1 \le x \le n - 1$ when $0 \le w \le 2$, so
both `chainedWitness` and `printedChainedWitness` evaluate to $w$.
-/

public section

namespace Papers.arxiv_2105_01685

open ProbabilityTheory
open scoped BigOperators

/-! ### Single-Hidden-Variable Local Chained Bell Score -/

/-- Single-hidden-variable $n$-setting chained Bell score
$\mathcal{M}_n(\lambda) := \sum_{i=0}^{n-1} \langle A \rangle_\lambda^{i_A}
\langle B \rangle_\lambda^{i_B} + \sum_{i=1}^{n-1} \langle A \rangle_\lambda^{i_A}
\langle B \rangle_\lambda^{(i-1)_B} - \langle A \rangle_\lambda^{0_A}
\langle B \rangle_\lambda^{(n-1)_B}$. -/
def localChainedScore (n : ℕ) {Λ : Type*} (PA PB : Fin n → Λ → Bool → ℝ) (l : Λ) : ℝ :=
  chainedBellScore n (fun i j ↦ localExpectation PA i l * localExpectation PB j l)

/-- Definitional unfolding of `localChainedScore`. -/
lemma localChainedScore_def (n : ℕ) {Λ : Type*} (PA PB : Fin n → Λ → Bool → ℝ) (l : Λ) :
    localChainedScore n PA PB l =
      chainedBellScore n (fun i j ↦ localExpectation PA i l * localExpectation PB j l) := by
  rfl

/-- For $n = 2$, the local chained score coincides with `localCHSHScore`. -/
theorem localChainedScore_two {Λ : Type*} (PA PB : Fin 2 → Λ → Bool → ℝ) (l : Λ) :
    localChainedScore 2 PA PB l = localCHSHScore PA PB l := by
  rw [localChainedScore_def, chainedBellScore_two, chshScore_def, localCHSHScore_def]

/-- Diagonal shared-hidden-variable decomposition of the $n$-setting chained Bell score into the
weighted sum of local chained scores $\sum_\lambda \mathcal{M}_n(\lambda) q(\lambda)$. -/
theorem chainedBellScore_diagQuasiHV {n : ℕ} (hn : 0 < n) {Λ : Type*} [Fintype Λ]
    (PA PB : Fin n → Λ → Bool → ℝ) (q : Λ → ℝ) :
    chainedBellScore n (bellCorrelation (quasiHVProb PA PB (diagQuasiHV q))) =
      ∑ l : Λ, localChainedScore n PA PB l * q l := by
  simp only [chainedBellScore_def hn, localChainedScore_def]
  simp_rw [bellCorrelation_quasiHVProb, sum_mul_diagQuasiHV]
  have h1 :
      (∑ i : Fin n, ∑ l : Λ, localExpectation PA i l * localExpectation PB i l * q l) =
        ∑ l : Λ, (∑ i : Fin n, localExpectation PA i l * localExpectation PB i l) * q l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have h2 :
      (∑ i : Fin (n - 1), ∑ l : Λ,
          localExpectation PA ⟨i.1 + 1, by omega⟩ l *
            localExpectation PB ⟨i.1, by omega⟩ l * q l) =
        ∑ l : Λ, (∑ i : Fin (n - 1),
          localExpectation PA ⟨i.1 + 1, by omega⟩ l *
            localExpectation PB ⟨i.1, by omega⟩ l) * q l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Magnitude of the observable $n$-setting chained Bell score in a shared-hidden-variable model. -/
theorem abs_chainedBellScore_diagQuasiHV {n : ℕ} (hn : 0 < n) {Λ : Type*} [Fintype Λ]
    (PA PB : Fin n → Λ → Bool → ℝ) (q : Λ → ℝ) :
    |chainedBellScore n (bellCorrelation (quasiHVProb PA PB (diagQuasiHV q)))| =
      |∑ l : Λ, localChainedScore n PA PB l * q l| :=
  congrArg abs (chainedBellScore_diagQuasiHV hn PA PB q)

/-- Every $\lambda$-local $n$-setting chained Bell score satisfies
$\lvert \mathcal{M}_n(\lambda) \rvert \le 2n - 2$ for $n \ge 2$. -/
theorem abs_localChainedScore_le_two_mul_sub_two {n : ℕ} (hn : 2 ≤ n) {Λ : Type*}
    {PA PB : Fin n → Λ → Bool → ℝ}
    (hPA : ∀ x l, IsProbDist (PA x l)) (hPB : ∀ x l, IsProbDist (PB x l)) (l : Λ) :
    |localChainedScore n PA PB l| ≤ 2 * (n : ℝ) - 2 := by
  let PA' : Fin n → Unit → Bool → ℝ := fun x _ ↦ PA x l
  let PB' : Fin n → Unit → Bool → ℝ := fun x _ ↦ PB x l
  let pΛ : Unit × Unit → ℝ := fun _ ↦ 1
  have hpΛ : IsProbDist pΛ :=
    isProbDist_iff.mpr ⟨fun _ ↦ by simp [pΛ], by simp [pΛ]⟩
  have hle := abs_chainedBellScore_le_two_mul_sub_two_of_isProbDist hn
    (fun x _ ↦ hPA x l) (fun x _ ↦ hPB x l) hpΛ
  have heq :
      bellCorrelation (quasiHVProb PA' PB' pΛ) =
        fun i j ↦ localExpectation PA i l * localExpectation PB j l := by
    ext i j
    rw [bellCorrelation_quasiHVProb]
    simp [PA', PB', pΛ]
  rw [heq, ← localChainedScore_def] at hle
  exact hle

/-- Every $\lambda$-local $n$-setting chained Bell score lies in $[-(2n - 2), 2n - 2]$ for
$n \ge 2$. -/
theorem localChainedScore_mem_Icc {n : ℕ} (hn : 2 ≤ n) {Λ : Type*}
    {PA PB : Fin n → Λ → Bool → ℝ}
    (hPA : ∀ x l, IsProbDist (PA x l)) (hPB : ∀ x l, IsProbDist (PB x l)) (l : Λ) :
    -(2 * (n : ℝ) - 2) ≤ localChainedScore n PA PB l ∧
      localChainedScore n PA PB l ≤ 2 * (n : ℝ) - 2 :=
  abs_le.mp (abs_localChainedScore_le_two_mul_sub_two hn hPA hPB l)

/-! ### Four Deterministic $n$-Setting Strategies (`\eqref{equ:n-measuremnt_example}`) -/

/-- Alice's deterministic $n$-setting binary outcomes across the four hidden-variable states:
`[(-,...,-)]`, `[(+,-,...,-)]`, `[(+,...,+)]`, `[(+,-,...,-)]`. -/
def satSignAN (n : ℕ) (x : Fin n) (l : Fin 4) : Bool :=
  match l with
  | 0 => false
  | 1 => decide (x.1 = 0)
  | 2 => true
  | 3 => decide (x.1 = 0)

/-- Definitional unfolding of `satSignAN`. -/
lemma satSignAN_def (n : ℕ) (x : Fin n) (l : Fin 4) :
    satSignAN n x l =
      match l with
      | 0 => false
      | 1 => decide (x.1 = 0)
      | 2 => true
      | 3 => decide (x.1 = 0) := by rfl

/-- Bob's deterministic $n$-setting binary outcomes across the four hidden-variable states:
`[(-,...,-,+)]`, `[(-,...,-)]`, `[(+,...,+)]`, `[(-,...,-,+)]`. -/
def satSignBN (n : ℕ) (x : Fin n) (l : Fin 4) : Bool :=
  match l with
  | 0 => decide (x.1 = n - 1)
  | 1 => false
  | 2 => true
  | 3 => decide (x.1 = n - 1)

/-- Definitional unfolding of `satSignBN`. -/
lemma satSignBN_def (n : ℕ) (x : Fin n) (l : Fin 4) :
    satSignBN n x l =
      match l with
      | 0 => decide (x.1 = n - 1)
      | 1 => false
      | 2 => true
      | 3 => decide (x.1 = n - 1) := by rfl

/-- For $n = 2$, `satSignAN 2` agrees with the two-setting strategy `satSignA2`. -/
theorem satSignAN_two (x : Fin 2) (l : Fin 4) : satSignAN 2 x l = satSignA2 x l := by
  fin_cases x <;> fin_cases l <;> simp [satSignAN]

/-- For $n = 2$, `satSignBN 2` agrees with the two-setting strategy `satSignB2`. -/
theorem satSignBN_two (x : Fin 2) (l : Fin 4) : satSignBN 2 x l = satSignB2 x l := by
  fin_cases x <;> fin_cases l <;> simp [satSignBN]

/-- Alice's $\lambda$-local deterministic conditional distribution for the $n$-setting saturation
model. -/
def satPAN (n : ℕ) (x : Fin n) (l : Fin 4) : Bool → ℝ :=
  detLocalDist (satSignAN n x l)

/-- Definitional unfolding of `satPAN`. -/
lemma satPAN_def (n : ℕ) : satPAN n = fun x l ↦ detLocalDist (satSignAN n x l) := by rfl

@[simp]
lemma satPAN_apply (n : ℕ) (x : Fin n) (l : Fin 4) (y : Bool) :
    satPAN n x l y = detLocalDist (satSignAN n x l) y := by rfl

/-- Bob's $\lambda$-local deterministic conditional distribution for the $n$-setting saturation
model. -/
def satPBN (n : ℕ) (x : Fin n) (l : Fin 4) : Bool → ℝ :=
  detLocalDist (satSignBN n x l)

/-- Definitional unfolding of `satPBN`. -/
lemma satPBN_def (n : ℕ) : satPBN n = fun x l ↦ detLocalDist (satSignBN n x l) := by rfl

@[simp]
lemma satPBN_apply (n : ℕ) (x : Fin n) (l : Fin 4) (y : Bool) :
    satPBN n x l y = detLocalDist (satSignBN n x l) y := by rfl

/-- Each `satPAN n x l` is a valid probability distribution on `Bool`. -/
theorem isProbDist_satPAN (n : ℕ) (x : Fin n) (l : Fin 4) : IsProbDist (satPAN n x l) := by
  rw [satPAN_def]
  exact isProbDist_detLocalDist (satSignAN n x l)

/-- Each `satPBN n x l` is a valid probability distribution on `Bool`. -/
theorem isProbDist_satPBN (n : ℕ) (x : Fin n) (l : Fin 4) : IsProbDist (satPBN n x l) := by
  rw [satPBN_def]
  exact isProbDist_detLocalDist (satSignBN n x l)

private lemma localExpectation_satPAN (n : ℕ) (x : Fin n) (l : Fin 4) :
    localExpectation (satPAN n) x l = spinVal (satSignAN n x l) := by
  rw [satPAN_def]
  exact localExpectation_detLocalDist (satSignAN n) x l

private lemma localExpectation_satPBN (n : ℕ) (x : Fin n) (l : Fin 4) :
    localExpectation (satPBN n) x l = spinVal (satSignBN n x l) := by
  rw [satPBN_def]
  exact localExpectation_detLocalDist (satSignBN n) x l

private lemma sum_const_one {k : ℕ} {f : Fin k → ℝ} (hf : ∀ i, f i = 1) :
    (∑ i : Fin k, f i) = (k : ℝ) := by
  simp [hf]

/-- Exact local chained scores of the four deterministic strategies for all $n \ge 2$:
$\mathcal{M}_n(\lambda) = 2n - 2$ for $\lambda \in \{0, 1, 2\}$ and $\mathcal{M}_n(3) = 2n - 6$. -/
theorem localChainedScore_satN {n : ℕ} (hn : 2 ≤ n) (l : Fin 4) :
    localChainedScore n (satPAN n) (satPBN n) l =
      if l = 3 then 2 * (n : ℝ) - 6 else 2 * (n : ℝ) - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [localChainedScore_def]
  simp_rw [localExpectation_satPAN, localExpectation_satPBN]
  fin_cases l
  · change chainedBellScore (m + 2)
        (fun i j ↦ spinVal (satSignAN (m + 2) i 0) * spinVal (satSignBN (m + 2) j 0)) =
      if (0 : Fin 4) = 3 then 2 * ((m + 2 : ℕ) : ℝ) - 6 else 2 * ((m + 2 : ℕ) : ℝ) - 2
    rw [chainedBellScore_def (by omega : 0 < m + 2), Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin (m + 1),
        spinVal (satSignAN (m + 2) i.castSucc 0) *
          spinVal (satSignBN (m + 2) i.castSucc 0)) = ((m + 1 : ℕ) : ℝ) :=
      sum_const_one fun i ↦ by simp [satSignAN, satSignBN, Nat.ne_of_lt i.isLt]
    have h2 : (∑ i : Fin (m + 2 - 1),
        spinVal (satSignAN (m + 2) ⟨i.1 + 1, by omega⟩ 0) *
          spinVal (satSignBN (m + 2) ⟨i.1, by omega⟩ 0)) = ((m + 1 : ℕ) : ℝ) :=
      sum_const_one fun i ↦ by
        have hi : ¬(i.1 = m + 1) := by have := i.isLt; omega
        simp [satSignAN, satSignBN, hi]
    have h3 : spinVal (satSignAN (m + 2) (Fin.last (m + 1)) 0) *
        spinVal (satSignBN (m + 2) (Fin.last (m + 1)) 0) = -1 := by
      simp [satSignAN, satSignBN]
    have h4 : spinVal (satSignAN (m + 2) ⟨0, by omega⟩ 0) *
        spinVal (satSignBN (m + 2) ⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ 0) = -1 := by
      simp [satSignAN, satSignBN]
    rw [h1, h2, h3, h4]; push_cast; simp; ring
  · change chainedBellScore (m + 2)
        (fun i j ↦ spinVal (satSignAN (m + 2) i 1) * spinVal (satSignBN (m + 2) j 1)) =
      if (1 : Fin 4) = 3 then 2 * ((m + 2 : ℕ) : ℝ) - 6 else 2 * ((m + 2 : ℕ) : ℝ) - 2
    rw [chainedBellScore_def (by omega : 0 < m + 2), Fin.sum_univ_succ]
    have h1 : (∑ i : Fin (m + 1),
        spinVal (satSignAN (m + 2) i.succ 1) * spinVal (satSignBN (m + 2) i.succ 1)) =
        ((m + 1 : ℕ) : ℝ) :=
      sum_const_one fun _ ↦ by simp [satSignAN, satSignBN]
    have h2 : (∑ i : Fin (m + 2 - 1),
        spinVal (satSignAN (m + 2) ⟨i.1 + 1, by omega⟩ 1) *
          spinVal (satSignBN (m + 2) ⟨i.1, by omega⟩ 1)) = ((m + 1 : ℕ) : ℝ) :=
      sum_const_one fun _ ↦ by simp [satSignAN, satSignBN]
    have h3 : spinVal (satSignAN (m + 2) 0 1) * spinVal (satSignBN (m + 2) 0 1) = -1 := by
      simp [satSignAN, satSignBN]
    have h4 : spinVal (satSignAN (m + 2) ⟨0, by omega⟩ 1) *
        spinVal (satSignBN (m + 2) ⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ 1) = -1 := by
      simp [satSignAN, satSignBN]
    rw [h1, h2, h3, h4]; push_cast; simp; ring
  · change chainedBellScore (m + 2)
        (fun i j ↦ spinVal (satSignAN (m + 2) i 2) * spinVal (satSignBN (m + 2) j 2)) =
      if (2 : Fin 4) = 3 then 2 * ((m + 2 : ℕ) : ℝ) - 6 else 2 * ((m + 2 : ℕ) : ℝ) - 2
    rw [chainedBellScore_def (by omega : 0 < m + 2)]
    have h1 : (∑ i : Fin (m + 2),
        spinVal (satSignAN (m + 2) i 2) * spinVal (satSignBN (m + 2) i 2)) =
        ((m + 2 : ℕ) : ℝ) :=
      sum_const_one fun _ ↦ by simp [satSignAN, satSignBN]
    have h2 : (∑ i : Fin (m + 2 - 1),
        spinVal (satSignAN (m + 2) ⟨i.1 + 1, by omega⟩ 2) *
          spinVal (satSignBN (m + 2) ⟨i.1, by omega⟩ 2)) = ((m + 1 : ℕ) : ℝ) :=
      sum_const_one fun _ ↦ by simp [satSignAN, satSignBN]
    have h3 : spinVal (satSignAN (m + 2) ⟨0, by omega⟩ 2) *
        spinVal (satSignBN (m + 2) ⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ 2) = 1 := by
      simp [satSignAN, satSignBN]
    have hite :
        (if (2 : Fin 4) = 3 then 2 * ((m + 2 : ℕ) : ℝ) - 6 else 2 * ((m + 2 : ℕ) : ℝ) - 2) =
          2 * ((m + 2 : ℕ) : ℝ) - 2 := rfl
    rw [h1, h2, h3, hite]; push_cast; ring
  · change chainedBellScore (m + 2)
        (fun i j ↦ spinVal (satSignAN (m + 2) i 3) * spinVal (satSignBN (m + 2) j 3)) =
      if (3 : Fin 4) = 3 then 2 * ((m + 2 : ℕ) : ℝ) - 6 else 2 * ((m + 2 : ℕ) : ℝ) - 2
    rw [chainedBellScore_def (by omega : 0 < m + 2), Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin m,
        spinVal (satSignAN (m + 2) i.castSucc.succ 3) *
          spinVal (satSignBN (m + 2) i.castSucc.succ 3)) = (m : ℝ) :=
      sum_const_one fun i ↦ by
        have hi : ¬(i.1 = m) := Nat.ne_of_lt i.isLt
        simp [satSignAN, satSignBN, hi]
    have h2 : (∑ i : Fin (m + 2 - 1),
        spinVal (satSignAN (m + 2) ⟨i.1 + 1, by omega⟩ 3) *
          spinVal (satSignBN (m + 2) ⟨i.1, by omega⟩ 3)) = ((m + 1 : ℕ) : ℝ) :=
      sum_const_one fun i ↦ by
        have hi : ¬(i.1 = m + 1) := by have := i.isLt; omega
        simp [satSignAN, satSignBN, hi]
    have h3 : spinVal (satSignAN (m + 2) 0 3) * spinVal (satSignBN (m + 2) 0 3) = -1 := by
      simp [satSignAN, satSignBN]
    have h4 : spinVal (satSignAN (m + 2) (Fin.last m).succ 3) *
        spinVal (satSignBN (m + 2) (Fin.last m).succ 3) = -1 := by
      simp [satSignAN, satSignBN]
    have h5 : spinVal (satSignAN (m + 2) ⟨0, by omega⟩ 3) *
        spinVal (satSignBN (m + 2) ⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ 3) = 1 := by
      simp [satSignAN, satSignBN]
    have hite :
        (if (3 : Fin 4) = 3 then 2 * ((m + 2 : ℕ) : ℝ) - 6 else 2 * ((m + 2 : ℕ) : ℝ) - 2) =
          2 * ((m + 2 : ℕ) : ℝ) - 6 := rfl
    rw [h1, h2, h3, h4, h5, hite]; push_cast; ring

/-! ### Observable Probability Table Validity (`-4 ≤ w ≤ 2`) -/

/-- Exact observable-validity characterization for the $n$-setting saturation model ($n \ge 2$):
the induced conditional table is a valid probability distribution if and only if $-4 \le w \le 2$
(equivalently $\tilde{P}_\Lambda(\lambda) \ge 0$ for $\lambda \in \{0, 1, 2\}$ and
$\tilde{P}_\Lambda(\lambda) + \tilde{P}_\Lambda(3) \ge 0$). -/
theorem isCondProbDist_satN_iff {n : ℕ} (hn : 2 ≤ n) (w : ℝ) :
    IsCondProbDist (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w))) ↔
      -4 ≤ w ∧ w ≤ 2 := by
  have hp : IsQuasiprobability (diagQuasiHV (satQuasiWeights w)) :=
    isQuasiprobability_diagQuasiHV_iff.mpr (isQuasiprobability_satQuasiWeights w)
  rw [quasiHVProb_isCondProbDist_iff (isProbDist_satPAN n) (isProbDist_satPBN n) hp]
  refine ⟨fun h ↦ ?_, fun ⟨hw4, hw2⟩ xA xB yA yB ↦ ?_⟩
  · have h_pos := h ⟨0, by omega⟩ ⟨0, by omega⟩ false false
    have h_diff := h ⟨0, by omega⟩ ⟨0, by omega⟩ true false
    rw [quasiHVProb_diagQuasiHV_apply, Fin.sum_univ_four] at h_pos h_diff
    have hn1 : ¬(0 = n - 1) := by omega
    have heval1 :
        satPAN n ⟨0, by omega⟩ 0 false * satPBN n ⟨0, by omega⟩ 0 false * satQuasiWeights w 0 +
          satPAN n ⟨0, by omega⟩ 1 false * satPBN n ⟨0, by omega⟩ 1 false * satQuasiWeights w 1 +
          satPAN n ⟨0, by omega⟩ 2 false * satPBN n ⟨0, by omega⟩ 2 false * satQuasiWeights w 2 +
          satPAN n ⟨0, by omega⟩ 3 false * satPBN n ⟨0, by omega⟩ 3 false * satQuasiWeights w 3 =
          (4 + w) / 12 := by
      simp [satPAN, satPBN, satSignAN, satSignBN, hn1]
    have heval2 :
        satPAN n ⟨0, by omega⟩ 0 true * satPBN n ⟨0, by omega⟩ 0 false * satQuasiWeights w 0 +
          satPAN n ⟨0, by omega⟩ 1 true * satPBN n ⟨0, by omega⟩ 1 false * satQuasiWeights w 1 +
          satPAN n ⟨0, by omega⟩ 2 true * satPBN n ⟨0, by omega⟩ 2 false * satQuasiWeights w 2 +
          satPAN n ⟨0, by omega⟩ 3 true * satPBN n ⟨0, by omega⟩ 3 false * satQuasiWeights w 3 =
          (4 - 2 * w) / 12 := by
      simp [satPAN, satPBN, satSignAN, satSignBN, hn1]
      ring
    rw [heval1] at h_pos
    rw [heval2] at h_diff
    exact ⟨by linarith, by linarith⟩
  · rw [quasiHVProb_diagQuasiHV_apply, Fin.sum_univ_four]
    let t (l : Fin 4) : ℝ := satPAN n xA l yA * satPBN n xB l yB * satQuasiWeights w l
    change 0 ≤ t 0 + t 1 + t 2 + t 3
    have hw_pos : 0 ≤ (4 + w) / 12 := by linarith
    have ht_nonneg {l : Fin 4} (hl : l ≠ 3) : 0 ≤ t l :=
      mul_nonneg (mul_nonneg ((isProbDist_satPAN n xA l).nonneg yA)
        ((isProbDist_satPBN n xB l).nonneg yB))
        (by
          rw [satQuasiWeights_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hl h))]
          exact hw_pos)
    have ht0 : 0 ≤ t 0 := ht_nonneg (by decide)
    have ht1 : 0 ≤ t 1 := ht_nonneg (by decide)
    have ht2 : 0 ≤ t 2 := ht_nonneg (by decide)
    by_cases hmatch : yA = satSignAN n xA 3 ∧ yB = satSignBN n xB 3
    · rcases hmatch with ⟨rfl, rfl⟩
      by_cases hw0 : w ≤ 0
      · have ht3 : 0 ≤ t 3 :=
          mul_nonneg (mul_nonneg ((isProbDist_satPAN n xA 3).nonneg _)
            ((isProbDist_satPBN n xB 3).nonneg _)) (by simp; linarith)
        linarith
      · have ht3 : t 3 = -w / 4 := by simp [t]
        by_cases hxA : xA.1 = 0
        · by_cases hxB : xB.1 = n - 1
          · have ht2_eq : t 2 = (4 + w) / 12 := by simp [t, satSignAN, satSignBN, hxA, hxB]
            linarith
          · have ht1_eq : t 1 = (4 + w) / 12 := by simp [t, satSignAN, satSignBN, hxA, hxB]
            linarith
        · have ht0_eq : t 0 = (4 + w) / 12 := by simp [t, satSignAN, satSignBN, hxA]
          linarith
    · have ht3 : t 3 = 0 := by
        by_cases hA : yA = satSignAN n xA 3
        · have hB : yB ≠ satSignBN n xB 3 := fun hB ↦ hmatch ⟨hA, hB⟩
          simp [t, hB]
        · simp [t, hA]
      linarith

/-- For nonnegative `w`, the $n$-setting saturation model ($n \ge 2$) induces a valid conditional
probability distribution if and only if $w \le 2$. -/
theorem isCondProbDist_satN_iff_le_two {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 0 ≤ w) :
    IsCondProbDist (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w))) ↔
      w ≤ 2 := by
  rw [isCondProbDist_satN_iff hn]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩

/-! ### Step Correlations, Exact Witness Evaluation, and Saturation -/

private lemma bellCorrelation_satN_zero {n : ℕ} (w : ℝ) (j : Fin n) :
    bellCorrelation (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w)))
        ⟨0, by have := j.isLt; omega⟩ j =
      if j.1 = n - 1 then (-1 - w) / 3 else (1 + w) / 3 := by
  rw [bellCorrelation_quasiHVProb, sum_mul_diagQuasiHV, Fin.sum_univ_four]
  simp_rw [localExpectation_satPAN, localExpectation_satPBN]
  by_cases hj : j.1 = n - 1
  · simp [satSignAN, satSignBN, hj]; ring
  · simp [satSignAN, satSignBN, hj]; ring

private lemma bellCorrelation_satN_pos {n : ℕ} (w : ℝ) {i : Fin n} (hi : 0 < i.1) (j : Fin n) :
    bellCorrelation (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w))) i j =
      if j.1 = n - 1 then (1 + w) / 3 else 1 := by
  rw [bellCorrelation_quasiHVProb, sum_mul_diagQuasiHV, Fin.sum_univ_four]
  simp_rw [localExpectation_satPAN, localExpectation_satPBN]
  have hi0 : ¬(i.1 = 0) := by omega
  by_cases hj : j.1 = n - 1
  · simp [satSignAN, satSignBN, hi0, hj]; ring
  · simp [satSignAN, satSignBN, hi0, hj]; ring

private lemma chainedStepWitnessBranch_neg_one_satN {n : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (i : Fin (n - 1)) :
    chainedStepWitnessBranch n (satPAN n) (satPBN n) i (-1) (diagQuasiHV (satQuasiWeights w)) =
      if i.1 + 1 = n - 1 then w else 0 := by
  rw [chainedStepWitnessBranch_def, chshWitnessBranch_def, sum_mul_abs_sub_diagQuasiHV,
    Fin.sum_univ_four]
  simp_rw [localExpectation_satPAN, localExpectation_satPBN]
  have h012 : |(4 + w) / 12| = (4 + w) / 12 := abs_of_nonneg (by linarith)
  have h3 : |-w / 4| = w / 4 := by rw [neg_div, abs_neg, abs_of_nonneg (by linarith)]
  have hi_ne : ¬(i.1 = n - 1) := by have := i.isLt; omega
  by_cases hlast : i.1 + 1 = n - 1
  · simp [satSignAN, satSignBN, hi_ne, hlast, h012, h3]; ring
  · simp [satSignAN, satSignBN, hi_ne, hlast, h012, h3]; norm_num

/-- For every $n \ge 2$ and $w \ge 0$, the repaired $n$-setting chained negativity witness
evaluates to `w` on the four-point saturation model. -/
theorem chainedWitness_satModelN {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 0 ≤ w) :
    chainedWitness n (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w)) = w := by
  rw [chainedWitness_def]
  have hstep (i : Fin (n - 1)) :
      chainedStepWitness n (satPAN n) (satPBN n) i (diagQuasiHV (satQuasiWeights w)) =
        if i.1 + 1 = n - 1 then w else 0 := by
    rw [chainedStepWitness_def]
    have hnonneg :
        0 ≤ bellCorrelation (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w)))
              ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
            bellCorrelation (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w)))
              ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ := by
      rw [bellCorrelation_satN_pos w (by simp : 0 < (⟨i.1 + 1, by omega⟩ : Fin n).1)
          ⟨i.1 + 1, by omega⟩,
        bellCorrelation_satN_pos w (by simp : 0 < (⟨i.1 + 1, by omega⟩ : Fin n).1)
          ⟨i.1, by omega⟩]
      split_ifs <;> linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hnonneg) h)),
      chainedStepWitnessBranch_neg_one_satN hw i]
  simp_rw [hstep]
  let ilast : Fin (n - 1) := ⟨n - 2, by omega⟩
  rw [Finset.sum_eq_single ilast
    (fun i _ hne ↦ ite_eq_right_iff.mpr
      (fun heq ↦ False.elim (hne (Fin.ext (by dsimp [ilast]; omega)))))
    (fun h ↦ False.elim (h (Finset.mem_univ ilast))),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by dsimp [ilast]; omega)))]

/-- For every $n \ge 2$ and $w \ge 0$, the printed chained negativity witness also evaluates
to `w` on the four-point saturation model (since $E(0_A, x_B) + E(0_A, (x-1)_B) \ge 0$ for all
steps). -/
theorem printedChainedWitness_satModelN {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw0 : 0 ≤ w) :
    printedChainedWitness n (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w)) = w := by
  rw [printedChainedWitness_def]
  have hstep (i : Fin (n - 1)) :
      printedChainedStepWitness n (satPAN n) (satPBN n) i (diagQuasiHV (satQuasiWeights w)) =
        if i.1 + 1 = n - 1 then w else 0 := by
    rw [printedChainedStepWitness_def]
    have hnonneg :
        0 ≤ bellCorrelation (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w)))
              ⟨0, by have := i.isLt; omega⟩ ⟨i.1 + 1, by omega⟩ +
            bellCorrelation (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w)))
              ⟨0, by have := i.isLt; omega⟩ ⟨i.1, by omega⟩ := by
      rw [bellCorrelation_satN_zero w ⟨i.1 + 1, by omega⟩,
        bellCorrelation_satN_zero w ⟨i.1, by omega⟩]
      have hi_ne : ¬((⟨i.1, by omega⟩ : Fin n).1 = n - 1) := by have := i.isLt; dsimp; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi_ne h))]
      split_ifs <;> linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hnonneg) h)),
      chainedStepWitnessBranch_neg_one_satN hw0 i]
  simp_rw [hstep]
  let ilast : Fin (n - 1) := ⟨n - 2, by omega⟩
  rw [Finset.sum_eq_single ilast
    (fun i _ hne ↦ ite_eq_right_iff.mpr
      (fun heq ↦ False.elim (hne (Fin.ext (by dsimp [ilast]; omega)))))
    (fun h ↦ False.elim (h (Finset.mem_univ ilast))),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by dsimp [ilast]; omega)))]

/-- The $n$-setting chained Bell score of the four-point saturation model equals $2n - 2 + w$ for
all $n \ge 2$ and all `w : ℝ`. -/
theorem chainedBellScore_satModelN {n : ℕ} (hn : 2 ≤ n) (w : ℝ) :
    chainedBellScore n
        (bellCorrelation (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w)))) =
      2 * (n : ℝ) - 2 + w := by
  rw [chainedBellScore_diagQuasiHV (by omega : 0 < n), Fin.sum_univ_four,
    localChainedScore_satN hn 0, localChainedScore_satN hn 1,
    localChainedScore_satN hn 2, localChainedScore_satN hn 3]
  simp
  ring

/-- Exact saturation of the $n$-setting quasiprobabilistic chained Bell inequality for every
$n \ge 2$ and $w \ge 0$. -/
theorem abs_chainedBellScore_satModelN {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 0 ≤ w) :
    |chainedBellScore n
        (bellCorrelation (quasiHVProb (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w))))| =
      2 * (n : ℝ) - 2 +
        chainedWitness n (satPAN n) (satPBN n) (diagQuasiHV (satQuasiWeights w)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [chainedBellScore_satModelN hn, chainedWitness_satModelN hn hw,
    abs_of_nonneg (by linarith)]

/-- Uniform saturation of the $n$-setting quasiprobabilistic chained Bell inequality across the
entire physical negativity interval: for every $n \ge 2$ and $w \in [0, 2]$, there exists a
four-point quasiprobabilistic hidden-variable model inducing a valid conditional probability
distribution (hence no-signalling) with witness $\mathcal{N}_n(\tilde{P}_\Lambda) = w$ and chained
Bell score $\lvert S_n \rvert = 2n - 2 + \mathcal{N}_n(\tilde{P}_\Lambda)$. -/
theorem exists_saturating_chained_model {n : ℕ} (hn : 2 ≤ n) {w : ℝ}
    (hw0 : 0 ≤ w) (hw2 : w ≤ 2) :
    ∃ (PA : Fin n → Fin 4 → Bool → ℝ) (PB : Fin n → Fin 4 → Bool → ℝ)
      (pΛ : Fin 4 × Fin 4 → ℝ),
      (∀ xA lA, IsProbDist (PA xA lA)) ∧
      (∀ xB lB, IsProbDist (PB xB lB)) ∧
      IsQuasiprobability pΛ ∧
      IsCondProbDist (quasiHVProb PA PB pΛ) ∧
      chainedWitness n PA PB pΛ = w ∧
      printedChainedWitness n PA PB pΛ = w ∧
      |chainedBellScore n (bellCorrelation (quasiHVProb PA PB pΛ))| =
        2 * (n : ℝ) - 2 + chainedWitness n PA PB pΛ := by
  refine ⟨satPAN n, satPBN n, diagQuasiHV (satQuasiWeights w),
    isProbDist_satPAN n, isProbDist_satPBN n,
    isQuasiprobability_diagQuasiHV_iff.mpr (isQuasiprobability_satQuasiWeights w),
    (isCondProbDist_satN_iff_le_two hn hw0).mpr hw2,
    chainedWitness_satModelN hn hw0,
    printedChainedWitness_satModelN hn hw0,
    abs_chainedBellScore_satModelN hn hw0⟩

end Papers.arxiv_2105_01685
