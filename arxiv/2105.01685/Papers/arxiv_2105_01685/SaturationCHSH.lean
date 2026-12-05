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

public import Papers.arxiv_2105_01685.QuasiprobabilityBell

/-!
# Saturation of the Quasiprobabilistic CHSH Inequality

Explicit four-point hidden-variable quasiprobability family saturating the two-setting
quasiprobabilistic CHSH inequality $\lvert S \rvert \le 2 + \mathcal{N}(\tilde{P}_\Lambda)$
throughout the entire non-negative witness regime $0 \le w \le 2$ up to the observable-validity
and no-signalling cap $4$, including the Tsirelson bound $2\sqrt{2}$ at $w = 2(\sqrt{2} - 1)$.

## Main declarations

* `Papers.arxiv_2105_01685.detLocalDist`, `Papers.arxiv_2105_01685.localCHSHScore`,
  `Papers.arxiv_2105_01685.chshScore_diagQuasiHV`,
  `Papers.arxiv_2105_01685.abs_localCHSHScore_le_two`: deterministic $\lambda$-local binary
  distributions, single-hidden-variable local CHSH scores $\mathcal{M}(\lambda) \in [-2, 2]$,
  and the diagonal weighted-sum decomposition of the observable CHSH score.
* `Papers.arxiv_2105_01685.satQuasiWeights`,
  `Papers.arxiv_2105_01685.isQuasiprobability_satQuasiWeights`,
  `Papers.arxiv_2105_01685.isProbDist_satQuasiWeights_iff`: four-point quasiprobability
  weights $\tilde{P}_\Lambda(\lambda)$ taking $(4 + w)/12$ for $\lambda \in \{0, 1, 2\}$ and
  $-w / 4$ for $\lambda = 3$.
* `Papers.arxiv_2105_01685.satSignA2`, `Papers.arxiv_2105_01685.satSignB2`,
  `Papers.arxiv_2105_01685.satPA2`, `Papers.arxiv_2105_01685.satPB2`: the four deterministic
  classical local strategies with local CHSH scores $+2, +2, +2, -2$.
* `Papers.arxiv_2105_01685.chshSatTable`,
  `Papers.arxiv_2105_01685.quasiHVProb_satPA2_satPB2_eq_chshSatTable`,
  `Papers.arxiv_2105_01685.isCondProbDist_chshSatTable_iff`: closed-form $4 \times 4$
  conditional probability table and exact validity equivalence $-4 \le w \le 2$.
* `Papers.arxiv_2105_01685.chshWitnessStd_satModel`,
  `Papers.arxiv_2105_01685.chshScore_satModel`,
  `Papers.arxiv_2105_01685.exists_saturating_chsh_model`,
  `Papers.arxiv_2105_01685.exists_saturating_chsh_model_tsirelson`,
  `Papers.arxiv_2105_01685.exists_saturating_chsh_model_nosignalling`: exact witness evaluation
  $\mathcal{N}(\tilde{P}_\Lambda) = w$, score $2 + w$, and saturation across $0 \le w \le 2$.

## Source correspondence

Corresponds to Section 4 (``), Equations `\eqref{eq:CHSH_example2}`,
`\eqref{eq:prob_sat_2}`, and `\eqref{CHSH_table}` of Benjamin Morris, Lukas J. Fiderer, Ben Lang,
and Daniel Goldwater, *Witnessing Bell violations through probabilistic negativity*
(`arXiv:2105.01685v1`), verified under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01685

open ProbabilityTheory
open scoped BigOperators

/-! ### Deterministic Local Distributions and Single-HV CHSH Score -/

/-- Deterministic binary outcome distribution concentrated on `b : Bool`. -/
def detLocalDist (b : Bool) (y : Bool) : ℝ :=
  if y = b then 1 else 0

/-- Definitional unfolding of `detLocalDist`. -/
lemma detLocalDist_def (b : Bool) :
    detLocalDist b = fun y ↦ if y = b then 1 else 0 := by rfl

/-- Pointwise evaluation of `detLocalDist`. -/
@[simp]
lemma detLocalDist_apply (b y : Bool) :
    detLocalDist b y = if y = b then 1 else 0 := by rfl

/-- Every deterministic binary distribution `detLocalDist b` is a probability distribution. -/
lemma isProbDist_detLocalDist (b : Bool) : IsProbDist (detLocalDist b) := by
  rw [detLocalDist_def]
  exact isProbDist_ite_eq b

/-- The $\lambda$-local expectation value of a deterministic binary strategy equals `spinVal`. -/
lemma localExpectation_detLocalDist {X Λ : Type*} (s : X → Λ → Bool) (x : X) (l : Λ) :
    localExpectation (fun x' l' ↦ detLocalDist (s x' l')) x l = spinVal (s x l) := by
  rw [localExpectation_apply, detLocalDist_apply, detLocalDist_apply]
  cases s x l <;> simp [spinVal_def]

/-- Single-hidden-variable CHSH score
$\mathcal{M}(\lambda) := \langle A \rangle_\lambda^{0_A} \langle B \rangle_\lambda^{0_B} -
\langle A \rangle_\lambda^{0_A} \langle B \rangle_\lambda^{1_B} +
\langle A \rangle_\lambda^{1_A} \langle B \rangle_\lambda^{0_B} +
\langle A \rangle_\lambda^{1_A} \langle B \rangle_\lambda^{1_B}$. -/
def localCHSHScore {Λ : Type*} (PA PB : Fin 2 → Λ → Bool → ℝ) (l : Λ) : ℝ :=
  localExpectation PA 0 l * localExpectation PB 0 l -
    localExpectation PA 0 l * localExpectation PB 1 l +
    localExpectation PA 1 l * localExpectation PB 0 l +
    localExpectation PA 1 l * localExpectation PB 1 l

/-- Definitional unfolding of `localCHSHScore`. -/
lemma localCHSHScore_def {Λ : Type*} (PA PB : Fin 2 → Λ → Bool → ℝ) (l : Λ) :
    localCHSHScore PA PB l =
      localExpectation PA 0 l * localExpectation PB 0 l -
        localExpectation PA 0 l * localExpectation PB 1 l +
        localExpectation PA 1 l * localExpectation PB 0 l +
        localExpectation PA 1 l * localExpectation PB 1 l := by rfl

/-- Diagonal shared-hidden-variable decomposition of the observable CHSH score into the
weighted sum of local CHSH scores $\sum_\lambda \mathcal{M}(\lambda) q(\lambda)$. -/
theorem chshScore_diagQuasiHV {Λ : Type*} [Fintype Λ]
    (PA PB : Fin 2 → Λ → Bool → ℝ) (q : Λ → ℝ) :
    chshScore (bellCorrelation (quasiHVProb PA PB (diagQuasiHV q))) =
      ∑ l : Λ, localCHSHScore PA PB l * q l := by
  rw [chshScore_def]
  simp_rw [bellCorrelation_quasiHVProb, sum_mul_diagQuasiHV]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [localCHSHScore_def]
  ring

/-- Magnitude of the observable CHSH score in a shared-hidden-variable model. -/
theorem abs_chshScore_diagQuasiHV {Λ : Type*} [Fintype Λ]
    (PA PB : Fin 2 → Λ → Bool → ℝ) (q : Λ → ℝ) :
    |chshScore (bellCorrelation (quasiHVProb PA PB (diagQuasiHV q)))| =
      |∑ l : Λ, localCHSHScore PA PB l * q l| :=
  congrArg abs (chshScore_diagQuasiHV PA PB q)

/-- Every $\lambda$-local CHSH score satisfies $\lvert \mathcal{M}(\lambda) \rvert \le 2$. -/
theorem abs_localCHSHScore_le_two {Λ : Type*} {PA PB : Fin 2 → Λ → Bool → ℝ}
    (hPA : ∀ x l, IsProbDist (PA x l)) (hPB : ∀ x l, IsProbDist (PB x l)) (l : Λ) :
    |localCHSHScore PA PB l| ≤ 2 := by
  let a₀ := localExpectation PA 0 l
  let a₁ := localExpectation PA 1 l
  let b₀ := localExpectation PB 0 l
  let b₁ := localExpectation PB 1 l
  have ha₀ : |a₀| ≤ 1 := abs_localExpectation_le_one hPA 0 l
  have ha₁ : |a₁| ≤ 1 := abs_localExpectation_le_one hPA 1 l
  have hb₀ : -1 ≤ b₀ ∧ b₀ ≤ 1 := abs_le.mp (abs_localExpectation_le_one hPB 0 l)
  have hb₁ : -1 ≤ b₁ ∧ b₁ ≤ 1 := abs_le.mp (abs_localExpectation_le_one hPB 1 l)
  have hfac : localCHSHScore PA PB l = a₀ * (b₀ - b₁) + a₁ * (b₀ + b₁) := by
    rw [localCHSHScore_def]
    dsimp [a₀, a₁, b₀, b₁]
    ring
  have h1 : |a₀ * (b₀ - b₁)| ≤ |b₀ - b₁| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha₀ (abs_nonneg _)).trans_eq (one_mul _)
  have h2 : |a₁ * (b₀ + b₁)| ≤ |b₀ + b₁| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _)).trans_eq (one_mul _)
  have hsum : |b₀ - b₁| + |b₀ + b₁| ≤ 2 := by
    rcases abs_cases (b₀ - b₁) with ⟨hd, _⟩ | ⟨hd, _⟩ <;>
      rcases abs_cases (b₀ + b₁) with ⟨hs, _⟩ | ⟨hs, _⟩ <;> linarith
  have htri := abs_add_le (a₀ * (b₀ - b₁)) (a₁ * (b₀ + b₁))
  rw [hfac]
  linarith

/-- Every $\lambda$-local CHSH score lies in $[-2, 2]$. -/
theorem localCHSHScore_mem_Icc {Λ : Type*} {PA PB : Fin 2 → Λ → Bool → ℝ}
    (hPA : ∀ x l, IsProbDist (PA x l)) (hPB : ∀ x l, IsProbDist (PB x l)) (l : Λ) :
    -2 ≤ localCHSHScore PA PB l ∧ localCHSHScore PA PB l ≤ 2 :=
  abs_le.mp (abs_localCHSHScore_le_two hPA hPB l)

/-! ### Four-Point Saturation Quasiprobability Distribution -/

/-- Four-point hidden-variable quasiprobability weight $\tilde{P}_\Lambda(\lambda)$ taking
$(4 + w)/12$ on indices $0, 1, 2$ and $-w/4$ on index $3$. -/
noncomputable def satQuasiWeights (w : ℝ) (l : Fin 4) : ℝ :=
  if l = 3 then -w / 4 else (4 + w) / 12

/-- Definitional unfolding of `satQuasiWeights`. -/
lemma satQuasiWeights_def (w : ℝ) :
    satQuasiWeights w = fun l : Fin 4 ↦ if l = 3 then -w / 4 else (4 + w) / 12 := by rfl

/-- Pointwise evaluation of `satQuasiWeights`. -/
lemma satQuasiWeights_apply (w : ℝ) (l : Fin 4) :
    satQuasiWeights w l = if l = 3 then -w / 4 else (4 + w) / 12 := by rfl

@[simp] lemma satQuasiWeights_zero (w : ℝ) : satQuasiWeights w 0 = (4 + w) / 12 := by
  simp [satQuasiWeights_apply]
@[simp] lemma satQuasiWeights_one (w : ℝ) : satQuasiWeights w 1 = (4 + w) / 12 := by
  simp [satQuasiWeights_apply]
@[simp] lemma satQuasiWeights_two (w : ℝ) : satQuasiWeights w 2 = (4 + w) / 12 := by
  simp [satQuasiWeights_apply]
@[simp] lemma satQuasiWeights_three (w : ℝ) : satQuasiWeights w 3 = -w / 4 := by
  simp [satQuasiWeights_apply]

/-- For every real parameter `w`, `satQuasiWeights w` sums to $1$ and is therefore a
quasiprobability distribution. -/
theorem isQuasiprobability_satQuasiWeights (w : ℝ) :
    IsQuasiprobability (satQuasiWeights w) := by
  rw [isQuasiprobability_iff, Fin.sum_univ_four]
  simp
  ring

/-- The four-point weights `satQuasiWeights w` form a nonnegative probability distribution
if and only if $-4 \le w \le 0$. -/
theorem isProbDist_satQuasiWeights_iff (w : ℝ) :
    IsProbDist (satQuasiWeights w) ↔ -4 ≤ w ∧ w ≤ 0 := by
  rw [isProbDist_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hw4, hw0⟩ ↦ ⟨fun l ↦ ?_, ?_⟩⟩
  · have h0 : 0 ≤ satQuasiWeights w 0 := h.1 0
    have h3 : 0 ≤ satQuasiWeights w 3 := h.1 3
    simp at h0 h3
    exact ⟨by linarith, by linarith⟩
  · fin_cases l <;> simp <;> linarith
  · exact (isQuasiprobability_satQuasiWeights w).sum_eq_one

/-- For nonnegative `w`, `satQuasiWeights w` is a classical probability distribution if and only
if `w = 0`. -/
theorem isProbDist_satQuasiWeights_iff_eq_zero {w : ℝ} (hw : 0 ≤ w) :
    IsProbDist (satQuasiWeights w) ↔ w = 0 := by
  rw [isProbDist_satQuasiWeights_iff]
  exact ⟨fun ⟨_, hle⟩ ↦ le_antisymm hle hw, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-! ### Four Deterministic Classical Strategies and Exact Probability Table -/

/-- Alice's deterministic binary outcomes across the four hidden-variable states. -/
def satSignA2 (x : Fin 2) (l : Fin 4) : Bool :=
  match l.1, x.1 with
  | 1, 0 => true
  | 2, _ => true
  | 3, 0 => true
  | _, _ => false

/-- Definitional unfolding of `satSignA2`. -/
lemma satSignA2_def (x : Fin 2) (l : Fin 4) :
    satSignA2 x l =
      match l.1, x.1 with
      | 1, 0 => true
      | 2, _ => true
      | 3, 0 => true
      | _, _ => false := by rfl

@[simp] lemma satSignA2_zero (x : Fin 2) : satSignA2 x 0 = false := by fin_cases x <;> rfl
@[simp] lemma satSignA2_zero_one : satSignA2 0 1 = true := by rfl
@[simp] lemma satSignA2_one_one : satSignA2 1 1 = false := by rfl
@[simp] lemma satSignA2_two (x : Fin 2) : satSignA2 x 2 = true := by fin_cases x <;> rfl
@[simp] lemma satSignA2_zero_three : satSignA2 0 3 = true := by rfl
@[simp] lemma satSignA2_one_three : satSignA2 1 3 = false := by rfl

/-- Bob's deterministic binary outcomes across the four hidden-variable states. -/
def satSignB2 (x : Fin 2) (l : Fin 4) : Bool :=
  match l.1, x.1 with
  | 0, 1 => true
  | 2, _ => true
  | 3, 1 => true
  | _, _ => false

/-- Definitional unfolding of `satSignB2`. -/
lemma satSignB2_def (x : Fin 2) (l : Fin 4) :
    satSignB2 x l =
      match l.1, x.1 with
      | 0, 1 => true
      | 2, _ => true
      | 3, 1 => true
      | _, _ => false := by rfl

@[simp] lemma satSignB2_zero_zero : satSignB2 0 0 = false := by rfl
@[simp] lemma satSignB2_one_zero : satSignB2 1 0 = true := by rfl
@[simp] lemma satSignB2_one (x : Fin 2) : satSignB2 x 1 = false := by fin_cases x <;> rfl
@[simp] lemma satSignB2_two (x : Fin 2) : satSignB2 x 2 = true := by fin_cases x <;> rfl
@[simp] lemma satSignB2_zero_three : satSignB2 0 3 = false := by rfl
@[simp] lemma satSignB2_one_three : satSignB2 1 3 = true := by rfl

/-- Alice's $\lambda$-local deterministic conditional distribution for the saturation model. -/
def satPA2 (x : Fin 2) (l : Fin 4) : Bool → ℝ :=
  detLocalDist (satSignA2 x l)

/-- Definitional unfolding of `satPA2`. -/
lemma satPA2_def : satPA2 = fun x l ↦ detLocalDist (satSignA2 x l) := by rfl

/-- Pointwise evaluation of `satPA2`. -/
@[simp]
lemma satPA2_apply (x : Fin 2) (l : Fin 4) (y : Bool) :
    satPA2 x l y = detLocalDist (satSignA2 x l) y := by rfl

/-- Bob's $\lambda$-local deterministic conditional distribution for the saturation model. -/
def satPB2 (x : Fin 2) (l : Fin 4) : Bool → ℝ :=
  detLocalDist (satSignB2 x l)

/-- Definitional unfolding of `satPB2`. -/
lemma satPB2_def : satPB2 = fun x l ↦ detLocalDist (satSignB2 x l) := by rfl

/-- Pointwise evaluation of `satPB2`. -/
@[simp]
lemma satPB2_apply (x : Fin 2) (l : Fin 4) (y : Bool) :
    satPB2 x l y = detLocalDist (satSignB2 x l) y := by rfl

/-- Each `satPA2 x l` is a valid probability distribution on `Bool`. -/
theorem isProbDist_satPA2 (x : Fin 2) (l : Fin 4) : IsProbDist (satPA2 x l) := by
  rw [satPA2_def]
  exact isProbDist_detLocalDist (satSignA2 x l)

/-- Each `satPB2 x l` is a valid probability distribution on `Bool`. -/
theorem isProbDist_satPB2 (x : Fin 2) (l : Fin 4) : IsProbDist (satPB2 x l) := by
  rw [satPB2_def]
  exact isProbDist_detLocalDist (satSignB2 x l)

private lemma localExpectation_satPA2 (x : Fin 2) (l : Fin 4) :
    localExpectation satPA2 x l = spinVal (satSignA2 x l) := by
  rw [satPA2_def]; exact localExpectation_detLocalDist satSignA2 x l

private lemma localExpectation_satPB2 (x : Fin 2) (l : Fin 4) :
    localExpectation satPB2 x l = spinVal (satSignB2 x l) := by
  rw [satPB2_def]; exact localExpectation_detLocalDist satSignB2 x l

/-- Local CHSH score at hidden variable `0` equals $+2$. -/
@[simp]
theorem localCHSHScore_sat_zero : localCHSHScore satPA2 satPB2 0 = 2 := by
  simp [localCHSHScore_def]; norm_num

/-- Local CHSH score at hidden variable `1` equals $+2$. -/
@[simp]
theorem localCHSHScore_sat_one : localCHSHScore satPA2 satPB2 1 = 2 := by
  simp [localCHSHScore_def]; norm_num

/-- Local CHSH score at hidden variable `2` equals $+2$. -/
@[simp]
theorem localCHSHScore_sat_two : localCHSHScore satPA2 satPB2 2 = 2 := by
  simp [localCHSHScore_def]; norm_num

/-- Local CHSH score at hidden variable `3` equals $-2$. -/
@[simp]
theorem localCHSHScore_sat_three : localCHSHScore satPA2 satPB2 3 = -2 := by
  simp [localCHSHScore_def]; norm_num

/-- Closed-form $4 \times 4$ conditional probability table $P(y_A, y_B \mid x_A, x_B)$ of the
four-point saturation model. -/
noncomputable def chshSatTable (w : ℝ) (xA xB : Fin 2) (yA yB : Bool) : ℝ :=
  match xA.1, xB.1, yA, yB with
  | 0, 0, false, false => (4 + w) / 12
  | 0, 0, true, false => (4 - 2 * w) / 12
  | 0, 0, true, true => (4 + w) / 12
  | 0, 1, false, true => (4 + w) / 12
  | 0, 1, true, false => (4 + w) / 12
  | 0, 1, true, true => (4 - 2 * w) / 12
  | 1, 0, false, false => (8 - w) / 12
  | 1, 0, true, true => (4 + w) / 12
  | 1, 1, false, false => (4 + w) / 12
  | 1, 1, false, true => (4 - 2 * w) / 12
  | 1, 1, true, true => (4 + w) / 12
  | _, _, _, _ => 0

/-- Definitional unfolding of `chshSatTable`. -/
lemma chshSatTable_def (w : ℝ) (xA xB : Fin 2) (yA yB : Bool) :
    chshSatTable w xA xB yA yB =
      match xA.1, xB.1, yA, yB with
      | 0, 0, false, false => (4 + w) / 12
      | 0, 0, true, false => (4 - 2 * w) / 12
      | 0, 0, true, true => (4 + w) / 12
      | 0, 1, false, true => (4 + w) / 12
      | 0, 1, true, false => (4 + w) / 12
      | 0, 1, true, true => (4 - 2 * w) / 12
      | 1, 0, false, false => (8 - w) / 12
      | 1, 0, true, true => (4 + w) / 12
      | 1, 1, false, false => (4 + w) / 12
      | 1, 1, false, true => (4 - 2 * w) / 12
      | 1, 1, true, true => (4 + w) / 12
      | _, _, _, _ => 0 := by rfl

/-- The observable conditional table induced by `satPA2`, `satPB2`, and `satQuasiWeights w`
equals `chshSatTable w` entry by entry. -/
theorem quasiHVProb_satPA2_satPB2_eq_chshSatTable (w : ℝ) :
    quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w)) = chshSatTable w := by
  funext xA xB yA yB
  rw [quasiHVProb_diagQuasiHV_apply]
  fin_cases xA <;> fin_cases xB <;> cases yA <;> cases yB <;>
    simp [Fin.sum_univ_four, chshSatTable_def] <;> ring

/-- Exact observable-validity characterization: the four-point saturation model yields a valid
conditional probability distribution if and only if $-4 \le w \le 2$. -/
theorem isCondProbDist_chshSatTable_iff (w : ℝ) :
    IsCondProbDist (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w))) ↔
      -4 ≤ w ∧ w ≤ 2 := by
  have hp : IsQuasiprobability (diagQuasiHV (satQuasiWeights w)) :=
    isQuasiprobability_diagQuasiHV_iff.mpr (isQuasiprobability_satQuasiWeights w)
  rw [quasiHVProb_isCondProbDist_iff isProbDist_satPA2 isProbDist_satPB2 hp,
    quasiHVProb_satPA2_satPB2_eq_chshSatTable]
  refine ⟨fun h ↦ ?_, fun ⟨hw4, hw2⟩ xA xB yA yB ↦ ?_⟩
  · have h00 : 0 ≤ 12 * chshSatTable w 0 0 false false :=
      mul_nonneg (by norm_num) (h 0 0 false false)
    have h01 : 0 ≤ 12 * chshSatTable w 0 0 true false :=
      mul_nonneg (by norm_num) (h 0 0 true false)
    simp only [chshSatTable_def, Fin.val_zero] at h00 h01
    ring_nf at h00 h01
    exact ⟨by linarith, by linarith⟩
  · fin_cases xA <;> fin_cases xB <;> cases yA <;> cases yB <;>
      simp only [chshSatTable_def] <;>
      first | exact le_rfl | exact div_nonneg (by linarith) (by norm_num)

/-- For nonnegative `w`, the four-point saturation model induces a valid observable conditional
probability distribution if and only if $w \le 2$. -/
theorem isCondProbDist_chshSatTable_iff_le_two {w : ℝ} (hw : 0 ≤ w) :
    IsCondProbDist (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w))) ↔ w ≤ 2 := by
  rw [isCondProbDist_chshSatTable_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩

/-! ### Exact Witness, Correlations, and Saturation Results -/

/-- Observable correlations of the four-point saturation model. -/
lemma bellCorrelation_satModel (w : ℝ) :
    bellCorrelation (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w))) 0 0 =
        (1 + w) / 3 ∧
      bellCorrelation (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w))) 0 1 =
        -(1 + w) / 3 ∧
      bellCorrelation (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w))) 1 0 = 1 ∧
      bellCorrelation (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w))) 1 1 =
        (1 + w) / 3 := by
  rw [quasiHVProb_satPA2_satPB2_eq_chshSatTable]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [bellCorrelation_eq]
      simp only [chshSatTable_def, Fin.val_zero, Fin.val_one]
      norm_num
      ring

/-- For every nonnegative `w`, the adaptive CHSH negativity witness evaluates to `w` on the
four-point saturation model. -/
theorem chshWitnessStd_satModel {w : ℝ} (hw : 0 ≤ w) :
    chshWitnessStd satPA2 satPB2 (diagQuasiHV (satQuasiWeights w)) = w := by
  have hcorr := bellCorrelation_satModel w
  have hsum_nonneg :
      0 ≤ bellCorrelation (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w))) 1 0 +
        bellCorrelation (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w))) 1 1 := by
    rw [hcorr.2.2.1, hcorr.2.2.2]
    linarith
  rw [chshWitnessStd_def, chshWitness_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr hsum_nonneg)
  rw [chshWitnessBranch_def, sum_mul_abs_sub_diagQuasiHV (fun l ↦
    2 + (-1) * (localExpectation satPA2 1 l.1 * localExpectation satPB2 1 l.2 +
      localExpectation satPA2 1 l.1 * localExpectation satPB2 0 l.2)) (satQuasiWeights w)]
  rw [Fin.sum_univ_four]
  simp_rw [localExpectation_satPA2, localExpectation_satPB2]
  simp only [satSignA2_zero, satSignA2_one_one, satSignA2_two, satSignA2_one_three,
    satSignB2_one, satSignB2_two, satSignB2_zero_three, satSignB2_one_three,
    satSignB2_zero_zero, satSignB2_one_zero, spinVal_true, spinVal_false,
    satQuasiWeights_zero, satQuasiWeights_one, satQuasiWeights_two, satQuasiWeights_three]
  have h012 : |(4 + w) / 12| = (4 + w) / 12 := abs_of_nonneg (by linarith)
  have h3 : |-w / 4| = w / 4 := by rw [neg_div, abs_neg, abs_of_nonneg (by linarith)]
  rw [h012, h3]
  ring

/-- The CHSH score of the four-point saturation model equals $2 + w$ for all `w : ℝ`. -/
theorem chshScore_satModel (w : ℝ) :
    chshScore (bellCorrelation (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w)))) =
      2 + w := by
  rw [chshScore_diagQuasiHV, Fin.sum_univ_four]
  simp
  ring

/-- Exact saturation of the quasiprobabilistic CHSH inequality for every `w ≥ 0`. -/
theorem abs_chshScore_satModel {w : ℝ} (hw : 0 ≤ w) :
    |chshScore (bellCorrelation (quasiHVProb satPA2 satPB2 (diagQuasiHV (satQuasiWeights w))))| =
      2 + chshWitnessStd satPA2 satPB2 (diagQuasiHV (satQuasiWeights w)) := by
  rw [chshScore_satModel, chshWitnessStd_satModel hw, abs_of_nonneg (by linarith)]

/-- For every target negativity $w \in [0, 2]$, there exists a four-point quasiprobabilistic
hidden-variable model inducing a valid conditional probability distribution with witness value `w`
and CHSH score saturating $\lvert S \rvert = 2 + \mathcal{N}(\tilde{P}_\Lambda)$. -/
theorem exists_saturating_chsh_model {w : ℝ} (hw0 : 0 ≤ w) (hw2 : w ≤ 2) :
    ∃ (PA : Fin 2 → Fin 4 → Bool → ℝ) (PB : Fin 2 → Fin 4 → Bool → ℝ)
      (pΛ : Fin 4 × Fin 4 → ℝ),
      (∀ xA lA, IsProbDist (PA xA lA)) ∧
      (∀ xB lB, IsProbDist (PB xB lB)) ∧
      IsQuasiprobability pΛ ∧
      IsCondProbDist (quasiHVProb PA PB pΛ) ∧
      chshWitnessStd PA PB pΛ = w ∧
      |chshScore (bellCorrelation (quasiHVProb PA PB pΛ))| =
        2 + chshWitnessStd PA PB pΛ := by
  refine ⟨satPA2, satPB2, diagQuasiHV (satQuasiWeights w), isProbDist_satPA2, isProbDist_satPB2,
    isQuasiprobability_diagQuasiHV_iff.mpr (isQuasiprobability_satQuasiWeights w),
    (isCondProbDist_chshSatTable_iff_le_two hw0).mpr hw2, chshWitnessStd_satModel hw0,
    abs_chshScore_satModel hw0⟩

/-- Tsirelson-bound saturation: at $w = 2(\sqrt{2} - 1)$, the four-point saturation model yields
a valid conditional probability distribution with witness $2(\sqrt{2} - 1)$ and CHSH score
$2\sqrt{2}$. -/
theorem exists_saturating_chsh_model_tsirelson :
    ∃ (PA : Fin 2 → Fin 4 → Bool → ℝ) (PB : Fin 2 → Fin 4 → Bool → ℝ)
      (pΛ : Fin 4 × Fin 4 → ℝ),
      (∀ xA lA, IsProbDist (PA xA lA)) ∧
      (∀ xB lB, IsProbDist (PB xB lB)) ∧
      IsQuasiprobability pΛ ∧
      IsCondProbDist (quasiHVProb PA PB pΛ) ∧
      chshWitnessStd PA PB pΛ = 2 * (Real.sqrt 2 - 1) ∧
      |chshScore (bellCorrelation (quasiHVProb PA PB pΛ))| = 2 * Real.sqrt 2 := by
  have hts := (two_add_eq_two_sqrt_two_iff 0).2
  obtain ⟨PA, PB, pΛ, hPA, hPB, hpΛ, hvalid, hw, hsat⟩ :=
    exists_saturating_chsh_model (le_of_lt hts.1) hts.2
  refine ⟨PA, PB, pΛ, hPA, hPB, hpΛ, hvalid, hw, ?_⟩
  rw [hsat, hw]
  ring

/-- No-signalling boundary saturation: at $w = 2$, the four-point saturation model yields a
valid conditional probability distribution with witness $2$ and CHSH score $4$. -/
theorem exists_saturating_chsh_model_nosignalling :
    ∃ (PA : Fin 2 → Fin 4 → Bool → ℝ) (PB : Fin 2 → Fin 4 → Bool → ℝ)
      (pΛ : Fin 4 × Fin 4 → ℝ),
      (∀ xA lA, IsProbDist (PA xA lA)) ∧
      (∀ xB lB, IsProbDist (PB xB lB)) ∧
      IsQuasiprobability pΛ ∧
      IsCondProbDist (quasiHVProb PA PB pΛ) ∧
      chshWitnessStd PA PB pΛ = 2 ∧
      |chshScore (bellCorrelation (quasiHVProb PA PB pΛ))| = 4 := by
  obtain ⟨PA, PB, pΛ, hPA, hPB, hpΛ, hvalid, hw, hsat⟩ :=
    exists_saturating_chsh_model (w := 2) (by norm_num) le_rfl
  refine ⟨PA, PB, pΛ, hPA, hPB, hpΛ, hvalid, hw, ?_⟩
  rw [hsat, hw]
  norm_num

end Papers.arxiv_2105_01685
