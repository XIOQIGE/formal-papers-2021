module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mirasierra, Martina Mammarella,
   Fabrizio Dabbene, Teodoro Alamo, "Prediction error quantification through probabilistic
   scaling -- EXTENDED VERSION", arXiv:2105.14187, https://arxiv.org/abs/2105.14187. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Fintype.OrderStatistic
public import Mathlib.Probability.Distributions.Binomial

import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Binomial Cumulative Distribution Function and Generalized Max

This module formalizes the basic notation and Definition 1 (`Generalized Max`) of
Mirasierra, Mammarella, Dabbene, and Alamo (`arXiv:2105.14187`, Section 1):

1. **Binomial cumulative distribution function** (`binomialCdf`):
   $$\mathbf{B}(k; N, \varepsilon) =
   \sum_{i=0}^{k} \binom{N}{i} \varepsilon^i (1 - \varepsilon)^{N-i},$$
   together with its identification with `ProbabilityTheory.binomial`
   (`Bin(N, p).real (Set.Iic k)`), range bounds in `[0, 1]`, monotonicity in `k`, and antitone
   dependence on the failure level $\varepsilon \in [0, 1]$.
2. **Generalized max** (`IsGeneralizedMax` and `generalizedMax`):
   For a finite collection $\{q_i\}_{i \in \iota}$ of $N = |\iota|$ scalars in a linear order and an
   integer $r \in \{1, \dots, N\}$, an $r$-largest value $q_r^+ = \mathrm{max}^{(r)}\{q_i\}$ is an
   element $q_r^+ \in \{q_i\}$ with at most $r - 1$ entries strictly larger than $q_r^+$.
   We define `generalizedMax r q` canonically via the $(N - r)$-th ascending order statistic
   `Fintype.orderStatistic`, prove that it satisfies `IsGeneralizedMax r q`, show it is the least
   element with at most $r - 1$ strictly larger entries (handling ties cleanly), identify the
   extreme cases $r = 1$ (maximum) and $r = N$ (minimum), and establish equivariance under positive
   scaling and Borel measurability.

## Main declarations

- `Papers.arxiv_2105_14187.binomialCdf`, `Papers.arxiv_2105_14187.binomialCdf_eq_binomial_real`,
  `Papers.arxiv_2105_14187.binomialCdf_anti_prob`: binomial CDF and stochastic monotonicity.
- `Papers.arxiv_2105_14187.IsGeneralizedMax`, `Papers.arxiv_2105_14187.generalizedMax`,
  `Papers.arxiv_2105_14187.isGeneralizedMax_generalizedMax`,
  `Papers.arxiv_2105_14187.generalizedMax_le_of_isGeneralizedMax`: Definition 1
  (`Generalized Max`) and canonical realization.
- `Papers.arxiv_2105_14187.generalizedMax_one_eq_sup'`,
  `Papers.arxiv_2105_14187.generalizedMax_card_eq_inf'`,
  `Papers.arxiv_2105_14187.generalizedMax_const_mul_of_pos`,
  `Papers.arxiv_2105_14187.measurable_generalizedMax`: boundary cases, positive-scaling
  equivariance, and measurability.

## Source correspondence

- `main.tex` (`arXiv:2105.14187`, Section 1, *Notation*):
  - Binomial CDF $\mathbf{B}(k; N, \varepsilon)$: `binomialCdf`.
  - Definition 1 (`Definition[Generalized Max]`): `IsGeneralizedMax`, `generalizedMax`,
    `isGeneralizedMax_generalizedMax`, `generalizedMax_le_of_isGeneralizedMax`,
    `generalizedMax_one_eq_sup'`, `generalizedMax_card_eq_inf'`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2105_14187

/-! ### Binomial cumulative distribution function -/

section BinomialCdf

/-- The binomial cumulative distribution function
$\mathbf{B}(k; N, \varepsilon) = \sum_{i=0}^{k} \binom{N}{i} \varepsilon^i (1 - \varepsilon)^{N-i}$.
-/
def binomialCdf (k N : ℕ) (ε : ℝ) : ℝ :=
  ∑ i ∈ Finset.Iic k, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)

/-- Definitional unfolding of `binomialCdf`. -/
lemma binomialCdf_def (k N : ℕ) (ε : ℝ) :
    binomialCdf k N ε = ∑ i ∈ Finset.Iic k, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) :=
  rfl

/-- At `k = 0`, `binomialCdf 0 N ε` reduces to `(1 - ε) ^ N`. -/
@[simp]
lemma binomialCdf_zero (N : ℕ) (ε : ℝ) :
    binomialCdf 0 N ε = (1 - ε) ^ N := by
  rw [binomialCdf_def, show Finset.Iic (0 : ℕ) = {0} from rfl]
  simp

/-- For `p : unitInterval`, `binomialCdf k N p` equals the real measure of `Set.Iic k` under
`ProbabilityTheory.binomial N p`. -/
theorem binomialCdf_eq_binomial_real (k N : ℕ) (p : unitInterval) :
    binomialCdf k N (p : ℝ) = Bin(N, p).real (Set.Iic k) := by
  rw [binomialCdf_def, ← Finset.coe_Iic k,
    ← MeasureTheory.sum_measureReal_singleton (Finset.Iic k) (μ := Bin(N, p))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (binomial_real_singleton N i p).symm

/-- For `ε ∈ [0, 1]`, `binomialCdf k N ε` is nonnegative. -/
theorem binomialCdf_nonneg (k N : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ binomialCdf k N ε := by
  let p : unitInterval := ⟨ε, hε0, hε1⟩
  rw [show ε = (p : ℝ) from rfl, binomialCdf_eq_binomial_real]
  exact measureReal_nonneg

/-- For `ε ∈ [0, 1]`, `binomialCdf k N ε` is at most `1`. -/
theorem binomialCdf_le_one (k N : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binomialCdf k N ε ≤ 1 := by
  let p : unitInterval := ⟨ε, hε0, hε1⟩
  rw [show ε = (p : ℝ) from rfl, binomialCdf_eq_binomial_real]
  exact measureReal_le_one

/-- `binomialCdf k N ε` is monotone in the cutoff `k` for `ε ∈ [0, 1]`. -/
theorem binomialCdf_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (N : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binomialCdf k₁ N ε ≤ binomialCdf k₂ N ε := by
  let p : unitInterval := ⟨ε, hε0, hε1⟩
  rw [show ε = (p : ℝ) from rfl, binomialCdf_eq_binomial_real, binomialCdf_eq_binomial_real]
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hk)

/-- `binomialCdf k N ε` is antitone in the success probability `ε ∈ [0, 1]`: larger `ε` yields a
smaller lower-tail probability. -/
theorem binomialCdf_anti_prob (k N : ℕ) {ε₁ ε₂ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁₂ : ε₁ ≤ ε₂)
    (hε₂1 : ε₂ ≤ 1) :
    binomialCdf k N ε₂ ≤ binomialCdf k N ε₁ := by
  let p₁ : unitInterval := ⟨ε₁, hε₁0, hε₁₂.trans hε₂1⟩
  let p₂ : unitInterval := ⟨ε₂, hε₁0.trans hε₁₂, hε₂1⟩
  have hp : p₁ ≤ p₂ := hε₁₂
  have hcdf := TauCeti.Probability.cdf_map_cast_binomial_le_of_le_prob N hp (k : ℝ)
  have heq (p : unitInterval) : cdf Bin(ℝ, N, p) (k : ℝ) = binomialCdf k N (p : ℝ) := by
    rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic,
      binomialCdf_eq_binomial_real]
    congr 1
    ext x
    simp
  rw [heq p₂, heq p₁] at hcdf
  exact hcdf

end BinomialCdf

/-! ### Generalized max (`Definition[Generalized Max]`) -/

section GeneralizedMax

/-- **Definition 1 (`Generalized Max`)**: given a finite collection `q : ι → α` of scalars in a
linear order and `r : ℕ`, `v : α` is an `r`-largest value of `q` if `v` appears in `q` and at most
`r - 1` entries of `q` are strictly larger than `v`. -/
def IsGeneralizedMax {ι α : Type*} [Fintype ι] [LinearOrder α] (r : ℕ) (q : ι → α) (v : α) : Prop :=
  (∃ i : ι, q i = v) ∧ (Finset.univ.filter fun i : ι ↦ v < q i).card ≤ r - 1

/-- Definitional unfolding of `IsGeneralizedMax`. -/
lemma isGeneralizedMax_def {ι α : Type*} [Fintype ι] [LinearOrder α] (r : ℕ) (q : ι → α) (v : α) :
    IsGeneralizedMax r q v =
      ((∃ i : ι, q i = v) ∧ (Finset.univ.filter fun i : ι ↦ v < q i).card ≤ r - 1) :=
  rfl

/-- Logical equivalence characterizing `IsGeneralizedMax`. -/
@[simp, grind =]
lemma isGeneralizedMax_iff {ι α : Type*} [Fintype ι] [LinearOrder α] {r : ℕ} {q : ι → α} {v : α} :
    IsGeneralizedMax r q v ↔
      (∃ i : ι, q i = v) ∧ (Finset.univ.filter fun i : ι ↦ v < q i).card ≤ r - 1 :=
  Iff.rfl

/-- Canonical `r`-largest value $\mathrm{max}^{(r)}\{q_i\}_{i \in \iota}$ for `1 ≤ r ≤ |ι|`,
realized as the `(|ι| - r)`-th ascending order statistic `Fintype.orderStatistic`, and guarded to
`0` outside `1 ≤ r ≤ |ι|`. -/
noncomputable def generalizedMax {ι α : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    (r : ℕ) (q : ι → α) : α :=
  if h : 1 ≤ r ∧ r ≤ Fintype.card ι then
    Fintype.orderStatistic ⟨Fintype.card ι - r, by omega⟩ q
  else
    0

/-- Definitional unfolding of `generalizedMax`. -/
lemma generalizedMax_def {ι α : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    (r : ℕ) (q : ι → α) :
    generalizedMax r q =
      if h : 1 ≤ r ∧ r ≤ Fintype.card ι then
        Fintype.orderStatistic ⟨Fintype.card ι - r, by omega⟩ q
      else
        0 :=
  rfl

/-- For `1 ≤ r ≤ |ι|`, `generalizedMax r q` equals `Fintype.orderStatistic ⟨|ι| - r, _⟩ q`. -/
theorem generalizedMax_of_mem {ι α : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ Fintype.card ι) (q : ι → α) :
    generalizedMax r q = Fintype.orderStatistic ⟨Fintype.card ι - r, by omega⟩ q := by
  rw [generalizedMax_def, dite_eq_left ⟨hr1, hrN⟩]

/-- Outside `1 ≤ r ≤ |ι|`, `generalizedMax r q` defaults to `0`. -/
theorem generalizedMax_of_not_mem {ι α : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    {r : ℕ} (hr : ¬ (1 ≤ r ∧ r ≤ Fintype.card ι)) (q : ι → α) :
    generalizedMax r q = 0 := by
  rw [generalizedMax_def, dite_eq_right hr]

/-- On `Fin N` with `1 ≤ r ≤ N`, `generalizedMax r q` equals
`TauCeti.orderStatistic ⟨N - r, _⟩ q`. -/
theorem generalizedMax_fin_of_mem {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    {α : Type*} [LinearOrder α] [Zero α] (q : Fin N → α) :
    generalizedMax r q = TauCeti.orderStatistic ⟨N - r, by omega⟩ q := by
  have hrCard : r ≤ Fintype.card (Fin N) := by simpa using hrN
  rw [generalizedMax_of_mem hr1 hrCard]
  have hcast :
      (⟨Fintype.card (Fin N) - r, by omega⟩ : Fin (Fintype.card (Fin N))) =
        (⟨N - r, by omega⟩ : Fin N).cast (Fintype.card_fin N).symm := by
    ext
    simp
  rw [hcast, Fintype.orderStatistic_fin]

/-- Counting characterization of `generalizedMax r q ≤ t` for `1 ≤ r ≤ |ι|`: at most `r - 1`
entries of `q` strictly exceed `t`. -/
theorem generalizedMax_le_iff {ι α : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ Fintype.card ι) (q : ι → α) (t : α) :
    generalizedMax r q ≤ t ↔ (Finset.univ.filter fun i : ι ↦ t < q i).card ≤ r - 1 := by
  rw [generalizedMax_of_mem hr1 hrN, Fintype.orderStatistic_le_iff]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i : ι ↦ q i ≤ t)
  simp only [Finset.card_univ, not_le] at hpart ⊢
  omega

/-- Strict counting characterization of `t < generalizedMax r q` for `1 ≤ r ≤ |ι|`: at least `r`
entries of `q` strictly exceed `t`. -/
theorem lt_generalizedMax_iff {ι α : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ Fintype.card ι) (q : ι → α) (t : α) :
    t < generalizedMax r q ↔ r ≤ (Finset.univ.filter fun i : ι ↦ t < q i).card := by
  rw [← not_le, generalizedMax_le_iff hr1 hrN, not_le]
  omega

/-- Any threshold `v` with at most `r - 1` entries strictly above it satisfies
`generalizedMax r q ≤ v`. -/
theorem generalizedMax_le_of_card_lt_le {ι α : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ Fintype.card ι) {q : ι → α} {v : α}
    (hv : (Finset.univ.filter fun i : ι ↦ v < q i).card ≤ r - 1) :
    generalizedMax r q ≤ v :=
  (generalizedMax_le_iff hr1 hrN q v).mpr hv

/-- In particular, `generalizedMax r q` is the smallest `r`-largest value of `q` in the sense of
Definition 1 (`IsGeneralizedMax r q v → generalizedMax r q ≤ v`). -/
theorem generalizedMax_le_of_isGeneralizedMax {ι α : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ Fintype.card ι) {q : ι → α} {v : α}
    (hv : IsGeneralizedMax r q v) :
    generalizedMax r q ≤ v :=
  generalizedMax_le_of_card_lt_le hr1 hrN hv.2

/-- **Canonical realization of Definition 1**: for every `1 ≤ r ≤ |ι|`, `generalizedMax r q` is an
`r`-largest value of `q`. -/
theorem isGeneralizedMax_generalizedMax {ι α : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ Fintype.card ι) (q : ι → α) :
    IsGeneralizedMax r q (generalizedMax r q) := by
  refine ⟨?_, (generalizedMax_le_iff hr1 hrN q (generalizedMax r q)).mp le_rfl⟩
  rw [generalizedMax_of_mem hr1 hrN]
  exact Fintype.exists_eq_orderStatistic _ q

/-- For `r = 1` on a nonempty finite index type, `generalizedMax 1 q` is the maximum of `q`. -/
theorem generalizedMax_one_eq_sup' {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α] [Zero α]
    (q : ι → α) :
    generalizedMax 1 q = Finset.univ.sup' Finset.univ_nonempty q := by
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [generalizedMax_of_mem le_rfl hpos]
  exact Fintype.orderStatistic_last q

/-- For `r = |ι|` on a nonempty finite index type, `generalizedMax (Fintype.card ι) q` is the
minimum of `q`. -/
theorem generalizedMax_card_eq_inf' {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α] [Zero α]
    (q : ι → α) :
    generalizedMax (Fintype.card ι) q = Finset.univ.inf' Finset.univ_nonempty q := by
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [generalizedMax_of_mem hpos le_rfl]
  have hzero :
      (⟨Fintype.card ι - Fintype.card ι, by omega⟩ : Fin (Fintype.card ι)) = 0 := by
    ext
    simp
  rw [hzero, Fintype.orderStatistic_zero]

/-- Applying a map that is monotone on the entries of `q` and fixes `0` commutes with
`generalizedMax`. -/
theorem generalizedMax_comp_of_monotoneOn {ι α β : Type*} [Fintype ι] [LinearOrder α] [Zero α]
    [LinearOrder β] [Zero β] {s : Set α} {q : ι → α} {f : α → β}
    (hf : MonotoneOn f s) (hq : ∀ i, q i ∈ s) (hf0 : f 0 = 0) (r : ℕ) :
    generalizedMax r (f ∘ q) = f (generalizedMax r q) := by
  by_cases hr : 1 ≤ r ∧ r ≤ Fintype.card ι
  · rw [generalizedMax_of_mem hr.1 hr.2, generalizedMax_of_mem hr.1 hr.2]
    exact Fintype.orderStatistic_comp_of_monotoneOn hf hq _
  · rw [generalizedMax_of_not_mem hr, generalizedMax_of_not_mem hr, hf0]

/-- Positive scalar multiplication commutes with `generalizedMax` on `ℝ` (used in Remark 3 for
scale invariance under $\hat{\sigma}_\xi(x) = \xi \hat{\sigma}(x)$). -/
theorem generalizedMax_const_mul_of_pos {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (r : ℕ) (q : ι → ℝ) :
    generalizedMax r (fun i ↦ c * q i) = c * generalizedMax r q :=
  generalizedMax_comp_of_monotoneOn (s := Set.univ)
    (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc.le)
    (fun _ ↦ Set.mem_univ _) (mul_zero c) r

/-- For every `N` and `r`, `fun q : Fin N → ℝ ↦ generalizedMax r q` is Borel measurable. -/
@[fun_prop]
theorem measurable_generalizedMax (N r : ℕ) :
    Measurable (fun q : Fin N → ℝ ↦ generalizedMax r q) := by
  by_cases hr : 1 ≤ r ∧ r ≤ N
  · have heq : (fun q : Fin N → ℝ ↦ generalizedMax r q) =
        fun q : Fin N → ℝ ↦ TauCeti.orderStatistic ⟨N - r, by omega⟩ q := by
      ext q
      exact generalizedMax_fin_of_mem hr.1 hr.2 q
    rw [heq]
    exact TauCeti.measurable_orderStatistic _
  · have heq : (fun q : Fin N → ℝ ↦ generalizedMax r q) = fun _ ↦ (0 : ℝ) := by
      ext q
      have hrCard : ¬ (1 ≤ r ∧ r ≤ Fintype.card (Fin N)) := by simpa using hr
      exact generalizedMax_of_not_mem hrCard q
    rw [heq]
    exact measurable_const

end GeneralizedMax

end Papers.arxiv_2105_14187
