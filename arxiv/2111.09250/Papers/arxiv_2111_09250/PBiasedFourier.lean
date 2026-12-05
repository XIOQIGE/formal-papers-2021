module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Probability.Product
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős–Rényi Random Graphs, $p$-Biased Fourier Analysis, Conditioning, and Quasi-Indicators

Section 2.2 (`technical-preliminaries.tex`), Sections 6.4–6.5 (`psdness.tex`), and Appendix A
(`appendix-norm-bounds.tex`) of `arXiv:2111.09250`:

- `NonDiagEdge`, `edgeBoolEquiv`, `erdosRenyiPMF`: canonical `PMF (SimpleGraph (Fin n))` for
  $G(n, p)$ built from `Cslib.Probability.PMF.pi` and `PMF.bernoulli`, bridged to
  `Cslib.BitString.bernoulliAverage`.
- `pBiasedChar`, `pBiasedCharSet`, `pBiasedCharMultiset`, `indSetIndicator`, and orthonormality.
- `sum_powerset_pBiasedCharSet` (`lem:independent-set-indicator`),
  `abs_expect_pBiasedChar_pow_le` and `abs_expect_pBiasedChar_pow_missing_le`
  (`prop:powerexpectedvalue`), and `pBiasedChar_pow_eq`.
- `edge_indicator_mul_pBiasedChar`, `conditioning_factorization` (`cor:conditioning-factorization`),
  `conditioning_recursive` (`cor:conditioning-recursive`), `conditioning_recursive_coeff_bound`
  (`cor:conditioning-edge-bound`), and `obs_conditioning_unsigned_counterexample`.
- `quasiIndicator`, `quasiIndicator_weights_nonneg_and_sum_le_one`, and
  `sum_nonempty_pBiasedCharSet_eq_quasiIndicator` (`lem:quasi-indicators`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset Real
open scoped BigOperators NNReal

/-- Non-diagonal unordered pairs of vertices in `Fin n` (potential edges of a simple graph). -/
abbrev NonDiagEdge (n : ℕ) := { e : Sym2 (Fin n) // ¬ e.IsDiag }

/-- Canonical bijection between Boolean edge assignments on `NonDiagEdge n` and simple graphs on
`Fin n`. -/
noncomputable def edgeBoolEquiv (n : ℕ) : (NonDiagEdge n → Bool) ≃ SimpleGraph (Fin n) where
  toFun ω :=
    { Adj := fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
      symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  invFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  left_inv ω := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      cases hval : ω ⟨s(u, v), he⟩ <;> simp [huv, hval]
  right_inv G := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.irrefl]
    · simp [huv]

/-- Adjacency characterization for `edgeBoolEquiv`. -/
@[simp]
theorem edgeBoolEquiv_adj (n : ℕ) (ω : NonDiagEdge n → Bool) (u v : Fin n) :
    (edgeBoolEquiv n ω).Adj u v ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true :=
  Iff.rfl

/-- Edge-membership characterization for `edgeBoolEquiv`. -/
@[simp]
theorem edgeBoolEquiv_mem_edgeSet (n : ℕ) (ω : NonDiagEdge n → Bool) (e : NonDiagEdge n) :
    e.1 ∈ (edgeBoolEquiv n ω).edgeSet ↔ ω e = true := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => simp [Sym2.mk_isDiag_iff.not.mp he]

/-- Non-deprecated Bernoulli `PMF Bool` with parameter `p ∈ [0, 1]`. -/
noncomputable def boolBernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (p : ENNReal) else 1 - (p : ENNReal)) (by
    rw [Fintype.sum_bool]
    simp [add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr hp)])

/-- Value of `(boolBernoulliPMF p hp false).toReal`. -/
@[simp]
theorem boolBernoulliPMF_false_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (boolBernoulliPMF p hp false).toReal = 1 - (p : ℝ) := by
  simp [boolBernoulliPMF, PMF.ofFintype_apply,
    ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr hp) ENNReal.one_ne_top]

/-- Value of `(boolBernoulliPMF p hp true).toReal`. -/
@[simp]
theorem boolBernoulliPMF_true_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (boolBernoulliPMF p hp true).toReal = (p : ℝ) := by
  simp [boolBernoulliPMF, PMF.ofFintype_apply]

/-- The Erdős–Rényi random graph distribution `G(n, p)` as a `PMF (SimpleGraph (Fin n))`
(`introduction.tex:74`, `technical-preliminaries.tex:41`). -/
noncomputable def erdosRenyiPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF (SimpleGraph (Fin n)) :=
  (Cslib.Probability.PMF.pi (fun _ : NonDiagEdge n ↦ boolBernoulliPMF p hp)).map (edgeBoolEquiv n)

/-- Probability mass of a single graph under `erdosRenyiPMF` matches `bernoulliWeight`. -/
theorem erdosRenyiPMF_apply_toReal (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (ω : NonDiagEdge n → Bool) :
    (erdosRenyiPMF n p hp (edgeBoolEquiv n ω)).toReal =
      Cslib.BitString.bernoulliWeight (p : ℝ) ω := by
  classical
  have hinj := (edgeBoolEquiv n).injective
  rw [erdosRenyiPMF, PMF.map_apply, tsum_eq_single ω (fun ω' hne ↦ by
    rw [ite_eq_right (fun h ↦ hne (hinj h.symm))]), ite_eq_left rfl,
    Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  unfold Cslib.BitString.bernoulliWeight
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases h : ω e
  · simp [boolBernoulliPMF, PMF.ofFintype_apply,
      ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr hp) ENNReal.one_ne_top]
  · simp [boolBernoulliPMF, PMF.ofFintype_apply]

/-- Expectation of any real-valued graph function under `erdosRenyiPMF` equals
`Cslib.BitString.bernoulliAverage`. -/
theorem erdosRenyiPMF_expect_eq_bernoulliAverage (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∑ G : SimpleGraph (Fin n), (erdosRenyiPMF n p hp G).toReal * f G =
      Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω ↦ f (edgeBoolEquiv n ω)) := by
  classical
  rw [← (edgeBoolEquiv n).sum_comp]
  unfold Cslib.BitString.bernoulliAverage
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [erdosRenyiPMF_apply_toReal]

/-- Event probability under `erdosRenyiPMF` equals `bernoulliAverage` of the event indicator. -/
theorem erdosRenyiPMF_event_prob_eq_bernoulliAverage (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (P : SimpleGraph (Fin n) → Prop) :
    ((erdosRenyiPMF n p hp).toOuterMeasure {G | P G}).toReal =
      Cslib.BitString.bernoulliAverage (p : ℝ)
        (fun ω ↦ @ite ℝ (P (edgeBoolEquiv n ω)) (Classical.propDecidable _) 1 0) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun G _ ↦ by
      by_cases hG : G ∈ {G | P G}
      · simp [Set.indicator_of_mem hG, PMF.apply_ne_top]
      · simp [Set.indicator_of_notMem hG])]
  have hrew : ∑ G : SimpleGraph (Fin n),
      (({G | P G}).indicator (erdosRenyiPMF n p hp) G).toReal =
      ∑ G : SimpleGraph (Fin n), (erdosRenyiPMF n p hp G).toReal * (if P G then 1 else 0) := by
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    by_cases hG : P G
    · simp [Set.indicator, hG]
    · simp [Set.indicator, hG]
  rw [hrew, erdosRenyiPMF_expect_eq_bernoulliAverage]

/-- The $p$-biased Fourier character on a single Boolean edge (`technical-preliminaries.tex:47-52`):
`χ(false) = √(p / (1 - p))`, `χ(true) = -√((1 - p) / p)`. -/
noncomputable def pBiasedChar (p : ℝ) (b : Bool) : ℝ :=
  if b then -Real.sqrt ((1 - p) / p) else Real.sqrt (p / (1 - p))

/-- Value of `pBiasedChar p false`. -/
@[simp]
theorem pBiasedChar_false (p : ℝ) : pBiasedChar p false = Real.sqrt (p / (1 - p)) := by
  simp [pBiasedChar]

/-- Value of `pBiasedChar p true`. -/
@[simp]
theorem pBiasedChar_true (p : ℝ) : pBiasedChar p true = -Real.sqrt ((1 - p) / p) := by
  simp [pBiasedChar]

/-- Product of $p$-biased Fourier characters over a finite set of coordinates
(`technical-preliminaries.tex:51`). -/
noncomputable def pBiasedCharSet {ι : Type*} (p : ℝ) (H : Finset ι) (ω : ι → Bool) : ℝ :=
  ∏ e ∈ H, pBiasedChar p (ω e)

/-- Unfolding lemma for `pBiasedCharSet`. -/
theorem pBiasedCharSet_eq_prod {ι : Type*} (p : ℝ) (H : Finset ι) (ω : ι → Bool) :
    pBiasedCharSet p H ω = ∏ e ∈ H, pBiasedChar p (ω e) := by
  simp [pBiasedCharSet]

/-- Product of $p$-biased Fourier characters over a multiset of coordinates
(`technical-preliminaries.tex:51`). -/
noncomputable def pBiasedCharMultiset {ι : Type*} (p : ℝ) (H : Multiset ι) (ω : ι → Bool) : ℝ :=
  (H.map fun e ↦ pBiasedChar p (ω e)).prod

/-- `pBiasedCharMultiset` on the empty multiset equals `1`. -/
@[simp]
theorem pBiasedCharMultiset_zero {ι : Type*} (p : ℝ) (ω : ι → Bool) :
    pBiasedCharMultiset p 0 ω = 1 := by
  simp [pBiasedCharMultiset]

/-- `pBiasedCharMultiset` on `a ::ₘ s`. -/
@[simp]
theorem pBiasedCharMultiset_cons {ι : Type*} (p : ℝ) (a : ι) (s : Multiset ι) (ω : ι → Bool) :
    pBiasedCharMultiset p (a ::ₘ s) ω = pBiasedChar p (ω a) * pBiasedCharMultiset p s ω := by
  simp [pBiasedCharMultiset]

/-- `pBiasedCharMultiset` is multiplicative under multiset addition. -/
@[simp]
theorem pBiasedCharMultiset_add {ι : Type*} (p : ℝ) (s t : Multiset ι) (ω : ι → Bool) :
    pBiasedCharMultiset p (s + t) ω =
      pBiasedCharMultiset p s ω * pBiasedCharMultiset p t ω := by
  simp [pBiasedCharMultiset]

/-- Missing-edge indicator `1_{\overline{H}}(ω) = ∏_{e ∈ H} (1 - ω_e)`
(`technical-preliminaries.tex:55-58`). -/
def indSetIndicator {ι : Type*} (H : Finset ι) (ω : ι → Bool) : ℝ :=
  ∏ e ∈ H, if ω e then 0 else 1

/-- Unfolding lemma for `indSetIndicator`. -/
theorem indSetIndicator_eq_prod {ι : Type*} (H : Finset ι) (ω : ι → Bool) :
    indSetIndicator H ω = ∏ e ∈ H, if ω e then 0 else 1 := by
  simp [indSetIndicator]

/-- `indSetIndicator H ω` equals `1` if all edges in `H` are absent (`false`), and `0` otherwise. -/
theorem indSetIndicator_eq_ite {ι : Type*} (H : Finset ι) (ω : ι → Bool) :
    indSetIndicator H ω = if ∀ e ∈ H, ω e = false then 1 else 0 := by
  classical
  unfold indSetIndicator
  split_ifs with h
  · exact Finset.prod_eq_one fun e he ↦ by simp [h e he]
  · push Not at h
    obtain ⟨e, he, hne⟩ := h
    have ht : ω e = true := Bool.eq_true_of_not_eq_false hne
    exact Finset.prod_eq_zero he (by simp [ht])

/-- `indSetIndicator H ω` is nonnegative. -/
theorem indSetIndicator_nonneg {ι : Type*} (H : Finset ι) (ω : ι → Bool) :
    0 ≤ indSetIndicator H ω := by
  rw [indSetIndicator_eq_ite]; split_ifs <;> norm_num

/-- `indSetIndicator H ω ≤ 1`. -/
theorem indSetIndicator_le_one {ι : Type*} (H : Finset ι) (ω : ι → Bool) :
    indSetIndicator H ω ≤ 1 := by
  rw [indSetIndicator_eq_ite]; split_ifs <;> norm_num

/-- Single-bit expectation of `pBiasedChar p`: `E[χ] = 0` for `0 < p < 1`. -/
theorem pBiasedChar_expect_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * pBiasedChar p false + p * pBiasedChar p true = 0 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  simp only [pBiasedChar_false, pBiasedChar_true, mul_neg]
  rw [Real.sqrt_div hp0.le, Real.sqrt_div h1p.le]
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  field_simp
  rw [Real.sq_sqrt h1p.le, Real.sq_sqrt hp0.le]
  ring

/-- Single-bit second moment of `pBiasedChar p`: `E[χ^2] = 1` for `0 < p < 1`. -/
theorem pBiasedChar_sq_expect_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * (pBiasedChar p false) ^ 2 + p * (pBiasedChar p true) ^ 2 = 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  simp only [pBiasedChar_false, pBiasedChar_true, neg_sq]
  rw [Real.sq_sqrt (div_nonneg hp0.le h1p.le), Real.sq_sqrt (div_nonneg h1p.le hp0.le)]
  field_simp [hp0.ne', h1p.ne']
  ring

/-- Orthonormality of $p$-biased Fourier characters under `bernoulliAverage`. -/
theorem bernoulliAverage_pBiasedCharSet_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset ι) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦ pBiasedCharSet p S ω * pBiasedCharSet p T ω) =
      if S = T then 1 else 0 := by
  have hprod : ∀ ω : ι → Bool,
      pBiasedCharSet p S ω * pBiasedCharSet p T ω =
        ∏ i : ι, (if i ∈ S then pBiasedChar p (ω i) else 1) *
          (if i ∈ T then pBiasedChar p (ω i) else 1) := fun ω ↦ by
    simp only [pBiasedCharSet, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hprod]
  rw [Cslib.BitString.bernoulliAverage_prod
    (g := fun i b ↦ (if i ∈ S then pBiasedChar p b else 1) *
      (if i ∈ T then pBiasedChar p b else 1))]
  split_ifs with hST
  · subst hST
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, ← sq]
      exact pBiasedChar_sq_expect_one hp0 hp1
    · simp [hi]
  · have hdiff : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      exact ⟨(hall i).1, fun hi ↦ by_contra fun hni ↦ (hall i).2 hni hi⟩
    obtain ⟨i, hi⟩ := hdiff
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hi with ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩
    · simp only [hiS, hiT, ↓reduceIte, mul_one]
      exact pBiasedChar_expect_zero hp0 hp1
    · simp only [hiS, hiT, ↓reduceIte, one_mul]
      exact pBiasedChar_expect_zero hp0 hp1

/-- Mean of a $p$-biased Fourier character `χ_S` is `1` if `S = ∅` and `0` otherwise. -/
theorem bernoulliAverage_pBiasedCharSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : Finset ι) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦ pBiasedCharSet p S ω) =
      if S = ∅ then 1 else 0 := by
  simpa [pBiasedCharSet] using bernoulliAverage_pBiasedCharSet_mul hp0 hp1 S ∅

/-- **Proposition (`lem:independent-set-indicator`, `technical-preliminaries.tex:64-69`)**,
single-edge identity: `1 + √(p/(1-p)) χ(b) = (1/(1-p)) · (1 - b)`. -/
theorem one_add_sqrt_mul_pBiasedChar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    1 + Real.sqrt (p / (1 - p)) * pBiasedChar p b = (1 / (1 - p)) * (if b then 0 else 1) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  cases b
  · simp only [pBiasedChar_false, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [← sq, Real.sq_sqrt (div_nonneg hp0.le h1p.le)]
    field_simp [h1p.ne']
    ring
  · simp only [pBiasedChar_true, ↓reduceIte, mul_zero, mul_neg]
    rw [← Real.sqrt_mul (div_nonneg hp0.le h1p.le)]
    have hmul : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp [hp0.ne', h1p.ne']
    rw [hmul, Real.sqrt_one, add_neg_cancel]

/-- **Proposition (`lem:independent-set-indicator`, `technical-preliminaries.tex:64-69`)**,
subset-sum form: `∑_{T ⊆ H} (√(p/(1-p)))^|T| χ_T(ω) = (1/(1-p))^|H| · 1_{\overline{H}}(ω)`. -/
theorem sum_powerset_pBiasedCharSet {ι : Type*}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : Finset ι) (ω : ι → Bool) :
    ∑ T ∈ H.powerset, (Real.sqrt (p / (1 - p))) ^ T.card * pBiasedCharSet p T ω =
      (1 / (1 - p)) ^ H.card * indSetIndicator H ω := by
  classical
  have hlhs : ∑ T ∈ H.powerset, (Real.sqrt (p / (1 - p))) ^ T.card * pBiasedCharSet p T ω =
      ∏ e ∈ H, (1 + Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    rfl
  rw [hlhs, indSetIndicator, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ one_add_sqrt_mul_pBiasedChar hp0 hp1 (ω e)

/-- **Proposition (`prop:powerexpectedvalue`, `appendix-norm-bounds.tex:3-18`)**, Part 1:
for `0 < p ≤ 1/2` and `k ≥ 1`, `|E[χ^k]| ≤ (√((1 - p) / p))^(k - 2)`. -/
theorem abs_expect_pBiasedChar_pow_le {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    |(1 - p) * (pBiasedChar p false) ^ k + p * (pBiasedChar p true) ^ k| ≤
      (Real.sqrt ((1 - p) / p)) ^ ((k : ℤ) - 2) := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · simp only [pow_one, pBiasedChar_expect_zero hp0 hp1, abs_zero]
    positivity
  · have hge2 : 2 ≤ k := hk2
    set m : ℕ := k - 2
    have hkm : k = m + 2 := (Nat.sub_add_cancel hge2).symm
    have hz : ((k : ℤ) - 2) = (m : ℤ) := by omega
    rw [hz, zpow_natCast, hkm]
    have hterm1 : (1 - p) * (pBiasedChar p false) ^ (m + 2) =
        p * (Real.sqrt (p / (1 - p))) ^ m := by
      rw [pow_add, pBiasedChar_false, Real.sq_sqrt (div_nonneg hp0.le h1p.le)]
      field_simp [h1p.ne']
    have hterm2 : p * (pBiasedChar p true) ^ (m + 2) =
        (-1 : ℝ) ^ m * (1 - p) * (Real.sqrt ((1 - p) / p)) ^ m := by
      rw [pBiasedChar_true, neg_pow, pow_add (-1 : ℝ) m 2,
        pow_add (Real.sqrt ((1 - p) / p)) m 2, Real.sq_sqrt (div_nonneg h1p.le hp0.le),
        neg_one_sq, mul_one]
      field_simp [hp0.ne']
    rw [hterm1, hterm2]
    have hratio : Real.sqrt (p / (1 - p)) ≤ Real.sqrt ((1 - p) / p) := by
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ h1p hp0]
      nlinarith
    have hpow : (Real.sqrt (p / (1 - p))) ^ m ≤ (Real.sqrt ((1 - p) / p)) ^ m :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hratio m
    calc |p * (Real.sqrt (p / (1 - p))) ^ m +
            (-1 : ℝ) ^ m * (1 - p) * (Real.sqrt ((1 - p) / p)) ^ m|
        ≤ |p * (Real.sqrt (p / (1 - p))) ^ m| +
            |(-1 : ℝ) ^ m * (1 - p) * (Real.sqrt ((1 - p) / p)) ^ m| := abs_add_le _ _
      _ = p * (Real.sqrt (p / (1 - p))) ^ m + (1 - p) * (Real.sqrt ((1 - p) / p)) ^ m := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, abs_of_nonneg h1p.le, abs_of_nonneg (by positivity)]
      _ ≤ p * (Real.sqrt ((1 - p) / p)) ^ m + (1 - p) * (Real.sqrt ((1 - p) / p)) ^ m := by
          gcongr
      _ = (Real.sqrt ((1 - p) / p)) ^ m := by ring

/-- **Proposition (`prop:powerexpectedvalue`, `appendix-norm-bounds.tex:3-18`)**, Part 2:
for `0 < p ≤ 1/2` and `k ≥ 1`, `|E[χ^k · 1_{¬e}]| ≤ (√((1 - p) / p))^(k - 2)`. -/
theorem abs_expect_pBiasedChar_pow_missing_le {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    |(1 - p) * (pBiasedChar p false) ^ k| ≤ (Real.sqrt ((1 - p) / p)) ^ ((k : ℤ) - 2) := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [abs_of_nonneg (mul_nonneg h1p.le (by rw [pBiasedChar_false]; positivity))]
  have hinv : Real.sqrt (p / (1 - p)) = (Real.sqrt ((1 - p) / p))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [pBiasedChar_false, hinv, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hle1 : (Real.sqrt ((1 - p) / p)) ^ (-(k : ℤ)) ≤
      (Real.sqrt ((1 - p) / p)) ^ ((k : ℤ) - 2) := by
    apply zpow_le_zpow_right₀
    · rw [Real.le_sqrt (by norm_num) (div_nonneg h1p.le hp0.le), one_pow,
        le_div_iff₀ hp0]
      linarith
    · omega
  calc (1 - p) * (Real.sqrt ((1 - p) / p)) ^ (-(k : ℤ))
      ≤ 1 * (Real.sqrt ((1 - p) / p)) ^ (-(k : ℤ)) := by gcongr; linarith
    _ = (Real.sqrt ((1 - p) / p)) ^ (-(k : ℤ)) := one_mul _
    _ ≤ (Real.sqrt ((1 - p) / p)) ^ ((k : ℤ) - 2) := hle1

/-- Exact Fourier expansion (linearization) of a single-edge power `χ(b)^k`
(`psdness.tex:1479`). -/
theorem pBiasedChar_pow_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (b : Bool) :
    (pBiasedChar p b) ^ k =
      ((1 - p) * (pBiasedChar p false) ^ k + p * (pBiasedChar p true) ^ k) +
        ((1 - p) * (pBiasedChar p false) ^ (k + 1) + p * (pBiasedChar p true) ^ (k + 1)) *
          pBiasedChar p b := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h01 : pBiasedChar p false * pBiasedChar p true = -1 := by
    simp only [pBiasedChar_false, pBiasedChar_true, mul_neg,
      ← Real.sqrt_mul (div_nonneg hp0.le h1p.le)]
    have : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp [hp0.ne', h1p.ne']
    rw [this, Real.sqrt_one]
  cases b
  · have h1 : (pBiasedChar p false) ^ (k + 1) * pBiasedChar p false =
        (pBiasedChar p false) ^ k * (pBiasedChar p false) ^ 2 := by ring
    have h2 : (pBiasedChar p true) ^ (k + 1) * pBiasedChar p false =
        -(pBiasedChar p true) ^ k := by
      rw [pow_succ, mul_assoc, mul_comm (pBiasedChar p true), h01, mul_neg_one]
    have h3 : (1 - p) + (1 - p) * (pBiasedChar p false) ^ 2 = 1 := by
      simp only [pBiasedChar_false, Real.sq_sqrt (div_nonneg hp0.le h1p.le)]
      field_simp [h1p.ne']; ring
    calc (pBiasedChar p false) ^ k
        = ((1 - p) + (1 - p) * (pBiasedChar p false) ^ 2) * (pBiasedChar p false) ^ k := by
            rw [h3, one_mul]
      _ = ((1 - p) * (pBiasedChar p false) ^ k + p * (pBiasedChar p true) ^ k) +
            ((1 - p) * (pBiasedChar p false) ^ (k + 1) + p * (pBiasedChar p true) ^ (k + 1)) *
              pBiasedChar p false := by
            conv_rhs =>
              rw [add_mul, mul_assoc (1 - p), h1, mul_assoc p, h2]
            ring
  · have h1 : (pBiasedChar p true) ^ (k + 1) * pBiasedChar p true =
        (pBiasedChar p true) ^ k * (pBiasedChar p true) ^ 2 := by ring
    have h2 : (pBiasedChar p false) ^ (k + 1) * pBiasedChar p true =
        -(pBiasedChar p false) ^ k := by
      rw [pow_succ, mul_assoc, h01, mul_neg_one]
    have h3 : p + p * (pBiasedChar p true) ^ 2 = 1 := by
      simp only [pBiasedChar_true, neg_sq, Real.sq_sqrt (div_nonneg h1p.le hp0.le)]
      field_simp [hp0.ne']; ring
    calc (pBiasedChar p true) ^ k
        = (p + p * (pBiasedChar p true) ^ 2) * (pBiasedChar p true) ^ k := by rw [h3, one_mul]
      _ = ((1 - p) * (pBiasedChar p false) ^ k + p * (pBiasedChar p true) ^ k) +
            ((1 - p) * (pBiasedChar p false) ^ (k + 1) + p * (pBiasedChar p true) ^ (k + 1)) *
              pBiasedChar p true := by
            conv_rhs =>
              rw [add_mul, mul_assoc (1 - p), h2, mul_assoc p, h1]
            ring

/-- **Lemma (`psdness.tex:659-664`)**: `1_{e ∈ E(G)} χ_e = -√(p(1-p)) + (1 - p) χ_e`. -/
theorem edge_indicator_mul_pBiasedChar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    (if b then (1 : ℝ) else 0) * pBiasedChar p b =
      -Real.sqrt (p * (1 - p)) + (1 - p) * pBiasedChar p b := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, pBiasedChar_false]
    rw [Real.sqrt_mul hp0.le, Real.sqrt_div hp0.le]
    field_simp [hs1p]
    rw [Real.sq_sqrt h1p.le]
    ring
  · simp only [↓reduceIte, one_mul, pBiasedChar_true, mul_neg]
    rw [Real.sqrt_mul hp0.le, Real.sqrt_div h1p.le]
    field_simp [hsp]
    rw [Real.sq_sqrt hp0.le]
    ring

/-- **Lemma (`cor:conditioning-factorization`, `psdness.tex:684-703`)**: if not all edges of `E`
are present in `ω`, then `χ_E = - ∑_{E' ⊂ E} (-√(p/(1-p)))^(|E| - |E'|) χ_{E'}`. -/
theorem conditioning_factorization {ι : Type*} [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (E : Finset ι) (ω : ι → Bool)
    (hnotall : ¬ ∀ e ∈ E, ω e = true) :
    pBiasedCharSet p E ω =
      -∑ E' ∈ E.powerset.erase E,
        (-Real.sqrt (p / (1 - p))) ^ (E.card - E'.card) * pBiasedCharSet p E' ω := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hzero : ∏ e ∈ E, ((if ω e then (1 : ℝ) else 0) * pBiasedChar p (ω e)) = 0 := by
    push Not at hnotall
    obtain ⟨e, he, hne⟩ := hnotall
    have hf : ω e = false := Bool.eq_false_iff.mpr hne
    exact Finset.prod_eq_zero he (by simp [hf])
  have hexp : ∏ e ∈ E, ((1 - p) * pBiasedChar p (ω e) + -Real.sqrt (p * (1 - p))) =
      ∑ E' ∈ E.powerset, (-Real.sqrt (p * (1 - p))) ^ (E.card - E'.card) *
        (1 - p) ^ E'.card * pBiasedCharSet p E' ω := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun E' hE' ↦ ?_
    have hsub : E' ⊆ E := Finset.mem_powerset.mp hE'
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset hsub]
    simp only [pBiasedCharSet]
    ring
  have hzero' : ∑ E' ∈ E.powerset, (-Real.sqrt (p * (1 - p))) ^ (E.card - E'.card) *
      (1 - p) ^ E'.card * pBiasedCharSet p E' ω = 0 := by
    rw [← hexp]
    calc ∏ e ∈ E, ((1 - p) * pBiasedChar p (ω e) + -Real.sqrt (p * (1 - p)))
        = ∏ e ∈ E, ((if ω e then (1 : ℝ) else 0) * pBiasedChar p (ω e)) :=
          Finset.prod_congr rfl fun e _ ↦ by
            rw [add_comm]
            exact (edge_indicator_mul_pBiasedChar hp0 hp1 (ω e)).symm
      _ = 0 := hzero
  have hE_mem : E ∈ E.powerset := Finset.mem_powerset_self E
  rw [← Finset.add_sum_erase _ _ hE_mem, Nat.sub_self, pow_zero, one_mul] at hzero'
  have hpow_pos : (1 - p) ^ E.card ≠ 0 := (pow_pos h1p E.card).ne'
  have hsolve : pBiasedCharSet p E ω =
      -((1 - p) ^ E.card)⁻¹ *
        ∑ E' ∈ E.powerset.erase E,
          (-Real.sqrt (p * (1 - p))) ^ (E.card - E'.card) *
            (1 - p) ^ E'.card * pBiasedCharSet p E' ω := by
    have h1 : (1 - p) ^ E.card * pBiasedCharSet p E ω =
        -∑ E' ∈ E.powerset.erase E,
          (-Real.sqrt (p * (1 - p))) ^ (E.card - E'.card) *
            (1 - p) ^ E'.card * pBiasedCharSet p E' ω := eq_neg_of_add_eq_zero_left hzero'
    calc pBiasedCharSet p E ω
        = ((1 - p) ^ E.card)⁻¹ * ((1 - p) ^ E.card * pBiasedCharSet p E ω) := by
          rw [inv_mul_cancel_left₀ hpow_pos]
      _ = _ := by rw [h1]; ring
  rw [hsolve, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun E' hE' ↦ ?_
  have hsub : E' ⊆ E := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hE')
  have hle : E'.card ≤ E.card := Finset.card_le_card hsub
  have hratio : -Real.sqrt (p * (1 - p)) / (1 - p) = -Real.sqrt (p / (1 - p)) := by
    rw [neg_div, Real.sqrt_mul hp0.le, Real.sqrt_div hp0.le]
    have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    field_simp [h1p.ne', hs1p]
    rw [Real.sq_sqrt h1p.le]
  calc ((1 - p) ^ E.card)⁻¹ *
        ((-Real.sqrt (p * (1 - p))) ^ (E.card - E'.card) *
          (1 - p) ^ E'.card * pBiasedCharSet p E' ω)
      = ((-Real.sqrt (p * (1 - p)) / (1 - p)) ^ (E.card - E'.card)) *
          pBiasedCharSet p E' ω := by
        rw [div_pow]
        have h1 : ((1 - p) ^ E.card)⁻¹ * (1 - p) ^ E'.card = ((1 - p) ^ (E.card - E'.card))⁻¹ := by
          rw [pow_sub₀ _ h1p.ne' hle]
          field_simp [h1p.ne']
        calc ((1 - p) ^ E.card)⁻¹ *
              ((-Real.sqrt (p * (1 - p))) ^ (E.card - E'.card) *
                (1 - p) ^ E'.card * pBiasedCharSet p E' ω)
            = (((1 - p) ^ E.card)⁻¹ * (1 - p) ^ E'.card) *
                (-Real.sqrt (p * (1 - p))) ^ (E.card - E'.card) * pBiasedCharSet p E' ω := by ring
          _ = _ := by rw [h1]; ring
    _ = (-Real.sqrt (p / (1 - p))) ^ (E.card - E'.card) * pBiasedCharSet p E' ω := by
        rw [hratio]

/-- Counterexample showing that the unsigned version in `obs:conditioning`
(`proof-overview.tex:139`, omitting the alternating minus signs present in
`cor:conditioning-factorization`) fails for `|E| = 2`, `p = 1/4`, and `ω = (true, false)`. -/
theorem obs_conditioning_unsigned_counterexample :
    let p : ℝ := 1 / 4
    let E : Finset (Fin 2) := Finset.univ
    let ω : Fin 2 → Bool := fun i ↦ decide (i = 0)
    (¬ ∀ e ∈ E, ω e = true) ∧
      pBiasedCharSet p E ω ≠
        ∑ E' ∈ E.powerset.erase E,
          (Real.sqrt (p / (1 - p))) ^ (E.card - E'.card) * pBiasedCharSet p E' ω := by
  intro p E ω
  refine ⟨?_, ?_⟩
  · intro h; have := h 1 (Finset.mem_univ 1); simp [ω] at this
  · have h0 : ω 0 = true := rfl
    have h1 : ω 1 = false := rfl
    have hlhs : pBiasedCharSet p E ω = -1 := by
      simp only [pBiasedCharSet, E, Fin.prod_univ_two, h0, h1,
        pBiasedChar_true, pBiasedChar_false, p]
      norm_num
    have hrhs : ∑ E' ∈ E.powerset.erase E,
        (Real.sqrt (p / (1 - p))) ^ (E.card - E'.card) * pBiasedCharSet p E' ω = -1 / 3 := by
      have hpow : E.powerset.erase E = {∅, {0}, {1}} := by decide
      rw [hpow]
      have h01 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}} : Finset _) := by decide
      have h12 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2))} : Finset _) := by decide
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
      simp only [E, Finset.card_univ, Fintype.card_fin, Finset.card_empty, Finset.card_singleton,
        pBiasedCharSet, Finset.prod_empty, Finset.prod_singleton, h0, h1,
        pBiasedChar_true, pBiasedChar_false, p]
      norm_num
      have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 : ℝ) / 3 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      linarith
    rw [hlhs, hrhs]
    norm_num

/-- **Corollary (`cor:conditioning-recursive`, `psdness.tex:705-711`)**: if at most `k < |E|` edges
of `E` are present in `ω`, then `χ_E` expands over subsets `E' ⊆ E` of size `≤ k` with exact
signed binomial coefficients. -/
theorem conditioning_recursive {ι : Type*}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (E : Finset ι) (k : ℕ) (hk : k < E.card)
    (ω : ι → Bool) (hcnt : (E.filter fun e ↦ ω e = true).card ≤ k) :
    pBiasedCharSet p E ω =
      (-1 : ℝ) ^ (E.card - k) *
        ∑ E' ∈ E.powerset.filter (fun E' ↦ E'.card ≤ k),
          ((Nat.choose (E.card - 1 - E'.card) (E.card - 1 - k) : ℕ) : ℝ) *
            (-Real.sqrt (p / (1 - p))) ^ (E.card - E'.card) * pBiasedCharSet p E' ω := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k + m + 1 = E.card := ⟨E.card - 1 - k, by omega⟩
  induction m generalizing k with
  | zero =>
    have hnotall : ¬ ∀ e ∈ E, ω e = true := by
      intro hall
      have : (E.filter fun e ↦ ω e = true).card = E.card := by
        rw [Finset.filter_true_of_mem hall]
      omega
    rw [conditioning_factorization hp0 hp1 E ω hnotall]
    have h1 : E.card - k = 1 := by omega
    have h2 : E.card - 1 - k = 0 := by omega
    rw [h1, h2, pow_one, neg_one_mul]
    congr 1
    refine Finset.sum_congr ?_ fun E' _ ↦ by simp
    ext E'
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hsub⟩
      refine ⟨hsub, ?_⟩
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      omega
    · rintro ⟨hsub, hle⟩
      refine ⟨fun hEq ↦ ?_, hsub⟩
      subst hEq; omega
  | succ m ih =>
    have hk1_lt : k + 1 < E.card := by omega
    have hcnt1 : (E.filter fun e ↦ ω e = true).card ≤ k + 1 := by omega
    have hstep := ih (k + 1) hk1_lt hcnt1 (by omega)
    rw [hstep]
    let S_le := E.powerset.filter fun E' ↦ E'.card ≤ k
    let S_eq := E.powerset.filter fun E' ↦ E'.card = k + 1
    have hdisj : Disjoint S_le S_eq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : E.powerset.filter (fun E' ↦ E'.card ≤ k + 1) = S_le ∪ S_eq := by
      ext E'
      by_cases hE' : E' ∈ E.powerset
      · simp only [S_le, S_eq, Finset.mem_union, Finset.mem_filter, hE', true_and]
        omega
      · simp [S_le, S_eq, hE']
    rw [hunion, Finset.sum_union hdisj]
    have hexp_eq : ∀ E' ∈ S_eq,
        ((Nat.choose (E.card - 1 - E'.card) (E.card - 1 - (k + 1)) : ℕ) : ℝ) *
          (-Real.sqrt (p / (1 - p))) ^ (E.card - E'.card) * pBiasedCharSet p E' ω =
        -∑ E'' ∈ E'.powerset.erase E',
          (-Real.sqrt (p / (1 - p))) ^ (E.card - E''.card) * pBiasedCharSet p E'' ω := by
      intro E' hE'
      simp only [S_eq, Finset.mem_filter, Finset.mem_powerset] at hE'
      have hnotall : ¬ ∀ e ∈ E', ω e = true := by
        intro hall
        have hsub : E' ⊆ E.filter (fun e ↦ ω e = true) :=
          fun e he ↦ Finset.mem_filter.mpr ⟨hE'.1 he, hall e he⟩
        have := Finset.card_le_card hsub
        omega
      rw [hE'.2, Nat.choose_self, Nat.cast_one, one_mul,
        conditioning_factorization hp0 hp1 E' ω hnotall, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun E'' hE'' ↦ ?_
      have hsub2 : E'' ⊆ E' := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hE'')
      have hle2 : E''.card ≤ E'.card := Finset.card_le_card hsub2
      rw [← mul_assoc, ← pow_add]
      congr 2
      have hle1 : E'.card ≤ E.card := Finset.card_le_card hE'.1
      omega
    rw [Finset.sum_congr rfl hexp_eq, Finset.sum_neg_distrib]
    have hswap : ∑ E' ∈ S_eq, ∑ E'' ∈ E'.powerset.erase E',
        (-Real.sqrt (p / (1 - p))) ^ (E.card - E''.card) * pBiasedCharSet p E'' ω =
        ∑ E'' ∈ S_le,
          ((Nat.choose (E.card - E''.card) (k + 1 - E''.card) : ℕ) : ℝ) *
            ((-Real.sqrt (p / (1 - p))) ^ (E.card - E''.card) * pBiasedCharSet p E'' ω) := by
      have h1 : ∀ E' ∈ S_eq, ∑ E'' ∈ E'.powerset.erase E',
          (-Real.sqrt (p / (1 - p))) ^ (E.card - E''.card) * pBiasedCharSet p E'' ω =
          ∑ E'' ∈ S_le, if E'' ⊆ E' then
            (-Real.sqrt (p / (1 - p))) ^ (E.card - E''.card) * pBiasedCharSet p E'' ω else 0 := by
        intro E' hE'
        simp only [S_eq, Finset.mem_filter, Finset.mem_powerset] at hE'
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext E''
        simp only [S_le, Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hsub⟩
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          exact ⟨⟨hsub.trans hE'.1, by omega⟩, hsub⟩
        · rintro ⟨⟨_, hle⟩, hsub⟩
          exact ⟨fun hEq ↦ by subst hEq; omega, hsub⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun E'' hE'' ↦ ?_
      simp only [S_le, Finset.mem_filter, Finset.mem_powerset] at hE''
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_eq : (S_eq.filter fun E' ↦ E'' ⊆ E').card =
          Nat.choose (E.card - E''.card) (k + 1 - E''.card) := by
        have hbij : (S_eq.filter fun E' ↦ E'' ⊆ E').card =
            ((E \ E'').powersetCard (k + 1 - E''.card)).card := by
          refine Finset.card_bij (fun E' _ ↦ E' \ E'') ?_ ?_ ?_
          · intro E' hE'
            simp only [S_eq, Finset.mem_filter, Finset.mem_powerset,
              Finset.mem_powersetCard] at hE' ⊢
            refine ⟨Finset.sdiff_subset_sdiff hE'.1.1 (Finset.Subset.refl _), ?_⟩
            rw [Finset.card_sdiff_of_subset hE'.2, hE'.1.2]
          · intro E₁ hE₁ E₂ hE₂ hEq
            simp only [S_eq, Finset.mem_filter, Finset.mem_powerset] at hE₁ hE₂
            calc E₁ = E'' ∪ (E₁ \ E'') := (Finset.union_sdiff_of_subset hE₁.2).symm
              _ = E'' ∪ (E₂ \ E'') := by rw [hEq]
              _ = E₂ := Finset.union_sdiff_of_subset hE₂.2
          · intro T hT
            rw [Finset.mem_powersetCard] at hT
            refine ⟨E'' ∪ T, ?_, ?_⟩
            · simp only [S_eq, Finset.mem_filter, Finset.mem_powerset]
              have hdisjT : Disjoint E'' T :=
                Finset.disjoint_of_subset_right hT.1 Finset.disjoint_sdiff
              refine ⟨⟨Finset.union_subset hE''.1 (hT.1.trans Finset.sdiff_subset), ?_⟩,
                Finset.subset_union_left⟩
              rw [Finset.card_union_of_disjoint hdisjT, hT.2]
              omega
            · have hdisjT : Disjoint E'' T :=
                Finset.disjoint_of_subset_right hT.1 Finset.disjoint_sdiff
              exact Finset.union_sdiff_cancel_left hdisjT
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hE''.1]
      rw [hcard_eq]
    rw [hswap, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      show E.card - k = (E.card - (k + 1)) + 1 by omega, pow_succ, mul_neg_one, neg_mul,
      ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun E'' hE'' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE''
    have hE''le : E''.card ≤ k := hE''.2
    have hpascal : Nat.choose (E.card - E''.card) (k + 1 - E''.card) =
        Nat.choose (E.card - 1 - E''.card) (E.card - 1 - (k + 1)) +
          Nat.choose (E.card - 1 - E''.card) (E.card - 1 - k) := by
      have ha : E.card - E''.card = (E.card - 1 - E''.card) + 1 := by omega
      have hb : k + 1 - E''.card = (k - E''.card) + 1 := by omega
      rw [ha, hb, Nat.choose_succ_succ]
      have hsym1 : Nat.choose (E.card - 1 - E''.card) (k - E''.card) =
          Nat.choose (E.card - 1 - E''.card) (E.card - 1 - k) := by
        rw [← Nat.choose_symm (by omega)]
        congr 1; omega
      have hsym2 : Nat.choose (E.card - 1 - E''.card) (k - E''.card + 1) =
          Nat.choose (E.card - 1 - E''.card) (E.card - 1 - (k + 1)) := by
        rw [← Nat.choose_symm (by omega)]
        congr 1; omega
      rw [hsym1, hsym2, add_comm]
    have hpascalR : (Nat.choose (E.card - E''.card) (k + 1 - E''.card) : ℝ) =
        (Nat.choose (E.card - 1 - E''.card) (E.card - 1 - (k + 1)) : ℝ) +
          (Nat.choose (E.card - 1 - E''.card) (E.card - 1 - k) : ℝ) := by
      exact_mod_cast hpascal
    rw [hpascalR]
    ring

/-- **Corollary (`cor:conditioning-edge-bound`, `psdness.tex:713-717`)** together with the sharper
`2 * √2 * √p` bound from Pascal's identity (for `0 < p ≤ 1/2`). -/
theorem conditioning_recursive_coeff_bound {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    {m k r : ℕ} (hk : k < m) (hr : r ≤ k) :
    |(-1 : ℝ) ^ (m - k) * ((Nat.choose (m - 1 - r) (m - 1 - k) : ℕ) : ℝ) *
        (-Real.sqrt (p / (1 - p))) ^ (m - r)| ≤
      (2 * Real.sqrt 2 * Real.sqrt p) ^ (m - r) ∧
    |(-1 : ℝ) ^ (m - k) * ((Nat.choose (m - 1 - r) (m - 1 - k) : ℕ) : ℝ) *
        (-Real.sqrt (p / (1 - p))) ^ (m - r)| ≤
      (2 * (m : ℝ) * Real.sqrt p) ^ (m - r) := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hratio : Real.sqrt (p / (1 - p)) ≤ Real.sqrt 2 * Real.sqrt p := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ h1p]
    nlinarith
  have hch : (Nat.choose (m - 1 - r) (m - 1 - k) : ℝ) ≤ (2 : ℝ) ^ (m - r) := by
    have h1 : Nat.choose (m - 1 - r) (m - 1 - k) ≤ 2 ^ (m - 1 - r) :=
      Nat.choose_le_two_pow _ _
    have h2 : 2 ^ (m - 1 - r) ≤ 2 ^ (m - r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans h2
  have habs : |(-1 : ℝ) ^ (m - k) * ((Nat.choose (m - 1 - r) (m - 1 - k) : ℕ) : ℝ) *
      (-Real.sqrt (p / (1 - p))) ^ (m - r)| =
      (Nat.choose (m - 1 - r) (m - 1 - k) : ℝ) * (Real.sqrt (p / (1 - p))) ^ (m - r) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [habs]
  have hsharp : (Nat.choose (m - 1 - r) (m - 1 - k) : ℝ) * (Real.sqrt (p / (1 - p))) ^ (m - r) ≤
      (2 * Real.sqrt 2 * Real.sqrt p) ^ (m - r) := by
    calc (Nat.choose (m - 1 - r) (m - 1 - k) : ℝ) * (Real.sqrt (p / (1 - p))) ^ (m - r)
        ≤ (2 : ℝ) ^ (m - r) * (Real.sqrt 2 * Real.sqrt p) ^ (m - r) :=
          mul_le_mul hch (pow_le_pow_left₀ (Real.sqrt_nonneg _) hratio _) (by positivity)
            (by positivity)
      _ = (2 * Real.sqrt 2 * Real.sqrt p) ^ (m - r) := by rw [← mul_pow]; ring_nf
  refine ⟨hsharp, ?_⟩
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
  · have hr0 : r = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hr0; subst hk0
    simp only [Nat.sub_zero, Nat.sub_self, pow_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
      mul_one]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc Real.sqrt (p / (1 - p)) ≤ Real.sqrt 2 * Real.sqrt p := hratio
      _ ≤ 2 * Real.sqrt p := by gcongr
  · have h2m : Real.sqrt 2 ≤ (m : ℝ) := by
      have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      calc Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        _ ≤ m := hm2R
    exact hsharp.trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)

/-- Quasi-missing edge indicator function `q_E` (`psdness.tex:523-528`). -/
noncomputable def quasiIndicator {ι : Type*}
    (p : ℝ) (E : Finset ι) (ω : ι → Bool) : ℝ :=
  (1 - p) ^ (E.card + 1) *
    ∑ E' ∈ E.powerset,
      (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ *
        (1 / (1 - p)) ^ E'.card * indSetIndicator E' ω

/-- Each coefficient in `quasiIndicator p E` is nonnegative and the coefficients sum to at most `1`
(`psdness.tex:532-534`). -/
theorem quasiIndicator_weights_nonneg_and_sum_le_one {ι : Type*}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (E : Finset ι) :
    (∀ E' ∈ E.powerset,
      0 ≤ (1 - p) ^ (E.card + 1) *
        (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ * (1 / (1 - p)) ^ E'.card) ∧
    ∑ E' ∈ E.powerset,
      (1 - p) ^ (E.card + 1) *
        (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ *
          (1 / (1 - p)) ^ E'.card ≤ 1 := by
  classical
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_le : 1 - p ≤ 1 := by linarith
  refine ⟨fun E' _ ↦ by positivity, ?_⟩
  have hterm : ∀ E' ∈ E.powerset,
      (1 - p) ^ (E.card + 1) *
        (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ *
          (1 / (1 - p)) ^ E'.card ≤
      (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ := by
    intro E' hE'
    have hle : E'.card ≤ E.card := Finset.card_le_card (Finset.mem_powerset.mp hE')
    have hpow : (1 - p) ^ (E.card + 1) * (1 / (1 - p)) ^ E'.card =
        (1 - p) ^ (E.card + 1 - E'.card) := by
      rw [one_div, inv_pow, ← pow_sub₀ _ h1p.ne' (by omega)]
    calc (1 - p) ^ (E.card + 1) *
          (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ *
            (1 / (1 - p)) ^ E'.card
        = ((1 - p) ^ (E.card + 1) * (1 / (1 - p)) ^ E'.card) *
            (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ := by ring
      _ = (1 - p) ^ (E.card + 1 - E'.card) *
            (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ := by rw [hpow]
      _ ≤ 1 * (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ := by
          gcongr; exact pow_le_one₀ h1p.le h1p_le
      _ = _ := one_mul _
  calc ∑ E' ∈ E.powerset,
        (1 - p) ^ (E.card + 1) *
          (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ *
            (1 / (1 - p)) ^ E'.card
      ≤ ∑ E' ∈ E.powerset, (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range (E.card + 1),
        ∑ E' ∈ E.powersetCard j, (((E.card + 1 : ℕ) * Nat.choose E.card j : ℕ) : ℝ)⁻¹ := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := E.powerset)
          (t := Finset.range (E.card + 1)) (g := Finset.card)
          (fun E' hE' ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hE'))))
          (fun E' ↦ (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹)
        rw [← hfib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ fun E' hE' ↦ ?_
        · ext E'; simp [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powerset]
        · rw [(Finset.mem_powersetCard.mp hE').2]
    _ = ∑ j ∈ Finset.range (E.card + 1), ((E.card + 1 : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ E.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hchpos : (0 : ℝ) < (Nat.choose E.card j : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hjle)
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, Nat.cast_mul, mul_inv]
        field_simp [hchpos.ne']
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

/-- **Lemma (`lem:quasi-indicators`, `psdness.tex:506-518`)** and **Proposition
(`psdness.tex:529`)**: nonempty subset sum of Fourier characters expressed symmetrically via
`quasiIndicator`. -/
theorem sum_nonempty_pBiasedCharSet_eq_quasiIndicator {ι : Type*} [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (E : Finset ι) (ω : ι → Bool) :
    ∑ E' ∈ E.powerset.erase ∅, (Real.sqrt (p / (1 - p))) ^ E'.card * pBiasedCharSet p E' ω =
      (1 / (1 - p)) ^ E.card *
        ∑ e ∈ E, Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e) *
          quasiIndicator p (E.erase e) ω := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hEpos : 0 < E.card := Finset.card_pos.mpr hne
    have hRHS : (1 / (1 - p)) ^ E.card *
        ∑ e ∈ E, Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e) *
          quasiIndicator p (E.erase e) ω =
        ∑ e ∈ E, ∑ E' ∈ (E.erase e).powerset,
          ((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹ *
            (Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e)) *
              ((1 / (1 - p)) ^ E'.card * indSetIndicator E' ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      unfold quasiIndicator
      have hcard_er : (E.erase e).card = E.card - 1 := Finset.card_erase_of_mem he
      have hcard : (E.erase e).card + 1 = E.card := by
        rw [hcard_er, Nat.sub_add_cancel hEpos]
      simp_rw [hcard, hcard_er, Finset.mul_sum]
      refine Finset.sum_congr rfl fun E' _ ↦ ?_
      have hcancel : (1 / (1 - p)) ^ E.card * (1 - p) ^ E.card = 1 := by
        rw [one_div, inv_pow, inv_mul_cancel₀ (pow_pos h1p E.card).ne']
      calc (1 / (1 - p)) ^ E.card * (Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e) *
            ((1 - p) ^ E.card * (((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹ *
              (1 / (1 - p)) ^ E'.card * indSetIndicator E' ω)))
          = ((1 / (1 - p)) ^ E.card * (1 - p) ^ E.card) *
              (((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹ *
                (Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e)) *
                  ((1 / (1 - p)) ^ E'.card * indSetIndicator E' ω)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [hRHS]
    have hsub : ∀ e ∈ E, ∑ E' ∈ (E.erase e).powerset,
        ((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹ *
          (Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e)) *
            ((1 / (1 - p)) ^ E'.card * indSetIndicator E' ω) =
        ∑ S ∈ (E.erase e).powerset,
          ((S.card + 1 : ℕ) : ℝ)⁻¹ *
            ((Real.sqrt (p / (1 - p))) ^ (insert e S).card *
              pBiasedCharSet p (insert e S) ω) := by
      intro e he
      have hterm : ∀ E' ∈ (E.erase e).powerset,
          ((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹ *
            (Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e)) *
              ((1 / (1 - p)) ^ E'.card * indSetIndicator E' ω) =
          ∑ S ∈ E'.powerset,
            ((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹ *
              ((Real.sqrt (p / (1 - p))) ^ (insert e S).card *
                pBiasedCharSet p (insert e S) ω) := by
        intro E' hE'
        rw [← sum_powerset_pBiasedCharSet hp0 hp1 E' ω, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have heS : e ∉ S := fun h ↦
          (Finset.notMem_erase e E) (Finset.mem_powerset.mp hE' (Finset.mem_powerset.mp hS h))
        simp only [pBiasedCharSet, Finset.card_insert_of_notMem heS, pow_succ,
          Finset.prod_insert heS]
        ring
      rw [Finset.sum_congr rfl hterm]
      have hswap : ∑ E' ∈ (E.erase e).powerset, ∑ S ∈ E'.powerset,
          ((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹ *
            ((Real.sqrt (p / (1 - p))) ^ (insert e S).card * pBiasedCharSet p (insert e S) ω) =
          ∑ S ∈ (E.erase e).powerset,
            (∑ E' ∈ (E.erase e).powerset.filter (fun E' ↦ S ⊆ E'),
              ((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹) *
              ((Real.sqrt (p / (1 - p))) ^ (insert e S).card *
                pBiasedCharSet p (insert e S) ω) := by
        have h1 : ∀ E' ∈ (E.erase e).powerset, ∑ S ∈ E'.powerset,
            ((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹ *
              ((Real.sqrt (p / (1 - p))) ^ (insert e S).card *
                pBiasedCharSet p (insert e S) ω) =
            ∑ S ∈ (E.erase e).powerset, if S ⊆ E' then
              ((E.card * Nat.choose (E.card - 1) E'.card : ℕ) : ℝ)⁻¹ *
                ((Real.sqrt (p / (1 - p))) ^ (insert e S).card *
                  pBiasedCharSet p (insert e S) ω) else 0 := by
          intro E' hE'
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext S; simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hE'), h⟩, fun h ↦ h.2⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_mul]
      rw [hswap]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      congr 1
      set m := E.card - 1
      have hmE : m + 1 = E.card := Nat.sub_add_cancel hEpos
      have hm_card : (E.erase e).card = m := Finset.card_erase_of_mem he
      have hSsub : S ⊆ E.erase e := Finset.mem_powerset.mp hS
      have hSle : S.card ≤ m := hm_card ▸ Finset.card_le_card hSsub
      have hfib : ∑ E' ∈ (E.erase e).powerset.filter (fun E' ↦ S ⊆ E'),
          ((E.card * Nat.choose m E'.card : ℕ) : ℝ)⁻¹ =
          ∑ j ∈ Finset.Icc S.card m,
            (Nat.choose (m - S.card) (j - S.card) : ℝ) *
              ((E.card * Nat.choose m j : ℕ) : ℝ)⁻¹ := by
        have h1 := Finset.sum_fiberwise_of_maps_to
          (s := (E.erase e).powerset.filter (fun E' ↦ S ⊆ E'))
          (t := Finset.Icc S.card m) (g := Finset.card)
          (fun E' hE' ↦ by
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc] at hE' ⊢
            exact ⟨Finset.card_le_card hE'.2, hm_card ▸ Finset.card_le_card hE'.1⟩)
          (fun E' ↦ ((E.card * Nat.choose m E'.card : ℕ) : ℝ)⁻¹)
        rw [← h1]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hcong : ∀ E' ∈ ((E.erase e).powerset.filter (fun E' ↦ S ⊆ E')).filter
            (fun E' ↦ E'.card = j),
            ((E.card * Nat.choose m E'.card : ℕ) : ℝ)⁻¹ =
            ((E.card * Nat.choose m j : ℕ) : ℝ)⁻¹ := fun E' hE' ↦ by
          rw [(Finset.mem_filter.mp hE').2]
        rw [Finset.sum_congr rfl hcong, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcnt : (((E.erase e).powerset.filter (fun E' ↦ S ⊆ E')).filter
            (fun E' ↦ E'.card = j)).card = Nat.choose (m - S.card) (j - S.card) := by
          rw [Finset.mem_Icc] at hj
          have hbij : (((E.erase e).powerset.filter (fun E' ↦ S ⊆ E')).filter
              (fun E' ↦ E'.card = j)).card =
              (((E.erase e) \ S).powersetCard (j - S.card)).card := by
            refine Finset.card_bij (fun E' _ ↦ E' \ S) ?_ ?_ ?_
            · intro E' hE'
              simp only [Finset.mem_filter, Finset.mem_powerset,
                Finset.mem_powersetCard] at hE' ⊢
              exact ⟨Finset.sdiff_subset_sdiff hE'.1.1 (Finset.Subset.refl _),
                by rw [Finset.card_sdiff_of_subset hE'.1.2, hE'.2]⟩
            · intro E₁ hE₁ E₂ hE₂ hEq
              simp only [Finset.mem_filter] at hE₁ hE₂
              calc E₁ = S ∪ (E₁ \ S) := (Finset.union_sdiff_of_subset hE₁.1.2).symm
                _ = S ∪ (E₂ \ S) := by rw [hEq]
                _ = E₂ := Finset.union_sdiff_of_subset hE₂.1.2
            · intro T hT
              rw [Finset.mem_powersetCard] at hT
              have hdisj : Disjoint S T :=
                Finset.disjoint_of_subset_right hT.1 Finset.disjoint_sdiff
              refine ⟨S ∪ T, ?_, Finset.union_sdiff_cancel_left hdisj⟩
              simp only [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨⟨Finset.union_subset hSsub (hT.1.trans Finset.sdiff_subset),
                Finset.subset_union_left⟩, by
                rw [Finset.card_union_of_disjoint hdisj, hT.2]; omega⟩
          rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hSsub, hm_card]
        rw [hcnt]
      rw [hfib]
      have hterm_eq : ∀ j ∈ Finset.Icc S.card m,
          (Nat.choose (m - S.card) (j - S.card) : ℝ) *
            ((E.card * Nat.choose m j : ℕ) : ℝ)⁻¹ =
          (Nat.choose j S.card : ℝ) *
            ((E.card * Nat.choose m S.card : ℕ) : ℝ)⁻¹ := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hch1 : (0 : ℝ) < Nat.choose m j := Nat.cast_pos.mpr (Nat.choose_pos hj.2)
        have hch2 : (0 : ℝ) < Nat.choose m S.card := Nat.cast_pos.mpr (Nat.choose_pos hSle)
        have hEne : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hEpos.ne'
        have hmul : Nat.choose m j * Nat.choose j S.card =
            Nat.choose m S.card * Nat.choose (m - S.card) (j - S.card) :=
          Nat.choose_mul hj.1
        have hmulR : (Nat.choose m j : ℝ) * (Nat.choose j S.card : ℝ) =
            (Nat.choose m S.card : ℝ) * (Nat.choose (m - S.card) (j - S.card) : ℝ) := by
          exact_mod_cast hmul
        push_cast
        field_simp [hEne, hch1.ne', hch2.ne']
        linarith
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
      have hhockey : ∑ j ∈ Finset.Icc S.card m, Nat.choose j S.card =
          Nat.choose (m + 1) (S.card + 1) := by
        have hrange : ∑ j ∈ Finset.range (m + 1), Nat.choose j S.card =
            Nat.choose (m + 1) (S.card + 1) := by
          induction m + 1 with
          | zero => simp
          | succ t iht =>
            rw [Finset.sum_range_succ, iht, Nat.choose_succ_succ, add_comm]
        rw [← hrange]
        refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) fun j hj hnot ↦ ?_
        have hlt : j < S.card := by
          simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hj hnot
          omega
        exact Nat.choose_eq_zero_of_lt hlt
      have hhockeyR : ∑ j ∈ Finset.Icc S.card m, (Nat.choose j S.card : ℝ) =
          (Nat.choose (m + 1) (S.card + 1) : ℝ) := by exact_mod_cast hhockey
      rw [hhockeyR]
      have habs_id : (S.card + 1) * Nat.choose (m + 1) (S.card + 1) =
          (m + 1) * Nat.choose m S.card := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq m S.card).symm
      have habsR : ((S.card + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (S.card + 1) : ℝ) =
          (E.card : ℝ) * (Nat.choose m S.card : ℝ) := by
        rw [← hmE]; exact_mod_cast habs_id
      have hS1 : ((S.card + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hch2 : (Nat.choose m S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hSle)).ne'
      have hEne : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hEpos.ne'
      push_cast
      field_simp [hS1, hEne, hch2]
      push_cast at habsR
      linarith
    rw [Finset.sum_congr rfl hsub]
    have hrewrite : ∀ e ∈ E, ∑ S ∈ (E.erase e).powerset,
        ((S.card + 1 : ℕ) : ℝ)⁻¹ *
          ((Real.sqrt (p / (1 - p))) ^ (insert e S).card * pBiasedCharSet p (insert e S) ω) =
        ∑ E' ∈ E.powerset.erase ∅, if e ∈ E' then
          ((E'.card : ℕ) : ℝ)⁻¹ *
            ((Real.sqrt (p / (1 - p))) ^ E'.card * pBiasedCharSet p E' ω) else 0 := by
      intro e he
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ ↦ insert e S) ?_ ?_ ?_ ?_
      · intro S hS
        have hSsub := Finset.mem_powerset.mp hS
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
        exact ⟨⟨Finset.insert_ne_empty e S,
          Finset.insert_subset he (hSsub.trans (Finset.erase_subset e E))⟩,
          Finset.mem_insert_self e S⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        have he1 : e ∉ S₁ := fun h ↦ Finset.notMem_erase e E (Finset.mem_powerset.mp hS₁ h)
        have he2 : e ∉ S₂ := fun h ↦ Finset.notMem_erase e E (Finset.mem_powerset.mp hS₂ h)
        calc S₁ = (insert e S₁).erase e := (Finset.erase_insert he1).symm
          _ = (insert e S₂).erase e := by rw [hEq]
          _ = S₂ := Finset.erase_insert he2
      · intro E' hE'
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset] at hE'
        refine ⟨E'.erase e, ?_, Finset.insert_erase hE'.2⟩
        rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase e hE'.1.2
      · intro S hS
        have heS : e ∉ S := fun h ↦ Finset.notMem_erase e E (Finset.mem_powerset.mp hS h)
        rw [Finset.card_insert_of_notMem heS]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun E' hE' ↦ ?_
    have hE'sub : E' ⊆ E := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hE')
    have hE'ne : E' ≠ ∅ := (Finset.mem_erase.mp hE').1
    have hE'pos : (E'.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE'ne)).ne'
    have hfilt : E.filter (fun e ↦ e ∈ E') = E' := by
      ext e; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE'sub h, h⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hE'pos, one_mul]

/-- Unfolding formula for `quasiIndicator p E ω` as a linear combination of `indSetIndicator`. -/
theorem quasiIndicator_eq_sum {ι : Type*}
    (p : ℝ) (E : Finset ι) (ω : ι → Bool) :
    quasiIndicator p E ω =
      ∑ E' ∈ E.powerset,
        ((1 - p) ^ (E.card + 1) *
          (((E.card + 1 : ℕ) * Nat.choose E.card E'.card : ℕ) : ℝ)⁻¹ *
            (1 / (1 - p)) ^ E'.card) * indSetIndicator E' ω := by
  unfold quasiIndicator
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun E' _ ↦ by ring

/-- Pullback of `quasiIndicator` along an injective map `f : ι₁ ↪ ι₂`. -/
theorem quasiIndicator_map {ι₁ ι₂ : Type*}
    (p : ℝ) (f : ι₁ ↪ ι₂) (E : Finset ι₁) (ω : ι₂ → Bool) :
    quasiIndicator p (E.map f) ω = quasiIndicator p E (fun e ↦ ω (f e)) := by
  classical
  rw [quasiIndicator_eq_sum, quasiIndicator_eq_sum]
  let emb : Finset ι₁ ↪ Finset ι₂ :=
    ⟨fun T ↦ T.map f, fun _ _ h ↦ Finset.map_injective f h⟩
  have hpow : (E.map f).powerset = E.powerset.map emb := by
    ext U
    simp only [Finset.mem_powerset, Finset.mem_map]
    constructor
    · intro hU
      refine ⟨E.filter fun e ↦ f e ∈ U, Finset.filter_subset _ _, ?_⟩
      change (E.filter fun e ↦ f e ∈ U).map f = U
      ext y; simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hy
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp (hU hy)
        exact ⟨e, ⟨he, hy⟩, rfl⟩
    · rintro ⟨T, hT, rfl⟩; exact Finset.map_subset_map.mpr hT
  rw [hpow, Finset.sum_map]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  change ((1 - p) ^ ((E.map f).card + 1) *
    ((((E.map f).card + 1 : ℕ) * Nat.choose (E.map f).card (T.map f).card : ℕ) : ℝ)⁻¹ *
      (1 / (1 - p)) ^ (T.map f).card) * indSetIndicator (T.map f) ω = _
  rw [Finset.card_map, Finset.card_map, indSetIndicator_eq_prod, indSetIndicator_eq_prod,
    Finset.prod_map]

end Papers.arxiv_2111_09250
