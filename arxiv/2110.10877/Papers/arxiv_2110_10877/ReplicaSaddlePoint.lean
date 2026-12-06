module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaka Sakata, Yoshiyuki Kabashima,
   "Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing",
   arXiv:2110.10877, https://arxiv.org/abs/2110.10877, DOI:
   https://doi.org/10.1109/tit.2023.3276696. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10877.ReplicaMoments

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linter.Style

/-!
# Finite-$n$ Replica-Symmetric Bernoulli-Mixture Reductions and $n = 0$ Stationarity

Exact finite-$n$ replica-symmetric (RS) Bernoulli-mixture order-parameter reductions for the
entropy, overlap, and interaction terms (Eq. (95), Eq. (96), Eq. (97))
and $n = 0$ normalization saddle-point stationarity (Eqs. (99)--(102)) from
Section IV and Appendix C.1 of Ayaka Sakata and Yoshiyuki Kabashima, *Decision Theoretic Cutoff and
ROC Analysis for Bayesian Optimal Group Testing*, `arXiv:2110.10877v1`
(`GT_ROC_IEEE_arxiv.tex`, ll. 885--895 and ll. 2091--2228):

1. **Replicated order-parameter action terms (`rsOverlapTerm`, `rsEntropyTerm`,
   `rsInteractionTerm`)** and the RS Bernoulli-mixture ansatz (`rsOrderParamQ`,
   `rsConjugateOrderParamQ`).
2. **Exact finite-$n$ RS reductions (`rsOverlapTerm_rsAnsatz`, `rsEntropyTerm_rsAnsatz`,
   `rsInteractionTerm_rsAnsatz`)** with the corrected conjugate kernel `rsConjugateKernel` and
   restored interaction prefactor `rsInteractionPrefactor N K = N^(K-1) / K!`.
3. **Zero-replica ($n = 0$) normalization saddle-point stationarity (`replicaNormAction`,
   `saddleQ0`, `saddleQHat0`)** proving all four partial derivatives vanish at
   $(Q_0, \hat{Q}_0, \theta, 1 / 2)$.

## Main declarations

* `Papers.arxiv_2110_10877.rsOverlapTerm`, `Papers.arxiv_2110_10877.rsEntropyTerm`,
  `Papers.arxiv_2110_10877.rsInteractionTerm`
* `Papers.arxiv_2110_10877.rsReplicaBernoulliProd`, `Papers.arxiv_2110_10877.rsOrderParamQ`,
  `Papers.arxiv_2110_10877.rsConjugateOrderParamQ`
* `Papers.arxiv_2110_10877.rsOverlapTerm_rsAnsatz`,
  `Papers.arxiv_2110_10877.sum_rsConjugateOrderParamQ_pow_rsAnsatz`,
  `Papers.arxiv_2110_10877.rsEntropyTerm_rsAnsatz`,
  `Papers.arxiv_2110_10877.rsInteractionTerm_rsAnsatz`
* `Papers.arxiv_2110_10877.replicaNormAction`, `Papers.arxiv_2110_10877.saddleQ0`,
  `Papers.arxiv_2110_10877.saddleQHat0`,
  `Papers.arxiv_2110_10877.hasDerivAt_replicaNormAction_Q0`,
  `Papers.arxiv_2110_10877.hasDerivAt_replicaNormAction_QHat0`,
  `Papers.arxiv_2110_10877.hasDerivAt_replicaNormAction_rho0`,
  `Papers.arxiv_2110_10877.hasDerivAt_replicaNormAction_rhoHat0`

## Source correspondence

* `GT_ROC_IEEE_arxiv.tex` (Appendix C.1, ll. 2091--2228):
  - Eqs. (86)--(88) (ll. 2099--2101): `rsOverlapTerm`, `rsEntropyTerm`,
    `rsInteractionTerm`.
  - Eq. (43) (l. 885), ll. 2146--2155: `rsReplicaBernoulliProd`, `rsOrderParamQ`,
    `rsConjugateOrderParamQ`.
  - Eqs. (95)--(97) (ll. 2171--2199): `rsEntropyTerm_rsAnsatz`,
    `rsOverlapTerm_rsAnsatz`, `rsInteractionTerm_rsAnsatz`.
  - Eqs. (99)--(102) (ll. 2214--2227): `replicaNormAction`, `saddleQ0`,
    `saddleQHat0`, and the four `hasDerivAt_replicaNormAction_*` stationarity theorems.

## Formalization Notes

Consistent with Section IV / Appendix C.1 notes in `ReplicaMoments.lean`, `rsConjugateOrderParamQ`
uses `rsConjugateKernel rhoHatn u0 = (1 - rhoHatn)(1 - u0) + rhoHatn u0` (ll. 2147, 2155) and
`rsInteractionTerm_rsAnsatz` includes the restored prefactor `rsInteractionPrefactor N K` and outer
summation bracket (Eq. (97), ll. 2187--2194).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2110_10877

/-! ### 1. Replicated Order-Parameter Terms and Finite-`n` RS Bernoulli-Mixture Ansatz -/

section ReplicaOrderParameters

/-- Overlap term ${\cal V}_n(\bm{{\cal Q}}_n, \hat{\bm{{\cal Q}}}_n) = \sum_{\tilde{\bm{u}}}
\hat{\cal Q}_n(\tilde{\bm{u}}) {\cal Q}_n(\tilde{\bm{u}})$ (Eq. (86), l. 2099). -/
@[expose] def rsOverlapTerm {n : ℕ} (Q QHat : (Fin (n + 1) → Bool) → ℝ) : ℝ :=
  ∑ u : Fin (n + 1) → Bool, QHat u * Q u

theorem rsOverlapTerm_def {n : ℕ} (Q QHat : (Fin (n + 1) → Bool) → ℝ) :
    rsOverlapTerm Q QHat = ∑ u : Fin (n + 1) → Bool, QHat u * Q u := rfl

/-- Entropy term ${\cal S}_n(\hat{\bm{{\cal Q}}}_n) = \ln \sum_{\tilde{\bm{x}}} \left(\prod_{a=0}^n
\phi(x^{(a)})\right) (\hat{\cal Q}_n(\tilde{\bm{x}}))^C$ (Eq. (87), l. 2100). -/
@[expose] noncomputable def rsEntropyTerm (θ : ℝ) (C : ℕ) {n : ℕ}
    (QHat : (Fin (n + 1) → Bool) → ℝ) : ℝ :=
  Real.log (∑ x : Fin (n + 1) → Bool,
    (∏ a : Fin (n + 1), if x a then θ else 1 - θ) * (QHat x) ^ C)

theorem rsEntropyTerm_def (θ : ℝ) (C : ℕ) {n : ℕ} (QHat : (Fin (n + 1) → Bool) → ℝ) :
    rsEntropyTerm θ C QHat =
      Real.log (∑ x : Fin (n + 1) → Bool,
        (∏ a : Fin (n + 1), if x a then θ else 1 - θ) * (QHat x) ^ C) := rfl

/-- Interaction energy term ${\cal E}_n(\bm{{\cal Q}}_n) = \frac{N^{K-1}}{K!}
\sum_{\tilde{\bm{u}}_1, \ldots, \tilde{\bm{u}}_K} \left(\prod_{\ell=1}^K
{\cal Q}_n(\tilde{\bm{u}}_\ell)\right) W_n(\{\tilde{\bm{u}}_\ell\})$
(Eq. (88), l. 2101). -/
@[expose] noncomputable def rsInteractionTerm (pTP pFP : ℝ) (N K : ℕ) {n : ℕ}
    (Q : (Fin (n + 1) → Bool) → ℝ) : ℝ :=
  rsInteractionPrefactor N K *
    ∑ u : Fin K → Fin (n + 1) → Bool,
      (∏ l : Fin K, Q (u l)) *
        ((∏ a : Fin (n + 1), if (∃ l : Fin K, u l a = true) then pTP else pFP) +
          (∏ a : Fin (n + 1), if (∃ l : Fin K, u l a = true) then 1 - pTP else 1 - pFP))

theorem rsInteractionTerm_def (pTP pFP : ℝ) (N K : ℕ) {n : ℕ} (Q : (Fin (n + 1) → Bool) → ℝ) :
    rsInteractionTerm pTP pFP N K Q =
      rsInteractionPrefactor N K *
        ∑ u : Fin K → Fin (n + 1) → Bool,
          (∏ l : Fin K, Q (u l)) *
            ((∏ a : Fin (n + 1), if (∃ l : Fin K, u l a = true) then pTP else pFP) +
              (∏ a : Fin (n + 1), if (∃ l : Fin K, u l a = true) then 1 - pTP else 1 - pFP)) :=
  rfl

/-- Replica-symmetric Bernoulli kernel $\prod_{a=1}^n \{(1 - \mu)(1 - u^{(a)}) + \mu u^{(a)}\}$. -/
@[expose] def rsReplicaBernoulliProd {n : ℕ} (mu : ℝ) (uRest : Fin n → Bool) : ℝ :=
  ∏ a : Fin n, if uRest a then mu else 1 - mu

theorem rsReplicaBernoulliProd_def {n : ℕ} (mu : ℝ) (uRest : Fin n → Bool) :
    rsReplicaBernoulliProd mu uRest = ∏ a : Fin n, if uRest a then mu else 1 - mu := rfl

/-- Replica-symmetric order parameter ansatz ${\cal Q}_n(\tilde{\bm{u}})$ (Eq. (43),
l. 885). -/
noncomputable def rsOrderParamQ (Qn rhon : ℝ) (pi0 pi1 : Measure ℝ) {n : ℕ}
    (u : Fin (n + 1) → Bool) : ℝ :=
  Qn * rsConjugateKernel rhon (u 0) *
    ∫ mu, rsReplicaBernoulliProd mu (Fin.tail u) ∂(if u 0 then pi1 else pi0)

theorem rsOrderParamQ_def (Qn rhon : ℝ) (pi0 pi1 : Measure ℝ) {n : ℕ}
    (u : Fin (n + 1) → Bool) :
    rsOrderParamQ Qn rhon pi0 pi1 u =
      Qn * rsConjugateKernel rhon (u 0) *
        ∫ mu, rsReplicaBernoulliProd mu (Fin.tail u) ∂(if u 0 then pi1 else pi0) := by rfl

/-- Replica-symmetric conjugate order parameter ansatz $\hat{\cal Q}_n(\tilde{\bm{u}})$
(Appendix C.1, ll. 2146--2155, with corrected `rsConjugateKernel`). -/
noncomputable def rsConjugateOrderParamQ (QHatn rhoHatn : ℝ) (piHat0 piHat1 : Measure ℝ) {n : ℕ}
    (u : Fin (n + 1) → Bool) : ℝ :=
  QHatn * rsConjugateKernel rhoHatn (u 0) *
    ∫ mHat, rsReplicaBernoulliProd mHat (Fin.tail u) ∂(if u 0 then piHat1 else piHat0)

theorem rsConjugateOrderParamQ_def (QHatn rhoHatn : ℝ) (piHat0 piHat1 : Measure ℝ) {n : ℕ}
    (u : Fin (n + 1) → Bool) :
    rsConjugateOrderParamQ QHatn rhoHatn piHat0 piHat1 u =
      QHatn * rsConjugateKernel rhoHatn (u 0) *
        ∫ mHat, rsReplicaBernoulliProd mHat (Fin.tail u) ∂(if u 0 then piHat1 else piHat0) := by rfl

end ReplicaOrderParameters

/-! ### 2. Exact Finite-`n` Replica-Symmetric Bernoulli-Mixture Reductions -/

section RsReductions

private lemma continuous_rsReplicaBernoulliProd {n : ℕ} (uRest : Fin n → Bool) :
    Continuous (fun mu : ℝ ↦ rsReplicaBernoulliProd mu uRest) := by
  unfold rsReplicaBernoulliProd
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    refine Continuous.mul ?_ ih
    cases uRest a
    · exact continuous_const.sub continuous_id
    · exact continuous_id

private lemma continuous_pi_prod {d n : ℕ} (u : Fin d → Fin n → Bool) :
    Continuous (fun m : Fin d → ℝ ↦ ∏ i : Fin d, rsReplicaBernoulliProd (m i) (u i)) := by
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((continuous_rsReplicaBernoulliProd (u i)).comp (continuous_apply i)).mul ih

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    calc ∏ x ∈ insert i s, f x
      _ = f i * ∏ x ∈ s, f x := Finset.prod_insert hi
      _ ≤ 1 * ∏ x ∈ s, f x :=
          mul_le_mul_of_nonneg_right (hf1 i (Finset.mem_insert_self i s))
            (Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
      _ = ∏ x ∈ s, f x := one_mul _
      _ ≤ 1 := ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
                   (fun j hj ↦ hf1 j (Finset.mem_insert_of_mem hj))

private lemma abs_rsReplicaBernoulliProd_le_one {n : ℕ} (uRest : Fin n → Bool) {mu : ℝ}
    (hmu : mu ∈ Set.Icc 0 1) :
    |rsReplicaBernoulliProd mu uRest| ≤ 1 := by
  unfold rsReplicaBernoulliProd
  rw [Finset.abs_prod]
  refine finset_prod_le_one Finset.univ (fun a _ ↦ abs_nonneg _) fun a _ ↦ ?_
  cases uRest a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith [hmu.1, hmu.2]
  · simp only [↓reduceIte]
    rw [abs_le]; constructor <;> linarith [hmu.1, hmu.2]

private lemma integrable_rsReplicaBernoulliProd {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (uRest : Fin n → Bool) :
    Integrable (fun x : ℝ ↦ rsReplicaBernoulliProd x uRest) μ := by
  refine Integrable.of_bound (continuous_rsReplicaBernoulliProd uRest).aestronglyMeasurable 1 ?_
  filter_upwards [ae_iff.mpr hμ] with x hx
  rw [Real.norm_eq_abs]
  exact abs_rsReplicaBernoulliProd_le_one uRest (by simpa using hx)

private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_local s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma ae_pi_mem_Icc {d : ℕ} (μ : Fin d → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (hμ : ∀ i, (μ i) (Set.Icc 0 1)ᶜ = 0) :
    ∀ᵐ x : Fin d → ℝ ∂(Measure.pi μ), ∀ i, x i ∈ Set.Icc 0 1 := by
  rw [ae_all_iff]
  intro i
  have hrect : {x : Fin d → ℝ | x i ∉ Set.Icc 0 1} =
      Set.pi Set.univ (fun j ↦ if j = i then (Set.Icc 0 1)ᶜ else Set.univ) := by
    ext x; simp
  rw [ae_iff, hrect, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hμ i]

private def piConsMeasurableEquiv (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) where
  toFun p := Fin.cons (α := fun _ ↦ ℝ) p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := Prod.ext rfl (by ext i; simp)
  right_inv x := Fin.cons_self_tail x
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro i
    induction i using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  measurable_invFun := by
    refine Measurable.prodMk (measurable_pi_apply 0) ?_
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply j.succ

private lemma measure_pi_succ_eq_map {d : ℕ} (μ : Fin (d + 1) → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] :
    Measure.pi μ = ((μ 0).prod (Measure.pi (Fin.tail μ))).map (piConsMeasurableEquiv d) := by
  have : ∀ j : Fin d, SigmaFinite (Fin.tail μ j) :=
    fun j ↦ inferInstanceAs (SigmaFinite (μ j.succ))
  refine Measure.pi_eq fun s hs ↦ ?_
  let e := piConsMeasurableEquiv d
  have hpre : e ⁻¹' (Set.pi Set.univ s) =
      (s 0) ×ˢ (Set.pi Set.univ (fun j : Fin d ↦ s j.succ)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      e, piConsMeasurableEquiv]
    constructor
    · intro h
      refine ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩
    · rintro ⟨h0, htail⟩ i
      exact Fin.cases (by simpa using h0) (fun j ↦ by simpa using htail j) i
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Measure.pi_pi, Fin.prod_univ_succ]
  rfl

private lemma prod_integral_eq_integral_pi_aux : ∀ {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : Fin d → ℝ → ℝ),
    (∀ i, Integrable (f i) (μ i)) →
    Integrable (fun xVec : Fin d → ℝ ↦ ∏ i : Fin d, f i (xVec i)) (Measure.pi μ) ∧
      (∏ i : Fin d, ∫ x, f i x ∂(μ i)) =
        ∫ xVec : Fin d → ℝ, (∏ i : Fin d, f i (xVec i)) ∂(Measure.pi μ)
  | 0, μ, _, f, _ => by
    refine ⟨?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact integrable_const 1
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, smul_eq_mul, mul_one]
      have hμ0 : (Measure.pi μ) Set.univ = 1 := measure_univ
      simp [Measure.real, hμ0]
  | d + 1, μ, _, f, hf => by
    have : ∀ j : Fin d, IsProbabilityMeasure (Fin.tail μ j) :=
      fun j ↦ inferInstanceAs (IsProbabilityMeasure (μ j.succ))
    have hf_tail : ∀ j : Fin d, Integrable (f j.succ) (Fin.tail μ j) := fun j ↦ hf j.succ
    obtain ⟨hih_int, hih_eq⟩ :=
      prod_integral_eq_integral_pi_aux (Fin.tail μ) (fun j ↦ f j.succ) hf_tail
    have hprod_int : Integrable
        (fun p : ℝ × (Fin d → ℝ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))
        ((μ 0).prod (Measure.pi (Fin.tail μ))) :=
      (hf 0).mul_prod hih_int
    let e := piConsMeasurableEquiv d
    have hmap : Measure.pi μ = ((μ 0).prod (Measure.pi (Fin.tail μ))).map e :=
      measure_pi_succ_eq_map μ
    have hcomp : (fun p : ℝ × (Fin d → ℝ) ↦ ∏ i : Fin (d + 1), f i ((e p) i)) =
        fun p : ℝ × (Fin d → ℝ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      ext p
      simp [e, piConsMeasurableEquiv, Fin.prod_univ_succ]
    refine ⟨?_, ?_⟩
    · rw [hmap, e.measurableEmbedding.integrable_map_iff]
      simpa [Function.comp_def, hcomp] using hprod_int
    · have hih_eq' : (∏ i : Fin d, ∫ x, f i.succ x ∂(μ i.succ)) =
          ∫ xVec : Fin d → ℝ, (∏ i : Fin d, f i.succ (xVec i)) ∂(Measure.pi (Fin.tail μ)) :=
        hih_eq
      rw [Fin.prod_univ_succ, hih_eq', hmap, e.measurableEmbedding.integral_map]
      simp_rw [hcomp]
      exact (integral_prod_mul (f 0)
        (fun xRest : Fin d → ℝ ↦ ∏ j : Fin d, f j.succ (xRest j))).symm

private lemma prod_integral_eq_integral_pi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : Fin d → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) (μ i)) :
    (∏ i : Fin d, ∫ x, f i x ∂(μ i)) =
      ∫ xVec : Fin d → ℝ, (∏ i : Fin d, f i (xVec i)) ∂(Measure.pi μ) :=
  (prod_integral_eq_integral_pi_aux μ f hf).2

private lemma bool_cons_sum {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (n + 1) → Bool) → α) :
    (∑ u : Fin (n + 1) → Bool, f u) =
      ∑ u0 : Bool, ∑ uRest : Fin n → Bool, f (Fin.cons u0 uRest) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun u ↦ (u 0, Fin.tail u)
      left_inv := fun p ↦ by simp
      right_inv := fun u ↦ Fin.cons_self_tail u }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

/-- Exact finite-`n` RS Bernoulli-mixture reduction of the overlap term
${\cal V}_n(\bm{{\cal Q}}_n, \hat{\bm{{\cal Q}}}_n)$ (Eq. (96), ll. 2180--2186). -/
theorem rsOverlapTerm_rsAnsatz {n : ℕ} (Qn QHatn rhon rhoHatn : ℝ)
    (pi0 pi1 piHat0 piHat1 : Measure ℝ)
    [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1]
    [IsProbabilityMeasure piHat0] [IsProbabilityMeasure piHat1]
    (hpi0 : pi0 (Set.Icc 0 1)ᶜ = 0) (hpi1 : pi1 (Set.Icc 0 1)ᶜ = 0)
    (hpiHat0 : piHat0 (Set.Icc 0 1)ᶜ = 0) (hpiHat1 : piHat1 (Set.Icc 0 1)ᶜ = 0) :
    rsOverlapTerm (rsOrderParamQ Qn rhon pi0 pi1 (n := n))
        (rsConjugateOrderParamQ QHatn rhoHatn piHat0 piHat1 (n := n)) =
      Qn * QHatn *
        (rhon * rhoHatn *
            ∫ p : ℝ × ℝ, ((1 - p.1) * (1 - p.2) + p.1 * p.2) ^ n ∂(pi1.prod piHat1) +
          (1 - rhon) * (1 - rhoHatn) *
            ∫ p : ℝ × ℝ, ((1 - p.1) * (1 - p.2) + p.1 * p.2) ^ n ∂(pi0.prod piHat0)) := by
  have hpair : ∀ (pi piHat : Measure ℝ), [IsProbabilityMeasure pi] →
      [IsProbabilityMeasure piHat] →
      pi (Set.Icc 0 1)ᶜ = 0 → piHat (Set.Icc 0 1)ᶜ = 0 →
      (∑ uRest : Fin n → Bool,
          (∫ mHat, rsReplicaBernoulliProd mHat uRest ∂piHat) *
            (∫ mu, rsReplicaBernoulliProd mu uRest ∂pi)) =
        ∫ p : ℝ × ℝ, ((1 - p.1) * (1 - p.2) + p.1 * p.2) ^ n ∂(pi.prod piHat) := by
    intro pi piHat _ _ hpi hpiHat
    have hmul : ∀ uRest : Fin n → Bool,
        (∫ mHat, rsReplicaBernoulliProd mHat uRest ∂piHat) *
            (∫ mu, rsReplicaBernoulliProd mu uRest ∂pi) =
          ∫ p : ℝ × ℝ,
            rsReplicaBernoulliProd p.1 uRest * rsReplicaBernoulliProd p.2 uRest ∂(pi.prod piHat) :=
      fun uRest ↦ by
        rw [mul_comm, integral_prod_mul (fun x ↦ rsReplicaBernoulliProd x uRest)
          (fun y ↦ rsReplicaBernoulliProd y uRest)]
    simp_rw [hmul]
    have hint : ∀ uRest : Fin n → Bool,
        Integrable (fun p : ℝ × ℝ ↦
          rsReplicaBernoulliProd p.1 uRest * rsReplicaBernoulliProd p.2 uRest) (pi.prod piHat) :=
      fun uRest ↦ (integrable_rsReplicaBernoulliProd pi hpi uRest).mul_prod
        (integrable_rsReplicaBernoulliProd piHat hpiHat uRest)
    rw [← integral_finset_sum_local Finset.univ (fun uRest _ ↦ hint uRest)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp_rw [rsReplicaBernoulliProd, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦
      (if b then p.1 else 1 - p.1) * (if b then p.2 else 1 - p.2)),
      Finset.prod_const, Finset.card_fin]
    congr 1
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [rsOverlapTerm_def, bool_cons_sum, Fintype.sum_bool]
  simp only [rsOrderParamQ, rsConjugateOrderParamQ, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
    Bool.false_eq_true, rsConjugateKernel_true, rsConjugateKernel_false]
  have h1 : (∑ uRest : Fin n → Bool,
      (QHatn * rhoHatn * ∫ mHat, rsReplicaBernoulliProd mHat uRest ∂piHat1) *
        (Qn * rhon * ∫ mu, rsReplicaBernoulliProd mu uRest ∂pi1)) =
      Qn * QHatn * (rhon * rhoHatn *
        ∫ p : ℝ × ℝ, ((1 - p.1) * (1 - p.2) + p.1 * p.2) ^ n ∂(pi1.prod piHat1)) := by
    have hterm : ∀ uRest : Fin n → Bool,
        (QHatn * rhoHatn * ∫ mHat, rsReplicaBernoulliProd mHat uRest ∂piHat1) *
          (Qn * rhon * ∫ mu, rsReplicaBernoulliProd mu uRest ∂pi1) =
        Qn * QHatn * (rhon * rhoHatn) *
          ((∫ mHat, rsReplicaBernoulliProd mHat uRest ∂piHat1) *
            (∫ mu, rsReplicaBernoulliProd mu uRest ∂pi1)) := fun _ ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, hpair pi1 piHat1 hpi1 hpiHat1]
    ring
  have h0 : (∑ uRest : Fin n → Bool,
      (QHatn * (1 - rhoHatn) * ∫ mHat, rsReplicaBernoulliProd mHat uRest ∂piHat0) *
        (Qn * (1 - rhon) * ∫ mu, rsReplicaBernoulliProd mu uRest ∂pi0)) =
      Qn * QHatn * ((1 - rhon) * (1 - rhoHatn) *
        ∫ p : ℝ × ℝ, ((1 - p.1) * (1 - p.2) + p.1 * p.2) ^ n ∂(pi0.prod piHat0)) := by
    have hterm : ∀ uRest : Fin n → Bool,
        (QHatn * (1 - rhoHatn) * ∫ mHat, rsReplicaBernoulliProd mHat uRest ∂piHat0) *
          (Qn * (1 - rhon) * ∫ mu, rsReplicaBernoulliProd mu uRest ∂pi0) =
        Qn * QHatn * ((1 - rhon) * (1 - rhoHatn)) *
          ((∫ mHat, rsReplicaBernoulliProd mHat uRest ∂piHat0) *
            (∫ mu, rsReplicaBernoulliProd mu uRest ∂pi0)) := fun _ ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, hpair pi0 piHat0 hpi0 hpiHat0]
    ring
  rw [h1, h0, ← mul_add]

/-- Exact finite-`n` RS Bernoulli-mixture reduction of the replicated prior-weighted moment sum
inside ${\cal S}_n(\hat{\bm{{\cal Q}}}_n)$. -/
theorem sum_rsConjugateOrderParamQ_pow_rsAnsatz (θ QHatn rhoHatn : ℝ) (C : ℕ) {n : ℕ}
    (piHat0 piHat1 : Measure ℝ) [IsProbabilityMeasure piHat0] [IsProbabilityMeasure piHat1]
    (hpiHat0 : piHat0 (Set.Icc 0 1)ᶜ = 0) (hpiHat1 : piHat1 (Set.Icc 0 1)ᶜ = 0) :
    (∑ x : Fin (n + 1) → Bool,
        (∏ a : Fin (n + 1), if x a then θ else 1 - θ) *
          (rsConjugateOrderParamQ QHatn rhoHatn piHat0 piHat1 x) ^ C) =
      QHatn ^ C *
        (θ * rhoHatn ^ C *
            ∫ mHat : Fin C → ℝ,
              ((1 - θ) * (∏ γ : Fin C, (1 - mHat γ)) + θ * ∏ γ : Fin C, mHat γ) ^ n
              ∂(Measure.pi fun _ : Fin C ↦ piHat1) +
          (1 - θ) * (1 - rhoHatn) ^ C *
            ∫ mHat : Fin C → ℝ,
              ((1 - θ) * (∏ γ : Fin C, (1 - mHat γ)) + θ * ∏ γ : Fin C, mHat γ) ^ n
              ∂(Measure.pi fun _ : Fin C ↦ piHat0)) := by
  have hbranch : ∀ (piHat : Measure ℝ), [IsProbabilityMeasure piHat] →
      piHat (Set.Icc 0 1)ᶜ = 0 →
      (∑ xRest : Fin n → Bool,
          (∏ a : Fin n, if xRest a then θ else 1 - θ) *
            (∫ mHat, rsReplicaBernoulliProd mHat xRest ∂piHat) ^ C) =
        ∫ mHat : Fin C → ℝ,
          ((1 - θ) * (∏ γ : Fin C, (1 - mHat γ)) + θ * ∏ γ : Fin C, mHat γ) ^ n
          ∂(Measure.pi fun _ : Fin C ↦ piHat) := by
    intro piHat _ hpiHat
    have hpow : ∀ xRest : Fin n → Bool,
        (∫ mHat, rsReplicaBernoulliProd mHat xRest ∂piHat) ^ C =
          ∫ mHatVec : Fin C → ℝ,
            (∏ γ : Fin C, rsReplicaBernoulliProd (mHatVec γ) xRest)
            ∂(Measure.pi fun _ : Fin C ↦ piHat) := fun xRest ↦ by
      conv_lhs => rw [← Finset.card_fin C, ← Finset.prod_const]
      exact prod_integral_eq_integral_pi (fun _ : Fin C ↦ piHat)
        (fun _ mHat ↦ rsReplicaBernoulliProd mHat xRest)
        (fun _ ↦ integrable_rsReplicaBernoulliProd piHat hpiHat xRest)
    simp_rw [hpow, ← integral_const_mul]
    have hint : ∀ xRest : Fin n → Bool,
        Integrable (fun mHatVec : Fin C → ℝ ↦
          (∏ a : Fin n, if xRest a then θ else 1 - θ) *
            ∏ γ : Fin C, rsReplicaBernoulliProd (mHatVec γ) xRest)
          (Measure.pi fun _ : Fin C ↦ piHat) := fun xRest ↦ by
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound ?_ 1 ?_
      · exact (continuous_pi_prod (fun _ : Fin C ↦ xRest)).aestronglyMeasurable
      · filter_upwards [ae_pi_mem_Icc (fun _ : Fin C ↦ piHat) (fun _ ↦ hpiHat)] with mHatVec hm
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact finset_prod_le_one Finset.univ (fun _ _ ↦ abs_nonneg _)
          (fun γ _ ↦ abs_rsReplicaBernoulliProd_le_one xRest (hm γ))
    rw [← integral_finset_sum_local Finset.univ (fun xRest _ ↦ hint xRest)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun mHatVec ↦ ?_)
    have hswap : ∀ xRest : Fin n → Bool,
        (∏ a : Fin n, if xRest a then θ else 1 - θ) *
            (∏ γ : Fin C, rsReplicaBernoulliProd (mHatVec γ) xRest) =
          ∏ a : Fin n, (if xRest a then θ * ∏ γ : Fin C, mHatVec γ
            else (1 - θ) * ∏ γ : Fin C, (1 - mHatVec γ)) := fun xRest ↦ by
      simp_rw [rsReplicaBernoulliProd]
      rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      cases hxa : xRest a <;> simp
    simp_rw [hswap]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦
      if b then θ * ∏ γ : Fin C, mHatVec γ else (1 - θ) * ∏ γ : Fin C, (1 - mHatVec γ)),
      Finset.prod_const, Finset.card_fin]
    congr 1
    rw [Fintype.sum_bool]
    simp [add_comm]
  rw [bool_cons_sum, Fintype.sum_bool]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, rsConjugateOrderParamQ,
    Fin.tail_cons, ↓reduceIte, Bool.false_eq_true, rsConjugateKernel_true, rsConjugateKernel_false]
  have h1 : (∑ xRest : Fin n → Bool,
      (θ * ∏ a : Fin n, if xRest a then θ else 1 - θ) *
        (QHatn * rhoHatn * ∫ mHat, rsReplicaBernoulliProd mHat xRest ∂piHat1) ^ C) =
      QHatn ^ C * (θ * rhoHatn ^ C *
        ∫ mHat : Fin C → ℝ,
          ((1 - θ) * (∏ γ : Fin C, (1 - mHat γ)) + θ * ∏ γ : Fin C, mHat γ) ^ n
          ∂(Measure.pi fun _ : Fin C ↦ piHat1)) := by
    have hterm : ∀ xRest : Fin n → Bool,
        (θ * ∏ a : Fin n, if xRest a then θ else 1 - θ) *
          (QHatn * rhoHatn * ∫ mHat, rsReplicaBernoulliProd mHat xRest ∂piHat1) ^ C =
        (QHatn ^ C * (θ * rhoHatn ^ C)) *
          ((∏ a : Fin n, if xRest a then θ else 1 - θ) *
            (∫ mHat, rsReplicaBernoulliProd mHat xRest ∂piHat1) ^ C) := fun xRest ↦ by
      rw [mul_pow, mul_pow]; ring
    simp_rw [hterm, ← Finset.mul_sum, hbranch piHat1 hpiHat1]
    ring
  have h0 : (∑ xRest : Fin n → Bool,
      ((1 - θ) * ∏ a : Fin n, if xRest a then θ else 1 - θ) *
        (QHatn * (1 - rhoHatn) * ∫ mHat, rsReplicaBernoulliProd mHat xRest ∂piHat0) ^ C) =
      QHatn ^ C * ((1 - θ) * (1 - rhoHatn) ^ C *
        ∫ mHat : Fin C → ℝ,
          ((1 - θ) * (∏ γ : Fin C, (1 - mHat γ)) + θ * ∏ γ : Fin C, mHat γ) ^ n
          ∂(Measure.pi fun _ : Fin C ↦ piHat0)) := by
    have hterm : ∀ xRest : Fin n → Bool,
        ((1 - θ) * ∏ a : Fin n, if xRest a then θ else 1 - θ) *
          (QHatn * (1 - rhoHatn) * ∫ mHat, rsReplicaBernoulliProd mHat xRest ∂piHat0) ^ C =
        (QHatn ^ C * ((1 - θ) * (1 - rhoHatn) ^ C)) *
          ((∏ a : Fin n, if xRest a then θ else 1 - θ) *
            (∫ mHat, rsReplicaBernoulliProd mHat xRest ∂piHat0) ^ C) := fun xRest ↦ by
      rw [mul_pow, mul_pow]; ring
    simp_rw [hterm, ← Finset.mul_sum, hbranch piHat0 hpiHat0]
    ring
  rw [h1, h0, ← mul_add]

/-- Exact finite-`n` RS Bernoulli-mixture reduction of the entropy term ${\cal S}_n$
(Eq. (95), ll. 2171--2179). -/
theorem rsEntropyTerm_rsAnsatz (θ QHatn rhoHatn : ℝ) (C : ℕ) {n : ℕ}
    (piHat0 piHat1 : Measure ℝ) [IsProbabilityMeasure piHat0] [IsProbabilityMeasure piHat1]
    (hQHat : 0 < QHatn)
    (hpos : 0 < θ * rhoHatn ^ C *
        ∫ mHat : Fin C → ℝ,
          ((1 - θ) * (∏ γ : Fin C, (1 - mHat γ)) + θ * ∏ γ : Fin C, mHat γ) ^ n
          ∂(Measure.pi fun _ : Fin C ↦ piHat1) +
      (1 - θ) * (1 - rhoHatn) ^ C *
        ∫ mHat : Fin C → ℝ,
          ((1 - θ) * (∏ γ : Fin C, (1 - mHat γ)) + θ * ∏ γ : Fin C, mHat γ) ^ n
          ∂(Measure.pi fun _ : Fin C ↦ piHat0))
    (hpiHat0 : piHat0 (Set.Icc 0 1)ᶜ = 0) (hpiHat1 : piHat1 (Set.Icc 0 1)ᶜ = 0) :
    rsEntropyTerm θ C (rsConjugateOrderParamQ QHatn rhoHatn piHat0 piHat1 (n := n)) =
      (C : ℝ) * Real.log QHatn +
        Real.log (θ * rhoHatn ^ C *
            ∫ mHat : Fin C → ℝ,
              ((1 - θ) * (∏ γ : Fin C, (1 - mHat γ)) + θ * ∏ γ : Fin C, mHat γ) ^ n
              ∂(Measure.pi fun _ : Fin C ↦ piHat1) +
          (1 - θ) * (1 - rhoHatn) ^ C *
            ∫ mHat : Fin C → ℝ,
              ((1 - θ) * (∏ γ : Fin C, (1 - mHat γ)) + θ * ∏ γ : Fin C, mHat γ) ^ n
              ∂(Measure.pi fun _ : Fin C ↦ piHat0)) := by
  rw [rsEntropyTerm_def, sum_rsConjugateOrderParamQ_pow_rsAnsatz θ QHatn rhoHatn C piHat0 piHat1
    hpiHat0 hpiHat1, Real.log_mul (pow_pos hQHat C).ne' hpos.ne', Real.log_pow]

/-- Exact finite-`n` RS Bernoulli-mixture reduction of the interaction term ${\cal E}_n$
(Eq. (97), ll. 2187--2199, with restored prefactor `rsInteractionPrefactor N K` and
outer summation bracket). -/
theorem rsInteractionTerm_rsAnsatz (pTP pFP Qn rhon : ℝ) (N K : ℕ) {n : ℕ}
    (pi0 pi1 : Measure ℝ) [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1]
    (hpi0 : pi0 (Set.Icc 0 1)ᶜ = 0) (hpi1 : pi1 (Set.Icc 0 1)ᶜ = 0) :
    rsInteractionTerm pTP pFP N K (rsOrderParamQ Qn rhon pi0 pi1 (n := n)) =
      rsInteractionPrefactor N K * Qn ^ K *
        ∑ u0 : Fin K → Bool,
          ((∏ l : Fin K, rsConjugateKernel rhon (u0 l)) *
            ∫ mu : Fin K → ℝ,
              (pTP * (pTP * (1 - ∏ l : Fin K, (1 - mu l)) +
                  pFP * ∏ l : Fin K, (1 - mu l)) ^ n +
                (1 - pTP) * ((1 - pTP) * (1 - ∏ l : Fin K, (1 - mu l)) +
                  (1 - pFP) * ∏ l : Fin K, (1 - mu l)) ^ n)
              ∂(Measure.pi fun l : Fin K ↦ if u0 l then pi1 else pi0) -
          (if ∀ l : Fin K, u0 l = false then
            (1 - rhon) ^ K * (pTP - pFP) *
              ∫ mu : Fin K → ℝ,
                ((pTP * (1 - ∏ l : Fin K, (1 - mu l)) +
                    pFP * ∏ l : Fin K, (1 - mu l)) ^ n -
                  ((1 - pTP) * (1 - ∏ l : Fin K, (1 - mu l)) +
                    (1 - pFP) * ∏ l : Fin K, (1 - mu l)) ^ n)
                ∂(Measure.pi fun _ : Fin K ↦ pi0)
          else 0)) := by
  let e : (Fin K → Bool) × (Fin K → Fin n → Bool) ≃ (Fin K → Fin (n + 1) → Bool) :=
    { toFun := fun p l ↦ Fin.cons (p.1 l) (p.2 l)
      invFun := fun u ↦ (fun l ↦ u l 0, fun l ↦ Fin.tail (u l))
      left_inv := fun p ↦ Prod.ext rfl (by ext l a; rfl)
      right_inv := fun u ↦ by ext l a; exact congrFun (Fin.cons_self_tail (u l)) a }
  let eRest : (Fin n → Fin K → Bool) ≃ (Fin K → Fin n → Bool) :=
    Equiv.piComm (fun _ _ ↦ Bool)
  have hbernoulli : ∀ (mu : Fin K → ℝ) (α β : ℝ),
      (∑ v : Fin K → Bool,
          (∏ l : Fin K, if v l then mu l else 1 - mu l) *
            (if ∃ l : Fin K, v l = true then α else β)) =
        α * (1 - ∏ l : Fin K, (1 - mu l)) + β * ∏ l : Fin K, (1 - mu l) := by
    intro mu α β
    have hsum1 : (∑ v : Fin K → Bool, ∏ l : Fin K, if v l then mu l else 1 - mu l) = 1 := by
      rw [← Fintype.prod_sum (fun (l : Fin K) (b : Bool) ↦ if b then mu l else 1 - mu l)]
      refine Finset.prod_eq_one fun l _ ↦ ?_
      rw [Fintype.sum_bool]; simp
    have hsplit : ∀ v : Fin K → Bool,
        (∏ l : Fin K, if v l then mu l else 1 - mu l) *
            (if ∃ l : Fin K, v l = true then α else β) =
          α * (∏ l : Fin K, if v l then mu l else 1 - mu l) -
            (if v = fun _ ↦ false then (α - β) * ∏ l : Fin K, (1 - mu l) else 0) := by
      intro v
      by_cases hv : ∃ l : Fin K, v l = true
      · have hne : v ≠ (fun _ ↦ false) := by
          intro h0; obtain ⟨l, hl⟩ := hv; simp [h0] at hl
        simp [hv, hne]; ring
      · have heq : v = (fun _ ↦ false) := by
          ext l; cases hvl : v l
          · rfl
          · exfalso; exact hv ⟨l, hvl⟩
        subst heq
        simp only [Bool.false_eq_true, exists_false, ↓reduceIte]
        ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hinner : ∀ u0 : Fin K → Bool,
      (∑ uRest : Fin K → Fin n → Bool,
          (∏ l : Fin K, rsOrderParamQ Qn rhon pi0 pi1 (e (u0, uRest) l)) *
            ((∏ a : Fin (n + 1), if ∃ l : Fin K, e (u0, uRest) l a = true then pTP else pFP) +
              (∏ a : Fin (n + 1),
                if ∃ l : Fin K, e (u0, uRest) l a = true then 1 - pTP else 1 - pFP))) =
        Qn ^ K *
          ((∏ l : Fin K, rsConjugateKernel rhon (u0 l)) *
            ∫ mu : Fin K → ℝ,
              (pTP * (pTP * (1 - ∏ l : Fin K, (1 - mu l)) +
                  pFP * ∏ l : Fin K, (1 - mu l)) ^ n +
                (1 - pTP) * ((1 - pTP) * (1 - ∏ l : Fin K, (1 - mu l)) +
                  (1 - pFP) * ∏ l : Fin K, (1 - mu l)) ^ n)
              ∂(Measure.pi fun l : Fin K ↦ if u0 l then pi1 else pi0) -
          (if ∀ l : Fin K, u0 l = false then
            (1 - rhon) ^ K * (pTP - pFP) *
              ∫ mu : Fin K → ℝ,
                ((pTP * (1 - ∏ l : Fin K, (1 - mu l)) +
                    pFP * ∏ l : Fin K, (1 - mu l)) ^ n -
                  ((1 - pTP) * (1 - ∏ l : Fin K, (1 - mu l)) +
                    (1 - pFP) * ∏ l : Fin K, (1 - mu l)) ^ n)
                ∂(Measure.pi fun _ : Fin K ↦ pi0)
          else 0)) := by
    intro u0
    let μu : Fin K → Measure ℝ := fun l ↦ if u0 l then pi1 else pi0
    have : ∀ l, IsProbabilityMeasure (μu l) := fun l ↦ by
      dsimp [μu]; cases u0 l <;> infer_instance
    have hμu : ∀ l, (μu l) (Set.Icc 0 1)ᶜ = 0 := fun l ↦ by
      dsimp [μu]; cases u0 l <;> [exact hpi0; exact hpi1]
    have hprod_eq : ∀ uRest : Fin K → Fin n → Bool,
        (∏ l : Fin K, rsOrderParamQ Qn rhon pi0 pi1 (e (u0, uRest) l)) =
          Qn ^ K * (∏ l : Fin K, rsConjugateKernel rhon (u0 l)) *
            ∫ mu : Fin K → ℝ, (∏ l : Fin K, rsReplicaBernoulliProd (mu l) (uRest l))
              ∂(Measure.pi μu) := by
      intro uRest
      have hterm : ∀ l : Fin K,
          rsOrderParamQ Qn rhon pi0 pi1 (e (u0, uRest) l) =
            (Qn * rsConjugateKernel rhon (u0 l)) *
              ∫ mu, rsReplicaBernoulliProd mu (uRest l) ∂(μu l) := fun l ↦ by
        simp [rsOrderParamQ, e, μu]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [prod_integral_eq_integral_pi μu (fun l mu ↦ rsReplicaBernoulliProd mu (uRest l))
        (fun l ↦ integrable_rsReplicaBernoulliProd (μu l) (hμu l) (uRest l))]
    have hsum_term : ∀ (p0 p1 β : ℝ),
        (∑ uRest : Fin K → Fin n → Bool,
            (∫ mu : Fin K → ℝ, (∏ l : Fin K, rsReplicaBernoulliProd (mu l) (uRest l))
              ∂(Measure.pi μu)) *
              (p0 * ∏ a : Fin n, if ∃ l : Fin K, uRest l a = true then p1 else β)) =
          p0 * ∫ mu : Fin K → ℝ,
            ((p1 * (1 - ∏ l : Fin K, (1 - mu l)) + β * ∏ l : Fin K, (1 - mu l)) ^ n)
            ∂(Measure.pi μu) := by
      intro p0 p1 β
      have hint : ∀ uRest : Fin K → Fin n → Bool,
          Integrable (fun mu : Fin K → ℝ ↦
            (∏ l : Fin K, rsReplicaBernoulliProd (mu l) (uRest l)) *
              (p0 * ∏ a : Fin n, if ∃ l : Fin K, uRest l a = true then p1 else β))
            (Measure.pi μu) := fun uRest ↦ by
        refine Integrable.mul_const ?_ _
        refine Integrable.of_bound ?_ 1 ?_
        · exact (continuous_pi_prod uRest).aestronglyMeasurable
        · filter_upwards [ae_pi_mem_Icc μu hμu] with mu hmu
          rw [Real.norm_eq_abs, Finset.abs_prod]
          exact finset_prod_le_one Finset.univ (fun _ _ ↦ abs_nonneg _)
            (fun l _ ↦ abs_rsReplicaBernoulliProd_le_one (uRest l) (hmu l))
      have hmul_int : ∀ uRest : Fin K → Fin n → Bool,
          (∫ mu : Fin K → ℝ, (∏ l : Fin K, rsReplicaBernoulliProd (mu l) (uRest l))
              ∂(Measure.pi μu)) *
              (p0 * ∏ a : Fin n, if ∃ l : Fin K, uRest l a = true then p1 else β) =
            ∫ mu : Fin K → ℝ,
              (∏ l : Fin K, rsReplicaBernoulliProd (mu l) (uRest l)) *
                (p0 * ∏ a : Fin n, if ∃ l : Fin K, uRest l a = true then p1 else β)
              ∂(Measure.pi μu) := fun uRest ↦ (integral_mul_const _ _).symm
      simp_rw [hmul_int]
      rw [← integral_finset_sum_local Finset.univ (fun uRest _ ↦ hint uRest)]
      have hcomm : ∀ (f : (Fin K → Fin n → Bool) → ℝ),
          (∑ uRest : Fin K → Fin n → Bool, f uRest) =
            ∑ v : Fin n → Fin K → Bool, f (eRest v) :=
        fun f ↦ (Equiv.sum_comp eRest f).symm
      have hinteg_eq : ∀ mu : Fin K → ℝ,
          (∑ uRest : Fin K → Fin n → Bool,
            (∏ l : Fin K, rsReplicaBernoulliProd (mu l) (uRest l)) *
              (p0 * ∏ a : Fin n, if ∃ l : Fin K, uRest l a = true then p1 else β)) =
            p0 * (p1 * (1 - ∏ l : Fin K, (1 - mu l)) + β * ∏ l : Fin K, (1 - mu l)) ^ n := by
        intro mu
        rw [hcomm]
        have hfac : ∀ v : Fin n → Fin K → Bool,
            (∏ l : Fin K, rsReplicaBernoulliProd (mu l) (eRest v l)) *
              (p0 * ∏ a : Fin n, if ∃ l : Fin K, eRest v l a = true then p1 else β) =
            p0 * ∏ a : Fin n,
              ((∏ l : Fin K, if v a l then mu l else 1 - mu l) *
                (if ∃ l : Fin K, v a l = true then p1 else β)) := fun v ↦ by
          simp_rw [rsReplicaBernoulliProd, eRest, Equiv.piComm_apply]
          rw [Finset.prod_comm, Finset.prod_mul_distrib]
          ring
        simp_rw [hfac, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun (_ : Fin n) (w : Fin K → Bool) ↦
          (∏ l : Fin K, if w l then mu l else 1 - mu l) *
            (if ∃ l : Fin K, w l = true then p1 else β))]
        simp_rw [hbernoulli, Finset.prod_const, Finset.card_fin]
      simp_rw [hinteg_eq, integral_const_mul]
    have hsplit_uRest : (∑ uRest : Fin K → Fin n → Bool,
        (∏ l : Fin K, rsOrderParamQ Qn rhon pi0 pi1 (e (u0, uRest) l)) *
          ((∏ a : Fin (n + 1), if ∃ l : Fin K, e (u0, uRest) l a = true then pTP else pFP) +
            (∏ a : Fin (n + 1),
              if ∃ l : Fin K, e (u0, uRest) l a = true then 1 - pTP else 1 - pFP))) =
        Qn ^ K * (∏ l : Fin K, rsConjugateKernel rhon (u0 l)) *
          ((if ∃ l : Fin K, u0 l = true then pTP else pFP) *
              ∫ mu : Fin K → ℝ,
                (pTP * (1 - ∏ l : Fin K, (1 - mu l)) + pFP * ∏ l : Fin K, (1 - mu l)) ^ n
                ∂(Measure.pi μu) +
            (if ∃ l : Fin K, u0 l = true then 1 - pTP else 1 - pFP) *
              ∫ mu : Fin K → ℝ,
                ((1 - pTP) * (1 - ∏ l : Fin K, (1 - mu l)) +
                  (1 - pFP) * ∏ l : Fin K, (1 - mu l)) ^ n ∂(Measure.pi μu)) := by
      have hrew : ∀ uRest : Fin K → Fin n → Bool,
          (∏ l : Fin K, rsOrderParamQ Qn rhon pi0 pi1 (e (u0, uRest) l)) *
            ((∏ a : Fin (n + 1), if ∃ l : Fin K, e (u0, uRest) l a = true then pTP else pFP) +
              (∏ a : Fin (n + 1),
                if ∃ l : Fin K, e (u0, uRest) l a = true then 1 - pTP else 1 - pFP)) =
          Qn ^ K * (∏ l : Fin K, rsConjugateKernel rhon (u0 l)) *
            ((∫ mu : Fin K → ℝ, (∏ l : Fin K, rsReplicaBernoulliProd (mu l) (uRest l))
                ∂(Measure.pi μu)) *
              ((if ∃ l : Fin K, u0 l = true then pTP else pFP) *
                ∏ a : Fin n, if ∃ l : Fin K, uRest l a = true then pTP else pFP) +
             (∫ mu : Fin K → ℝ, (∏ l : Fin K, rsReplicaBernoulliProd (mu l) (uRest l))
                ∂(Measure.pi μu)) *
              ((if ∃ l : Fin K, u0 l = true then 1 - pTP else 1 - pFP) *
                ∏ a : Fin n, if ∃ l : Fin K, uRest l a = true then 1 - pTP else 1 - pFP)) := by
        intro uRest
        rw [hprod_eq uRest]
        have h0 : ∀ α β : ℝ,
            (∏ a : Fin (n + 1), if ∃ l : Fin K, e (u0, uRest) l a = true then α else β) =
              (if ∃ l : Fin K, u0 l = true then α else β) *
                ∏ a : Fin n, if ∃ l : Fin K, uRest l a = true then α else β := fun α β ↦ by
          rw [Fin.prod_univ_succ]
          rfl
        rw [h0 pTP pFP, h0 (1 - pTP) (1 - pFP)]
        ring
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hsum_term (if ∃ l : Fin K, u0 l = true then pTP else pFP) pTP pFP,
        hsum_term (if ∃ l : Fin K, u0 l = true then 1 - pTP else 1 - pFP) (1 - pTP) (1 - pFP)]
    have hint_comb : ∀ a b : ℝ,
        Integrable (fun mu : Fin K → ℝ ↦
          (a * (1 - ∏ l : Fin K, (1 - mu l)) + b * ∏ l : Fin K, (1 - mu l)) ^ n)
          (Measure.pi μu) := fun a b ↦ by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        ((max |a| |b|) ^ n) ?_
      filter_upwards [ae_pi_mem_Icc μu hμu] with mu hmu
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
      have hq : ∏ l : Fin K, (1 - mu l) ∈ Set.Icc 0 1 :=
        ⟨Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (hmu l).2,
         finset_prod_le_one Finset.univ (fun l _ ↦ sub_nonneg.mpr (hmu l).2)
           (fun l _ ↦ sub_le_self 1 (hmu l).1)⟩
      calc |a * (1 - ∏ l : Fin K, (1 - mu l)) + b * ∏ l : Fin K, (1 - mu l)|
        _ ≤ |a * (1 - ∏ l : Fin K, (1 - mu l))| + |b * ∏ l : Fin K, (1 - mu l)| :=
            abs_add_le _ _
        _ = |a| * (1 - ∏ l : Fin K, (1 - mu l)) + |b| * ∏ l : Fin K, (1 - mu l) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq.2), abs_of_nonneg hq.1]
        _ ≤ max |a| |b| * (1 - ∏ l : Fin K, (1 - mu l)) + max |a| |b| * ∏ l : Fin K, (1 - mu l) :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hq.2))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.1)
        _ = max |a| |b| := by ring
    have hint1 := hint_comb pTP pFP
    have hint2 := hint_comb (1 - pTP) (1 - pFP)
    have hadd_int : (∫ mu : Fin K → ℝ,
          (pTP * (pTP * (1 - ∏ l : Fin K, (1 - mu l)) + pFP * ∏ l : Fin K, (1 - mu l)) ^ n +
            (1 - pTP) * ((1 - pTP) * (1 - ∏ l : Fin K, (1 - mu l)) +
              (1 - pFP) * ∏ l : Fin K, (1 - mu l)) ^ n) ∂(Measure.pi μu)) =
        pTP * ∫ mu : Fin K → ℝ,
          (pTP * (1 - ∏ l : Fin K, (1 - mu l)) + pFP * ∏ l : Fin K, (1 - mu l)) ^ n
          ∂(Measure.pi μu) +
        (1 - pTP) * ∫ mu : Fin K → ℝ,
          ((1 - pTP) * (1 - ∏ l : Fin K, (1 - mu l)) + (1 - pFP) * ∏ l : Fin K, (1 - mu l)) ^ n
          ∂(Measure.pi μu) := by
      rw [integral_add (hint1.const_mul pTP) (hint2.const_mul (1 - pTP)),
        integral_const_mul, integral_const_mul]
    rw [hsplit_uRest, mul_assoc (Qn ^ K)]
    congr 1
    change _ = (∏ l : Fin K, rsConjugateKernel rhon (u0 l)) *
        (∫ mu : Fin K → ℝ, _ ∂(Measure.pi μu)) - _
    rw [hadd_int]
    by_cases hu0 : ∀ l : Fin K, u0 l = false
    · have hnot : ¬ ∃ l : Fin K, u0 l = true := by
        rintro ⟨l, hl⟩; simp [hu0 l] at hl
      have hμu0 : μu = fun _ : Fin K ↦ pi0 := by
        ext l; simp [μu, hu0 l]
      have hkern : (∏ l : Fin K, rsConjugateKernel rhon (u0 l)) = (1 - rhon) ^ K := by
        simp [hu0, Finset.prod_const]
      rw [hkern]
      simp only [eq_false hnot, eq_true hu0, ↓reduceIte]
      have hsub : (∫ mu : Fin K → ℝ,
            ((pTP * (1 - ∏ l : Fin K, (1 - mu l)) + pFP * ∏ l : Fin K, (1 - mu l)) ^ n -
              ((1 - pTP) * (1 - ∏ l : Fin K, (1 - mu l)) +
                (1 - pFP) * ∏ l : Fin K, (1 - mu l)) ^ n)
            ∂(Measure.pi fun _ : Fin K ↦ pi0)) =
          (∫ mu : Fin K → ℝ,
            (pTP * (1 - ∏ l : Fin K, (1 - mu l)) + pFP * ∏ l : Fin K, (1 - mu l)) ^ n
            ∂(Measure.pi μu)) -
          ∫ mu : Fin K → ℝ,
            ((1 - pTP) * (1 - ∏ l : Fin K, (1 - mu l)) + (1 - pFP) * ∏ l : Fin K, (1 - mu l)) ^ n
            ∂(Measure.pi μu) := by
        rw [← hμu0]
        exact integral_sub hint1 hint2
      rw [hsub]
      ring
    · have hex : ∃ l : Fin K, u0 l = true := by
        by_contra hnone
        apply hu0; intro l
        cases hl : u0 l
        · rfl
        · exfalso; exact hnone ⟨l, hl⟩
      simp only [eq_true hex, eq_false hu0, ↓reduceIte, sub_zero]
  rw [rsInteractionTerm_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [hinner, ← Finset.mul_sum]
  ring

end RsReductions

/-! ### 3. Zero-Replica (`n = 0`) Normalization Saddle-Point Stationarity -/

section ZeroReplicaSaddlePoint

/-- Zero-replica ($n = 0$) saddle-point action $\frac{1}{N} \log {\cal D}$ as a function of
$(Q_0, \hat{Q}_0, \rho_0, \hat{\rho}_0)$ (Appendix C.1, ll. 2215--2219). -/
noncomputable def replicaNormAction (θ : ℝ) (N K C : ℕ) (Q0 QHat0 rho0 rhoHat0 : ℝ) : ℝ :=
  Real.log (QHat0 ^ C * ((1 - θ) * (1 - rhoHat0) ^ C + θ * rhoHat0 ^ C)) -
    Q0 * QHat0 * ((1 - rho0) * (1 - rhoHat0) + rho0 * rhoHat0) +
    rsInteractionPrefactor N K * Q0 ^ K

theorem replicaNormAction_def (θ : ℝ) (N K C : ℕ) (Q0 QHat0 rho0 rhoHat0 : ℝ) :
    replicaNormAction θ N K C Q0 QHat0 rho0 rhoHat0 =
      Real.log (QHat0 ^ C * ((1 - θ) * (1 - rhoHat0) ^ C + θ * rhoHat0 ^ C)) -
        Q0 * QHat0 * ((1 - rho0) * (1 - rhoHat0) + rho0 * rhoHat0) +
        rsInteractionPrefactor N K * Q0 ^ K := by rfl

/-- Exact $n = 0$ saddle-point value $Q_0 = \left(\frac{C (K - 1)!}{N^{K - 1}}\right)^{1 / K}$
(Eq. (99), l. 2223). -/
noncomputable def saddleQ0 (N K C : ℕ) : ℝ :=
  ((C : ℝ) * ((K - 1).factorial : ℝ) / (N : ℝ) ^ (K - 1)) ^ ((1 : ℝ) / (K : ℝ))

theorem saddleQ0_def (N K C : ℕ) :
    saddleQ0 N K C =
      ((C : ℝ) * ((K - 1).factorial : ℝ) / (N : ℝ) ^ (K - 1)) ^ ((1 : ℝ) / (K : ℝ)) := by rfl

/-- Exact $n = 0$ saddle-point value $\hat{Q}_0 = \frac{2 C}{Q_0}$ (Eq. (100), l. 2224). -/
noncomputable def saddleQHat0 (N K C : ℕ) : ℝ :=
  2 * (C : ℝ) / saddleQ0 N K C

theorem saddleQHat0_def (N K C : ℕ) :
    saddleQHat0 N K C = 2 * (C : ℝ) / saddleQ0 N K C := by rfl

theorem saddleQ0_pos {N K C : ℕ} (hN : 0 < N) (hC : 0 < C) :
    0 < saddleQ0 N K C := by
  rw [saddleQ0]
  refine Real.rpow_pos_of_pos ?_ _
  positivity

theorem saddleQHat0_pos {N K C : ℕ} (hN : 0 < N) (hC : 0 < C) :
    0 < saddleQHat0 N K C :=
  div_pos (by positivity) (saddleQ0_pos hN hC)

theorem saddleQ0_pow {N K C : ℕ} (hN : 0 < N) (hK : 0 < K) (hC : 0 < C) :
    saddleQ0 N K C ^ K = (C : ℝ) * ((K - 1).factorial : ℝ) / (N : ℝ) ^ (K - 1) := by
  rw [saddleQ0, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel
    (Nat.cast_ne_zero.mpr hK.ne'), Real.rpow_one]

/-- Stationarity $\frac{\partial}{\partial Q_0} \psi_0 = 0$ at
$(Q_0, \hat{Q}_0, \theta, 1 / 2)$ (Eq. (99), l. 2223). -/
theorem hasDerivAt_replicaNormAction_Q0 (θ : ℝ) {N K C : ℕ} (hN : 0 < N) (hK : 0 < K)
    (hC : 0 < C) :
    HasDerivAt (fun Q0 ↦ replicaNormAction θ N K C Q0 (saddleQHat0 N K C) θ (1 / 2)) 0
      (saddleQ0 N K C) := by
  simp only [replicaNormAction]
  have hQ0 : 0 < saddleQ0 N K C := saddleQ0_pos hN hC
  have hpow : HasDerivAt (fun Q0 : ℝ ↦ Q0 ^ K) ((K : ℝ) * saddleQ0 N K C ^ (K - 1))
      (saddleQ0 N K C) := hasDerivAt_pow K (saddleQ0 N K C)
  have hlin : HasDerivAt
      (fun Q0 : ℝ ↦
        Real.log (saddleQHat0 N K C ^ C * ((1 - θ) * (1 - 1 / 2) ^ C + θ * (1 / 2) ^ C)) -
          Q0 * saddleQHat0 N K C * ((1 - θ) * (1 - 1 / 2) + θ * (1 / 2)))
      (-(saddleQHat0 N K C * ((1 - θ) * (1 - 1 / 2) + θ * (1 / 2)))) (saddleQ0 N K C) := by
    have hq : HasDerivAt
        (fun Q0 : ℝ ↦ Q0 * saddleQHat0 N K C * ((1 - θ) * (1 - 1 / 2) + θ * (1 / 2)))
        (1 * saddleQHat0 N K C * ((1 - θ) * (1 - 1 / 2) + θ * (1 / 2))) (saddleQ0 N K C) :=
      ((hasDerivAt_id (saddleQ0 N K C)).mul_const _).mul_const _
    simpa using (hasDerivAt_const (saddleQ0 N K C) _).fun_sub hq
  have hsum := hlin.fun_add (hpow.const_mul (rsInteractionPrefactor N K))
  convert hsum using 1
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hQ0_pow := saddleQ0_pow hN hK hC
  have hKeq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hKeq.symm
  have hQ0_mul : saddleQ0 N K C * saddleQ0 N K C ^ (K - 1) =
      (C : ℝ) * ((K - 1).factorial : ℝ) / (N : ℝ) ^ (K - 1) := by
    rw [← pow_succ', ← hKeq, hQ0_pow]
  have hfac_eq : (K.factorial : ℝ) = (K : ℝ) * ((K - 1).factorial : ℝ) := by
    conv_lhs => rw [hKeq, Nat.factorial_succ]
    push_cast
    rw [hK1]
  have hhalf : (1 - θ) * (1 - (1 / 2 : ℝ)) + θ * (1 / 2 : ℝ) = 1 / 2 := by ring
  rw [hhalf, saddleQHat0, rsInteractionPrefactor_def, hfac_eq]
  have hterm1 : -(2 * (C : ℝ) / saddleQ0 N K C * (1 / 2)) = -((C : ℝ) / saddleQ0 N K C) := by
    ring
  have hterm2 : (N : ℝ) ^ (K - 1) / ((K : ℝ) * ((K - 1).factorial : ℝ)) *
      ((K : ℝ) * saddleQ0 N K C ^ (K - 1)) = (C : ℝ) / saddleQ0 N K C := by
    rw [eq_div_iff hQ0.ne']
    calc (N : ℝ) ^ (K - 1) / ((K : ℝ) * ((K - 1).factorial : ℝ)) *
          ((K : ℝ) * saddleQ0 N K C ^ (K - 1)) * saddleQ0 N K C
      _ = ((N : ℝ) ^ (K - 1) * (K : ℝ) / ((K : ℝ) * ((K - 1).factorial : ℝ))) *
            (saddleQ0 N K C * saddleQ0 N K C ^ (K - 1)) := by ring
      _ = ((N : ℝ) ^ (K - 1) / ((K - 1).factorial : ℝ)) *
            ((C : ℝ) * ((K - 1).factorial : ℝ) / (N : ℝ) ^ (K - 1)) := by
          rw [hQ0_mul]; field_simp [hK']
      _ = (C : ℝ) := by
          have hfac1 : ((K - 1).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (K - 1))
          field_simp [hN', hfac1]
  linarith

/-- Stationarity $\frac{\partial}{\partial \hat{Q}_0} \psi_0 = 0$ at
$(Q_0, \hat{Q}_0, \theta, 1 / 2)$ (Eq. (100), l. 2224). -/
theorem hasDerivAt_replicaNormAction_QHat0 (θ : ℝ) {N K C : ℕ} (hN : 0 < N) (hC : 0 < C) :
    HasDerivAt (fun QHat0 ↦ replicaNormAction θ N K C (saddleQ0 N K C) QHat0 θ (1 / 2)) 0
      (saddleQHat0 N K C) := by
  simp only [replicaNormAction]
  have hQ0 : 0 < saddleQ0 N K C := saddleQ0_pos hN hC
  have hQHat0 : 0 < saddleQHat0 N K C := saddleQHat0_pos hN hC
  have hmix : (1 - θ) * (1 - (1 / 2 : ℝ)) ^ C + θ * (1 / 2 : ℝ) ^ C = (1 / 2 : ℝ) ^ C := by
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12]; ring
  have harg_ne : saddleQHat0 N K C ^ C * ((1 - θ) * (1 - (1 / 2 : ℝ)) ^ C + θ * (1 / 2 : ℝ) ^ C) ≠
      0 := by
    rw [hmix]; positivity
  have hpow : HasDerivAt (fun QHat0 : ℝ ↦ QHat0 ^ C *
        ((1 - θ) * (1 - (1 / 2 : ℝ)) ^ C + θ * (1 / 2 : ℝ) ^ C))
      (((C : ℝ) * saddleQHat0 N K C ^ (C - 1)) *
        ((1 - θ) * (1 - (1 / 2 : ℝ)) ^ C + θ * (1 / 2 : ℝ) ^ C)) (saddleQHat0 N K C) :=
    (hasDerivAt_pow C (saddleQHat0 N K C)).mul_const _
  have hlog : HasDerivAt
      (fun QHat0 : ℝ ↦ Real.log (QHat0 ^ C *
        ((1 - θ) * (1 - (1 / 2 : ℝ)) ^ C + θ * (1 / 2 : ℝ) ^ C)))
      (((C : ℝ) * saddleQHat0 N K C ^ (C - 1)) *
        ((1 - θ) * (1 - (1 / 2 : ℝ)) ^ C + θ * (1 / 2 : ℝ) ^ C) /
        (saddleQHat0 N K C ^ C *
          ((1 - θ) * (1 - (1 / 2 : ℝ)) ^ C + θ * (1 / 2 : ℝ) ^ C))) (saddleQHat0 N K C) :=
    hpow.log harg_ne
  have hlin : HasDerivAt
      (fun QHat0 : ℝ ↦ saddleQ0 N K C * QHat0 * ((1 - θ) * (1 - 1 / 2) + θ * (1 / 2)))
      (saddleQ0 N K C * 1 * ((1 - θ) * (1 - 1 / 2) + θ * (1 / 2))) (saddleQHat0 N K C) :=
    ((hasDerivAt_id (saddleQHat0 N K C)).const_mul (saddleQ0 N K C)).mul_const _
  have hsum := (hlog.fun_sub hlin).fun_add (hasDerivAt_const (saddleQHat0 N K C)
    (rsInteractionPrefactor N K * saddleQ0 N K C ^ K))
  convert hsum using 1
  have hCeq : C = (C - 1) + 1 := (Nat.sub_add_cancel hC).symm
  have hhalf : (1 - θ) * (1 - (1 / 2 : ℝ)) + θ * (1 / 2 : ℝ) = 1 / 2 := by ring
  rw [hmix, hhalf]
  have hterm1 : (C : ℝ) * saddleQHat0 N K C ^ (C - 1) * (1 / 2 : ℝ) ^ C /
      (saddleQHat0 N K C ^ C * (1 / 2 : ℝ) ^ C) = (C : ℝ) / saddleQHat0 N K C := by
    have hpowC : saddleQHat0 N K C ^ C = saddleQHat0 N K C * saddleQHat0 N K C ^ (C - 1) := by
      conv_lhs => arg 2; rw [hCeq]
      rw [pow_succ']
    rw [hpowC]
    have h12 : ((1 / 2 : ℝ) ^ C) ≠ 0 := by positivity
    have hQpow : saddleQHat0 N K C ^ (C - 1) ≠ 0 := by positivity
    field_simp [hQHat0.ne', hQpow, h12]
  rw [hterm1, saddleQHat0]
  have hterm2 : (C : ℝ) / (2 * (C : ℝ) / saddleQ0 N K C) = saddleQ0 N K C / 2 := by
    have hC' : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
    field_simp [hC', hQ0.ne']
  linarith

/-- Stationarity $\frac{\partial}{\partial \rho_0} \psi_0 = 0$ at
$(Q_0, \hat{Q}_0, \theta, 1 / 2)$ (Eq. (101), l. 2225). -/
theorem hasDerivAt_replicaNormAction_rho0 (θ : ℝ) (N K C : ℕ) (Q0 QHat0 : ℝ) :
    HasDerivAt (fun rho0 ↦ replicaNormAction θ N K C Q0 QHat0 rho0 (1 / 2)) 0 θ := by
  have hconst : (fun rho0 : ℝ ↦ replicaNormAction θ N K C Q0 QHat0 rho0 (1 / 2)) =
      fun _ ↦ replicaNormAction θ N K C Q0 QHat0 θ (1 / 2) := by
    ext rho0
    simp only [replicaNormAction]
    have h1 : (1 - rho0) * (1 - (1 / 2 : ℝ)) + rho0 * (1 / 2 : ℝ) = 1 / 2 := by ring
    have h2 : (1 - θ) * (1 - (1 / 2 : ℝ)) + θ * (1 / 2 : ℝ) = 1 / 2 := by ring
    rw [h1, h2]
  rw [hconst]
  exact hasDerivAt_const θ _

/-- Stationarity $\frac{\partial}{\partial \hat{\rho}_0} \psi_0 = 0$ at
$(Q_0, \hat{Q}_0, \theta, 1 / 2)$ (Eq. (102), l. 2226). -/
theorem hasDerivAt_replicaNormAction_rhoHat0 (θ : ℝ) {N K C : ℕ} (hN : 0 < N) (hC : 0 < C) :
    HasDerivAt
      (fun rhoHat0 ↦ replicaNormAction θ N K C (saddleQ0 N K C) (saddleQHat0 N K C) θ rhoHat0)
      0 (1 / 2) := by
  simp only [replicaNormAction]
  have hQ0 : 0 < saddleQ0 N K C := saddleQ0_pos hN hC
  have hQHat0 : 0 < saddleQHat0 N K C := saddleQHat0_pos hN hC
  have h1m : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ C)
      ((C : ℝ) * (1 - (1 / 2 : ℝ)) ^ (C - 1) * (-1)) (1 / 2) :=
    ((hasDerivAt_pow C (1 - (1 / 2 : ℝ))).comp (1 / 2 : ℝ)
      ((hasDerivAt_const (1 / 2 : ℝ) 1).fun_sub (hasDerivAt_id (1 / 2 : ℝ)))).congr_deriv
      (by ring)
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ C) ((C : ℝ) * (1 / 2 : ℝ) ^ (C - 1)) (1 / 2) :=
    hasDerivAt_pow C (1 / 2)
  have hmix_d :=
    ((h1m.const_mul (1 - θ)).fun_add (hp.const_mul θ)).const_mul (saddleQHat0 N K C ^ C)
  have harg_val : saddleQHat0 N K C ^ C * ((1 - θ) * (1 - (1 / 2 : ℝ)) ^ C + θ * (1 / 2 : ℝ) ^ C) =
      saddleQHat0 N K C ^ C * (1 / 2 : ℝ) ^ C := by
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12]; ring
  have harg_ne : saddleQHat0 N K C ^ C * ((1 - θ) * (1 - (1 / 2 : ℝ)) ^ C + θ * (1 / 2 : ℝ) ^ C) ≠
      0 := by
    rw [harg_val]; positivity
  have hlog := hmix_d.log harg_ne
  have hlin_in : HasDerivAt (fun x : ℝ ↦ (1 - θ) * (1 - x) + θ * x)
      ((1 - θ) * (-1) + θ * 1) (1 / 2) :=
    ((((hasDerivAt_const (1 / 2 : ℝ) 1).fun_sub
      (hasDerivAt_id (1 / 2 : ℝ))).const_mul (1 - θ)).fun_add
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul θ)).congr_deriv (by ring)
  have hlin := hlin_in.const_mul (saddleQ0 N K C * saddleQHat0 N K C)
  have hsum := (hlog.fun_sub hlin).fun_add (hasDerivAt_const (1 / 2 : ℝ)
    (rsInteractionPrefactor N K * saddleQ0 N K C ^ K))
  convert hsum using 1
  have hCeq : C = (C - 1) + 1 := (Nat.sub_add_cancel hC).symm
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [harg_val, h12]
  have hQpow_ne : saddleQHat0 N K C ^ C ≠ 0 := by positivity
  have hpowC : (1 / 2 : ℝ) ^ C = (1 / 2 : ℝ) ^ (C - 1) * (1 / 2 : ℝ) := by
    conv_lhs => arg 2; rw [hCeq]
    rw [pow_succ]
  have h12pow_ne : (1 / 2 : ℝ) ^ (C - 1) ≠ 0 := by positivity
  have hterm1 : saddleQHat0 N K C ^ C *
        ((1 - θ) * ((C : ℝ) * (1 / 2 : ℝ) ^ (C - 1) * -1) +
          θ * ((C : ℝ) * (1 / 2 : ℝ) ^ (C - 1))) /
      (saddleQHat0 N K C ^ C * (1 / 2 : ℝ) ^ C) = 2 * (C : ℝ) * (2 * θ - 1) := by
    rw [hpowC]
    field_simp [hQpow_ne, h12pow_ne]
    ring
  have hterm2 : saddleQ0 N K C * saddleQHat0 N K C * ((1 - θ) * -1 + θ * 1) =
      2 * (C : ℝ) * (2 * θ - 1) := by
    rw [saddleQHat0]
    field_simp [hQ0.ne']
    ring
  linarith

end ZeroReplicaSaddlePoint

attribute [nolint defsWithUnderscore]
  replicaNormAction rsConjugateOrderParamQ rsEntropyTerm rsInteractionTerm rsOrderParamQ
  rsOverlapTerm rsReplicaBernoulliProd saddleQ0 saddleQHat0

end Papers.arxiv_2110_10877
