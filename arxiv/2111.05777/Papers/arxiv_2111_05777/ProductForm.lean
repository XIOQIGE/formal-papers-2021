module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Papers.arxiv_2111_05777.RedundancyModel

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Product-Form Stationary Distributions, Global Balance, and Stochastic Dominance

This module formalizes the unnormalized occupancy weights, summability across the full stability
region, normalized central-queue occupancy and queue-length `PMF`s and `Measure ℕ`, continuous-time
Markov global balance equations, discrete stochastic dominance on $\mathbb{N}$, and Conjecture 1
(`UniformDominatesRedundancyConjecture`) for parallel-server redundancy cancel-on-completion
systems (`arXiv:2111.05777v2`), verified under standard Lean axioms.

## Main declarations

* `cocUnnormWeight`, `summable_cocUnnormWeight`, `cocNormConst`, `cocOccupancyPMF`, `cocQueuePMF`,
  `cocQueueMeasure`: unnormalized product-form occupancy weights, summability across the full
  stability region, normalized `PMF`s and queue-length `Measure ℕ`, and aggregate queue-length
  factorization via `alphaCoeff`.
* `cocSlotDepartureRate`, `cocArrivalFluxIn`, `cocDepartureFluxIn`,
  `isGlobalBalanced_cocOccupancyPMF`: central-queue FCFS arrival and slot-departure transition
  rates and exact continuous-time Markov global balance for `cocOccupancyPMF`.
* `pmf_toMeasure_Ici_toReal`, `isStochasticallyDominated_pmf_nat_iff`,
  `UniformDominatesRedundancyConjecture`: discrete tail characterization of first-order stochastic
  dominance on $\mathbb{N}$ and Conjecture 1.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Conjecture 1:
  `pmf_toMeasure_Ici_toReal`, `isStochasticallyDominated_pmf_nat_iff`,
  `isStochasticallyDominated_pmf_nat_iff_one_le`, `UniformDominatesRedundancyConjecture`.
* Section 2.2 (`\label{eq:statdistr}`, Figure 1): `cocUnnormWeight`,
  `cocUnnormWeight_fig1_example`, `summable_cocUnnormWeight`, `cocNormConst`, `cocOccupancyPMF`,
  `isGlobalBalanced_cocOccupancyPMF`.
* Section 3: `sum_cocUnnormWeight_ofFn`,
  `cocQueuePMF`, `cocQueueMeasure`, `cocQueuePMF_apply_toReal_eq_sum`,
  `cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2111_05777

/-! ### Product-Form Occupancy Distribution, Summability, and Queue-Length Law -/

section ProductForm

/-- Unnormalized product-form occupancy weight
$\prod_{i=1}^{|c|} \frac{N\lambda P(c_i)}{\mu(c_1, \dots, c_i)}$ of central-queue state `c`. -/
noncomputable def cocUnnormWeight (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (c : List (ServerPair N)) : ℝ :=
  ∏ i : Fin c.length, ((N : ℝ) * lam * P (c.get i)) / cocServiceRate mu (c.take (i.val + 1))

/-- Definitional unfolding of `cocUnnormWeight`. -/
theorem cocUnnormWeight_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (c : List (ServerPair N)) :
    cocUnnormWeight N lam mu P c =
      ∏ i : Fin c.length,
        ((N : ℝ) * lam * P (c.get i)) / cocServiceRate mu (c.take (i.val + 1)) := by rfl

@[simp, grind =]
theorem cocUnnormWeight_nil (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) :
    cocUnnormWeight N lam mu P [] = 1 := by simp [cocUnnormWeight]

/-- Tail-arrival product step for `cocUnnormWeight` when appending a single job `e` to `c`. -/
theorem cocUnnormWeight_append_singleton (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (c : List (ServerPair N)) (e : ServerPair N) :
    cocUnnormWeight N lam mu P (c ++ [e]) =
      cocUnnormWeight N lam mu P c *
        (((N : ℝ) * lam * P e) / cocServiceRate mu (c ++ [e])) := by
  rw [cocUnnormWeight_def, cocUnnormWeight_def]
  have hlen : (c ++ [e]).length = c.length + 1 := by simp
  rw [← (finCongr hlen).symm.prod_comp
    (fun i : Fin (c ++ [e]).length ↦
      ((N : ℝ) * lam * P ((c ++ [e]).get i)) / cocServiceRate mu ((c ++ [e]).take (i.val + 1))),
    Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hget : (c ++ [e]).get ((finCongr hlen).symm i.castSucc) = c.get i := by
      simp [List.getElem_append_left i.isLt]
    have htake : (c ++ [e]).take (((finCongr hlen).symm i.castSucc).val + 1) =
        c.take (i.val + 1) := List.take_append_of_le_length (Nat.succ_le_of_lt i.isLt)
    rw [hget, htake]
  · have hget_last : (c ++ [e]).get ((finCongr hlen).symm (Fin.last c.length)) = e := by simp
    have htake_last : (c ++ [e]).take (((finCongr hlen).symm (Fin.last c.length)).val + 1) =
        c ++ [e] := by simp [hlen]
    rw [hget_last, htake_last]

/-- Nonnegativity of `cocUnnormWeight` for nonnegative rates and edge weights. -/
theorem cocUnnormWeight_nonneg {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hP : ∀ e, 0 ≤ P e) (c : List (ServerPair N)) :
    0 ≤ cocUnnormWeight N lam mu P c := by
  refine Finset.prod_nonneg fun i _ ↦ div_nonneg ?_ ?_
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hlam) (hP _)
  · rw [cocServiceRate_def]; exact mul_nonneg hmu (Nat.cast_nonneg _)

/-- Concrete four-server occupancy weight check for the state
$(\{0, 1\}, \{3, 0\}, \{1, 2\}, \{3, 0\})$ in 0-indexed `Fin 4` coordinates. -/
theorem cocUnnormWeight_fig1_example (lam mu : ℝ) (P : ServerPair 4 → ℝ) :
    let e01 := mkServerPair (0 : Fin 4) 1 (by decide)
    let e30 := mkServerPair (3 : Fin 4) 0 (by decide)
    let e12 := mkServerPair (1 : Fin 4) 2 (by decide)
    cocUnnormWeight 4 lam mu P [e01, e30, e12, e30] =
      (4 * lam / mu) ^ 4 *
        (P e01 / 2 * (P e30 / 3) * (P e12 / 4) * (P e30 / 4)) := by
  intro e01 e30 e12
  have hc1 : ((coveredServers [e01]).card : ℝ) = 2 := by
    exact_mod_cast (by simp [e01] : (coveredServers [e01]).card = 2)
  have hc2 : ((coveredServers [e01, e30]).card : ℝ) = 3 := by
    exact_mod_cast (by simp [e01, e30] : (coveredServers [e01, e30]).card = 3)
  have hc3 : ((coveredServers [e01, e30, e12]).card : ℝ) = 4 := by
    exact_mod_cast (by simp [e01, e30, e12] : (coveredServers [e01, e30, e12]).card = 4)
  have hc4 : ((coveredServers [e01, e30, e12, e30]).card : ℝ) = 4 := by
    exact_mod_cast
      (by simp [e01, e30, e12] : (coveredServers [e01, e30, e12, e30]).card = 4)
  change cocUnnormWeight 4 lam mu P (((([] ++ [e01]) ++ [e30]) ++ [e12]) ++ [e30]) = _
  rw [cocUnnormWeight_append_singleton, cocUnnormWeight_append_singleton,
    cocUnnormWeight_append_singleton, cocUnnormWeight_append_singleton, cocUnnormWeight_nil]
  simp only [List.nil_append, List.cons_append, cocServiceRate_def, Nat.cast_ofNat,
    hc1, hc2, hc3, hc4]
  rw [mul_div_mul_comm (4 * lam) (P e01) mu 2, mul_div_mul_comm (4 * lam) (P e30) mu 3,
    mul_div_mul_comm (4 * lam) (P e12) mu 4, mul_div_mul_comm (4 * lam) (P e30) mu 4]
  ring

/-- Level aggregation identity: summing `cocUnnormWeight` over all length-$q$ occupancy vectors
yields $\alpha_q(P) (N\lambda / \mu)^q$. -/
theorem sum_cocUnnormWeight_ofFn (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) (q : ℕ) :
    (∑ c : Fin q → ServerPair N, cocUnnormWeight N lam mu P (List.ofFn c)) =
      alphaCoeff N P q * ((N : ℝ) * lam / mu) ^ q := by
  rw [alphaCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [cocUnnormWeight_def]
  have hlen : (List.ofFn c).length = q := List.length_ofFn
  rw [← (finCongr hlen).symm.prod_comp
    (fun i : Fin (List.ofFn c).length ↦
      ((N : ℝ) * lam * P ((List.ofFn c).get i)) /
        cocServiceRate mu ((List.ofFn c).take (i.val + 1)))]
  have hfac : ∀ i : Fin q,
      (((N : ℝ) * lam * P ((List.ofFn c).get ((finCongr hlen).symm i))) /
        cocServiceRate mu ((List.ofFn c).take (((finCongr hlen).symm i).val + 1))) =
        ((N : ℝ) * lam / mu) *
          (P (c i) / (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
            (fun j ↦ pairServers (c j))).card : ℝ)) := fun i ↦ by
    have hget : (List.ofFn c).get ((finCongr hlen).symm i) = c i := by simp
    have hval : ((finCongr hlen).symm i).val = i.val := rfl
    rw [hget, hval, cocServiceRate_def, coveredServers_take_ofFn]
    exact mul_div_mul_comm ((N : ℝ) * lam) (P (c i)) mu _
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm]

private noncomputable def weightFrom (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (U : Finset (Fin N)) : List (ServerPair N) → ℝ
  | [] => 1
  | e :: c =>
    (((N : ℝ) * lam * P e) / (mu * ((U ∪ pairServers e).card : ℝ))) *
      weightFrom N lam mu P (U ∪ pairServers e) c

private lemma weightFrom_nonneg {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hP : ∀ e, 0 ≤ P e) (U : Finset (Fin N)) :
    ∀ c : List (ServerPair N), 0 ≤ weightFrom N lam mu P U c
  | [] => zero_le_one
  | e :: c => mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hlam) (hP e))
        (mul_nonneg hmu (Nat.cast_nonneg _)))
      (weightFrom_nonneg hlam hmu hP (U ∪ pairServers e) c)

private lemma weightFrom_eq_prod (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (U : Finset (Fin N)) (c : List (ServerPair N)) : weightFrom N lam mu P U c =
      ∏ i : Fin c.length, (((N : ℝ) * lam * P (c.get i)) /
        (mu * ((U ∪ coveredServers (c.take (i.val + 1))).card : ℝ))) := by
  induction c generalizing U with
  | nil => simp [weightFrom]
  | cons e tl ih =>
    rw [weightFrom, ih (U ∪ pairServers e)]; symm; simp only [List.length_cons]
    rw [Fin.prod_univ_succ]; congr 1
    · simp
    · exact Finset.prod_congr rfl fun j _ ↦ by simp [Finset.union_assoc]

private lemma weightFrom_empty_eq_cocUnnormWeight (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (c : List (ServerPair N)) : weightFrom N lam mu P ∅ c = cocUnnormWeight N lam mu P c := by
  rw [weightFrom_eq_prod, cocUnnormWeight_def]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [cocServiceRate_def]

private lemma sum_insert_le_of_nonneg {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; exact le_add_of_nonneg_left (hf a)
  · exact (Finset.sum_insert ha).le

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hint : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private noncomputable def truncSum (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (U : Finset (Fin N)) : ℕ → ℝ
  | 0 => 1
  | L + 1 => 1 + ∑ e : ServerPair N,
      (((N : ℝ) * lam * P e) / (mu * ((U ∪ pairServers e).card : ℝ))) *
        truncSum N lam mu P (U ∪ pairServers e) L

private lemma sum_weightFrom_le_truncSum {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hP : ∀ e, 0 ≤ P e) :
    ∀ (L : ℕ) (U : Finset (Fin N)) (F : Finset (List (ServerPair N))),
      (∀ c ∈ F, c.length ≤ L) →
        ∑ c ∈ F, weightFrom N lam mu P U c ≤ truncSum N lam mu P U L
  | 0, U, F, hF => by
    classical
    have hsub : F ⊆ {[]} := fun c hc ↦ by simpa using hF c hc
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦
      weightFrom_nonneg hlam hmu hP U c).trans_eq ?_
    simp [weightFrom, truncSum]
  | L + 1, U, F, hF => by
    classical
    let F' : Finset (List (ServerPair N)) := (F.erase []).image List.tail
    have hF'_len : ∀ tl ∈ F', tl.length ≤ L := fun tl htl ↦ by
      rcases Finset.mem_image.mp htl with ⟨c, hc, rfl⟩
      have hpos : 1 ≤ c.length := List.length_pos_iff.mpr (Finset.ne_of_mem_erase hc)
      have hle : c.length ≤ L + 1 := hF c (Finset.mem_of_mem_erase hc)
      simp; omega
    have hsub : F ⊆ insert [] (Finset.univ.biUnion fun e : ServerPair N ↦
        F'.image (List.cons e)) := fun c hc ↦ by
      rcases c with _ | ⟨e, tl⟩
      · exact Finset.mem_insert_self [] _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, ?_⟩)
        exact Finset.mem_image.mpr ⟨tl,
          Finset.mem_image.mpr ⟨e :: tl, Finset.mem_erase.mpr ⟨by simp, hc⟩, rfl⟩, rfl⟩
    have hnn := weightFrom_nonneg hlam hmu hP U
    calc ∑ c ∈ F, weightFrom N lam mu P U c
        ≤ weightFrom N lam mu P U [] +
            ∑ c ∈ Finset.univ.biUnion (fun e : ServerPair N ↦ F'.image (List.cons e)),
              weightFrom N lam mu P U c :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦ hnn c).trans
            (sum_insert_le_of_nonneg [] _ hnn)
      _ ≤ 1 + ∑ e : ServerPair N, ∑ c ∈ F'.image (List.cons e), weightFrom N lam mu P U c :=
        add_le_add le_rfl (sum_biUnion_le_of_nonneg _ _ hnn)
      _ = 1 + ∑ e : ServerPair N,
            (((N : ℝ) * lam * P e) / (mu * ((U ∪ pairServers e).card : ℝ))) *
              ∑ tl ∈ F', weightFrom N lam mu P (U ∪ pairServers e) tl := by
        congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
        simp_rw [weightFrom, ← Finset.mul_sum]
      _ ≤ truncSum N lam mu P U (L + 1) := by
        rw [truncSum]
        gcongr with e
        · exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hlam) (hP e))
            (mul_nonneg hmu (Nat.cast_nonneg _))
        · exact sum_weightFrom_le_truncSum hlam hmu hP L (U ∪ pairServers e) F' hF'_len

private lemma exists_bound_truncSum {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    ∀ (m : ℕ) (U : Finset (Fin N)), N - U.card = m →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℕ, truncSum N lam mu P U L ≤ B := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro U hUm
    classical
    let Sin : Finset (ServerPair N) := Finset.univ.filter (fun e ↦ pairServers e ⊆ U)
    let Sout : Finset (ServerPair N) := Finset.univ.filter (fun e ↦ ¬ pairServers e ⊆ U)
    let wStep (e : ServerPair N) : ℝ :=
      ((N : ℝ) * lam * P e) / (mu * ((U ∪ pairServers e).card : ℝ))
    have hwStep_nn : ∀ e, 0 ≤ wStep e := fun e ↦
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hStab.lam_pos.le) (hP.nonneg e))
        (mul_nonneg hStab.mu_pos.le (Nat.cast_nonneg _))
    have hout_bound : ∀ e ∈ Sout,
        ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℕ, truncSum N lam mu P (U ∪ pairServers e) L ≤ B := fun e he ↦ by
      have hstrict : U ⊂ U ∪ pairServers e := ssubset_iff_subset_not_subset.mpr
        ⟨Finset.subset_union_left, fun hs ↦ (Finset.mem_filter.mp he).2
          (Finset.subset_union_right.trans hs)⟩
      have hcard_lt : U.card < (U ∪ pairServers e).card := Finset.card_lt_card hstrict
      have hcard_le : (U ∪ pairServers e).card ≤ N :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      exact ihm (N - (U ∪ pairServers e).card) (by omega) (U ∪ pairServers e) rfl
    choose B_fn hB_nonneg hB_le using fun e : Sout ↦ hout_bound e.1 e.2
    let M : ℝ := 1 + ∑ e : Sout, wStep e.1 * B_fn e
    have hM_ge_one : 1 ≤ M :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hwStep_nn e.1) (hB_nonneg e))
    let r : ℝ := ∑ e ∈ Sin, ((N : ℝ) * lam * P e) / (mu * (U.card : ℝ))
    have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun e _ ↦
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hStab.lam_pos.le) (hP.nonneg e))
        (mul_nonneg hStab.mu_pos.le (Nat.cast_nonneg _))
    have hr_lt : r < 1 := by
      let A : Finset (ServerPair N) := Sin ∩ edgeSupport P
      rcases A.eq_empty_or_nonempty with hA0 | hAne
      · have hr0 : r = 0 := Finset.sum_eq_zero fun e he ↦ by
          have hnot : e ∉ edgeSupport P := fun hm ↦
            Finset.notMem_empty e (hA0 ▸ Finset.mem_inter.mpr ⟨he, hm⟩)
          simp [apply_eq_zero_of_notMem_edgeSupport hP.nonneg hnot]
        linarith
      · have hcovA_sub : coveredEdgeSet A ⊆ U := fun v hv ↦ by
          obtain ⟨e, heA, hve⟩ := mem_coveredEdgeSet_iff.mp hv
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp heA).1).2 hve
        have hcovA_le : ((coveredEdgeSet A).card : ℝ) ≤ (U.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcovA_sub
        have hcovA_pos : (0 : ℝ) < ((coveredEdgeSet A).card : ℝ) := by
          exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_card_coveredEdgeSet hAne)
        have hU_pos : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le hcovA_pos hcovA_le
        have hr_eq : r = ((N : ℝ) * lam * (∑ e ∈ A, P e)) / (mu * (U.card : ℝ)) := by
          simp only [r, ← Finset.sum_div, ← Finset.mul_sum]; congr 2
          exact (Finset.sum_subset Finset.inter_subset_left fun e he hnot ↦
            apply_eq_zero_of_notMem_edgeSupport hP.nonneg
              (fun hm ↦ hnot (Finset.mem_inter.mpr ⟨he, hm⟩))).symm
        rw [hr_eq, div_lt_one (mul_pos hStab.mu_pos hU_pos)]
        exact (hStab.subset_bound hAne Finset.inter_subset_right).trans_le
          (mul_le_mul_of_nonneg_left hcovA_le hStab.mu_pos.le)
    refine ⟨M / (1 - r), div_nonneg (zero_le_one.trans hM_ge_one) (sub_nonneg.mpr hr_lt.le),
      fun L ↦ ?_⟩
    induction L with
    | zero =>
      rw [truncSum]
      exact (one_le_div (sub_pos.mpr hr_lt)).mpr ((sub_le_self 1 hr_nonneg).trans hM_ge_one)
    | succ L ih =>
      rw [truncSum]
      let fL (e : ServerPair N) : ℝ := wStep e * truncSum N lam mu P (U ∪ pairServers e) L
      change 1 + ∑ e : ServerPair N, fL e ≤ M / (1 - r)
      have hsplit : (∑ e : ServerPair N, fL e) = (∑ e ∈ Sin, fL e) + (∑ e ∈ Sout, fL e) := by
        simpa [Sin, Sout] using
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ pairServers e ⊆ U) fL).symm
      have hSin_eq : (∑ e ∈ Sin, fL e) = r * truncSum N lam mu P U L := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        simp only [fL, wStep, Finset.union_eq_left.mpr (Finset.mem_filter.mp he).2]
      have hSout_le : (∑ e ∈ Sout, fL e) ≤ ∑ e : Sout, wStep e.1 * B_fn e := by
        rw [← Finset.sum_attach Sout]
        exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hB_le e L) (hwStep_nn e.1)
      rw [hsplit, hSin_eq]
      calc 1 + (r * truncSum N lam mu P U L + ∑ e ∈ Sout, fL e)
          ≤ 1 + (r * (M / (1 - r)) + ∑ e : Sout, wStep e.1 * B_fn e) := by gcongr
        _ = M + r * (M / (1 - r)) := by simp only [M]; ring
        _ = M / (1 - r) := by
          have hne : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
          field_simp [hne]; ring

/-- Under `IsProbDist P` and `IsCocStable N lam mu P`, the unnormalized product-form occupancy
weights `cocUnnormWeight N lam mu P` are summable over `List (ServerPair N)`. -/
theorem summable_cocUnnormWeight {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    Summable (cocUnnormWeight N lam mu P) := by
  obtain ⟨B, _, hB⟩ := exists_bound_truncSum hP hStab N ∅ (Nat.sub_zero N)
  refine summable_of_sum_le (c := B)
    (fun c ↦ cocUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg c) fun F ↦ ?_
  let L : ℕ := F.sup List.length
  have hlen : ∀ c ∈ F, c.length ≤ L := fun c hc ↦ Finset.le_sup (f := List.length) hc
  simp_rw [← weightFrom_empty_eq_cocUnnormWeight]
  exact (sum_weightFrom_le_truncSum hStab.lam_pos.le hStab.mu_pos.le hP.nonneg L ∅ F hlen).trans
    (hB L)

private def listLenEquiv (α : Type*) (q : ℕ) : (Fin q → α) ≃ {l : List α // l.length = q} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun l i := l.1[i.val]'(by rw [l.2]; exact i.isLt)
  left_inv f := funext fun i ↦ by simp
  right_inv l := Subtype.ext (List.ext_getElem (by simp [l.2]) (by simp))

private def sigmaListEquiv (α : Type*) : (Σ q : ℕ, (Fin q → α)) ≃ List α :=
  (Equiv.sigmaCongrRight (listLenEquiv α)).trans (Equiv.sigmaFiberEquiv List.length)

private lemma sigmaListEquiv_apply {α : Type*} (q : ℕ) (f : Fin q → α) :
    sigmaListEquiv α ⟨q, f⟩ = List.ofFn f := rfl

/-- Under `IsProbDist P` and `IsCocStable N lam mu P`, the aggregate level series
$q \mapsto \alpha_q(P) (N\lambda / \mu)^q$ is summable. -/
theorem summable_alphaCoeff_mul_pow {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    Summable (fun q : ℕ ↦ alphaCoeff N P q * ((N : ℝ) * lam / mu) ^ q) := by
  have h := ((sigmaListEquiv (ServerPair N)).summable_iff.mpr (summable_cocUnnormWeight hP hStab))
  simpa only [Function.comp_apply, sigmaListEquiv_apply, tsum_fintype,
    sum_cocUnnormWeight_ofFn] using h.sigma

/-- Total unnormalized occupancy weight equals the generating series of `alphaCoeff`. -/
theorem tsum_cocUnnormWeight_eq_tsum_alphaCoeff {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    (∑' c : List (ServerPair N), cocUnnormWeight N lam mu P c) =
      ∑' q : ℕ, alphaCoeff N P q * ((N : ℝ) * lam / mu) ^ q := by
  have h := (sigmaListEquiv (ServerPair N)).summable_iff.mpr (summable_cocUnnormWeight hP hStab)
  rw [← (sigmaListEquiv (ServerPair N)).tsum_eq (cocUnnormWeight N lam mu P)]
  exact h.tsum_sigma.trans (tsum_congr fun q ↦ by
    rw [tsum_fintype]; exact sum_cocUnnormWeight_ofFn N lam mu P q)

/-- Under `IsProbDist P` and `IsCocStable N lam mu P`, the total unnormalized weight is $\ge 1$. -/
theorem one_le_tsum_cocUnnormWeight {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    1 ≤ ∑' c : List (ServerPair N), cocUnnormWeight N lam mu P c := by
  calc (1 : ℝ) = cocUnnormWeight N lam mu P [] := (cocUnnormWeight_nil N lam mu P).symm
    _ ≤ ∑' c : List (ServerPair N), cocUnnormWeight N lam mu P c :=
      (summable_cocUnnormWeight hP hStab).le_tsum [] fun c _ ↦
        cocUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg c

/-- Strict positivity of the unnormalized partition function
`∑' c, cocUnnormWeight N lam mu P c`. -/
theorem tsum_cocUnnormWeight_pos {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    0 < ∑' c : List (ServerPair N), cocUnnormWeight N lam mu P c :=
  lt_of_lt_of_le zero_lt_one (one_le_tsum_cocUnnormWeight hP hStab)

/-- Normalization constant $C = (\sum_c w(c))^{-1}$ of the stationary occupancy distribution. -/
noncomputable def cocNormConst (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) : ℝ :=
  (∑' c : List (ServerPair N), cocUnnormWeight N lam mu P c)⁻¹

/-- Definitional unfolding of `cocNormConst`. -/
theorem cocNormConst_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) :
    cocNormConst N lam mu P =
      (∑' c : List (ServerPair N), cocUnnormWeight N lam mu P c)⁻¹ := by rfl

/-- Under `IsProbDist P` and `IsCocStable N lam mu P`, `cocNormConst N lam mu P > 0`. -/
theorem cocNormConst_pos {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) : 0 < cocNormConst N lam mu P :=
  inv_pos.mpr (tsum_cocUnnormWeight_pos hP hStab)

/-- Under `IsProbDist P` and `IsCocStable N lam mu P`, `cocNormConst N lam mu P ≤ 1`. -/
theorem cocNormConst_le_one {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) : cocNormConst N lam mu P ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_tsum_cocUnnormWeight hP hStab)

private lemma hasSum_cocOccupancyPMF_aux {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    HasSum (fun c : List (ServerPair N) ↦
      ENNReal.ofReal (cocNormConst N lam mu P * cocUnnormWeight N lam mu P c)) 1 := by
  rw [CompleteLattice.summable.hasSum_iff]
  have hnn : ∀ c, 0 ≤ cocNormConst N lam mu P * cocUnnormWeight N lam mu P c := fun c ↦
    mul_nonneg (cocNormConst_pos hP hStab).le
      (cocUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg c)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn ((summable_cocUnnormWeight hP hStab).mul_left _),
    tsum_mul_left, cocNormConst_def, inv_mul_cancel₀ (tsum_cocUnnormWeight_pos hP hStab).ne',
    ENNReal.ofReal_one]

/-- Stationary central-queue occupancy `PMF` $\pi$ on `List (ServerPair N)`. -/
noncomputable def cocOccupancyPMF (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) : PMF (List (ServerPair N)) :=
  ⟨fun c ↦ ENNReal.ofReal (cocNormConst N lam mu P * cocUnnormWeight N lam mu P c),
    hasSum_cocOccupancyPMF_aux hP hStab⟩

/-- Definitional characterization of `cocOccupancyPMF`. -/
theorem cocOccupancyPMF_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) : ⇑(cocOccupancyPMF N lam mu P hP hStab) =
      fun c ↦ ENNReal.ofReal (cocNormConst N lam mu P * cocUnnormWeight N lam mu P c) := by rfl

/-- Pointwise `ℝ≥0∞` evaluation of `cocOccupancyPMF`. -/
theorem cocOccupancyPMF_apply (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (c : List (ServerPair N)) :
    cocOccupancyPMF N lam mu P hP hStab c =
      ENNReal.ofReal (cocNormConst N lam mu P * cocUnnormWeight N lam mu P c) := by rfl

@[simp, grind =]
theorem cocOccupancyPMF_apply_toReal (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (c : List (ServerPair N)) :
    (cocOccupancyPMF N lam mu P hP hStab c).toReal =
      cocNormConst N lam mu P * cocUnnormWeight N lam mu P c := by
  rw [cocOccupancyPMF_apply]
  exact ENNReal.toReal_ofReal (mul_nonneg (cocNormConst_pos hP hStab).le
    (cocUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg c))

/-- Stationary `PMF` of total jobs $Q = |c|$, defined via `PMF.map List.length`. -/
noncomputable def cocQueuePMF (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) : PMF ℕ :=
  (cocOccupancyPMF N lam mu P hP hStab).map List.length

/-- Definitional unfolding of `cocQueuePMF`. -/
theorem cocQueuePMF_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    cocQueuePMF N lam mu P hP hStab = (cocOccupancyPMF N lam mu P hP hStab).map List.length := by
  rfl

/-- Stationary probability measure on $\mathbb{N}$ of total jobs $Q(P)$. -/
noncomputable def cocQueueMeasure (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) : Measure ℕ :=
  (cocQueuePMF N lam mu P hP hStab).toMeasure

/-- Definitional unfolding of `cocQueueMeasure`. -/
theorem cocQueueMeasure_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    cocQueueMeasure N lam mu P hP hStab = (cocQueuePMF N lam mu P hP hStab).toMeasure := by rfl

/-- Exact `ℝ≥0∞` aggregation of `cocQueuePMF` at queue length $q$ over length-$q$ occupancy
tuples. -/
theorem cocQueuePMF_apply_eq_sum (N : ℕ) {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (q : ℕ) :
    cocQueuePMF N lam mu P hP hStab q =
      ∑ c : Fin q → ServerPair N, cocOccupancyPMF N lam mu P hP hStab (List.ofFn c) := by
  classical
  rw [cocQueuePMF_def, PMF.map_apply]
  let g : List (ServerPair N) → ℝ≥0∞ :=
    fun a ↦ if q = a.length then cocOccupancyPMF N lam mu P hP hStab a else 0
  have hdec : (∑' a, @ite ℝ≥0∞ (q = a.length) (Classical.propDecidable _)
      (cocOccupancyPMF N lam mu P hP hStab a) 0) = ∑' a, g a :=
    tsum_congr fun a ↦ by dsimp only [g]; split_ifs <;> rfl
  rw [hdec, ← (sigmaListEquiv (ServerPair N)).tsum_eq g, tsum_sigma']
  have hfiber : ∀ k : ℕ,
      (∑' c : Fin k → ServerPair N, g (sigmaListEquiv (ServerPair N) ⟨k, c⟩)) =
      if k = q then
        ∑ c : Fin k → ServerPair N, cocOccupancyPMF N lam mu P hP hStab (List.ofFn c)
      else 0 := fun k ↦ by
    rw [tsum_fintype]
    simp_rw [g, sigmaListEquiv_apply, List.length_ofFn]
    by_cases hkq : k = q
    · subst hkq; simp
    · simp [Ne.symm hkq, hkq]
  simp_rw [hfiber]
  simp

/-- Real-valued aggregation of the stationary queue-length distribution:
$\mathbb{P}\{Q = q\} = \sum_{c \in \mathcal{E}^q} \pi(c)$. -/
theorem cocQueuePMF_apply_toReal_eq_sum (N : ℕ) {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (q : ℕ) :
    (cocQueuePMF N lam mu P hP hStab q).toReal =
      ∑ c : Fin q → ServerPair N,
        (cocOccupancyPMF N lam mu P hP hStab (List.ofFn c)).toReal := by
  rw [cocQueuePMF_apply_eq_sum,
    ENNReal.toReal_sum fun c _ ↦ PMF.apply_ne_top (cocOccupancyPMF N lam mu P hP hStab) _]

@[simp]
theorem cocQueuePMF_zero_toReal (N : ℕ) {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    (cocQueuePMF N lam mu P hP hStab 0).toReal = cocNormConst N lam mu P := by
  rw [cocQueuePMF_apply_toReal_eq_sum]; simp

/-- Multiplicative representation of stationary queue-length probabilities:
$\mathbb{P}\{Q_\lambda(P) = q\} = \mathbb{P}\{Q_\lambda(P) = 0\} \cdot \alpha_q(P) \cdot
(N\lambda / \mu)^q$. -/
theorem cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff (N : ℕ) {lam mu : ℝ}
    {P : ServerPair N → ℝ} (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (q : ℕ) :
    (cocQueuePMF N lam mu P hP hStab q).toReal =
      (cocQueuePMF N lam mu P hP hStab 0).toReal * alphaCoeff N P q *
        ((N : ℝ) * lam / mu) ^ q := by
  rw [cocQueuePMF_apply_toReal_eq_sum, cocQueuePMF_zero_toReal]
  simp_rw [cocOccupancyPMF_apply_toReal, ← Finset.mul_sum, sum_cocUnnormWeight_ofFn, mul_assoc]

end ProductForm

/-! ### Continuous-Time Markov Global Balance -/

section GlobalBalance

/-- Departure rate $\mu (|\bigcup_{j \le k+1} c_j| - |\bigcup_{j \le k} c_j|)$ at which the job in
slot $k$ of central-queue state `c` completes service under FCFS redundancy c.o.c. scheduling. -/
def cocSlotDepartureRate {N : ℕ} (mu : ℝ) (c : List (ServerPair N)) (k : Fin c.length) : ℝ :=
  mu * (((coveredServers (c.take (k.val + 1))).card : ℝ) -
    ((coveredServers (c.take k.val)).card : ℝ))

/-- Definitional unfolding of `cocSlotDepartureRate`. -/
theorem cocSlotDepartureRate_def {N : ℕ} (mu : ℝ) (c : List (ServerPair N)) (k : Fin c.length) :
    cocSlotDepartureRate mu c k =
      mu * (((coveredServers (c.take (k.val + 1))).card : ℝ) -
        ((coveredServers (c.take k.val)).card : ℝ)) := by rfl

/-- Each slot departure rate is nonnegative whenever $\mu \ge 0$. -/
theorem cocSlotDepartureRate_nonneg {N : ℕ} {mu : ℝ} (hmu : 0 ≤ mu) (c : List (ServerPair N))
    (k : Fin c.length) : 0 ≤ cocSlotDepartureRate mu c k := by
  rw [cocSlotDepartureRate_def]
  exact mul_nonneg hmu (sub_nonneg.mpr
    (by exact_mod_cast Finset.card_le_card (coveredServers_take_mono c (Nat.le_succ k.val))))

/-- Summing `cocSlotDepartureRate` across all slots $k$ in state `c` telescopes to
`cocServiceRate mu c`. -/
theorem sum_cocSlotDepartureRate {N : ℕ} (mu : ℝ) (c : List (ServerPair N)) :
    (∑ k : Fin c.length, cocSlotDepartureRate mu c k) = cocServiceRate mu c := by
  have htel : ∀ m : ℕ, (∑ k ∈ Finset.range m,
      (((coveredServers (c.take (k + 1))).card : ℝ) -
        ((coveredServers (c.take k)).card : ℝ))) =
      ((coveredServers (c.take m)).card : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have htel' := htel c.length
  rw [← Fin.sum_univ_eq_sum_range
    (fun k ↦ ((coveredServers (c.take (k + 1))).card : ℝ) -
      ((coveredServers (c.take k)).card : ℝ)) c.length, List.take_length] at htel'
  rw [cocServiceRate_def]
  simp_rw [cocSlotDepartureRate_def, ← Finset.mul_sum, htel']

private def slotDepFrom {N : ℕ} (mu : ℝ) (U : Finset (Fin N))
    (c : List (ServerPair N)) (k : Fin c.length) : ℝ :=
  mu * (((U ∪ coveredServers (c.take (k.val + 1))).card : ℝ) -
    ((U ∪ coveredServers (c.take k.val)).card : ℝ))

private lemma card_union_pairServers_pos {N : ℕ} (U : Finset (Fin N)) (e : ServerPair N) :
    (0 : ℝ) < ((U ∪ pairServers e).card : ℝ) := by
  have h2 : 2 ≤ (U ∪ pairServers e).card :=
    (card_pairServers e).symm.trans_le (Finset.card_le_card Finset.subset_union_right)
  exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two h2

private lemma sum_slotDepFrom_insertIdx_mul_weightFrom {N : ℕ} {lam mu : ℝ}
    (hmu : 0 < mu) (P : ServerPair N → ℝ) (U : Finset (Fin N))
    (e : ServerPair N) (c : List (ServerPair N)) :
    (∑ k : Fin (c.length + 1),
      slotDepFrom mu U (c.insertIdx k.val e)
        ⟨k.val, by simp [List.length_insertIdx, Nat.le_of_lt_succ k.isLt]⟩ *
        weightFrom N lam mu P U (c.insertIdx k.val e)) =
      (N : ℝ) * lam * P e *
        (weightFrom N lam mu P U c -
          (((U.card : ℝ) / ((U ∪ pairServers e).card : ℝ)) *
            weightFrom N lam mu P (U ∪ pairServers e) c)) := by
  induction c generalizing U with
  | nil =>
    simp only [List.length_nil]
    rw [Fin.sum_univ_one]
    have hUe_ne : ((U ∪ pairServers e).card : ℝ) ≠ 0 := (card_union_pairServers_pos U e).ne'
    have hmu_ne : mu ≠ 0 := hmu.ne'
    simp only [Fin.val_zero, List.insertIdx_zero, slotDepFrom, List.take, coveredServers_nil,
      Finset.union_empty, coveredServers_cons, weightFrom, mul_one]
    field_simp [hmu_ne, hUe_ne]
  | cons a tl ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have hUe_ne : ((U ∪ pairServers e).card : ℝ) ≠ 0 := (card_union_pairServers_pos U e).ne'
    have hUa_ne : ((U ∪ pairServers a).card : ℝ) ≠ 0 := (card_union_pairServers_pos U a).ne'
    have hmu_ne : mu ≠ 0 := hmu.ne'
    have hzero : slotDepFrom mu U ((a :: tl).insertIdx (0 : Fin (tl.length + 2)).val e)
        ⟨(0 : Fin (tl.length + 2)).val, by simp⟩ *
        weightFrom N lam mu P U ((a :: tl).insertIdx (0 : Fin (tl.length + 2)).val e) =
        (N : ℝ) * lam * P e *
          (1 - (U.card : ℝ) / ((U ∪ pairServers e).card : ℝ)) *
          weightFrom N lam mu P (U ∪ pairServers e) (a :: tl) := by
      simp only [Fin.val_zero, List.insertIdx_zero, slotDepFrom, List.take, coveredServers_nil,
        Finset.union_empty, coveredServers_cons]
      rw [weightFrom]; field_simp [hmu_ne, hUe_ne]
    have hsucc : ∀ j : Fin (tl.length + 1),
        slotDepFrom mu U ((a :: tl).insertIdx j.succ.val e)
          ⟨j.succ.val, by simp [List.length_insertIdx, Nat.le_of_lt_succ j.isLt]⟩ *
          weightFrom N lam mu P U ((a :: tl).insertIdx j.succ.val e) =
        (((N : ℝ) * lam * P a) / (mu * ((U ∪ pairServers a).card : ℝ))) *
          (slotDepFrom mu (U ∪ pairServers a) (tl.insertIdx j.val e)
            ⟨j.val, by simp [List.length_insertIdx, Nat.le_of_lt_succ j.isLt]⟩ *
            weightFrom N lam mu P (U ∪ pairServers a) (tl.insertIdx j.val e)) := fun j ↦ by
      have hdep : slotDepFrom mu U (a :: tl.insertIdx j.val e)
          ⟨j.val + 1, by simp [List.length_insertIdx, Nat.le_of_lt_succ j.isLt]⟩ =
          slotDepFrom mu (U ∪ pairServers a) (tl.insertIdx j.val e)
            ⟨j.val, by simp [List.length_insertIdx, Nat.le_of_lt_succ j.isLt]⟩ := by
        simp only [slotDepFrom]
        have ht1 : (a :: tl.insertIdx j.val e).take (j.val + 2) =
            a :: (tl.insertIdx j.val e).take (j.val + 1) := rfl
        have ht0 : (a :: tl.insertIdx j.val e).take (j.val + 1) =
            a :: (tl.insertIdx j.val e).take j.val := rfl
        rw [ht1, ht0, coveredServers_cons, coveredServers_cons, ← Finset.union_assoc,
          ← Finset.union_assoc]
      change slotDepFrom mu U (a :: tl.insertIdx j.val e)
          ⟨j.val + 1, by simp [List.length_insertIdx, Nat.le_of_lt_succ j.isLt]⟩ *
          ((((N : ℝ) * lam * P a) / (mu * ((U ∪ pairServers a).card : ℝ))) *
            weightFrom N lam mu P (U ∪ pairServers a) (tl.insertIdx j.val e)) = _
      rw [hdep]; ring
    rw [hzero]
    simp_rw [hsucc, ← Finset.mul_sum, ih (U ∪ pairServers a)]
    have hunion_comm : (U ∪ pairServers a) ∪ pairServers e =
        (U ∪ pairServers e) ∪ pairServers a := by
      rw [Finset.union_assoc, Finset.union_comm (pairServers a) (pairServers e),
        ← Finset.union_assoc]
    rw [hunion_comm]
    have hUea_ne : (((U ∪ pairServers e) ∪ pairServers a).card : ℝ) ≠ 0 :=
      (card_union_pairServers_pos (U ∪ pairServers e) a).ne'
    simp only [weightFrom]
    field_simp [hmu_ne, hUa_ne, hUea_ne, hUe_ne]
    ring

/-- Detailed per-job-type departure balance on unnormalized product-form weights: for any job type
$e$ and state `c`, summing the slot-$k$ departure flux from `c.insertIdx k e` over all insertion
positions $k \in \{0, \dots, |c|\}$ yields $N\lambda P(e) w(c)$. -/
theorem sum_cocSlotDepartureRate_insertIdx_mul_cocUnnormWeight {N : ℕ} {lam mu : ℝ}
    (hmu : 0 < mu) (P : ServerPair N → ℝ) (e : ServerPair N) (c : List (ServerPair N)) :
    (∑ k : Fin (c.length + 1),
      cocSlotDepartureRate mu (c.insertIdx k.val e)
        ⟨k.val, by simp [List.length_insertIdx, Nat.le_of_lt_succ k.isLt]⟩ *
        cocUnnormWeight N lam mu P (c.insertIdx k.val e)) =
      (N : ℝ) * lam * P e * cocUnnormWeight N lam mu P c := by
  have h0 := sum_slotDepFrom_insertIdx_mul_weightFrom (lam := lam) hmu P ∅ e c
  have hdep_eq : ∀ (l : List (ServerPair N)) (i : Fin l.length),
      slotDepFrom mu ∅ l i = cocSlotDepartureRate mu l i := fun l i ↦ by
    simp [slotDepFrom, cocSlotDepartureRate_def]
  simp_rw [hdep_eq, weightFrom_empty_eq_cocUnnormWeight] at h0
  simpa using h0

/-- Probability flux into central-queue state `c` due to an arrival at the tail of the queue:
$0$ if $c = []$, and $N\lambda P(c_{|c|}) \pi(c_1, \dots, c_{|c|-1})$ if $c \ne []$. -/
noncomputable def cocArrivalFluxIn (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (c : List (ServerPair N)) : ℝ :=
  if hc : c = [] then 0
  else (N : ℝ) * lam * P (c.getLast hc) *
    (cocOccupancyPMF N lam mu P hP hStab c.dropLast).toReal

/-- Definitional unfolding of `cocArrivalFluxIn`. -/
theorem cocArrivalFluxIn_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (c : List (ServerPair N)) :
    cocArrivalFluxIn N lam mu P hP hStab c =
      if hc : c = [] then 0
      else (N : ℝ) * lam * P (c.getLast hc) *
        (cocOccupancyPMF N lam mu P hP hStab c.dropLast).toReal := by rfl

/-- Arrival flux into state `c` equals the departure flux `cocServiceRate mu c * π(c)` out of
`c`. -/
theorem cocArrivalFluxIn_eq_cocServiceRate_mul (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (c : List (ServerPair N)) :
    cocArrivalFluxIn N lam mu P hP hStab c =
      cocServiceRate mu c * (cocOccupancyPMF N lam mu P hP hStab c).toReal := by
  rw [cocArrivalFluxIn_def]
  split_ifs with hc
  · subst hc; simp
  · have hsplit : c.dropLast ++ [c.getLast hc] = c := List.dropLast_append_getLast hc
    have hne : cocServiceRate mu c ≠ 0 := (cocServiceRate_pos hStab.mu_pos hc).ne'
    rw [cocOccupancyPMF_apply_toReal, cocOccupancyPMF_apply_toReal]
    conv_rhs => rw [← hsplit, cocUnnormWeight_append_singleton, hsplit]
    field_simp [hne]

/-- Probability flux into central-queue state `c` due to single-job service completions from all
$(|c| + 1)$-job predecessor states `c.insertIdx k e` (whose `eraseIdx k` equals `c`). -/
noncomputable def cocDepartureFluxIn (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (c : List (ServerPair N)) : ℝ :=
  ∑ e : ServerPair N, ∑ k : Fin (c.length + 1),
    cocSlotDepartureRate mu (c.insertIdx k.val e)
      ⟨k.val, by simp [List.length_insertIdx, Nat.le_of_lt_succ k.isLt]⟩ *
      (cocOccupancyPMF N lam mu P hP hStab (c.insertIdx k.val e)).toReal

/-- Definitional unfolding of `cocDepartureFluxIn`. -/
theorem cocDepartureFluxIn_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (c : List (ServerPair N)) :
    cocDepartureFluxIn N lam mu P hP hStab c =
      ∑ e : ServerPair N, ∑ k : Fin (c.length + 1),
        cocSlotDepartureRate mu (c.insertIdx k.val e)
          ⟨k.val, by simp [List.length_insertIdx, Nat.le_of_lt_succ k.isLt]⟩ *
          (cocOccupancyPMF N lam mu P hP hStab (c.insertIdx k.val e)).toReal := by rfl

/-- Erasing the inserted slot $k$ from `c.insertIdx k.val e` recovers `c`, witnessing that every
term in `cocDepartureFluxIn` corresponds to a valid single-job departure transition into `c`. -/
theorem eraseIdx_insertIdx_slot {N : ℕ} (c : List (ServerPair N)) (k : Fin (c.length + 1))
    (e : ServerPair N) : (c.insertIdx k.val e).eraseIdx k.val = c :=
  List.eraseIdx_insertIdx_self e

/-- Departure flux into state `c` equals the aggregate arrival flux `N * lam * π(c)` out of `c`. -/
theorem cocDepartureFluxIn_eq_arrivalRate_mul (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (c : List (ServerPair N)) :
    cocDepartureFluxIn N lam mu P hP hStab c =
      (N : ℝ) * lam * (cocOccupancyPMF N lam mu P hP hStab c).toReal := by
  rw [cocDepartureFluxIn_def, cocOccupancyPMF_apply_toReal]
  have hinner : ∀ e : ServerPair N,
      (∑ k : Fin (c.length + 1),
        cocSlotDepartureRate mu (c.insertIdx k.val e)
          ⟨k.val, by simp [List.length_insertIdx, Nat.le_of_lt_succ k.isLt]⟩ *
          (cocOccupancyPMF N lam mu P hP hStab (c.insertIdx k.val e)).toReal) =
      cocNormConst N lam mu P * (((N : ℝ) * lam * P e) * cocUnnormWeight N lam mu P c) := fun e ↦ by
    simp_rw [cocOccupancyPMF_apply_toReal, mul_left_comm _ (cocNormConst N lam mu P),
      ← Finset.mul_sum, sum_cocSlotDepartureRate_insertIdx_mul_cocUnnormWeight hStab.mu_pos P e c]
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hP.sum_eq_one, mul_one]
  ring

/-- **Continuous-time Markov global balance for the redundancy c.o.c. occupancy law.**
For every central-queue state `c`, total probability flux into `c` equals total flux out of `c`
(`((N : ℝ) * lam + cocServiceRate mu c) * π(c)`). -/
theorem isGlobalBalanced_cocOccupancyPMF (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (c : List (ServerPair N)) :
    cocArrivalFluxIn N lam mu P hP hStab c + cocDepartureFluxIn N lam mu P hP hStab c =
      ((N : ℝ) * lam + cocServiceRate mu c) *
        (cocOccupancyPMF N lam mu P hP hStab c).toReal := by
  rw [cocArrivalFluxIn_eq_cocServiceRate_mul, cocDepartureFluxIn_eq_arrivalRate_mul]; ring

end GlobalBalance

/-! ### Discrete Stochastic Dominance on $\mathbb{N}$ and the Uniform Sampling Conjecture -/

section StochasticDominanceNat

/-- Upper-tail probability formula `(p.toMeasure (Set.Ici q)).toReal = ∑' k, (p (q + k)).toReal`. -/
theorem pmf_toMeasure_Ici_toReal (p : PMF ℕ) (q : ℕ) :
    (p.toMeasure (Set.Ici q)).toReal = ∑' k : ℕ, (p (q + k)).toReal := by
  let equivIci : ℕ ≃ Set.Ici q :=
    { toFun := fun k ↦ ⟨q + k, Nat.le_add_right q k⟩, invFun := fun x ↦ x.1 - q
      left_inv := fun k ↦ Nat.add_sub_cancel_left q k
      right_inv := fun x ↦ Subtype.ext (Nat.add_sub_of_le x.2) }
  have hmeas : p.toMeasure (Set.Ici q) = ∑' k : ℕ, p (q + k) := by
    rw [PMF.toMeasure_apply_eq_tsum, ← tsum_subtype (Set.Ici q) ⇑p,
      ← equivIci.tsum_eq (fun x : Set.Ici q ↦ p x.1)]; rfl
  rw [hmeas, ENNReal.tsum_toReal_eq fun k ↦ PMF.apply_ne_top p (q + k)]

/-- On $\mathbb{N}$, `IsStochasticallyDominated p₁.toMeasure p₂.toMeasure` holds iff every
upper-tail probability satisfies $\mathbb{P}\{Q_1 \ge q\} \le \mathbb{P}\{Q_2 \ge q\}$. -/
theorem isStochasticallyDominated_pmf_nat_iff (p₁ p₂ : PMF ℕ) :
    IsStochasticallyDominated p₁.toMeasure p₂.toMeasure ↔
      ∀ q : ℕ, (p₁.toMeasure (Set.Ici q)).toReal ≤ (p₂.toMeasure (Set.Ici q)).toReal := by
  rw [isStochasticallyDominated_iff]
  refine ⟨fun ⟨_, hup⟩ q ↦ ENNReal.toReal_mono (measure_ne_top p₂.toMeasure _)
    (hup measurableSet_Ici (IsUpperSet.Ici q)), fun htail ↦ ⟨by simp, fun U _ hU ↦ ?_⟩⟩
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp
  · classical
    let q : ℕ := Nat.find hUne
    have hU_eq : U = Set.Ici q := Set.ext fun n ↦
      ⟨fun hn ↦ Nat.find_min' hUne hn, fun hqn ↦ hU hqn (Nat.find_spec hUne)⟩
    rw [hU_eq]
    exact (ENNReal.toReal_le_toReal (measure_ne_top p₁.toMeasure _)
      (measure_ne_top p₂.toMeasure _)).mp (htail q)

/-- Stochastic dominance on $\mathbb{N}$ is equivalent to upper-tail comparison for $q \ge 1$. -/
theorem isStochasticallyDominated_pmf_nat_iff_one_le (p₁ p₂ : PMF ℕ) :
    IsStochasticallyDominated p₁.toMeasure p₂.toMeasure ↔
      ∀ q : ℕ, 1 ≤ q → (p₁.toMeasure (Set.Ici q)).toReal ≤ (p₂.toMeasure (Set.Ici q)).toReal := by
  rw [isStochasticallyDominated_pmf_nat_iff]
  refine ⟨fun h q _ ↦ h q, fun h q ↦ ?_⟩
  rcases eq_or_ne q 0 with rfl | hq
  · have hIci0 : Set.Ici (0 : ℕ) = Set.univ := Set.ext fun n ↦ by simp
    simp [hIci0]
  · exact h q (Nat.one_le_iff_ne_zero.mpr hq)

/-- Open stochastic dominance conjecture for weighted power-of-two redundancy c.o.c. systems:
for every $N \ge 2$, rates $\lambda, \mu$, and stable policy $P$, `uniformPolicy N` stochastically
dominates $P$ ($Q^* \le_{\mathrm{st}} Q(P)$). -/
def UniformDominatesRedundancyConjecture : Prop :=
  ∀ (N : ℕ) (hN : 2 ≤ N) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P),
    IsStochasticallyDominated
      (cocQueueMeasure N lam mu (uniformPolicy N) (isProbDist_uniformPolicy hN)
        ((isCocStable_uniformPolicy_iff hN hStab.mu_pos).mpr ⟨hStab.lam_pos, hStab.lam_lt_mu hP⟩))
      (cocQueueMeasure N lam mu P hP hStab)

/-- Definitional unfolding of `UniformDominatesRedundancyConjecture`. -/
theorem uniformDominatesRedundancyConjecture_def :
    UniformDominatesRedundancyConjecture =
      (∀ (N : ℕ) (hN : 2 ≤ N) (lam mu : ℝ) (P : ServerPair N → ℝ)
        (hP : IsProbDist P) (hStab : IsCocStable N lam mu P),
        IsStochasticallyDominated
          (cocQueueMeasure N lam mu (uniformPolicy N) (isProbDist_uniformPolicy hN)
            ((isCocStable_uniformPolicy_iff hN hStab.mu_pos).mpr
              ⟨hStab.lam_pos, hStab.lam_lt_mu hP⟩))
          (cocQueueMeasure N lam mu P hP hStab)) := by rfl

@[simp, grind =]
theorem uniformDominatesRedundancyConjecture_iff :
    UniformDominatesRedundancyConjecture ↔
      ∀ (N : ℕ) (hN : 2 ≤ N) (lam mu : ℝ) (P : ServerPair N → ℝ)
        (hP : IsProbDist P) (hStab : IsCocStable N lam mu P),
        IsStochasticallyDominated
          (cocQueueMeasure N lam mu (uniformPolicy N) (isProbDist_uniformPolicy hN)
            ((isCocStable_uniformPolicy_iff hN hStab.mu_pos).mpr
              ⟨hStab.lam_pos, hStab.lam_lt_mu hP⟩))
          (cocQueueMeasure N lam mu P hP hStab) := by rfl

end StochasticDominanceNat


end Papers.arxiv_2111_05777
