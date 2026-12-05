module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Reviriego, Alfonso Sánchez-Macián,
   Stefan Walzer, Peter C. Dillinger, "Approximate Membership Query Filters with a False
   Positive Free Set", arXiv:2111.06856, https://arxiv.org/abs/2111.06856. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.Tendsto
public import Papers.arxiv_2111_06856.Defs
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Space Lower Bound for FPFS Filters

This module formalizes Section 3.2 (*Space Lower Bound*, `main.tex:208-232`) of
Reviriego, Sánchez-Macián, Walzer, and Dillinger, *"Approximate Membership Query Filters with a
False Positive Free Set"* (`arXiv:2111.06856`).

## Main definitions

* `Papers.arxiv_2111_06856.inputCount`: number of valid disjoint input pairs
  `I = C(u, s) * C(u - s, t)` (`main.tex:214`).
* `Papers.arxiv_2111_06856.stateCoverage`: number of valid input pairs compatible with a single
  memory state having `p` positive elements, `W = C(p, s) * C(u - p, t)` (`main.tex:216`).
* `Papers.arxiv_2111_06856.exactLowerBound`, `Papers.arxiv_2111_06856.approxLowerBound`:
  the entropy-type lower bound `s log₂(1/FPP') + t log₂(1/(1-FPP'))` and its small-`FPP'`
  approximation `s log₂(1/FPP') + t * FPP' * log₂(e)` (`main.tex:221, 225`).
* `Papers.arxiv_2111_06856.optExactLowerBound`, `Papers.arxiv_2111_06856.optApproxLowerBound`:
  closed-form minima of the two lower-bound functionals over `0 < FPP' ≤ FPP` (`main.tex:229`).

## Main results

* `Papers.arxiv_2111_06856.fpfsFilter_exists_combFPFSFilter`: randomized-to-combinatorial
  reduction via averaging on the exact same memory-state space `M` (`main.tex:209-212`).
* `Papers.arxiv_2111_06856.card_validInputs_eq` and
  `Papers.arxiv_2111_06856.card_compatibleInputs_eq`: exact combinatorial counts `I` and `W`.
* `Papers.arxiv_2111_06856.fpfsFilter_pigeonhole_bound`: exact finite-universe pigeonhole
  lower bound `I ≤ |M| * W` (`main.tex:217`).
* `Papers.arxiv_2111_06856.tendsto_log2_inputCount_div_coverage_sub`: exact asymptotic identity
  `log₂(I / W) = s log₂(1/FPP') + t log₂(1/(1-FPP')) + o(1)` under
  `min(FPP', 1 - FPP') * u = ω(max(s², t²))` (`main.tex:217-222`).
* `Papers.arxiv_2111_06856.fpfsFilter_space_lower_bound_explicit` and
  `Papers.arxiv_2111_06856.fpfsFilter_space_lower_bound_asymptotic`: end-to-end explicit and
  asymptotic space lower bounds (`main.tex:229`, Eq. `eq:lower-bound`), plus the two-regime
  minimization analysis (`main.tex:231-232`).
-/

public section

namespace Papers.arxiv_2111_06856

open Filter Finset Topology

/-! ### 1. Probabilistic-to-Combinatorial Reduction (`main.tex:209-212`) -/

/-- Any randomized FPFS filter `F` induces a deterministic combinatorial FPFS filter on the exact
same memory-state space `M` and query function `F.query` (`main.tex:209-212`). -/
theorem fpfsFilter_exists_combFPFSFilter {U M : Type*} [Fintype U] [DecidableEq U] [Fintype M]
    {s t : ℕ} {fpp : ℝ} (F : FPFSFilter U s t fpp M) :
    ∃ C : CombFPFSFilter U s t fpp M, C.query = F.query := by
  have hex : ∀ (S T : Finset U) (hST : Disjoint S T) (hS : S.card = s) (hT : T.card = t),
      ∃ m : M, m ∈ (F.build S T hST hS hT).support ∧
        ((Finset.univ.filter fun x ↦ x ∉ S ∪ T ∧ F.query m x = true).card : ℝ) ≤
          fpp * ((Fintype.card U - s - t : ℕ) : ℝ) := by
    intro S T hST hS hT
    set μ := F.build S T hST hS hT
    set R : Finset U := Finset.univ.filter (fun x ↦ x ∉ S ∪ T)
    have hR_card : R.card = Fintype.card U - s - t := by
      have hsub : S ∪ T ⊆ Finset.univ := Finset.subset_univ _
      have hcompl : R = Finset.univ \ (S ∪ T) := by
        ext x; simp [R]
      rw [hcompl, Finset.card_sdiff_of_subset hsub, Finset.card_univ,
        Finset.card_union_of_disjoint hST, hS, hT, Nat.sub_sub]
    have hsum_prob : ∑ m : M, (μ m).toReal = 1 := by
      have htsum : ∑' m : M, μ m = 1 := μ.tsum_coe
      have hfin : ∑ m : M, μ m = 1 := by simpa [tsum_fintype] using htsum
      have hne : ∀ m ∈ (Finset.univ : Finset M), μ m ≠ ⊤ := fun m _ ↦ μ.apply_ne_top m
      rw [← ENNReal.toReal_sum hne, hfin, ENNReal.toReal_one]
    have hmean : ∑ m : M, (μ m).toReal *
        ((Finset.univ.filter fun x ↦ x ∉ S ∪ T ∧ F.query m x = true).card : ℝ) ≤
        fpp * ((Fintype.card U - s - t : ℕ) : ℝ) := by
      have hcount : ∀ m : M,
          ((Finset.univ.filter fun x ↦ x ∉ S ∪ T ∧ F.query m x = true).card : ℝ) =
          ∑ x ∈ R, if F.query m x = true then (1 : ℝ) else 0 := by
        intro m
        rw [Finset.sum_boole]
        congr 2
        ext x
        simp [R]
      calc
        ∑ m : M, (μ m).toReal *
            ((Finset.univ.filter fun x ↦ x ∉ S ∪ T ∧ F.query m x = true).card : ℝ)
          = ∑ m : M, (μ m).toReal * ∑ x ∈ R, if F.query m x = true then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun m _ ↦ by rw [hcount m]
        _ = ∑ m : M, ∑ x ∈ R, (μ m).toReal * if F.query m x = true then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
        _ = ∑ x ∈ R, ∑ m : M, (μ m).toReal * if F.query m x = true then (1 : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ x ∈ R, (μ.toOuterMeasure {m | F.query m x = true}).toReal := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            symm
            simpa [Set.mem_ofPred_eq] using
              Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite μ {m | F.query m x = true}
        _ ≤ ∑ _x ∈ R, fpp := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hx' : x ∉ S ∪ T := (Finset.mem_filter.mp hx).2
            exact F.false_positive_bound S T hST hS hT x hx'
        _ = fpp * ((Fintype.card U - s - t : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hR_card, mul_comm]
    by_contra hall
    push Not at hall
    rcases μ.support_nonempty with ⟨m₀, hm₀⟩
    have hm₀_pos : 0 < (μ m₀).toReal :=
      ENNReal.toReal_pos ((μ.mem_support_iff m₀).mp hm₀) (μ.apply_ne_top m₀)
    have hlt_m₀ : (μ m₀).toReal * (fpp * ((Fintype.card U - s - t : ℕ) : ℝ)) <
        (μ m₀).toReal *
          ((Finset.univ.filter fun x ↦ x ∉ S ∪ T ∧ F.query m₀ x = true).card : ℝ) :=
      mul_lt_mul_of_pos_left (hall m₀ hm₀) hm₀_pos
    have hle_all : ∀ m : M, (μ m).toReal * (fpp * ((Fintype.card U - s - t : ℕ) : ℝ)) ≤
        (μ m).toReal *
          ((Finset.univ.filter fun x ↦ x ∉ S ∪ T ∧ F.query m x = true).card : ℝ) := by
      intro m
      by_cases hm : m ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hall m hm)) ENNReal.toReal_nonneg
      · have hz : μ m = 0 := not_not.mp ((μ.mem_support_iff m).not.mp hm)
        simp [hz]
    have hsum_lt :
        ∑ m : M, (μ m).toReal * (fpp * ((Fintype.card U - s - t : ℕ) : ℝ)) <
        ∑ m : M, (μ m).toReal *
          ((Finset.univ.filter fun x ↦ x ∉ S ∪ T ∧ F.query m x = true).card : ℝ) :=
      Finset.sum_lt_sum (fun m _ ↦ hle_all m) ⟨m₀, Finset.mem_univ m₀, hlt_m₀⟩
    rw [← Finset.sum_mul, hsum_prob, one_mul] at hsum_lt
    linarith
  classical
  refine ⟨{
    encode := fun S T hST hS hT ↦ Classical.choose (hex S T hST hS hT)
    query := F.query
    no_false_negatives := fun S T hST hS hT x hx ↦
      F.no_false_negatives S T hST hS hT _ (Classical.choose_spec (hex S T hST hS hT)).1 x hx
    false_positive_free := fun S T hST hS hT x hx ↦
      F.false_positive_free S T hST hS hT _ (Classical.choose_spec (hex S T hST hS hT)).1 x hx
    comb_false_positive_bound := fun S T hST hS hT ↦
      (Classical.choose_spec (hex S T hST hS hT)).2
  }, rfl⟩

/-! ### 2. Exact Input Count `I`, State Coverage `W`, and Pigeonhole Bound (`main.tex:213-217`) -/

/-- Number of valid disjoint input pairs `(S, T)` of sizes `s, t` in a universe of size `u`:
`I = C(u, s) * C(u - s, t)` (`main.tex:214`). -/
def inputCount (u s t : ℕ) : ℕ :=
  u.choose s * (u - s).choose t

/-- Number of valid disjoint input pairs `(S, T)` compatible with a single memory state whose
positive set has cardinality `p`: `W = C(p, s) * C(u - p, t)` (`main.tex:216`). -/
def stateCoverage (u s t p : ℕ) : ℕ :=
  p.choose s * (u - p).choose t

/-- Factorial formula `I * (s! * t! * (u - s - t)!) = u!` (`main.tex:214`). -/
theorem inputCount_mul_factorial {u s t : ℕ} (h : s + t ≤ u) :
    inputCount u s t * (Nat.factorial s * Nat.factorial t * Nat.factorial (u - s - t)) =
      Nat.factorial u := by
  have hs : s ≤ u := by omega
  have ht : t ≤ u - s := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hs
  have h2 := Nat.choose_mul_factorial_mul_factorial ht
  calc
    inputCount u s t * (Nat.factorial s * Nat.factorial t * Nat.factorial (u - s - t))
      = u.choose s * Nat.factorial s * ((u - s).choose t * Nat.factorial t *
          Nat.factorial (u - s - t)) := by
        unfold inputCount; ring
    _ = u.choose s * Nat.factorial s * Nat.factorial (u - s) := by rw [h2]
    _ = Nat.factorial u := h1

private theorem descFactorial_add_eq (u s t : ℕ) :
    u.descFactorial (s + t) = u.descFactorial s * (u - s).descFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_sub]
    ring

/-- Descending-factorial identity for `I`: `I * (s! * t!) = u^{\underline{s+t}}`. -/
theorem inputCount_mul_fact_eq_descFactorial (u s t : ℕ) :
    inputCount u s t * (Nat.factorial s * Nat.factorial t) = u.descFactorial (s + t) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose u s
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (u - s) t
  calc
    inputCount u s t * (Nat.factorial s * Nat.factorial t)
      = (Nat.factorial s * u.choose s) * (Nat.factorial t * (u - s).choose t) := by
        unfold inputCount; ring
    _ = u.descFactorial s * (u - s).descFactorial t := by rw [← h1, ← h2]
    _ = u.descFactorial (s + t) := (descFactorial_add_eq u s t).symm

/-- Descending-factorial identity for `W`:
`W * (s! * t!) = p^{\underline{s}} (u - p)^{\underline{t}}`. -/
theorem stateCoverage_mul_fact_eq_descFactorial (u s t p : ℕ) :
    stateCoverage u s t p * (Nat.factorial s * Nat.factorial t) =
      p.descFactorial s * (u - p).descFactorial t := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose p s
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (u - p) t
  calc
    stateCoverage u s t p * (Nat.factorial s * Nat.factorial t)
      = (Nat.factorial s * p.choose s) * (Nat.factorial t * (u - p).choose t) := by
        unfold stateCoverage; ring
    _ = p.descFactorial s * (u - p).descFactorial t := by rw [← h1, ← h2]

/-- Positivity of `inputCount u s t` whenever `s + t ≤ u`. -/
theorem inputCount_pos {u s t : ℕ} (h : s + t ≤ u) : 0 < inputCount u s t :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- Positivity of `stateCoverage u s t p` whenever `s ≤ p`, `p ≤ u - t`, and `t ≤ u`. -/
theorem stateCoverage_pos {u s t p : ℕ} (hs : s ≤ p) (ht : p ≤ u - t) (htu : t ≤ u) :
    0 < stateCoverage u s t p :=
  Nat.mul_pos (Nat.choose_pos hs) (Nat.choose_pos (by omega))

/-- The finite set of all valid disjoint input pairs `(S, T)` of sizes `s, t` over universe `U`. -/
def validInputs (U : Type*) [Fintype U] [DecidableEq U] (s t : ℕ) :
    Finset (Finset U × Finset U) :=
  Finset.univ.filter fun st ↦ Disjoint st.1 st.2 ∧ st.1.card = s ∧ st.2.card = t

/-- The finite set of valid disjoint inputs `(S, T)` compatible with a fixed positive set `P`
(`S ⊆ P` and `T ⊆ U \ P`). -/
def compatibleInputs {U : Type*} [Fintype U] [DecidableEq U] (s t : ℕ) (P : Finset U) :
    Finset (Finset U × Finset U) :=
  (P.powersetCard s) ×ˢ ((Finset.univ \ P).powersetCard t)

/-- Exact count of valid inputs (`main.tex:214`): `|validInputs U s t| = C(|U|, s) * C(|U|-s, t)`.
-/
theorem card_validInputs_eq (U : Type*) [Fintype U] [DecidableEq U] (s t : ℕ) :
    (validInputs U s t).card = inputCount (Fintype.card U) s t := by
  let sig := ((Finset.univ : Finset U).powersetCard s).sigma fun S ↦
    (Finset.univ \ S).powersetCard t
  have hbij : (validInputs U s t).card = sig.card := by
    refine Finset.card_bij (fun st _ ↦ ⟨st.1, st.2⟩) ?_ ?_ ?_
    · intro st hst
      simp only [validInputs, Finset.mem_filter, Finset.mem_univ, true_and] at hst
      simp only [sig, Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hst.2.1⟩, ?_, hst.2.2⟩
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ x, Finset.disjoint_right.mp hst.1 hx⟩
    · intro a _ b _ h
      cases a; cases b
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro p hp
      simp only [sig, Finset.mem_sigma, Finset.mem_powersetCard] at hp
      refine ⟨(p.1, p.2), ?_, rfl⟩
      simp only [validInputs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hp.1.2, hp.2.2⟩
      rw [Finset.disjoint_right]
      intro x hx
      exact (Finset.mem_sdiff.mp (hp.2.1 hx)).2
  rw [hbij, Finset.card_sigma]
  have hconst : ∀ S ∈ (Finset.univ : Finset U).powersetCard s,
      ((Finset.univ \ S).powersetCard t).card = (Fintype.card U - s).choose t := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hS.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, smul_eq_mul, inputCount]

/-- Exact count of inputs compatible with a positive set `P` of size `p` (`main.tex:216`):
`|compatibleInputs s t P| = C(p, s) * C(|U| - p, t)`. -/
theorem card_compatibleInputs_eq {U : Type*} [Fintype U] [DecidableEq U] (s t : ℕ)
    (P : Finset U) :
    (compatibleInputs s t P).card = stateCoverage (Fintype.card U) s t P.card := by
  rw [compatibleInputs, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, stateCoverage]

/-- Characterization of `p` and `u - p` in terms of `fpp' = (p - s) / (u - s - t)` matching
`main.tex:215-216`. -/
theorem positive_compl_eq_of_fpp' {u s t p : ℕ} (hs : s ≤ p) (hp : p ≤ u - t)
    (hu : s + t < u) :
    let fpp' : ℝ := ((p - s : ℕ) : ℝ) / ((u - s - t : ℕ) : ℝ)
    (p : ℝ) = (s : ℝ) + fpp' * ((u - s - t : ℕ) : ℝ) ∧
      ((u - p : ℕ) : ℝ) = (1 - fpp') * ((u - s - t : ℕ) : ℝ) + (t : ℝ) := by
  intro fpp'
  have hden : ((u - s - t : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : u - s - t ≠ 0)
  have h1 : fpp' * ((u - s - t : ℕ) : ℝ) = ((p - s : ℕ) : ℝ) := div_mul_cancel₀ _ hden
  have hps : (p : ℝ) = (s : ℝ) + ((p - s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hs).symm
  have hup : ((u - p : ℕ) : ℝ) = ((u - s - t : ℕ) : ℝ) - ((p - s : ℕ) : ℝ) + (t : ℝ) := by
    have hnat : u - p + (p - s) = u - s - t + t := by omega
    have hreal : ((u - p : ℕ) : ℝ) + ((p - s : ℕ) : ℝ) = ((u - s - t : ℕ) : ℝ) + (t : ℝ) := by
      exact_mod_cast hnat
    linarith
  constructor
  · rw [h1]; exact hps
  · linarith

/-- Exact finite-universe pigeonhole lower bound for combinatorial FPFS filters (`main.tex:217`):
there exists a positive-set cardinality `p` in the admissible range such that
`I(u, s, t) ≤ |M| * W(u, s, t, p)`. -/
theorem combFPFSFilter_pigeonhole_bound {U M : Type*} [Fintype U] [DecidableEq U] [Fintype M]
    {s t : ℕ} {fpp : ℝ} (C : CombFPFSFilter U s t fpp M) (hu : s + t ≤ Fintype.card U) :
    ∃ p : ℕ, s ≤ p ∧ p ≤ Fintype.card U - t ∧
      (p : ℝ) ≤ (s : ℝ) + fpp * ((Fintype.card U - s - t : ℕ) : ℝ) ∧
      inputCount (Fintype.card U) s t ≤ Fintype.card M * stateCoverage (Fintype.card U) s t p := by
  let validM : Finset M := Finset.univ.filter fun m ↦
    s ≤ (positiveSet C.query m).card ∧
    (positiveSet C.query m).card ≤ Fintype.card U - t ∧
    ((positiveSet C.query m).card : ℝ) ≤
      (s : ℝ) + fpp * ((Fintype.card U - s - t : ℕ) : ℝ)
  have hcover : validInputs U s t ⊆
      validM.biUnion (fun m ↦ compatibleInputs s t (positiveSet C.query m)) := by
    intro st hst
    simp only [validInputs, Finset.mem_filter, Finset.mem_univ, true_and] at hst
    rcases hst with ⟨hST, hS, hT⟩
    set m := C.encode st.1 st.2 hST hS hT
    rw [Finset.mem_biUnion]
    refine ⟨m, ?_, ?_⟩
    · simp only [validM, Finset.mem_filter, Finset.mem_univ, true_and]
      have hb := C.card_positiveSet_bounds hST hS hT
      exact ⟨hb.1, hb.2, C.card_positiveSet_le hST hS hT⟩
    · simp only [compatibleInputs, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨C.subset_positiveSet hST hS hT, hS⟩, ?_, hT⟩
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ x, Finset.disjoint_left.mp (C.disjoint_positiveSet hST hS hT) hx⟩
  have hvalidInputs_nonempty : (validInputs U s t).Nonempty := by
    rw [← Finset.card_pos, card_validInputs_eq]
    exact inputCount_pos hu
  have hvalidM_nonempty : validM.Nonempty := by
    rcases hvalidInputs_nonempty with ⟨st, hst⟩
    rcases Finset.mem_biUnion.mp (hcover hst) with ⟨m, hm, _⟩
    exact ⟨m, hm⟩
  rcases Finset.exists_max_image validM
      (fun m ↦ stateCoverage (Fintype.card U) s t (positiveSet C.query m).card)
      hvalidM_nonempty with ⟨mStar, hmStar, hmax⟩
  have hmStar_spec := (Finset.mem_filter.mp hmStar).2
  refine ⟨(positiveSet C.query mStar).card, hmStar_spec.1, hmStar_spec.2.1, hmStar_spec.2.2, ?_⟩
  calc
    inputCount (Fintype.card U) s t
      = (validInputs U s t).card := (card_validInputs_eq U s t).symm
    _ ≤ (validM.biUnion fun m ↦ compatibleInputs s t (positiveSet C.query m)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ m ∈ validM, (compatibleInputs s t (positiveSet C.query m)).card :=
        Finset.card_biUnion_le
    _ = ∑ m ∈ validM, stateCoverage (Fintype.card U) s t (positiveSet C.query m).card := by
        refine Finset.sum_congr rfl fun m _ ↦ card_compatibleInputs_eq s t _
    _ ≤ ∑ _m ∈ validM, stateCoverage (Fintype.card U) s t (positiveSet C.query mStar).card :=
        Finset.sum_le_sum fun m hm ↦ hmax m hm
    _ = validM.card * stateCoverage (Fintype.card U) s t (positiveSet C.query mStar).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card M * stateCoverage (Fintype.card U) s t (positiveSet C.query mStar).card :=
        Nat.mul_le_mul_right _ (Finset.card_le_univ validM)

/-- Exact finite-universe pigeonhole lower bound for randomized FPFS filters (`main.tex:217`). -/
theorem fpfsFilter_pigeonhole_bound {U M : Type*} [Fintype U] [DecidableEq U] [Fintype M]
    {s t : ℕ} {fpp : ℝ} (F : FPFSFilter U s t fpp M) (hu : s + t ≤ Fintype.card U) :
    ∃ p : ℕ, s ≤ p ∧ p ≤ Fintype.card U - t ∧
      (p : ℝ) ≤ (s : ℝ) + fpp * ((Fintype.card U - s - t : ℕ) : ℝ) ∧
      inputCount (Fintype.card U) s t ≤ Fintype.card M * stateCoverage (Fintype.card U) s t p := by
  rcases fpfsFilter_exists_combFPFSFilter F with ⟨C, _⟩
  exact combFPFSFilter_pigeonhole_bound C hu

/-- Bit-count form of the exact pigeonhole bound: `log₂(I / W) ≤ log₂(|M|)` (`main.tex:217`). -/
theorem fpfsFilter_log2_card_states_ge_log2_div {U M : Type*} [Fintype U] [DecidableEq U]
    [Fintype M] {s t : ℕ} {fpp : ℝ} (F : FPFSFilter U s t fpp M) (hu : s + t ≤ Fintype.card U) :
    ∃ p : ℕ, s ≤ p ∧ p ≤ Fintype.card U - t ∧
      (p : ℝ) ≤ (s : ℝ) + fpp * ((Fintype.card U - s - t : ℕ) : ℝ) ∧
      Real.logb 2 ((inputCount (Fintype.card U) s t : ℝ) /
        (stateCoverage (Fintype.card U) s t p : ℝ)) ≤
        Real.logb 2 (Fintype.card M : ℝ) := by
  rcases fpfsFilter_pigeonhole_bound F hu with ⟨p, hs, hp, hpfpp, hcard⟩
  refine ⟨p, hs, hp, hpfpp, ?_⟩
  have hI_pos : (0 : ℝ) < (inputCount (Fintype.card U) s t : ℝ) := by
    exact_mod_cast inputCount_pos hu
  have hW_pos : (0 : ℝ) < (stateCoverage (Fintype.card U) s t p : ℝ) := by
    exact_mod_cast stateCoverage_pos hs hp (by omega)
  have hdiv_pos : (0 : ℝ) < (inputCount (Fintype.card U) s t : ℝ) /
      (stateCoverage (Fintype.card U) s t p : ℝ) := div_pos hI_pos hW_pos
  have hdiv_le : (inputCount (Fintype.card U) s t : ℝ) /
      (stateCoverage (Fintype.card U) s t p : ℝ) ≤ (Fintype.card M : ℝ) := by
    rw [div_le_iff₀ hW_pos]
    exact_mod_cast hcard
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hdiv_pos hdiv_le

/-! ### 3. Entropy Functionals, Small-`FPP'` Inequality & Exact Minimization (`main.tex:221-232`) -/

/-- Exact asymptotic lower-bound functional `s log₂(1 / fpp') + t log₂(1 / (1 - fpp'))`
(`main.tex:221`). -/
noncomputable def exactLowerBound (s t fpp' : ℝ) : ℝ :=
  s * Real.logb 2 (1 / fpp') + t * Real.logb 2 (1 / (1 - fpp'))

/-- Small-`fpp'` linear approximation `s log₂(1 / fpp') + t * fpp' * log₂(e)`
(`main.tex:225, 229`). -/
noncomputable def approxLowerBound (s t fpp' : ℝ) : ℝ :=
  s * Real.logb 2 (1 / fpp') + t * fpp' * Real.logb 2 (Real.exp 1)

/-- Optimal effective false positive rate minimizing `approxLowerBound s t` on `(0, fpp]`:
`fpp` when `t ≤ 0`, else `min fpp (s / t)`. -/
noncomputable def optApproxFPP (s t fpp : ℝ) : ℝ :=
  if t ≤ 0 then fpp else min fpp (s / t)

/-- Optimal effective false positive rate minimizing `exactLowerBound s t` on `(0, fpp]`:
`min fpp (s / (s + t))`. -/
noncomputable def optExactFPP (s t fpp : ℝ) : ℝ :=
  min fpp (s / (s + t))

/-- Minimum of `approxLowerBound s t` over `0 < fpp' ≤ fpp` (RHS of Eq. `eq:lower-bound`,
`main.tex:229`). -/
noncomputable def optApproxLowerBound (s t fpp : ℝ) : ℝ :=
  approxLowerBound s t (optApproxFPP s t fpp)

/-- Minimum of `exactLowerBound s t` over `0 < fpp' ≤ fpp`. -/
noncomputable def optExactLowerBound (s t fpp : ℝ) : ℝ :=
  exactLowerBound s t (optExactFPP s t fpp)

/-- Fundamental inequality `ln(1 / (1 - ε)) ≥ ε` for `0 ≤ ε < 1` (`main.tex:223`). -/
theorem log_inv_one_sub_ge {ε : ℝ} (hε1 : ε < 1) :
    ε ≤ Real.log (1 / (1 - ε)) := by
  have hpos : 0 < 1 - ε := by linarith
  have hlog : Real.log (1 - ε) ≤ (1 - ε) - 1 := Real.log_le_sub_one_of_pos hpos
  rw [one_div, Real.log_inv]
  linarith

/-- Base-2 form `log₂(1 / (1 - ε)) ≥ ε * log₂(e)` for `ε < 1`. -/
theorem logb_two_inv_one_sub_ge {ε : ℝ} (hε1 : ε < 1) :
    ε * Real.logb 2 (Real.exp 1) ≤ Real.logb 2 (1 / (1 - ε)) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, Real.log_exp, mul_one_div]
  exact div_le_div_of_nonneg_right (log_inv_one_sub_ge hε1) hln2.le

/-- Pointwise dominance `approxLowerBound ≤ exactLowerBound` (`main.tex:225`). -/
theorem approxLowerBound_le_exactLowerBound {s t fpp' : ℝ} (ht : 0 ≤ t) (hfpp1 : fpp' < 1) :
    approxLowerBound s t fpp' ≤ exactLowerBound s t fpp' := by
  unfold approxLowerBound exactLowerBound
  have h := logb_two_inv_one_sub_ge hfpp1
  have hmul : t * (fpp' * Real.logb 2 (Real.exp 1)) ≤ t * Real.logb 2 (1 / (1 - fpp')) :=
    mul_le_mul_of_nonneg_left h ht
  linarith

/-- `optApproxFPP` lies in `(0, fpp]` whenever `0 < s`, `0 ≤ t`, and `0 < fpp`. -/
theorem optApproxFPP_mem {s t fpp : ℝ} (hs : 0 < s) (hfpp : 0 < fpp) :
    0 < optApproxFPP s t fpp ∧ optApproxFPP s t fpp ≤ fpp := by
  unfold optApproxFPP
  split_ifs with ht
  · exact ⟨hfpp, le_rfl⟩
  · push Not at ht
    exact ⟨lt_min hfpp (div_pos hs ht), min_le_left _ _⟩

/-- `optExactFPP` lies in `(0, fpp]` whenever `0 < s`, `0 ≤ t`, and `0 < fpp`. -/
theorem optExactFPP_mem {s t fpp : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hfpp : 0 < fpp) :
    0 < optExactFPP s t fpp ∧ optExactFPP s t fpp ≤ fpp :=
  ⟨lt_min hfpp (div_pos hs (by linarith)), min_le_left _ _⟩

/-- Exact global minimization of `approxLowerBound s t` over `0 < fpp' ≤ fpp` (`main.tex:229`). -/
theorem optApproxLowerBound_le {s t fpp fpp' : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hfpp'0 : 0 < fpp') (hfpp'le : fpp' ≤ fpp) :
    optApproxLowerBound s t fpp ≤ approxLowerBound s t fpp' := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfpp0 : 0 < fpp := lt_of_lt_of_le hfpp'0 hfpp'le
  unfold optApproxLowerBound optApproxFPP approxLowerBound
  split_ifs with ht0
  · have ht_eq : t = 0 := le_antisymm ht0 ht
    subst ht_eq
    simp only [zero_mul, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    exact Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hfpp0)
      (one_div_le_one_div_of_le hfpp'0 hfpp'le)
  · push Not at ht0
    by_cases hreg : s / t ≤ fpp
    · rw [min_eq_right hreg]
      have hdiff : 0 ≤ (s * Real.log (1 / fpp') + t * fpp') -
          (s * Real.log (1 / (s / t)) + t * (s / t)) := by
        have hy : 0 < t * fpp' / s := div_pos (mul_pos ht0 hfpp'0) hs
        have hlog := Real.log_le_sub_one_of_pos hy
        have hlog_eq : Real.log (1 / fpp') - Real.log (1 / (s / t)) = -Real.log (t * fpp' / s) := by
          rw [← Real.log_div (one_div_pos.mpr hfpp'0).ne'
            (one_div_pos.mpr (div_pos hs ht0)).ne']
          have hr : (1 / fpp') / (1 / (s / t)) = (t * fpp' / s)⁻¹ := by
            field_simp [hfpp'0.ne', hs.ne', ht0.ne']
          rw [hr, Real.log_inv]
        have hts : t * (s / t) = s := mul_div_cancel₀ s ht0.ne'
        have hmul := mul_le_mul_of_nonneg_left hlog hs.le
        have hsmul : s * (t * fpp' / s - 1) = t * fpp' - s := by
          field_simp [hs.ne']
        have hsdiff : s * Real.log (1 / fpp') - s * Real.log (1 / (s / t)) =
            -(s * Real.log (t * fpp' / s)) := by
          calc s * Real.log (1 / fpp') - s * Real.log (1 / (s / t))
              = s * (Real.log (1 / fpp') - Real.log (1 / (s / t))) := by ring
            _ = -(s * Real.log (t * fpp' / s)) := by rw [hlog_eq]; ring
        linarith
      simp only [Real.logb, Real.log_exp]
      have hrew : s * (Real.log (1 / (s / t)) / Real.log 2) + t * (s / t) * (1 / Real.log 2) =
          (s * Real.log (1 / (s / t)) + t * (s / t)) / Real.log 2 := by ring
      have hrew' : s * (Real.log (1 / fpp') / Real.log 2) + t * fpp' * (1 / Real.log 2) =
          (s * Real.log (1 / fpp') + t * fpp') / Real.log 2 := by ring
      rw [hrew, hrew']
      exact div_le_div_of_nonneg_right (by linarith) hln2.le
    · push Not at hreg
      rw [min_eq_left hreg.le]
      have hdiff : 0 ≤ (s * Real.log (1 / fpp') + t * fpp') -
          (s * Real.log (1 / fpp) + t * fpp) := by
        have hratio : 0 < fpp' / fpp := div_pos hfpp'0 hfpp0
        have hlog := Real.log_le_sub_one_of_pos hratio
        have hlog_eq : Real.log (1 / fpp') - Real.log (1 / fpp) = -Real.log (fpp' / fpp) := by
          rw [← Real.log_div (one_div_pos.mpr hfpp'0).ne' (one_div_pos.mpr hfpp0).ne']
          have hr : (1 / fpp') / (1 / fpp) = (fpp' / fpp)⁻¹ := by
            field_simp [hfpp'0.ne', hfpp0.ne']
          rw [hr, Real.log_inv]
        have hmul : s * (1 - fpp' / fpp) ≤ s * (Real.log (1 / fpp') - Real.log (1 / fpp)) := by
          rw [hlog_eq]; nlinarith
        have htfpp : t * fpp ≤ s := by
          have := (lt_div_iff₀ ht0).mp hreg
          linarith
        have hlin : t * (fpp - fpp') ≤ s * (1 - fpp' / fpp) := by
          have h1 : s * (1 - fpp' / fpp) = (s / fpp) * (fpp - fpp') := by
            field_simp [hfpp0.ne']
          rw [h1]
          have hts : t ≤ s / fpp := (le_div_iff₀ hfpp0).mpr htfpp
          exact mul_le_mul_of_nonneg_right hts (by linarith)
        linarith
      simp only [Real.logb, Real.log_exp]
      have hrew : s * (Real.log (1 / fpp) / Real.log 2) + t * fpp * (1 / Real.log 2) =
          (s * Real.log (1 / fpp) + t * fpp) / Real.log 2 := by ring
      have hrew' : s * (Real.log (1 / fpp') / Real.log 2) + t * fpp' * (1 / Real.log 2) =
          (s * Real.log (1 / fpp') + t * fpp') / Real.log 2 := by ring
      rw [hrew, hrew']
      exact div_le_div_of_nonneg_right (by linarith) hln2.le

/-- Exact global minimization of `exactLowerBound s t` over `0 < fpp' ≤ fpp < 1`. -/
theorem optExactLowerBound_le {s t fpp fpp' : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hfpp1 : fpp < 1) (hfpp'0 : 0 < fpp') (hfpp'le : fpp' ≤ fpp) :
    optExactLowerBound s t fpp ≤ exactLowerBound s t fpp' := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfpp0 : 0 < fpp := lt_of_lt_of_le hfpp'0 hfpp'le
  have hfpp'1 : fpp' < 1 := lt_of_le_of_lt hfpp'le hfpp1
  have hst_pos : 0 < s + t := by linarith
  unfold optExactLowerBound optExactFPP exactLowerBound
  by_cases hreg : s / (s + t) ≤ fpp
  · rw [min_eq_right hreg]
    set x₀ := s / (s + t)
    have hx₀0 : 0 < x₀ := div_pos hs hst_pos
    have hx₀1 : 1 - x₀ = t / (s + t) := by
      dsimp [x₀]; field_simp [hst_pos.ne']; ring
    have hdiff : 0 ≤ (s * Real.log (1 / fpp') + t * Real.log (1 / (1 - fpp'))) -
        (s * Real.log (1 / x₀) + t * Real.log (1 / (1 - x₀))) := by
      have hlog1 : Real.log (fpp' / x₀) ≤ fpp' / x₀ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hfpp'0 hx₀0)
      have heq1 : Real.log (1 / fpp') - Real.log (1 / x₀) = -Real.log (fpp' / x₀) := by
        rw [← Real.log_div (one_div_pos.mpr hfpp'0).ne' (one_div_pos.mpr hx₀0).ne']
        have hr : (1 / fpp') / (1 / x₀) = (fpp' / x₀)⁻¹ := by
          field_simp [hfpp'0.ne', hx₀0.ne']
        rw [hr, Real.log_inv]
      by_cases ht0 : t = 0
      · subst ht0
        have hx₀_eq : x₀ = 1 := by dsimp [x₀]; rw [add_zero]; exact div_self hs.ne'
        linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have h1x₀_pos : 0 < 1 - x₀ := by rw [hx₀1]; exact div_pos ht_pos hst_pos
        have h1fpp'_pos : 0 < 1 - fpp' := by linarith
        have hlog2 : Real.log ((1 - fpp') / (1 - x₀)) ≤ (1 - fpp') / (1 - x₀) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos h1fpp'_pos h1x₀_pos)
        have heq2 : Real.log (1 / (1 - fpp')) - Real.log (1 / (1 - x₀)) =
            -Real.log ((1 - fpp') / (1 - x₀)) := by
          rw [← Real.log_div (one_div_pos.mpr h1fpp'_pos).ne' (one_div_pos.mpr h1x₀_pos).ne']
          have hr : (1 / (1 - fpp')) / (1 / (1 - x₀)) = ((1 - fpp') / (1 - x₀))⁻¹ := by
            field_simp [h1fpp'_pos.ne', h1x₀_pos.ne']
          rw [hr, Real.log_inv]
        have hsum_zero : s * (fpp' / x₀ - 1) + t * ((1 - fpp') / (1 - x₀) - 1) = 0 := by
          rw [hx₀1]
          dsimp [x₀]
          field_simp [hs.ne', ht_pos.ne', hst_pos.ne']
          ring
        have hm1 : s * Real.log (fpp' / x₀) ≤ s * (fpp' / x₀ - 1) :=
          mul_le_mul_of_nonneg_left hlog1 hs.le
        have hm2 : t * Real.log ((1 - fpp') / (1 - x₀)) ≤ t * ((1 - fpp') / (1 - x₀) - 1) :=
          mul_le_mul_of_nonneg_left hlog2 ht
        have hs1 : s * Real.log (1 / fpp') - s * Real.log (1 / x₀) =
            -(s * Real.log (fpp' / x₀)) := by
          calc s * Real.log (1 / fpp') - s * Real.log (1 / x₀)
              = s * (Real.log (1 / fpp') - Real.log (1 / x₀)) := by ring
            _ = -(s * Real.log (fpp' / x₀)) := by rw [heq1]; ring
        have ht1 : t * Real.log (1 / (1 - fpp')) - t * Real.log (1 / (1 - x₀)) =
            -(t * Real.log ((1 - fpp') / (1 - x₀))) := by
          calc t * Real.log (1 / (1 - fpp')) - t * Real.log (1 / (1 - x₀))
              = t * (Real.log (1 / (1 - fpp')) - Real.log (1 / (1 - x₀))) := by ring
            _ = -(t * Real.log ((1 - fpp') / (1 - x₀))) := by rw [heq2]; ring
        linarith
    simp only [Real.logb]
    have hrew1 : s * (Real.log (1 / x₀) / Real.log 2) + t * (Real.log (1 / (1 - x₀)) / Real.log 2) =
        (s * Real.log (1 / x₀) + t * Real.log (1 / (1 - x₀))) / Real.log 2 := by ring
    have hrew2 : s * (Real.log (1 / fpp') / Real.log 2) +
        t * (Real.log (1 / (1 - fpp')) / Real.log 2) =
        (s * Real.log (1 / fpp') + t * Real.log (1 / (1 - fpp'))) / Real.log 2 := by ring
    rw [hrew1, hrew2]
    exact div_le_div_of_nonneg_right (by linarith) hln2.le
  · push Not at hreg
    rw [min_eq_left hreg.le]
    have h1fpp_pos : 0 < 1 - fpp := by linarith
    have h1fpp'_pos : 0 < 1 - fpp' := by linarith
    have hdiff : 0 ≤ (s * Real.log (1 / fpp') + t * Real.log (1 / (1 - fpp'))) -
        (s * Real.log (1 / fpp) + t * Real.log (1 / (1 - fpp))) := by
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos hfpp'0 hfpp0)
      have heq1 : Real.log (1 / fpp') - Real.log (1 / fpp) = -Real.log (fpp' / fpp) := by
        rw [← Real.log_div (one_div_pos.mpr hfpp'0).ne' (one_div_pos.mpr hfpp0).ne']
        have hr : (1 / fpp') / (1 / fpp) = (fpp' / fpp)⁻¹ := by
          field_simp [hfpp'0.ne', hfpp0.ne']
        rw [hr, Real.log_inv]
      have hlog2 := Real.log_le_sub_one_of_pos (div_pos h1fpp'_pos h1fpp_pos)
      have heq2 : Real.log (1 / (1 - fpp')) - Real.log (1 / (1 - fpp)) =
          -Real.log ((1 - fpp') / (1 - fpp)) := by
        rw [← Real.log_div (one_div_pos.mpr h1fpp'_pos).ne' (one_div_pos.mpr h1fpp_pos).ne']
        have hr : (1 / (1 - fpp')) / (1 / (1 - fpp)) = ((1 - fpp') / (1 - fpp))⁻¹ := by
          field_simp [h1fpp'_pos.ne', h1fpp_pos.ne']
        rw [hr, Real.log_inv]
      have hm1 : s * (1 - fpp' / fpp) ≤ s * (Real.log (1 / fpp') - Real.log (1 / fpp)) := by
        rw [heq1]; nlinarith
      have hm2 : t * (1 - (1 - fpp') / (1 - fpp)) ≤
          t * (Real.log (1 / (1 - fpp')) - Real.log (1 / (1 - fpp))) := by
        rw [heq2]; nlinarith
      have hcoeff : 0 ≤ s / fpp - t / (1 - fpp) := by
        have hlt : fpp * (s + t) < s := (lt_div_iff₀ hst_pos).mp hreg
        have hst' : t * fpp < s * (1 - fpp) := by linarith
        have hdiv : t / (1 - fpp) < s / fpp := by
          rw [div_lt_div_iff₀ h1fpp_pos hfpp0]; linarith
        linarith
      have hcomb : s * (1 - fpp' / fpp) + t * (1 - (1 - fpp') / (1 - fpp)) =
          (s / fpp - t / (1 - fpp)) * (fpp - fpp') := by
        field_simp [hfpp0.ne', h1fpp_pos.ne']; ring
      have hnonneg : 0 ≤ (s / fpp - t / (1 - fpp)) * (fpp - fpp') :=
        mul_nonneg hcoeff (by linarith)
      linarith
    simp only [Real.logb]
    have hrew1 : s * (Real.log (1 / fpp) / Real.log 2) +
        t * (Real.log (1 / (1 - fpp)) / Real.log 2) =
        (s * Real.log (1 / fpp) + t * Real.log (1 / (1 - fpp))) / Real.log 2 := by ring
    have hrew2 : s * (Real.log (1 / fpp') / Real.log 2) +
        t * (Real.log (1 / (1 - fpp')) / Real.log 2) =
        (s * Real.log (1 / fpp') + t * Real.log (1 / (1 - fpp'))) / Real.log 2 := by ring
    rw [hrew1, hrew2]
    exact div_le_div_of_nonneg_right (by linarith) hln2.le

/-- `optApproxLowerBound` is bounded above by `optExactLowerBound`. -/
theorem optApproxLowerBound_le_optExactLowerBound {s t fpp : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hfpp0 : 0 < fpp) (hfpp1 : fpp < 1) :
    optApproxLowerBound s t fpp ≤ optExactLowerBound s t fpp := by
  have hmem := optExactFPP_mem hs ht hfpp0
  exact (optApproxLowerBound_le hs ht hmem.1 hmem.2).trans
    (approxLowerBound_le_exactLowerBound ht (lt_of_le_of_lt hmem.2 hfpp1))

/-- Specialization of `approxLowerBound` at dyadic false positive rate `fpp' = 2^{-r}`:
`approxLowerBound s t (1 / 2^r) = s * r + t * (1 / 2^r) * log₂(e)`. -/
theorem approxLowerBound_one_div_two_pow (s t : ℝ) (r : ℕ) :
    approxLowerBound s t (1 / (2 : ℝ) ^ r) =
      s * (r : ℝ) + t * (1 / (2 : ℝ) ^ r) * Real.logb 2 (Real.exp 1) := by
  unfold approxLowerBound
  rw [one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Two-regime analysis (`main.tex:231-232`), Regime 1: when `t * fpp ≤ s`, the minimum of
`approxLowerBound` over `(0, fpp]` is attained at `fpp' = fpp`. -/
theorem optApproxLowerBound_regime_small_t {s t fpp : ℝ} (hreg : t * fpp ≤ s) :
    optApproxFPP s t fpp = fpp ∧ optApproxLowerBound s t fpp = approxLowerBound s t fpp := by
  unfold optApproxLowerBound optApproxFPP
  split_ifs with ht0
  · exact ⟨rfl, rfl⟩
  · push Not at ht0
    have hle : fpp ≤ s / t := (le_div_iff₀ ht0).mpr (by linarith)
    simp [min_eq_left hle]

/-- Two-regime analysis (`main.tex:231-232`), Regime 2: when `s < t * fpp` (large `t / s`), the
minimum of `approxLowerBound` is attained at a strictly smaller false positive rate
`fpp' = s / t < fpp`, yielding strictly smaller space than evaluating at `fpp`. -/
theorem optApproxLowerBound_regime_large_t {s t fpp : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hreg : s < t * fpp) :
    optApproxFPP s t fpp = s / t ∧ optApproxFPP s t fpp < fpp ∧
      optApproxLowerBound s t fpp = s * Real.logb 2 (Real.exp 1 * t / s) ∧
      optApproxLowerBound s t fpp < approxLowerBound s t fpp := by
  have hlt : s / t < fpp := (div_lt_iff₀ ht).mpr (by linarith)
  have hfpp_eq : optApproxFPP s t fpp = s / t := by
    simp [optApproxFPP, not_le.mpr ht, min_eq_right hlt.le]
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hval : optApproxLowerBound s t fpp = s * Real.logb 2 (Real.exp 1 * t / s) := by
    unfold optApproxLowerBound approxLowerBound
    rw [hfpp_eq]
    have h1 : 1 / (s / t) = t / s := by field_simp [hs.ne', ht.ne']
    have h2 : t * (s / t) = s := mul_div_cancel₀ s ht.ne'
    rw [h1, h2]
    have hlog : Real.logb 2 (Real.exp 1 * t / s) =
        Real.logb 2 (t / s) + Real.logb 2 (Real.exp 1) := by
      rw [mul_div_assoc, Real.logb_mul (Real.exp_pos 1).ne' (div_pos ht hs).ne', add_comm]
    rw [hlog]; ring
  have hstrict : optApproxLowerBound s t fpp < approxLowerBound s t fpp := by
    unfold optApproxLowerBound approxLowerBound
    rw [hfpp_eq]
    have hy : 1 < t * fpp / s := (one_lt_div hs).mpr hreg
    have hy0 : 0 < t * fpp / s := by linarith
    have hlog_lt : Real.log (t * fpp / s) < t * fpp / s - 1 :=
      Real.log_lt_sub_one_of_pos hy0 hy.ne'
    have hlog_eq : Real.log (1 / fpp) - Real.log (1 / (s / t)) = -Real.log (t * fpp / s) := by
      have hfpp0 : 0 < fpp := lt_trans (div_pos hs ht) hlt
      rw [← Real.log_div (one_div_pos.mpr hfpp0).ne' (one_div_pos.mpr (div_pos hs ht)).ne']
      have hr : (1 / fpp) / (1 / (s / t)) = (t * fpp / s)⁻¹ := by
        field_simp [hfpp0.ne', hs.ne', ht.ne']
      rw [hr, Real.log_inv]
    have hts : t * (s / t) = s := mul_div_cancel₀ s ht.ne'
    have hsmul : s * (t * fpp / s - 1) = t * fpp - s := by field_simp [hs.ne']
    have hsdiff : s * Real.log (1 / fpp) - s * Real.log (1 / (s / t)) =
        -(s * Real.log (t * fpp / s)) := by
      calc s * Real.log (1 / fpp) - s * Real.log (1 / (s / t))
          = s * (Real.log (1 / fpp) - Real.log (1 / (s / t))) := by ring
        _ = -(s * Real.log (t * fpp / s)) := by rw [hlog_eq]; ring
    have hnum : s * Real.log (1 / (s / t)) + t * (s / t) < s * Real.log (1 / fpp) + t * fpp := by
      have hm := mul_lt_mul_of_pos_left hlog_lt hs
      linarith
    simp only [Real.logb, Real.log_exp]
    have hrew1 : s * (Real.log (1 / (s / t)) / Real.log 2) + t * (s / t) * (1 / Real.log 2) =
        (s * Real.log (1 / (s / t)) + t * (s / t)) / Real.log 2 := by ring
    have hrew2 : s * (Real.log (1 / fpp) / Real.log 2) + t * fpp * (1 / Real.log 2) =
        (s * Real.log (1 / fpp) + t * fpp) / Real.log 2 := by ring
    rw [hrew1, hrew2]
    exact div_lt_div_of_pos_right hnum hln2
  exact ⟨hfpp_eq, hfpp_eq.symm ▸ hlt, hval, hstrict⟩

/-! ### 4. Descending-Factorial Bounds and Exact Asymptotics (`main.tex:217-222`) -/

private theorem descFactorial_le_pow (n k : ℕ) : n.descFactorial k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

private theorem sub_pow_le_descFactorial (n k : ℕ) : (n - k) ^ k ≤ n.descFactorial k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le n k |>.trans (Nat.le_succ n)) (ih n)

private theorem abs_log_one_add_le {e : ℝ} (he : |e| ≤ 1 / 2) :
    |Real.log (1 + e)| ≤ 2 * |e| := by
  have hpos : 0 < 1 + e := by
    have := abs_le.mp he
    linarith
  have hup : Real.log (1 + e) ≤ 2 * |e| := by
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : e ≤ |e| := le_abs_self e
    linarith [abs_nonneg e]
  have hlo : -(2 * |e|) ≤ Real.log (1 + e) := by
    have hinv : 0 < 1 / (1 + e) := one_div_pos.mpr hpos
    have h1 := Real.log_le_sub_one_of_pos hinv
    rw [one_div, Real.log_inv] at h1
    have h2 : 1 / (1 + e) - 1 = (-e) / (1 + e) := by field_simp [hpos.ne']; ring
    have hden : (1 : ℝ) / 2 ≤ 1 + e := by
      have := abs_le.mp he
      linarith
    have hdiv : (-e) / (1 + e) ≤ 2 * |e| := by
      rw [div_le_iff₀ hpos]
      have habs : -e ≤ |e| := neg_le_abs e
      nlinarith [abs_nonneg e]
    rw [← one_div] at h1
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

private theorem abs_log_descFactorial_div_pow_le {n k : ℕ} (h2k : 2 * k ≤ n) (hn : 0 < n) :
    |Real.log ((n.descFactorial k : ℝ) / (n : ℝ) ^ k)| ≤ 2 * (k : ℝ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hdesc_pos : (0 : ℝ) < (n.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (by
      have hle := sub_pow_le_descFactorial n k
      have hp : 0 < (n - k) ^ k := pow_pos (by omega) k
      omega))
  have hle1 : (n.descFactorial k : ℝ) / (n : ℝ) ^ k ≤ 1 := by
    rw [div_le_one (pow_pos hn_pos k)]
    exact_mod_cast descFactorial_le_pow n k
  have hge : ((n - k : ℕ) : ℝ) ^ k / (n : ℝ) ^ k ≤ (n.descFactorial k : ℝ) / (n : ℝ) ^ k := by
    refine div_le_div_of_nonneg_right ?_ (pow_pos hn_pos k).le
    exact_mod_cast sub_pow_le_descFactorial n k
  have hlog_nonpos : Real.log ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) ≤ 0 :=
    Real.log_nonpos (div_pos hdesc_pos (pow_pos hn_pos k)).le hle1
  rw [abs_of_nonpos hlog_nonpos]
  have hpow : ((n - k : ℕ) : ℝ) ^ k / (n : ℝ) ^ k = (1 + (-(k : ℝ) / (n : ℝ))) ^ k := by
    rw [← div_pow]
    congr 1
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      exact_mod_cast Nat.cast_sub (by omega : k ≤ n)
    rw [hsub]
    field_simp [hn_pos.ne']
    ring
  have hlog_ge : (k : ℝ) * Real.log (1 + (-(k : ℝ) / (n : ℝ))) ≤
      Real.log ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) := by
    have hpos_pow : 0 < ((n - k : ℕ) : ℝ) ^ k / (n : ℝ) ^ k :=
      div_pos (pow_pos hnk_pos k) (pow_pos hn_pos k)
    have hm := Real.log_le_log hpos_pow hge
    rw [hpow, Real.log_pow] at hm
    exact hm
  have he_abs : |-(k : ℝ) / (n : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hn_pos,
      div_le_iff₀ hn_pos]
    have h2k_r : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    linarith
  have habs := abs_log_one_add_le he_abs
  have hlo : -(2 * ((k : ℝ) / (n : ℝ))) ≤ Real.log (1 + (-(k : ℝ) / (n : ℝ))) := by
    have := (abs_le.mp habs).1
    rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hn_pos] at this
    exact this
  have hmul : (k : ℝ) * (-(2 * ((k : ℝ) / (n : ℝ)))) ≤
      (k : ℝ) * Real.log (1 + (-(k : ℝ) / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg k)
  have hring : (k : ℝ) * (-(2 * ((k : ℝ) / (n : ℝ)))) = -(2 * (k : ℝ) ^ 2 / (n : ℝ)) := by ring
  linarith

private theorem inputCount_div_coverage_decomp {u s t p : ℕ} {α : ℝ}
    (hu : 0 < u) (hp : 0 < p) (hup : 0 < u - p) (hα0 : 0 < α) (hα1 : α < 1) :
    (inputCount u s t : ℝ) / (stateCoverage u s t p : ℝ) =
      ((u.descFactorial (s + t) : ℝ) / (u : ℝ) ^ (s + t)) /
      (((p.descFactorial s : ℝ) / (p : ℝ) ^ s) *
        (((u - p).descFactorial t : ℝ) / ((u - p : ℕ) : ℝ) ^ t) *
        ((p : ℝ) / (α * (u : ℝ))) ^ s *
        (((u - p : ℕ) : ℝ) / ((1 - α) * (u : ℝ))) ^ t) *
      ((1 / α) ^ s * (1 / (1 - α)) ^ t) := by
  have hu_ne : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hup_ne : ((u - p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hup.ne'
  have h1α_ne : (1 - α) ≠ 0 := by linarith
  have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) * (Nat.factorial t : ℝ) :=
    mul_pos (by exact_mod_cast Nat.factorial_pos s) (by exact_mod_cast Nat.factorial_pos t)
  have hI : (inputCount u s t : ℝ) =
      (u.descFactorial (s + t) : ℝ) / ((Nat.factorial s : ℝ) * (Nat.factorial t : ℝ)) := by
    rw [eq_div_iff hfact_pos.ne']
    exact_mod_cast inputCount_mul_fact_eq_descFactorial u s t
  have hW : (stateCoverage u s t p : ℝ) =
      ((p.descFactorial s : ℝ) * ((u - p).descFactorial t : ℝ)) /
        ((Nat.factorial s : ℝ) * (Nat.factorial t : ℝ)) := by
    rw [eq_div_iff hfact_pos.ne']
    exact_mod_cast stateCoverage_mul_fact_eq_descFactorial u s t p
  rw [hI, hW, div_div_div_cancel_right₀ hfact_pos.ne']
  rw [pow_add (u : ℝ) s t, div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow]
  field_simp [hu_ne, hp_ne, hup_ne, hα0.ne', h1α_ne]
  simp

private theorem log_decomp_inputCount_div_coverage {u s t p : ℕ} {α : ℝ}
    (hs : s ≤ p) (hp : p ≤ u - t) (hu : s + t < u)
    (hp_pos_nat : 0 < p) (hup_pos_nat : 0 < u - p) (hα0 : 0 < α) (hα1 : α < 1) :
    Real.log ((inputCount u s t : ℝ) / (stateCoverage u s t p : ℝ)) -
      ((s : ℝ) * Real.log (1 / α) + (t : ℝ) * Real.log (1 / (1 - α))) =
    Real.log ((u.descFactorial (s + t) : ℝ) / (u : ℝ) ^ (s + t)) -
      Real.log ((p.descFactorial s : ℝ) / (p : ℝ) ^ s) -
      Real.log (((u - p).descFactorial t : ℝ) / ((u - p : ℕ) : ℝ) ^ t) -
      (s : ℝ) * Real.log ((p : ℝ) / (α * (u : ℝ))) -
      (t : ℝ) * Real.log (((u - p : ℕ) : ℝ) / ((1 - α) * (u : ℝ))) := by
  have hu_pos_nat : 0 < u := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hup_pos : (0 : ℝ) < ((u - p : ℕ) : ℝ) := by exact_mod_cast hup_pos_nat
  have h1α_pos : 0 < 1 - α := by linarith
  have hdesc_u_pos : (0 : ℝ) < (u.descFactorial (s + t) : ℝ) := by
    have h1 := inputCount_mul_fact_eq_descFactorial u s t
    have h2 : 0 < inputCount u s t * (Nat.factorial s * Nat.factorial t) :=
      Nat.mul_pos (inputCount_pos hu.le) (Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos t))
    exact_mod_cast (h1 ▸ h2)
  have hdesc_p_pos : (0 : ℝ) < (p.descFactorial s : ℝ) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose p s
    have h2 : 0 < Nat.factorial s * p.choose s :=
      Nat.mul_pos (Nat.factorial_pos s) (Nat.choose_pos hs)
    exact_mod_cast (h1.symm ▸ h2)
  have hdesc_up_pos : (0 : ℝ) < ((u - p).descFactorial t : ℝ) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (u - p) t
    have h2 : 0 < Nat.factorial t * (u - p).choose t :=
      Nat.mul_pos (Nat.factorial_pos t) (Nat.choose_pos (by omega))
    exact_mod_cast (h1.symm ▸ h2)
  rw [inputCount_div_coverage_decomp hu_pos_nat hp_pos_nat hup_pos_nat hα0 hα1]
  have hA : (0 : ℝ) < (u.descFactorial (s + t) : ℝ) / (u : ℝ) ^ (s + t) :=
    div_pos hdesc_u_pos (pow_pos hu_pos _)
  have hB1 : (0 : ℝ) < (p.descFactorial s : ℝ) / (p : ℝ) ^ s :=
    div_pos hdesc_p_pos (pow_pos hp_pos _)
  have hB2 : (0 : ℝ) < ((u - p).descFactorial t : ℝ) / ((u - p : ℕ) : ℝ) ^ t :=
    div_pos hdesc_up_pos (pow_pos hup_pos _)
  have hB3 : (0 : ℝ) < ((p : ℝ) / (α * (u : ℝ))) ^ s :=
    pow_pos (div_pos hp_pos (mul_pos hα0 hu_pos)) _
  have hB4 : (0 : ℝ) < (((u - p : ℕ) : ℝ) / ((1 - α) * (u : ℝ))) ^ t :=
    pow_pos (div_pos hup_pos (mul_pos h1α_pos hu_pos)) _
  have hC1 : (0 : ℝ) < (1 / α) ^ s := pow_pos (one_div_pos.mpr hα0) _
  have hC2 : (0 : ℝ) < (1 / (1 - α)) ^ t := pow_pos (one_div_pos.mpr h1α_pos) _
  rw [Real.log_mul (div_pos hA (mul_pos (mul_pos (mul_pos hB1 hB2) hB3) hB4)).ne'
    (mul_pos hC1 hC2).ne']
  rw [Real.log_div hA.ne' (mul_pos (mul_pos (mul_pos hB1 hB2) hB3) hB4).ne']
  rw [Real.log_mul (mul_pos (mul_pos hB1 hB2) hB3).ne' hB4.ne']
  rw [Real.log_mul (mul_pos hB1 hB2).ne' hB3.ne']
  rw [Real.log_mul hB1.ne' hB2.ne']
  rw [Real.log_mul hC1.ne' hC2.ne']
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  ring

private theorem mul_add_le_two_max_sq {a b : ℝ} : a * (a + b) ≤ 2 * max (a ^ 2) (b ^ 2) := by
  have h1 : a ^ 2 ≤ max (a ^ 2) (b ^ 2) := le_max_left _ _
  have h2 : b ^ 2 ≤ max (a ^ 2) (b ^ 2) := le_max_right _ _
  nlinarith [sq_nonneg (a - b)]

private theorem add_sq_le_four_max_sq {a b : ℝ} : (a + b) ^ 2 ≤ 4 * max (a ^ 2) (b ^ 2) := by
  have h1 : a ^ 2 ≤ max (a ^ 2) (b ^ 2) := le_max_left _ _
  have h2 : b ^ 2 ≤ max (a ^ 2) (b ^ 2) := le_max_right _ _
  nlinarith [sq_nonneg (a - b)]

private theorem log_ratio_term_bound {a b c d M2 δ u : ℝ}
    (ha : 0 ≤ a) (hM : a * b ≤ 2 * M2) (hδu : 0 < δ * u)
    (he : |c| ≤ b / (δ * u)) (hdom : 2 * b ≤ δ * u) (hrat : d = 1 + c) :
    |a * Real.log d| ≤ 4 * (M2 / (δ * u)) := by
  rw [abs_mul, abs_of_nonneg ha, hrat]
  have he_half : |c| ≤ 1 / 2 := he.trans (by rw [div_le_iff₀ hδu]; linarith)
  have hlog := (abs_log_one_add_le he_half).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  calc a * |Real.log (1 + c)|
      ≤ a * (2 * (b / (δ * u))) := mul_le_mul_of_nonneg_left hlog ha
    _ = 2 * (a * b) / (δ * u) := by ring
    _ ≤ 2 * (2 * M2) / (δ * u) := div_le_div_of_nonneg_right (by linarith) hδu.le
    _ = 4 * (M2 / (δ * u)) := by ring

/-- Explicit finite-universe error bound for `log₂(I / W)` (`main.tex:217-222`): whenever
`2 * (s + t) ≤ min(fpp', 1 - fpp') * u` with `fpp' = (p - s) / (u - s - t) ∈ (0, 1)`,
`|log₂(I / W) - exactLowerBound s t fpp'| ≤ (20 / ln 2) * max(s², t²) / (min(fpp', 1 - fpp') * u)`.
-/
theorem abs_log2_inputCount_div_coverage_sub_le {u s t p : ℕ}
    (hs : s ≤ p) (hp : p ≤ u - t) (hu : s + t < u)
    (hfpp'0 : 0 < ((p - s : ℕ) : ℝ) / ((u - s - t : ℕ) : ℝ))
    (hfpp'1 : ((p - s : ℕ) : ℝ) / ((u - s - t : ℕ) : ℝ) < 1)
    (hdom : 2 * ((s + t : ℕ) : ℝ) ≤
      min (((p - s : ℕ) : ℝ) / ((u - s - t : ℕ) : ℝ))
        (1 - ((p - s : ℕ) : ℝ) / ((u - s - t : ℕ) : ℝ)) * (u : ℝ)) :
    |Real.logb 2 ((inputCount u s t : ℝ) / (stateCoverage u s t p : ℝ)) -
      exactLowerBound (s : ℝ) (t : ℝ) (((p - s : ℕ) : ℝ) / ((u - s - t : ℕ) : ℝ))| ≤
      (20 / Real.log 2) *
        (max ((s : ℝ) ^ 2) ((t : ℝ) ^ 2) /
          (min (((p - s : ℕ) : ℝ) / ((u - s - t : ℕ) : ℝ))
            (1 - ((p - s : ℕ) : ℝ) / ((u - s - t : ℕ) : ℝ)) * (u : ℝ))) := by
  set α : ℝ := ((p - s : ℕ) : ℝ) / ((u - s - t : ℕ) : ℝ)
  set δ : ℝ := min α (1 - α)
  set M2 : ℝ := max ((s : ℝ) ^ 2) ((t : ℝ) ^ 2)
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hδ_pos : 0 < δ := lt_min hfpp'0 (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := by
    by_cases h : α ≤ 1 / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hδu_pos : 0 < δ * (u : ℝ) := mul_pos hδ_pos hu_pos
  have hst_quarter : 2 * ((s + t : ℕ) : ℝ) ≤ (u : ℝ) / 2 := by
    calc 2 * ((s + t : ℕ) : ℝ) ≤ δ * (u : ℝ) := hdom
      _ ≤ (1 / 2) * (u : ℝ) := mul_le_mul_of_nonneg_right hδ_le_half hu_pos.le
      _ = (u : ℝ) / 2 := by ring
  have h2st_u : 2 * (s + t) ≤ u := by
    have : (2 * ((s + t : ℕ) : ℝ)) ≤ (u : ℝ) := by linarith
    exact_mod_cast this
  have hust_ge : (u : ℝ) / 2 ≤ ((u - s - t : ℕ) : ℝ) := by
    have hsub : ((u - s - t : ℕ) : ℝ) = (u : ℝ) - ((s + t : ℕ) : ℝ) := by
      rw [Nat.sub_sub u s t, Nat.cast_sub (by omega : s + t ≤ u)]
    linarith
  have hp_pos_nat : 0 < p := by
    have : 0 < p - s := by
      by_contra h0
      have hps0 : p - s = 0 := by omega
      simp [α, hps0] at hfpp'0
    omega
  have hup_pos_nat : 0 < u - p := by
    have hden_pos : (0 : ℝ) < ((u - s - t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < u - s - t)
    have hlt : ((p - s : ℕ) : ℝ) < ((u - s - t : ℕ) : ℝ) := (div_lt_one hden_pos).mp hfpp'1
    have hnat : p - s < u - s - t := by exact_mod_cast hlt
    omega
  have hdecomp := positive_compl_eq_of_fpp' hs hp hu
  have hp_eq : (p : ℝ) = (s : ℝ) + α * ((u - s - t : ℕ) : ℝ) := hdecomp.1
  have hup_eq : ((u - p : ℕ) : ℝ) = (1 - α) * ((u - s - t : ℕ) : ℝ) + (t : ℝ) := hdecomp.2
  have h1α_pos : 0 < 1 - α := by linarith
  have hα_ge : δ * ((u : ℝ) / 2) ≤ α * ((u - s - t : ℕ) : ℝ) :=
    mul_le_mul (min_le_left _ _) hust_ge (by linarith) hfpp'0.le
  have h1α_ge : δ * ((u : ℝ) / 2) ≤ (1 - α) * ((u - s - t : ℕ) : ℝ) :=
    mul_le_mul (min_le_right _ _) hust_ge (by linarith) h1α_pos.le
  have hp_ge_half : δ * (u : ℝ) / 2 ≤ (p : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hup_ge_half : δ * (u : ℝ) / 2 ≤ ((u - p : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have h2s_p : 2 * s ≤ p := by
    have h1 : (s : ℝ) ≤ ((s + t : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right s t
    have h2 : (2 : ℝ) * (s : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast h2
  have h2t_up : 2 * t ≤ u - p := by
    have h1 : (t : ℝ) ≤ ((s + t : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left t s
    have h2 : (2 : ℝ) * (t : ℝ) ≤ ((u - p : ℕ) : ℝ) := by linarith
    exact_mod_cast h2
  have hlog_decomp :=
    log_decomp_inputCount_div_coverage hs hp hu hp_pos_nat hup_pos_nat hfpp'0 hfpp'1
  have hs2_le : (s : ℝ) ^ 2 ≤ M2 := le_max_left _ _
  have ht2_le : (t : ℝ) ^ 2 ≤ M2 := le_max_right _ _
  have hst2_le : ((s + t : ℕ) : ℝ) ^ 2 ≤ 4 * M2 := by
    rw [Nat.cast_add]; exact add_sq_le_four_max_sq
  have hT1 : |Real.log ((u.descFactorial (s + t) : ℝ) / (u : ℝ) ^ (s + t))| ≤
      4 * (M2 / (δ * (u : ℝ))) := by
    have hb := abs_log_descFactorial_div_pow_le h2st_u (by omega : 0 < u)
    calc |Real.log ((u.descFactorial (s + t) : ℝ) / (u : ℝ) ^ (s + t))|
        ≤ 2 * ((s + t : ℕ) : ℝ) ^ 2 / (u : ℝ) := hb
      _ ≤ 2 * (4 * M2) / (u : ℝ) := div_le_div_of_nonneg_right (by linarith) hu_pos.le
      _ = 4 * (M2 / ((1 / 2) * (u : ℝ))) := by ring
      _ ≤ 4 * (M2 / (δ * (u : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact div_le_div_of_nonneg_left (le_trans (sq_nonneg _) hs2_le) hδu_pos
            (mul_le_mul_of_nonneg_right hδ_le_half hu_pos.le)
  have hT2 : |Real.log ((p.descFactorial s : ℝ) / (p : ℝ) ^ s)| ≤ 4 * (M2 / (δ * (u : ℝ))) := by
    have hb := abs_log_descFactorial_div_pow_le h2s_p hp_pos_nat
    calc |Real.log ((p.descFactorial s : ℝ) / (p : ℝ) ^ s)|
        ≤ 2 * (s : ℝ) ^ 2 / (p : ℝ) := hb
      _ ≤ 2 * M2 / (δ * (u : ℝ) / 2) :=
          div_le_div₀ (by linarith [sq_nonneg (s : ℝ)]) (by linarith) (by linarith) hp_ge_half
      _ = 4 * (M2 / (δ * (u : ℝ))) := by ring
  have hT3 : |Real.log (((u - p).descFactorial t : ℝ) / ((u - p : ℕ) : ℝ) ^ t)| ≤
      4 * (M2 / (δ * (u : ℝ))) := by
    have hb := abs_log_descFactorial_div_pow_le h2t_up hup_pos_nat
    calc |Real.log (((u - p).descFactorial t : ℝ) / ((u - p : ℕ) : ℝ) ^ t)|
        ≤ 2 * (t : ℝ) ^ 2 / ((u - p : ℕ) : ℝ) := hb
      _ ≤ 2 * M2 / (δ * (u : ℝ) / 2) :=
          div_le_div₀ (by linarith [sq_nonneg (t : ℝ)]) (by linarith) (by linarith) hup_ge_half
      _ = 4 * (M2 / (δ * (u : ℝ))) := by ring
  have hust_cast : ((u - s - t : ℕ) : ℝ) = (u : ℝ) - (s : ℝ) - (t : ℝ) := by
    rw [Nat.sub_sub u s t, Nat.cast_sub (by omega : s + t ≤ u), Nat.cast_add]; ring
  have hnum_abs : |(s : ℝ) * (1 - α) - (t : ℝ) * α| ≤ ((s + t : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    have h1 : |(s : ℝ) * (1 - α)| ≤ (s : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg s) h1α_pos.le)]
      have hα0 : 0 ≤ (s : ℝ) * α := mul_nonneg (Nat.cast_nonneg s) hfpp'0.le
      linarith
    have h2 : |(t : ℝ) * α| ≤ (t : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) hfpp'0.le)]
      have h1α0 : 0 ≤ (t : ℝ) * (1 - α) := mul_nonneg (Nat.cast_nonneg t) h1α_pos.le
      linarith
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hT4 : |(s : ℝ) * Real.log ((p : ℝ) / (α * (u : ℝ)))| ≤ 4 * (M2 / (δ * (u : ℝ))) := by
    refine log_ratio_term_bound (c := ((s : ℝ) * (1 - α) - (t : ℝ) * α) / (α * (u : ℝ)))
      (Nat.cast_nonneg s) ?_ hδu_pos ?_ hdom ?_
    · rw [Nat.cast_add]; exact mul_add_le_two_max_sq
    · rw [abs_div, abs_of_pos (mul_pos hfpp'0 hu_pos)]
      exact div_le_div₀ (Nat.cast_nonneg _) hnum_abs hδu_pos
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hu_pos.le)
    · rw [hp_eq, hust_cast]; field_simp [hfpp'0.ne', hu_pos.ne']; ring
  have hT5 : |(t : ℝ) * Real.log (((u - p : ℕ) : ℝ) / ((1 - α) * (u : ℝ)))| ≤
      4 * (M2 / (δ * (u : ℝ))) := by
    refine log_ratio_term_bound (c := ((t : ℝ) * α - (s : ℝ) * (1 - α)) / ((1 - α) * (u : ℝ)))
      (Nat.cast_nonneg t) ?_ hδu_pos ?_ hdom ?_
    · dsimp only [M2]
      rw [Nat.cast_add, add_comm (s : ℝ) (t : ℝ), max_comm ((s : ℝ) ^ 2) ((t : ℝ) ^ 2)]
      exact mul_add_le_two_max_sq
    · rw [abs_div, abs_of_pos (mul_pos h1α_pos hu_pos), abs_sub_comm]
      exact div_le_div₀ (Nat.cast_nonneg _) hnum_abs hδu_pos
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hu_pos.le)
    · rw [hup_eq, hust_cast]; field_simp [h1α_pos.ne', hu_pos.ne']; ring
  have hlog_total : |Real.log ((inputCount u s t : ℝ) / (stateCoverage u s t p : ℝ)) -
      ((s : ℝ) * Real.log (1 / α) + (t : ℝ) * Real.log (1 / (1 - α)))| ≤
      20 * (M2 / (δ * (u : ℝ))) := by
    rw [hlog_decomp]
    have htri : ∀ a b c d e : ℝ, |a - b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a - b - c - d - e| ≤ |a - b - c - d| + |e| := abs_sub _ _
        _ ≤ |a - b - c| + |d| + |e| := by linarith [abs_sub (a - b - c) d]
        _ ≤ |a - b| + |c| + |d| + |e| := by linarith [abs_sub (a - b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_sub a b]
    exact (htri _ _ _ _ _).trans (by linarith)
  have hlogb_eq : Real.logb 2 ((inputCount u s t : ℝ) / (stateCoverage u s t p : ℝ)) -
      exactLowerBound (s : ℝ) (t : ℝ) α =
      (Real.log ((inputCount u s t : ℝ) / (stateCoverage u s t p : ℝ)) -
        ((s : ℝ) * Real.log (1 / α) + (t : ℝ) * Real.log (1 / (1 - α)))) / Real.log 2 := by
    unfold exactLowerBound
    simp only [Real.logb]
    ring
  rw [hlogb_eq, abs_div, abs_of_pos hln2]
  calc |Real.log ((inputCount u s t : ℝ) / (stateCoverage u s t p : ℝ)) -
        ((s : ℝ) * Real.log (1 / α) + (t : ℝ) * Real.log (1 / (1 - α)))| / Real.log 2
      ≤ (20 * (M2 / (δ * (u : ℝ)))) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_total hln2.le
    _ = (20 / Real.log 2) * (M2 / (δ * (u : ℝ))) := by ring

/-- Exact asymptotic identity (`main.tex:217-222`): along any family `(u n, s n, t n, p n)`
satisfying `min(fpp'_n, 1 - fpp'_n) * u_n = ω(max(s_n², t_n²))`,
`log₂(I_n / W_n) - (s_n log₂(1/fpp'_n) + t_n log₂(1/(1-fpp'_n))) → 0`. -/
theorem tendsto_log2_inputCount_div_coverage_sub (u s t p : ℕ → ℕ)
    (hs : ∀ n, s n ≤ p n) (hp : ∀ n, p n ≤ u n - t n) (hu : ∀ n, s n + t n < u n)
    (hfpp'0 : ∀ n, 0 < ((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ))
    (hfpp'1 : ∀ n, ((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ) < 1)
    (hω : Tendsto (fun n ↦
      max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) /
        (min (((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ))
          (1 - ((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ)) * (u n : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦
      Real.logb 2 ((inputCount (u n) (s n) (t n) : ℝ) /
        (stateCoverage (u n) (s n) (t n) (p n) : ℝ)) -
      exactLowerBound (s n : ℝ) (t n : ℝ)
        (((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have hlim_bound : Tendsto (fun n ↦ (20 / Real.log 2) *
      (max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) /
        (min (((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ))
          (1 - ((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ)) * (u n : ℝ))))
      atTop (𝓝 0) := by
    simpa using hω.const_mul (20 / Real.log 2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_bound
  have hev : ∀ᶠ n in atTop,
      max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) /
        (min (((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ))
          (1 - ((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ)) * (u n : ℝ)) < 1 / 4 :=
    hω.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hev] with n hn
  rw [Real.norm_eq_abs]
  set α := ((p n - s n : ℕ) : ℝ) / ((u n - s n - t n : ℕ) : ℝ)
  set δ := min α (1 - α)
  have hδu : 0 < δ * (u n : ℝ) :=
    mul_pos (lt_min (hfpp'0 n) (by linarith [hfpp'1 n]))
      (by exact_mod_cast (by have := hu n; omega : 0 < u n))
  have hnat_le : s n + t n ≤ 2 * max ((s n) ^ 2) ((t n) ^ 2) := by
    have h1 : s n ≤ (s n) ^ 2 := Nat.le_self_pow (by norm_num) (s n)
    have h2 : t n ≤ (t n) ^ 2 := Nat.le_self_pow (by norm_num) (t n)
    omega
  have hreal_le : ((s n + t n : ℕ) : ℝ) ≤ 2 * max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) := by
    exact_mod_cast hnat_le
  have hdom : 2 * ((s n + t n : ℕ) : ℝ) ≤ δ * (u n : ℝ) := by
    have hlt := (div_lt_iff₀ hδu).mp hn
    linarith
  exact abs_log2_inputCount_div_coverage_sub_le (hs n) (hp n) (hu n) (hfpp'0 n) (hfpp'1 n) hdom

/-! ### 5. End-to-End Explicit and Asymptotic Space Lower Bounds (`main.tex:227-230`) -/

/-- Explicit non-asymptotic space lower bound for ANY randomized FPFS filter over a finite
universe `U` (`main.tex:229`, Eq. `eq:lower-bound`):
`log₂ |M| ≥ optExactLowerBound s t fpp + (s + t) log₂(1 - (s+t)/u) - (s² / (fpp * u)) log₂ e`. -/
theorem fpfsFilter_space_lower_bound_exact_explicit {U M : Type*} [Fintype U] [DecidableEq U]
    [Fintype M] {s t : ℕ} {fpp : ℝ} (F : FPFSFilter U s t fpp M)
    (hs0 : 0 < s) (hu : s + t < Fintype.card U) (hfpp0 : 0 < fpp) (hfpp1 : fpp < 1) :
    optExactLowerBound (s : ℝ) (t : ℝ) fpp +
      ((s + t : ℕ) : ℝ) * Real.logb 2 (1 - ((s + t : ℕ) : ℝ) / (Fintype.card U : ℝ)) -
      ((s : ℝ) ^ 2 / (fpp * (Fintype.card U : ℝ))) * Real.logb 2 (Real.exp 1) ≤
      Real.logb 2 (Fintype.card M : ℝ) := by
  set u := Fintype.card U
  rcases fpfsFilter_log2_card_states_ge_log2_div F hu.le with ⟨p, hsp, hpu, hpfpp, hlogM⟩
  refine le_trans ?_ hlogM
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hust_pos : (0 : ℝ) < ((u - (s + t) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < u - (s + t))
  have h1st_pos : 0 < 1 - ((s + t : ℕ) : ℝ) / (u : ℝ) := by
    rw [sub_pos, div_lt_one hu_pos]; exact_mod_cast hu
  -- Step 1: Lower bound `I / W` using `(u - s - t)^(s+t) ≤ u^{\underline{s+t}}`
  -- and `n^{\underline{k}} ≤ n^k`
  have hup_pos : (0 : ℝ) < ((u - p : ℕ) : ℝ) := by
    have hlt : (p : ℝ) < (u : ℝ) := by
      have hust_r : ((u - s - t : ℕ) : ℝ) = (u : ℝ) - (s : ℝ) - (t : ℝ) := by
        rw [Nat.sub_sub, Nat.cast_sub hu.le, Nat.cast_add]; ring
      have : (0 : ℝ) < ((u - s - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u - s - t)
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    have hnat : p < u := by exact_mod_cast hlt
    exact_mod_cast (by omega : 0 < u - p)
  set α : ℝ := (p : ℝ) / (u : ℝ)
  have hα_pos : 0 < α := div_pos hp_pos hu_pos
  have h1α_eq : 1 - α = ((u - p : ℕ) : ℝ) / (u : ℝ) := by
    have hp_le_u : p ≤ u := by omega
    rw [Nat.cast_sub hp_le_u]
    dsimp [α]
    field_simp [hu_pos.ne']
  have h1α_pos : 0 < 1 - α := by rw [h1α_eq]; exact div_pos hup_pos hu_pos
  have hIW_ge : (1 - ((s + t : ℕ) : ℝ) / (u : ℝ)) ^ (s + t) / (α ^ s * (1 - α) ^ t) ≤
      (inputCount u s t : ℝ) / (stateCoverage u s t p : ℝ) := by
    have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) * (Nat.factorial t : ℝ) :=
      mul_pos (by exact_mod_cast Nat.factorial_pos s) (by exact_mod_cast Nat.factorial_pos t)
    have hI_eq : (inputCount u s t : ℝ) =
        (u.descFactorial (s + t) : ℝ) / ((Nat.factorial s : ℝ) * (Nat.factorial t : ℝ)) := by
      rw [eq_div_iff hfact_pos.ne']
      exact_mod_cast inputCount_mul_fact_eq_descFactorial u s t
    have hW_eq : (stateCoverage u s t p : ℝ) =
        ((p.descFactorial s : ℝ) * ((u - p).descFactorial t : ℝ)) /
          ((Nat.factorial s : ℝ) * (Nat.factorial t : ℝ)) := by
      rw [eq_div_iff hfact_pos.ne']
      exact_mod_cast stateCoverage_mul_fact_eq_descFactorial u s t p
    have hnum_ge : ((u - (s + t) : ℕ) : ℝ) ^ (s + t) ≤ (u.descFactorial (s + t) : ℝ) := by
      exact_mod_cast sub_pow_le_descFactorial u (s + t)
    have hden_le : (p.descFactorial s : ℝ) * ((u - p).descFactorial t : ℝ) ≤
        (p : ℝ) ^ s * ((u - p : ℕ) : ℝ) ^ t := by
      refine mul_le_mul (by exact_mod_cast descFactorial_le_pow p s)
        (by exact_mod_cast descFactorial_le_pow (u - p) t)
        (Nat.cast_nonneg _) (pow_nonneg hp_pos.le s)
    have hW_desc_pos : (0 : ℝ) < (p.descFactorial s : ℝ) * ((u - p).descFactorial t : ℝ) := by
      have := stateCoverage_pos hsp hpu (by omega)
      have hW_pos : (0 : ℝ) < (stateCoverage u s t p : ℝ) := by exact_mod_cast this
      rw [hW_eq] at hW_pos
      exact (div_pos_iff_of_pos_right hfact_pos).mp hW_pos
    rw [hI_eq, hW_eq, div_div_div_cancel_right₀ hfact_pos.ne']
    have hlhs_eq : (1 - ((s + t : ℕ) : ℝ) / (u : ℝ)) ^ (s + t) / (α ^ s * (1 - α) ^ t) =
        ((u - (s + t) : ℕ) : ℝ) ^ (s + t) / ((p : ℝ) ^ s * ((u - p : ℕ) : ℝ) ^ t) := by
      have h1 : 1 - ((s + t : ℕ) : ℝ) / (u : ℝ) = ((u - (s + t) : ℕ) : ℝ) / (u : ℝ) := by
        rw [Nat.cast_sub hu.le]; field_simp [hu_pos.ne']
      rw [h1, h1α_eq]
      dsimp [α]
      rw [div_pow, div_pow, div_pow, pow_add (u : ℝ) s t]
      field_simp [hu_pos.ne', hp_pos.ne', hup_pos.ne']
    rw [hlhs_eq]
    exact div_le_div₀ (Nat.cast_nonneg _) hnum_ge hW_desc_pos hden_le
  -- Step 2: Take `log₂` and relate `exactLowerBound s t α` to `optExactLowerBound s t fpp`
  have hlog_ge : exactLowerBound (s : ℝ) (t : ℝ) α +
      ((s + t : ℕ) : ℝ) * Real.logb 2 (1 - ((s + t : ℕ) : ℝ) / (u : ℝ)) ≤
      Real.logb 2 ((inputCount u s t : ℝ) / (stateCoverage u s t p : ℝ)) := by
    have hpos_lhs : 0 < (1 - ((s + t : ℕ) : ℝ) / (u : ℝ)) ^ (s + t) / (α ^ s * (1 - α) ^ t) :=
      div_pos (pow_pos h1st_pos _) (mul_pos (pow_pos hα_pos s) (pow_pos h1α_pos t))
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_lhs hIW_ge
    have hrew : Real.logb 2
        ((1 - ((s + t : ℕ) : ℝ) / (u : ℝ)) ^ (s + t) / (α ^ s * (1 - α) ^ t)) =
        exactLowerBound (s : ℝ) (t : ℝ) α +
          ((s + t : ℕ) : ℝ) * Real.logb 2 (1 - ((s + t : ℕ) : ℝ) / (u : ℝ)) := by
      unfold exactLowerBound
      rw [Real.logb_div (pow_pos h1st_pos _).ne'
        (mul_pos (pow_pos hα_pos s) (pow_pos h1α_pos t)).ne']
      rw [Real.logb_mul (pow_pos hα_pos s).ne' (pow_pos h1α_pos t).ne']
      rw [Real.logb_pow, Real.logb_pow, Real.logb_pow, one_div, one_div,
        Real.logb_inv, Real.logb_inv]
      ring
    linarith
  -- Step 3: Compare `exactLowerBound s t α` against `optExactLowerBound s t fpp`
  have hα_le : α ≤ fpp + (s : ℝ) / (u : ℝ) := by
    dsimp [α]
    rw [div_le_iff₀ hu_pos]
    have hust_le : ((u - s - t : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : u - s - t ≤ u)
    have h1 : (fpp + (s : ℝ) / (u : ℝ)) * (u : ℝ) = (s : ℝ) + fpp * (u : ℝ) := by
      field_simp [hu_pos.ne']; ring
    rw [h1]
    nlinarith
  have hopt_le : optExactLowerBound (s : ℝ) (t : ℝ) fpp -
      ((s : ℝ) ^ 2 / (fpp * (u : ℝ))) * Real.logb 2 (Real.exp 1) ≤
      exactLowerBound (s : ℝ) (t : ℝ) α := by
    by_cases hαfpp : α ≤ fpp
    · have h1 := optExactLowerBound_le hs_pos (Nat.cast_nonneg t) hfpp1 hα_pos hαfpp
      have hpen : 0 ≤ ((s : ℝ) ^ 2 / (fpp * (u : ℝ))) * Real.logb 2 (Real.exp 1) := by
        have hle2 : 0 ≤ Real.logb 2 (Real.exp 1) := by
          rw [Real.logb, Real.log_exp]; exact div_nonneg zero_le_one hln2.le
        exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos hfpp0 hu_pos).le) hle2
      linarith
    · push Not at hαfpp
      have h1 := optExactLowerBound_le hs_pos (Nat.cast_nonneg t) hfpp1 hfpp0 le_rfl
      have ht_mono : (t : ℝ) * Real.logb 2 (1 / (1 - fpp)) ≤
          (t : ℝ) * Real.logb 2 (1 / (1 - α)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
        exact Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr (by linarith))
          (one_div_le_one_div_of_le h1α_pos (by linarith))
      have hs_gap : (s : ℝ) * Real.logb 2 (1 / fpp) -
          ((s : ℝ) ^ 2 / (fpp * (u : ℝ))) * Real.logb 2 (Real.exp 1) ≤
          (s : ℝ) * Real.logb 2 (1 / α) := by
        have hratio : α / fpp ≤ 1 + (s : ℝ) / (fpp * (u : ℝ)) := by
          rw [div_le_iff₀ hfpp0]
          have hr : (1 + (s : ℝ) / (fpp * (u : ℝ))) * fpp = fpp + (s : ℝ) / (u : ℝ) := by
            field_simp [hfpp0.ne', hu_pos.ne']
          linarith
        have hlog : Real.log (α / fpp) ≤ (s : ℝ) / (fpp * (u : ℝ)) :=
          (Real.log_le_sub_one_of_pos (div_pos hα_pos hfpp0)).trans (by linarith)
        have hlogb : Real.logb 2 (α / fpp) ≤
            ((s : ℝ) / (fpp * (u : ℝ))) * Real.logb 2 (Real.exp 1) := by
          rw [Real.logb, Real.logb, Real.log_exp, mul_one_div]
          exact div_le_div_of_nonneg_right hlog hln2.le
        have hlogb_eq : Real.logb 2 (1 / fpp) - Real.logb 2 (1 / α) = Real.logb 2 (α / fpp) := by
          rw [one_div, one_div, Real.logb_inv, Real.logb_inv, Real.logb_div hα_pos.ne' hfpp0.ne']
          ring
        have hmul := mul_le_mul_of_nonneg_left hlogb hs_pos.le
        have hsq : (s : ℝ) * ((s : ℝ) / (fpp * (u : ℝ)) * Real.logb 2 (Real.exp 1)) =
            (s : ℝ) ^ 2 / (fpp * (u : ℝ)) * Real.logb 2 (Real.exp 1) := by ring
        have hsdiff : (s : ℝ) * Real.logb 2 (1 / fpp) - (s : ℝ) * Real.logb 2 (1 / α) =
            (s : ℝ) * Real.logb 2 (α / fpp) := by
          rw [← hlogb_eq]; ring
        linarith
      unfold exactLowerBound at h1 ⊢
      linarith
  linarith

/-- Explicit non-asymptotic space lower bound matching Eq. (`eq:lower-bound`) (`main.tex:229`):
`log₂ |M| ≥ min_{0 < fpp' ≤ fpp} (s log₂(1/fpp') + t * fpp' * log₂ e) + error(u, s, t, fpp)`. -/
theorem fpfsFilter_space_lower_bound_explicit {U M : Type*} [Fintype U] [DecidableEq U]
    [Fintype M] {s t : ℕ} {fpp : ℝ} (F : FPFSFilter U s t fpp M)
    (hs0 : 0 < s) (hu : s + t < Fintype.card U) (hfpp0 : 0 < fpp) (hfpp1 : fpp < 1) :
    optApproxLowerBound (s : ℝ) (t : ℝ) fpp +
      ((s + t : ℕ) : ℝ) * Real.logb 2 (1 - ((s + t : ℕ) : ℝ) / (Fintype.card U : ℝ)) -
      ((s : ℝ) ^ 2 / (fpp * (Fintype.card U : ℝ))) * Real.logb 2 (Real.exp 1) ≤
      Real.logb 2 (Fintype.card M : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  have hdom := optApproxLowerBound_le_optExactLowerBound hs_pos
    (Nat.cast_nonneg t) hfpp0 hfpp1
  linarith [fpfsFilter_space_lower_bound_exact_explicit F hs0 hu hfpp0 hfpp1]

/-- Asymptotic vanishing of the finite-universe correction term in Eq. (`eq:lower-bound`)
(`main.tex:229`): whenever `max(s_n², t_n²) / (fpp_n * u_n) → 0` (in particular under
`min(fpp_n, 1 - fpp_n) * u_n = ω(max(s_n², t_n²))`), the additive correction tends to `0`. -/
theorem tendsto_space_lower_bound_error (u s t : ℕ → ℕ) (fpp : ℕ → ℝ)
    (hu : ∀ n, s n + t n < u n) (hfpp0 : ∀ n, 0 < fpp n) (hfpp1 : ∀ n, fpp n < 1)
    (hω : Tendsto (fun n ↦ max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) / (fpp n * (u n : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦
      ((s n + t n : ℕ) : ℝ) * Real.logb 2 (1 - ((s n + t n : ℕ) : ℝ) / (u n : ℝ)) -
      ((s n : ℝ) ^ 2 / (fpp n * (u n : ℝ))) * Real.logb 2 (Real.exp 1))
      atTop (𝓝 0) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm2 : Tendsto (fun n ↦
      ((s n : ℝ) ^ 2 / (fpp n * (u n : ℝ))) * Real.logb 2 (Real.exp 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
      (by simpa using hω.mul_const (Real.logb 2 (Real.exp 1)))
    · have hle2 : 0 ≤ Real.logb 2 (Real.exp 1) := by
        rw [Real.logb, Real.log_exp]; exact div_nonneg zero_le_one hln2.le
      have hun : 0 < u n := by have := hu n; omega
      exact mul_nonneg (div_nonneg (sq_nonneg _)
        (mul_pos (hfpp0 n) (by exact_mod_cast hun)).le) hle2
    · have hle2 : 0 ≤ Real.logb 2 (Real.exp 1) := by
        rw [Real.logb, Real.log_exp]; exact div_nonneg zero_le_one hln2.le
      have hun : 0 < u n := by have := hu n; omega
      refine mul_le_mul_of_nonneg_right ?_ hle2
      exact div_le_div_of_nonneg_right (le_max_left _ _)
        (mul_pos (hfpp0 n) (by exact_mod_cast hun)).le
  have hterm1 : Tendsto (fun n ↦
      ((s n + t n : ℕ) : ℝ) * Real.logb 2 (1 - ((s n + t n : ℕ) : ℝ) / (u n : ℝ)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun n ↦ (8 / Real.log 2) *
        (max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) / (fpp n * (u n : ℝ)))) atTop (𝓝 0) := by
      simpa using hω.const_mul (8 / Real.log 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    have hev : ∀ᶠ n in atTop,
        max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) / (fpp n * (u n : ℝ)) < 1 / 4 :=
      hω.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hev] with n hn
    rw [Real.norm_eq_abs]
    have hun : 0 < u n := by have := hu n; omega
    have hu_pos : (0 : ℝ) < (u n : ℝ) := by exact_mod_cast hun
    have hfppu_pos : 0 < fpp n * (u n : ℝ) := mul_pos (hfpp0 n) hu_pos
    have hnat_le : s n + t n ≤ 2 * max ((s n) ^ 2) ((t n) ^ 2) := by
      have h1 : s n ≤ (s n) ^ 2 := Nat.le_self_pow (by norm_num) (s n)
      have h2 : t n ≤ (t n) ^ 2 := Nat.le_self_pow (by norm_num) (t n)
      omega
    have hreal_le : ((s n + t n : ℕ) : ℝ) ≤ 2 * max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) := by
      exact_mod_cast hnat_le
    have hst_half : ((s n + t n : ℕ) : ℝ) / (u n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hu_pos]
      have hlt := (div_lt_iff₀ hfppu_pos).mp hn
      nlinarith [hfpp1 n]
    have he_abs : |-(((s n + t n : ℕ) : ℝ) / (u n : ℝ))| ≤ 1 / 2 := by
      rw [abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hu_pos.le)]
      exact hst_half
    have hlog := abs_log_one_add_le he_abs
    have hsub_eq : 1 - ((s n + t n : ℕ) : ℝ) / (u n : ℝ) =
        1 + -(((s n + t n : ℕ) : ℝ) / (u n : ℝ)) := by ring
    rw [hsub_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Real.logb, abs_div, abs_of_pos hln2]
    have hst2_le : ((s n + t n : ℕ) : ℝ) ^ 2 ≤ 4 * max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) := by
      rw [Nat.cast_add]
      nlinarith [sq_nonneg ((s n : ℝ) - (t n : ℝ)),
        le_max_left ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2),
        le_max_right ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2)]
    have habs_val : |-(((s n + t n : ℕ) : ℝ) / (u n : ℝ))| =
        ((s n + t n : ℕ) : ℝ) / (u n : ℝ) := by
      rw [abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hu_pos.le)]
    rw [habs_val] at hlog
    calc ((s n + t n : ℕ) : ℝ) * (|Real.log (1 + -(((s n + t n : ℕ) : ℝ) / (u n : ℝ)))| /
            Real.log 2)
        ≤ ((s n + t n : ℕ) : ℝ) * ((2 * (((s n + t n : ℕ) : ℝ) / (u n : ℝ))) / Real.log 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact div_le_div_of_nonneg_right hlog hln2.le
      _ = (2 / Real.log 2) * (((s n + t n : ℕ) : ℝ) ^ 2 / (u n : ℝ)) := by ring
      _ ≤ (2 / Real.log 2) * (4 * max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) / (u n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) hln2.le)
          exact div_le_div_of_nonneg_right hst2_le hu_pos.le
      _ = (8 / Real.log 2) * (max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) / (u n : ℝ)) := by ring
      _ ≤ (8 / Real.log 2) * (max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) / (fpp n * (u n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) hln2.le)
          refine div_le_div_of_nonneg_left (le_trans (sq_nonneg _) (le_max_left _ _)) hfppu_pos ?_
          nlinarith [hfpp1 n]
  simpa using hterm1.sub hterm2

/-- Asymptotic form of Eq. (`eq:lower-bound`) (`main.tex:229`): for any sequence of randomized FPFS
filters with `max(s_n², t_n²) / (fpp_n * u_n) → 0`, there is a vanishing sequence `err n → 0` such
that `optApproxLowerBound (s n) (t n) (fpp n) + err n ≤ log₂ |M n|` for all `n`. -/
theorem fpfsFilter_space_lower_bound_asymptotic (U M : ℕ → Type*)
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] [∀ n, Fintype (M n)]
    (s t : ℕ → ℕ) (fpp : ℕ → ℝ)
    (F : ∀ n, FPFSFilter (U n) (s n) (t n) (fpp n) (M n))
    (hs0 : ∀ n, 0 < s n) (hu : ∀ n, s n + t n < Fintype.card (U n))
    (hfpp0 : ∀ n, 0 < fpp n) (hfpp1 : ∀ n, fpp n < 1)
    (hω : Tendsto (fun n ↦ max ((s n : ℝ) ^ 2) ((t n : ℝ) ^ 2) /
      (fpp n * (Fintype.card (U n) : ℝ))) atTop (𝓝 0)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n, optApproxLowerBound (s n : ℝ) (t n : ℝ) (fpp n) + err n ≤
        Real.logb 2 (Fintype.card (M n) : ℝ) := by
  refine ⟨fun n ↦
    ((s n + t n : ℕ) : ℝ) * Real.logb 2 (1 - ((s n + t n : ℕ) : ℝ) / (Fintype.card (U n) : ℝ)) -
    ((s n : ℝ) ^ 2 / (fpp n * (Fintype.card (U n) : ℝ))) * Real.logb 2 (Real.exp 1), ?_, ?_⟩
  · exact tendsto_space_lower_bound_error (fun n ↦ Fintype.card (U n)) s t fpp hu hfpp0 hfpp1 hω
  · intro n
    have h := fpfsFilter_space_lower_bound_explicit (F n) (hs0 n) (hu n) (hfpp0 n) (hfpp1 n)
    linarith

end Papers.arxiv_2111_06856
