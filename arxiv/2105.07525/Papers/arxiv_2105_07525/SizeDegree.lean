module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Hakoniemi, "Monomial-size vs.
   Bit-complexity in Sums-of-Squares and Polynomial Calculus", arXiv:2105.07525,
   https://arxiv.org/abs/2105.07525. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07525.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2105_07525.SizeDegreeAux
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size-Degree Trade-off for Sums-of-Squares (Section 2.4)

This module proves the distinct-significant-monomial size-degree trade-off for Sums-of-Squares
(Theorem 1, ``) and its resulting degree-criterion lower bound on distinct
significant monomials (Corollary 1, ``) from `arXiv:2105.07525`,
Section 2.4 (adapting Atserias–Hakoniemi 2019 unconditionally under standard Lean axioms).

## Main results

* `Papers.arxiv_2105_07525.exists_sosRefutation_degree_le_of_distinctSignificantMonomials`:
  **Theorem 1** (`size-degree`): an SOS refutation of degree-`≤ k` constraints `Q` in `n` pairs of
  twin variables with `s` distinct significant monomials yields an SOS refutation of `Q` of degree
  at most `4 √(2 (n + 1) ln s) + k + 4`.
* `Papers.arxiv_2105_07525.exp_le_significantMonomials_card`:
  **Corollary 1** (`degree-criterion`): if every SOS refutation of `Q` has degree at least
  `d_Q ≥ k + 4`, then every SOS refutation of `Q` has at least
  `exp((d_Q - k - 4)^2 / (32 (n + 1)))` distinct significant monomials.
-/

public section

namespace Papers.arxiv_2105_07525

open MvPolynomial Cslib.Logic.PL

section SizeDegreeInternal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Step 2: Surviving Multilinear Monomials and Reduction Modulo `L` -/

private noncomputable def reduceMonomial (L : Finset (Literal ι)) (m : Monomial (Literal ι)) :
    Option (Monomial (Literal ι)) :=
  if (∃ ℓ ∈ L, 0 < m ℓ) ∨ (∃ i : ι, 0 < m (i, true) ∧ 0 < m (i, false)) then none
  else some (∑ v ∈ m.support.filter (fun v => litFlip v ∉ L), Finsupp.single v 1)

private theorem sum_single_one_apply {σ : Type*} [DecidableEq σ] (s : Finset σ) (v : σ) :
    (∑ w ∈ s, Finsupp.single w (1 : ℕ)) v = if v ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hv : v = a
    · subst hv; simp [ha]
    · simp [hv]

private theorem sum_single_one_support {σ : Type*} (s : Finset σ) :
    (∑ w ∈ s, Finsupp.single w (1 : ℕ)).support = s := by
  classical
  ext v
  rw [Finsupp.mem_support_iff, sum_single_one_apply]
  split_ifs <;> simp [*]

private theorem reduceMonomial_eval_eq {L : Finset (Literal ι)} {m : Monomial (Literal ι)}
    {α : Literal ι → ℝ} (hα : IsBoolAssignFor L α) :
    eval α (monomial m (1 : ℝ)) =
      match reduceMonomial L m with
      | none => 0
      | some m' => eval α (monomial m' 1) := by
  rw [isBoolAssignFor_iff] at hα
  have hα_bool : ∀ v : Literal ι, α v = 0 ∨ α v = 1 := fun ⟨i, b⟩ => by
    cases b with
    | true => exact (hα.1 i).1
    | false =>
      rw [(hα.1 i).2]
      rcases (hα.1 i).1 with h | h <;> simp [h]
  unfold reduceMonomial
  split_ifs with hzero
  · dsimp only
    rcases hzero with ⟨ℓ, hℓ, hpos⟩ | ⟨i, h1, h2⟩
    · rw [eval_monomial, one_mul, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hpos.ne')
        (by rw [hα.2 ℓ hℓ]; exact zero_pow hpos.ne')
    · rw [eval_monomial, one_mul, Finsupp.prod]
      rcases (hα.1 i).1 with h0 | h1'
      · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h1.ne')
          (by rw [h0]; exact zero_pow h1.ne')
      · have hf : α (i, false) = 0 := by rw [(hα.1 i).2, h1', sub_self]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h2.ne')
          (by rw [hf]; exact zero_pow h2.ne')
  · dsimp only
    let S_rem := m.support.filter fun v => litFlip v ∉ L
    rw [eval_monomial, eval_monomial, one_mul, one_mul, Finsupp.prod, Finsupp.prod,
      sum_single_one_support]
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun v => litFlip v ∉ L)]
    have hother : ∏ v ∈ m.support.filter (fun v => ¬ litFlip v ∉ L), α v ^ m v = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      have hflip : litFlip v ∈ L := not_not.1 (Finset.mem_filter.1 hv).2
      have hflip0 : α (litFlip v) = 0 := hα.2 (litFlip v) hflip
      have hα1 : α v = 1 := by
        rcases v with ⟨i, b⟩
        cases b with
        | true =>
          have hcomp := (hα.1 i).2
          rw [litFlip_true] at hflip0; linarith
        | false =>
          have hcomp := (hα.1 i).2
          rw [litFlip_false] at hflip0; linarith
      rw [hα1, one_pow]
    rw [hother, mul_one]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [sum_single_one_apply, ite_eq_left hv, pow_one]
    have hpos : m v ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hv).1
    rcases hα_bool v with h0 | h1
    · rw [h0, zero_pow hpos]
    · rw [h1, one_pow]

private noncomputable def reducePoly (L : Finset (Literal ι)) (p : MvPolynomial (Literal ι) ℝ) :
    MvPolynomial (Literal ι) ℝ :=
  ∑ m ∈ p.support, match reduceMonomial L m with
    | none => 0
    | some m' => monomial m' (p.coeff m)

private theorem reducePoly_eval_eq {L : Finset (Literal ι)} (p : MvPolynomial (Literal ι) ℝ)
    {α : Literal ι → ℝ} (hα : IsBoolAssignFor L α) :
    eval α (reducePoly L p) = eval α p := by
  conv_rhs => rw [p.as_sum]
  simp only [reducePoly, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 := reduceMonomial_eval_eq (m := m) hα
  cases h : reduceMonomial L m with
  | none =>
    rw [h] at h1
    simp only [map_zero, eval_monomial] at h1 ⊢
    rw [one_mul] at h1
    rw [h1, mul_zero]
  | some m' =>
    rw [h] at h1
    simp only [eval_monomial, one_mul] at h1 ⊢
    rw [h1]

private theorem reduceMonomial_props {L : Finset (Literal ι)} {m m' : Monomial (Literal ι)}
    (h : reduceMonomial L m = some m') :
    (∀ v : Literal ι, m' v ≤ 1) ∧
    (∀ v ∈ m'.support, v ∉ L ∧ litFlip v ∉ L) ∧
    (∀ i : ι, m' (i, true) = 0 ∨ m' (i, false) = 0) ∧
    m'.degree = m'.support.card := by
  unfold reduceMonomial at h
  by_cases hzero : (∃ ℓ ∈ L, 0 < m ℓ) ∨ (∃ i : ι, 0 < m (i, true) ∧ 0 < m (i, false))
  · rw [ite_eq_left hzero] at h; cases h
  · rw [ite_eq_right hzero] at h
    injection h with hm'
    subst hm'
    push Not at hzero
    let S_rem := m.support.filter fun v => litFlip v ∉ L
    refine ⟨fun v => by rw [sum_single_one_apply]; split_ifs <;> omega, fun v hv => ?_,
      fun i => ?_, ?_⟩
    · rw [sum_single_one_support] at hv
      have hvm := (Finset.mem_filter.1 hv).1
      refine ⟨fun hvL => ?_, (Finset.mem_filter.1 hv).2⟩
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvm)
      have := hzero.1 v hvL; omega
    · by_cases ht : (i, true) ∈ S_rem
      · right
        rw [sum_single_one_apply, ite_eq_right]
        intro hf
        have h1 : 0 < m (i, true) :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 ht).1)
        have h2 : 0 < m (i, false) :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hf).1)
        exact absurd h2 (not_lt.2 (hzero.2 i h1))
      · left
        rw [sum_single_one_apply, ite_eq_right ht]
    · rw [Finsupp.degree_apply, sum_single_one_support]
      calc ∑ v ∈ S_rem, (∑ w ∈ S_rem, Finsupp.single w (1 : ℕ)) v
          = ∑ _v ∈ S_rem, 1 := Finset.sum_congr rfl fun v hv => by
              rw [sum_single_one_apply, ite_eq_left hv]
        _ = S_rem.card := by simp

private theorem reduceMonomial_insert_eq {L : Finset (Literal ι)} {ℓ : Literal ι}
    {m m' : Monomial (Literal ι)} (h : reduceMonomial (insert ℓ L) m = some m') :
    ∃ m₀ : Monomial (Literal ι),
      reduceMonomial L m = some m₀ ∧ ℓ ∉ m₀.support ∧ m' = m₀.erase (litFlip ℓ) := by
  unfold reduceMonomial at h
  by_cases hzero : (∃ ℓ' ∈ insert ℓ L, 0 < m ℓ') ∨ (∃ i : ι, 0 < m (i, true) ∧ 0 < m (i, false))
  · rw [ite_eq_left hzero] at h; cases h
  · rw [ite_eq_right hzero] at h
    injection h with hm'
    push Not at hzero
    have hnotL : ¬ ((∃ ℓ' ∈ L, 0 < m ℓ') ∨ (∃ i : ι, 0 < m (i, true) ∧ 0 < m (i, false))) := by
      push Not
      exact ⟨fun ℓ' hℓ' => hzero.1 ℓ' (Finset.mem_insert_of_mem hℓ'), hzero.2⟩
    let S_L := m.support.filter fun v => litFlip v ∉ L
    let m₀ : Monomial (Literal ι) := ∑ v ∈ S_L, Finsupp.single v 1
    have hredL : reduceMonomial L m = some m₀ := by unfold reduceMonomial; rw [ite_eq_right hnotL]
    have hS_eq : m.support.filter (fun v => litFlip v ∉ insert ℓ L) = S_L.erase (litFlip ℓ) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_or, S_L]
      constructor
      · rintro ⟨hvm, hne, hnf⟩
        exact ⟨fun heq => hne (by rw [heq, litFlip_flip]), hvm, hnf⟩
      · rintro ⟨hne, hvm, hnf⟩
        exact ⟨hvm, fun heq => hne (by rw [← heq, litFlip_flip]), hnf⟩
    refine ⟨m₀, hredL, ?_, ?_⟩
    · intro hmem
      have h0 : m ℓ = 0 := Nat.eq_zero_of_le_zero (hzero.1 ℓ (Finset.mem_insert_self ℓ L))
      rw [sum_single_one_support] at hmem
      exact (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hmem).1) h0
    · rw [← hm', hS_eq]
      ext v
      rw [Finsupp.erase_apply, sum_single_one_apply, sum_single_one_apply]
      by_cases hv : v = litFlip ℓ
      · subst hv; simp
      · simp [hv]

/-! ### Step 4: Lexicographic Induction on `(t, unsetCount L)` -/

private noncomputable def survSet (S₀ : Finset (Monomial (Literal ι))) (L : Finset (Literal ι)) :
    Finset (Monomial (Literal ι)) :=
  S₀.biUnion fun m => (reduceMonomial L m).toFinset

private noncomputable def wideSet (S₀ : Finset (Monomial (Literal ι))) (d : ℕ)
    (L : Finset (Literal ι)) : Finset (Monomial (Literal ι)) :=
  (survSet S₀ L).filter fun m => d < m.degree

private theorem survSet_card_le (S₀ : Finset (Monomial (Literal ι))) (L : Finset (Literal ι)) :
    (survSet S₀ L).card ≤ S₀.card := by
  calc (survSet S₀ L).card
      ≤ ∑ m ∈ S₀, (reduceMonomial L m).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ S₀, 1 := Finset.sum_le_sum fun m _ => by cases reduceMonomial L m <;> simp
    _ = S₀.card := by simp

private theorem wideSet_insert_card_le (S₀ : Finset (Monomial (Literal ι)))
    (d : ℕ) (L : Finset (Literal ι)) (ℓ : Literal ι) :
    (wideSet S₀ d (insert ℓ L)).card ≤
      ((wideSet S₀ d L).filter fun m => ℓ ∉ m.support).card := by
  have hsub : wideSet S₀ d (insert ℓ L) ⊆
      ((wideSet S₀ d L).filter fun m => ℓ ∉ m.support).image (fun m => m.erase (litFlip ℓ)) := by
    intro m' hm'
    rw [wideSet, Finset.mem_filter, survSet, Finset.mem_biUnion] at hm'
    obtain ⟨⟨m, hmS, hred⟩, hdeg'⟩ := hm'
    obtain ⟨m₀, hred₀, hℓnot, hm'eq⟩ := reduceMonomial_insert_eq (Option.mem_toFinset.1 hred)
    refine Finset.mem_image.2 ⟨m₀, ?_, hm'eq.symm⟩
    rw [Finset.mem_filter, wideSet, Finset.mem_filter, survSet, Finset.mem_biUnion]
    refine ⟨⟨⟨m, hmS, Option.mem_toFinset.2 hred₀⟩, ?_⟩, hℓnot⟩
    have hsum_univ : ∀ s : Monomial (Literal ι), s.degree = ∑ v : Literal ι, s v := fun s => by
      rw [Finsupp.degree_apply]
      exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => Finsupp.notMem_support_iff.1 hv
    have hle : m'.degree ≤ m₀.degree := by
      rw [hm'eq, hsum_univ, hsum_univ]
      exact Finset.sum_le_sum fun v _ => by rw [Finsupp.erase_apply]; split_ifs <;> omega
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem lsos_base_of_wideSet_empty {Q : Finset (MvPolynomial (Literal ι) ℝ)} {k : ℕ}
    (hQ : ∀ q ∈ Q, q.totalDegree ≤ k) (π : SOSRefutation Q) {L : Finset (Literal ι)}
    (hL : LitConsistent L) {d : ℕ} (hwide : wideSet π.significantMonomials d L = ∅) :
    Nonempty (LSOSProof Q L (-1) (max (2 * d) (d + k))) := by
  have hdeg_surv : ∀ m ∈ π.significantMonomials, ∀ m',
      reduceMonomial L m = some m' → m'.degree ≤ d := by
    intro m hm m' hred
    by_contra hgt
    push Not at hgt
    have hmem : m' ∈ wideSet π.significantMonomials d L := by
      rw [wideSet, Finset.mem_filter, survSet, Finset.mem_biUnion]
      exact ⟨⟨m, hm, Option.mem_toFinset.2 hred⟩, hgt⟩
    rw [hwide] at hmem
    exact (Finset.notMem_empty _ hmem).elim
  have hred_deg : ∀ p : MvPolynomial (Literal ι) ℝ,
      (∀ m ∈ p.support, m ∈ π.significantMonomials) → (reducePoly L p).totalDegree ≤ d := by
    intro p hp
    unfold reducePoly
    refine totalDegree_sum_le p.support _ fun m hm => ?_
    cases h : reduceMonomial L m with
    | none => simp
    | some m' => exact (totalDegree_monomial_le_degree _ _).trans (hdeg_surv m (hp m hm) m' h)
  let rList := π.squares.map (reducePoly L)
  let tLifts (q : MvPolynomial (Literal ι) ℝ) := reducePoly L (π.lifts q)
  let D := max (2 * d) (d + k)
  let rem : MvPolynomial (Literal ι) ℝ :=
    -1 - (rList.map (· ^ 2)).sum - ∑ q ∈ Q, tLifts q * q
  have hdeg_r : ∀ r' ∈ rList, (r' ^ 2).totalDegree ≤ D := by
    intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    rw [totalDegree_sq_eq_two_mul]
    have h1 := hred_deg r fun m hm => SOSProof.mem_significantMonomials.2 (Or.inl ⟨r, hr, hm⟩)
    omega
  have hdeg_q : ∀ q ∈ Q, (tLifts q * q).totalDegree ≤ D := by
    intro q hq
    have h1 := hred_deg (π.lifts q) fun m hm =>
      SOSProof.mem_significantMonomials.2 (Or.inr ⟨q, hq, hm⟩)
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add h1 (hQ q hq)).trans (le_max_right _ _))
  have hrem_deg : rem.totalDegree ≤ D := by
    have h1 : (-1 : MvPolynomial (Literal ι) ℝ).totalDegree ≤ D := by simp
    have h2 : ((rList.map (· ^ 2)).sum).totalDegree ≤ D := by
      have hlist : ∀ l : List (MvPolynomial (Literal ι) ℝ),
          (∀ p ∈ l, p.totalDegree ≤ D) → l.sum.totalDegree ≤ D := by
        intro l
        induction l with
        | nil => simp
        | cons a as ihl =>
          intro h
          rw [List.sum_cons]
          exact (totalDegree_add _ _).trans
            (max_le (h a (List.mem_cons_self ..)) (ihl fun b hb => h b (List.mem_cons_of_mem _ hb)))
      refine hlist _ fun p hp => ?_
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hp
      exact hdeg_r r' hr'
    have h3 : (∑ q ∈ Q, tLifts q * q).totalDegree ≤ D := totalDegree_sum_le Q _ hdeg_q
    exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le h1 h2)) h3)
  have hrem_van : ∀ α : Literal ι → ℝ, IsBoolAssignFor L α → eval α rem = 0 := by
    intro α hα
    have hα' := isBoolAssignFor_iff.1 hα
    have hpi_eval : eval α (-1 : MvPolynomial (Literal ι) ℝ) =
        (π.squares.map (fun r => (eval α r) ^ 2)).sum +
        ∑ q ∈ Q, eval α (π.lifts q) * eval α q := by
      have heq := congrArg (eval α) π.eq
      simp only [map_add, map_sum, map_mul] at heq
      have hsq_map : eval α (π.squares.map (· ^ 2)).sum =
          (π.squares.map fun r => (eval α r) ^ 2).sum := by
        induction π.squares with
        | nil => simp
        | cons r rs ihr => simp [ihr]
      have hI0 : ∑ i : ι, (eval α (π.boolLifts i) * eval α (posBoolAxiom i) +
          eval α (π.compLifts i) * eval α (twinCompAxiom i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hb : eval α (posBoolAxiom i) = 0 := by
          simp only [posBoolAxiom_eq, map_sub, map_pow, eval_X]
          rcases (hα'.1 i).1 with h | h <;> simp [h]
        have hc : eval α (twinCompAxiom i) = 0 := by
          simp only [twinCompAxiom_eq, map_sub, map_add, map_one, eval_X,
            (hα'.1 i).2]
          ring
        rw [hb, hc, mul_zero, mul_zero, add_zero]
      rw [hsq_map, hI0, add_zero] at heq
      exact heq
    have hsq_red : eval α (rList.map (· ^ 2)).sum =
        (π.squares.map fun r => (eval α r) ^ 2).sum := by
      dsimp only [rList]
      induction π.squares with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.map_cons, List.sum_cons, map_add, map_pow, reducePoly_eval_eq r hα, ihr]
    have hQ_red : eval α (∑ q ∈ Q, tLifts q * q) = ∑ q ∈ Q, eval α (π.lifts q) * eval α q := by
      simp only [map_sum, map_mul, tLifts]
      exact Finset.sum_congr rfl fun q _ => by rw [reducePoly_eval_eq (π.lifts q) hα]
    simp only [rem, map_sub, hsq_red, hQ_red, hpi_eval]; ring
  obtain ⟨π_rem0⟩ := deg_preserving_ideal_mem hL hrem_deg hrem_van
  have π_rem := lsosMono (Finset.empty_subset Q) (Finset.Subset.refl L) le_rfl π_rem0
  have π_main : LSOSProof Q L ((rList.map (· ^ 2)).sum + ∑ q ∈ Q, tLifts q * q) D :=
    { squares := rList, lifts := tLifts, litLifts := fun _ => 0, boolLifts := fun _ => 0,
      compLifts := fun _ => 0, eq := by simp, deg_sq := hdeg_r, deg_lifts := hdeg_q,
      deg_lits := by simp, deg_bool := by simp, deg_comp := by simp }
  have hfin : (-1 : MvPolynomial (Literal ι) ℝ) =
      ((rList.map (· ^ 2)).sum + ∑ q ∈ Q, tLifts q * q) + rem := by simp only [rem]; ring
  rw [hfin]
  exact ⟨lsosAdd π_main π_rem⟩

private noncomputable def unsetCount (L : Finset (Literal ι)) : ℕ :=
  (Finset.univ.filter fun i : ι => (i, true) ∉ L ∧ (i, false) ∉ L).card

private theorem lsos_induction {Q : Finset (MvPolynomial (Literal ι) ℝ)} {k : ℕ}
    (hQ : ∀ q ∈ Q, q.totalDegree ≤ k) (π : SOSRefutation Q) (d : ℕ)
    (hn : 0 < Fintype.card ι) (hdn : d + 1 < 2 * Fintype.card ι) :
    let D_base := 2 * d + 2 * ((k + 1) / 2)
    let ratio : ℝ := 1 - ((d + 1 : ℝ) / (2 * (Fintype.card ι : ℝ)))
    ∀ (t : ℕ) (L : Finset (Literal ι)),
      LitConsistent L →
      ((wideSet π.significantMonomials d L).card : ℝ) * ratio ^ t < 1 →
      Nonempty (LSOSProof Q L (-1) (D_base + 2 * t)) := by
  intro D_base ratio t
  have hD_ge : max (2 * d) (d + k) ≤ D_base := by omega
  have hratio_pos : 0 < ratio := by
    have hnR : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := by positivity
    have hlt : (d + 1 : ℝ) < 2 * (Fintype.card ι : ℝ) := by exact_mod_cast hdn
    have hdiv : (d + 1 : ℝ) / (2 * (Fintype.card ι : ℝ)) < 1 := (div_lt_one hnR).2 hlt
    linarith
  induction t with
  | zero =>
    intro L hL hbound
    simp only [pow_zero, mul_one] at hbound
    have hcard0 : (wideSet π.significantMonomials d L).card = 0 := by
      have hlt : (wideSet π.significantMonomials d L).card < 1 := by exact_mod_cast hbound
      omega
    obtain ⟨π_base⟩ := lsos_base_of_wideSet_empty hQ π hL (Finset.card_eq_zero.1 hcard0)
    exact ⟨lsosMono (Finset.Subset.refl _) (Finset.Subset.refl _) (by omega) π_base⟩
  | succ t' iht =>
    have hinner : ∀ (u : ℕ) (L : Finset (Literal ι)),
        LitConsistent L → unsetCount L = u →
        ((wideSet π.significantMonomials d L).card : ℝ) * ratio ^ (t' + 1) < 1 →
        Nonempty (LSOSProof Q L (-1) (D_base + 2 * (t' + 1))) := by
      intro u
      induction u with
      | zero =>
        intro L hL hu _
        have hempty : wideSet π.significantMonomials d L = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro m' hm'
          rw [wideSet, Finset.mem_filter, survSet, Finset.mem_biUnion] at hm'
          obtain ⟨⟨m, _, hred⟩, hdeg⟩ := hm'
          obtain ⟨_, hsupp_un, _, hdeg_eq⟩ := reduceMonomial_props (Option.mem_toFinset.1 hred)
          have hne : m'.support.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h0; rw [h0, Finset.card_empty] at hdeg_eq; omega
          obtain ⟨v, hv⟩ := hne
          have hv_un := hsupp_un v hv
          have hi_un : v.1 ∈ Finset.univ.filter (fun i : ι => (i, true) ∉ L ∧ (i, false) ∉ L) := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases v with ⟨i, b⟩
            cases b with
            | true => exact ⟨hv_un.1, by rw [litFlip_true] at hv_un; exact hv_un.2⟩
            | false => exact ⟨by rw [litFlip_false] at hv_un; exact hv_un.2, hv_un.1⟩
          have hpos : 0 < unsetCount L := Finset.card_pos.2 ⟨v.1, hi_un⟩
          omega
        obtain ⟨π_base⟩ := lsos_base_of_wideSet_empty hQ π hL hempty
        exact ⟨lsosMono (Finset.Subset.refl _) (Finset.Subset.refl _) (by omega) π_base⟩
      | succ u' ihu =>
        intro L hL hu hbound
        by_cases hempty : wideSet π.significantMonomials d L = ∅
        · obtain ⟨π_base⟩ := lsos_base_of_wideSet_empty hQ π hL hempty
          exact ⟨lsosMono (Finset.Subset.refl _) (Finset.Subset.refl _) (by omega) π_base⟩
        · let W := wideSet π.significantMonomials d L
          have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.2 hempty
          let U : Finset (Literal ι) := Finset.univ.filter fun v => v ∉ L ∧ litFlip v ∉ L
          have hU_card : U.card ≤ 2 * Fintype.card ι := by
            calc U.card ≤ Fintype.card (Literal ι) := Finset.card_le_univ U
              _ = 2 * Fintype.card ι := by simp [Literal]; ring
          have hU_ne : U.Nonempty := by
            obtain ⟨m', hm'⟩ := hW_ne
            dsimp only [W] at hm'
            rw [wideSet, Finset.mem_filter, survSet, Finset.mem_biUnion] at hm'
            obtain ⟨⟨m, _, hred⟩, hdeg⟩ := hm'
            obtain ⟨_, hsupp_un, _, hdeg_eq⟩ := reduceMonomial_props (Option.mem_toFinset.1 hred)
            have hne : m'.support.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro h0; rw [h0, Finset.card_empty] at hdeg_eq; omega
            obtain ⟨v, hv⟩ := hne
            exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsupp_un v hv⟩⟩
          have hsum_ge : (d + 1) * W.card ≤
              ∑ v ∈ U, (W.filter fun m' => v ∈ m'.support).card := by
            have hswap : ∑ v ∈ U, (W.filter fun m' => v ∈ m'.support).card =
                ∑ m' ∈ W, (U.filter fun v => v ∈ m'.support).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            rw [hswap]
            calc (d + 1) * W.card = ∑ _m' ∈ W, (d + 1) := by simp [mul_comm]
              _ ≤ ∑ m' ∈ W, (U.filter fun v => v ∈ m'.support).card :=
                Finset.sum_le_sum fun m' hm' => by
                  dsimp only [W] at hm'
                  rw [wideSet, Finset.mem_filter, survSet, Finset.mem_biUnion] at hm'
                  obtain ⟨⟨m, _, hred⟩, hdeg⟩ := hm'
                  obtain ⟨_, hsupp_un, _, hdeg_eq⟩ :=
                    reduceMonomial_props (Option.mem_toFinset.1 hred)
                  have heq : U.filter (fun v => v ∈ m'.support) = m'.support := by
                    ext v; simp only [Finset.mem_filter, U, Finset.mem_univ, true_and]
                    exact ⟨fun h => h.2, fun hv => ⟨hsupp_un v hv, hv⟩⟩
                  rw [heq, ← hdeg_eq]; omega
          have ⟨ℓstar, hℓstar_U, hmax⟩ := Finset.exists_max_image U
            (fun v : Literal ι => (W.filter fun m' : Monomial (Literal ι) => v ∈ m'.support).card)
            hU_ne
          have hℓ_hit : (d + 1) * W.card ≤
              (2 * Fintype.card ι) * (W.filter fun m' => ℓstar ∈ m'.support).card := by
            calc (d + 1) * W.card
                ≤ ∑ v ∈ U, (W.filter fun m' => v ∈ m'.support).card := hsum_ge
              _ ≤ ∑ _v ∈ U, (W.filter fun m' => ℓstar ∈ m'.support).card :=
                  Finset.sum_le_sum fun v hv => hmax v hv
              _ = U.card * (W.filter fun m' => ℓstar ∈ m'.support).card := by simp
              _ ≤ (2 * Fintype.card ι) * (W.filter fun m' => ℓstar ∈ m'.support).card :=
                  Nat.mul_le_mul_right _ hU_card
          have hℓ_not : ℓstar ∉ L := (Finset.mem_filter.1 hℓstar_U).2.1
          have hℓbar_not : litFlip ℓstar ∉ L := (Finset.mem_filter.1 hℓstar_U).2.2
          have hL' := litConsistent_iff.1 hL
          have hcons1 : LitConsistent (insert ℓstar L) := litConsistent_iff.2 fun x hx hfx => by
            rcases Finset.mem_insert.1 hx with hxeq | hxL
            · rw [hxeq] at hfx
              rcases Finset.mem_insert.1 hfx with h | h
              · exact litFlip_ne_self ℓstar h
              · exact hℓbar_not h
            · rcases Finset.mem_insert.1 hfx with h | h
              · have : x = litFlip ℓstar := by rw [← litFlip_flip x, h]
                exact hℓbar_not (this ▸ hxL)
              · exact hL' x hxL h
          have hcons2 : LitConsistent (insert (litFlip ℓstar) L) :=
            litConsistent_iff.2 fun x hx hfx => by
            rcases Finset.mem_insert.1 hx with hxeq | hxL
            · rw [hxeq, litFlip_flip] at hfx
              rcases Finset.mem_insert.1 hfx with h | h
              · exact litFlip_ne_self ℓstar h.symm
              · exact hℓ_not h
            · rcases Finset.mem_insert.1 hfx with h | h
              · have : x = ℓstar := by rw [← litFlip_flip x, h, litFlip_flip]
                exact hℓ_not (this ▸ hxL)
              · exact hL' x hxL h
          have hunset_dec : ∀ ℓ' : Literal ι, ℓ' ∉ L → litFlip ℓ' ∉ L →
              unsetCount (insert ℓ' L) = u' := by
            intro ℓ' h1 h2
            let S1 := Finset.univ.filter fun i : ι => (i, true) ∉ L ∧ (i, false) ∉ L
            let S2 := Finset.univ.filter fun i : ι =>
              (i, true) ∉ insert ℓ' L ∧ (i, false) ∉ insert ℓ' L
            have hS2 : S2 = S1.erase ℓ'.1 := by
              ext i
              simp only [S1, S2, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
                Finset.mem_insert, not_or]
              rcases ℓ' with ⟨i₀, b⟩
              cases b <;> constructor
              · rintro ⟨⟨_, hnt⟩, ⟨hne, hnf⟩⟩
                exact ⟨fun h => hne (by simp [h]), hnt, hnf⟩
              · rintro ⟨hne, hnt, hnf⟩
                exact ⟨⟨by simp, hnt⟩, ⟨fun h => hne (by simpa using h), hnf⟩⟩
              · rintro ⟨⟨hne, hnt⟩, ⟨_, hnf⟩⟩
                exact ⟨fun h => hne (by simp [h]), hnt, hnf⟩
              · rintro ⟨hne, hnt, hnf⟩
                exact ⟨⟨fun h => hne (by simpa using h), hnt⟩, ⟨by simp, hnf⟩⟩
            have hi0 : ℓ'.1 ∈ S1 := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases ℓ' with ⟨i₀, b⟩
              cases b with
              | true => exact ⟨h1, by rw [litFlip_true] at h2; exact h2⟩
              | false => exact ⟨by rw [litFlip_false] at h2; exact h2, h1⟩
            have hcard : S2.card + 1 = S1.card := by rw [hS2]; exact Finset.card_erase_add_one hi0
            change S2.card = u'
            change S1.card = u' + 1 at hu
            omega
          have hbound1 : ((wideSet π.significantMonomials d (insert ℓstar L)).card : ℝ) *
              ratio ^ t' < 1 := by
            have hcard_le := wideSet_insert_card_le π.significantMonomials d L ℓstar
            have hcompl : (W.filter fun m' => ℓstar ∉ m'.support).card +
                (W.filter fun m' => ℓstar ∈ m'.support).card = W.card := by
              simp only [Finset.card_filter, ← Finset.sum_add_distrib]
              calc ∑ x ∈ W, ((if ℓstar ∉ x.support then 1 else 0) +
                    (if ℓstar ∈ x.support then 1 else 0))
                  = ∑ _x ∈ W, 1 := Finset.sum_congr rfl fun x _ => by split_ifs <;> omega
                _ = W.card := by simp
            have hratio_step : ((W.filter fun m' => ℓstar ∉ m'.support).card : ℝ) ≤
                ratio * (W.card : ℝ) := by
              have hhitR : ((d + 1 : ℝ) * (W.card : ℝ)) ≤
                  (2 * (Fintype.card ι : ℝ)) *
                    ((W.filter fun m' => ℓstar ∈ m'.support).card : ℝ) := by exact_mod_cast hℓ_hit
              have hcomplR : ((W.filter fun m' => ℓstar ∉ m'.support).card : ℝ) +
                  ((W.filter fun m' => ℓstar ∈ m'.support).card : ℝ) = (W.card : ℝ) := by
                exact_mod_cast hcompl
              have hnR : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := by positivity
              have hge : ((d + 1 : ℝ) / (2 * (Fintype.card ι : ℝ))) * (W.card : ℝ) ≤
                  ((W.filter fun m' => ℓstar ∈ m'.support).card : ℝ) := by
                rw [div_mul_eq_mul_div, div_le_iff₀ hnR]; linarith
              simp only [ratio]; linarith
            have hleR : ((wideSet π.significantMonomials d (insert ℓstar L)).card : ℝ) ≤
                ratio * (W.card : ℝ) := (Nat.cast_le.2 hcard_le).trans hratio_step
            calc ((wideSet π.significantMonomials d (insert ℓstar L)).card : ℝ) * ratio ^ t'
                ≤ (ratio * (W.card : ℝ)) * ratio ^ t' :=
                  mul_le_mul_of_nonneg_right hleR (pow_nonneg hratio_pos.le t')
              _ = (W.card : ℝ) * ratio ^ (t' + 1) := by rw [pow_succ]; ring
              _ < 1 := hbound
          have hbound2 : ((wideSet π.significantMonomials d (insert (litFlip ℓstar) L)).card : ℝ) *
              ratio ^ (t' + 1) < 1 := by
            have hle : (wideSet π.significantMonomials d (insert (litFlip ℓstar) L)).card ≤
                W.card :=
              (wideSet_insert_card_le π.significantMonomials d L (litFlip ℓstar)).trans
                (Finset.card_filter_le _ _)
            exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle)
              (pow_nonneg hratio_pos.le (t' + 1))).trans_lt hbound
          obtain ⟨π₁⟩ := iht (insert ℓstar L) hcons1 hbound1
          obtain ⟨π₂⟩ := ihu (insert (litFlip ℓstar) L) hcons2
            (hunset_dec (litFlip ℓstar) hℓbar_not (by rw [litFlip_flip]; exact hℓ_not)) hbound2
          let e : ℕ := d + (k + 1) / 2 + t' + 1
          have he : 1 ≤ e := by omega
          have h2e : D_base + 2 * (t' + 1) = 2 * e := by omega
          have h2e_sub : D_base + 2 * t' = 2 * e - 2 := by omega
          rw [h2e] at π₂ ⊢
          rw [h2e_sub] at π₁
          exact lsos_combine hℓ_not hℓbar_not he π₁ π₂
    intro L hL hbound
    exact hinner (unsetCount L) L hL rfl hbound

end SizeDegreeInternal

/-! ### Theorem 1 (`size-degree`) and Corollary 1 (`degree-criterion`) -/

/-- Every SOS refutation has at least one distinct significant monomial. -/
theorem significantMonomials_nonempty {ι : Type*} [Fintype ι]
    {Q : Finset (MvPolynomial (Literal ι) ℝ)} (π : SOSRefutation Q) :
    π.significantMonomials.Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  let α : Literal ι → ℝ := fun v => if v.2 then 0 else 1
  have heq := congrArg (eval α) π.eq
  have hsq : eval α (π.squares.map (· ^ 2)).sum = 0 := by
    have h0 : ∀ r ∈ π.squares, r = 0 := fun r hr => by
      rw [← MvPolynomial.support_eq_empty]
      ext m; simp only [Finset.notMem_empty, iff_false]
      intro hm
      have : m ∈ π.significantMonomials :=
        SOSProof.mem_significantMonomials.2 (Or.inl ⟨r, hr, hm⟩)
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have hsum0 : ∀ L : List (MvPolynomial (Literal ι) ℝ),
        (∀ r ∈ L, r = 0) → (L.map (· ^ 2)).sum = 0 := fun L => by
      induction L with
      | nil => intro _; simp
      | cons r rs ihr =>
        intro hL
        rw [List.map_cons, List.sum_cons, hL r (List.mem_cons_self ..), zero_pow (by decide),
          zero_add]
        exact ihr fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')
    rw [hsum0 π.squares h0, map_zero]
  have hQ : eval α (∑ q ∈ Q, π.lifts q * q) = 0 := by
    have h0 : ∀ q ∈ Q, π.lifts q = 0 := fun q hq => by
      rw [← MvPolynomial.support_eq_empty]
      ext m; simp only [Finset.notMem_empty, iff_false]
      intro hm
      have : m ∈ π.significantMonomials :=
        SOSProof.mem_significantMonomials.2 (Or.inr ⟨q, hq, hm⟩)
      rw [hempty] at this; exact Finset.notMem_empty _ this
    rw [Finset.sum_eq_zero fun q hq => by rw [h0 q hq, zero_mul], map_zero]
  have hI : eval α (∑ i : ι, (π.boolLifts i * posBoolAxiom i +
      π.compLifts i * twinCompAxiom i)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [posBoolAxiom_eq, twinCompAxiom_eq, α]
  simp only [map_add, map_neg, map_one, hsq, hQ, hI, add_zero] at heq
  norm_num at heq

/-- **Theorem 1** (`ArXiv_Version.tex:133-135`, ``): For every set `Q` of
equality constraints of degree at most `k` in `n` pairs of twin variables, if there is an SOS
refutation of `Q` with `s` distinct significant monomials, then there is an SOS refutation of `Q`
of degree at most `4 √(2 (n + 1) ln s) + k + 4`. -/
theorem exists_sosRefutation_degree_le_of_distinctSignificantMonomials
    {ι : Type*} [Fintype ι] {Q : Finset (MvPolynomial (Literal ι) ℝ)} {k : ℕ}
    (hQ : ∀ q ∈ Q, q.totalDegree ≤ k) (π : SOSRefutation Q) :
    ∃ (d : ℕ) (π' : SOSRefutation Q),
      π'.DegreeLe d ∧
      (d : ℝ) ≤ 4 * Real.sqrt (2 * ((Fintype.card ι : ℝ) + 1) *
        Real.log (π.significantMonomials.card : ℝ)) + k + 4 := by
  classical
  let n : ℕ := Fintype.card ι
  let s : ℕ := π.significantMonomials.card
  have hs_pos : 1 ≤ s := Finset.card_pos.2 (significantMonomials_nonempty π)
  have hlog_nonneg : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs_pos)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * ((n : ℝ) + 1) * Real.log (s : ℝ)) := Real.sqrt_nonneg _
  have toRefutation : ∀ {d : ℕ}, LSOSProof Q ∅ (-1) d →
      ∃ π' : SOSRefutation Q, π'.DegreeLe d := fun {d} πL =>
    ⟨{ squares := πL.squares, lifts := πL.lifts, boolLifts := πL.boolLifts,
       compLifts := πL.compLifts,
       eq := by have h := πL.eq; simp only [Finset.sum_empty, add_zero] at h; exact h },
     SOSProof.degreeLe_iff.2 ⟨πL.deg_sq, πL.deg_lifts, πL.deg_bool, πL.deg_comp⟩⟩
  by_cases hn0 : n = 0
  · have hwide : wideSet π.significantMonomials 0 ∅ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m' hm'
      rw [wideSet, Finset.mem_filter] at hm'
      have hdeg0 : m'.degree = 0 := by
        rw [Finsupp.degree_apply]
        exact Finset.sum_eq_zero fun v _ => ((Fintype.card_eq_zero_iff.1 hn0).false v.1).elim
      omega
    obtain ⟨πL⟩ := lsos_base_of_wideSet_empty hQ π litConsistent_empty hwide
    obtain ⟨π', hdeg⟩ := toRefutation πL
    refine ⟨max (2 * 0) (0 + k), π', hdeg, ?_⟩
    have hmax : ((max (2 * 0) (0 + k) : ℕ) : ℝ) = (k : ℝ) := by simp
    rw [hmax]; linarith
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  by_cases hs1 : s = 1
  · obtain ⟨m₀, hm₀_eq⟩ := Finset.card_eq_one.1 hs1
    have hm₀_zero : m₀ = 0 := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 hne
      let α : Literal ι → ℝ := fun w =>
        if w.1 = v.1 then (if w.2 = v.2 then 0 else 1) else (if w.2 then 0 else 1)
      have hα_m0 : eval α (monomial m₀ (1 : ℝ)) = 0 := by
        rw [eval_monomial, one_mul, Finsupp.prod]
        refine Finset.prod_eq_zero hv ?_
        have hv0 : α v = 0 := by simp [α]
        rw [hv0]; exact zero_pow (Finsupp.mem_support_iff.1 hv)
      have hα_poly : ∀ p : MvPolynomial (Literal ι) ℝ,
          p.support ⊆ {m₀} → eval α p = 0 := fun p hp => by
        rw [p.as_sum, map_sum]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_singleton.1 (hp hm), eval_monomial]
        rw [eval_monomial, one_mul] at hα_m0
        rw [hα_m0, mul_zero]
      have heq := congrArg (eval α) π.eq
      have hsq : eval α (π.squares.map (· ^ 2)).sum = 0 := by
        have h0 : ∀ r ∈ π.squares, eval α r = 0 := fun r hr =>
          hα_poly r fun m hm => by
            have := SOSProof.mem_significantMonomials.2 (Or.inl ⟨r, hr, hm⟩)
            rwa [hm₀_eq] at this
        have hsq_aux : ∀ L : List (MvPolynomial (Literal ι) ℝ),
            (∀ r ∈ L, eval α r = 0) → eval α (L.map (· ^ 2)).sum = 0 := fun L => by
          induction L with
          | nil => intro _; simp
          | cons r rs ihr =>
            intro hL
            rw [List.map_cons, List.sum_cons, map_add, map_pow, hL r (List.mem_cons_self ..),
              zero_pow (by decide : 2 ≠ 0), zero_add]
            exact ihr fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')
        exact hsq_aux π.squares h0
      have hQ0 : eval α (∑ q ∈ Q, π.lifts q * q) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [map_mul, hα_poly (π.lifts q) fun m hm => by
          have := SOSProof.mem_significantMonomials.2 (Or.inr ⟨q, hq, hm⟩)
          rwa [hm₀_eq] at this, zero_mul]
      have hI0 : eval α (∑ i : ι, (π.boolLifts i * posBoolAxiom i +
          π.compLifts i * twinCompAxiom i)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hb : eval α (posBoolAxiom i) = 0 := by
          simp only [posBoolAxiom_eq, map_sub, map_pow, eval_X, α]
          by_cases hi : i = v.1 <;> cases hv2 : v.2 <;> simp [hi]
        have hc : eval α (twinCompAxiom i) = 0 := by
          simp only [twinCompAxiom_eq, map_sub, map_add, map_one, eval_X, α]
          by_cases hi : i = v.1 <;> cases hv2 : v.2 <;> simp [hi]
        rw [map_add, map_mul, map_mul, hb, hc, mul_zero, mul_zero, add_zero]
      simp only [map_add, map_neg, map_one, hsq, hQ0, hI0, add_zero] at heq
      norm_num at heq
    have hwide : wideSet π.significantMonomials 0 ∅ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m' hm'
      rw [wideSet, Finset.mem_filter, survSet, Finset.mem_biUnion, hm₀_eq] at hm'
      obtain ⟨⟨m, hm, hred⟩, hdeg⟩ := hm'
      rw [Finset.mem_singleton] at hm
      subst hm; subst hm₀_zero
      have h0 : m' = 0 := by simpa [reduceMonomial] using hred
      subst h0; simp at hdeg
    obtain ⟨πL⟩ := lsos_base_of_wideSet_empty hQ π litConsistent_empty hwide
    obtain ⟨π', hdeg⟩ := toRefutation πL
    refine ⟨max (2 * 0) (0 + k), π', hdeg, ?_⟩
    have hmax : ((max (2 * 0) (0 + k) : ℕ) : ℝ) = (k : ℝ) := by simp
    rw [hmax]; linarith
  have hs_ge2 : 2 ≤ s := by omega
  have hlog_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < s by omega))
  let θ : ℝ := Real.sqrt (2 * (n : ℝ) * Real.log (s : ℝ))
  have hθ_pos : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hθ_le : θ ≤ Real.sqrt (2 * ((n : ℝ) + 1) * Real.log (s : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  by_cases hbig : (n : ℝ) ≤ θ
  · have hwide : wideSet π.significantMonomials n ∅ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m' hm'
      rw [wideSet, Finset.mem_filter, survSet, Finset.mem_biUnion] at hm'
      obtain ⟨⟨m, _, hred⟩, hdeg⟩ := hm'
      obtain ⟨_, _, hcons, hdeg_eq⟩ := reduceMonomial_props (Option.mem_toFinset.1 hred)
      have hcard_le : m'.support.card ≤ n := by
        have hinj : ∀ a ∈ m'.support, ∀ b ∈ m'.support, a.1 = b.1 → a = b := by
          intro ⟨ia, ba⟩ ha ⟨ib, bb⟩ hb hab
          dsimp only at hab; subst hab
          cases ba <;> cases bb
          · rfl
          · exfalso
            have h1 := Finsupp.mem_support_iff.1 ha; have h2 := Finsupp.mem_support_iff.1 hb
            rcases hcons ia with h | h <;> contradiction
          · exfalso
            have h1 := Finsupp.mem_support_iff.1 ha; have h2 := Finsupp.mem_support_iff.1 hb
            rcases hcons ia with h | h <;> contradiction
          · rfl
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_univ _
      omega
    obtain ⟨πL⟩ := lsos_base_of_wideSet_empty hQ π litConsistent_empty hwide
    obtain ⟨π', hdeg⟩ := toRefutation πL
    refine ⟨max (2 * n) (n + k), π', hdeg, ?_⟩
    have hmax_le : ((max (2 * n) (n + k) : ℕ) : ℝ) ≤ 2 * (n : ℝ) + (k : ℝ) := by
      exact_mod_cast max_le (Nat.le_add_right _ _) (by omega)
    linarith
  push Not at hbig
  let d : ℕ := Nat.floor θ
  have hd_le : (d : ℝ) ≤ θ := Nat.floor_le hθ_pos.le
  have hθ_lt : θ < (d : ℝ) + 1 := Nat.lt_floor_add_one θ
  have hd_lt_n : d < n := by exact_mod_cast hd_le.trans_lt hbig
  have hdn : d + 1 < 2 * n := by omega
  let a : ℝ := (d : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  let t : ℕ := Nat.floor (2 * (n : ℝ) * Real.log (s : ℝ) / a) + 1
  have ht_gt : 2 * (n : ℝ) * Real.log (s : ℝ) / a < (t : ℝ) := by
    simp only [t, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have ht_le : (t : ℝ) ≤ 2 * (n : ℝ) * Real.log (s : ℝ) / a + 1 := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 * (n : ℝ) * Real.log (s : ℝ) / a by positivity)]
  let ratio : ℝ := 1 - a / (2 * (n : ℝ))
  have hratio_pos : 0 < ratio := by
    have hnR : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hlt : a < 2 * (n : ℝ) := by dsimp only [a]; exact_mod_cast hdn
    have : a / (2 * (n : ℝ)) < 1 := (div_lt_one hnR).2 hlt
    linarith
  have hratio_exp : ratio ^ t < (s : ℝ)⁻¹ := by
    have h1 : ratio ≤ Real.exp (- (a / (2 * (n : ℝ)))) := by
      have := Real.add_one_le_exp (- (a / (2 * (n : ℝ)))); linarith
    have h2 : ratio ^ t ≤ Real.exp (- ((t : ℝ) * (a / (2 * (n : ℝ))))) := by
      calc ratio ^ t ≤ (Real.exp (- (a / (2 * (n : ℝ))))) ^ t :=
            pow_le_pow_left₀ hratio_pos.le h1 t
        _ = Real.exp ((t : ℝ) * (- (a / (2 * (n : ℝ))))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (- ((t : ℝ) * (a / (2 * (n : ℝ))))) := by ring_nf
    have h3 : Real.log (s : ℝ) < (t : ℝ) * (a / (2 * (n : ℝ))) := by
      have hnR : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_right ht_gt ha_pos
      rw [div_mul_cancel₀ _ ha_pos.ne'] at hmul
      calc Real.log (s : ℝ) = (2 * (n : ℝ) * Real.log (s : ℝ)) / (2 * (n : ℝ)) := by field_simp
        _ < ((t : ℝ) * a) / (2 * (n : ℝ)) := div_lt_div_of_pos_right hmul hnR
        _ = (t : ℝ) * (a / (2 * (n : ℝ))) := by ring
    have h4 : Real.exp (- ((t : ℝ) * (a / (2 * (n : ℝ))))) < Real.exp (- Real.log (s : ℝ)) :=
      Real.exp_lt_exp.2 (by linarith)
    have h5 : Real.exp (- Real.log (s : ℝ)) = (s : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    exact h2.trans_lt (h4.trans_eq h5)
  have hbound : ((wideSet π.significantMonomials d ∅).card : ℝ) * ratio ^ t < 1 := by
    have hcard_le : (wideSet π.significantMonomials d ∅).card ≤ s :=
      (Finset.card_filter_le _ _).trans (survSet_card_le _ _)
    have hsR_pos : (0 : ℝ) < (s : ℝ) := by positivity
    calc ((wideSet π.significantMonomials d ∅).card : ℝ) * ratio ^ t
        ≤ (s : ℝ) * ratio ^ t :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard_le) (pow_nonneg hratio_pos.le t)
      _ < (s : ℝ) * (s : ℝ)⁻¹ := mul_lt_mul_of_pos_left hratio_exp hsR_pos
      _ = 1 := mul_inv_cancel₀ hsR_pos.ne'
  obtain ⟨πL⟩ := lsos_induction hQ π d hn_pos hdn t ∅ litConsistent_empty
    (by simpa [ratio, a, n] using hbound)
  obtain ⟨π', hdeg⟩ := toRefutation πL
  refine ⟨2 * d + 2 * ((k + 1) / 2) + 2 * t, π', hdeg, ?_⟩
  have h2t_le : 2 * (t : ℝ) ≤ 2 * θ + 2 := by
    have hdiv : 2 * (n : ℝ) * Real.log (s : ℝ) / a ≤ θ := by
      rw [div_le_iff₀ ha_pos]
      have hθsq : θ ^ 2 = 2 * (n : ℝ) * Real.log (s : ℝ) := Real.sq_sqrt (by positivity)
      calc 2 * (n : ℝ) * Real.log (s : ℝ) = θ * θ := by rw [← sq, hθsq]
        _ ≤ θ * a := mul_le_mul_of_nonneg_left hθ_lt.le hθ_pos.le
    linarith
  have hk_le : ((2 * ((k + 1) / 2) : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
    have : 2 * ((k + 1) / 2) ≤ k + 1 := by omega
    exact_mod_cast this
  have hcast : ((2 * d + 2 * ((k + 1) / 2) + 2 * t : ℕ) : ℝ) =
      2 * (d : ℝ) + ((2 * ((k + 1) / 2) : ℕ) : ℝ) + 2 * (t : ℝ) := by push_cast; ring
  rw [hcast]; linarith

/-- **Corollary 1** (`ArXiv_Version.tex:141-146`, ``): For every set `Q` of
equality constraints of degree at most `k` in `n` pairs of twin variables, if every SOS refutation
of `Q` has degree at least `d_Q` with `d_Q ≥ k + 4`, then every SOS refutation of `Q` has at least
`exp((d_Q - k - 4)^2 / (32 (n + 1)))` distinct significant monomials. -/
theorem exp_le_significantMonomials_card {ι : Type*} [Fintype ι]
    {Q : Finset (MvPolynomial (Literal ι) ℝ)} {k dQ : ℕ}
    (hQ : ∀ q ∈ Q, q.totalDegree ≤ k)
    (hdeg : ∀ (d : ℕ) (π : SOSRefutation Q), π.DegreeLe d → dQ ≤ d)
    (hdQ : k + 4 ≤ dQ) (π : SOSRefutation Q) :
    Real.exp (((dQ : ℝ) - k - 4) ^ 2 / (32 * ((Fintype.card ι : ℝ) + 1))) ≤
      (π.significantMonomials.card : ℝ) := by
  obtain ⟨d, π', hπ'deg, hbound⟩ :=
    exists_sosRefutation_degree_le_of_distinctSignificantMonomials hQ π
  have hd_ge : (dQ : ℝ) ≤ (d : ℝ) := Nat.cast_le.2 (hdeg d π' hπ'deg)
  have hsqrt_ge : (dQ : ℝ) - k - 4 ≤
      4 * Real.sqrt (2 * ((Fintype.card ι : ℝ) + 1) *
        Real.log (π.significantMonomials.card : ℝ)) := by linarith
  have hnn : 0 ≤ (dQ : ℝ) - k - 4 := by
    have : (k : ℝ) + 4 ≤ (dQ : ℝ) := by exact_mod_cast hdQ
    linarith
  have hs_pos : (0 : ℝ) < (π.significantMonomials.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (significantMonomials_nonempty π)
  have hlog_nn : 0 ≤ Real.log (π.significantMonomials.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Finset.card_pos.2 (significantMonomials_nonempty π))
  have hsq : ((dQ : ℝ) - k - 4) ^ 2 ≤
      32 * ((Fintype.card ι : ℝ) + 1) * Real.log (π.significantMonomials.card : ℝ) := by
    have h1 := pow_le_pow_left₀ hnn hsqrt_ge 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    linarith
  have hdiv : ((dQ : ℝ) - k - 4) ^ 2 / (32 * ((Fintype.card ι : ℝ) + 1)) ≤
      Real.log (π.significantMonomials.card : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 32 * ((Fintype.card ι : ℝ) + 1))]
    linarith
  calc Real.exp (((dQ : ℝ) - k - 4) ^ 2 / (32 * ((Fintype.card ι : ℝ) + 1)))
      ≤ Real.exp (Real.log (π.significantMonomials.card : ℝ)) := Real.exp_le_exp.2 hdiv
    _ = (π.significantMonomials.card : ℝ) := Real.exp_log hs_pos

end Papers.arxiv_2105_07525
