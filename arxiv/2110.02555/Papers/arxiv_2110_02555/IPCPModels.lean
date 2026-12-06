module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02555.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Section 5: Integer Programming and Constraint Programming Models

Formalizes the Integer Programming (Section 5.1, `main.tex:891-933`) and Constraint Programming
(Section 5.2, `main.tex:971-1016`) formulations of SRI and its optimality criteria.

## Main results

* `ipFeasible_of_isStable`, `isStable_of_ipFeasible`, `ipEgalObj_eq_matchingCost`,
  `ipDeltaObj_eq_countRank`, `ipRankMaximalIter_iff_isRankMaximal`,
  `ipGenerousIter_iff_isGenerous`, `ipAlmostStable_min_eq_blockingPairCount`: Section 5.1.
* `cpStableFeasible_of_isStable`, `isStable_of_cpStableFeasible`, `cpEgalCost_le_iff`,
  `cpProfile_eq_countRank`, `cpAlmostStable_min_eq_two_mul_blockingPairCount`: Section 5.2.
-/

public section

namespace Papers.arxiv_2110_02555

open SRIInstance

/-! ### Section 5.1: Integer Programming Model (`main.tex:891-933`) -/

private theorem list_sum_range_eq_finset_sum (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

/-- Binary matching constraints of the Rothblum–Abeledo–Rothblum IP formulation: eqs. (1), (2),
(4), and (5) (`main.tex:898-903`). -/
@[expose] def IPMatchingFeasible (I : SRIInstance) (x : ℕ → ℕ → ℕ) : Prop :=
  (∀ v < I.numAgents,
    ∑ u ∈ (Finset.range I.numAgents).filter (fun u => I.Acceptable v u), x u v ≤ 1) ∧
  (∀ u < I.numAgents, ∀ v < I.numAgents, ¬ I.Acceptable u v → x u v = 0) ∧
  (∀ u < I.numAgents, ∀ v < I.numAgents, x u v = 0 ∨ x u v = 1) ∧
  (∀ u < I.numAgents, ∀ v < I.numAgents, x u v = x v u)

/-- Full stable-matching IP feasibility: eqs. (1)–(5) (`main.tex:897-904`). -/
@[expose] def IPFeasible (I : SRIInstance) (x : ℕ → ℕ → ℕ) : Prop :=
  IPMatchingFeasible I x ∧
  ∀ u < I.numAgents, ∀ v < I.numAgents, I.Acceptable u v →
    (∑ i ∈ (Finset.range I.numAgents).filter (fun i => I.Acceptable u i ∧ I.Prefers u i v),
      x u i) +
    (∑ j ∈ (Finset.range I.numAgents).filter (fun j => I.Acceptable v j ∧ I.Prefers v j u),
      x v j) +
    x u v ≥ 1

/-- Indicator matrix `x_{u,v} ∈ {0, 1}` of an `SRIMatching`. -/
@[expose] def ipMatrixOfMatching (M : SRIMatching) (u v : ℕ) : ℕ :=
  if M.ofPartner u = some v then 1 else 0

/-- Decoding a feasible binary IP matrix `x` into an `SRIMatching`. -/
@[expose] def matchingOfIPMatrix (I : SRIInstance) (x : ℕ → ℕ → ℕ) : SRIMatching :=
  ⟨(List.range I.numAgents).map fun u => (List.range I.numAgents).find? fun v => decide (x u v = 1)⟩

private theorem ipMatchingFeasible_unique {I : SRIInstance} {x : ℕ → ℕ → ℕ}
    (hx : IPMatchingFeasible I x) {u v₁ v₂ : ℕ}
    (hu : u < I.numAgents) (hv₁ : v₁ < I.numAgents) (hv₂ : v₂ < I.numAgents)
    (h1 : x u v₁ = 1) (h2 : x u v₂ = 1) : v₁ = v₂ := by
  by_contra hne
  have ha1 : I.Acceptable u v₁ := by
    by_contra hna; have := hx.2.1 u hu v₁ hv₁ hna; omega
  have ha2 : I.Acceptable u v₂ := by
    by_contra hna; have := hx.2.1 u hu v₂ hv₂ hna; omega
  have hsum := hx.1 u hu
  have hsub : ({v₁, v₂} : Finset ℕ) ⊆
      (Finset.range I.numAgents).filter (fun v => I.Acceptable u v) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hw with rfl | rfl
    · exact ⟨hv₁, ha1⟩
    · exact ⟨hv₂, ha2⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun v => x v u) hsub
  rw [Finset.sum_pair hne, hx.2.2.2 v₁ hv₁ u hu, hx.2.2.2 v₂ hv₂ u hu, h1, h2] at hle
  omega

theorem matchingOfIPMatrix_ofPartner_eq_some_iff {I : SRIInstance} {x : ℕ → ℕ → ℕ}
    (hx : IPMatchingFeasible I x) {u v : ℕ} (hu : u < I.numAgents) :
    (matchingOfIPMatrix I x).ofPartner u = some v ↔ v < I.numAgents ∧ x u v = 1 := by
  have hof : (matchingOfIPMatrix I x).ofPartner u =
      (List.range I.numAgents).find? fun w => decide (x u w = 1) := by
    unfold matchingOfIPMatrix
    rw [SRIMatching.ofPartner_mk, List.getD_eq_getElem _ _ (by simp [hu]),
      List.getElem_map, List.getElem_range]
  rw [hof]
  constructor
  · intro h
    have hv := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have h1 : x u v = 1 := by simpa using List.find?_some h
    exact ⟨hv, h1⟩
  · rintro ⟨hv, h1⟩
    have hsome : ((List.range I.numAgents).find? fun w => decide (x u w = 1)).isSome :=
      List.find?_isSome.mpr ⟨v, List.mem_range.mpr hv, decide_eq_true h1⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    have hw_lt := List.mem_range.mp (List.mem_of_find?_eq_some hw)
    have hw1 : x u w = 1 := by simpa using List.find?_some hw
    have heq := ipMatchingFeasible_unique hx hu hw_lt hv hw1 h1
    rwa [heq] at hw

theorem ipMatchingFeasible_of_isMatching {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) : IPMatchingFeasible I (ipMatrixOfMatching M) := by
  refine ⟨fun v hv => ?_, fun u _ v _ hna => ?_, fun u _ v _ => ?_, fun u hu v hv => ?_⟩
  · cases hmv : M.ofPartner v with
    | none =>
      have hz : ∀ u ∈ (Finset.range I.numAgents).filter (fun u => I.Acceptable v u),
          ipMatrixOfMatching M u v = 0 := by
        intro u hu
        unfold ipMatrixOfMatching
        split_ifs with h
        · have := hM.symm h; rw [hmv] at this; cases this
        · rfl
      rw [Finset.sum_eq_zero hz]; exact Nat.zero_le _
    | some w =>
      have hsum : ∑ u ∈ (Finset.range I.numAgents).filter (fun u => I.Acceptable v u),
          ipMatrixOfMatching M u v =
          ∑ u ∈ (Finset.range I.numAgents).filter (fun u => I.Acceptable v u),
            if u = w then 1 else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        unfold ipMatrixOfMatching
        by_cases huw : u = w
        · subst huw; simp [hM.symm hmv]
        · split_ifs with h
          · exact absurd (Option.some.inj (hmv.symm.trans (hM.symm h))).symm huw
          · rfl
      rw [hsum, Finset.sum_ite_eq']
      split_ifs <;> omega
  · unfold ipMatrixOfMatching
    split_ifs with h
    · exact absurd (hM.acceptable h) hna
    · rfl
  · unfold ipMatrixOfMatching; split_ifs <;> simp
  · unfold ipMatrixOfMatching
    by_cases h : M.ofPartner u = some v
    · simp [h, hM.symm h]
    · have h' : M.ofPartner v ≠ some u := fun hvu => h (hM.symm hvu)
      simp [h, h']

theorem isMatching_of_ipMatchingFeasible {I : SRIInstance} {x : ℕ → ℕ → ℕ}
    (hwf : I.IsWellFormed) (hx : IPMatchingFeasible I x) :
    I.IsMatching (matchingOfIPMatrix I x) := by
  refine ⟨by simp [matchingOfIPMatrix], fun a ha b hab => ?_⟩
  obtain ⟨hb, hxab⟩ := (matchingOfIPMatrix_ofPartner_eq_some_iff hx ha).mp hab
  have hacc : I.Acceptable a b := by
    by_contra hna; have := hx.2.1 a ha b hb hna; omega
  refine ⟨hwf.ne_of_acceptable hacc, hacc, ?_⟩
  exact (matchingOfIPMatrix_ofPartner_eq_some_iff hx hb).mpr ⟨ha, (hx.2.2.2 a ha b hb) ▸ hxab⟩

theorem matchingOfIPMatrix_ipMatrixOfMatching {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) :
    matchingOfIPMatrix I (ipMatrixOfMatching M) = M := by
  have hx := ipMatchingFeasible_of_isMatching hM
  cases M with
  | mk partner =>
    unfold matchingOfIPMatrix
    congr 1
    apply List.ext_getElem (by simp [hM.1])
    intro i hi₁ hi₂
    have hi : i < I.numAgents := by simpa using hi₁
    rw [← List.getD_eq_getElem _ none hi₁, ← List.getD_eq_getElem _ none hi₂]
    change (matchingOfIPMatrix I (ipMatrixOfMatching ⟨partner⟩)).ofPartner i =
      (⟨partner⟩ : SRIMatching).ofPartner i
    cases hm : (⟨partner⟩ : SRIMatching).ofPartner i with
    | some b =>
      exact (matchingOfIPMatrix_ofPartner_eq_some_iff hx hi).mpr
        ⟨(hM.acceptable hm).lt_right, by simp [ipMatrixOfMatching, hm]⟩
    | none =>
      cases h2 : (matchingOfIPMatrix I (ipMatrixOfMatching ⟨partner⟩)).ofPartner i with
      | none => rfl
      | some b =>
        obtain ⟨_, h1⟩ := (matchingOfIPMatrix_ofPartner_eq_some_iff hx hi).mp h2
        simp [ipMatrixOfMatching, hm] at h1

theorem ipMatrixOfMatching_matchingOfIPMatrix {I : SRIInstance} {x : ℕ → ℕ → ℕ}
    (hx : IPMatchingFeasible I x) {u v : ℕ} (hu : u < I.numAgents) (hv : v < I.numAgents) :
    ipMatrixOfMatching (matchingOfIPMatrix I x) u v = x u v := by
  unfold ipMatrixOfMatching
  rcases hx.2.2.1 u hu v hv with h0 | h1
  · split_ifs with h
    · obtain ⟨_, h1'⟩ := (matchingOfIPMatrix_ofPartner_eq_some_iff hx hu).mp h; omega
    · exact h0.symm
  · have h := (matchingOfIPMatrix_ofPartner_eq_some_iff hx hu).mpr ⟨hv, h1⟩
    simp [h, h1]

private theorem ip_pref_sum_eq {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) {u v : ℕ} :
    (∑ i ∈ (Finset.range I.numAgents).filter (fun i => I.Acceptable u i ∧ I.Prefers u i v),
      ipMatrixOfMatching M u i) =
      match M.ofPartner u with
      | some w => if I.Prefers u w v then 1 else 0
      | none => 0 := by
  cases hm : M.ofPartner u with
  | none =>
    rw [Finset.sum_eq_zero]
    intro i _; simp [ipMatrixOfMatching, hm]
  | some w =>
    have hacc := hM.acceptable hm
    have hsum : (∑ i ∈ (Finset.range I.numAgents).filter
        (fun i => I.Acceptable u i ∧ I.Prefers u i v), ipMatrixOfMatching M u i) =
        ∑ i ∈ (Finset.range I.numAgents).filter
          (fun i => I.Acceptable u i ∧ I.Prefers u i v), if i = w then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold ipMatrixOfMatching; rw [hm]
      by_cases hiw : i = w
      · subst hiw; simp
      · simp [hiw, Ne.symm hiw]
    rw [hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_range, hacc.lt_right, hacc, true_and]

/-- **Section 5.1 (`main.tex:897-906`)**: every stable matching yields a feasible IP solution. -/
theorem ipFeasible_of_isStable {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (hM : I.IsStable M) : IPFeasible I (ipMatrixOfMatching M) := by
  refine ⟨ipMatchingFeasible_of_isMatching hM.1, fun u hu v hv hacc => ?_⟩
  rw [ip_pref_sum_eq hM.1, ip_pref_sum_eq hM.1]
  by_contra hlt
  have h0 : ipMatrixOfMatching M u v = 0 := by omega
  have hne_u : M.ofPartner u ≠ some v := by
    intro h; simp [ipMatrixOfMatching, h] at h0
  have hne_v : M.ofPartner v ≠ some u := fun h => hne_u (hM.1.symm h)
  have hpo : ∀ {a b : ℕ}, I.Acceptable a b → M.ofPartner a ≠ some b →
      (match M.ofPartner a with | some w => if I.Prefers a w b then 1 else 0 | none => 0) = 0 →
      I.PrefersOpt a b (M.ofPartner a) := by
    intro a b hab hne hzero
    cases hm : M.ofPartner a with
    | none => exact ⟨hab.mem_left, trivial⟩
    | some w =>
      rw [hm] at hzero
      have hnot : ¬ I.Prefers a w b := by intro hp; simp [hp] at hzero
      have hw_ne : w ≠ b := fun hEq => hne (by rw [hm, hEq])
      have hw_in : w ∈ I.prefList a := (hM.1.acceptable hm).mem_left
      refine ⟨hab.mem_left, hab.mem_left, hw_in, ?_⟩
      have hne_idx : (I.prefList a).idxOf b ≠ (I.prefList a).idxOf w := by
        intro hEq
        have := (List.idxOf_inj hab.mem_left).mp hEq
        exact hw_ne this.symm
      have hnot_lt : ¬ (I.prefList a).idxOf w < (I.prefList a).idxOf b :=
        fun hlt => hnot ⟨hw_in, hab.mem_left, hlt⟩
      omega
  have h1 : (match M.ofPartner u with
      | some w => if I.Prefers u w v then 1 else 0 | none => 0) = 0 := by omega
  have h2 : (match M.ofPartner v with
      | some w => if I.Prefers v w u then 1 else 0 | none => 0) = 0 := by omega
  exact hM.not_blockingPair ⟨hwf.ne_of_acceptable hacc, hacc,
    hpo hacc hne_u h1, hpo hacc.symm hne_v h2⟩

/-- **Section 5.1 (`main.tex:897-906`)**: every feasible IP solution decodes to a stable
matching. -/
theorem isStable_of_ipFeasible {I : SRIInstance} {x : ℕ → ℕ → ℕ}
    (hwf : I.IsWellFormed) (hx : IPFeasible I x) :
    I.IsStable (matchingOfIPMatrix I x) := by
  have hmatch := isMatching_of_ipMatchingFeasible hwf hx.1
  refine ⟨hmatch, fun a ha b hb hbp => ?_⟩
  have h3 := hx.2 a ha b hb hbp.2.1
  have hsum_eq : ∀ u < I.numAgents, ∀ v < I.numAgents,
      (∑ i ∈ (Finset.range I.numAgents).filter (fun i => I.Acceptable u i ∧ I.Prefers u i v),
        x u i) =
      (∑ i ∈ (Finset.range I.numAgents).filter (fun i => I.Acceptable u i ∧ I.Prefers u i v),
        ipMatrixOfMatching (matchingOfIPMatrix I x) u i) := by
    intro u hu v _
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (ipMatrixOfMatching_matchingOfIPMatrix hx.1 hu (Finset.mem_range.mp
      (Finset.mem_filter.mp hi).1)).symm
  rw [hsum_eq a ha b hb, hsum_eq b hb a ha,
    ← ipMatrixOfMatching_matchingOfIPMatrix hx.1 ha hb,
    ip_pref_sum_eq hmatch, ip_pref_sum_eq hmatch] at h3
  have hpa := hbp.2.2.1; have hpb := hbp.2.2.2
  have hzero_a : (match (matchingOfIPMatrix I x).ofPartner a with
      | some w => if I.Prefers a w b then 1 else 0 | none => 0) = 0 := by
    cases hm : (matchingOfIPMatrix I x).ofPartner a with
    | none => rfl
    | some w =>
      rw [hm] at hpa
      have hno : ¬ I.Prefers a w b := fun hp => hp.asymm hpa.2
      simp [hno]
  have hzero_b : (match (matchingOfIPMatrix I x).ofPartner b with
      | some w => if I.Prefers b w a then 1 else 0 | none => 0) = 0 := by
    cases hm : (matchingOfIPMatrix I x).ofPartner b with
    | none => rfl
    | some w =>
      rw [hm] at hpb
      have hno : ¬ I.Prefers b w a := fun hp => hp.asymm hpb.2
      simp [hno]
  have hzero_ab : ipMatrixOfMatching (matchingOfIPMatrix I x) a b = 0 := by
    unfold ipMatrixOfMatching
    split_ifs with h
    · rw [h] at hpa; exact absurd rfl hpa.2.ne
    · rfl
  omega

/-- Egalitarian IP objective `∑_{u, v} rank(u, v) x_{u,v}` (`main.tex:908-909`). -/
@[expose] def ipEgalObj (I : SRIInstance) (x : ℕ → ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.range I.numAgents, ∑ v ∈ Finset.range I.numAgents, I.rank u v * x u v

/-- Profile indicator `δ^r(u, v)` (`main.tex:912-917`). -/
@[expose] def ipDelta (I : SRIInstance) (r u v : ℕ) : ℕ :=
  if I.rank u v = r then 1 else 0

/-- Profile-count IP objective `∑_{u, v} δ^r(u, v) x_{u,v}` (`main.tex:919-925`). -/
@[expose] def ipDeltaObj (I : SRIInstance) (r : ℕ) (x : ℕ → ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.range I.numAgents, ∑ v ∈ Finset.range I.numAgents, ipDelta I r u v * x u v

private theorem ip_inner_sum_eq {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) (f : ℕ → ℕ → ℕ) {u : ℕ} :
    (∑ v ∈ Finset.range I.numAgents, f u v * ipMatrixOfMatching M u v) =
      match M.ofPartner u with | some v => f u v | none => 0 := by
  cases hm : M.ofPartner u with
  | none =>
    rw [Finset.sum_eq_zero]; intro v _; simp [ipMatrixOfMatching, hm]
  | some w =>
    have hw_lt := (hM.acceptable hm).lt_right
    have hsum : (∑ v ∈ Finset.range I.numAgents, f u v * ipMatrixOfMatching M u v) =
        ∑ v ∈ Finset.range I.numAgents, if v = w then f u v else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold ipMatrixOfMatching; rw [hm]
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, Ne.symm hvw]
    rw [hsum, Finset.sum_ite_eq']
    simp [hw_lt]

private theorem matchingCost_eq_finset_sum (I : SRIInstance) (M : SRIMatching) :
    I.matchingCost M = ∑ u ∈ Finset.range I.numAgents,
      match M.ofPartner u with | some v => I.rank u v | none => 0 := by
  unfold matchingCost
  have hgen : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc a => match M.ofPartner a with | some b => acc + I.rank a b | none => acc)
        init =
      init + (l.map fun a => match M.ofPartner a with | some b => I.rank a b | none => 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      cases M.ofPartner x <;> simp only <;> omega
  exact (hgen (List.range I.numAgents) 0).trans
    (by rw [Nat.zero_add, list_sum_range_eq_finset_sum])

private theorem countRank_eq_finset_sum (I : SRIInstance) (M : SRIMatching) (r : ℕ) :
    I.countRank M r = ∑ u ∈ Finset.range I.numAgents,
      match M.ofPartner u with | some v => if I.rank u v = r then 1 else 0 | none => 0 := by
  unfold countRank
  have hcount : ∀ (l : List ℕ) (p : ℕ → Bool),
      l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
    intro l p; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]; cases p x <;> simp; omega
  rw [hcount, list_sum_range_eq_finset_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases M.ofPartner u with
  | none => rfl
  | some v => by_cases h : I.rank u v = r <;> simp [h]

theorem ipEgalObj_eq_matchingCost {I : SRIInstance} {M : SRIMatching} (hM : I.IsMatching M) :
    ipEgalObj I (ipMatrixOfMatching M) = I.matchingCost M := by
  unfold ipEgalObj
  rw [matchingCost_eq_finset_sum]
  exact Finset.sum_congr rfl fun u _ => ip_inner_sum_eq hM I.rank

theorem ipDeltaObj_eq_countRank {I : SRIInstance} {M : SRIMatching} (hM : I.IsMatching M) (r : ℕ) :
    ipDeltaObj I r (ipMatrixOfMatching M) = I.countRank M r := by
  unfold ipDeltaObj
  rw [countRank_eq_finset_sum]
  exact Finset.sum_congr rfl fun u _ => ip_inner_sum_eq hM (ipDelta I r)

theorem ipFCObj_eq_firstChoiceCount {I : SRIInstance} {M : SRIMatching} (hM : I.IsMatching M) :
    ipDeltaObj I 1 (ipMatrixOfMatching M) = I.firstChoiceCount M :=
  ipDeltaObj_eq_countRank hM 1

/-- The sum of all profile entries equals the number of matched agents `|A*|`, which is invariant
across all stable matchings by Gusfield–Irving Theorem 4.5.2. -/
theorem sum_countRank_eq_matched_card {I : SRIInstance} {M : SRIMatching} (hM : I.IsMatching M) :
    ∑ k ∈ Finset.range I.maxPrefLen, I.countRank M (k + 1) = (I.matchedSet M).card := by
  have hle_max : ∀ a < I.numAgents, (I.prefList a).length ≤ I.maxPrefLen := by
    intro a ha
    unfold maxPrefLen
    have hmem : I.prefList a ∈ I.prefs := by rw [prefList_eq_getElem ha]; exact List.getElem_mem ha
    have hfold : ∀ (ls : List (List ℕ)) (acc : ℕ), ∀ l ∈ ls,
        l.length ≤ ls.foldl (fun m x => max m x.length) acc := by
      intro ls; induction ls with
      | nil => intro _ _ h; cases h
      | cons y ys ih =>
        intro acc l hl
        rcases List.mem_cons.mp hl with rfl | hys
        · have hge : ∀ (zs : List (List ℕ)) (m : ℕ),
              m ≤ zs.foldl (fun a x => max a x.length) m := by
            intro zs; induction zs with
            | nil => intro _; exact le_rfl
            | cons z zs ihz => intro m; exact le_trans (le_max_left _ _) (ihz _)
          exact le_trans (le_max_right _ _) (hge ys _)
        · exact ih _ l hys
    exact hfold I.prefs 0 _ hmem
  calc ∑ k ∈ Finset.range I.maxPrefLen, I.countRank M (k + 1)
      = ∑ k ∈ Finset.range I.maxPrefLen, ∑ u ∈ Finset.range I.numAgents,
          match M.ofPartner u with | some v => if I.rank u v = k + 1 then 1 else 0 | none => 0 :=
        Finset.sum_congr rfl fun k _ => countRank_eq_finset_sum I M (k + 1)
    _ = ∑ u ∈ Finset.range I.numAgents, ∑ k ∈ Finset.range I.maxPrefLen,
          match M.ofPartner u with | some v => if I.rank u v = k + 1 then 1 else 0 | none => 0 :=
        Finset.sum_comm
    _ = ∑ u ∈ Finset.range I.numAgents, if (M.ofPartner u).isSome then 1 else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_lt := Finset.mem_range.mp hu
        cases hm : M.ofPartner u with
        | none => simp
        | some v =>
          have hv_in : v ∈ I.prefList u := (hM.acceptable hm).mem_left
          have hr_pos : 0 < I.rank u v := by unfold rank; simp [hv_in]
          have hr_le : I.rank u v ≤ I.maxPrefLen := by
            have h1 : I.rank u v ≤ (I.prefList u).length := by
              unfold rank; simp only [hv_in, ↓reduceIte]; exact List.idxOf_lt_length_of_mem hv_in
            exact h1.trans (hle_max u hu_lt)
          have hsum : (∑ k ∈ Finset.range I.maxPrefLen, if I.rank u v = k + 1 then 1 else 0) =
              ∑ k ∈ Finset.range I.maxPrefLen, if k = I.rank u v - 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases h : k = I.rank u v - 1
            · subst h
              have hEq : I.rank u v - 1 + 1 = I.rank u v := by omega
              simp only [hEq, ↓reduceIte]
            · simp [h, show I.rank u v ≠ k + 1 by omega]
          rw [hsum, Finset.sum_ite_eq']
          simp [show I.rank u v - 1 < I.maxPrefLen by omega]
    _ = (I.matchedSet M).card := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1

private theorem listLexLe_eq_len_iff {xs ys : List ℕ} (hlen : xs.length = ys.length) :
    ListLexLe xs ys ↔
      xs = ys ∨ ∃ k < xs.length, (∀ j < k, xs.getD j 0 = ys.getD j 0) ∧
        xs.getD k 0 < ys.getD k 0 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [ListLexLe]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      constructor
      · rintro (hEq | hlex)
        · exact Or.inl hEq
        · cases hlex with
          | rel hlt =>
            exact Or.inr ⟨0, by simp, fun j hj => by omega, by simpa using hlt⟩
          | cons htail =>
            rcases (ih hlen).mp (Or.inr htail) with hEq | ⟨k, hk, hpre, hlt⟩
            · exact Or.inl (by rw [hEq])
            · refine Or.inr ⟨k + 1, by simp; omega, fun j hj => ?_, by simpa using hlt⟩
              cases j with
              | zero => rfl
              | succ j' => simpa using hpre j' (by omega)
      · rintro (hEq | ⟨k, hk, hpre, hlt⟩)
        · exact Or.inl hEq
        · cases k with
          | zero => exact Or.inr (List.Lex.rel (by simpa using hlt))
          | succ k' =>
            have hxy : x = y := by simpa using hpre 0 (by omega)
            subst hxy
            have hsub := (ih hlen).mpr (Or.inr ⟨k', by simp at hk; omega,
              fun j hj => by simpa using hpre (j + 1) (by omega), by simpa using hlt⟩)
            rcases hsub with hEq | hlex
            · exact Or.inl (by rw [hEq])
            · exact Or.inr (List.Lex.cons hlex)

private theorem countRank_le_numAgents (I : SRIInstance) (M : SRIMatching) (r : ℕ) :
    I.countRank M r ≤ I.numAgents := by
  unfold countRank
  exact (List.countP_le_length).trans (by simp)

/-- Iterative rank-maximal IP specification (`main.tex:921-924`): for `r = 1, …, L - 1`, `y r`
maximizes `countRank M r` subject to `countRank M j ≥ y j` for `1 ≤ j < r`. -/
@[expose] def IPRankMaximalIter (I : SRIInstance) (y : ℕ → ℕ) (M : SRIMatching) : Prop :=
  I.IsStable M ∧
  ∀ r, 1 ≤ r → r < I.maxPrefLen →
    y r = sSup { k | ∃ M', I.IsStable M' ∧
      (∀ j, 1 ≤ j → j < r → y j ≤ I.countRank M' j) ∧ I.countRank M' r = k } ∧
    y r ≤ I.countRank M r

/-- **Section 5.1 (`main.tex:921-924`)**: iterative IP maximization through `i = L - 1`
characterizes rank-maximal stable matchings (since `∑_{r=1}^L p_r = |A*|` is invariant). -/
theorem ipRankMaximalIter_iff_isRankMaximal {I : SRIInstance} {M : SRIMatching} :
    (∃ y, IPRankMaximalIter I y M) ↔ I.IsRankMaximal M := by
  have hsum_eq : ∀ {M₁ M₂ : SRIMatching}, I.IsStable M₁ → I.IsStable M₂ →
      ∑ k ∈ Finset.range I.maxPrefLen, I.countRank M₁ (k + 1) =
        ∑ k ∈ Finset.range I.maxPrefLen, I.countRank M₂ (k + 1) := fun h1 h2 => by
    rw [sum_countRank_eq_matched_card h1.1, sum_countRank_eq_matched_card h2.1,
      matchedSet_eq_of_isStable h1 h2]
  have hprof_get : ∀ N k, k < I.maxPrefLen → (I.profile N).getD k 0 = I.countRank N (k + 1) := by
    intro N k hk; unfold profile
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
  constructor
  · rintro ⟨y, hM, hiter⟩
    have hy_eq : ∀ r, 1 ≤ r → r < I.maxPrefLen → I.countRank M r = y r := by
      intro r hr1 hrL
      have ⟨hy, hle⟩ := hiter r hr1 hrL
      have hmem : I.countRank M r ∈ { k | ∃ M', I.IsStable M' ∧
          (∀ j, 1 ≤ j → j < r → y j ≤ I.countRank M' j) ∧ I.countRank M' r = k } :=
        ⟨M, hM, fun j hj1 hjr => (hiter j hj1 (by omega)).2, rfl⟩
      have hbdd : BddAbove { k | ∃ M', I.IsStable M' ∧
          (∀ j, 1 ≤ j → j < r → y j ≤ I.countRank M' j) ∧ I.countRank M' r = k } :=
        ⟨I.numAgents, by rintro _ ⟨M', _, _, rfl⟩; exact countRank_le_numAgents I M' r⟩
      have hge : I.countRank M r ≤ y r := hy ▸ le_csSup hbdd hmem
      omega
    refine ⟨hM, fun M' hM' => ?_⟩
    have hlen : (I.profile M').length = (I.profile M).length := by simp [profile]
    rw [listLexLe_eq_len_iff hlen]
    by_cases hEq : I.profile M' = I.profile M
    · exact Or.inl hEq
    · right
      have hex : ∃ k < I.maxPrefLen, (I.profile M').getD k 0 ≠ (I.profile M).getD k 0 := by
        by_contra hall
        push Not at hall
        apply hEq
        apply List.ext_getElem hlen
        intro k hk₁ hk₂
        rw [← List.getD_eq_getElem _ 0 hk₁, ← List.getD_eq_getElem _ 0 hk₂]
        exact hall k (by simpa [profile] using hk₁)
      classical
      let k₀ := Nat.find hex
      have hk₀_lt : k₀ < I.maxPrefLen := (Nat.find_spec hex).1
      have hk₀_ne : (I.profile M').getD k₀ 0 ≠ (I.profile M).getD k₀ 0 := (Nat.find_spec hex).2
      have hpre : ∀ j < k₀, (I.profile M').getD j 0 = (I.profile M).getD j 0 := by
        intro j hj; by_contra hne
        exact Nat.find_min hex hj ⟨lt_trans hj hk₀_lt, hne⟩
      refine ⟨k₀, by simpa [profile] using hk₀_lt, hpre, ?_⟩
      by_cases hlast : k₀ + 1 < I.maxPrefLen
      · have hpre_y : ∀ j, 1 ≤ j → j < k₀ + 1 → y j ≤ I.countRank M' j := by
          intro j hj1 hjk
          have hj_lt : j - 1 < k₀ := by omega
          have h1 := hpre (j - 1) hj_lt
          rw [hprof_get M' (j - 1) (by omega), hprof_get M (j - 1) (by omega)] at h1
          have hj_eq : j - 1 + 1 = j := by omega
          rw [hj_eq] at h1
          rw [h1, hy_eq j hj1 (by omega)]
        have hmem : I.countRank M' (k₀ + 1) ∈ { k | ∃ N, I.IsStable N ∧
            (∀ j, 1 ≤ j → j < k₀ + 1 → y j ≤ I.countRank N j) ∧ I.countRank N (k₀ + 1) = k } :=
          ⟨M', hM', hpre_y, rfl⟩
        have hbdd : BddAbove { k | ∃ N, I.IsStable N ∧
            (∀ j, 1 ≤ j → j < k₀ + 1 → y j ≤ I.countRank N j) ∧ I.countRank N (k₀ + 1) = k } :=
          ⟨I.numAgents, by rintro _ ⟨N, _, _, rfl⟩; exact countRank_le_numAgents I N _⟩
        have hle := (hiter (k₀ + 1) (by omega) hlast).1 ▸ le_csSup hbdd hmem
        rw [hprof_get M' k₀ hk₀_lt, hprof_get M k₀ hk₀_lt] at hk₀_ne ⊢
        rw [hy_eq (k₀ + 1) (by omega) hlast] at hk₀_ne ⊢
        omega
      · exfalso
        have hk₀_eq : k₀ + 1 = I.maxPrefLen := by omega
        have hs := hsum_eq hM' hM
        rw [← hk₀_eq, Finset.sum_range_succ, Finset.sum_range_succ] at hs
        have hpre_sum : ∑ j ∈ Finset.range k₀, I.countRank M' (j + 1) =
            ∑ j ∈ Finset.range k₀, I.countRank M (j + 1) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt := Finset.mem_range.mp hj
          have h1 := hpre j hj_lt
          rwa [hprof_get M' j (by omega), hprof_get M j (by omega)] at h1
        rw [hprof_get M' k₀ hk₀_lt, hprof_get M k₀ hk₀_lt] at hk₀_ne
        omega
  · rintro ⟨hM, hmax⟩
    refine ⟨fun r => I.countRank M r, hM, fun r hr1 hrL => ⟨?_, le_rfl⟩⟩
    have hmem : I.countRank M r ∈ { k | ∃ M', I.IsStable M' ∧
        (∀ j, 1 ≤ j → j < r → I.countRank M j ≤ I.countRank M' j) ∧ I.countRank M' r = k } :=
      ⟨M, hM, fun _ _ _ => le_rfl, rfl⟩
    have hle_all : ∀ k ∈ { k | ∃ M', I.IsStable M' ∧
        (∀ j, 1 ≤ j → j < r → I.countRank M j ≤ I.countRank M' j) ∧ I.countRank M' r = k },
        k ≤ I.countRank M r := by
      rintro _ ⟨M', hM', hpre, rfl⟩
      have hlex := hmax M' hM'
      have hlen : (I.profile M').length = (I.profile M).length := by simp [profile]
      rcases (listLexLe_eq_len_iff hlen).mp hlex with hEq | ⟨k, hk, heq_k, hlt_k⟩
      · have := congrArg (fun l => l.getD (r - 1) 0) hEq
        rw [hprof_get M' (r - 1) (by omega), hprof_get M (r - 1) (by omega),
          show r - 1 + 1 = r by omega] at this
        omega
      · by_cases hkr : k < r - 1
        · have h1 := hpre (k + 1) (by omega) (by omega)
          rw [hprof_get M' k (by omega), hprof_get M k (by omega)] at hlt_k
          omega
        · by_cases hke : k = r - 1
          · subst hke
            rw [hprof_get M' (r - 1) (by omega), hprof_get M (r - 1) (by omega),
              show r - 1 + 1 = r by omega] at hlt_k
            omega
          · have h1 := heq_k (r - 1) (by omega)
            rw [hprof_get M' (r - 1) (by omega), hprof_get M (r - 1) (by omega),
              show r - 1 + 1 = r by omega] at h1
            omega
    exact le_antisymm (le_csSup ⟨I.countRank M r, hle_all⟩ hmem)
      (csSup_le ⟨_, hmem⟩ hle_all)

/-- Iterative generous IP specification (`main.tex:925`): from `r = L` down to `r = 2`,
`ytilde r` minimizes `countRank M r` subject to `countRank M j ≤ ytilde j` for `r < j ≤ L`. -/
@[expose] def IPGenerousIter (I : SRIInstance) (ytilde : ℕ → ℕ) (M : SRIMatching) : Prop :=
  I.IsStable M ∧
  ∀ r, 2 ≤ r → r ≤ I.maxPrefLen →
    ytilde r = sInf { k | ∃ M', I.IsStable M' ∧
      (∀ j, r < j → j ≤ I.maxPrefLen → I.countRank M' j ≤ ytilde j) ∧ I.countRank M' r = k } ∧
    I.countRank M r ≤ ytilde r

/-- **Section 5.1 (`main.tex:925`)**: iterative IP minimization from `i = L` down to `i = 2`
characterizes generous stable matchings. -/
theorem ipGenerousIter_iff_isGenerous {I : SRIInstance} {M : SRIMatching} :
    (∃ ytilde, IPGenerousIter I ytilde M) ↔ I.IsGenerous M := by
  have hsum_eq : ∀ {M₁ M₂ : SRIMatching}, I.IsStable M₁ → I.IsStable M₂ →
      ∑ k ∈ Finset.range I.maxPrefLen, I.countRank M₁ (k + 1) =
        ∑ k ∈ Finset.range I.maxPrefLen, I.countRank M₂ (k + 1) := fun h1 h2 => by
    rw [sum_countRank_eq_matched_card h1.1, sum_countRank_eq_matched_card h2.1,
      matchedSet_eq_of_isStable h1 h2]
  have hrev_len : ∀ N, (I.reverseProfile N).length = I.maxPrefLen := fun N => by
    simp [reverseProfile, profile]
  have hrev_get : ∀ N k, k < I.maxPrefLen →
      (I.reverseProfile N).getD k 0 = I.countRank N (I.maxPrefLen - k) := by
    intro N k hk
    unfold reverseProfile profile
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_reverse, List.getElem_map,
      List.getElem_range]
    simp only [List.length_map, List.length_range]
    congr 1; omega
  constructor
  · rintro ⟨yt, hM, hiter⟩
    have hyt_eq : ∀ r, 2 ≤ r → r ≤ I.maxPrefLen → I.countRank M r = yt r := by
      intro r hr2 hrL
      have ⟨hyt, hle⟩ := hiter r hr2 hrL
      have hmem : I.countRank M r ∈ { k | ∃ M', I.IsStable M' ∧
          (∀ j, r < j → j ≤ I.maxPrefLen → I.countRank M' j ≤ yt j) ∧ I.countRank M' r = k } :=
        ⟨M, hM, fun j hjr hjL => (hiter j (by omega) hjL).2, rfl⟩
      have hge : yt r ≤ I.countRank M r := hyt ▸ Nat.sInf_le hmem
      omega
    refine ⟨hM, fun M' hM' => ?_⟩
    have hlen : (I.reverseProfile M).length = (I.reverseProfile M').length := by
      rw [hrev_len, hrev_len]
    rw [listLexLe_eq_len_iff hlen]
    by_cases hEq : I.reverseProfile M = I.reverseProfile M'
    · exact Or.inl hEq
    · right
      have hex : ∃ k < I.maxPrefLen,
          (I.reverseProfile M).getD k 0 ≠ (I.reverseProfile M').getD k 0 := by
        by_contra hall; push Not at hall; apply hEq
        apply List.ext_getElem hlen
        intro k hk₁ hk₂
        rw [← List.getD_eq_getElem _ 0 hk₁, ← List.getD_eq_getElem _ 0 hk₂]
        exact hall k (by rwa [hrev_len] at hk₁)
      classical
      let k₀ := Nat.find hex
      have hk₀_lt : k₀ < I.maxPrefLen := (Nat.find_spec hex).1
      have hk₀_ne : (I.reverseProfile M).getD k₀ 0 ≠ (I.reverseProfile M').getD k₀ 0 :=
        (Nat.find_spec hex).2
      have hpre : ∀ j < k₀, (I.reverseProfile M).getD j 0 = (I.reverseProfile M').getD j 0 := by
        intro j hj; by_contra hne; exact Nat.find_min hex hj ⟨lt_trans hj hk₀_lt, hne⟩
      refine ⟨k₀, by rwa [hrev_len], hpre, ?_⟩
      set r := I.maxPrefLen - k₀
      by_cases hr2 : 2 ≤ r
      · have hpre_y : ∀ j, r < j → j ≤ I.maxPrefLen → I.countRank M' j ≤ yt j := by
          intro j hjr hjL
          have hj_lt : I.maxPrefLen - j < k₀ := by omega
          have h1 := hpre (I.maxPrefLen - j) hj_lt
          rw [hrev_get M _ (by omega), hrev_get M' _ (by omega),
            show I.maxPrefLen - (I.maxPrefLen - j) = j by omega] at h1
          rw [← h1, hyt_eq j (by omega) hjL]
        have hmem : I.countRank M' r ∈ { k | ∃ N, I.IsStable N ∧
            (∀ j, r < j → j ≤ I.maxPrefLen → I.countRank N j ≤ yt j) ∧ I.countRank N r = k } :=
          ⟨M', hM', hpre_y, rfl⟩
        have hle := (hiter r hr2 (by omega)).1 ▸ Nat.sInf_le hmem
        rw [hrev_get M k₀ hk₀_lt, hrev_get M' k₀ hk₀_lt] at hk₀_ne ⊢
        change I.countRank M r ≠ I.countRank M' r at hk₀_ne
        change I.countRank M r < I.countRank M' r
        rw [hyt_eq r hr2 (by omega)] at hk₀_ne ⊢
        omega
      · exfalso
        have hr1 : r = 1 := by omega
        have hk₀_eq : k₀ + 1 = I.maxPrefLen := by omega
        have hs := hsum_eq hM hM'
        have hpos : 0 < I.maxPrefLen := by omega
        rw [show I.maxPrefLen = (I.maxPrefLen - 1) + 1 by omega, Finset.sum_range_succ',
          Finset.sum_range_succ'] at hs
        have htail : ∑ x ∈ Finset.range (I.maxPrefLen - 1), I.countRank M (x + 1 + 1) =
            ∑ x ∈ Finset.range (I.maxPrefLen - 1), I.countRank M' (x + 1 + 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx_lt := Finset.mem_range.mp hx
          have hj_lt : I.maxPrefLen - (x + 2) < k₀ := by omega
          have h1 := hpre (I.maxPrefLen - (x + 2)) hj_lt
          rw [hrev_get M _ (by omega), hrev_get M' _ (by omega),
            show I.maxPrefLen - (I.maxPrefLen - (x + 2)) = x + 1 + 1 by omega] at h1
          exact h1
        rw [hrev_get M k₀ hk₀_lt, hrev_get M' k₀ hk₀_lt,
          show I.maxPrefLen - k₀ = 0 + 1 by omega] at hk₀_ne
        omega
  · rintro ⟨hM, hmin⟩
    refine ⟨fun r => I.countRank M r, hM, fun r hr2 hrL => ⟨?_, le_rfl⟩⟩
    have hmem : I.countRank M r ∈ { k | ∃ M', I.IsStable M' ∧
        (∀ j, r < j → j ≤ I.maxPrefLen → I.countRank M' j ≤ I.countRank M j) ∧
        I.countRank M' r = k } :=
      ⟨M, hM, fun _ _ _ => le_rfl, rfl⟩
    have hge_all : ∀ k ∈ { k | ∃ M', I.IsStable M' ∧
        (∀ j, r < j → j ≤ I.maxPrefLen → I.countRank M' j ≤ I.countRank M j) ∧
        I.countRank M' r = k },
        I.countRank M r ≤ k := by
      rintro _ ⟨M', hM', hpre, rfl⟩
      have hlex := hmin M' hM'
      have hlen : (I.reverseProfile M).length = (I.reverseProfile M').length := by
        rw [hrev_len, hrev_len]
      rcases (listLexLe_eq_len_iff hlen).mp hlex with hEq | ⟨k, hk, heq_k, hlt_k⟩
      · have := congrArg (fun l => l.getD (I.maxPrefLen - r) 0) hEq
        rw [hrev_get M _ (by omega), hrev_get M' _ (by omega),
          show I.maxPrefLen - (I.maxPrefLen - r) = r by omega] at this
        omega
      · rw [hrev_len] at hk
        by_cases hkr : k < I.maxPrefLen - r
        · have h1 := hpre (I.maxPrefLen - k) (by omega) (by omega)
          rw [hrev_get M k hk, hrev_get M' k hk] at hlt_k
          omega
        · by_cases hke : k = I.maxPrefLen - r
          · subst hke
            rw [hrev_get M _ hk, hrev_get M' _ hk,
              show I.maxPrefLen - (I.maxPrefLen - r) = r by omega] at hlt_k
            omega
          · have h1 := heq_k (I.maxPrefLen - r) (by omega)
            rw [hrev_get M _ (by omega), hrev_get M' _ (by omega),
              show I.maxPrefLen - (I.maxPrefLen - r) = r by omega] at h1
            omega
    exact le_antisymm (le_csInf ⟨_, hmem⟩ hge_all) (Nat.sInf_le hmem)

/-- Almost-stable IP constraints (`main.tex:927-933`). -/
@[expose] def IPAlmostStableFeasible (I : SRIInstance) (x b : ℕ → ℕ → ℕ) : Prop :=
  IPMatchingFeasible I x ∧
  (∀ u < I.numAgents, ∀ v < I.numAgents, b u v = 0 ∨ b u v = 1) ∧
  ∀ u < I.numAgents, ∀ v < I.numAgents, I.Acceptable u v →
    (∑ i ∈ (Finset.range I.numAgents).filter (fun i => I.Acceptable u i ∧ I.Prefers u i v),
      x u i) +
    (∑ j ∈ (Finset.range I.numAgents).filter (fun j => I.Acceptable v j ∧ I.Prefers v j u),
      x v j) +
    x u v + b u v ≥ 1

/-- Unordered blocking-pair IP objective `∑_{\{u,v\} ∈ E} b_{u,v}` (`main.tex:933`). -/
@[expose] def ipAlmostStableObj (I : SRIInstance) (b : ℕ → ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.range I.numAgents,
    ∑ v ∈ (Finset.range I.numAgents).filter (fun v => u < v ∧ I.Acceptable u v), b u v

private theorem blockingPairCount_eq_finset_sum (I : SRIInstance) (M : SRIMatching) :
    I.blockingPairCount M = ∑ u ∈ Finset.range I.numAgents,
      ∑ v ∈ (Finset.range I.numAgents).filter (fun v => u < v ∧ I.Acceptable u v),
        if I.isBlockingPairBool M u v then 1 else 0 := by
  unfold blockingPairCount
  have hgen : ∀ (l : List ℕ) (init : ℕ) (g : ℕ → ℕ),
      l.foldl (fun acc a => acc + g a) init = init + (l.map g).sum := by
    intro l; induction l with
    | nil => intro init g; simp
    | cons x xs ih =>
      intro init g; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hcount : ∀ (l : List ℕ) (p : ℕ → Bool),
      l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
    intro l p; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]; cases p x <;> simp; omega
  rw [hgen, Nat.zero_add, list_sum_range_eq_finset_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hcount, list_sum_range_eq_finset_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  by_cases hlt : u < v
  · by_cases hbp : I.isBlockingPairBool M u v = true
    · have hbp' := (isBlockingPairBool_eq_true_iff).mp hbp
      simp [hlt, hbp, hbp'.2.1]
    · simp [hlt, hbp]
  · simp [hlt]

/-- **Section 5.1 (`main.tex:927-933`)**: for any matching `M`, the minimum of `ipAlmostStableObj`
over feasible `b` equals `I.blockingPairCount M`. -/
theorem ipAlmostStable_min_eq_blockingPairCount {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (hM : I.IsMatching M) :
    (∀ b, IPAlmostStableFeasible I (ipMatrixOfMatching M) b →
      I.blockingPairCount M ≤ ipAlmostStableObj I b) ∧
    (∃ b, IPAlmostStableFeasible I (ipMatrixOfMatching M) b ∧
      ipAlmostStableObj I b = I.blockingPairCount M) := by
  constructor
  · intro b hb
    rw [blockingPairCount_eq_finset_sum]
    unfold ipAlmostStableObj
    refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
    have hu_lt := Finset.mem_range.mp hu
    have hv_f := Finset.mem_filter.mp hv
    have hv_lt := Finset.mem_range.mp hv_f.1
    split_ifs with hbp
    · have hbp' := (isBlockingPairBool_eq_true_iff).mp hbp
      have h3 := hb.2.2 u hu_lt v hv_lt hbp'.2.1
      rw [ip_pref_sum_eq hM, ip_pref_sum_eq hM] at h3
      have hpa := hbp'.2.2.1; have hpb := hbp'.2.2.2
      have hza : (match M.ofPartner u with
          | some w => if I.Prefers u w v then 1 else 0 | none => 0) = 0 := by
        cases hm : M.ofPartner u with
        | none => rfl
        | some w => rw [hm] at hpa; simp [show ¬ I.Prefers u w v from fun h => h.asymm hpa.2]
      have hzb : (match M.ofPartner v with
          | some w => if I.Prefers v w u then 1 else 0 | none => 0) = 0 := by
        cases hm : M.ofPartner v with
        | none => rfl
        | some w => rw [hm] at hpb; simp [show ¬ I.Prefers v w u from fun h => h.asymm hpb.2]
      have hzab : ipMatrixOfMatching M u v = 0 := by
        unfold ipMatrixOfMatching; split_ifs with h
        · rw [h] at hpa; exact absurd rfl hpa.2.ne
        · rfl
      omega
    · exact Nat.zero_le _
  · refine ⟨fun u v => if I.isBlockingPairBool M u v then 1 else 0,
      ⟨ipMatchingFeasible_of_isMatching hM, fun _ _ _ _ => by dsimp only; split_ifs <;> simp,
        fun u hu v hv hacc => ?_⟩,
      (blockingPairCount_eq_finset_sum I M).symm⟩
    rw [ip_pref_sum_eq hM, ip_pref_sum_eq hM]
    by_cases hbp : I.isBlockingPairBool M u v = true
    · simp only [hbp, ↓reduceIte]; omega
    · simp only [hbp, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hnot_bp : ¬ I.IsBlockingPair M u v := fun h => hbp (isBlockingPairBool_eq_true_iff.mpr h)
      by_contra hlt
      have h0 : ipMatrixOfMatching M u v = 0 := by omega
      have hne_u : M.ofPartner u ≠ some v := fun h => by simp [ipMatrixOfMatching, h] at h0
      have hne_v : M.ofPartner v ≠ some u := fun h => hne_u (hM.symm h)
      have hpo : ∀ {a b : ℕ}, I.Acceptable a b → M.ofPartner a ≠ some b →
          (match M.ofPartner a with | some w => if I.Prefers a w b then 1 else 0 | none => 0) = 0 →
          I.PrefersOpt a b (M.ofPartner a) := by
        intro a b hab hne hzero
        cases hm : M.ofPartner a with
        | none => exact ⟨hab.mem_left, trivial⟩
        | some w =>
          rw [hm] at hzero
          have hnot : ¬ I.Prefers a w b := fun hp => by simp [hp] at hzero
          have hw_ne : w ≠ b := fun hEq => hne (by rw [hm, hEq])
          have hw_in : w ∈ I.prefList a := (hM.acceptable hm).mem_left
          refine ⟨hab.mem_left, hab.mem_left, hw_in, ?_⟩
          have hne_idx : (I.prefList a).idxOf b ≠ (I.prefList a).idxOf w := fun hEq =>
            hw_ne ((List.idxOf_inj hab.mem_left).mp hEq).symm
          have hnot_lt : ¬ (I.prefList a).idxOf w < (I.prefList a).idxOf b :=
            fun h => hnot ⟨hw_in, hab.mem_left, h⟩
          omega
      exact hnot_bp ⟨hwf.ne_of_acceptable hacc, hacc,
        hpo hacc hne_u (by omega), hpo hacc.symm hne_v (by omega)⟩

/-! ### Section 5.2: Constraint Programming Model (`main.tex:971-1016`) -/

/-- 0-indexed rank in Prosser's CP model (`main.tex:977, 987, 1021`): acceptable partners occupy
`0, …, len - 1` (`< n - 1`), and being unmatched (self-matched) occupies `n - 1`. -/
@[expose] def cpRank (I : SRIInstance) (i j : ℕ) : ℕ :=
  if j ∈ I.prefList i then (I.prefList i).idxOf j else I.numAgents - 1

/-- CP matching constraints: valid domain `0..len-1` or `n - 1` (self/unmatched), plus symmetry
`agent[i] = rank(i, j) ⇒ agent[j] = rank(j, i)` (`main.tex:982, 987, 1021`). -/
@[expose] def CPMatchingFeasible (I : SRIInstance) (agent : ℕ → ℕ) : Prop :=
  (∀ i < I.numAgents, agent i < (I.prefList i).length ∨ agent i = I.numAgents - 1) ∧
  (∀ i < I.numAgents, ∀ j ∈ I.prefList i, agent i = cpRank I i j → agent j = cpRank I j i)

/-- CP stable-matching constraints: `CPMatchingFeasible` plus the no-blocking implication
`agent[i] > rank(i, j) ⇒ agent[j] < rank(j, i)` (`main.tex:981-983`). -/
@[expose] def CPStableFeasible (I : SRIInstance) (agent : ℕ → ℕ) : Prop :=
  CPMatchingFeasible I agent ∧
  ∀ i < I.numAgents, ∀ j ∈ I.prefList i, cpRank I i j < agent i → agent j < cpRank I j i

/-- Encoding an `SRIMatching` into Prosser's 0-indexed CP variable array `agent[i]`. -/
@[expose] def cpAssignOfMatching (I : SRIInstance) (M : SRIMatching) (i : ℕ) : ℕ :=
  match M.ofPartner i with
  | some j => cpRank I i j
  | none => I.numAgents - 1

/-- Decoding a CP assignment `agent[i]` back into an `SRIMatching`. -/
@[expose] def matchingOfCPAssign (I : SRIInstance) (agent : ℕ → ℕ) : SRIMatching :=
  ⟨(List.range I.numAgents).map fun i =>
    if h : agent i < (I.prefList i).length then some (I.prefList i)[agent i] else none⟩

private theorem prefList_length_le_pred {I : SRIInstance} (hwf : I.IsWellFormed)
    {i : ℕ} (hi : i < I.numAgents) : (I.prefList i).length ≤ I.numAgents - 1 := by
  have hsub : (I.prefList i).toFinset ⊆ (Finset.range I.numAgents).erase i := by
    intro j hj
    rw [List.mem_toFinset] at hj
    have h := hwf.2.1 i hi j hj
    exact Finset.mem_erase.mpr ⟨h.2, Finset.mem_range.mpr h.1⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hwf.1 i hi),
    Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range] at hcard
  exact hcard

theorem cpMatchingFeasible_of_isMatching {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (hM : I.IsMatching M) :
    CPMatchingFeasible I (cpAssignOfMatching I M) := by
  refine ⟨fun i hi => ?_, fun i hi j hj hEq => ?_⟩
  · unfold cpAssignOfMatching
    cases hm : M.ofPartner i with
    | none => exact Or.inr rfl
    | some j =>
      have hj_in := (hM.acceptable hm).mem_left
      left; unfold cpRank; simp only [hj_in, ↓reduceIte]
      exact List.idxOf_lt_length_of_mem hj_in
  · unfold cpAssignOfMatching at hEq ⊢
    have hlt_len : cpRank I i j < (I.prefList i).length := by
      unfold cpRank; simp only [hj, ↓reduceIte]; exact List.idxOf_lt_length_of_mem hj
    have hle_pred := prefList_length_le_pred hwf hi
    cases hm : M.ofPartner i with
    | none =>
      rw [hm] at hEq
      dsimp only at hEq
      have := hlt_len.trans_le hle_pred
      omega
    | some w =>
      rw [hm] at hEq
      have hw_in := (hM.acceptable hm).mem_left
      unfold cpRank at hEq; simp only [hw_in, hj, ↓reduceIte] at hEq
      have hwj : w = j := (List.idxOf_inj hw_in).mp hEq
      subst hwj
      rw [hM.symm hm]

theorem isMatching_of_cpMatchingFeasible {I : SRIInstance} {agent : ℕ → ℕ}
    (hwf : I.IsWellFormed) (ha : CPMatchingFeasible I agent) :
    I.IsMatching (matchingOfCPAssign I agent) := by
  refine ⟨by simp [matchingOfCPAssign], fun i hi j hij => ?_⟩
  have hof : (matchingOfCPAssign I agent).ofPartner i =
      if h : agent i < (I.prefList i).length then some (I.prefList i)[agent i] else none := by
    unfold matchingOfCPAssign
    rw [SRIMatching.ofPartner_mk, List.getD_eq_getElem _ _ (by simp [hi]),
      List.getElem_map, List.getElem_range]
  rw [hof] at hij
  split_ifs at hij with hlt
  · cases Option.some.inj hij
    have hj_in : (I.prefList i)[agent i] ∈ I.prefList i := List.getElem_mem hlt
    have hacc : I.Acceptable i (I.prefList i)[agent i] := (hwf.acceptable_iff hi).mpr hj_in
    have hrank_i : cpRank I i (I.prefList i)[agent i] = agent i := by
      unfold cpRank; simp only [hj_in, ↓reduceIte]
      exact List.Nodup.idxOf_getElem (hwf.1 i hi) (agent i) hlt
    have haj := ha.2 i hi _ hj_in hrank_i.symm
    have hof_j : (matchingOfCPAssign I agent).ofPartner (I.prefList i)[agent i] =
        if h : agent (I.prefList i)[agent i] < (I.prefList (I.prefList i)[agent i]).length then
          some (I.prefList (I.prefList i)[agent i])[agent (I.prefList i)[agent i]]
        else none := by
      unfold matchingOfCPAssign
      rw [SRIMatching.ofPartner_mk, List.getD_eq_getElem _ _ (by simp [hacc.lt_right]),
        List.getElem_map, List.getElem_range]
    have hi_in_j : i ∈ I.prefList (I.prefList i)[agent i] := hacc.mem_right
    have hidx_lt : (I.prefList (I.prefList i)[agent i]).idxOf i <
        (I.prefList (I.prefList i)[agent i]).length := List.idxOf_lt_length_of_mem hi_in_j
    refine ⟨hwf.ne_of_acceptable hacc, hacc, ?_⟩
    rw [hof_j, haj]
    unfold cpRank; simp only [hi_in_j, ↓reduceIte, hidx_lt, ↓reduceDIte, List.getElem_idxOf]

theorem matchingOfCPAssign_cpAssignOfMatching {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (hM : I.IsMatching M) :
    matchingOfCPAssign I (cpAssignOfMatching I M) = M := by
  cases M with
  | mk partner =>
    unfold matchingOfCPAssign
    congr 1
    apply List.ext_getElem (by simp [hM.1])
    intro i hi₁ hi₂
    have hi : i < I.numAgents := by simpa using hi₁
    rw [← List.getD_eq_getElem _ none hi₁, ← List.getD_eq_getElem _ none hi₂]
    change (matchingOfCPAssign I (cpAssignOfMatching I ⟨partner⟩)).ofPartner i =
      (⟨partner⟩ : SRIMatching).ofPartner i
    unfold matchingOfCPAssign cpAssignOfMatching
    rw [SRIMatching.ofPartner_mk, List.getD_eq_getElem _ _ (by simp [hi]),
      List.getElem_map, List.getElem_range]
    change (if h : (match (⟨partner⟩ : SRIMatching).ofPartner i with
        | some j => cpRank I i j | none => I.numAgents - 1) < (I.prefList i).length then
        some (I.prefList i)[_] else none) = (⟨partner⟩ : SRIMatching).ofPartner i
    cases hm : (⟨partner⟩ : SRIMatching).ofPartner i with
    | none =>
      have hle := prefList_length_le_pred hwf hi
      simp [show ¬ I.numAgents - 1 < (I.prefList i).length by omega]
    | some j =>
      have hj_in := (hM.acceptable hm).mem_left
      have hlt : (I.prefList i).idxOf j < (I.prefList i).length :=
        List.idxOf_lt_length_of_mem hj_in
      simp [cpRank, hj_in, hlt]

theorem cpAssignOfMatching_matchingOfCPAssign {I : SRIInstance} {agent : ℕ → ℕ}
    (hwf : I.IsWellFormed) (ha : CPMatchingFeasible I agent) {i : ℕ} (hi : i < I.numAgents) :
    cpAssignOfMatching I (matchingOfCPAssign I agent) i = agent i := by
  unfold cpAssignOfMatching
  have hof : (matchingOfCPAssign I agent).ofPartner i =
      if h : agent i < (I.prefList i).length then some (I.prefList i)[agent i] else none := by
    unfold matchingOfCPAssign
    rw [SRIMatching.ofPartner_mk, List.getD_eq_getElem _ _ (by simp [hi]),
      List.getElem_map, List.getElem_range]
  rw [hof]
  rcases ha.1 i hi with hlt | heq
  · simp only [hlt, ↓reduceDIte, cpRank, List.getElem_mem hlt, ↓reduceIte]
    exact List.Nodup.idxOf_getElem (hwf.1 i hi) (agent i) hlt
  · have hle := prefList_length_le_pred hwf hi
    simp only [heq, show ¬ I.numAgents - 1 < (I.prefList i).length by omega, ↓reduceDIte]

/-- **Section 5.2 (`main.tex:981-987`)**: every stable matching yields a feasible CP assignment. -/
theorem cpStableFeasible_of_isStable {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (hM : I.IsStable M) :
    CPStableFeasible I (cpAssignOfMatching I M) := by
  refine ⟨cpMatchingFeasible_of_isMatching hwf hM.1, fun i hi j hj hlt => ?_⟩
  have hacc : I.Acceptable i j := (hwf.acceptable_iff hi).mpr hj
  have hpi : I.PrefersOpt i j (M.ofPartner i) := by
    unfold cpAssignOfMatching at hlt
    cases hm : M.ofPartner i with
    | none => exact ⟨hj, trivial⟩
    | some w =>
      rw [hm] at hlt
      have hw_in := (hM.1.acceptable hm).mem_left
      unfold cpRank at hlt; simp only [hj, hw_in, ↓reduceIte] at hlt
      exact ⟨hj, hj, hw_in, hlt⟩
  have hnot_pj : ¬ I.PrefersOpt j i (M.ofPartner j) := fun hpj =>
    hM.not_blockingPair ⟨hwf.ne_of_acceptable hacc, hacc, hpi, hpj⟩
  unfold cpAssignOfMatching
  cases hmj : M.ofPartner j with
  | none => exact absurd ⟨hacc.mem_right, by rw [hmj]; trivial⟩ hnot_pj
  | some w =>
    have hw_in := (hM.1.acceptable hmj).mem_left
    have hw_ne : w ≠ i := by
      intro hEq; subst hEq
      have hmi := hM.1.symm hmj
      unfold cpAssignOfMatching at hlt; rw [hmi] at hlt; exact lt_irrefl _ hlt
    unfold cpRank; simp only [hw_in, hacc.mem_right, ↓reduceIte]
    have hne_idx : (I.prefList j).idxOf w ≠ (I.prefList j).idxOf i := fun hEq =>
      hw_ne ((List.idxOf_inj hw_in).mp hEq)
    have hnot_lt : ¬ (I.prefList j).idxOf i < (I.prefList j).idxOf w := fun h =>
      hnot_pj ⟨hacc.mem_right, by rw [hmj]; exact ⟨hacc.mem_right, hw_in, h⟩⟩
    omega

/-- **Section 5.2 (`main.tex:981-987`)**: every feasible CP assignment decodes to a stable
matching. -/
theorem isStable_of_cpStableFeasible {I : SRIInstance} {agent : ℕ → ℕ}
    (hwf : I.IsWellFormed) (ha : CPStableFeasible I agent) :
    I.IsStable (matchingOfCPAssign I agent) := by
  have hmatch := isMatching_of_cpMatchingFeasible hwf ha.1
  refine ⟨hmatch, fun i hi j hj hbp => ?_⟩
  have hlt_of_po : ∀ {u v : ℕ}, u < I.numAgents → I.Acceptable u v →
      I.PrefersOpt u v ((matchingOfCPAssign I agent).ofPartner u) →
      cpRank I u v < agent u := by
    intro u v hu huv hpo
    have hof : (matchingOfCPAssign I agent).ofPartner u =
        if h : agent u < (I.prefList u).length then some (I.prefList u)[agent u] else none := by
      unfold matchingOfCPAssign
      rw [SRIMatching.ofPartner_mk, List.getD_eq_getElem _ _ (by simp [hu]),
        List.getElem_map, List.getElem_range]
    rw [hof] at hpo
    rcases ha.1.1 u hu with hlt | heq
    · simp only [hlt, ↓reduceDIte] at hpo
      have hidx_eq := List.Nodup.idxOf_getElem (hwf.1 u hu) (agent u) hlt
      unfold cpRank; simp only [huv.mem_left, ↓reduceIte]
      have := hpo.2.2.2; rwa [hidx_eq] at this
    · have hle := prefList_length_le_pred hwf hu
      have hlt_v : (I.prefList u).idxOf v < (I.prefList u).length :=
        List.idxOf_lt_length_of_mem huv.mem_left
      unfold cpRank; simp only [huv.mem_left, ↓reduceIte]; omega
  have h1 := hlt_of_po hi hbp.2.1 hbp.2.2.1
  have h2 := hlt_of_po hj hbp.2.1.symm hbp.2.2.2
  have h3 := ha.2 i hi j hbp.2.1.mem_left h1
  omega

/-- CP egalitarian objective `cost = ∑_{i=0}^{n-1} agent[i]` (`main.tex:989-991`). -/
@[expose] def cpEgalCost (I : SRIInstance) (agent : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range I.numAgents, agent i

/-- Exact constant-shift relation between the CP egalitarian cost and `matchingCost`. -/
theorem cpEgalCost_add_matched {I : SRIInstance} {M : SRIMatching} (hM : I.IsMatching M) :
    cpEgalCost I (cpAssignOfMatching I M) + (I.matchedSet M).card =
      I.matchingCost M + (I.numAgents - (I.matchedSet M).card) * (I.numAgents - 1) := by
  have hcard_le : (I.matchedSet M).card ≤ I.numAgents := by
    have hsub : I.matchedSet M ⊆ Finset.range I.numAgents := fun i hi =>
      Finset.mem_range.mpr (mem_matchedSet_iff.mp hi).1
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcard_sum : (I.matchedSet M).card =
      ∑ i ∈ Finset.range I.numAgents, if (M.ofPartner i).isSome then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
  have hunm_sum : (I.numAgents - (I.matchedSet M).card) * (I.numAgents - 1) =
      ∑ i ∈ Finset.range I.numAgents, if (M.ofPartner i).isSome then 0 else I.numAgents - 1 := by
    have hswap : (∑ i ∈ Finset.range I.numAgents,
        if (M.ofPartner i).isSome then 0 else I.numAgents - 1) =
        ∑ i ∈ Finset.range I.numAgents,
          if ¬ (M.ofPartner i).isSome then I.numAgents - 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
    have h1 : (∑ i ∈ Finset.range I.numAgents,
        if (M.ofPartner i).isSome then 0 else I.numAgents - 1) =
        ((Finset.range I.numAgents).filter fun i => ¬ (M.ofPartner i).isSome).card *
          (I.numAgents - 1) := by
      rw [hswap, ← Finset.sum_filter (p := fun i => ¬ (M.ofPartner i).isSome)
        (f := fun _ => I.numAgents - 1)]
      simp
    rw [h1]; congr 1
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range I.numAgents)
      (p := fun i => (M.ofPartner i).isSome)
    rw [Finset.card_range] at hpart
    have hfilt : ((Finset.range I.numAgents).filter fun i => (M.ofPartner i).isSome) =
        I.matchedSet M := by
      ext u; simp [mem_matchedSet_iff, Option.isSome_iff_exists]
    rw [hfilt] at hpart; omega
  unfold cpEgalCost
  rw [matchingCost_eq_finset_sum, hunm_sum, hcard_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cpAssignOfMatching
  cases hm : M.ofPartner i with
  | none => simp
  | some j =>
    have hj_in := (hM.acceptable hm).mem_left
    simp [cpRank, rank, hj_in]

/-- **Section 5.2 (`main.tex:989-991`)**: over stable matchings of `I`, minimizing the CP sum
`∑ agent[i]` is equivalent to minimizing `matchingCost` (by Gusfield–Irving Theorem 4.5.2). -/
theorem cpEgalCost_le_iff {I : SRIInstance} {M₁ M₂ : SRIMatching}
    (hM₁ : I.IsStable M₁) (hM₂ : I.IsStable M₂) :
    cpEgalCost I (cpAssignOfMatching I M₁) ≤ cpEgalCost I (cpAssignOfMatching I M₂) ↔
      I.matchingCost M₁ ≤ I.matchingCost M₂ := by
  have h1 := cpEgalCost_add_matched hM₁.1
  have h2 := cpEgalCost_add_matched hM₂.1
  have hcard : (I.matchedSet M₁).card = (I.matchedSet M₂).card := by
    rw [matchedSet_eq_of_isStable hM₁ hM₂]
  rw [hcard] at h1
  omega

/-- CP profile array `profile[r] = |{j < n | agent[j] = r}|` (`main.tex:994-995`). -/
@[expose] def cpProfile (I : SRIInstance) (agent : ℕ → ℕ) (r : ℕ) : ℕ :=
  ((Finset.range I.numAgents).filter fun j => agent j = r).card

/-- **Section 5.2 (`main.tex:994-1005`)**: for every `0 ≤ r < I.maxPrefLen`, the CP profile array
entry `profile[r]` equals `I.countRank M (r + 1)` exactly (unmatched agents sit at `n - 1`). -/
theorem cpProfile_eq_countRank {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (hM : I.IsMatching M) {r : ℕ} (hr : r < I.maxPrefLen) :
    cpProfile I (cpAssignOfMatching I M) r = I.countRank M (r + 1) := by
  have hmax_le : I.maxPrefLen ≤ I.numAgents - 1 := by
    unfold maxPrefLen
    have hfold : ∀ (ls : List (List ℕ)) (acc : ℕ), acc ≤ I.numAgents - 1 →
        (∀ l ∈ ls, l.length ≤ I.numAgents - 1) →
        ls.foldl (fun a x => max a x.length) acc ≤ I.numAgents - 1 := by
      intro ls; induction ls with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hall
        exact ih (max acc x.length) (max_le hacc (hall x (List.mem_cons_self ..)))
          fun l hl => hall l (List.mem_cons_of_mem _ hl)
    refine hfold I.prefs 0 (Nat.zero_le _) fun l hl => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    have := prefList_length_le_pred hwf hi
    rwa [prefList_eq_getElem hi] at this
  unfold cpProfile
  rw [countRank_eq_finset_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cpAssignOfMatching
  cases hm : M.ofPartner j with
  | none =>
    simp [show I.numAgents - 1 ≠ r by omega]
  | some w =>
    have hw_in := (hM.acceptable hm).mem_left
    simp only [cpRank, rank, hw_in, ↓reduceIte]
    by_cases h : (I.prefList j).idxOf w = r
    · simp [h]
    · simp [h]

/-- Almost-stable CP constraints (`main.tex:1008-1016`). -/
@[expose] def CPAlmostStableFeasible (I : SRIInstance) (agent : ℕ → ℕ)
    (b : ℕ → ℕ → ℕ) : Prop :=
  CPMatchingFeasible I agent ∧
  (∀ i < I.numAgents, ∀ j < I.numAgents, b i j = 0 ∨ b i j = 1) ∧
  ∀ i < I.numAgents, ∀ j ∈ I.prefList i,
    cpRank I i j < agent i → agent j < cpRank I j i ∨ b i j = 1

/-- Ordered blocking-pair CP sum `blocking_sum = ∑_i ∑_j blocking[i,j]` (`main.tex:1015`). -/
@[expose] def cpBlockingSum (I : SRIInstance) (b : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range I.numAgents, ∑ j ∈ Finset.range I.numAgents, b i j

private theorem ordered_blockingPair_sum_eq_two_mul (I : SRIInstance) (M : SRIMatching) :
    (∑ i ∈ Finset.range I.numAgents, ∑ j ∈ Finset.range I.numAgents,
      if I.isBlockingPairBool M i j then 1 else 0) = 2 * I.blockingPairCount M := by
  rw [blockingPairCount_eq_finset_sum, Finset.mul_sum]
  have hsymm : ∀ i j, I.isBlockingPairBool M i j = I.isBlockingPairBool M j i := fun i j => by
    rw [Bool.eq_iff_iff, isBlockingPairBool_eq_true_iff, isBlockingPairBool_eq_true_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hdiag : ∀ i, I.isBlockingPairBool M i i = false := fun i => by
    by_cases h : I.isBlockingPairBool M i i = true
    · exact absurd rfl ((isBlockingPairBool_eq_true_iff).mp h).1
    · simpa using h
  have hsplit : ∀ i ∈ Finset.range I.numAgents,
      (∑ j ∈ Finset.range I.numAgents, if I.isBlockingPairBool M i j then 1 else 0) =
      (∑ j ∈ (Finset.range I.numAgents).filter (fun j => i < j),
        if I.isBlockingPairBool M i j then 1 else 0) +
      (∑ j ∈ (Finset.range I.numAgents).filter (fun j => j < i),
        if I.isBlockingPairBool M i j then 1 else 0) := by
    intro i _
    rw [← Finset.sum_union]
    · refine (Finset.sum_subset (fun j hj => by
        rcases Finset.mem_union.mp hj with h | h <;> exact (Finset.mem_filter.mp h).1)
        fun j hj hnot => ?_).symm
      have heq : j = i := by
        by_contra hne
        rcases lt_trichotomy i j with hlt | hEq | hgt
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hlt⟩))
        · exact hne hEq.symm
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hgt⟩))
      subst heq; simp [hdiag]
    · rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hlower : (∑ i ∈ Finset.range I.numAgents,
      ∑ j ∈ (Finset.range I.numAgents).filter (fun j => j < i),
        if I.isBlockingPairBool M i j then 1 else 0) =
      ∑ i ∈ Finset.range I.numAgents,
        ∑ j ∈ (Finset.range I.numAgents).filter (fun j => i < j),
          if I.isBlockingPairBool M i j then 1 else 0 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm]
  rw [hlower, ← two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i < j
  · by_cases hbp : I.isBlockingPairBool M i j = true
    · simp [hlt, hbp, ((isBlockingPairBool_eq_true_iff).mp hbp).2.1]
    · simp [hlt, hbp]
  · simp [hlt]

/-- **Section 5.2 (`main.tex:1008-1016`)**: for any matching `M`, minimizing `cpBlockingSum` over
feasible `b` equals `2 * I.blockingPairCount M`. -/
theorem cpAlmostStable_min_eq_two_mul_blockingPairCount {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (hM : I.IsMatching M) :
    (∀ b, CPAlmostStableFeasible I (cpAssignOfMatching I M) b →
      2 * I.blockingPairCount M ≤ cpBlockingSum I b) ∧
    (∃ b, CPAlmostStableFeasible I (cpAssignOfMatching I M) b ∧
      cpBlockingSum I b = 2 * I.blockingPairCount M) := by
  constructor
  · intro b hb
    rw [← ordered_blockingPair_sum_eq_two_mul]
    unfold cpBlockingSum
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hi_lt := Finset.mem_range.mp hi
    have hj_lt := Finset.mem_range.mp hj
    split_ifs with hbp
    · have hbp' := (isBlockingPairBool_eq_true_iff).mp hbp
      have hlt_side : ∀ {u v : ℕ}, u < I.numAgents → I.Acceptable u v →
          I.PrefersOpt u v (M.ofPartner u) → cpRank I u v < cpAssignOfMatching I M u := by
        intro u v hu huv hpo
        unfold cpAssignOfMatching
        cases hm : M.ofPartner u with
        | none =>
          have hle := prefList_length_le_pred hwf hu
          have hidx := List.idxOf_lt_length_of_mem huv.mem_left
          unfold cpRank; simp only [huv.mem_left, ↓reduceIte]; omega
        | some w =>
          rw [hm] at hpo
          have hw_in := (hM.acceptable hm).mem_left
          unfold cpRank; simp only [huv.mem_left, hw_in, ↓reduceIte]
          exact hpo.2.2.2
      have h1 := hlt_side hi_lt hbp'.2.1 hbp'.2.2.1
      have h2 := hlt_side hj_lt hbp'.2.1.symm hbp'.2.2.2
      rcases hb.2.2 i hi_lt j hbp'.2.1.mem_left h1 with hlt | hEq
      · omega
      · omega
    · exact Nat.zero_le _
  · refine ⟨fun i j => if I.isBlockingPairBool M i j then 1 else 0,
      ⟨cpMatchingFeasible_of_isMatching hwf hM, fun _ _ _ _ => by dsimp only; split_ifs <;> simp,
        fun i hi j hj hlt => ?_⟩,
      ordered_blockingPair_sum_eq_two_mul I M⟩
    by_cases hbp : I.isBlockingPairBool M i j = true
    · exact Or.inr (by simp [hbp])
    · left
      have hacc : I.Acceptable i j := (hwf.acceptable_iff hi).mpr hj
      have hpi : I.PrefersOpt i j (M.ofPartner i) := by
        unfold cpAssignOfMatching at hlt
        cases hm : M.ofPartner i with
        | none => exact ⟨hj, trivial⟩
        | some w =>
          rw [hm] at hlt
          have hw_in := (hM.acceptable hm).mem_left
          unfold cpRank at hlt; simp only [hj, hw_in, ↓reduceIte] at hlt
          exact ⟨hj, hj, hw_in, hlt⟩
      have hnot_pj : ¬ I.PrefersOpt j i (M.ofPartner j) := fun hpj =>
        hbp (isBlockingPairBool_eq_true_iff.mpr ⟨hwf.ne_of_acceptable hacc, hacc, hpi, hpj⟩)
      unfold cpAssignOfMatching
      cases hmj : M.ofPartner j with
      | none => exact absurd ⟨hacc.mem_right, by rw [hmj]; trivial⟩ hnot_pj
      | some w =>
        have hw_in := (hM.acceptable hmj).mem_left
        have hw_ne : w ≠ i := by
          intro hEq; subst hEq
          have hmi := hM.symm hmj
          unfold cpAssignOfMatching at hlt; rw [hmi] at hlt; exact lt_irrefl _ hlt
        unfold cpRank; simp only [hw_in, hacc.mem_right, ↓reduceIte]
        have hne_idx : (I.prefList j).idxOf w ≠ (I.prefList j).idxOf i := fun hEq =>
          hw_ne ((List.idxOf_inj hw_in).mp hEq)
        have hnot_lt : ¬ (I.prefList j).idxOf i < (I.prefList j).idxOf w := fun h =>
          hnot_pj ⟨hacc.mem_right, by rw [hmj]; exact ⟨hacc.mem_right, hw_in, h⟩⟩
        omega


end Papers.arxiv_2110_02555
