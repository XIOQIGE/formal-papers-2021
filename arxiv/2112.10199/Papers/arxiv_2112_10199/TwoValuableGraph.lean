module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.Defs
public import Papers.arxiv_2112_10199.BlossomDefs
public import Papers.arxiv_2112_10199.TwoValuablePreprocess
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Matching Graph and Weight Decomposition for 2-Valuable Instances (Section 4)

Constructs the repaired weighted matching graph `twoValuableGraph` on `n + m` vertices with
marginal log-gain weights for agents in `N'` and positive-utility guarded `C + η_i log(v_i(S))`
weights for agents in `N \ N'`, and proves the master matching-weight decomposition
`matchingWeight_eq_sum_agentMatchWeight`.

## Main definitions

* `Papers.arxiv_2112_10199.twoValuableGraph`: repaired weighted graph `H` on `n + m` vertices.
* `Papers.arxiv_2112_10199.agentMatchWeight`: per-agent contribution to `matchingWeight H mate`.

## Main results

* `Papers.arxiv_2112_10199.matchingWeight_eq_sum_agentMatchWeight`: exact decomposition of
  `matchingWeight H mate` as the sum over active agents `i ∈ ps.remN`.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Repaired weighted matching graph `H` and Lemmas 10–11 -/

/-- Agent vertex `i` in the `n + m`-vertex graph `H`. -/
@[expose] def agentV {n m : ℕ} (i : Fin n) : Fin (n + m) := Fin.castAdd m i

/-- Good vertex `n + j` in the `n + m`-vertex graph `H`. -/
@[expose] def goodV {n m : ℕ} (j : Fin m) : Fin (n + m) := Fin.natAdd n j

/-- Numerical value of an agent vertex. -/
@[simp] theorem agentV_val {n m : ℕ} (i : Fin n) : (agentV (m := m) i).val = i.val := rfl

/-- Numerical value of a good vertex. -/
@[simp] theorem goodV_val {n m : ℕ} (j : Fin m) : (goodV (n := n) j).val = n + j.val := rfl

/-- Agent vertices have index strictly below `n`. -/
theorem agentV_lt {n m : ℕ} (i : Fin n) : (agentV (m := m) i).val < n := i.isLt

/-- Good vertices have index at least `n`. -/
theorem not_goodV_lt {n m : ℕ} (j : Fin m) : ¬ ((goodV (n := n) j).val < n) := by
  simp only [goodV_val]; omega

/-- Agent vertices and good vertices are disjoint. -/
theorem agentV_ne_goodV {n m : ℕ} (i : Fin n) (j : Fin m) : agentV i ≠ goodV j := by
  intro h; have := congrArg Fin.val h; simp only [agentV_val, goodV_val] at this; omega

/-- `agentV` is injective. -/
theorem agentV_inj {n m : ℕ} {i₁ i₂ : Fin n} (h : agentV (m := m) i₁ = agentV i₂) : i₁ = i₂ :=
  Fin.ext (by simpa only [agentV_val] using congrArg Fin.val h)

/-- `goodV` is injective. -/
theorem goodV_inj {n m : ℕ} {j₁ j₂ : Fin m} (h : goodV (n := n) j₁ = goodV j₂) : j₁ = j₂ :=
  Fin.ext (by have := congrArg Fin.val h; simp only [goodV_val] at this; omega)

/-- Per-agent log-magnitude bound over all `≤ 4` subsets of `E i`. -/
@[expose] noncomputable def agentLogBound {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (i : Fin n) : ℝ :=
  I.η i * ∑ S ∈ (E i).powerset, |Real.log (I.val.val i S)|

/-- `agentLogBound` is always nonnegative. -/
theorem agentLogBound_nonneg {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (i : Fin n) : 0 ≤ agentLogBound I E i :=
  mul_nonneg (I.η_pos i).le (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Every `|η_i * log(v_i(S))|` is bounded by `agentLogBound I E i`. -/
theorem abs_eta_log_le_agentLogBound {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    (i : Fin n) (S : Finset (Fin m)) :
    |I.η i * Real.log (I.val.val i S)| ≤ agentLogBound I E i := by
  rw [abs_mul, abs_of_pos (I.η_pos i), hEval i S]
  apply mul_le_mul_of_nonneg_left _ (I.η_pos i).le
  exact Finset.single_le_sum (f := fun T => |Real.log (I.val.val i T)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_powerset.mpr Finset.inter_subset_right)

/-- Total log-magnitude bound `B = ∑ i, agentLogBound I E i`. -/
@[expose] noncomputable def totalLogBound {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) : ℝ :=
  ∑ i : Fin n, agentLogBound I E i

/-- Large constant `C = 1 + 2 * B`, guaranteeing strict positivity of every guarded `N \ N'` edge
and strict dominance of covering all agents in `N \ N'`. -/
@[expose] noncomputable def twoValuableConstC {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) : ℝ :=
  1 + 2 * totalLogBound I E

/-- `twoValuableConstC I E` strictly exceeds `2 * totalLogBound I E`. -/
theorem two_mul_totalLogBound_lt_constC {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) :
    2 * totalLogBound I E < twoValuableConstC I E := by
  unfold twoValuableConstC; linarith

/-- `twoValuableConstC I E` is strictly positive. -/
theorem twoValuableConstC_pos {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) : 0 < twoValuableConstC I E := by
  have hB : 0 ≤ totalLogBound I E :=
    Finset.sum_nonneg fun i _ => agentLogBound_nonneg I E i
  linarith [two_mul_totalLogBound_lt_constC I E]

/-- `C + η_i * log(v_i(S))` is strictly positive for every bundle `S`. -/
theorem constC_add_log_pos {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    (i : Fin n) (S : Finset (Fin m)) :
    0 < twoValuableConstC I E + I.η i * Real.log (I.val.val i S) := by
  have habs := abs_eta_log_le_agentLogBound hEval i S
  have hleB : agentLogBound I E i ≤ totalLogBound I E :=
    Finset.single_le_sum (f := agentLogBound I E)
      (fun k _ => agentLogBound_nonneg I E k) (Finset.mem_univ i)
  have hBnn : 0 ≤ totalLogBound I E :=
    Finset.sum_nonneg fun k _ => agentLogBound_nonneg I E k
  have hneg : -(totalLogBound I E) ≤ I.η i * Real.log (I.val.val i S) := by
    linarith [(abs_le.mp habs).1]
  unfold twoValuableConstC
  linarith

/-- Unique zero-utility active agent in `N \ N'` whose active essential set equals `{j₁, j₂}`,
if one exists. -/
@[expose] noncomputable def pairOwner {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (ps : PreState n m) (j₁ j₂ : Fin m) : Option (Fin n) :=
  (List.finRange n).find? fun i =>
    propBool2 (i ∈ ps.remN ∧ I.val.val i (ps.cur i) = 0 ∧
      E i ∩ ps.remM = {j₁, j₂} ∧ j₁ ≠ j₂)

/-- Characterization of `pairOwner = some i` on a reduced state. -/
theorem pairOwner_eq_some_iff {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} {ps : PreState n m} (hred : Reduced I E ps)
    {j₁ j₂ : Fin m} {i : Fin n} :
    pairOwner I E ps j₁ j₂ = some i ↔
      i ∈ ps.remN ∧ I.val.val i (ps.cur i) = 0 ∧ E i ∩ ps.remM = {j₁, j₂} ∧ j₁ ≠ j₂ := by
  constructor
  · intro h
    have hp := List.find?_some h
    exact propBool2_eq_true.mp hp
  · rintro ⟨hiN, hv0, hpair, hne⟩
    cases hfind : pairOwner I E ps j₁ j₂ with
    | none =>
      exfalso
      exact (propBool2_eq_true.not.mp (List.find?_eq_none.mp hfind i (List.mem_finRange i)))
        ⟨hiN, hv0, hpair, hne⟩
    | some i' =>
      have hp := List.find?_some hfind
      obtain ⟨hi'N, hv'0, hpair', _⟩ := propBool2_eq_true.mp hp
      have hEq : i' = i := hred.no_k22 i' hi'N i hiN hv'0 hv0 (hpair'.trans hpair.symm)
      rw [hEq]

/-- `pairOwner` is symmetric in `j₁` and `j₂`. -/
theorem pairOwner_symm {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} {ps : PreState n m} (hred : Reduced I E ps) (j₁ j₂ : Fin m) :
    pairOwner I E ps j₁ j₂ = pairOwner I E ps j₂ j₁ := by
  cases h : pairOwner I E ps j₁ j₂ with
  | some i =>
    obtain ⟨hiN, hv0, hpair, hne⟩ := (pairOwner_eq_some_iff hred).mp h
    exact ((pairOwner_eq_some_iff hred).mpr
      ⟨hiN, hv0, by rw [hpair, Finset.pair_comm], hne.symm⟩).symm
  | none =>
    cases h2 : pairOwner I E ps j₂ j₁ with
    | none => rfl
    | some i =>
      obtain ⟨hiN, hv0, hpair, hne⟩ := (pairOwner_eq_some_iff hred).mp h2
      have h1 := (pairOwner_eq_some_iff hred).mpr
        ⟨hiN, hv0, by rw [hpair, Finset.pair_comm], hne.symm⟩
      rw [h] at h1; cases h1

/-- Raw edge weight between an agent `i` and a good `j` in the repaired graph `H`:
* for `i ∈ N'` (`v_i(cur i) > 0`, `j ∈ E i ∩ remM`): marginal log-gain
  `η_i * log(v_i(cur i ∪ {j}) / v_i(cur i)) ≥ 0`;
* for `i ∈ N \ N'` (`v_i(cur i) = 0`, `j ∈ E i ∩ remM`):
  `C + η_i * log(v_i(cur i ∪ {j}))` if `v_i(cur i ∪ {j}) > 0`, else `0`. -/
@[expose] noncomputable def agEdgeWeight {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (ps : PreState n m) (i : Fin n) (j : Fin m) : ℝ :=
  if propBool2 (i ∈ ps.remN ∧ j ∈ E i ∩ ps.remM) then
    if propBool2 (0 < I.val.val i (ps.cur i)) then
      I.η i * Real.log (I.val.val i (insert j (ps.cur i)) / I.val.val i (ps.cur i))
    else if propBool2 (0 < I.val.val i (insert j (ps.cur i))) then
      twoValuableConstC I E + I.η i * Real.log (I.val.val i (insert j (ps.cur i)))
    else 0
  else 0

/-- Raw edge weight between two distinct goods `j₁, j₂` in the repaired graph `H`:
`C + η_i * log(v_i(cur i ∪ {j₁, j₂}))` if `pairOwner j₁ j₂ = some i` and the value is positive,
else `0`. -/
@[expose] noncomputable def ggEdgeWeight {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (ps : PreState n m) (j₁ j₂ : Fin m) : ℝ :=
  match pairOwner I E ps j₁ j₂ with
  | some i =>
    if propBool2 (0 < I.val.val i (insert j₁ (insert j₂ (ps.cur i)))) then
      twoValuableConstC I E + I.η i * Real.log (I.val.val i (insert j₁ (insert j₂ (ps.cur i))))
    else 0
  | none => 0

/-- Weight of an active `N'` agent–good edge `(i, j)` equals the marginal log-gain. -/
theorem agEdgeWeight_of_pos {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} {ps : PreState n m} {i : Fin n} {j : Fin m}
    (hi : i ∈ ps.remN) (hj : j ∈ E i ∩ ps.remM) (hpos : 0 < I.val.val i (ps.cur i)) :
    agEdgeWeight I E ps i j =
      I.η i * Real.log (I.val.val i (insert j (ps.cur i)) / I.val.val i (ps.cur i)) := by
  unfold agEdgeWeight
  rw [ite_eq_left (propBool2_eq_true.mpr ⟨hi, hj⟩), ite_eq_left (propBool2_eq_true.mpr hpos)]

/-- Weight of an active `N \ N'` agent–good edge `(i, j)` with positive bundle value. -/
theorem agEdgeWeight_of_zero_pos {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} {ps : PreState n m} {i : Fin n} {j : Fin m}
    (hi : i ∈ ps.remN) (hj : j ∈ E i ∩ ps.remM) (h0 : ¬ 0 < I.val.val i (ps.cur i))
    (hpos : 0 < I.val.val i (insert j (ps.cur i))) :
    agEdgeWeight I E ps i j =
      twoValuableConstC I E + I.η i * Real.log (I.val.val i (insert j (ps.cur i))) := by
  unfold agEdgeWeight
  rw [ite_eq_left (propBool2_eq_true.mpr ⟨hi, hj⟩),
    ite_eq_right (propBool2_eq_true.not.mpr h0), ite_eq_left (propBool2_eq_true.mpr hpos)]

/-- Weight of an active `N \ N'` agent–good edge `(i, j)` with zero bundle value is `0`. -/
theorem agEdgeWeight_of_zero_nonpos {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} {ps : PreState n m} {i : Fin n} {j : Fin m}
    (hi : i ∈ ps.remN) (hj : j ∈ E i ∩ ps.remM) (h0 : ¬ 0 < I.val.val i (ps.cur i))
    (hnp : ¬ 0 < I.val.val i (insert j (ps.cur i))) :
    agEdgeWeight I E ps i j = 0 := by
  unfold agEdgeWeight
  rw [ite_eq_left (propBool2_eq_true.mpr ⟨hi, hj⟩),
    ite_eq_right (propBool2_eq_true.not.mpr h0), ite_eq_right (propBool2_eq_true.not.mpr hnp)]

/-- Weight of a good–good edge `(j₁, j₂)` owned by `i` when the combined bundle has positive
utility. -/
theorem ggEdgeWeight_of_owner_pos {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} {ps : PreState n m} {j₁ j₂ : Fin m} {i : Fin n}
    (hown : pairOwner I E ps j₁ j₂ = some i)
    (hpos : 0 < I.val.val i (insert j₁ (insert j₂ (ps.cur i)))) :
    ggEdgeWeight I E ps j₁ j₂ =
      twoValuableConstC I E +
        I.η i * Real.log (I.val.val i (insert j₁ (insert j₂ (ps.cur i)))) := by
  unfold ggEdgeWeight
  rw [hown]; dsimp only
  rw [ite_eq_left (propBool2_eq_true.mpr hpos)]

/-- Weight of a good–good edge `(j₁, j₂)` owned by `i` when the combined bundle has zero utility. -/
theorem ggEdgeWeight_of_owner_nonpos {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} {ps : PreState n m} {j₁ j₂ : Fin m} {i : Fin n}
    (hown : pairOwner I E ps j₁ j₂ = some i)
    (hnp : ¬ 0 < I.val.val i (insert j₁ (insert j₂ (ps.cur i)))) :
    ggEdgeWeight I E ps j₁ j₂ = 0 := by
  unfold ggEdgeWeight
  rw [hown]; dsimp only
  rw [ite_eq_right (propBool2_eq_true.not.mpr hnp)]

private theorem agEdgeWeight_nonneg {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    (ps : PreState n m) (i : Fin n) (j : Fin m) : 0 ≤ agEdgeWeight I E ps i j := by
  unfold agEdgeWeight
  split_ifs with h1 h2 h3
  · have hvpos : 0 < I.val.val i (ps.cur i) := propBool2_eq_true.mp h2
    have hge1 : 1 ≤ I.val.val i (insert j (ps.cur i)) / I.val.val i (ps.cur i) :=
      (one_le_div hvpos).mpr (I.val.mono i (Finset.subset_insert j _))
    exact mul_nonneg (I.η_pos i).le (Real.log_nonneg hge1)
  · exact (constC_add_log_pos hEval i _).le
  · exact le_rfl
  · exact le_rfl

private theorem ggEdgeWeight_nonneg {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    (ps : PreState n m) (j₁ j₂ : Fin m) : 0 ≤ ggEdgeWeight I E ps j₁ j₂ := by
  unfold ggEdgeWeight
  cases pairOwner I E ps j₁ j₂ with
  | none => exact le_rfl
  | some i =>
    dsimp only
    split_ifs
    · exact (constC_add_log_pos hEval i _).le
    · exact le_rfl

/-- Repaired weighted matching graph `H` on `n + m` vertices (`main.tex:473`, repaired with
marginal log-gain weights for `N'` and positive-utility guards for `N \ N'`). -/
@[expose] noncomputable def twoValuableGraph {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    (ps : PreState n m) (hred : Reduced I E ps) : WeightedGraph (n + m) where
  w u v :=
    if hu : u.val < n then
      if hv : v.val < n then 0
      else agEdgeWeight I E ps ⟨u.val, hu⟩ ⟨v.val - n, by omega⟩
    else
      if hv : v.val < n then agEdgeWeight I E ps ⟨v.val, hv⟩ ⟨u.val - n, by omega⟩
      else ggEdgeWeight I E ps ⟨u.val - n, by omega⟩ ⟨v.val - n, by omega⟩
  w_diag u := by
    split_ifs with hu
    · rfl
    · unfold ggEdgeWeight
      have hnone : pairOwner I E ps ⟨u.val - n, by omega⟩ ⟨u.val - n, by omega⟩ = none := by
        cases h : pairOwner I E ps ⟨u.val - n, by omega⟩ ⟨u.val - n, by omega⟩ with
        | none => rfl
        | some i => exact absurd rfl ((pairOwner_eq_some_iff hred).mp h).2.2.2
      rw [hnone]
  w_symm u v := by
    split_ifs with hu hv
    · rfl
    · rfl
    · rfl
    · unfold ggEdgeWeight
      rw [pairOwner_symm hred]
      cases pairOwner I E ps ⟨v.val - n, by omega⟩ ⟨u.val - n, by omega⟩ with
      | none => rfl
      | some i =>
        dsimp only
        have hcomm : insert (⟨u.val - n, by omega⟩ : Fin m)
            (insert (⟨v.val - n, by omega⟩ : Fin m) (ps.cur i)) =
            insert (⟨v.val - n, by omega⟩ : Fin m)
              (insert (⟨u.val - n, by omega⟩ : Fin m) (ps.cur i)) := Finset.insert_comm _ _ _
        rw [hcomm]
  w_nonneg u v := by
    split_ifs
    · exact le_rfl
    · exact agEdgeWeight_nonneg hEval ps _ _
    · exact agEdgeWeight_nonneg hEval ps _ _
    · exact ggEdgeWeight_nonneg hEval ps _ _

private theorem twoValuableGraph_w_aa {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    {ps : PreState n m} (hred : Reduced I E ps) (i₁ i₂ : Fin n) :
    (twoValuableGraph I E hEval ps hred).w (agentV i₁) (agentV i₂) = 0 := by
  simp [twoValuableGraph, agentV, i₁.isLt, i₂.isLt]

private theorem twoValuableGraph_w_ag {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    {ps : PreState n m} (hred : Reduced I E ps) (i : Fin n) (j : Fin m) :
    (twoValuableGraph I E hEval ps hred).w (agentV i) (goodV j) = agEdgeWeight I E ps i j := by
  simp only [twoValuableGraph, agentV, goodV, Fin.val_castAdd, Fin.val_natAdd, i.isLt, ↓reduceDIte]
  have hge : ¬ (n + j.val < n) := by omega
  rw [dite_eq_right hge]
  congr 1; exact Fin.ext (Nat.add_sub_cancel_left n j.val)

private theorem twoValuableGraph_w_ga {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    {ps : PreState n m} (hred : Reduced I E ps) (j : Fin m) (i : Fin n) :
    (twoValuableGraph I E hEval ps hred).w (goodV j) (agentV i) = agEdgeWeight I E ps i j := by
  rw [(twoValuableGraph I E hEval ps hred).w_symm, twoValuableGraph_w_ag]

private theorem twoValuableGraph_w_gg {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    {ps : PreState n m} (hred : Reduced I E ps) (j₁ j₂ : Fin m) :
    (twoValuableGraph I E hEval ps hred).w (goodV j₁) (goodV j₂) =
      ggEdgeWeight I E ps j₁ j₂ := by
  simp only [twoValuableGraph, goodV, Fin.val_natAdd]
  have h1 : ¬ (n + j₁.val < n) := by omega
  have h2 : ¬ (n + j₂.val < n) := by omega
  rw [dite_eq_right h1, dite_eq_right h2]
  congr 1
  · exact Fin.ext (Nat.add_sub_cancel_left n j₁.val)
  · exact Fin.ext (Nat.add_sub_cancel_left n j₂.val)

/-- Per-agent weight contributed to `matchingWeight H mate` by an active agent `i ∈ ps.remN`. -/
@[expose] noncomputable def agentMatchWeight {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (mate : Fin (n + m) → Option (Fin (n + m))) (i : Fin n) : ℝ :=
  match activeGoods E ps i with
  | [j] =>
    if mate (agentV i) = some (goodV j) then agEdgeWeight I E ps i j else 0
  | [j₁, j₂] =>
    if mate (agentV i) = some (goodV j₁) then agEdgeWeight I E ps i j₁
    else if mate (agentV i) = some (goodV j₂) then agEdgeWeight I E ps i j₂
    else if mate (goodV j₁) = some (goodV j₂) then ggEdgeWeight I E ps j₁ j₂
    else 0
  | _ => 0

/-- Evaluation of `agentMatchWeight` when agent `i` has a single active good `[j]`. -/
theorem agentMatchWeight_singleton {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (mate : Fin (n + m) → Option (Fin (n + m))) {i : Fin n} {j : Fin m}
    (h : activeGoods E ps i = [j]) :
    agentMatchWeight I E ps mate i =
      if mate (agentV i) = some (goodV j) then agEdgeWeight I E ps i j else 0 := by
  unfold agentMatchWeight; rw [h]

/-- Evaluation of `agentMatchWeight` when agent `i` has two active goods `[j₁, j₂]`. -/
theorem agentMatchWeight_pair {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (mate : Fin (n + m) → Option (Fin (n + m))) {i : Fin n} {j₁ j₂ : Fin m}
    (h : activeGoods E ps i = [j₁, j₂]) :
    agentMatchWeight I E ps mate i =
      if mate (agentV i) = some (goodV j₁) then agEdgeWeight I E ps i j₁
      else if mate (agentV i) = some (goodV j₂) then agEdgeWeight I E ps i j₂
      else if mate (goodV j₁) = some (goodV j₂) then ggEdgeWeight I E ps j₁ j₂
      else 0 := by
  unfold agentMatchWeight; rw [h]

/-- **Master Decomposition Identity**: for EVERY valid matching `mate` on the repaired graph `H`,
`matchingWeight H mate` decomposes cleanly as the sum of `agentMatchWeight` over `i ∈ ps.remN`. -/
theorem matchingWeight_eq_sum_agentMatchWeight {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    {ps : PreState n m} (hred : Reduced I E ps)
    {mate : Fin (n + m) → Option (Fin (n + m))} (hm : IsMatching mate) :
    matchingWeight (twoValuableGraph I E hEval ps hred) mate =
      ∑ i ∈ ps.remN, agentMatchWeight I E ps mate i := by
  set H := twoValuableGraph I E hEval ps hred
  -- Helper: split a vertex `v : Fin (n + m)` into `agentV` or `goodV`.
  have hsplit_v : ∀ v : Fin (n + m), (∃ i : Fin n, v = agentV i) ∨ (∃ j : Fin m, v = goodV j) := by
    intro v
    by_cases hv : v.val < n
    · exact Or.inl ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨v.val - n, by omega⟩, Fin.ext (by simp [goodV]; omega)⟩
  -- Define per-(agent, good) half-contribution at vertex `goodV j`.
  set halfGood : Fin n → Fin m → ℝ := fun i j =>
    match mate (goodV j) with
    | none => 0
    | some v =>
      if v = agentV i then agEdgeWeight I E ps i j
      else if hv : v.val < n then 0
      else
        let j' : Fin m := ⟨v.val - n, by omega⟩
        if pairOwner I E ps j j' = some i then ggEdgeWeight I E ps j j' else 0
  -- At every `goodV j`, the vertex term equals `∑ i ∈ ps.remN, halfGood i j`.
  have hgood_sum : ∀ j : Fin m,
      (match mate (goodV j) with | none => (0 : ℝ) | some v => H.w (goodV j) v) =
        ∑ i ∈ ps.remN, halfGood i j := by
    intro j
    cases hmj : mate (goodV j) with
    | none =>
      simp [halfGood, hmj]
    | some v =>
      dsimp only
      rcases hsplit_v v with ⟨i₀, rfl⟩ | ⟨j', rfl⟩
      · rw [twoValuableGraph_w_ga]
        have hterm : ∀ i ∈ ps.remN,
            halfGood i j = if i = i₀ then agEdgeWeight I E ps i₀ j else 0 := by
          intro i _
          simp only [halfGood, hmj]
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [agentV, i₀.isLt, hi, Ne.symm hi]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        by_cases hi0 : i₀ ∈ ps.remN
        · rw [ite_eq_left hi0]
        · rw [ite_eq_right hi0]
          unfold agEdgeWeight
          rw [ite_eq_right (propBool2_eq_true.not.mpr fun h => hi0 h.1)]
      · rw [twoValuableGraph_w_gg]
        have hne_ag : ∀ i : Fin n, goodV j' ≠ agentV i := fun i hEq => by
          have := congrArg Fin.val hEq; simp [goodV, agentV] at this; omega
        have hge : ¬ ((goodV (n := n) j').val < n) := by simp [goodV]
        have hj'_eq : (⟨(goodV (n := n) j').val - n, by simp [goodV]⟩ : Fin m) = j' := by
          ext; simp [goodV]
        have hterm : ∀ i ∈ ps.remN,
            halfGood i j = if pairOwner I E ps j j' = some i then ggEdgeWeight I E ps j j'
              else 0 := by
          intro i _
          simp only [halfGood, hmj, ite_eq_right (hne_ag i), dite_eq_right hge, hj'_eq]
        rw [Finset.sum_congr rfl hterm]
        cases hown : pairOwner I E ps j j' with
        | none =>
          simp [ggEdgeWeight, hown]
        | some i₀ =>
          have hi0N : i₀ ∈ ps.remN := ((pairOwner_eq_some_iff hred).mp hown).1
          have h1 : ∀ i ∈ ps.remN,
              (if some i₀ = some i then ggEdgeWeight I E ps j j' else 0) =
              (if i = i₀ then ggEdgeWeight I E ps j j' else 0) := fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [hi, Ne.symm hi]
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left hi0N]
  -- At every `agentV i`, the vertex term is `0` when `i ∉ ps.remN`.
  have hagent_out : ∀ i : Fin n, i ∉ ps.remN →
      (match mate (agentV i) with | none => (0 : ℝ) | some v => H.w (agentV i) v) = 0 := by
    intro i hi
    cases hmi : mate (agentV i) with
    | none => rfl
    | some v =>
      dsimp only
      rcases hsplit_v v with ⟨i', rfl⟩ | ⟨j, rfl⟩
      · exact twoValuableGraph_w_aa hEval hred i i'
      · dsimp only [H]; rw [twoValuableGraph_w_ag]
        unfold agEdgeWeight
        rw [ite_eq_right (propBool2_eq_true.not.mpr fun h => hi h.1)]
  -- For every `i ∈ ps.remN`, `agentTerm i + ∑ j, halfGood i j = 2 * agentMatchWeight i`!
  have hper_agent : ∀ i ∈ ps.remN,
      (match mate (agentV i) with | none => (0 : ℝ) | some v => H.w (agentV i) v) +
        ∑ j : Fin m, halfGood i j = 2 * agentMatchWeight I E ps mate i := by
    intro i hiN
    -- Split `i ∈ N'` (`deg = 1`) vs `i ∈ N \ N'` (`deg = 2`).
    by_cases hvpos : 0 < I.val.val i (ps.cur i)
    · have hlen1 : (activeGoods E ps i).length = 1 := by
        rw [activeGoods_length]; exact hred.deg_pos_val i hiN hvpos
      obtain ⟨j₀, hj0_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hinter : E i ∩ ps.remM = {j₀} := by
        ext g; rw [← mem_activeGoods_iff, hj0_eq, List.mem_singleton, Finset.mem_singleton]
      -- `i ∈ N'` is never a `pairOwner` (since `v_i(cur i) > 0`).
      have hno_own : ∀ j j' : Fin m, pairOwner I E ps j j' ≠ some i := fun j j' h =>
        hvpos.ne' ((pairOwner_eq_some_iff hred).mp h).2.1
      have hagent_eq : (match mate (agentV i) with | none => (0 : ℝ) | some v => H.w (agentV i) v) =
          if mate (agentV i) = some (goodV j₀) then agEdgeWeight I E ps i j₀ else 0 := by
        cases hmi : mate (agentV i) with
        | none => simp
        | some v =>
          dsimp only
          rcases hsplit_v v with ⟨i', rfl⟩ | ⟨j, rfl⟩
          · have hne : agentV (m := m) i' ≠ goodV j₀ := fun hEq => by
              have := congrArg Fin.val hEq; simp [agentV, goodV] at this; omega
            dsimp only [H]; rw [twoValuableGraph_w_aa]; simp [hne]
          · dsimp only [H]; rw [twoValuableGraph_w_ag]
            by_cases hj : j = j₀
            · subst hj; simp
            · have hne : goodV (n := n) j ≠ goodV j₀ := fun hEq => hj (Fin.ext (by
                have := congrArg Fin.val hEq; simp [goodV] at this; omega))
              simp only [Option.some.injEq, hne, ↓reduceIte]
              unfold agEdgeWeight
              rw [ite_eq_right (propBool2_eq_true.not.mpr fun h => by
                rw [hinter, Finset.mem_singleton] at h; exact hj h.2)]
      have hgood_eq : ∑ j : Fin m, halfGood i j =
          if mate (agentV i) = some (goodV j₀) then agEdgeWeight I E ps i j₀ else 0 := by
        have hterm : ∀ j : Fin m, halfGood i j =
            if j = j₀ then (if mate (agentV i) = some (goodV j₀) then
              agEdgeWeight I E ps i j₀ else 0) else 0 := by
          intro j
          simp only [halfGood]
          cases hmj : mate (goodV j) with
          | none =>
            by_cases hj : j = j₀
            · subst hj; simp only [↓reduceIte]
              have hne : mate (agentV i) ≠ some (goodV j) := fun h => by
                have := (hm _ _ h).2; rw [hmj] at this; cases this
              rw [ite_eq_right hne]
            · simp [hj]
          | some v =>
            dsimp only
            by_cases hv : v = agentV i
            · subst hv; rw [ite_eq_left rfl]
              have hmi : mate (agentV i) = some (goodV j) := (hm _ _ hmj).2
              by_cases hj : j = j₀
              · subst hj; simp [hmi]
              · rw [ite_eq_right hj]
                unfold agEdgeWeight
                rw [ite_eq_right (propBool2_eq_true.not.mpr fun h => by
                  rw [hinter, Finset.mem_singleton] at h; exact hj h.2)]
            · rw [ite_eq_right hv]
              have hlhs0 : (if hv' : v.val < n then (0 : ℝ) else
                  if pairOwner I E ps j ⟨v.val - n, by omega⟩ = some i then
                    ggEdgeWeight I E ps j ⟨v.val - n, by omega⟩ else 0) = 0 := by
                split_ifs with hv' hown
                · rfl
                · exact absurd hown (hno_own _ _)
                · rfl
              rw [hlhs0]
              by_cases hj : j = j₀
              · subst hj; rw [ite_eq_left rfl]
                have hne : mate (agentV i) ≠ some (goodV j) := fun h =>
                  hv (Option.some.inj (hmj.symm.trans (hm _ _ h).2))
                rw [ite_eq_right hne]
              · rw [ite_eq_right hj]
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ j₀)]
      unfold agentMatchWeight; rw [hj0_eq]; dsimp only
      rw [hagent_eq, hgood_eq]; ring
    · -- `i ∈ N \ N'` (`v_i(cur i) = 0`, `|E i ∩ remM| = 2`).
      have hv0 : I.val.val i (ps.cur i) = 0 := le_antisymm (not_lt.mp hvpos) (I.val_nonneg i _)
      have hlen2 : (activeGoods E ps i).length = 2 := by
        rw [activeGoods_length]; exact hred.deg_zero_val i hiN hv0
      obtain ⟨j₁, j₂, hj_eq⟩ := List.length_eq_two.mp hlen2
      have hj_ne : j₁ ≠ j₂ := by
        have hnd := activeGoods_nodup E ps i
        rw [hj_eq, List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
      have hinter : E i ∩ ps.remM = {j₁, j₂} := by
        ext g; rw [← mem_activeGoods_iff, hj_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
          Finset.mem_singleton]
      have hown12 : pairOwner I E ps j₁ j₂ = some i :=
        (pairOwner_eq_some_iff hred).mpr ⟨hiN, hv0, hinter, hj_ne⟩
      have hown21 : pairOwner I E ps j₂ j₁ = some i := by
        rw [pairOwner_symm hred]; exact hown12
      have hown_iff : ∀ a b : Fin m, pairOwner I E ps a b = some i ↔
          (a = j₁ ∧ b = j₂) ∨ (a = j₂ ∧ b = j₁) := by
        intro a b
        rw [pairOwner_eq_some_iff hred]
        constructor
        · rintro ⟨_, _, hpair, hab⟩
          rw [hinter] at hpair
          have ha : a ∈ ({j₁, j₂} : Finset (Fin m)) := hpair ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ ({j₁, j₂} : Finset (Fin m)) :=
            hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hiN, hv0, hinter, hj_ne⟩
          · exact ⟨hiN, hv0, by rw [hinter, Finset.pair_comm], hj_ne.symm⟩
      -- Every `j ∉ {j₁, j₂}` has `halfGood i j = 0`!
      have hgood_out : ∀ j : Fin m, j ≠ j₁ → j ≠ j₂ → halfGood i j = 0 := by
        intro j h1 h2
        simp only [halfGood]
        cases hmj : mate (goodV j) with
        | none => rfl
        | some v =>
          dsimp only
          split_ifs with hv hv' hown
          · unfold agEdgeWeight
            rw [ite_eq_right (propBool2_eq_true.not.mpr fun h => by
              rw [hinter, Finset.mem_insert, Finset.mem_singleton] at h
              rcases h.2 with rfl | rfl <;> contradiction)]
          · rfl
          · rcases (hown_iff _ _).mp hown with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
          · rfl
      have hsum_j : ∑ j : Fin m, halfGood i j = halfGood i j₁ + halfGood i j₂ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₂⟩)]
        have hzero : ∑ j ∈ (Finset.univ.erase j₁).erase j₂, halfGood i j = 0 :=
          Finset.sum_eq_zero fun j hj =>
            hgood_out j (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
              (Finset.mem_erase.mp hj).1
        rw [hzero, add_zero]
      have hgg_symm : ggEdgeWeight I E ps j₂ j₁ = ggEdgeWeight I E ps j₁ j₂ := by
        rw [← twoValuableGraph_w_gg hEval hred, H.w_symm, twoValuableGraph_w_gg]
      have hne_g12 : goodV (n := n) j₁ ≠ goodV j₂ := fun hEq =>
        hj_ne (Fin.ext (by have := congrArg Fin.val hEq; simp [goodV] at this; omega))
      have hge_g1 : ¬ ((goodV (n := n) j₁).val < n) := by simp [goodV]
      have hge_g2 : ¬ ((goodV (n := n) j₂).val < n) := by simp [goodV]
      have hne_g1a : goodV (n := n) j₁ ≠ agentV i := fun hEq => by
        have := congrArg Fin.val hEq; simp [goodV, agentV] at this; omega
      have hne_g2a : goodV (n := n) j₂ ≠ agentV i := fun hEq => by
        have := congrArg Fin.val hEq; simp [goodV, agentV] at this; omega
      have hv_sub1 : (⟨(goodV (n := n) j₁).val - n, by simp [goodV]⟩ : Fin m) = j₁ := by
        ext; simp [goodV]
      have hv_sub2 : (⟨(goodV (n := n) j₂).val - n, by simp [goodV]⟩ : Fin m) = j₂ := by
        ext; simp [goodV]
      unfold agentMatchWeight; rw [hj_eq]; dsimp only; rw [hsum_j]
      -- Case-split on the 4 mutually exclusive possibilities for `i`'s triangle!
      by_cases hc1 : mate (agentV i) = some (goodV j₁)
      · have hmg1 : mate (goodV j₁) = some (agentV i) := (hm _ _ hc1).2
        have hne_c2 : mate (agentV i) ≠ some (goodV j₂) := fun h =>
          hne_g12 (Option.some.inj (hc1.symm.trans h))
        have hhg1 : halfGood i j₁ = agEdgeWeight I E ps i j₁ := by
          simp [halfGood, hmg1]
        have hhg2 : halfGood i j₂ = 0 := by
          simp only [halfGood]
          cases hmg2 : mate (goodV j₂) with
          | none => rfl
          | some v =>
            dsimp only
            have hv_ne_a : v ≠ agentV i := fun hEq => by
              subst hEq; exact hne_c2 (hm _ _ hmg2).2
            rw [ite_eq_right hv_ne_a]
            split_ifs with hv' hown
            · rfl
            · rcases (hown_iff _ _).mp hown with ⟨hEq, _⟩ | ⟨_, hEq⟩
              · exact absurd hEq.symm hj_ne
              · have hv_eq : v = goodV j₁ := Fin.ext (by
                  have := congrArg Fin.val hEq; simp only at this; simp [goodV]; omega)
                rw [hv_eq] at hmg2
                have := (hm _ _ hmg2).2; rw [hmg1] at this
                exact absurd (Option.some.inj this) hne_g2a.symm
            · rfl
        rw [hc1]; dsimp only [H]; rw [twoValuableGraph_w_ag, hhg1, hhg2, ite_eq_left rfl]; ring
      · by_cases hc2 : mate (agentV i) = some (goodV j₂)
        · have hmg2 : mate (goodV j₂) = some (agentV i) := (hm _ _ hc2).2
          have hhg2 : halfGood i j₂ = agEdgeWeight I E ps i j₂ := by
            simp [halfGood, hmg2]
          have hhg1 : halfGood i j₁ = 0 := by
            simp only [halfGood]
            cases hmg1 : mate (goodV j₁) with
            | none => rfl
            | some v =>
              dsimp only
              have hv_ne_a : v ≠ agentV i := fun hEq => by
                subst hEq; exact hc1 (hm _ _ hmg1).2
              rw [ite_eq_right hv_ne_a]
              split_ifs with hv' hown
              · rfl
              · rcases (hown_iff _ _).mp hown with ⟨_, hEq⟩ | ⟨hEq, _⟩
                · have hv_eq : v = goodV j₂ := Fin.ext (by
                    have := congrArg Fin.val hEq; simp only at this; simp [goodV]; omega)
                  rw [hv_eq] at hmg1
                  have := (hm _ _ hmg1).2; rw [hmg2] at this
                  exact absurd (Option.some.inj this) hne_g1a.symm
                · exact absurd hEq hj_ne
              · rfl
          rw [ite_eq_right hc1, hc2]; dsimp only [H]
          rw [twoValuableGraph_w_ag, hhg1, hhg2, ite_eq_left rfl]; ring
        · -- `mate (agentV i)` is neither `goodV j₁` nor `goodV j₂`, so `agentTerm i = 0`.
          have hag0 : (match mate (agentV i) with | none => (0 : ℝ) | some v => H.w (agentV i) v) =
              0 := by
            cases hmi : mate (agentV i) with
            | none => rfl
            | some v =>
              dsimp only
              rcases hsplit_v v with ⟨i', rfl⟩ | ⟨j, rfl⟩
              · exact twoValuableGraph_w_aa hEval hred i i'
              · dsimp only [H]; rw [twoValuableGraph_w_ag]
                unfold agEdgeWeight
                rw [ite_eq_right (propBool2_eq_true.not.mpr fun h => by
                  rw [hinter, Finset.mem_insert, Finset.mem_singleton] at h
                  rcases h.2 with rfl | rfl
                  · exact hc1 hmi
                  · exact hc2 hmi)]
          rw [hag0, zero_add, ite_eq_right hc1, ite_eq_right hc2]
          by_cases hc3 : mate (goodV j₁) = some (goodV j₂)
          · have hmg2 : mate (goodV j₂) = some (goodV j₁) := (hm _ _ hc3).2
            have hhg1 : halfGood i j₁ = ggEdgeWeight I E ps j₁ j₂ := by
              simp only [halfGood, hc3, ite_eq_right hne_g2a, dite_eq_right hge_g2, hv_sub2, hown12,
                ↓reduceIte]
            have hhg2 : halfGood i j₂ = ggEdgeWeight I E ps j₂ j₁ := by
              simp only [halfGood, hmg2, ite_eq_right hne_g1a, dite_eq_right hge_g1, hv_sub1,
                hown21, ↓reduceIte]
            rw [hhg1, hhg2, hgg_symm, ite_eq_left hc3]; ring
          · have hhg1 : halfGood i j₁ = 0 := by
              simp only [halfGood]
              cases hmg1 : mate (goodV j₁) with
              | none => rfl
              | some v =>
                dsimp only
                have hv_ne_a : v ≠ agentV i := fun hEq => by
                  subst hEq; exact hc1 (hm _ _ hmg1).2
                rw [ite_eq_right hv_ne_a]
                split_ifs with hv' hown
                · rfl
                · rcases (hown_iff _ _).mp hown with ⟨_, hEq⟩ | ⟨hEq, _⟩
                  · have hv_eq : v = goodV j₂ := Fin.ext (by
                      have := congrArg Fin.val hEq; simp only at this; simp [goodV]; omega)
                    exact absurd (hv_eq ▸ hmg1) hc3
                  · exact absurd hEq hj_ne
                · rfl
            have hhg2 : halfGood i j₂ = 0 := by
              simp only [halfGood]
              cases hmg2 : mate (goodV j₂) with
              | none => rfl
              | some v =>
                dsimp only
                have hv_ne_a : v ≠ agentV i := fun hEq => by
                  subst hEq; exact hc2 (hm _ _ hmg2).2
                rw [ite_eq_right hv_ne_a]
                split_ifs with hv' hown
                · rfl
                · rcases (hown_iff _ _).mp hown with ⟨hEq, _⟩ | ⟨_, hEq⟩
                  · exact absurd hEq.symm hj_ne
                  · have hv_eq : v = goodV j₁ := Fin.ext (by
                      have := congrArg Fin.val hEq; simp only at this; simp [goodV]; omega)
                    exact absurd (hm _ _ (hv_eq ▸ hmg2)).2 hc3
                · rfl
            rw [hhg1, hhg2, ite_eq_right hc3]; ring
  -- Combine agent sum + good sum and divide by `2`.
  have hmw := two_mul_matchingWeight H mate
  rw [Fin.sum_univ_add] at hmw
  have hsum_a : ∑ i : Fin n,
      (match mate (agentV i) with | none => (0 : ℝ) | some v => H.w (agentV i) v) =
      ∑ i ∈ ps.remN,
        (match mate (agentV i) with | none => (0 : ℝ) | some v => H.w (agentV i) v) := by
    rw [← Finset.sum_subset (Finset.subset_univ ps.remN)
      (fun i _ hi => hagent_out i hi)]
  have hsum_g : ∑ j : Fin m,
      (match mate (goodV j) with | none => (0 : ℝ) | some v => H.w (goodV j) v) =
      ∑ i ∈ ps.remN, ∑ j : Fin m, halfGood i j := by
    rw [Finset.sum_congr rfl fun j _ => hgood_sum j, Finset.sum_comm]
  have hconv_a : (∑ x : Fin n,
      match mate (Fin.castAdd m x) with | none => (0 : ℝ) | some v => H.w (Fin.castAdd m x) v) =
      ∑ i : Fin n,
        (match mate (agentV i) with | none => (0 : ℝ) | some v => H.w (agentV i) v) :=
    Finset.sum_congr rfl fun i _ => by
      have hEq : Fin.castAdd m i = agentV i := Fin.ext (by simp [agentV])
      rw [hEq]
  have hconv_g : (∑ x : Fin m,
      match mate (Fin.natAdd n x) with | none => (0 : ℝ) | some v => H.w (Fin.natAdd n x) v) =
      ∑ j : Fin m,
        (match mate (goodV j) with | none => (0 : ℝ) | some v => H.w (goodV j) v) :=
    Finset.sum_congr rfl fun j _ => by
      have hEq : Fin.natAdd n j = goodV j := Fin.ext (by simp [goodV])
      rw [hEq]
  have hmatch_eq :
      (∑ x : Fin n, match mate (Fin.castAdd m x) with
          | none => (0 : ℝ) | some v => H.w (Fin.castAdd m x) v) +
        (∑ x : Fin m, match mate (Fin.natAdd n x) with
          | none => (0 : ℝ) | some v => H.w (Fin.natAdd n x) v) =
      2 * matchingWeight H mate := by
    rw [hmw]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by cases mate (Fin.castAdd m i) <;> rfl
    · exact Finset.sum_congr rfl fun j _ => by cases mate (Fin.natAdd n j) <;> rfl
  have hgoal_conv : (1 / 2 : ℝ) *
      ((∑ x : Fin n, match mate (Fin.castAdd m x) with
          | none => (0 : ℝ) | some v => H.w (Fin.castAdd m x) v) +
        ∑ x : Fin m, match mate (Fin.natAdd n x) with
          | none => (0 : ℝ) | some v => H.w (Fin.natAdd n x) v) =
      ∑ i ∈ ps.remN, agentMatchWeight I E ps mate i := by
    rw [hconv_a, hconv_g, hsum_a, hsum_g, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun i hi => hper_agent i hi, ← Finset.mul_sum]
    ring
  linarith


end Papers.arxiv_2112_10199
