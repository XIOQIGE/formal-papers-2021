module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Lawrence Ong, Parastoo
   Sadeghi, Neda Aboutorab, Arman Sharififar, "On Converse Results for Secure Index Coding",
   arXiv:2105.07211 (v1), https://arxiv.org/abs/2105.07211. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07211.AcyclicBounds

/-!
# Secure MAIS (S-MAIS) Converse Bound (`arXiv:2105.07211v1`)

Extension of the iterative secure maximum acyclic induced subgraph (S-MAIS) capacity upper bound
to the multiple-groupcast setting, convergence and least-fixed-point properties of the relaxation
operator across `gSubsets`, and simple-chain decomposition under feasibility (`main_results.tex`,
Section II-B, Proposition 2) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `smaisInit`, `smaisStep`, `smaisVal`, `smaisMax`, `cSMAIS`.
- `g_ge_mul_smaisInit`, `g_ge_mul_smaisStep`, `g_ge_mul_smaisVal`, `hMAIS_univ_le_smaisMax`,
  `cSMAIS_le_cMAIS_of_hasLegitReceiver`, `rate_le_cSMAIS`, `symmetricCapacity_le_cSMAIS`.
- `SMAISNode`, `IsSMAISChainSteps`, `IsValidSMAISChain`, `smaisChainWeight`, `SMAISChain`,
  `le_smaisVal_of_nodup_chain`, `exists_nodup_smaisChain_of_isFeasible`.
- `smaisStep_eq_self_of_isFeasible`, `smaisIter_eq_smaisVal_of_isFeasible`,
  `smaisVal_le_of_fixedPoint`, `smaisVal_eq_remainder_or_chain`.

## Source correspondence

- `arXiv:2105.07211v1`, `main_results.tex`, Section II-B:
  - Proposition 2 (`\label{prop:smais}`, Steps `\label{step:secure:mais:1}`–
    `\label{step:secure:mais:3}`): `smaisInit`, `smaisStep`, `smaisVal`, `smaisMax`, `cSMAIS`,
    `rate_le_cSMAIS`, `symmetricCapacity_le_cSMAIS`, `smaisStep_eq_self_of_isFeasible`,
    `smaisIter_eq_smaisVal_of_isFeasible`, `smaisVal_le_of_fixedPoint`,
    `exists_nodup_smaisChain_of_isFeasible`, `smaisVal_eq_remainder_or_chain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07211

open scoped BigOperators

section SMAISBound

variable {n m : ℕ}

/-- Initial S-MAIS value `ρ_k = max_{S ∈ N_k} h_MAIS(∅, S)` on a `g`-subset `N`. -/
noncomputable def smaisInit (P : SecureIndexCodingProblem n m)
    (N : Finset (Finset (Fin n))) : ℕ :=
  N.sup (hMAIS P ∅)

/-- Definitional unfolding of `smaisInit`. -/
lemma smaisInit_def (P : SecureIndexCodingProblem n m) :
    smaisInit P = fun N ↦ N.sup (hMAIS P ∅) := by rfl

/-- Pointwise evaluation of `smaisInit`. -/
@[simp] lemma smaisInit_apply (P : SecureIndexCodingProblem n m)
    (N : Finset (Finset (Fin n))) : smaisInit P N = N.sup (hMAIS P ∅) := by rfl

/-- One synchronous Bellman-Ford relaxation step of the S-MAIS DP across `gSubsets P`. -/
noncomputable def smaisStep (P : SecureIndexCodingProblem n m)
    (f : Finset (Finset (Fin n)) → ℕ) (N : Finset (Finset (Fin n))) : ℕ :=
  max (f N) ((gSubsets P).sup fun N' ↦
    if N' = N then 0
    else ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦ hMAIS P p.2 p.1 + f N')

/-- Definitional unfolding of `smaisStep`. -/
lemma smaisStep_def (P : SecureIndexCodingProblem n m)
    (f : Finset (Finset (Fin n)) → ℕ) :
    smaisStep P f = fun N ↦
      max (f N) ((gSubsets P).sup fun N' ↦
        if N' = N then 0
        else ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦ hMAIS P p.2 p.1 + f N') := by
  rfl

/-- Pointwise evaluation of `smaisStep`. -/
lemma smaisStep_apply (P : SecureIndexCodingProblem n m)
    (f : Finset (Finset (Fin n)) → ℕ) (N : Finset (Finset (Fin n))) :
    smaisStep P f N =
      max (f N) ((gSubsets P).sup fun N' ↦
        if N' = N then 0
        else ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦ hMAIS P p.2 p.1 + f N') := by
  rfl

/-- Converged S-MAIS values `(smaisStep P)^[(gSubsets P).card] (smaisInit P)`. -/
noncomputable def smaisVal (P : SecureIndexCodingProblem n m) :
    Finset (Finset (Fin n)) → ℕ :=
  (smaisStep P)^[(gSubsets P).card] (smaisInit P)

/-- Definitional unfolding of `smaisVal`. -/
lemma smaisVal_def (P : SecureIndexCodingProblem n m) :
    smaisVal P = (smaisStep P)^[(gSubsets P).card] (smaisInit P) := by rfl

/-- Pointwise evaluation of `smaisVal`. -/
@[simp] lemma smaisVal_apply (P : SecureIndexCodingProblem n m)
    (N : Finset (Finset (Fin n))) :
    smaisVal P N = (smaisStep P)^[(gSubsets P).card] (smaisInit P) N := by rfl

/-- Maximum S-MAIS denominator over the remainder component and all `g`-subsets. -/
noncomputable def smaisMax (P : SecureIndexCodingProblem n m) : ℕ :=
  max ((gPartitionRemainder P).sup (hMAIS P ∅)) ((gSubsets P).sup (smaisVal P))

/-- Definitional unfolding of `smaisMax`. -/
lemma smaisMax_def (P : SecureIndexCodingProblem n m) :
    smaisMax P =
      max ((gPartitionRemainder P).sup (hMAIS P ∅)) ((gSubsets P).sup (smaisVal P)) := by rfl

/-- S-MAIS capacity upper bound `C_S-MAIS = 1 / smaisMax P`. -/
noncomputable def cSMAIS (P : SecureIndexCodingProblem n m) : ℝ :=
  (1 : ℝ) / (smaisMax P : ℝ)

/-- Definitional unfolding of `cSMAIS`. -/
lemma cSMAIS_def (P : SecureIndexCodingProblem n m) :
    cSMAIS P = (1 : ℝ) / (smaisMax P : ℝ) := by rfl

private lemma nat_sup_mul_le {α : Type*} (s : Finset α) (v : α → ℕ) {R B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a ∈ s, R * (v a : ℝ) ≤ B) : R * ((s.sup v : ℕ) : ℝ) ≤ B := by
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup s hs v
    rw [hsup]; exact h a ha
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [hB]

private lemma smaisStep_le_self (P : SecureIndexCodingProblem n m)
    (f : Finset (Finset (Fin n)) → ℕ) (N : Finset (Finset (Fin n))) :
    f N ≤ smaisStep P f N := by
  rw [smaisStep_apply]; exact le_max_left _ _

private lemma smaisStep_congr_on_gSubsets {P : SecureIndexCodingProblem n m}
    {f₁ f₂ : Finset (Finset (Fin n)) → ℕ} (h : ∀ M ∈ gSubsets P, f₁ M = f₂ M)
    {N : Finset (Finset (Fin n))} (hN : N ∈ gSubsets P) :
    smaisStep P f₁ N = smaisStep P f₂ N := by
  rw [smaisStep_apply, smaisStep_apply, h N hN]
  refine congrArg (max (f₂ N)) (Finset.sup_congr rfl fun M hM ↦ ?_)
  split_ifs with hEq
  · rfl
  · exact Finset.sup_congr rfl fun p _ ↦ congrArg (hMAIS P p.2 p.1 + ·) (h M hM)

private lemma smaisStep_mono_on_gSubsets {P : SecureIndexCodingProblem n m}
    {f₁ f₂ : Finset (Finset (Fin n)) → ℕ} (hle : ∀ M ∈ gSubsets P, f₁ M ≤ f₂ M)
    {N : Finset (Finset (Fin n))} (hN : N ∈ gSubsets P) :
    smaisStep P f₁ N ≤ smaisStep P f₂ N := by
  rw [smaisStep_apply, smaisStep_apply]
  refine max_le_max (hle N hN) (Finset.sup_mono_fun fun M hM ↦ ?_)
  split_ifs with hEq
  · exact le_rfl
  · exact Finset.sup_mono_fun fun p _ ↦ Nat.add_le_add_left (hle M hM) _

private lemma smaisInit_le_iter (P : SecureIndexCodingProblem n m) :
    ∀ (t : ℕ) (N : Finset (Finset (Fin n))),
      smaisInit P N ≤ (smaisStep P)^[t] (smaisInit P) N
  | 0, _ => le_rfl
  | t + 1, N => by
      rw [Function.iterate_succ_apply']
      exact (smaisInit_le_iter P t N).trans (smaisStep_le_self P _ N)

private lemma le_smaisStep_of_mem {P : SecureIndexCodingProblem n m}
    (f : Finset (Finset (Fin n)) → ℕ) {N N' : Finset (Finset (Fin n))}
    (hN' : N' ∈ gSubsets P) (hne : N' ≠ N) {S S' : Finset (Fin n)}
    (hS : S ∈ N) (hS' : S' ∈ N') (hsub : S' ⊆ S) :
    hMAIS P S' S + f N' ≤ smaisStep P f N := by
  rw [smaisStep_apply]
  have h1 : hMAIS P S' S + f N' ≤
      ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦ hMAIS P p.2 p.1 + f N' := by
    let g : Finset (Fin n) × Finset (Fin n) → ℕ := fun p ↦ hMAIS P p.2 p.1 + f N'
    change g (S, S') ≤ ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup g
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS, hS'⟩, hsub⟩)
  have h2 :
      ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup (fun p ↦ hMAIS P p.2 p.1 + f N') ≤
      (gSubsets P).sup fun M ↦ if M = N then 0 else
        ((N ×ˢ M).filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦ hMAIS P p.2 p.1 + f M := by
    let G : Finset (Finset (Fin n)) → ℕ := fun M ↦ if M = N then 0 else
      ((N ×ˢ M).filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦ hMAIS P p.2 p.1 + f M
    have hle : G N' ≤ (gSubsets P).sup G := Finset.le_sup hN'
    dsimp [G] at hle
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hle
  exact (h1.trans h2).trans (le_max_right _ _)

/-- S-PM lower bound at initialization: `R * smaisInit P N ≤ g S` for `S ∈ N ∈ gSubsets P`. -/
lemma g_ge_mul_smaisInit {P : SecureIndexCodingProblem n m} {R : ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P (fun _ ↦ R) g) {N : Finset (Finset (Fin n))} (hN : N ∈ gSubsets P)
    {S : Finset (Fin n)} (hS : S ∈ N) : R * (smaisInit P N : ℝ) ≤ g S := by
  rw [smaisInit_apply]
  refine nat_sup_mul_le N (hMAIS P ∅) (hg.nonneg S) fun S' hS' ↦ ?_
  have hineq := g_ge_add_mul_hMAIS hg (Finset.empty_subset S')
  rw [hg.map_empty, zero_add, g_eq_on_gSubsets hg hN hS' hS] at hineq
  exact hineq

/-- Preservation of the S-PM bound under one `smaisStep` relaxation. -/
lemma g_ge_mul_smaisStep {P : SecureIndexCodingProblem n m} {R : ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P (fun _ ↦ R) g) {f : Finset (Finset (Fin n)) → ℕ}
    (hf : ∀ N ∈ gSubsets P, ∀ S ∈ N, R * (f N : ℝ) ≤ g S)
    {N : Finset (Finset (Fin n))} (hN : N ∈ gSubsets P) {S : Finset (Fin n)} (hS : S ∈ N) :
    R * (smaisStep P f N : ℝ) ≤ g S := by
  rw [smaisStep_apply]
  let fsup : ℕ := (gSubsets P).sup fun N' ↦
    if N' = N then 0
    else ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦ hMAIS P p.2 p.1 + f N'
  change R * ((max (f N) fsup : ℕ) : ℝ) ≤ g S
  rcases max_choice (f N) fsup with hmax | hmax <;> rw [hmax]
  · exact hf N hN S hS
  · refine nat_sup_mul_le (gSubsets P) _ (hg.nonneg S) fun N' hN' ↦ ?_
    split_ifs with hEq
    · simp [hg.nonneg S]
    · refine nat_sup_mul_le _ _ (hg.nonneg S) fun p hp ↦ ?_
      obtain ⟨hp_mem, hsub⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_mem
      have h1 := g_ge_add_mul_hMAIS hg hsub
      have h2 := hf N' hN' p.2 hp2
      have hgS : g p.1 = g S := g_eq_on_gSubsets hg hN hp1 hS
      push_cast; linarith

private lemma g_ge_mul_smaisIter {P : SecureIndexCodingProblem n m} {R : ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P (fun _ ↦ R) g) :
    ∀ (t : ℕ) {N : Finset (Finset (Fin n))}, N ∈ gSubsets P → ∀ S ∈ N,
      R * ((smaisStep P)^[t] (smaisInit P) N : ℝ) ≤ g S
  | 0, _, hN, S, hS => g_ge_mul_smaisInit hg hN hS
  | t + 1, _, hN, S, hS => by
      rw [Function.iterate_succ_apply']
      exact g_ge_mul_smaisStep hg (fun _ hN' S' hS' ↦ g_ge_mul_smaisIter hg t hN' S' hS')
        hN hS

/-- S-PM lower bound at convergence: `R * smaisVal P N ≤ g S` for `S ∈ N ∈ gSubsets P`. -/
theorem g_ge_mul_smaisVal {P : SecureIndexCodingProblem n m} {R : ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P (fun _ ↦ R) g) {N : Finset (Finset (Fin n))} (hN : N ∈ gSubsets P)
    {S : Finset (Fin n)} (hS : S ∈ N) : R * (smaisVal P N : ℝ) ≤ g S :=
  g_ge_mul_smaisIter hg (gSubsets P).card hN S hS

/-- The non-secure MAIS denominator is bounded by `smaisMax P`. -/
theorem hMAIS_univ_le_smaisMax (P : SecureIndexCodingProblem n m) :
    hMAIS P ∅ Finset.univ ≤ smaisMax P := by
  have huniv : (Finset.univ : Finset (Fin n)) ∈ gCovered P ∪ gPartitionRemainder P := by
    rw [gCovered_union_gPartitionRemainder]; exact Finset.mem_univ _
  rw [smaisMax_def]
  rcases Finset.mem_union.mp huniv with hcov | hrem
  · rw [← biUnion_gSubsets] at hcov
    obtain ⟨N, hN, hmem⟩ := Finset.mem_biUnion.mp hcov
    have h1 : hMAIS P ∅ Finset.univ ≤ smaisInit P N := Finset.le_sup hmem
    have h2 : smaisInit P N ≤ smaisVal P N := smaisInit_le_iter P (gSubsets P).card N
    have h3 : smaisVal P N ≤ (gSubsets P).sup (smaisVal P) := Finset.le_sup hN
    exact (h1.trans (h2.trans h3)).trans (le_max_right _ _)
  · exact (Finset.le_sup hrem).trans (le_max_left _ _)

/-- If `P` has a legitimate receiver, `1 ≤ smaisMax P`. -/
lemma one_le_smaisMax_of_hasLegitReceiver {P : SecureIndexCodingProblem n m}
    (hleg : P.HasLegitReceiver) : 1 ≤ smaisMax P :=
  (one_le_hMAIS_of_hasLegitReceiver hleg).trans (hMAIS_univ_le_smaisMax P)

/-- S-MAIS bound is never looser than MAIS: `cSMAIS P ≤ cMAIS P`. -/
theorem cSMAIS_le_cMAIS_of_hasLegitReceiver {P : SecureIndexCodingProblem n m}
    (hleg : P.HasLegitReceiver) : cSMAIS P ≤ cMAIS P := by
  rw [cSMAIS_def, cMAIS_def]
  have hpos : (0 : ℝ) < (hMAIS P ∅ Finset.univ : ℝ) :=
    Nat.cast_pos.mpr (one_le_hMAIS_of_hasLegitReceiver hleg)
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hMAIS_univ_le_smaisMax P)

/-- If `P` has a legitimate receiver, `cSMAIS P ≤ 1`. -/
lemma cSMAIS_le_one_of_hasLegitReceiver {P : SecureIndexCodingProblem n m}
    (hleg : P.HasLegitReceiver) : cSMAIS P ≤ 1 :=
  (cSMAIS_le_cMAIS_of_hasLegitReceiver hleg).trans (cMAIS_le_one_of_hasLegitReceiver hleg)

/-- Any securely achievable symmetric rate is upper bounded by `cSMAIS P`. -/
theorem rate_le_cSMAIS {P : SecureIndexCodingProblem n m} (hleg : P.HasLegitReceiver) {R : ℝ}
    (hR : IsSymmAchievable P R) : R ≤ cSMAIS P := by
  obtain ⟨g, hg⟩ := exists_isSPMFunction_of_isAchievableRateTuple ((isSymmAchievable_iff P R).mp hR)
  have hpos : (0 : ℝ) < (smaisMax P : ℝ) :=
    Nat.cast_pos.mpr (one_le_smaisMax_of_hasLegitReceiver hleg)
  rw [cSMAIS_def, le_div_iff₀ hpos, smaisMax_def]
  rcases max_choice ((gPartitionRemainder P).sup (hMAIS P ∅))
      ((gSubsets P).sup (smaisVal P)) with hmax | hmax <;> rw [hmax]
  · refine nat_sup_mul_le (gPartitionRemainder P) (hMAIS P ∅) zero_le_one fun S _ ↦ ?_
    have hineq := g_ge_add_mul_hMAIS hg (Finset.empty_subset S)
    rw [hg.map_empty, zero_add] at hineq
    exact hineq.trans (hg.le_one S)
  · refine nat_sup_mul_le (gSubsets P) (smaisVal P) zero_le_one fun N hN ↦ ?_
    obtain ⟨S, hS⟩ := gSubsets_elem_nonempty P N hN
    exact (g_ge_mul_smaisVal hg hN hS).trans (hg.le_one S)

/-- Symmetric secure capacity is upper bounded by `cSMAIS P`. -/
theorem symmetricCapacity_le_cSMAIS {P : SecureIndexCodingProblem n m}
    (hleg : P.HasLegitReceiver) : symmetricCapacity P ≤ cSMAIS P := by
  rw [symmetricCapacity_def]
  exact csSup_le ⟨0, isSymmAchievable_zero P⟩ fun _ hR ↦ rate_le_cSMAIS hleg hR

/-- A node on an S-MAIS DP chain, recording a `g`-subset `gSet` together with an entry set
`entry ∈ gSet` and an exit set `exit ∈ gSet`. -/
@[ext]
structure SMAISNode (n : ℕ) where
  /-- The `g`-subset `N_k` at this node. -/
  gSet : Finset (Finset (Fin n))
  /-- Entry subset `S'_j ∈ N_k` receiving the subset transition from the predecessor. -/
  entry : Finset (Fin n)
  /-- Exit subset `S_j ∈ N_k` (or terminal base subset). -/
  exit : Finset (Fin n)

/-- Adjacent inclusion requirement `v.entry ⊆ u.exit` along a list of S-MAIS nodes. -/
def IsSMAISChainSteps : List (SMAISNode n) → Prop
  | [] | [_] => True
  | u :: v :: rest => v.entry ⊆ u.exit ∧ IsSMAISChainSteps (v :: rest)

/-- Validity of a node list as an S-MAIS DP chain on `P`. -/
def IsValidSMAISChain (P : SecureIndexCodingProblem n m) (L : List (SMAISNode n)) : Prop :=
  L ≠ [] ∧ (∀ v ∈ L, v.gSet ∈ gSubsets P ∧ v.entry ∈ v.gSet ∧ v.exit ∈ v.gSet) ∧
    IsSMAISChainSteps L

/-- Total S-MAIS weight of a node chain: terminal `hMAIS ∅ last.exit` plus step increments
`hMAIS v.entry u.exit`. -/
noncomputable def smaisChainWeight (P : SecureIndexCodingProblem n m) :
    List (SMAISNode n) → ℕ
  | [] => 0
  | [v] => hMAIS P ∅ v.exit
  | u :: v :: rest => hMAIS P v.entry u.exit + smaisChainWeight P (v :: rest)

/-- Edge-only sum of step increments `hMAIS v.entry u.exit` along a node list. -/
noncomputable def smaisEdgeSum (P : SecureIndexCodingProblem n m) :
    List (SMAISNode n) → ℕ
  | [] | [_] => 0
  | u :: v :: rest => hMAIS P v.entry u.exit + smaisEdgeSum P (v :: rest)

/-- Simple (distinct `g`-subsets) S-MAIS DP chain witnessing a path in `gSubsets P`. -/
structure SMAISChain (P : SecureIndexCodingProblem n m) where
  /-- Sequence of nodes forming the simple S-MAIS chain. -/
  nodes : List (SMAISNode n)
  /-- Every node lies in `gSubsets P` with valid entry/exit subsets and step inclusions. -/
  valid : IsValidSMAISChain P nodes
  /-- All `g`-subsets visited along the chain are pairwise distinct. -/
  nodup_gSet : (nodes.map SMAISNode.gSet).Nodup

/-- Total weight of a simple S-MAIS chain. -/
noncomputable def SMAISChain.weight {P : SecureIndexCodingProblem n m} (C : SMAISChain P) : ℕ :=
  smaisChainWeight P C.nodes

private lemma smaisChainWeight_append_cons (P : SecureIndexCodingProblem n m)
    (L₁ : List (SMAISNode n)) (v : SMAISNode n) (L₂ : List (SMAISNode n)) :
    smaisChainWeight P (L₁ ++ v :: L₂) =
      smaisEdgeSum P (L₁ ++ [v]) + smaisChainWeight P (v :: L₂) := by
  induction L₁ with
  | nil => simp [smaisEdgeSum]
  | cons u rest ih =>
      cases rest with
      | nil => simp [smaisEdgeSum, smaisChainWeight]
      | cons w rest' =>
          have ih' := ih
          simp only [List.cons_append] at ih' ⊢
          simp only [smaisChainWeight, smaisEdgeSum, ih']
          omega

private lemma smaisEdgeSum_g_ineq {P : SecureIndexCodingProblem n m} {R : ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P (fun _ ↦ R) g) :
    ∀ {L : List (SMAISNode n)}, IsValidSMAISChain P L →
      ∀ {u v : SMAISNode n}, L.head? = some u → L.getLast? = some v →
        g v.exit + R * (smaisEdgeSum P L : ℝ) ≤ g u.exit
  | [], hval, _, _, _, _ => absurd rfl hval.1
  | [x], _, u, v, hu, hv => by
      simp only [List.head?, List.getLast?, Option.some.injEq] at hu hv
      subst hu; subst hv; simp [smaisEdgeSum]
  | x :: y :: rest, hval, u, v, hu, hv => by
      simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
      have hlast : (y :: rest).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hv
      have hval_yr : IsValidSMAISChain P (y :: rest) :=
        ⟨List.cons_ne_nil _ _, fun w hw ↦ hval.2.1 w (List.mem_cons_of_mem _ hw),
          hval.2.2.2⟩
      have ih := smaisEdgeSum_g_ineq hg hval_yr rfl hlast
      have hy_mem := hval.2.1 y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hxy_sub : y.entry ⊆ x.exit := hval.2.2.1
      have hstep := g_ge_add_mul_hMAIS hg hxy_sub
      have hyeq : g y.entry = g y.exit := g_eq_on_gSubsets hg hy_mem.1 hy_mem.2.1 hy_mem.2.2
      simp only [smaisEdgeSum, Nat.cast_add]
      linarith

private lemma smaisChainWeight_le_iter_of_nodup (P : SecureIndexCodingProblem n m) :
    ∀ (t : ℕ) {L : List (SMAISNode n)}, IsValidSMAISChain P L →
      (L.map SMAISNode.gSet).Nodup → L.length ≤ t + 1 →
      ∀ u : SMAISNode n, L.head? = some u →
        smaisChainWeight P L ≤ (smaisStep P)^[t] (smaisInit P) u.gSet
  | 0, L, hval, _, hlen, u, hu => by
      cases L with
      | nil => exact absurd rfl hval.1
      | cons x rest =>
          cases rest with
          | nil =>
              simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
              simpa [smaisChainWeight, smaisInit_apply] using
                Finset.le_sup (f := hMAIS P ∅) (hval.2.1 x List.mem_cons_self).2.2
          | cons y rest' => simp at hlen
  | t + 1, L, hval, hnodup, hlen, u, hu => by
      cases L with
      | nil => exact absurd rfl hval.1
      | cons x rest =>
          cases rest with
          | nil =>
              simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
              have h0 := smaisChainWeight_le_iter_of_nodup P t hval hnodup (by simp) x rfl
              rw [Function.iterate_succ_apply']
              exact h0.trans (smaisStep_le_self P _ _)
          | cons y rest' =>
              simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
              have hval_yr : IsValidSMAISChain P (y :: rest') :=
                ⟨List.cons_ne_nil _ _, fun w hw ↦ hval.2.1 w (List.mem_cons_of_mem _ hw),
                  hval.2.2.2⟩
              have hnodup_yr : ((y :: rest').map SMAISNode.gSet).Nodup :=
                (List.nodup_cons.mp hnodup).2
              have ih := smaisChainWeight_le_iter_of_nodup P t hval_yr hnodup_yr
                (by simp only [List.length_cons] at hlen ⊢; omega) y rfl
              have hx_mem := hval.2.1 x List.mem_cons_self
              have hy_mem := hval.2.1 y (List.mem_cons_of_mem _ List.mem_cons_self)
              have hne : y.gSet ≠ x.gSet := fun heq ↦ (List.nodup_cons.mp hnodup).1
                (heq ▸ List.mem_map_of_mem List.mem_cons_self)
              have hstep := le_smaisStep_of_mem ((smaisStep P)^[t] (smaisInit P)) hy_mem.1 hne
                hx_mem.2.2 hy_mem.2.1 hval.2.2.1
              rw [Function.iterate_succ_apply']
              simp only [smaisChainWeight]
              exact (Nat.add_le_add_left ih _).trans hstep

/-- Weight of any simple S-MAIS chain starting at `N` is at most `smaisVal P N`. -/
theorem le_smaisVal_of_nodup_chain {P : SecureIndexCodingProblem n m} (C : SMAISChain P)
    {u : SMAISNode n} (hu : C.nodes.head? = some u) : C.weight ≤ smaisVal P u.gSet := by
  have hsub : (C.nodes.map SMAISNode.gSet).toFinset ⊆ gSubsets P := by
    intro N hN
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hN)
    exact (C.valid.2.1 v hv).1
  have hlen : C.nodes.length ≤ (gSubsets P).card := by
    rw [← List.length_map SMAISNode.gSet, ← List.toFinset_card_of_nodup C.nodup_gSet]
    exact Finset.card_le_card hsub
  exact smaisChainWeight_le_iter_of_nodup P (gSubsets P).card C.valid C.nodup_gSet
    (hlen.trans (Nat.le_succ _)) u hu

private lemma exists_valid_smaisChain_eq_iter (P : SecureIndexCodingProblem n m) :
    ∀ (t : ℕ) {N : Finset (Finset (Fin n))}, N ∈ gSubsets P →
      ∃ L : List (SMAISNode n), IsValidSMAISChain P L ∧
        (∃ u, L.head? = some u ∧ u.gSet = N) ∧
        smaisChainWeight P L = (smaisStep P)^[t] (smaisInit P) N
  | 0, N, hN => by
      obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup N (gSubsets_elem_nonempty P N hN)
        (hMAIS P ∅)
      refine ⟨[⟨N, S, S⟩], ⟨List.cons_ne_nil _ _, ?_, trivial⟩, ⟨⟨N, S, S⟩, rfl, rfl⟩, ?_⟩
      · intro v hv; obtain rfl := List.mem_singleton.mp hv; exact ⟨hN, hS, hS⟩
      · simp [smaisChainWeight, smaisInit_apply, hsup]
  | t + 1, N, hN => by
      let f := (smaisStep P)^[t] (smaisInit P)
      rw [Function.iterate_succ_apply', smaisStep_apply]
      rcases max_choice (f N) ((gSubsets P).sup fun N' ↦
          if N' = N then 0
          else ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦
            hMAIS P p.2 p.1 + f N') with hmax | hmax
      · rw [hmax]
        exact exists_valid_smaisChain_eq_iter P t hN
      · rw [hmax]
        have hne_g : (gSubsets P).Nonempty := ⟨N, hN⟩
        obtain ⟨N', hN', hsup1⟩ := Finset.exists_mem_eq_sup (gSubsets P) hne_g fun N' ↦
          if N' = N then 0
          else ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦ hMAIS P p.2 p.1 + f N'
        by_cases hEq : N' = N
        · simp only [hEq, ↓reduceIte] at hsup1
          have hf0 : f N = 0 :=
            Nat.eq_zero_of_le_zero (by rw [← hsup1, ← hmax]; exact le_max_left _ _)
          obtain ⟨L, hval, hu, hw⟩ := exists_valid_smaisChain_eq_iter P t hN
          exact ⟨L, hval, hu, hw.trans (hf0.trans hsup1.symm)⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hEq] at hsup1
          let F := (N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1
          by_cases hF : F.Nonempty
          · obtain ⟨p, hp, hsup2⟩ := Finset.exists_mem_eq_sup F hF fun p ↦
              hMAIS P p.2 p.1 + f N'
            obtain ⟨hp_prod, hsub⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
            obtain ⟨L', hval', ⟨u', hu'head, hu'g⟩, hw'⟩ := exists_valid_smaisChain_eq_iter P t hN'
            cases L' with
            | nil => exact absurd rfl hval'.1
            | cons x rest =>
                simp only [List.head?_cons, Option.some.injEq] at hu'head
                subst hu'head
                have hx_exit : x.exit ∈ N' := hu'g ▸ (hval'.2.1 x List.mem_cons_self).2.2
                let x'' : SMAISNode n := ⟨N', p.2, x.exit⟩
                let L'' := x'' :: rest
                have hval'' : IsValidSMAISChain P L'' := by
                  refine ⟨List.cons_ne_nil _ _, fun v hv ↦ ?_, ?_⟩
                  · rcases List.mem_cons.mp hv with rfl | hvr
                    · exact ⟨hN', hp2, hx_exit⟩
                    · exact hval'.2.1 v (List.mem_cons_of_mem _ hvr)
                  · cases rest with
                    | nil => trivial
                    | cons z rest' => exact hval'.2.2
                have hw'' : smaisChainWeight P L'' = f N' := by
                  cases rest <;> simpa [L'', x'', smaisChainWeight] using hw'
                let u₀ : SMAISNode n := ⟨N, p.1, p.1⟩
                refine ⟨u₀ :: L'', ⟨List.cons_ne_nil _ _, fun v hv ↦ ?_, ?_⟩, ⟨u₀, rfl, rfl⟩, ?_⟩
                · rcases List.mem_cons.mp hv with rfl | hvr
                  · exact ⟨hN, hp1, hp1⟩
                  · exact hval''.2.1 v hvr
                · exact ⟨hsub, hval''.2.2⟩
                · have hstep : smaisChainWeight P (u₀ :: L'') =
                      hMAIS P p.2 p.1 + smaisChainWeight P L'' := by
                    cases rest <;> rfl
                  rw [hstep, hw'', ← hsup2, ← hsup1]
          · have hF0 : F.sup (fun p ↦ hMAIS P p.2 p.1 + f N') = 0 := by
              simp [Finset.not_nonempty_iff_eq_empty.mp hF]
            rw [hF0] at hsup1
            have hf0 : f N = 0 :=
              Nat.eq_zero_of_le_zero (by rw [← hsup1, ← hmax]; exact le_max_left _ _)
            obtain ⟨L, hval, hu, hw⟩ := exists_valid_smaisChain_eq_iter P t hN
            exact ⟨L, hval, hu, hw.trans (hf0.trans hsup1.symm)⟩

private lemma exists_nodup_smaisChain_aux {P : SecureIndexCodingProblem n m} {R : ℝ}
    {g : Finset (Fin n) → ℝ} (hRpos : 0 < R) (hg : IsSPMFunction P (fun _ ↦ R) g) :
    ∀ (k : ℕ) (L : List (SMAISNode n)), L.length ≤ k → IsValidSMAISChain P L →
      ∃ L' : List (SMAISNode n), IsValidSMAISChain P L' ∧ (L'.map SMAISNode.gSet).Nodup ∧
        (∀ N ∈ L'.map SMAISNode.gSet, N ∈ L.map SMAISNode.gSet) ∧
        (∀ u, L.head? = some u → ∃ u', L'.head? = some u' ∧
          u'.gSet = u.gSet ∧ u'.entry = u.entry) ∧
        smaisChainWeight P L' = smaisChainWeight P L
  | _, [], _, hval => absurd rfl hval.1
  | k + 1, a :: rest, hlen, hval => by
      by_cases hmem : a.gSet ∈ rest.map SMAISNode.gSet
      · obtain ⟨b, hb_mem, hb_g⟩ := List.mem_map.mp hmem
        obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hb_mem
        have ha_mem := hval.2.1 a List.mem_cons_self
        have hval_seg : IsValidSMAISChain P (a :: (l₁ ++ [b])) := by
          refine ⟨List.cons_ne_nil _ _, fun v hv ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hv with rfl | hvl
            · exact ha_mem
            · rcases List.mem_append.mp hvl with hvl1 | hvb
              · exact hval.2.1 v (List.mem_cons_of_mem _ (List.mem_append_left _ hvl1))
              · rw [List.mem_singleton.mp hvb]
                exact hval.2.1 b
                  (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · clear hmem hb_mem hlen
            have hsteps : IsSMAISChainSteps (a :: (l₁ ++ b :: l₂)) := hval.2.2
            have hpref : ∀ (x : SMAISNode n) (p q : List (SMAISNode n)),
                IsSMAISChainSteps (x :: (p ++ b :: q)) → IsSMAISChainSteps (x :: (p ++ [b])) := by
              intro x p q hs
              induction p generalizing x with
              | nil => exact ⟨hs.1, trivial⟩
              | cons y p' ihp => exact ⟨hs.1, ihp y hs.2⟩
            exact hpref a l₁ l₂ hsteps
        have hlast : (a :: (l₁ ++ [b])).getLast? = some b := by
          clear hmem hb_mem hb_g hlen ha_mem hval_seg hval
          induction l₁ generalizing a with
          | nil => simp
          | cons y p' ih => simpa using ih y
        have hineq := smaisEdgeSum_g_ineq hg hval_seg rfl hlast
        have hb_mem' := hval.2.1 b
          (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        have heq_g : g b.exit = g a.exit :=
          g_eq_on_gSubsets hg ha_mem.1 (hb_g ▸ hb_mem'.2.2) ha_mem.2.2
        have hedge0 : smaisEdgeSum P ((a :: l₁) ++ [b]) = 0 := by
          have hnonpos : R * (smaisEdgeSum P (a :: (l₁ ++ [b])) : ℝ) ≤ 0 := by linarith
          have hle0 : (smaisEdgeSum P (a :: (l₁ ++ [b])) : ℝ) ≤ 0 :=
            nonpos_of_mul_nonpos_right hnonpos hRpos
          exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)
        have hsplit := smaisChainWeight_append_cons P (a :: l₁) b l₂
        change smaisChainWeight P (a :: (l₁ ++ b :: l₂)) =
          smaisEdgeSum P ((a :: l₁) ++ [b]) + smaisChainWeight P (b :: l₂) at hsplit
        rw [hedge0, zero_add] at hsplit
        let b' : SMAISNode n := ⟨a.gSet, a.entry, b.exit⟩
        let L₀ := b' :: l₂
        have hval_b : IsValidSMAISChain P (b :: l₂) := by
          refine ⟨List.cons_ne_nil _ _, fun v hv ↦ hval.2.1 v
            (List.mem_cons_of_mem _ (List.mem_append_right _ hv)), ?_⟩
          have hdrop : ∀ (x : SMAISNode n) (p q : List (SMAISNode n)),
              IsSMAISChainSteps (x :: (p ++ b :: q)) → IsSMAISChainSteps (b :: q) := by
            intro x p q hs
            induction p generalizing x with
            | nil => exact hs.2
            | cons y p' ihp => exact ihp y hs.2
          exact hdrop a l₁ l₂ hval.2.2
        have hval₀ : IsValidSMAISChain P L₀ := by
          refine ⟨List.cons_ne_nil _ _, fun v hv ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hv with rfl | hv2
            · exact ⟨ha_mem.1, ha_mem.2.1, hb_g ▸ hb_mem'.2.2⟩
            · exact hval_b.2.1 v (List.mem_cons_of_mem _ hv2)
          · cases l₂ with
            | nil => trivial
            | cons z rest2 => exact hval_b.2.2
        have hw₀ : smaisChainWeight P L₀ = smaisChainWeight P (a :: (l₁ ++ b :: l₂)) := by
          rw [hsplit]; cases l₂ <;> rfl
        have hlen₀ : L₀.length ≤ k := by
          simp only [L₀, List.length_cons, List.length_append] at hlen ⊢; omega
        obtain ⟨L', hval', hnodup', hsub', hhead', hw'⟩ :=
          exists_nodup_smaisChain_aux hRpos hg k L₀ hlen₀ hval₀
        refine ⟨L', hval', hnodup', fun N hN ↦ ?_, fun u hu ↦ ?_, hw'.trans hw₀⟩
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (hsub' N hN)
          rcases List.mem_cons.mp hv with rfl | hv2
          · exact List.mem_map.mpr ⟨a, List.mem_cons_self, rfl⟩
          · exact List.mem_map.mpr ⟨v, List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hv2)), rfl⟩
        · simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
          exact hhead' b' rfl
      · cases rest with
        | nil =>
            refine ⟨[a], hval, List.nodup_singleton _, fun _ h ↦ h,
              fun u hu ↦ ⟨a, rfl, ?_⟩, rfl⟩
            simp only [List.head?_cons, Option.some.injEq] at hu; simp [hu]
        | cons b rest' =>
            have hval_r : IsValidSMAISChain P (b :: rest') :=
              ⟨List.cons_ne_nil _ _, fun v hv ↦ hval.2.1 v (List.mem_cons_of_mem _ hv),
                hval.2.2.2⟩
            have hlen_r : (b :: rest').length ≤ k := by
              simp only [List.length_cons] at hlen ⊢; omega
            obtain ⟨L_r, hval_r', hnodup_r, hsub_r, hhead_r, hw_r⟩ :=
              exists_nodup_smaisChain_aux hRpos hg k (b :: rest') hlen_r hval_r
            obtain ⟨b', hb'_head, _, hb'_entry⟩ := hhead_r b rfl
            cases L_r with
            | nil => simp at hb'_head
            | cons x tail_r =>
                have hxb : x = b' := by simpa using hb'_head
                subst x
                have ha_nmem : a.gSet ∉ (b' :: tail_r).map SMAISNode.gSet := fun h ↦
                  hmem (hsub_r _ h)
                refine ⟨a :: b' :: tail_r, ⟨List.cons_ne_nil _ _, fun v hv ↦ ?_, ?_⟩,
                  List.nodup_cons.mpr ⟨ha_nmem, hnodup_r⟩, fun N hN ↦ ?_, fun u hu ↦ ?_, ?_⟩
                · rcases List.mem_cons.mp hv with rfl | hv'
                  · exact hval.2.1 v List.mem_cons_self
                  · exact hval_r'.2.1 v hv'
                · exact ⟨hb'_entry.symm ▸ hval.2.2.1, hval_r'.2.2⟩
                · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hN
                  rcases List.mem_cons.mp hv with rfl | hv'
                  · exact List.mem_map.mpr ⟨v, List.mem_cons_self, rfl⟩
                  · exact List.mem_cons_of_mem _ (hsub_r _ (List.mem_map.mpr ⟨v, hv', rfl⟩))
                · simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
                  exact ⟨a, rfl, rfl, rfl⟩
                · rw [smaisChainWeight, hb'_entry, hw_r]; rfl

/-- Under feasibility, every `N ∈ gSubsets P` admits a simple S-MAIS chain whose weight equals
`smaisVal P N`. -/
theorem exists_nodup_smaisChain_of_isFeasible {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) {N : Finset (Finset (Fin n))} (hN : N ∈ gSubsets P) :
    ∃ C : SMAISChain P, (∃ u, C.nodes.head? = some u ∧ u.gSet = N) ∧ C.weight = smaisVal P N := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_isSymmAchievable_of_isFeasible hfeas
  obtain ⟨g, hg⟩ := exists_isSPMFunction_of_isAchievableRateTuple ((isSymmAchievable_iff P R).mp hR)
  obtain ⟨L, hval, ⟨u, hu_head, hu_g⟩, hw⟩ :=
    exists_valid_smaisChain_eq_iter P (gSubsets P).card hN
  obtain ⟨L', hval', hnodup', _, hhead', hw'⟩ :=
    exists_nodup_smaisChain_aux hRpos hg L.length L le_rfl hval
  obtain ⟨u', hu'_head, hu'_g, _⟩ := hhead' u hu_head
  refine ⟨⟨L', hval', hnodup'⟩, ⟨u', hu'_head, hu'_g.trans hu_g⟩, ?_⟩
  change smaisChainWeight P L' = smaisVal P N
  rw [hw', hw, smaisVal_apply]

/-- Under feasibility, `smaisVal P` is a fixed point of `smaisStep P` on `gSubsets P`. -/
theorem smaisStep_eq_self_of_isFeasible {P : SecureIndexCodingProblem n m} (hfeas : IsFeasible P)
    {N : Finset (Finset (Fin n))} (hN : N ∈ gSubsets P) :
    smaisStep P (smaisVal P) N = smaisVal P N := by
  refine le_antisymm ?_ (smaisStep_le_self P (smaisVal P) N)
  obtain ⟨R, hRpos, hR⟩ := exists_pos_isSymmAchievable_of_isFeasible hfeas
  obtain ⟨g, hg⟩ := exists_isSPMFunction_of_isAchievableRateTuple ((isSymmAchievable_iff P R).mp hR)
  obtain ⟨L, hval, ⟨u, hu_head, hu_g⟩, hw⟩ :=
    exists_valid_smaisChain_eq_iter P ((gSubsets P).card + 1) hN
  obtain ⟨L', hval', hnodup', _, hhead', hw'⟩ :=
    exists_nodup_smaisChain_aux hRpos hg L.length L le_rfl hval
  obtain ⟨u', hu'_head, hu'_g, _⟩ := hhead' u hu_head
  let C : SMAISChain P := ⟨L', hval', hnodup'⟩
  have hle := le_smaisVal_of_nodup_chain C hu'_head
  rw [hu'_g, hu_g] at hle
  change smaisChainWeight P L' ≤ smaisVal P N at hle
  rw [hw', hw, Function.iterate_succ_apply'] at hle
  simpa [smaisVal_def] using hle

/-- Under feasibility, the iterative S-MAIS relaxation stabilizes at `smaisVal P` for every
iteration `t ≥ (gSubsets P).card`. -/
theorem smaisIter_eq_smaisVal_of_isFeasible {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) {t : ℕ} (ht : (gSubsets P).card ≤ t)
    {N : Finset (Finset (Fin n))} (hN : N ∈ gSubsets P) :
    (smaisStep P)^[t] (smaisInit P) N = smaisVal P N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have haux : ∀ (k : ℕ), ∀ M ∈ gSubsets P,
      (smaisStep P)^[(gSubsets P).card + k] (smaisInit P) M = smaisVal P M := by
    intro k
    induction k with
    | zero => intro M _; simp [smaisVal_apply]
    | succ k ih =>
        intro M hM
        rw [← Nat.add_assoc, Function.iterate_succ_apply',
          smaisStep_congr_on_gSubsets ih hM, smaisStep_eq_self_of_isFeasible hfeas hM]
  exact haux d N hN

/-- `smaisVal P` is bounded on `gSubsets P` by any pre-fixed point `f` of `smaisStep P`
above `smaisInit P`. -/
theorem smaisVal_le_of_fixedPoint {P : SecureIndexCodingProblem n m}
    {f : Finset (Finset (Fin n)) → ℕ}
    (hinit : ∀ M ∈ gSubsets P, smaisInit P M ≤ f M)
    (hfix : ∀ M ∈ gSubsets P, smaisStep P f M ≤ f M)
    {N : Finset (Finset (Fin n))} (hN : N ∈ gSubsets P) :
    smaisVal P N ≤ f N := by
  have haux : ∀ (t : ℕ), ∀ M ∈ gSubsets P,
      (smaisStep P)^[t] (smaisInit P) M ≤ f M := by
    intro t
    induction t with
    | zero => exact hinit
    | succ t ih =>
        intro M hM
        rw [Function.iterate_succ_apply']
        exact (smaisStep_mono_on_gSubsets ih hM).trans (hfix M hM)
  exact haux (gSubsets P).card N hN

/-- Either `smaisMax P` is attained on `gPartitionRemainder P`, or some `N ∈ gSubsets P`
attains `smaisMax P` (and under feasibility admits a simple S-MAIS chain of weight
`smaisMax P`). -/
theorem smaisVal_eq_remainder_or_chain {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) :
    (∃ S ∈ gPartitionRemainder P, hMAIS P ∅ S = smaisMax P) ∨
      (∃ C : SMAISChain P, C.weight = smaisMax P) := by
  have hmem_empty : (∅ : Finset (Fin n)) ∈ gCovered P ∪ gPartitionRemainder P := by
    rw [gCovered_union_gPartitionRemainder]; exact Finset.mem_univ _
  have hne : (gPartitionRemainder P).Nonempty ∨ (gSubsets P).Nonempty := by
    rcases Finset.mem_union.mp hmem_empty with hcov | hrem
    · rw [← biUnion_gSubsets] at hcov
      obtain ⟨N, hN, _⟩ := Finset.mem_biUnion.mp hcov
      exact Or.inr ⟨N, hN⟩
    · exact Or.inl ⟨∅, hrem⟩
  rcases max_choice ((gPartitionRemainder P).sup (hMAIS P ∅))
      ((gSubsets P).sup (smaisVal P)) with hmax | hmax
  · by_cases hrem : (gPartitionRemainder P).Nonempty
    · obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup (gPartitionRemainder P) hrem (hMAIS P ∅)
      exact Or.inl ⟨S, hS, by rw [smaisMax_def, hmax, hsup]⟩
    · have h0 : smaisMax P = 0 := by
        rw [smaisMax_def, hmax, Finset.not_nonempty_iff_eq_empty.mp hrem]; simp
      obtain ⟨N, hN⟩ := hne.resolve_left hrem
      obtain ⟨C, _, hw⟩ := exists_nodup_smaisChain_of_isFeasible hfeas hN
      have hval0 : smaisVal P N = 0 := Nat.eq_zero_of_le_zero
        (by rw [← h0, smaisMax_def]; exact (Finset.le_sup hN).trans (le_max_right _ _))
      exact Or.inr ⟨C, hw.trans (hval0.trans h0.symm)⟩
  · by_cases hsub : (gSubsets P).Nonempty
    · obtain ⟨N, hN, hsup⟩ := Finset.exists_mem_eq_sup (gSubsets P) hsub (smaisVal P)
      obtain ⟨C, _, hw⟩ := exists_nodup_smaisChain_of_isFeasible hfeas hN
      exact Or.inr ⟨C, hw.trans (by rw [smaisMax_def, hmax, hsup])⟩
    · have h0 : smaisMax P = 0 := by
        rw [smaisMax_def, hmax, Finset.not_nonempty_iff_eq_empty.mp hsub]; simp
      obtain ⟨S, hS⟩ := hne.resolve_right hsub
      have hval0 : hMAIS P ∅ S = 0 := Nat.eq_zero_of_le_zero
        (by rw [← h0, smaisMax_def]; exact (Finset.le_sup hS).trans (le_max_left _ _))
      exact Or.inl ⟨S, hS, hval0.trans h0.symm⟩

end SMAISBound

end Papers.arxiv_2105_07211

end
