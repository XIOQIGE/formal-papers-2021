module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid B. Sokolinsky, Irina M.
   Sokolinskaya, "FRaGenLP: A Generator of Random Linear Programming Problems for Cluster
   Computing Systems", arXiv:2105.10384 (v1), https://arxiv.org/abs/2105.10384, DOI:
   https://doi.org/10.1007/978-3-030-81691-9_12. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10384.Defs
import Papers.arxiv_2105_10384.Geometry
import Papers.arxiv_2105_10384.Polytope

/-!
# Sequential and Parallel Generation Algorithms for FRaGenLP

Formalization of sequential generation Algorithm 1, parallel master--slave generation Algorithm 2,
their soundness, batch-order and single-slave equivalence, inner-ball containment, unconditional
pairwise dissimilarity for `n ≥ 2`, and optimal solution existence and `d = 0` uniqueness.

## Main declarations

- `Papers.arxiv_2105_10384.seqStep`, `Papers.arxiv_2105_10384.seqGenerate`,
  `Papers.arxiv_2105_10384.seqGenerate_sound`,
  `Papers.arxiv_2105_10384.seqGenerate_exists_isOptimal`,
  `Papers.arxiv_2105_10384.seqGenerate_length_eq_totalConstraints`,
  `Papers.arxiv_2105_10384.seqGenerate_closedBall_subset_feasibleSet`,
  `Papers.arxiv_2105_10384.seqGenerate_closedBall_subset_feasibleSet_of_three_le`,
  `Papers.arxiv_2105_10384.seqGenerate_pairwiseDissimilar`,
  `Papers.arxiv_2105_10384.seqGenerate_d_zero_unique_optimal`: sequential Algorithm 1
  (``) and its soundness, optimal existence, exact-length, inner-ball,
  pairwise-dissimilarity, and `d = 0` unique-optimality theorems.
- `Papers.arxiv_2105_10384.slaveAccept`, `Papers.arxiv_2105_10384.masterBatchStep`,
  `Papers.arxiv_2105_10384.parallelGenerate`,
  `Papers.arxiv_2105_10384.parallelGenerate_sound`,
  `Papers.arxiv_2105_10384.parallelGenerate_exists_isOptimal`,
  `Papers.arxiv_2105_10384.parallelGenerate_eq_seqGenerate_flatten`,
  `Papers.arxiv_2105_10384.parallelGenerate_single_slave_eq_seqGenerate`,
  `Papers.arxiv_2105_10384.parallelGenerate_length_eq_totalConstraints`,
  `Papers.arxiv_2105_10384.parallelGenerate_closedBall_subset_feasibleSet`,
  `Papers.arxiv_2105_10384.parallelGenerate_closedBall_subset_feasibleSet_of_three_le`,
  `Papers.arxiv_2105_10384.parallelGenerate_pairwiseDissimilar`,
  `Papers.arxiv_2105_10384.parallelGenerate_d_zero_unique_optimal`: parallel master--slave
  Algorithm 2 (``), its soundness, optimal existence, batch-flatten and single-slave
  equivalence with Algorithm 1, exact-length, inner-ball, pairwise-dissimilarity, and `d = 0`
  unique-optimality theorems.

## Source correspondence

Formalizes Section 2 (Algorithm 1, ``, lines 151--177) and Section 3
(``, Algorithm 2, ``, lines 184--273) of Leonid B.
Sokolinsky and Irina M. Sokolinskaya, *FRaGenLP: A Generator of Random Linear Programming Problems
for Cluster Computing Systems*, `arXiv:2105.10384v1` (`21_CCIS-LPP_Generator.tex`).

## Formalization notes

See `Papers/arxiv_2105_10384/README.md` (`## Formalization Notes`) for notes on Section 2
(`line 142`) and the reversed objective-vector loop in Algorithm 1 Step 5 (`line 160`) and
Algorithm 2 Master Step 5 (`line 201`), formalized in `Papers.arxiv_2105_10384.Polytope`.
-/

public section

namespace Papers.arxiv_2105_10384

open scoped RealInnerProductSpace

noncomputable section

/-! ### Sequential Algorithm 1 and Parallel Algorithm 2 -/

private theorem dissimilarToConstraints_append {n : ℕ} (lMax sMin : ℝ)
    (cs₁ cs₂ : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    dissimilarToConstraints lMax sMin (cs₁ ++ cs₂) a b ↔
      dissimilarToConstraints lMax sMin cs₁ a b ∧
        dissimilarToConstraints lMax sMin cs₂ a b := by
  simp only [dissimilarToConstraints_def, List.mem_append]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun h p hp ↦ hp.elim (h.1 p) (h.2 p)⟩

private theorem pairwiseDissimilar_append_singleton {n : ℕ} {lMax sMin : ℝ}
    {cs : List (EuclideanSpace ℝ (Fin n) × ℝ)} {c : EuclideanSpace ℝ (Fin n) × ℝ}
    (hpw : PairwiseDissimilar lMax sMin cs)
    (hdiss : dissimilarToConstraints lMax sMin cs c.1 c.2) :
    PairwiseDissimilar lMax sMin (cs ++ [c]) := by
  rw [pairwiseDissimilar_def, List.pairwise_append] at *
  refine ⟨hpw, List.pairwise_singleton _ _, fun p hp q hq ↦ ?_⟩
  rw [List.mem_singleton] at hq; subst hq; rw [likeConstraint_symm]
  exact (dissimilarToConstraints_def lMax sMin cs q.1 q.2).mp hdiss p hp

section
attribute [local instance] Classical.propDecidable

/-- Single candidate-processing step of sequential Algorithm 1 (``, Steps 9--18):
normalizes sign via `normalizeSign (center n α)`, checks `acceptRandomConstraint` and
`dissimilarToConstraints` against all existing constraints, and appends until `d` random
constraints have been added. -/
def seqStep (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (state : List (EuclideanSpace ℝ (Fin n) × ℝ) × ℕ)
    (raw : EuclideanSpace ℝ (Fin n) × ℝ) :
    List (EuclideanSpace ℝ (Fin n) × ℝ) × ℕ :=
  let c := normalizeSign (center n α) raw.1 raw.2
  if state.2 < d then
    if acceptRandomConstraint n α θ ρ c.1 c.2 ∧
        dissimilarToConstraints lMax sMin state.1 c.1 c.2 then
      (state.1 ++ [c], state.2 + 1)
    else state
  else state

theorem seqStep_def (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (state : List (EuclideanSpace ℝ (Fin n) × ℝ) × ℕ)
    (raw : EuclideanSpace ℝ (Fin n) × ℝ) :
    seqStep n d α θ ρ sMin lMax state raw =
      let c := normalizeSign (center n α) raw.1 raw.2
      if state.2 < d then
        if acceptRandomConstraint n α θ ρ c.1 c.2 ∧
            dissimilarToConstraints lMax sMin state.1 c.1 c.2 then
          (state.1 ++ [c], state.2 + 1)
        else state
      else state := by
  delta seqStep; rfl

end

/-- Sequential FRaGenLP generation Algorithm 1 (``, lines 151--177): initializes
with `supportConstraintsList n α` and `k = 0`, folds `seqStep` over `draws`, and outputs the
resulting `LinearProgram n` with objective `objectiveVec n θ`. -/
def seqGenerate (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (draws : List (EuclideanSpace ℝ (Fin n) × ℝ)) : LinearProgram n :=
  let finalState :=
    draws.foldl (seqStep n d α θ ρ sMin lMax) (supportConstraintsList n α, 0)
  ⟨finalState.1, objectiveVec n θ⟩

theorem seqGenerate_def (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (draws : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    seqGenerate n d α θ ρ sMin lMax draws =
      let finalState :=
        draws.foldl (seqStep n d α θ ρ sMin lMax) (supportConstraintsList n α, 0)
      ⟨finalState.1, objectiveVec n θ⟩ := by
  delta seqGenerate; rfl

private def GenInv (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (cs : List (EuclideanSpace ℝ (Fin n) × ℝ)) : Prop :=
  ∃ randomCs,
    cs = supportConstraintsList n α ++ randomCs ∧
    randomCs.length ≤ d ∧
    (∀ p ∈ randomCs, acceptRandomConstraint n α θ ρ p.1 p.2) ∧
    (PairwiseDissimilar lMax sMin (supportConstraintsList n α) →
      PairwiseDissimilar lMax sMin cs)

private theorem lp_sound_of_genInv {n d : ℕ} {α θ ρ sMin lMax : ℝ}
    (lp : LinearProgram n) (hinv : GenInv n d α θ ρ sMin lMax lp.constraints) :
    (∃ randomCs, lp.constraints = supportConstraintsList n α ++ randomCs ∧
      randomCs.length ≤ d ∧
      (∀ p ∈ randomCs, acceptRandomConstraint n α θ ρ p.1 p.2)) ∧
    lp.constraints.length ≤ totalConstraints n d ∧
    (d = 0 → lp.constraints = supportConstraintsList n α) ∧
    (∀ p ∈ lp.constraints.drop (2 * n + 1), acceptRandomConstraint n α θ ρ p.1 p.2) ∧
    (PairwiseDissimilar lMax sMin (supportConstraintsList n α) →
      PairwiseDissimilar lMax sMin lp.constraints) ∧
    (0 < n → 0 < α → lp.feasibleSet.Nonempty ∧ IsCompact lp.feasibleSet) := by
  rcases hinv with ⟨randomCs, hcons, hle, hacc, hpw⟩
  refine ⟨⟨randomCs, hcons, hle, hacc⟩, ?_, ?_, ?_, hpw, ?_⟩
  · rw [hcons, List.length_append, length_supportConstraintsList, totalConstraints_def]; omega
  · intro hd0
    have hnil : randomCs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hcons, hnil]
  · rw [hcons, ← length_supportConstraintsList n α, List.drop_left]; exact hacc
  · intro hn hα
    refine ⟨⟨center n α, center_mem_feasibleSet_of_accepted hn hα _ randomCs hcons hacc⟩, ?_⟩
    exact isCompact_feasibleSet hα _ fun p hp ↦
      by rw [hcons]; exact List.mem_append_left randomCs hp

private theorem seqStep_preserves_inv {n d : ℕ} {α θ ρ sMin lMax : ℝ}
    {st : List (EuclideanSpace ℝ (Fin n) × ℝ) × ℕ}
    (hinv : GenInv n d α θ ρ sMin lMax st.1 ∧ st.2 = st.1.length - (2 * n + 1))
    (raw : EuclideanSpace ℝ (Fin n) × ℝ) :
    let st' := seqStep n d α θ ρ sMin lMax st raw
    GenInv n d α θ ρ sMin lMax st'.1 ∧ st'.2 = st'.1.length - (2 * n + 1) := by
  dsimp only; rw [seqStep_def]; dsimp only
  by_cases hlt : st.2 < d
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    set c := normalizeSign (center n α) raw.1 raw.2
    by_cases hcond : acceptRandomConstraint n α θ ρ c.1 c.2 ∧
        dissimilarToConstraints lMax sMin st.1 c.1 c.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      rcases hinv with ⟨⟨randomCs, hcons, hle, hacc, hpw⟩, hk⟩
      have hk' : st.2 = randomCs.length := by
        rw [hk, hcons, List.length_append, length_supportConstraintsList]; omega
      refine ⟨⟨randomCs ++ [c], by simp [hcons, List.append_assoc], by simp; omega, ?_,
        fun hpwS ↦ pairwiseDissimilar_append_singleton (hpw hpwS) hcond.2⟩, ?_⟩
      · intro p hp; rcases List.mem_append.mp hp with hp1 | hp2
        · exact hacc p hp1
        · rw [List.mem_singleton] at hp2; subst hp2; exact hcond.1
      · simp [hcons, hk']
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]; exact hinv
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]; exact hinv

/-- Soundness of sequential Algorithm 1 (``): for any stream `draws`,
`lp := seqGenerate n d α θ ρ sMin lMax draws` has prefix `supportConstraintsList n α`, length
`≤ totalConstraints n d`, `lp.constraints = supportConstraintsList n α` when `d = 0`, every
random constraint in `lp.constraints.drop (2 * n + 1)` accepted, pairwise dissimilarity preserved,
and for `0 < n`, `0 < α` a nonempty compact feasible set. -/
theorem seqGenerate_sound (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (draws : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    let lp := seqGenerate n d α θ ρ sMin lMax draws
    (∃ randomCs, lp.constraints = supportConstraintsList n α ++ randomCs ∧
      randomCs.length ≤ d ∧
      (∀ p ∈ randomCs, acceptRandomConstraint n α θ ρ p.1 p.2)) ∧
    lp.constraints.length ≤ totalConstraints n d ∧
    (d = 0 → lp.constraints = supportConstraintsList n α) ∧
    (∀ p ∈ lp.constraints.drop (2 * n + 1), acceptRandomConstraint n α θ ρ p.1 p.2) ∧
    (PairwiseDissimilar lMax sMin (supportConstraintsList n α) →
      PairwiseDissimilar lMax sMin lp.constraints) ∧
    (0 < n → 0 < α → lp.feasibleSet.Nonempty ∧ IsCompact lp.feasibleSet) := by
  have hinv0 : GenInv n d α θ ρ sMin lMax (supportConstraintsList n α) ∧
      (0 : ℕ) = (supportConstraintsList n α).length - (2 * n + 1) :=
    ⟨⟨[], by simp, Nat.zero_le d, by simp, fun h ↦ h⟩, by simp⟩
  have hfold : ∀ (xs : List (EuclideanSpace ℝ (Fin n) × ℝ))
      (st : List (EuclideanSpace ℝ (Fin n) × ℝ) × ℕ),
      (GenInv n d α θ ρ sMin lMax st.1 ∧ st.2 = st.1.length - (2 * n + 1)) →
      let st' := xs.foldl (seqStep n d α θ ρ sMin lMax) st
      GenInv n d α θ ρ sMin lMax st'.1 ∧ st'.2 = st'.1.length - (2 * n + 1) := by
    intro xs; induction xs with
    | nil => intro _ h; exact h
    | cons raw rest ih =>
      intro st hst; simp only [List.foldl_cons]; exact ih _ (seqStep_preserves_inv hst raw)
  have hfin := (hfold draws (supportConstraintsList n α, 0) hinv0).1
  dsimp only; rw [seqGenerate_def]; exact lp_sound_of_genInv _ hfin

/-- Every linear program generated by sequential Algorithm 1 with `0 < n` and `0 < α` attains an
optimal solution. -/
theorem seqGenerate_exists_isOptimal {n : ℕ} (d : ℕ) {α : ℝ} (θ ρ sMin lMax : ℝ)
    (hn : 0 < n) (hα : 0 < α) (draws : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      (seqGenerate n d α θ ρ sMin lMax draws).isOptimal x := by
  have h := (seqGenerate_sound n d α θ ρ sMin lMax draws).2.2.2.2.2 hn hα
  exact exists_isOptimal_of_nonempty_of_isCompact _ h.1 h.2

/-- When `draws` supplies at least `d` mutually dissimilar draws that each pass
`acceptRandomConstraint` and `dissimilarToConstraints` against `supportConstraintsList n α` after
sign normalization, `seqGenerate` produces exactly `totalConstraints n d` constraints. -/
theorem seqGenerate_length_eq_totalConstraints {n d : ℕ} {α θ ρ sMin lMax : ℝ}
    {draws : List (EuclideanSpace ℝ (Fin n) × ℝ)} (hd : d ≤ draws.length)
    (hvalid : ∀ raw ∈ draws,
      let c := normalizeSign (center n α) raw.1 raw.2
      acceptRandomConstraint n α θ ρ c.1 c.2 ∧
        dissimilarToConstraints lMax sMin (supportConstraintsList n α) c.1 c.2)
    (hpw : PairwiseDissimilar lMax sMin
      (draws.map fun raw ↦ normalizeSign (center n α) raw.1 raw.2)) :
    (seqGenerate n d α θ ρ sMin lMax draws).constraints.length = totalConstraints n d := by
  have hstep : ∀ (rem : List (EuclideanSpace ℝ (Fin n) × ℝ))
      (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ)),
      randomCs.length ≤ d →
      (∀ raw ∈ rem,
        let c := normalizeSign (center n α) raw.1 raw.2
        acceptRandomConstraint n α θ ρ c.1 c.2 ∧
          dissimilarToConstraints lMax sMin (supportConstraintsList n α) c.1 c.2) →
      (∀ p ∈ randomCs, ∀ raw ∈ rem,
        let c := normalizeSign (center n α) raw.1 raw.2
        ¬ likeConstraint lMax sMin c.1 c.2 p.1 p.2) →
      PairwiseDissimilar lMax sMin
        (rem.map fun raw ↦ normalizeSign (center n α) raw.1 raw.2) →
      ∃ randomCs',
        rem.foldl (seqStep n d α θ ρ sMin lMax)
          (supportConstraintsList n α ++ randomCs, randomCs.length) =
          (supportConstraintsList n α ++ randomCs', randomCs'.length) ∧
        randomCs'.length = min d (randomCs.length + rem.length) := by
    intro rem; induction rem with
    | nil => intro randomCs hle _ _ _; exact ⟨randomCs, rfl, by simp [hle]⟩
    | cons raw rest ih =>
      intro randomCs hle hv hcross hpw_rem
      simp only [List.foldl_cons, seqStep_def]
      by_cases hlt : randomCs.length < d
      · have hv0 := hv raw (List.mem_cons_self ..)
        set c := normalizeSign (center n α) raw.1 raw.2
        have hdiss_all : dissimilarToConstraints lMax sMin
            (supportConstraintsList n α ++ randomCs) c.1 c.2 := by
          rw [dissimilarToConstraints_append]
          refine ⟨hv0.2, ?_⟩
          rw [dissimilarToConstraints_def]
          exact fun p hp ↦ hcross p hp raw (List.mem_cons_self ..)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hv0.1, hdiss_all⟩)]
        have hcons_eq : (supportConstraintsList n α ++ randomCs) ++ [c] =
            supportConstraintsList n α ++ (randomCs ++ [c]) := List.append_assoc _ _ _
        have hlen_eq : randomCs.length + 1 = (randomCs ++ [c]).length := by simp
        rw [hcons_eq, hlen_eq, List.map_cons, pairwiseDissimilar_def, List.pairwise_cons] at *
        have hlen_succ : (randomCs ++ [c]).length ≤ d := by simp; omega
        rcases ih (randomCs ++ [c]) hlen_succ
          (fun r hr ↦ hv r (List.mem_cons_of_mem raw hr))
          (fun p hp r hr ↦ by
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hcross p hp1 r (List.mem_cons_of_mem raw hr)
            · rw [List.mem_singleton] at hp2; subst hp2; dsimp only; rw [likeConstraint_symm]
              exact hpw_rem.1 _ (List.mem_map_of_mem hr))
          hpw_rem.2 with ⟨randomCs', hfold, hlen'⟩
        refine ⟨randomCs', hfold, ?_⟩
        simp at hlen' ⊢; omega
      · have hconst : ∀ (xs : List (EuclideanSpace ℝ (Fin n) × ℝ))
            (st : List (EuclideanSpace ℝ (Fin n) × ℝ) × ℕ),
            ¬ st.2 < d → xs.foldl (seqStep n d α θ ρ sMin lMax) st = st := by
          intro xs; induction xs with
          | nil => intro _ _; rfl
          | cons y ys ihy =>
            intro st hst
            simp only [List.foldl_cons, seqStep_def]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]; exact ihy st hst
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
        refine ⟨randomCs, hconst rest _ hlt, ?_⟩
        simp; omega
  rcases hstep draws [] (Nat.zero_le d) hvalid (by simp) hpw with ⟨randomCs', hfold, hlen'⟩
  simp only [List.append_nil, List.length_nil, zero_add] at hfold hlen'
  rw [seqGenerate_def]; dsimp only
  rw [hfold, List.length_append, length_supportConstraintsList, totalConstraints_def]; omega

section
attribute [local instance] Classical.propDecidable

/-- Slave acceptance filter of parallel Algorithm 2 (``, Slave Steps 9--18):
normalizes sign via `normalizeSign (center n α)` and returns `some c` iff `c` satisfies
`acceptRandomConstraint n α θ ρ` and
`dissimilarToConstraints lMax sMin (supportConstraintsList n α)`. -/
def slaveAccept (n : ℕ) (α θ ρ sMin lMax : ℝ)
    (raw : EuclideanSpace ℝ (Fin n) × ℝ) :
    Option (EuclideanSpace ℝ (Fin n) × ℝ) :=
  let c := normalizeSign (center n α) raw.1 raw.2
  if acceptRandomConstraint n α θ ρ c.1 c.2 ∧
      dissimilarToConstraints lMax sMin (supportConstraintsList n α) c.1 c.2 then
    some c
  else none

theorem slaveAccept_def (n : ℕ) (α θ ρ sMin lMax : ℝ)
    (raw : EuclideanSpace ℝ (Fin n) × ℝ) :
    slaveAccept n α θ ρ sMin lMax raw =
      let c := normalizeSign (center n α) raw.1 raw.2
      if acceptRandomConstraint n α θ ρ c.1 c.2 ∧
          dissimilarToConstraints lMax sMin (supportConstraintsList n α) c.1 c.2 then
        some c
      else none := by
  delta slaveAccept; rfl

/-- Master batch-merging step of parallel Algorithm 2 (``, Master Steps 19--32):
filters a batch of slave-accepted candidates against already-accepted random constraints `randomCs`
and appends dissimilar candidates until `randomCs.length = d`. -/
def masterBatchStep (n d : ℕ) (sMin lMax : ℝ)
    (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (candidates : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    List (EuclideanSpace ℝ (Fin n) × ℝ) :=
  candidates.foldl
    (fun (acc : List (EuclideanSpace ℝ (Fin n) × ℝ)) c ↦
      if acc.length < d then
        if dissimilarToConstraints lMax sMin acc c.1 c.2 then acc ++ [c] else acc
      else acc)
    randomCs

theorem masterBatchStep_def (n d : ℕ) (sMin lMax : ℝ)
    (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (candidates : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    masterBatchStep n d sMin lMax randomCs candidates =
      candidates.foldl
        (fun (acc : List (EuclideanSpace ℝ (Fin n) × ℝ)) c ↦
          if acc.length < d then
            if dissimilarToConstraints lMax sMin acc c.1 c.2 then acc ++ [c] else acc
          else acc)
        randomCs := by
  delta masterBatchStep; rfl

end

/-- Parallel master--slave FRaGenLP generation Algorithm 2 (``, lines 184--273):
slaves filter each batch of raw draws via `slaveAccept` against `supportConstraintsList n α`, the
master merges accepted candidates via `masterBatchStep` until `d` random constraints are collected,
and outputs `⟨supportConstraintsList n α ++ randomCs, objectiveVec n θ⟩`. -/
def parallelGenerate (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))) : LinearProgram n :=
  let randomCs :=
    batches.foldl
      (fun acc batch ↦
        masterBatchStep n d sMin lMax acc
          (batch.filterMap (slaveAccept n α θ ρ sMin lMax)))
      []
  ⟨supportConstraintsList n α ++ randomCs, objectiveVec n θ⟩

theorem parallelGenerate_def (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))) :
    parallelGenerate n d α θ ρ sMin lMax batches =
      let randomCs :=
        batches.foldl
          (fun acc batch ↦
            masterBatchStep n d sMin lMax acc
              (batch.filterMap (slaveAccept n α θ ρ sMin lMax)))
          []
      ⟨supportConstraintsList n α ++ randomCs, objectiveVec n θ⟩ := by
  delta parallelGenerate; rfl

private theorem masterBatchStep_preserves_inv {n d : ℕ} {α θ ρ sMin lMax : ℝ}
    {randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hinv : GenInv n d α θ ρ sMin lMax (supportConstraintsList n α ++ randomCs))
    {candidates : List (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hcands : ∀ c ∈ candidates, acceptRandomConstraint n α θ ρ c.1 c.2 ∧
      dissimilarToConstraints lMax sMin (supportConstraintsList n α) c.1 c.2) :
    GenInv n d α θ ρ sMin lMax
      (supportConstraintsList n α ++ masterBatchStep n d sMin lMax randomCs candidates) := by
  rw [masterBatchStep_def]
  induction candidates generalizing randomCs hinv with
  | nil => exact hinv
  | cons c rest ih =>
    simp only [List.foldl_cons]
    apply ih _ fun q hq ↦ hcands q (List.mem_cons_of_mem c hq)
    by_cases hlt : randomCs.length < d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      by_cases hdiss : dissimilarToConstraints lMax sMin randomCs c.1 c.2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hdiss)]
        rcases hinv with ⟨r', hcons, hle, hacc, hpw⟩
        have hr' : r' = randomCs :=
          (List.append_right_inj (supportConstraintsList n α)).mp hcons.symm
        subst hr'
        have hc0 := hcands c (List.mem_cons_self ..)
        refine ⟨r' ++ [c], by simp, by simp; omega, ?_, ?_⟩
        · intro p hp; rcases List.mem_append.mp hp with hp1 | hp2
          · exact hacc p hp1
          · rw [List.mem_singleton] at hp2; subst hp2; exact hc0.1
        · intro hpwS; rw [← List.append_assoc]
          refine pairwiseDissimilar_append_singleton (hpw hpwS) ?_
          rw [dissimilarToConstraints_append]; exact ⟨hc0.2, hdiss⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hdiss)]; exact hinv
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]; exact hinv

/-- Soundness of parallel master--slave Algorithm 2 (``): for any sequence of slave
batches, `lp := parallelGenerate n d α θ ρ sMin lMax batches` satisfies the exact same soundness
invariants as `seqGenerate_sound`. -/
theorem parallelGenerate_sound (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))) :
    let lp := parallelGenerate n d α θ ρ sMin lMax batches
    (∃ randomCs, lp.constraints = supportConstraintsList n α ++ randomCs ∧
      randomCs.length ≤ d ∧
      (∀ p ∈ randomCs, acceptRandomConstraint n α θ ρ p.1 p.2)) ∧
    lp.constraints.length ≤ totalConstraints n d ∧
    (d = 0 → lp.constraints = supportConstraintsList n α) ∧
    (∀ p ∈ lp.constraints.drop (2 * n + 1), acceptRandomConstraint n α θ ρ p.1 p.2) ∧
    (PairwiseDissimilar lMax sMin (supportConstraintsList n α) →
      PairwiseDissimilar lMax sMin lp.constraints) ∧
    (0 < n → 0 < α → lp.feasibleSet.Nonempty ∧ IsCompact lp.feasibleSet) := by
  have hinv0 : GenInv n d α θ ρ sMin lMax (supportConstraintsList n α ++ []) :=
    ⟨[], rfl, Nat.zero_le d, by simp, fun h ↦ by simpa using h⟩
  have hslave_mem : ∀ (batch : List (EuclideanSpace ℝ (Fin n) × ℝ))
      (c : EuclideanSpace ℝ (Fin n) × ℝ),
      c ∈ batch.filterMap (slaveAccept n α θ ρ sMin lMax) →
      acceptRandomConstraint n α θ ρ c.1 c.2 ∧
        dissimilarToConstraints lMax sMin (supportConstraintsList n α) c.1 c.2 := by
    intro batch c hc; rw [List.mem_filterMap] at hc
    rcases hc with ⟨raw, _, hsome⟩
    rw [slaveAccept_def] at hsome; dsimp only at hsome
    split_ifs at hsome with hcond
    injection hsome with hce; subst hce; exact hcond
  have hfold : ∀ (bs : List (List (EuclideanSpace ℝ (Fin n) × ℝ)))
      (acc : List (EuclideanSpace ℝ (Fin n) × ℝ)),
      GenInv n d α θ ρ sMin lMax (supportConstraintsList n α ++ acc) →
      GenInv n d α θ ρ sMin lMax
        (supportConstraintsList n α ++
          bs.foldl
            (fun a b ↦ masterBatchStep n d sMin lMax a
              (b.filterMap (slaveAccept n α θ ρ sMin lMax)))
            acc) := by
    intro bs; induction bs with
    | nil => intro _ h; exact h
    | cons batch rest ih =>
      intro acc hacc; simp only [List.foldl_cons]
      exact ih _ (masterBatchStep_preserves_inv hacc (hslave_mem batch))
  have hfin := hfold batches [] hinv0
  dsimp only; rw [parallelGenerate_def]; exact lp_sound_of_genInv _ hfin

/-- Every linear program generated by parallel Algorithm 2 with `0 < n` and `0 < α` attains an
optimal solution. -/
theorem parallelGenerate_exists_isOptimal {n : ℕ} (d : ℕ) {α : ℝ} (θ ρ sMin lMax : ℝ)
    (hn : 0 < n) (hα : 0 < α) (batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      (parallelGenerate n d α θ ρ sMin lMax batches).isOptimal x := by
  have h := (parallelGenerate_sound n d α θ ρ sMin lMax batches).2.2.2.2.2 hn hα
  exact exists_isOptimal_of_nonempty_of_isCompact _ h.1 h.2

private theorem single_slave_step_eq (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (raw : EuclideanSpace ℝ (Fin n) × ℝ) :
    let r' :=
      masterBatchStep n d sMin lMax randomCs
        ([raw].filterMap (slaveAccept n α θ ρ sMin lMax))
    seqStep n d α θ ρ sMin lMax
      (supportConstraintsList n α ++ randomCs, randomCs.length) raw =
      (supportConstraintsList n α ++ r', r'.length) := by
  dsimp only
  rw [seqStep_def, masterBatchStep_def, List.filterMap_cons, List.filterMap_nil, slaveAccept_def]
  dsimp only
  set c := normalizeSign (center n α) raw.1 raw.2
  by_cases hslave : acceptRandomConstraint n α θ ρ c.1 c.2 ∧
      dissimilarToConstraints lMax sMin (supportConstraintsList n α) c.1 c.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hslave), List.foldl_cons, List.foldl_nil]
    by_cases hlt : randomCs.length < d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      by_cases hdissR : dissimilarToConstraints lMax sMin randomCs c.1 c.2
      · have hdissAll : dissimilarToConstraints lMax sMin
            (supportConstraintsList n α ++ randomCs) c.1 c.2 :=
          (dissimilarToConstraints_append lMax sMin _ _ c.1 c.2).mpr ⟨hslave.2, hdissR⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hslave.1, hdissAll⟩),
          ite_eq_left_of_eq_true _ _ (eq_true hdissR)]
        simp [List.append_assoc]
      · have hnotAll : ¬ (acceptRandomConstraint n α θ ρ c.1 c.2 ∧
            dissimilarToConstraints lMax sMin
              (supportConstraintsList n α ++ randomCs) c.1 c.2) := by
          rw [dissimilarToConstraints_append]; exact fun h ↦ hdissR h.2.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnotAll),
          ite_eq_right_of_eq_false _ _ (eq_false hdissR)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt),
        ite_eq_right_of_eq_false _ _ (eq_false hlt)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hslave), List.foldl_nil]
    have hnot : ¬ (acceptRandomConstraint n α θ ρ c.1 c.2 ∧
        dissimilarToConstraints lMax sMin
          (supportConstraintsList n α ++ randomCs) c.1 c.2) := by
      rw [dissimilarToConstraints_append]; exact fun h ↦ hslave ⟨h.1, h.2.1⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    split_ifs <;> rfl

/-- Batch-flatten equivalence between parallel Algorithm 2 and sequential Algorithm 1: running
`parallelGenerate` on `batches` produces the exact same `LinearProgram n` as running `seqGenerate`
on `batches.flatten`. -/
theorem parallelGenerate_eq_seqGenerate_flatten (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))) :
    parallelGenerate n d α θ ρ sMin lMax batches =
      seqGenerate n d α θ ρ sMin lMax batches.flatten := by
  have hcons_step : ∀ (raw : EuclideanSpace ℝ (Fin n) × ℝ)
      (rest : List (EuclideanSpace ℝ (Fin n) × ℝ))
      (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ)),
      masterBatchStep n d sMin lMax randomCs
          ((raw :: rest).filterMap (slaveAccept n α θ ρ sMin lMax)) =
        masterBatchStep n d sMin lMax
          (masterBatchStep n d sMin lMax randomCs
            ([raw].filterMap (slaveAccept n α θ ρ sMin lMax)))
          (rest.filterMap (slaveAccept n α θ ρ sMin lMax)) := by
    intro raw rest randomCs
    cases h : slaveAccept n α θ ρ sMin lMax raw with
    | none =>
      simp only [List.filterMap_cons, List.filterMap_nil, h, masterBatchStep_def, List.foldl_nil]
    | some c =>
      simp only [List.filterMap_cons, List.filterMap_nil, h, masterBatchStep_def,
        List.foldl_cons, List.foldl_nil]
  have hbatch : ∀ (batch : List (EuclideanSpace ℝ (Fin n) × ℝ))
      (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ)),
      let r' :=
        masterBatchStep n d sMin lMax randomCs
          (batch.filterMap (slaveAccept n α θ ρ sMin lMax))
      batch.foldl (seqStep n d α θ ρ sMin lMax)
        (supportConstraintsList n α ++ randomCs, randomCs.length) =
        (supportConstraintsList n α ++ r', r'.length) := by
    intro batch; induction batch with
    | nil => intro randomCs; simp only [List.filterMap_nil, masterBatchStep_def, List.foldl_nil]
    | cons raw rest ih =>
      intro randomCs; dsimp only
      simp only [List.foldl_cons]
      rw [single_slave_step_eq, ih, hcons_step raw rest randomCs]
  have hbatches : ∀ (bs : List (List (EuclideanSpace ℝ (Fin n) × ℝ)))
      (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ)),
      let r' :=
        bs.foldl
          (fun acc batch ↦
            masterBatchStep n d sMin lMax acc
              (batch.filterMap (slaveAccept n α θ ρ sMin lMax)))
          randomCs
      bs.flatten.foldl (seqStep n d α θ ρ sMin lMax)
        (supportConstraintsList n α ++ randomCs, randomCs.length) =
        (supportConstraintsList n α ++ r', r'.length) := by
    intro bs; induction bs with
    | nil => intro _; rfl
    | cons batch rest ih =>
      intro randomCs; dsimp only
      simp only [List.flatten_cons, List.foldl_append, List.foldl_cons]
      rw [hbatch, ih]
  have h0 := hbatches batches []
  simp only [List.append_nil, List.length_nil] at h0
  rw [parallelGenerate_def, seqGenerate_def]; dsimp only; rw [h0]

/-- Single-slave equivalence between parallel Algorithm 2 and sequential Algorithm 1: feeding
singleton batches `[raw]` for `raw ∈ draws` to `parallelGenerate` produces the exact same
`LinearProgram n` step-for-step as `seqGenerate` on `draws`. -/
theorem parallelGenerate_single_slave_eq_seqGenerate (n d : ℕ) (α θ ρ sMin lMax : ℝ)
    (draws : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    parallelGenerate n d α θ ρ sMin lMax (draws.map fun raw ↦ [raw]) =
      seqGenerate n d α θ ρ sMin lMax draws := by
  have hflat : (draws.map fun raw ↦ [raw]).flatten = draws := by
    induction draws with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [parallelGenerate_eq_seqGenerate_flatten, hflat]

/-- When `batches.flatten` supplies at least `d` mutually dissimilar draws that each pass
`acceptRandomConstraint` and `dissimilarToConstraints` against `supportConstraintsList n α`
after sign normalization, `parallelGenerate` produces exactly `totalConstraints n d`
constraints. -/
theorem parallelGenerate_length_eq_totalConstraints {n d : ℕ} {α θ ρ sMin lMax : ℝ}
    {batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))}
    (hd : d ≤ batches.flatten.length)
    (hvalid : ∀ raw ∈ batches.flatten,
      let c := normalizeSign (center n α) raw.1 raw.2
      acceptRandomConstraint n α θ ρ c.1 c.2 ∧
        dissimilarToConstraints lMax sMin (supportConstraintsList n α) c.1 c.2)
    (hpw : PairwiseDissimilar lMax sMin
      (batches.flatten.map fun raw ↦ normalizeSign (center n α) raw.1 raw.2)) :
    (parallelGenerate n d α θ ρ sMin lMax batches).constraints.length =
      totalConstraints n d := by
  rw [parallelGenerate_eq_seqGenerate_flatten]
  exact seqGenerate_length_eq_totalConstraints hd hvalid hpw

/-- Inner-hypersphere containment for sequential Algorithm 1: whenever `0 ≤ ρ`, `ρ ≤ α / 2`, and
`ρ * √n ≤ (n - 1) * (α / 2)`, the entire closed ball `Metric.closedBall (center n α) ρ` lies
inside `(seqGenerate n d α θ ρ sMin lMax draws).feasibleSet`. -/
theorem seqGenerate_closedBall_subset_feasibleSet {n : ℕ} (d : ℕ) {α : ℝ} (θ : ℝ) {ρ : ℝ}
    (sMin lMax : ℝ) (hρ : 0 ≤ ρ) (hρ_half : ρ ≤ α / 2)
    (hρ_sum : ρ * Real.sqrt n ≤ ((n : ℝ) - 1) * (α / 2))
    (draws : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    Metric.closedBall (center n α) ρ ⊆ (seqGenerate n d α θ ρ sMin lMax draws).feasibleSet := by
  rcases (seqGenerate_sound n d α θ ρ sMin lMax draws).1 with ⟨randomCs, hcons, _, hacc⟩
  exact closedBall_subset_feasibleSet_of_accepted hρ hρ_half hρ_sum _ randomCs hcons hacc

/-- Inner-hypersphere containment for parallel Algorithm 2: whenever `0 ≤ ρ`, `ρ ≤ α / 2`, and
`ρ * √n ≤ (n - 1) * (α / 2)`, the entire closed ball `Metric.closedBall (center n α) ρ` lies
inside `(parallelGenerate n d α θ ρ sMin lMax batches).feasibleSet`. -/
theorem parallelGenerate_closedBall_subset_feasibleSet {n : ℕ} (d : ℕ) {α : ℝ} (θ : ℝ) {ρ : ℝ}
    (sMin lMax : ℝ) (hρ : 0 ≤ ρ) (hρ_half : ρ ≤ α / 2)
    (hρ_sum : ρ * Real.sqrt n ≤ ((n : ℝ) - 1) * (α / 2))
    (batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))) :
    Metric.closedBall (center n α) ρ ⊆
      (parallelGenerate n d α θ ρ sMin lMax batches).feasibleSet := by
  rw [parallelGenerate_eq_seqGenerate_flatten]
  exact seqGenerate_closedBall_subset_feasibleSet d θ sMin lMax hρ hρ_half hρ_sum batches.flatten

/-- Inner-hypersphere containment for sequential Algorithm 1 when `n ≥ 3`: whenever `0 ≤ ρ` and
`ρ ≤ α / 2`, the entire closed ball `Metric.closedBall (center n α) ρ` lies inside
`(seqGenerate n d α θ ρ sMin lMax draws).feasibleSet`. -/
theorem seqGenerate_closedBall_subset_feasibleSet_of_three_le {n : ℕ} (d : ℕ) {α : ℝ} (θ : ℝ)
    {ρ : ℝ} (sMin lMax : ℝ) (hn : 3 ≤ n) (hρ : 0 ≤ ρ) (hρ_half : ρ ≤ α / 2)
    (draws : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    Metric.closedBall (center n α) ρ ⊆ (seqGenerate n d α θ ρ sMin lMax draws).feasibleSet := by
  rcases (seqGenerate_sound n d α θ ρ sMin lMax draws).1 with ⟨randomCs, hcons, _, hacc⟩
  exact closedBall_subset_feasibleSet_of_accepted_of_three_le
    hn hρ hρ_half _ randomCs hcons hacc

/-- Inner-hypersphere containment for parallel Algorithm 2 when `n ≥ 3`: whenever `0 ≤ ρ` and
`ρ ≤ α / 2`, the entire closed ball `Metric.closedBall (center n α) ρ` lies inside
`(parallelGenerate n d α θ ρ sMin lMax batches).feasibleSet`. -/
theorem parallelGenerate_closedBall_subset_feasibleSet_of_three_le {n : ℕ} (d : ℕ) {α : ℝ} (θ : ℝ)
    {ρ : ℝ} (sMin lMax : ℝ) (hn : 3 ≤ n) (hρ : 0 ≤ ρ) (hρ_half : ρ ≤ α / 2)
    (batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))) :
    Metric.closedBall (center n α) ρ ⊆
      (parallelGenerate n d α θ ρ sMin lMax batches).feasibleSet := by
  rw [parallelGenerate_eq_seqGenerate_flatten]
  exact seqGenerate_closedBall_subset_feasibleSet_of_three_le
    d θ sMin lMax hn hρ hρ_half batches.flatten

/-- Unconditional pairwise dissimilarity of constraints produced by sequential Algorithm 1 for
`n ≥ 2` and `lMax ≤ √(2 - √2)`. -/
theorem seqGenerate_pairwiseDissimilar {n : ℕ} (d : ℕ) (α θ ρ sMin : ℝ) {lMax : ℝ}
    (hn : 2 ≤ n) (hl : lMax ≤ Real.sqrt (2 - Real.sqrt 2))
    (draws : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    PairwiseDissimilar lMax sMin (seqGenerate n d α θ ρ sMin lMax draws).constraints :=
  (seqGenerate_sound n d α θ ρ sMin lMax draws).2.2.2.2.1
    (supportConstraintsList_pairwiseDissimilar hn α sMin hl)

/-- Unconditional pairwise dissimilarity of constraints produced by parallel Algorithm 2 for
`n ≥ 2` and `lMax ≤ √(2 - √2)`. -/
theorem parallelGenerate_pairwiseDissimilar {n : ℕ} (d : ℕ) (α θ ρ sMin : ℝ) {lMax : ℝ}
    (hn : 2 ≤ n) (hl : lMax ≤ Real.sqrt (2 - Real.sqrt 2))
    (batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))) :
    PairwiseDissimilar lMax sMin
      (parallelGenerate n d α θ ρ sMin lMax batches).constraints := by
  rw [parallelGenerate_eq_seqGenerate_flatten]
  exact seqGenerate_pairwiseDissimilar d α θ ρ sMin hn hl batches.flatten

/-- Unique optimality for sequential Algorithm 1 when `d = 0`: for `0 < n`, `0 < α`, and
`0 < θ`, `supportMaximizer n α` is the unique optimal solution of
`seqGenerate n d α θ ρ sMin lMax draws`. -/
theorem seqGenerate_d_zero_unique_optimal {n d : ℕ} {α θ : ℝ} (ρ sMin lMax : ℝ)
    (hn : 0 < n) (hα : 0 < α) (hθ : 0 < θ) (hd : d = 0)
    (draws : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    let lp := seqGenerate n d α θ ρ sMin lMax draws
    lp.isOptimal (supportMaximizer n α) ∧ ∀ x, lp.isOptimal x → x = supportMaximizer n α := by
  intro lp
  have hcons : lp.constraints = supportConstraintsList n α :=
    (seqGenerate_sound n d α θ ρ sMin lMax draws).2.2.1 hd
  have hobj : lp.objective = objectiveVec n θ := by
    dsimp [lp]; rw [seqGenerate_def]
  have hlp : lp = ⟨supportConstraintsList n α, objectiveVec n θ⟩ :=
    LinearProgram.ext hcons hobj
  rw [hlp]
  exact support_lp_unique_optimal hn hα hθ

/-- Unique optimality for parallel Algorithm 2 when `d = 0`: for `0 < n`, `0 < α`, and `0 < θ`,
`supportMaximizer n α` is the unique optimal solution of
`parallelGenerate n d α θ ρ sMin lMax batches`. -/
theorem parallelGenerate_d_zero_unique_optimal {n d : ℕ} {α θ : ℝ} (ρ sMin lMax : ℝ)
    (hn : 0 < n) (hα : 0 < α) (hθ : 0 < θ) (hd : d = 0)
    (batches : List (List (EuclideanSpace ℝ (Fin n) × ℝ))) :
    let lp := parallelGenerate n d α θ ρ sMin lMax batches
    lp.isOptimal (supportMaximizer n α) ∧ ∀ x, lp.isOptimal x → x = supportMaximizer n α := by
  dsimp only
  rw [parallelGenerate_eq_seqGenerate_flatten]
  exact seqGenerate_d_zero_unique_optimal ρ sMin lMax hn hα hθ hd batches.flatten

end

end Papers.arxiv_2105_10384
