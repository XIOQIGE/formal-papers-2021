module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.MacroscopicMatching

import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Sequential Matching Traces, Directional Stub Counts, and Compartment Pool Identities

This module formalizes directional stub counts, macroscopic balance predicates, sequential
matching traces, and pool-count summation identities for the compartment configuration model of
Ivan Kryven and Rik Versendaal, *Giant component in the configuration model under geometric
constraints* (`arXiv:2108.04112`), under standard Lean axioms:

1. **Directional stub counts and macroscopic balance**: `directedStubCount`, involutive symmetry
   `directedStubCount_symm`, conjugation invariance
   `directedStubCount_conj_of_compartmentPreserving`, `sum_directedStubCount_le`, and
   `IsMacroBalancedMatching` with upper bound `directedStubCount_le_of_isMacroBalancedMatching`.
2. **Sequential matching traces**: `sequentialMatchingTracePMF`, pushforward identity
   `map_foldr_sequentialMatchingTracePMF`, trace support invariants `trace_support_spec`, and
   trace-sum formula `directedStubCount_foldr_of_mem_support`.
3. **Trace measure and compartment pool counts**: `poolCount`, exact sums
   `sum_pairCompCount_allowedPairFinset`, `two_mul_card_allowedPairFinset`,
   `sum_pairDirCount_allowedPairFinset`, and `allowedPairFinset_lower_bound`.

## Main declarations

- `Papers.arxiv_2108_04112.directedStubCount`,
  `Papers.arxiv_2108_04112.IsMacroBalancedMatching`
- `Papers.arxiv_2108_04112.directedStubCount_symm`,
  `Papers.arxiv_2108_04112.directedStubCount_conj_of_compartmentPreserving`,
  `Papers.arxiv_2108_04112.sum_directedStubCount_le`,
  `Papers.arxiv_2108_04112.directedStubCount_le_of_isMacroBalancedMatching`
- `Papers.arxiv_2108_04112.sequentialMatchingTracePMF`,
  `Papers.arxiv_2108_04112.map_foldr_sequentialMatchingTracePMF`,
  `Papers.arxiv_2108_04112.trace_support_spec`,
  `Papers.arxiv_2108_04112.directedStubCount_foldr_of_mem_support`
- `Papers.arxiv_2108_04112.poolCount`,
  `Papers.arxiv_2108_04112.sum_pairCompCount_allowedPairFinset`,
  `Papers.arxiv_2108_04112.two_mul_card_allowedPairFinset`,
  `Papers.arxiv_2108_04112.sum_pairDirCount_allowedPairFinset`,
  `Papers.arxiv_2108_04112.allowedPairFinset_lower_bound`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4):
- Macroscopic directional stub balance and sequential trace coupling supporting
  Sections 4.1–4.4: `directedStubCount`, `IsMacroBalancedMatching`,
  `sequentialMatchingTracePMF`, `map_foldr_sequentialMatchingTracePMF`, `poolCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04112

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Sym2

/-- Scoped discrete measurable space on finite lists so `PMF.toMeasure` applies to traces. -/
scoped instance instMeasurableSpaceList {α : Type*} : MeasurableSpace (List α) := ⊤

/-- Scoped discrete-measurability witness on `List α`. -/
scoped instance instDiscreteMeasurableSpaceList {α : Type*} :
    DiscreteMeasurableSpace (List α) := ⟨fun _ ↦ trivial⟩

/-! ### 1. Directional stub counts and macroscopic balance -/

/-- Number of matched half-edges in compartment `i` whose partner under `σ` lies in `j`. -/
def directedStubCount {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (i j : CompartmentIdx d k) : ℕ :=
  #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦
    h.1.1 = i ∧ σ h ≠ h ∧ (σ h).1.1 = j))

/-- Definitional equation for `directedStubCount`. -/
theorem directedStubCount_def {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (i j : CompartmentIdx d k) :
    directedStubCount σ i j = #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦
      h.1.1 = i ∧ σ h ≠ h ∧ (σ h).1.1 = j)) := by rfl

/-- Symmetry of directional stub counts under any involutive half-edge permutation `σ`. -/
theorem directedStubCount_symm {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    (i j : CompartmentIdx d k) : directedStubCount σ i j = directedStubCount σ j i := by
  rw [directedStubCount_def, directedStubCount_def]
  refine Finset.card_bij (fun h _ ↦ σ h) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
  · intro h hh; rcases (Finset.mem_filter.mp hh).2 with ⟨hi, hne, hj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj,
      by rw [hσ h]; exact hne.symm, by rw [hσ h]; exact hi⟩
  · intro h' hh'; rcases (Finset.mem_filter.mp hh').2 with ⟨hj, hne, hi⟩
    exact ⟨σ h', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi,
      by rw [hσ h']; exact hne.symm, by rw [hσ h']; exact hj⟩, hσ h'⟩

/-- Conjugating `σ` by a compartment-preserving half-edge permutation `π` preserves all
directional stub counts. -/
theorem directedStubCount_conj_of_compartmentPreserving {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ π : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hπ : ∀ h, (π h).1.1 = h.1.1) (i j : CompartmentIdx d k) :
    directedStubCount (π * σ * π⁻¹) i j = directedStubCount σ i j := by
  rw [directedStubCount_def, directedStubCount_def]
  have hπs : ∀ h, (π.symm h).1.1 = h.1.1 := fun h ↦ by simpa using (hπ (π.symm h)).symm
  refine Finset.card_bij (fun h _ ↦ π.symm h) ?_ (fun _ _ _ _ h ↦ π.symm.injective h) ?_
  · intro h hh; rcases (Finset.mem_filter.mp hh).2 with ⟨hi, hne, hj⟩
    change π (σ (π.symm h)) ≠ h at hne; change (π (σ (π.symm h))).1.1 = j at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hπs h).trans hi,
      fun heq ↦ hne (by simpa using congrArg π heq), ?_⟩; rwa [hπ] at hj
  · intro h hh; rcases (Finset.mem_filter.mp hh).2 with ⟨hi, hne, hj⟩
    refine ⟨π h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hπ h).trans hi, ?_, ?_⟩,
      π.symm_apply_apply h⟩
    · change π (σ (π.symm (π h))) ≠ π h
      rw [π.symm_apply_apply]; exact fun heq ↦ hne (π.injective heq)
    · change (π (σ (π.symm (π h)))).1.1 = j; rw [π.symm_apply_apply, hπ]; exact hj

/-- Total number of half-edges belonging to compartment `i` equals `2 * halfTotalDeg deg i`. -/
theorem card_halfEdge_compartment_eq {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) (i : CompartmentIdx d k) :
    (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i)) : ℝ) =
      2 * halfTotalDeg deg i := by
  have hbij : #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i)) =
      #((compartmentFinset d k m i).sigma (fun x ↦ (Finset.univ : Finset (Fin (deg x))))) :=
    Finset.card_bij (fun h _ ↦ ⟨h.1, h.2⟩)
      (fun _ hh ↦ Finset.mem_sigma.mpr ⟨mem_compartmentFinset.mpr (Finset.mem_filter.mp hh).2,
        Finset.mem_univ _⟩) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ heq)
      (fun ⟨x, t⟩ hx ↦ ⟨⟨x, t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_compartmentFinset.mp (Finset.mem_sigma.mp hx).1⟩, rfl⟩)
  have hnat : #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i)) =
      ∑ x ∈ compartmentFinset d k m i, deg x := by rw [hbij, Finset.card_sigma]; simp
  rw [halfTotalDeg_def]
  have hcast : (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i)) : ℝ) =
      ∑ x ∈ compartmentFinset d k m i, (deg x : ℝ) := by exact_mod_cast hnat
  linarith

private lemma sum_directedStubCount_eq_card_matched {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : IsAllowedPartialMatching σ) (i : CompartmentIdx d k) :
    ∑ j ∈ ProbabilityTheory.torusBall i 1, directedStubCount σ i j =
      #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i ∧ σ h ≠ h)) := by
  simp_rw [directedStubCount_def]; rw [← Finset.card_biUnion]
  · congr 1; ext h
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_torusBall_one_iff_areAllowedCompartments]
    exact ⟨fun ⟨_, _, hi, hne, _⟩ ↦ ⟨hi, hne⟩, fun ⟨hi, hne⟩ ↦
      ⟨(σ h).1.1, hi ▸ (isAllowedPartialMatching_iff.mp hσ).2 h hne, hi, hne, rfl⟩⟩
  · intro _ _ _ _ hj; exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hj ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)

/-- Total matched half-edges leaving compartment `i` under any allowed partial matching cannot
exceed the total number of half-edges `2 * halfTotalDeg deg i` in compartment `i`. -/
theorem sum_directedStubCount_le {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : IsAllowedPartialMatching σ)
    (i : CompartmentIdx d k) :
    ∑ j ∈ ProbabilityTheory.torusBall i 1, (directedStubCount σ i j : ℝ) ≤
      2 * halfTotalDeg deg i := by
  have hle : ∑ j ∈ ProbabilityTheory.torusBall i 1, directedStubCount σ i j ≤
      #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i)) := by
    rw [sum_directedStubCount_eq_card_matched hσ i]
    exact Finset.card_le_card fun _ hh ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2.1⟩
  exact (by exact_mod_cast hle :
    (∑ j ∈ ProbabilityTheory.torusBall i 1, (directedStubCount σ i j : ℝ)) ≤
      (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i)) : ℝ)).trans_eq
    (card_halfEdge_compartment_eq deg i)

/-- A maximal allowed matching `σ` is macroscopically `θ`-balanced if every allowed pair `(i, j)`
receives at least `(1 - θ) / (2 * d + 1)` of compartment `i`'s total stub count
`2 * halfTotalDeg deg i`. -/
def IsMacroBalancedMatching {d k m : ℕ} [NeZero k] (deg : CompartmentVertex d k m → ℕ)
    (θ : ℝ) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) : Prop :=
  IsMaximalAllowedMatching σ ∧ ∀ i j : CompartmentIdx d k, AreAllowedCompartments i j →
    ((1 - θ) / (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i) ≤ (directedStubCount σ i j : ℝ)

/-- Definitional equation for `IsMacroBalancedMatching`. -/
theorem isMacroBalancedMatching_def {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) (θ : ℝ) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    IsMacroBalancedMatching deg θ σ = (IsMaximalAllowedMatching σ ∧
      ∀ i j : CompartmentIdx d k, AreAllowedCompartments i j →
        ((1 - θ) / (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i) ≤
          (directedStubCount σ i j : ℝ)) := by rfl

/-- Characterization of `IsMacroBalancedMatching`. -/
@[simp, grind =]
theorem isMacroBalancedMatching_iff {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {θ : ℝ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} :
    IsMacroBalancedMatching deg θ σ ↔ IsMaximalAllowedMatching σ ∧
      ∀ i j : CompartmentIdx d k, AreAllowedCompartments i j →
        ((1 - θ) / (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i) ≤
          (directedStubCount σ i j : ℝ) := by rfl

/-- Upper directional stub-count bound deduced from macroscopic `θ`-balance when `3 ≤ k`:
no allowed neighbor receives more than `(1 + 2dθ) / (2d + 1)` of compartment `i`'s stubs. -/
theorem directedStubCount_le_of_isMacroBalancedMatching {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {θ : ℝ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hk : 3 ≤ k) (hbal : IsMacroBalancedMatching deg θ σ) {i j : CompartmentIdx d k}
    (hij : AreAllowedCompartments i j) :
    (directedStubCount σ i j : ℝ) ≤
      ((1 + 2 * (d : ℝ) * θ) / (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i) := by
  have hj_ball : j ∈ ProbabilityTheory.torusBall i 1 :=
    mem_torusBall_one_iff_areAllowedCompartments.mpr hij
  have hsum_split := (Finset.add_sum_erase (ProbabilityTheory.torusBall i 1)
    (fun r ↦ (directedStubCount σ i r : ℝ)) hj_ball).symm
  have hcard_erase : #((ProbabilityTheory.torusBall i 1).erase j) = 2 * d := by
    rw [Finset.card_erase_of_mem hj_ball, torusBall_one_card_eq hk i]; omega
  have hlow_erase :
      2 * (d : ℝ) * (((1 - θ) / (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i)) ≤
        ∑ r ∈ (ProbabilityTheory.torusBall i 1).erase j, (directedStubCount σ i r : ℝ) := by
    calc
      _ = ∑ _r ∈ (ProbabilityTheory.torusBall i 1).erase j,
            ((1 - θ) / (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i) := by
          rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := Finset.sum_le_sum fun r hr ↦ hbal.2 i r
            (mem_torusBall_one_iff_areAllowedCompartments.mp (Finset.mem_of_mem_erase hr))
  have htot := sum_directedStubCount_le (isMaximalAllowedMatching_iff.mp hbal.1).1 i
  have hB_pos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
  have halg : 2 * halfTotalDeg deg i -
        2 * (d : ℝ) * (((1 - θ) / (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i)) =
      ((1 + 2 * (d : ℝ) * θ) / (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i) := by
    field_simp [hB_pos.ne']; ring
  linarith

/-! ### 2. Sequential matching traces and directional pair counts -/

/-- Uniform sequential matching trace law on `U`: outputs the ordered list of unordered allowed
pairs `e` chosen at each step of `sequentialMatchingPMF U`. -/
noncomputable def sequentialMatchingTracePMF {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg)) :
    PMF (List (Sym2 (SimpleGraph.HalfEdge deg))) :=
  if hne : (allowedPairFinset U).Nonempty then
    (uniformFinsetPMF (allowedPairFinset U).attach hne.attach).bind fun e ↦
      (sequentialMatchingTracePMF (U.filter (· ∉ e.1))).map (fun L ↦ e.1 :: L)
  else PMF.pure []
termination_by #U
decreasing_by exact card_filter_notMem_lt_of_mem_allowedPairFinset e.2

/-- Recursive unfolding of `sequentialMatchingTracePMF U` when `allowedPairFinset U` is
nonempty. -/
theorem sequentialMatchingTracePMF_of_nonempty {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {U : Finset (SimpleGraph.HalfEdge deg)}
    (hne : (allowedPairFinset U).Nonempty) :
    sequentialMatchingTracePMF U = (uniformFinsetPMF (allowedPairFinset U) hne).bind fun e ↦
      (sequentialMatchingTracePMF (U.filter (· ∉ e))).map (fun L ↦ e :: L) := by
  rw [sequentialMatchingTracePMF]; split_ifs
  let emb : {x // x ∈ allowedPairFinset U} ↪ Sym2 (SimpleGraph.HalfEdge deg) :=
    Function.Embedding.subtype _
  have hunif : (uniformFinsetPMF (allowedPairFinset U).attach hne.attach).map emb =
      uniformFinsetPMF (allowedPairFinset U) hne := by
    rw [map_embedding_uniformFinsetPMF]; ext x
    simp [uniformFinsetPMF_apply, show (allowedPairFinset U).attach.map emb =
      allowedPairFinset U from Finset.attach_map_val]
  rw [← hunif, PMF.bind_map]; rfl

/-- Base unfolding of `sequentialMatchingTracePMF U` when `allowedPairFinset U` is empty. -/
theorem sequentialMatchingTracePMF_of_not_nonempty {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {U : Finset (SimpleGraph.HalfEdge deg)}
    (h : ¬ (allowedPairFinset U).Nonempty) : sequentialMatchingTracePMF U = PMF.pure [] := by
  rw [sequentialMatchingTracePMF]; split_ifs; rfl

/-- Folding a matching trace via `List.foldr (fun e τ ↦ sym2Swap e * τ) 1` pushes
`sequentialMatchingTracePMF U` forward to `sequentialMatchingPMF U`. -/
theorem map_foldr_sequentialMatchingTracePMF {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg)) :
    (sequentialMatchingTracePMF U).map (List.foldr (fun e τ ↦ sym2Swap e * τ) 1) =
      sequentialMatchingPMF U := by
  let fold : List (Sym2 (SimpleGraph.HalfEdge deg)) → Equiv.Perm (SimpleGraph.HalfEdge deg) :=
    List.foldr (fun e τ ↦ sym2Swap e * τ) 1
  have haux : ∀ (n : ℕ) (V : Finset (SimpleGraph.HalfEdge deg)), #V = n →
      (sequentialMatchingTracePMF V).map fold = sequentialMatchingPMF V := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V hcard; by_cases hne : (allowedPairFinset V).Nonempty
      · rw [sequentialMatchingTracePMF_of_nonempty hne,
          sequentialMatchingPMF_of_nonempty hne, PMF.map_bind]
        ext σ; simp only [PMF.bind_apply]; refine tsum_congr fun e ↦ ?_
        by_cases he : e ∈ allowedPairFinset V
        · congr 1
          have hlt : #(V.filter (· ∉ e)) < n :=
            hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he
          rw [PMF.map_comp,
            show fold ∘ (fun L ↦ e :: L) = (fun τ ↦ sym2Swap e * τ) ∘ fold from rfl,
            ← PMF.map_comp fold _ (fun τ ↦ sym2Swap e * τ), ih _ hlt _ rfl]
        · simp [uniformFinsetPMF_apply, he]
      · rw [sequentialMatchingTracePMF_of_not_nonempty hne,
          sequentialMatchingPMF_of_not_nonempty hne, PMF.pure_map]; rfl
  exact haux #U U rfl

/-- Contribution of an unordered half-edge pair `e` to `directedStubCount · i j`. -/
def pairDirCount {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (e : Sym2 (SimpleGraph.HalfEdge deg)) (i j : CompartmentIdx d k) : ℕ :=
  Sym2.lift ⟨fun a b ↦
    (if a.1.1 = i ∧ b.1.1 = j then 1 else 0) + (if b.1.1 = i ∧ a.1.1 = j then 1 else 0),
    fun _ _ ↦ Nat.add_comm _ _⟩ e

/-- Evaluation of `pairDirCount` on an unordered pair `s(a, b)`. -/
@[simp, grind =]
theorem pairDirCount_mk {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (a b : SimpleGraph.HalfEdge deg) (i j : CompartmentIdx d k) :
    pairDirCount s(a, b) i j = (if a.1.1 = i ∧ b.1.1 = j then 1 else 0) +
      (if b.1.1 = i ∧ a.1.1 = j then 1 else 0) := by rw [pairDirCount, Sym2.lift_mk]

/-- Number of endpoints of an unordered half-edge pair `e` lying in compartment `i`. -/
def pairCompCount {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (e : Sym2 (SimpleGraph.HalfEdge deg)) (i : CompartmentIdx d k) : ℕ :=
  Sym2.lift ⟨fun a b ↦ (if a.1.1 = i then 1 else 0) + (if b.1.1 = i then 1 else 0),
    fun _ _ ↦ Nat.add_comm _ _⟩ e

/-- Evaluation of `pairCompCount` on an unordered pair `s(a, b)`. -/
@[simp, grind =]
theorem pairCompCount_mk {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (a b : SimpleGraph.HalfEdge deg) (i : CompartmentIdx d k) :
    pairCompCount s(a, b) i =
      (if a.1.1 = i then 1 else 0) + (if b.1.1 = i then 1 else 0) := by
  rw [pairCompCount, Sym2.lift_mk]

private lemma card_filter_mem_sym2 {α : Type*} [DecidableEq α] (U : Finset α)
    (P : α → Prop) [DecidablePred P] {a b : α} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    #((U.filter P).filter (· ∈ s(a, b))) = (if P a then 1 else 0) + (if P b then 1 else 0) := by
  have hset : (U.filter P).filter (· ∈ s(a, b)) =
      (if P a then ({a} : Finset α) else ∅) ∪ (if P b then {b} else ∅) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, Sym2.mem_iff]; constructor
    · rintro ⟨⟨_, hPx⟩, rfl | rfl⟩ <;> [left; right] <;> simp [hPx]
    · rintro (h | h) <;> split_ifs at h with hP
      · rcases Finset.mem_singleton.mp h with rfl; exact ⟨⟨ha, hP⟩, Or.inl rfl⟩
      · simp at h
      · rcases Finset.mem_singleton.mp h with rfl; exact ⟨⟨hb, hP⟩, Or.inr rfl⟩
      · simp at h
  rw [hset]; by_cases hPa : P a <;> by_cases hPb : P b <;> simp [hPa, hPb, hab]

private lemma poolCount_eq_add_pairCompCount_filter {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {U : Finset (SimpleGraph.HalfEdge deg)}
    {a b : SimpleGraph.HalfEdge deg} (haU : a ∈ U) (hbU : b ∈ U) (hne : a ≠ b)
    (i : CompartmentIdx d k) :
    #(U.filter (fun h ↦ h.1.1 = i)) =
      #((U.filter (· ∉ s(a, b))).filter (fun h ↦ h.1.1 = i)) + pairCompCount s(a, b) i := by
  rw [← Finset.card_filter_add_card_filter_not (s := U.filter (fun h ↦ h.1.1 = i)) (· ∉ s(a, b))]
  congr 1
  · congr 1; ext h; simp [Finset.mem_filter]; tauto
  · simp_rw [not_not]
    exact (card_filter_mem_sym2 U (fun h ↦ h.1.1 = i) haU hbU hne).trans
      (pairCompCount_mk a b i).symm

/-- Structural invariants satisfied by every trace `L` in the support of
`sequentialMatchingTracePMF U`: involutivity and support restriction of the folded permutation,
exact directional stub count decomposition, and upper/lower compartment endpoint bounds. -/
theorem trace_support_spec {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} :
    ∀ (n : ℕ) (U : Finset (SimpleGraph.HalfEdge deg)), #U = n →
      ∀ {L : List (Sym2 (SimpleGraph.HalfEdge deg))},
        L ∈ (sequentialMatchingTracePMF U).support →
          let σ := L.foldr (fun e τ ↦ sym2Swap e * τ) 1
          Function.Involutive σ ∧ (∀ h, h ∉ U → σ h = h) ∧
            (∀ i j, #(U.filter (fun h ↦ h.1.1 = i ∧ σ h ≠ h ∧ (σ h).1.1 = j)) =
              (L.map (fun e ↦ pairDirCount e i j)).sum) ∧
            (∀ i, (L.map (fun e ↦ pairCompCount e i)).sum ≤ #(U.filter (fun h ↦ h.1.1 = i))) ∧
            (∀ i, #(U.filter (fun h ↦ h.1.1 = i)) - 1 ≤
              (L.map (fun e ↦ pairCompCount e i)).sum) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hcard L hL; by_cases hne : (allowedPairFinset U).Nonempty
    · rw [sequentialMatchingTracePMF_of_nonempty hne, PMF.mem_support_bind_iff] at hL
      rcases hL with ⟨e, he_supp, hL_map⟩
      have he := (mem_support_uniformFinsetPMF hne).mp he_supp
      rw [PMF.mem_support_map_iff] at hL_map; rcases hL_map with ⟨L', hL', rfl⟩
      let U' := U.filter (· ∉ e)
      have hlt : #U' < n := hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he
      obtain ⟨hτ_inv, hτ_fix, hτ_dir, hτ_le, hτ_ge⟩ := ih #U' hlt U' rfl hL'
      let τ := L'.foldr (fun e τ ↦ sym2Swap e * τ) 1
      rcases mem_allowedPairFinset.mp he with ⟨a, haU, b, hbU, hab, rfl⟩
      have hne_ab : a ≠ b := (areAllowedHalfEdges_iff.mp hab).1
      have ha_fix : τ a = a := hτ_fix a (by simp [U'])
      have hb_fix : τ b = b := hτ_fix b (by simp [U'])
      have hτ_out : ∀ x, x ∉ s(a, b) → τ x ∉ s(a, b) := fun x hx hmem ↦ by
        rcases Sym2.mem_iff.mp hmem with h | h <;> have h' := congrArg τ h
        · rw [hτ_inv x, ha_fix] at h'; exact hx (Sym2.mem_iff.mpr (Or.inl h'))
        · rw [hτ_inv x, hb_fix] at h'; exact hx (Sym2.mem_iff.mpr (Or.inr h'))
      have hact_a : (sym2Swap s(a, b) * τ) a = b := by simp [ha_fix]
      have hact_b : (sym2Swap s(a, b) * τ) b = a := by simp [hb_fix]
      have hact_out : ∀ x, x ∉ s(a, b) → (sym2Swap s(a, b) * τ) x = τ x :=
        fun x hx ↦ sym2Swap_apply_of_notMem (hτ_out x hx)
      have hpool := poolCount_eq_add_pairCompCount_filter haU hbU hne_ab
      refine ⟨fun x ↦ ?_, fun x hxU ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [List.foldr_cons]; change (sym2Swap s(a, b) * τ) ((sym2Swap s(a, b) * τ) x) = x
        by_cases hx : x ∈ s(a, b)
        · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [rw [hact_a, hact_b]; rw [hact_b, hact_a]]
        · rw [hact_out x hx, hact_out (τ x) (hτ_out x hx), hτ_inv x]
      · simp only [List.foldr_cons]; change (sym2Swap s(a, b) * τ) x = x
        have hxe : x ∉ s(a, b) := by
          rw [Sym2.mem_iff, not_or]; exact ⟨fun h ↦ hxU (h ▸ haU), fun h ↦ hxU (h ▸ hbU)⟩
        rw [hact_out x hxe]; exact hτ_fix x (by simp [U', hxU])
      · simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        let P : SimpleGraph.HalfEdge deg → Prop := fun h ↦
          h.1.1 = i ∧ (sym2Swap s(a, b) * τ) h ≠ h ∧ ((sym2Swap s(a, b) * τ) h).1.1 = j
        change
          #(U.filter P) = pairDirCount s(a, b) i j + (L'.map (fun e ↦ pairDirCount e i j)).sum
        rw [← Finset.card_filter_add_card_filter_not (s := U.filter P) (· ∈ s(a, b))]
        have hS_in : #((U.filter P).filter (· ∈ s(a, b))) = pairDirCount s(a, b) i j := by
          rw [card_filter_mem_sym2 U P haU hbU hne_ab, pairDirCount_mk]
          have hPa : P a ↔ a.1.1 = i ∧ b.1.1 = j := by
            dsimp only [P]; rw [hact_a]; simp [hne_ab.symm]
          have hPb : P b ↔ b.1.1 = i ∧ a.1.1 = j := by
            dsimp only [P]; rw [hact_b]; simp [hne_ab]
          simp only [hPa, hPb]
        have hS_out : (U.filter P).filter (· ∉ s(a, b)) =
            U'.filter (fun h ↦ h.1.1 = i ∧ τ h ≠ h ∧ (τ h).1.1 = j) := by
          ext h; simp only [P, U', Finset.mem_filter]; constructor
          · rintro ⟨⟨hhU, hi, hne, hj⟩, hhe⟩
            rw [hact_out h hhe] at hne hj; exact ⟨⟨hhU, hhe⟩, hi, hne, hj⟩
          · rintro ⟨⟨hhU, hhe⟩, hi, hne, hj⟩
            refine ⟨⟨hhU, hi, ?_, ?_⟩, hhe⟩ <;> rwa [hact_out h hhe]
        rw [hS_in, hS_out, hτ_dir]
      · simp only [List.map_cons, List.sum_cons]
        have h1 := hτ_le i; have h2 := hpool i; dsimp only [U', τ] at h1 h2; omega
      · simp only [List.map_cons, List.sum_cons]
        have h1 := hτ_ge i; have h2 := hpool i; dsimp only [U', τ] at h1 h2; omega
    · rw [sequentialMatchingTracePMF_of_not_nonempty hne, PMF.mem_support_pure_iff] at hL
      subst hL
      refine ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun i j ↦ by simp, fun i ↦ by simp, fun i ↦ ?_⟩
      have hle1 : #(U.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i)) ≤ 1 := by
        refine Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ ↦ ?_
        by_contra hne12; rw [Finset.mem_filter] at hh₁ hh₂
        exact hne ⟨s(h₁, h₂), mk_mem_allowedPairFinset.mpr ⟨hh₁.1, hh₂.1,
          areAllowedHalfEdges_iff.mpr ⟨hne12,
            by rw [hh₁.2, hh₂.2]; exact areAllowedCompartments_refl i⟩⟩⟩
      simp; omega

/-- Along any trace `L` in the support of `sequentialMatchingTracePMF Finset.univ`,
`directedStubCount` of the folded matching equals the sum of `pairDirCount` over `L`. -/
theorem directedStubCount_foldr_of_mem_support {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {L : List (Sym2 (SimpleGraph.HalfEdge deg))}
    (hL : L ∈ (sequentialMatchingTracePMF
        (Finset.univ : Finset (SimpleGraph.HalfEdge deg))).support)
    (i j : CompartmentIdx d k) :
    directedStubCount (L.foldr (fun e τ ↦ sym2Swap e * τ) 1) i j =
      (L.map (fun e ↦ pairDirCount e i j)).sum := by
  simpa [directedStubCount_def] using
    (trace_support_spec #Finset.univ Finset.univ rfl hL).2.2.1 i j

/-! ### 3. Trace measure helpers and compartment pool counts -/

/-- Recursive expansion of the real measure under `sequentialMatchingTracePMF U` when
`allowedPairFinset U` is nonempty. -/
theorem sequentialMatchingTracePMF_real_of_nonempty {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {U : Finset (SimpleGraph.HalfEdge deg)}
    (hne : (allowedPairFinset U).Nonempty)
    (S : Set (List (Sym2 (SimpleGraph.HalfEdge deg)))) :
    (sequentialMatchingTracePMF U).toMeasure.real S =
      (#(allowedPairFinset U) : ℝ)⁻¹ * ∑ e ∈ allowedPairFinset U,
        (sequentialMatchingTracePMF (U.filter (· ∉ e))).toMeasure.real
          ((fun L ↦ e :: L) ⁻¹' S) := by
  rw [Measure.real, sequentialMatchingTracePMF_of_nonempty hne,
    PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]
  have htsum : ∑' e : Sym2 (SimpleGraph.HalfEdge deg),
      uniformFinsetPMF (allowedPairFinset U) hne e *
        ((sequentialMatchingTracePMF (U.filter (· ∉ e))).map (fun L ↦ e :: L)).toMeasure S =
      ∑ e ∈ allowedPairFinset U, (#(allowedPairFinset U) : ℝ≥0∞)⁻¹ *
        (sequentialMatchingTracePMF (U.filter (· ∉ e))).toMeasure ((fun L ↦ e :: L) ⁻¹' S) := by
    rw [tsum_eq_sum (s := allowedPairFinset U)]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [uniformFinsetPMF_apply, ite_eq_left_iff.mpr fun h ↦ (h he).elim,
        ← PMF.toMeasure_map _ _ Measurable.of_discrete,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    · intro e he; simp [uniformFinsetPMF_apply, he]
  rw [htsum, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl

/-- Any event has real probability at most `1` under `p.toMeasure`. -/
theorem trace_pmf_measureReal_le_one {α : Type*} [MeasurableSpace α] (p : PMF α)
    (A : Set α) : p.toMeasure.real A ≤ 1 := by
  have : IsProbabilityMeasure p.toMeasure := inferInstance
  exact (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ

/-- Support-restricted monotonicity of `p.toMeasure.real`. -/
theorem trace_pmf_measureReal_mono_support {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) {A B : Set α}
    (h : ∀ x ∈ p.support, x ∈ A → x ∈ B) : p.toMeasure.real A ≤ p.toMeasure.real B := by
  refine ENNReal.toReal_mono (measure_ne_top p.toMeasure B) ?_
  simp only [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ p.support
  · by_cases hA : x ∈ A
    · simp [Set.indicator_of_mem hA, Set.indicator_of_mem (h x hx hA)]
    · simp [Set.indicator_of_notMem hA]
  · rw [PMF.mem_support_iff, not_not] at hx
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hx, hA, hB]

/-- Quadratic upper bound `exp x ≤ 1 + x + x^2` for `|x| ≤ 1`. -/
theorem exp_le_one_add_add_sq' {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have hexp := Real.exp_le_one_add_add_sq_div_of_le (c := 1) (abs_le.mp hx).2 zero_le_one
    (by norm_num)
  norm_num at hexp; nlinarith [sq_nonneg x]

/-- Number of remaining half-edges in pool `U` belonging to compartment `c`. -/
def poolCount {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (U : Finset (SimpleGraph.HalfEdge deg)) (c : CompartmentIdx d k) : ℕ :=
  #(U.filter (fun h ↦ h.1.1 = c))

/-- Definitional equation for `poolCount`. -/
theorem poolCount_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (U : Finset (SimpleGraph.HalfEdge deg)) (c : CompartmentIdx d k) :
    poolCount U c = #(U.filter (fun h ↦ h.1.1 = c)) := by rfl

/-- In `Finset.univ`, `poolCount Finset.univ i` equals `2 * halfTotalDeg deg i`. -/
theorem poolCount_univ_eq {d k m : ℕ} [NeZero k] (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) :
    (poolCount (Finset.univ : Finset (SimpleGraph.HalfEdge deg)) i : ℝ) =
      2 * halfTotalDeg deg i := by
  rw [poolCount_def]; exact card_halfEdge_compartment_eq deg i

/-- Compartment pool counts partition `#U`. -/
theorem sum_poolCount {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (U : Finset (SimpleGraph.HalfEdge deg)) : ∑ c : CompartmentIdx d k, poolCount U c = #U := by
  simp_rw [poolCount_def]; rw [← Finset.card_biUnion]
  · congr 1; ext h; simp
  · intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Removing an allowed pair `e` decreases compartment `c`'s pool count by `pairCompCount e c`. -/
theorem poolCount_eq_add_pairCompCount {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {U : Finset (SimpleGraph.HalfEdge deg)} {e : Sym2 (SimpleGraph.HalfEdge deg)}
    (he : e ∈ allowedPairFinset U) (c : CompartmentIdx d k) :
    poolCount U c = poolCount (U.filter (· ∉ e)) c + pairCompCount e c := by
  rcases mem_allowedPairFinset.mp he with ⟨a, haU, b, hbU, hab, rfl⟩
  exact poolCount_eq_add_pairCompCount_filter haU hbU (areAllowedHalfEdges_iff.mp hab).1 c

/-- Removing an allowed pair `e` removes exactly two half-edges from `U`. -/
theorem card_filter_notMem_eq_sub_two {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {U : Finset (SimpleGraph.HalfEdge deg)} {e : Sym2 (SimpleGraph.HalfEdge deg)}
    (he : e ∈ allowedPairFinset U) : #(U.filter (· ∉ e)) + 2 = #U := by
  rcases mem_allowedPairFinset.mp he with ⟨a, haU, b, hbU, hab, rfl⟩
  rw [← Finset.card_filter_add_card_filter_not (s := U) (· ∉ s(a, b))]; congr 1
  have hset : U.filter (fun x ↦ ¬ x ∉ s(a, b)) = {a, b} := by
    ext x; simp only [not_not, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
  rw [hset, Finset.card_pair (areAllowedHalfEdges_iff.mp hab).1]

private def orderedAllowedPairs {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (U : Finset (SimpleGraph.HalfEdge deg)) :
    Finset (SimpleGraph.HalfEdge deg × SimpleGraph.HalfEdge deg) :=
  (U ×ˢ U).filter (fun p ↦ AreAllowedHalfEdges p.1 p.2)

private lemma sum_allowedPairFinset_symm_add {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg))
    (g : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg → ℝ) :
    ∑ e ∈ allowedPairFinset U,
        Sym2.lift ⟨fun a b ↦ g a b + g b a, fun _ _ ↦ add_comm _ _⟩ e =
      ∑ h₁ ∈ U, ∑ h₂ ∈ U, if AreAllowedHalfEdges h₁ h₂ then g h₁ h₂ else 0 := by
  have h2 : ∑ p ∈ orderedAllowedPairs U, (g p.1 p.2 + g p.2 p.1) =
      2 * ∑ e ∈ allowedPairFinset U,
        Sym2.lift ⟨fun a b ↦ g a b + g b a, fun _ _ ↦ add_comm _ _⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ s(p.1, p.2))
      (s := orderedAllowedPairs U) (t := allowedPairFinset U) (fun _ hp ↦ by
        rw [orderedAllowedPairs, Finset.mem_filter, Finset.mem_product] at hp
        exact mk_mem_allowedPairFinset.mpr ⟨hp.1.1, hp.1.2, hp.2⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases mem_allowedPairFinset.mp he with ⟨a, haU, b, hbU, hab, rfl⟩
    have hfib : (orderedAllowedPairs U).filter (fun p ↦ s(p.1, p.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩; simp only [orderedAllowedPairs, Finset.mem_filter, Finset.mem_product,
        Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h ↦ h.2, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        [exact ⟨⟨⟨haU, hbU⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩;
         exact ⟨⟨⟨hbU, haU⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩]⟩
    rw [hfib, Finset.sum_pair (by simp [(areAllowedHalfEdges_iff.mp hab).1]), Sym2.lift_mk]; ring
  have hsym :
      ∑ p ∈ orderedAllowedPairs U, g p.2 p.1 = ∑ p ∈ orderedAllowedPairs U, g p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ (fun _ _ _ _ h ↦ Prod.ext
      (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [orderedAllowedPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p hp
      rw [orderedAllowedPairs, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩,
        hp.2.symm⟩, rfl⟩
  have hswap : ∑ p ∈ orderedAllowedPairs U, (g p.1 p.2 + g p.2 p.1) =
      2 * ∑ p ∈ orderedAllowedPairs U, g p.1 p.2 := by rw [Finset.sum_add_distrib, hsym]; ring
  have hord : ∑ p ∈ orderedAllowedPairs U, g p.1 p.2 =
      ∑ h₁ ∈ U, ∑ h₂ ∈ U, if AreAllowedHalfEdges h₁ h₂ then g h₁ h₂ else 0 := by
    rw [orderedAllowedPairs, Finset.sum_filter, Finset.sum_product]
  linarith

private lemma card_filter_ball_eq_sum_poolCount {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg))
    (c : CompartmentIdx d k) :
    #(U.filter (fun h ↦ AreAllowedCompartments c h.1.1)) =
      ∑ r ∈ ProbabilityTheory.torusBall c 1, poolCount U r := by
  simp_rw [poolCount_def]; rw [← Finset.card_biUnion]
  · congr 1; ext h
    simp only [Finset.mem_filter, Finset.mem_biUnion,
      mem_torusBall_one_iff_areAllowedCompartments]
    exact ⟨fun ⟨hhU, hall⟩ ↦ ⟨h.1.1, hall, hhU, rfl⟩, fun ⟨_, hr, hhU, heq⟩ ↦ ⟨hhU, heq ▸ hr⟩⟩
  · intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Exact sum of `pairCompCount e c` over all allowed pairs `e ∈ allowedPairFinset U`. -/
theorem sum_pairCompCount_allowedPairFinset {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg))
    (c : CompartmentIdx d k) :
    ∑ e ∈ allowedPairFinset U, (pairCompCount e c : ℝ) = (poolCount U c : ℝ) *
      ((∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ)) - 1) := by
  have hsym := sum_allowedPairFinset_symm_add U (fun a _ ↦ if a.1.1 = c then (1 : ℝ) else 0)
  have hlhs : ∑ e ∈ allowedPairFinset U, (pairCompCount e c : ℝ) = ∑ e ∈ allowedPairFinset U,
      Sym2.lift ⟨fun a b ↦ (if a.1.1 = c then (1 : ℝ) else 0) +
        (if b.1.1 = c then 1 else 0), fun _ _ ↦ add_comm _ _⟩ e :=
    Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ a b => simp
  rw [hlhs, hsym]
  have hinner : ∀ h₁ ∈ U, (∑ h₂ ∈ U, if AreAllowedHalfEdges h₁ h₂ then
      if h₁.1.1 = c then (1 : ℝ) else 0 else 0) = if h₁.1.1 = c then
        (∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ)) - 1 else 0 := by
    intro h₁ hh₁; by_cases hc : h₁.1.1 = c
    · simp only [hc, ↓reduceIte, Finset.sum_boole]
      have hfilt : U.filter (fun h₂ ↦ AreAllowedHalfEdges h₁ h₂) =
          (U.filter (fun h₂ ↦ AreAllowedCompartments c h₂.1.1)).erase h₁ := by
        ext h₂; simp only [Finset.mem_filter, Finset.mem_erase, areAllowedHalfEdges_iff, hc]
        tauto
      have hm : h₁ ∈ U.filter (fun h₂ ↦ AreAllowedCompartments c h₂.1.1) :=
        Finset.mem_filter.mpr ⟨hh₁, hc ▸ areAllowedCompartments_refl c⟩
      rw [hfilt, Finset.card_erase_of_mem hm, Nat.cast_sub (Finset.card_pos.mpr ⟨h₁, hm⟩),
        Nat.cast_one, card_filter_ball_eq_sum_poolCount]; push_cast; rfl
    · simp [hc]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

/-- Exact formula for `2 * #(allowedPairFinset U)` in terms of compartment pool counts. -/
theorem two_mul_card_allowedPairFinset {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg)) :
    2 * (#(allowedPairFinset U) : ℝ) = ∑ c : CompartmentIdx d k, (poolCount U c : ℝ) *
      ((∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ)) - 1) := by
  simp_rw [← sum_pairCompCount_allowedPairFinset]; rw [Finset.sum_comm]
  have h2 : ∀ e ∈ allowedPairFinset U,
      ∑ c : CompartmentIdx d k, (pairCompCount e c : ℝ) = 2 := fun e _ ↦ by
    induction e using Sym2.ind with | _ a b =>
      simp only [pairCompCount_mk]; push_cast
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; norm_num
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; ring

/-- Exact sum of `pairDirCount e i j` over all allowed pairs `e ∈ allowedPairFinset U` for an
allowed compartment pair `(i, j)`. -/
theorem sum_pairDirCount_allowedPairFinset {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg))
    {i j : CompartmentIdx d k} (hij : AreAllowedCompartments i j) :
    ∑ e ∈ allowedPairFinset U, (pairDirCount e i j : ℝ) =
      if i = j then (poolCount U i : ℝ) * ((poolCount U i : ℝ) - 1)
      else (poolCount U i : ℝ) * (poolCount U j : ℝ) := by
  have hsym := sum_allowedPairFinset_symm_add U
    (fun a b ↦ if a.1.1 = i ∧ b.1.1 = j then (1 : ℝ) else 0)
  have hlhs : ∑ e ∈ allowedPairFinset U, (pairDirCount e i j : ℝ) = ∑ e ∈ allowedPairFinset U,
      Sym2.lift ⟨fun a b ↦ (if a.1.1 = i ∧ b.1.1 = j then (1 : ℝ) else 0) +
        (if b.1.1 = i ∧ a.1.1 = j then 1 else 0), fun _ _ ↦ add_comm _ _⟩ e :=
    Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ a b => simp
  rw [hlhs, hsym]; split_ifs with heq
  · subst heq
    have hinner : ∀ h₁ ∈ U, (∑ h₂ ∈ U, if AreAllowedHalfEdges h₁ h₂ then
        if h₁.1.1 = i ∧ h₂.1.1 = i then (1 : ℝ) else 0 else 0) =
        if h₁.1.1 = i then ((poolCount U i : ℝ) - 1) else 0 := by
      intro h₁ hh₁; by_cases hc : h₁.1.1 = i
      · simp only [hc, true_and, ↓reduceIte]
        have hite : ∀ h₂,
            (if AreAllowedHalfEdges h₁ h₂ then if h₂.1.1 = i then (1 : ℝ) else 0 else 0) =
              if AreAllowedHalfEdges h₁ h₂ ∧ h₂.1.1 = i then 1 else 0 := fun _ ↦ by
          split_ifs <;> tauto
        simp_rw [hite, Finset.sum_boole]
        have hfilt : U.filter (fun h₂ ↦ AreAllowedHalfEdges h₁ h₂ ∧ h₂.1.1 = i) =
            (U.filter (fun h₂ ↦ h₂.1.1 = i)).erase h₁ := by
          ext h₂; simp only [Finset.mem_filter, Finset.mem_erase, areAllowedHalfEdges_iff, hc]
          exact ⟨fun ⟨h2U, ⟨hne, _⟩, h2i⟩ ↦ ⟨hne.symm, h2U, h2i⟩,
            fun ⟨hne, h2U, h2i⟩ ↦ ⟨h2U, ⟨hne.symm, h2i ▸ areAllowedCompartments_refl i⟩, h2i⟩⟩
        have hm : h₁ ∈ U.filter (fun h₂ ↦ h₂.1.1 = i) := Finset.mem_filter.mpr ⟨hh₁, hc⟩
        rw [hfilt, Finset.card_erase_of_mem hm, Nat.cast_sub (Finset.card_pos.mpr ⟨h₁, hm⟩),
          Nat.cast_one]; rfl
      · simp [hc]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  · have hinner : ∀ h₁ ∈ U, (∑ h₂ ∈ U, if AreAllowedHalfEdges h₁ h₂ then
        if h₁.1.1 = i ∧ h₂.1.1 = j then (1 : ℝ) else 0 else 0) =
        if h₁.1.1 = i then (poolCount U j : ℝ) else 0 := by
      intro h₁ _; by_cases hc : h₁.1.1 = i
      · simp only [hc, true_and, ↓reduceIte]
        have hite : ∀ h₂,
            (if AreAllowedHalfEdges h₁ h₂ then if h₂.1.1 = j then (1 : ℝ) else 0 else 0) =
              if AreAllowedHalfEdges h₁ h₂ ∧ h₂.1.1 = j then 1 else 0 := fun _ ↦ by
          split_ifs <;> tauto
        simp_rw [hite, Finset.sum_boole]
        have hfilt : U.filter (fun h₂ ↦ AreAllowedHalfEdges h₁ h₂ ∧ h₂.1.1 = j) =
            U.filter (fun h₂ ↦ h₂.1.1 = j) := by
          ext h₂; simp only [Finset.mem_filter, areAllowedHalfEdges_iff, hc]
          exact ⟨fun ⟨h2U, _, h2j⟩ ↦ ⟨h2U, h2j⟩, fun ⟨h2U, h2j⟩ ↦ ⟨h2U,
            ⟨fun h12 ↦ heq (hc.symm.trans (h12 ▸ h2j)), h2j ▸ hij⟩, h2j⟩⟩
        rw [hfilt]; rfl
      · simp [hc]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

/-- Lower bound on `#(allowedPairFinset U)` and nonemptiness when every compartment pool deviates
from `#U / k^d` by at most `M0 ≤ (#U / k^d) / 4` and `#U / k^d ≥ 4`. -/
theorem allowedPairFinset_lower_bound {d k m : ℕ} [NeZero k] (hk : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg))
    (M0 : ℝ) (hu_ge : 4 ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ))
    (hM0 : M0 ≤ ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) / 4)
    (hdev : ∀ c : CompartmentIdx d k, |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)| ≤ M0) :
    ((k ^ d : ℕ) : ℝ) * (2 * (d : ℝ) + 1) * ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) ^ 2 / 8 ≤
        (#(allowedPairFinset U) : ℝ) ∧ (allowedPairFinset U).Nonempty := by
  let K : ℝ := ((k ^ d : ℕ) : ℝ); let B : ℝ := 2 * (d : ℝ) + 1; let ubar : ℝ := (#U : ℝ) / K
  have hB1 : 1 ≤ B := by simp only [B]; linarith [show (0 : ℝ) ≤ d by positivity]
  have hK_pos : 0 < K := Nat.cast_pos.mpr (pow_pos (NeZero.pos k) d)
  have hterm : ∀ c : CompartmentIdx d k, (1 / 4 : ℝ) * B * ubar ^ 2 ≤ (poolCount U c : ℝ) *
      ((∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ)) - 1) := by
    intro c
    have huc : (3 / 4 : ℝ) * ubar ≤ (poolCount U c : ℝ) := by linarith [(abs_le.mp (hdev c)).1]
    have hcard : (#(ProbabilityTheory.torusBall c 1) : ℝ) = B := by
      simp only [B]; exact_mod_cast torusBall_one_card_eq hk c
    have hball_sum : (3 / 4 : ℝ) * B * ubar ≤
        ∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ) :=
      calc _ = ∑ _r ∈ ProbabilityTheory.torusBall c 1, (3 / 4 : ℝ) * ubar := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        _ ≤ _ := Finset.sum_le_sum fun r _ ↦ by linarith [(abs_le.mp (hdev r)).1]
    have hsub1 : (1 / 2 : ℝ) * B * ubar ≤
        (∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ)) - 1 := by nlinarith
    have hmul := mul_le_mul huc hsub1 (by positivity) (Nat.cast_nonneg _)
    nlinarith [sq_nonneg ubar]
  have hsum : (1 / 4 : ℝ) * K * B * ubar ^ 2 ≤ 2 * (#(allowedPairFinset U) : ℝ) := by
    rw [two_mul_card_allowedPairFinset]
    calc _ = ∑ _c : CompartmentIdx d k, (1 / 4 : ℝ) * B * ubar ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, card_compartmentIdx, nsmul_eq_mul]
            simp only [K]; push_cast; ring
        _ ≤ _ := Finset.sum_le_sum fun c _ ↦ hterm c
  have hW_pos : (0 : ℝ) < (#(allowedPairFinset U) : ℝ) := by
    have : 0 < (1 / 4 : ℝ) * K * B * ubar ^ 2 := by positivity
    linarith
  exact ⟨by linarith, Finset.card_pos.mp (Nat.cast_pos.mp hW_pos)⟩

end Papers.arxiv_2108_04112
