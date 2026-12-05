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

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.Distributions.CountConvergence
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2108_04112.Defs

/-!
# Compartment Configuration Model Law, Degree Convergence, and Two-Stage Extinction Threshold

This module formalizes the sequential random matching construction, uniform compartmentwise degree
convergence, uniform subset-degree integrability, and two-stage Galton-Watson extinction threshold
of Section 2 (``) of Ivan Kryven and Rik Versendaal, *Giant component in the
configuration model under geometric constraints* (`arXiv:2108.04112`), under standard Lean axioms:

1. **Sequential uniform allowed-pair construction**: the finite allowed-pair set
   `allowedPairFinset`, the recursive uniform matching law `sequentialMatchingPMF` and full-graph
   law `compartmentModelPMF` / `compartmentModelMeasure`, support maximality
   `isMaximalAllowedMatching_of_mem_support_compartmentModelPMF`, and intra-compartment stub
   exchangeability `compartmentModelPMF_conj_of_compartmentPreserving`.
2. **Uniform compartmentwise degree convergence and uniform subset-degree control**:
   empirical compartment degree counts `degCount`, half-total compartment degrees `halfTotalDeg`,
   uniform empirical degree convergence `ConvergentDegreeSeq`, and uniform subset-degree
   integrability `exists_subset_deg_sum_le_of_convergentDegreeSeq`.
3. **Shifted size-biased offspring and two-stage Galton-Watson extinction**:
   first-moment and supercriticality theorems for the canonical shifted size-biased distribution
   `ProbabilityTheory.shiftedNatSizeBias D`, the two-stage extinction probability
   `twoStageExtinctionProb D` with `twoStageExtinctionProb_mem_Ico`, and the survival bridge
   `gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay_eq` to
   `ProbabilityTheory.gwTwoStageTreeMeasure`.

## Main declarations

- `Papers.arxiv_2108_04112.allowedPairFinset`, `Papers.arxiv_2108_04112.sequentialMatchingPMF`,
  `Papers.arxiv_2108_04112.compartmentModelPMF`,
  `Papers.arxiv_2108_04112.compartmentModelMeasure`,
  `Papers.arxiv_2108_04112.isMaximalAllowedMatching_of_mem_support_compartmentModelPMF`,
  `Papers.arxiv_2108_04112.compartmentModelPMF_conj_of_compartmentPreserving`
- `Papers.arxiv_2108_04112.degCount`, `Papers.arxiv_2108_04112.halfTotalDeg`,
  `Papers.arxiv_2108_04112.ConvergentDegreeSeq`,
  `Papers.arxiv_2108_04112.exists_subset_deg_sum_le_of_convergentDegreeSeq`
- `Papers.arxiv_2108_04112.integral_shiftedNatSizeBias`,
  `Papers.arxiv_2108_04112.isSupercriticalOffspring_shiftedNatSizeBias`,
  `Papers.arxiv_2108_04112.twoStageExtinctionProb`,
  `Papers.arxiv_2108_04112.twoStageExtinctionProb_mem_Ico`,
  `Papers.arxiv_2108_04112.gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay_eq`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 2 ``, L296–375):
- Sequential uniform allowed-pair matching law (L296–299): `allowedPairFinset`,
  `sequentialMatchingPMF`, `compartmentModelPMF`, `compartmentModelMeasure`,
  `isMaximalAllowedMatching_of_mem_support_compartmentModelPMF`,
  `compartmentModelPMF_conj_of_compartmentPreserving`.
- Assumption 2.1 (``, L338–351): `degCount`, `halfTotalDeg`,
  `ConvergentDegreeSeq`, `exists_subset_deg_sum_le_of_convergentDegreeSeq`.
- Remark 2.3 (``, L369–371): `integral_shiftedNatSizeBias`,
  `isSupercriticalOffspring_shiftedNatSizeBias`, `twoStageExtinctionProb`,
  `twoStageExtinctionProb_mem_Ico`, `gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04112

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Sym2

/-! ### 1. Sequential uniform allowed-pair construction -/

/-- Scoped discrete measurable space on finite permutations `Equiv.Perm α` so PMF pushforwards
to `Measure (Equiv.Perm (SimpleGraph.HalfEdge deg))` require no extra measurable-space binders. -/
scoped instance instMeasurableSpacePerm {α : Type*} : MeasurableSpace (Equiv.Perm α) := ⊤

/-- Scoped discrete-measurability witness on `Equiv.Perm α`. -/
scoped instance instDiscreteMeasurableSpacePerm {α : Type*} :
    DiscreteMeasurableSpace (Equiv.Perm α) :=
  ⟨fun _ ↦ trivial⟩

/-- Uniform `PMF` supported on a nonempty finite set `s : Finset α`. -/
noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then (#s : ℝ≥0∞)⁻¹ else 0) s
    (by
      have hcard_ne : (#s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
      calc
        (∑ a ∈ s, if a ∈ s then (#s : ℝ≥0∞)⁻¹ else 0)
          = ∑ _a ∈ s, (#s : ℝ≥0∞)⁻¹ :=
              Finset.sum_congr rfl fun a ha ↦ ite_eq_left_iff.mpr (absurd ha)
        _ = (#s : ℝ≥0∞) * (#s : ℝ≥0∞)⁻¹ := by simp
        _ = 1 := ENNReal.mul_inv_cancel hcard_ne (ENNReal.natCast_ne_top #s))
    (fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ (ha h).elim)

@[simp, grind =]
theorem uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (#s : ℝ≥0∞)⁻¹ else 0 := by
  rfl

@[simp]
theorem support_uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) :
    (uniformFinsetPMF s hs).support = (s : Set α) := by
  ext a
  have hinv_ne : (#s : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top #s)
  by_cases ha : a ∈ s <;> simp [PMF.mem_support_iff, uniformFinsetPMF_apply, ha, hinv_ne]

theorem mem_support_uniformFinsetPMF {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) {a : α} :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  rw [support_uniformFinsetPMF, Finset.mem_coe]

theorem map_embedding_uniformFinsetPMF {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (hs : s.Nonempty) (f : α ↪ β) :
    (uniformFinsetPMF s hs).map f = uniformFinsetPMF (s.map f) hs.map := by
  ext b
  rw [PMF.map_apply, uniformFinsetPMF_apply, Finset.card_map]
  by_cases hb : b ∈ s.map f
  · rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h hb).elim, tsum_eq_single a]
    · simp [uniformFinsetPMF_apply, ha]
    · intro a' ha'
      have hne : f a ≠ f a' := fun h ↦ ha' (f.injective h).symm
      simp [hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases hfa : b = f a
    · subst hfa
      have ha : a ∉ s := fun ha ↦ hb (Finset.mem_map_of_mem f ha)
      simp [uniformFinsetPMF_apply, ha]
    · simp [hfa]

/-- Canonical choice-free transposition associated to an unordered pair `e : Sym2 α`. -/
def sym2Swap {α : Type*} [DecidableEq α] (e : Sym2 α) : Equiv.Perm α :=
  Sym2.lift ⟨Equiv.swap, Equiv.swap_comm⟩ e

@[simp, grind =]
theorem sym2Swap_mk {α : Type*} [DecidableEq α] (a b : α) :
    sym2Swap s(a, b) = Equiv.swap a b := by
  rfl

theorem sym2Swap_apply_of_notMem {α : Type*} [DecidableEq α] {e : Sym2 α} {x : α}
    (hx : x ∉ e) :
    sym2Swap e x = x := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff, not_or] at hx
    rw [sym2Swap_mk]
    exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2

theorem sym2Swap_map {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (e : Sym2 α) :
    sym2Swap (e.map π) = π * sym2Swap e * π⁻¹ := by
  induction e using Sym2.ind with
  | _ a b =>
    ext x
    change sym2Swap s(π a, π b) x = π (sym2Swap s(a, b) (π.symm x))
    rw [sym2Swap_mk, sym2Swap_mk]
    by_cases hxa : π.symm x = a
    · have hx : x = π a := π.symm_apply_eq.mp hxa
      subst hx
      simp
    · by_cases hxb : π.symm x = b
      · have hx : x = π b := π.symm_apply_eq.mp hxb
        subst hx
        simp
      · have hxpa : x ≠ π a := fun h ↦ hxa (by simp [h])
        have hxpb : x ≠ π b := fun h ↦ hxb (by simp [h])
        rw [Equiv.swap_apply_of_ne_of_ne hxpa hxpb, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          π.apply_symm_apply]

/-- Finite set of unordered allowed half-edge pairs `s(h₁, h₂)` drawn from `U`. -/
def allowedPairFinset {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (U : Finset (SimpleGraph.HalfEdge deg)) : Finset (Sym2 (SimpleGraph.HalfEdge deg)) :=
  ((U ×ˢ U).filter (fun p ↦ AreAllowedHalfEdges p.1 p.2)).image (fun p ↦ s(p.1, p.2))

theorem allowedPairFinset_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (U : Finset (SimpleGraph.HalfEdge deg)) :
    allowedPairFinset U =
      ((U ×ˢ U).filter (fun p ↦ AreAllowedHalfEdges p.1 p.2)).image (fun p ↦ s(p.1, p.2)) := by
  rfl

theorem mem_allowedPairFinset {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {U : Finset (SimpleGraph.HalfEdge deg)} {e : Sym2 (SimpleGraph.HalfEdge deg)} :
    e ∈ allowedPairFinset U ↔
      ∃ h₁ ∈ U, ∃ h₂ ∈ U, AreAllowedHalfEdges h₁ h₂ ∧ s(h₁, h₂) = e := by
  simp only [allowedPairFinset_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  refine ⟨fun ⟨h₁, h₂, ⟨⟨hh₁, hh₂⟩, hall⟩, he⟩ ↦ ⟨h₁, hh₁, h₂, hh₂, hall, he⟩,
    fun ⟨h₁, hh₁, h₂, hh₂, hall, he⟩ ↦ ⟨h₁, h₂, ⟨⟨hh₁, hh₂⟩, hall⟩, he⟩⟩

@[simp, grind =]
theorem mk_mem_allowedPairFinset {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {U : Finset (SimpleGraph.HalfEdge deg)} {h₁ h₂ : SimpleGraph.HalfEdge deg} :
    s(h₁, h₂) ∈ allowedPairFinset U ↔ h₁ ∈ U ∧ h₂ ∈ U ∧ AreAllowedHalfEdges h₁ h₂ := by
  rw [mem_allowedPairFinset]
  refine ⟨?_, fun ⟨hh₁, hh₂, hall⟩ ↦ ⟨h₁, hh₁, h₂, hh₂, hall, rfl⟩⟩
  rintro ⟨a, ha, b, hb, hall, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb, hall⟩
  · exact ⟨hb, ha, hall.symm⟩

@[simp]
theorem allowedPairFinset_empty {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} :
    allowedPairFinset (∅ : Finset (SimpleGraph.HalfEdge deg)) = ∅ := by
  simp [allowedPairFinset_def]

theorem card_filter_notMem_lt_of_mem_allowedPairFinset {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {U : Finset (SimpleGraph.HalfEdge deg)}
    {e : Sym2 (SimpleGraph.HalfEdge deg)} (he : e ∈ allowedPairFinset U) :
    #(U.filter (· ∉ e)) < #U := by
  rcases mem_allowedPairFinset.mp he with ⟨h₁, hh₁, _, _, _, rfl⟩
  refine Finset.card_lt_card ⟨Finset.filter_subset _ U, fun hsub ↦ ?_⟩
  have hmem := hsub hh₁
  simp at hmem

/-- Recursive uniform allowed-pair matching law on a finite pool `U` of available half-edges:
if an allowed pair exists in `U`, draw `e ∈ allowedPairFinset U` uniformly at random, remove both
endpoints of `e` from `U`, and multiply by `sym2Swap e`; otherwise terminate with `PMF.pure 1`. -/
noncomputable def sequentialMatchingPMF {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (U : Finset (SimpleGraph.HalfEdge deg)) : PMF (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
  if hne : (allowedPairFinset U).Nonempty then
    (uniformFinsetPMF (allowedPairFinset U).attach hne.attach).bind fun e ↦
      (sequentialMatchingPMF (U.filter (· ∉ e.1))).map (fun τ ↦ sym2Swap e.1 * τ)
  else
    PMF.pure 1
termination_by #U
decreasing_by
  exact card_filter_notMem_lt_of_mem_allowedPairFinset e.2

/-- Stepwise recursive equation for `sequentialMatchingPMF` when `allowedPairFinset U` is
nonempty. -/
theorem sequentialMatchingPMF_of_nonempty {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {U : Finset (SimpleGraph.HalfEdge deg)} (hne : (allowedPairFinset U).Nonempty) :
    sequentialMatchingPMF U =
      (uniformFinsetPMF (allowedPairFinset U) hne).bind fun e ↦
        (sequentialMatchingPMF (U.filter (· ∉ e))).map (fun τ ↦ sym2Swap e * τ) := by
  rw [sequentialMatchingPMF]
  split_ifs
  let emb : {x // x ∈ allowedPairFinset U} ↪ Sym2 (SimpleGraph.HalfEdge deg) :=
    Function.Embedding.subtype _
  have hmap_eq : (allowedPairFinset U).attach.map emb = allowedPairFinset U :=
    Finset.attach_map_val
  have hunif :
      (uniformFinsetPMF (allowedPairFinset U).attach hne.attach).map emb =
        uniformFinsetPMF (allowedPairFinset U) hne := by
    rw [map_embedding_uniformFinsetPMF]
    ext x
    simp [uniformFinsetPMF_apply, hmap_eq]
  rw [← hunif, PMF.bind_map]
  rfl

/-- Terminal equation for `sequentialMatchingPMF` when no allowed pair remains in `U`. -/
theorem sequentialMatchingPMF_of_not_nonempty {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {U : Finset (SimpleGraph.HalfEdge deg)} (h : ¬ (allowedPairFinset U).Nonempty) :
    sequentialMatchingPMF U = PMF.pure 1 := by
  rw [sequentialMatchingPMF]
  split_ifs
  rfl

@[simp]
theorem sequentialMatchingPMF_empty {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} :
    sequentialMatchingPMF (∅ : Finset (SimpleGraph.HalfEdge deg)) = PMF.pure 1 :=
  sequentialMatchingPMF_of_not_nonempty (by simp)

private lemma support_sequentialMatchingPMF_invariant {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} :
    ∀ (n : ℕ) (U : Finset (SimpleGraph.HalfEdge deg)), #U = n →
      ∀ {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)},
        σ ∈ (sequentialMatchingPMF U).support →
          IsAllowedPartialMatching σ ∧ (∀ h, h ∉ U → σ h = h) ∧
            (∀ h₁ ∈ U, ∀ h₂ ∈ U, σ h₁ = h₁ → σ h₂ = h₂ → ¬ AreAllowedHalfEdges h₁ h₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hcard σ hσ
    by_cases hne : (allowedPairFinset U).Nonempty
    · rw [sequentialMatchingPMF_of_nonempty hne, PMF.mem_support_bind_iff] at hσ
      rcases hσ with ⟨e, he_supp, hσ_map⟩
      have he : e ∈ allowedPairFinset U := (mem_support_uniformFinsetPMF hne).mp he_supp
      rw [PMF.mem_support_map_iff] at hσ_map
      rcases hσ_map with ⟨τ, hτ_supp, rfl⟩
      let U' := U.filter (· ∉ e)
      have hlt : #U' < n := hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he
      obtain ⟨hτ_part, hτ_fix, hτ_max⟩ := ih #U' hlt U' rfl hτ_supp
      rw [isAllowedPartialMatching_iff] at hτ_part
      rcases mem_allowedPairFinset.mp he with ⟨a, haU, b, hbU, hab, rfl⟩
      rw [areAllowedHalfEdges_iff] at hab
      have ha_fix : τ a = a := hτ_fix a (by simp [U'])
      have hb_fix : τ b = b := hτ_fix b (by simp [U'])
      have hτ_notMem : ∀ x, x ∉ s(a, b) → τ x ∉ s(a, b) := by
        intro x hx hmem
        rw [Sym2.mem_iff] at hx hmem
        rcases hmem with hxa | hxb
        · have := congrArg τ hxa
          rw [hτ_part.1 x, ha_fix] at this
          exact hx (Or.inl this)
        · have := congrArg τ hxb
          rw [hτ_part.1 x, hb_fix] at this
          exact hx (Or.inr this)
      have hact_a : (sym2Swap s(a, b) * τ) a = b := by simp [ha_fix]
      have hact_b : (sym2Swap s(a, b) * τ) b = a := by simp [hb_fix]
      have hact_out : ∀ x, x ∉ s(a, b) → (sym2Swap s(a, b) * τ) x = τ x := by
        intro x hx
        exact sym2Swap_apply_of_notMem (hτ_notMem x hx)
      refine ⟨isAllowedPartialMatching_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ s(a, b)
        · rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · rw [hact_a, hact_b]
          · rw [hact_b, hact_a]
        · rw [hact_out x hx, hact_out (τ x) (hτ_notMem x hx), hτ_part.1 x]
      · intro x hx_ne
        by_cases hx : x ∈ s(a, b)
        · rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · rw [hact_a]
            exact hab.2
          · rw [hact_b]
            exact hab.2.symm
        · rw [hact_out x hx] at hx_ne ⊢
          exact hτ_part.2 x hx_ne
      · intro x hxU
        have hxe : x ∉ s(a, b) := by
          rw [Sym2.mem_iff, not_or]
          exact ⟨fun h ↦ hxU (h ▸ haU), fun h ↦ hxU (h ▸ hbU)⟩
        rw [hact_out x hxe]
        exact hτ_fix x (by simp [U', hxU])
      · intro h₁ hh₁ h₂ hh₂ hfix₁ hfix₂
        have h₁_out : h₁ ∉ s(a, b) := by
          rw [Sym2.mem_iff, not_or]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · subst h
            exact hab.1 (hact_a.symm.trans hfix₁).symm
          · subst h
            exact hab.1 (hact_b.symm.trans hfix₁)
        have h₂_out : h₂ ∉ s(a, b) := by
          rw [Sym2.mem_iff, not_or]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · subst h
            exact hab.1 (hact_a.symm.trans hfix₂).symm
          · subst h
            exact hab.1 (hact_b.symm.trans hfix₂)
        rw [hact_out h₁ h₁_out] at hfix₁
        rw [hact_out h₂ h₂_out] at hfix₂
        exact hτ_max h₁ (Finset.mem_filter.mpr ⟨hh₁, h₁_out⟩) h₂
          (Finset.mem_filter.mpr ⟨hh₂, h₂_out⟩) hfix₁ hfix₂
    · rw [sequentialMatchingPMF_of_not_nonempty hne, PMF.mem_support_pure_iff] at hσ
      subst hσ
      refine ⟨isAllowedPartialMatching_one, fun _ _ ↦ rfl, fun h₁ hh₁ h₂ hh₂ _ _ hall ↦ hne ?_⟩
      exact ⟨s(h₁, h₂), mk_mem_allowedPairFinset.mpr ⟨hh₁, hh₂, hall⟩⟩

private lemma allowedPairFinset_map_compartmentPreserving {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ}
    {π : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hπ : ∀ h, (π h).1.1 = h.1.1)
    (U : Finset (SimpleGraph.HalfEdge deg)) :
    allowedPairFinset (U.map π.toEmbedding) =
      (allowedPairFinset U).map ⟨Sym2.map π, Sym2.map.injective π.injective⟩ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    have ha_iff : a ∈ U.map π.toEmbedding ↔ π.symm a ∈ U := Finset.mem_map_equiv
    have hb_iff : b ∈ U.map π.toEmbedding ↔ π.symm b ∈ U := Finset.mem_map_equiv
    have hall_iff : AreAllowedHalfEdges a b ↔ AreAllowedHalfEdges (π.symm a) (π.symm b) := by
      have ha_comp : (π.symm a).1.1 = a.1.1 := by
        have := hπ (π.symm a)
        simpa using this.symm
      have hb_comp : (π.symm b).1.1 = b.1.1 := by
        have := hπ (π.symm b)
        simpa using this.symm
      rw [areAllowedHalfEdges_iff, areAllowedHalfEdges_iff, areAllowedCompartments_iff,
        areAllowedCompartments_iff, ha_comp, hb_comp, π.symm.injective.ne_iff]
    have hmap_iff :
        s(a, b) ∈ (allowedPairFinset U).map ⟨Sym2.map π, Sym2.map.injective π.injective⟩ ↔
          s(π.symm a, π.symm b) ∈ allowedPairFinset U := by
      rw [Finset.mem_map]
      refine ⟨?_, fun h ↦ ⟨s(π.symm a, π.symm b), h, by simp⟩⟩
      rintro ⟨e', he', heq⟩
      have he'eq : e' = s(π.symm a, π.symm b) := by
        apply Sym2.map.injective π.injective
        simpa using heq
      rwa [← he'eq]
    rw [mk_mem_allowedPairFinset, hmap_iff, mk_mem_allowedPairFinset, ha_iff, hb_iff, hall_iff]

private lemma sequentialMatchingPMF_map_conj_aux {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ}
    {π : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hπ : ∀ h, (π h).1.1 = h.1.1) :
    ∀ (n : ℕ) (U : Finset (SimpleGraph.HalfEdge deg)), #U = n →
      (sequentialMatchingPMF U).map (fun σ ↦ π * σ * π⁻¹) =
        sequentialMatchingPMF (U.map π.toEmbedding) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hcard
    let emb : Sym2 (SimpleGraph.HalfEdge deg) ↪ Sym2 (SimpleGraph.HalfEdge deg) :=
      ⟨Sym2.map π, Sym2.map.injective π.injective⟩
    have hall_eq : allowedPairFinset (U.map π.toEmbedding) = (allowedPairFinset U).map emb :=
      allowedPairFinset_map_compartmentPreserving hπ U
    by_cases hne : (allowedPairFinset U).Nonempty
    · have hne' : (allowedPairFinset (U.map π.toEmbedding)).Nonempty := by
        rw [hall_eq]
        exact hne.map
      rw [sequentialMatchingPMF_of_nonempty hne, sequentialMatchingPMF_of_nonempty hne']
      have hunif :
          uniformFinsetPMF (allowedPairFinset (U.map π.toEmbedding)) hne' =
            (uniformFinsetPMF (allowedPairFinset U) hne).map emb := by
        rw [map_embedding_uniformFinsetPMF (allowedPairFinset U) hne emb]
        ext e'
        simp [uniformFinsetPMF_apply, hall_eq]
      rw [hunif, PMF.bind_map, PMF.map_bind]
      ext σ
      simp only [PMF.bind_apply, Function.comp_apply]
      refine tsum_congr fun e ↦ ?_
      by_cases he : e ∈ allowedPairFinset U
      · congr 1
        have hlt : #(U.filter (· ∉ e)) < n :=
          hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he
        have hrec := ih #(U.filter (· ∉ e)) hlt (U.filter (· ∉ e)) rfl
        have hfilt :
            (U.filter (· ∉ e)).map π.toEmbedding =
              (U.map π.toEmbedding).filter (· ∉ emb e) := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply, emb,
            Function.Embedding.coeFn_mk]
          refine ⟨?_, ?_⟩
          · rintro ⟨h, ⟨hhU, hhe⟩, rfl⟩
            refine ⟨⟨h, hhU, rfl⟩, ?_⟩
            simpa [Sym2.mem_map, π.injective.eq_iff] using hhe
          · rintro ⟨⟨h, hhU, rfl⟩, hx⟩
            refine ⟨h, ⟨hhU, ?_⟩, rfl⟩
            simpa [Sym2.mem_map, π.injective.eq_iff] using hx
        have hconj_mul :
            ((fun σ' ↦ π * σ' * π⁻¹) ∘ fun τ ↦ sym2Swap e * τ) =
              ((fun τ' ↦ sym2Swap (emb e) * τ') ∘ fun τ ↦ π * τ * π⁻¹) := by
          funext τ
          simp only [Function.comp_apply, emb, Function.Embedding.coeFn_mk, sym2Swap_map]
          group
        rw [PMF.map_comp, hconj_mul, ← PMF.map_comp, hrec, hfilt]
      · simp [uniformFinsetPMF_apply, he]
    · have hne' : ¬ (allowedPairFinset (U.map π.toEmbedding)).Nonempty := by
        rw [hall_eq]
        simpa using hne
      rw [sequentialMatchingPMF_of_not_nonempty hne, sequentialMatchingPMF_of_not_nonempty hne',
        PMF.pure_map]
      simp

/-- Probability mass function of the compartment configuration model on `SimpleGraph.HalfEdge deg`,
generated by sequentially pairing uniformly chosen allowed half-edges from `Finset.univ`. -/
noncomputable def compartmentModelPMF {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) : PMF (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
  sequentialMatchingPMF (Finset.univ : Finset (SimpleGraph.HalfEdge deg))

theorem compartmentModelPMF_def {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) :
    compartmentModelPMF deg =
      sequentialMatchingPMF (Finset.univ : Finset (SimpleGraph.HalfEdge deg)) := by
  rfl

/-- Every permutation in the support of `compartmentModelPMF deg` is a maximal allowed matching
(and therefore leaves at most one unmatched half-edge per compartment). -/
theorem isMaximalAllowedMatching_of_mem_support_compartmentModelPMF {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : σ ∈ (compartmentModelPMF deg).support) :
    IsMaximalAllowedMatching σ := by
  rw [compartmentModelPMF_def] at hσ
  obtain ⟨hpart, -, hmax⟩ :=
    support_sequentialMatchingPMF_invariant #Finset.univ Finset.univ rfl hσ
  rw [isMaximalAllowedMatching_iff]
  exact ⟨hpart, fun h₁ h₂ hh₁ hh₂ ↦ hmax h₁ (Finset.mem_univ h₁) h₂ (Finset.mem_univ h₂) hh₁ hh₂⟩

/-- Intra-compartment stub exchangeability: conjugating `compartmentModelPMF deg` by any half-edge
permutation `π` that preserves torus compartments (`(π h).1.1 = h.1.1`) leaves the law invariant. -/
theorem compartmentModelPMF_conj_of_compartmentPreserving {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {π : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hπ : ∀ h, (π h).1.1 = h.1.1) :
    (compartmentModelPMF deg).map (fun σ ↦ π * σ * π⁻¹) = compartmentModelPMF deg := by
  rw [compartmentModelPMF_def,
    sequentialMatchingPMF_map_conj_aux hπ #Finset.univ Finset.univ rfl]
  have huniv :
      (Finset.univ : Finset (SimpleGraph.HalfEdge deg)).map π.toEmbedding = Finset.univ := by
    ext h
    simp
  rw [huniv]

/-- Probability measure of the compartment configuration model on
`Equiv.Perm (SimpleGraph.HalfEdge deg)`. -/
noncomputable def compartmentModelMeasure {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) : Measure (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
  (compartmentModelPMF deg).toMeasure

theorem compartmentModelMeasure_def {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) :
    compartmentModelMeasure deg = (compartmentModelPMF deg).toMeasure := by
  rfl

/-- `compartmentModelMeasure deg` is a probability measure. -/
instance instIsProbabilityMeasureCompartmentModelMeasure {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) :
    IsProbabilityMeasure (compartmentModelMeasure deg) := by
  rw [compartmentModelMeasure_def]
  infer_instance

/-- Almost every realization of `compartmentModelMeasure deg` is a maximal allowed matching. -/
theorem compartmentModelMeasure_ae_isMaximalAllowedMatching {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) :
    ∀ᵐ σ ∂compartmentModelMeasure deg, IsMaximalAllowedMatching σ := by
  rw [ae_iff, compartmentModelMeasure_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    PMF.toOuterMeasure_apply]
  refine tsum_eq_zero_iff.mpr fun σ ↦ ?_
  by_cases hmem : σ ∈ (compartmentModelPMF deg).support
  · have hmax := isMaximalAllowedMatching_of_mem_support_compartmentModelPMF hmem
    refine Set.indicator_of_notMem ?_ _
    exact fun hnot ↦ hnot hmax
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [hmem]

/-- Measure-level intra-compartment stub exchangeability for `compartmentModelMeasure deg`. -/
theorem compartmentModelMeasure_map_conj_of_compartmentPreserving {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {π : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hπ : ∀ h, (π h).1.1 = h.1.1) :
    (compartmentModelMeasure deg).map (fun σ ↦ π * σ * π⁻¹) = compartmentModelMeasure deg := by
  rw [compartmentModelMeasure_def,
    PMF.toMeasure_map (fun σ ↦ π * σ * π⁻¹) (compartmentModelPMF deg) Measurable.of_discrete,
    compartmentModelPMF_conj_of_compartmentPreserving hπ]

/-! ### 2. Empirical degree convergence and uniform subset-degree control -/

/-- Number $n_j(d_n, C_i^n)$ of vertices of degree `j` in compartment `i`. -/
def degCount {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) (i : CompartmentIdx d k)
    (j : ℕ) : ℕ :=
  #((compartmentFinset d k m i).filter (fun x ↦ deg x = j))

theorem degCount_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) (i : CompartmentIdx d k)
    (j : ℕ) :
    degCount deg i j = #((compartmentFinset d k m i).filter (fun x ↦ deg x = j)) := by
  rfl

theorem degCount_le {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) (i : CompartmentIdx d k)
    (j : ℕ) :
    degCount deg i j ≤ m := by
  rw [degCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (card_compartmentFinset d k m i)

/-- Half-total degree $\mu_n(d_n, C_i^n) = \frac{1}{2}\sum_{x \in C_i^n} d_n(x)$ of compartment
`i`. -/
noncomputable def halfTotalDeg {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ compartmentFinset d k m i, (deg x : ℝ)

theorem halfTotalDeg_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) :
    halfTotalDeg deg i = (1 / 2 : ℝ) * ∑ x ∈ compartmentFinset d k m i, (deg x : ℝ) := by
  rfl

theorem halfTotalDeg_nonneg {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) :
    0 ≤ halfTotalDeg deg i := by
  rw [halfTotalDeg_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Fiberwise identity $\mu_n(d_n, C_i^n) = \frac{1}{2}\sum_{j \in \mathbb{N}} j\,n_j(d_n, C_i^n)$.
-/
theorem halfTotalDeg_eq_tsum_degCount {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) :
    halfTotalDeg deg i = (1 / 2 : ℝ) * ∑' j : ℕ, (j : ℝ) * (degCount deg i j : ℝ) := by
  rw [halfTotalDeg_def]
  congr 1
  let S := (compartmentFinset d k m i).image deg
  rw [tsum_eq_sum (s := S)]
  · rw [← Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem deg hx)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst :
        ∑ x ∈ (compartmentFinset d k m i).filter (fun x ↦ deg x = j), (deg x : ℝ) =
          ∑ _x ∈ (compartmentFinset d k m i).filter (fun x ↦ deg x = j), (j : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, ← degCount_def, nsmul_eq_mul, mul_comm]
  · intro j hj
    have hzero : degCount deg i j = 0 := by
      rw [degCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hdeg
      exact hj (hdeg ▸ Finset.mem_image_of_mem deg hx)
    simp [hzero]

/-- Uniform compartmentwise degree convergence to a degree distribution `D` on `ℕ`:
both the empirical degree frequencies `degCount (deg n) i j / m n` (uniformly in `i` and `j`)
and the empirical half-total degrees `halfTotalDeg (deg n) i / m n` (uniformly in `i`) converge
to `D.real {j}` and `(∫ r : ℕ, (r : ℝ) ∂D) / 2` respectively. -/
def ConvergentDegreeSeq {d : ℕ} (k m : ℕ → ℕ)
    (deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ) (D : Measure ℕ) : Prop :=
  (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (i : CompartmentIdx d (k n)) (j : ℕ),
    |(degCount (deg n) i j : ℝ) / (m n : ℝ) - D.real {j}| < ε) ∧
  (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i : CompartmentIdx d (k n),
    |halfTotalDeg (deg n) i / (m n : ℝ) - (∫ r : ℕ, (r : ℝ) ∂D) / 2| < ε)

theorem convergentDegreeSeq_def {d : ℕ} (k m : ℕ → ℕ)
    (deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ) (D : Measure ℕ) :
    ConvergentDegreeSeq k m deg D =
      ((∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (i : CompartmentIdx d (k n)) (j : ℕ),
          |(degCount (deg n) i j : ℝ) / (m n : ℝ) - D.real {j}| < ε) ∧
        (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i : CompartmentIdx d (k n),
          |halfTotalDeg (deg n) i / (m n : ℝ) - (∫ r : ℕ, (r : ℝ) ∂D) / 2| < ε)) := by
  rfl

@[simp, grind =]
theorem convergentDegreeSeq_iff {d : ℕ} {k m : ℕ → ℕ}
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ} :
    ConvergentDegreeSeq k m deg D ↔
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (i : CompartmentIdx d (k n)) (j : ℕ),
        |(degCount (deg n) i j : ℝ) / (m n : ℝ) - D.real {j}| < ε) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i : CompartmentIdx d (k n),
        |halfTotalDeg (deg n) i / (m n : ℝ) - (∫ r : ℕ, (r : ℝ) ∂D) / 2| < ε) := by
  rfl

private lemma sum_deg_filter_lt_eq_sum_degCount {d k m : ℕ}
    (deg : CompartmentVertex d k m → ℕ) (i : CompartmentIdx d k) (K : ℕ) :
    ∑ x ∈ (compartmentFinset d k m i).filter (fun x ↦ deg x < K), (deg x : ℝ) =
      ∑ j ∈ Finset.range K, (j : ℝ) * (degCount deg i j : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := deg) (t := Finset.range K)
    (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hfilt :
      ((compartmentFinset d k m i).filter (fun x ↦ deg x < K)).filter (fun x ↦ deg x = j) =
        (compartmentFinset d k m i).filter (fun x ↦ deg x = j) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ Finset.mem_range.mp hj⟩, h.2⟩⟩
  rw [hfilt]
  have hconst :
      ∑ x ∈ (compartmentFinset d k m i).filter (fun x ↦ deg x = j), (deg x : ℝ) =
        ∑ _x ∈ (compartmentFinset d k m i).filter (fun x ↦ deg x = j), (j : ℝ) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, ← degCount_def, nsmul_eq_mul, mul_comm]

/-- Uniform compartmentwise subset-degree integrability: under `ConvergentDegreeSeq k m deg D` and
finite first moment `Integrable (fun r : ℕ ↦ (r : ℝ)) D`, for every `ε > 0` there exist `δ > 0`
and `N : ℕ` such that for all `n ≥ N`, every compartment `i`, and every vertex subset
`S ⊆ compartmentFinset d (k n) (m n) i` of size `#S ≤ δ * m n`, the total degree of `S` satisfies
`∑ x ∈ S, (deg n x : ℝ) ≤ ε * m n`. -/
theorem exists_subset_deg_sum_le_of_convergentDegreeSeq {d : ℕ} {k m : ℕ → ℕ}
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    (hconv : ConvergentDegreeSeq k m deg D) (hInt : Integrable (fun r : ℕ ↦ (r : ℝ)) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (i : CompartmentIdx d (k n))
      (S : Finset (CompartmentVertex d (k n) (m n))),
      S ⊆ compartmentFinset d (k n) (m n) i → (#S : ℝ) ≤ δ * (m n : ℝ) →
        (∑ x ∈ S, (deg n x : ℝ)) ≤ ε * (m n : ℝ) := by
  have htsum : HasSum (fun j : ℕ ↦ (j : ℝ) * D.real {j}) (∫ r : ℕ, (r : ℝ) ∂D) := by
    have huniv : (⋃ j : ℕ, ({j} : Set ℕ)) = Set.univ := by
      ext j
      simp
    have h1 := MeasureTheory.hasSum_integral_iUnion
      (s := fun j : ℕ ↦ ({j} : Set ℕ))
      (fun j ↦ measurableSet_singleton j)
      (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
      (by rw [huniv]; exact integrableOn_univ.mpr hInt)
    rw [huniv, Measure.restrict_univ] at h1
    refine h1.congr_fun fun j ↦ ((setIntegral_congr_fun (measurableSet_singleton j)
      (g := fun _ : ℕ ↦ (j : ℝ)) (fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr])).trans ?_).symm
    rw [setIntegral_const]
    simp [smul_eq_mul, mul_comm]
  have hlim := htsum.tendsto_sum_nat
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 4) (by positivity)
  let K : ℕ := max K₀ 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have htail_D :
      (∫ r : ℕ, (r : ℝ) ∂D) - ∑ j ∈ Finset.range K, (j : ℝ) * D.real {j} < ε / 4 := by
    have hd := hK₀ K (le_max_left K₀ 1)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨N₁, hN₁⟩ := hconv.1 (ε / (4 * ((K : ℝ) ^ 2))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hconv.2 (ε / 8) (by positivity)
  refine ⟨ε / (4 * (K : ℝ)), by positivity, max N₁ N₂, ?_⟩
  intro n hn i S hS hcard
  by_cases hm0 : m n = 0
  · have hcomp_empty : compartmentFinset d (k n) (m n) i = ∅ := by
      rw [← Finset.card_eq_zero, card_compartmentFinset, hm0]
    have hS_empty : S = ∅ := Finset.subset_empty.mp (hcomp_empty ▸ hS)
    simp [hS_empty, hm0]
  have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hsplit_S :
      ∑ x ∈ S, (deg n x : ℝ) ≤
        (K : ℝ) * (#S : ℝ) +
          ∑ x ∈ (compartmentFinset d (k n) (m n) i).filter (fun x ↦ K ≤ deg n x),
            (deg n x : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ deg n x < K)]
    refine add_le_add ?_ ?_
    · calc
        ∑ x ∈ S.filter (fun x ↦ deg n x < K), (deg n x : ℝ)
          ≤ ∑ _x ∈ S.filter (fun x ↦ deg n x < K), (K : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ Nat.cast_le.mpr (Finset.mem_filter.mp hx).2.le
        _ ≤ (K : ℝ) * (#S : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hK_pos.le
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun _ _ _ ↦ Nat.cast_nonneg _)
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hS hx.1, not_lt.mp hx.2⟩
  have hcomp_split :
      ∑ x ∈ (compartmentFinset d (k n) (m n) i).filter (fun x ↦ K ≤ deg n x), (deg n x : ℝ) =
        2 * halfTotalDeg (deg n) i -
          ∑ j ∈ Finset.range K, (j : ℝ) * (degCount (deg n) i j : ℝ) := by
    have htot :
        ∑ x ∈ compartmentFinset d (k n) (m n) i, (deg n x : ℝ) = 2 * halfTotalDeg (deg n) i := by
      rw [halfTotalDeg_def]
      ring
    have hpart := Finset.sum_filter_add_sum_filter_not
      (compartmentFinset d (k n) (m n) i) (fun x ↦ deg n x < K) (fun x ↦ (deg n x : ℝ))
    have hcompl :
        (compartmentFinset d (k n) (m n) i).filter (fun x ↦ ¬ deg n x < K) =
          (compartmentFinset d (k n) (m n) i).filter (fun x ↦ K ≤ deg n x) := by
      ext x
      simp [not_lt]
    rw [hcompl, sum_deg_filter_lt_eq_sum_degCount, htot] at hpart
    linarith
  have hhalf_err := (abs_lt.mp (hN₂ n (le_of_max_le_right hn) i)).2
  have hhalf_le :
      2 * halfTotalDeg (deg n) i ≤ ((∫ r : ℕ, (r : ℝ) ∂D) + ε / 4) * (m n : ℝ) := by
    have hdiv : halfTotalDeg (deg n) i / (m n : ℝ) ≤ (∫ r : ℕ, (r : ℝ) ∂D) / 2 + ε / 8 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv hm_pos.le
    rw [div_mul_cancel₀ _ hm_pos.ne'] at hmul
    linarith
  have hlow_sum :
      ((∑ j ∈ Finset.range K, (j : ℝ) * D.real {j}) - ε / 4) * (m n : ℝ) ≤
        ∑ j ∈ Finset.range K, (j : ℝ) * (degCount (deg n) i j : ℝ) := by
    have hdiff_le :
        (∑ j ∈ Finset.range K, (j : ℝ) * D.real {j}) -
          (∑ j ∈ Finset.range K, (j : ℝ) * ((degCount (deg n) i j : ℝ) / (m n : ℝ))) ≤
            ε / 4 := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ j ∈ Finset.range K,
            ((j : ℝ) * D.real {j} - (j : ℝ) * ((degCount (deg n) i j : ℝ) / (m n : ℝ)))
          ≤ ∑ _j ∈ Finset.range K, (K : ℝ) * (ε / (4 * (K : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : (j : ℝ) ≤ (K : ℝ) :=
              Nat.cast_le.mpr (Finset.mem_range.mp hj).le
            have herr := (abs_lt.mp (hN₁ n (le_of_max_le_left hn) i j)).1
            have hsub : D.real {j} - (degCount (deg n) i j : ℝ) / (m n : ℝ) ≤
                ε / (4 * (K : ℝ) ^ 2) := by linarith
            calc
              (j : ℝ) * D.real {j} - (j : ℝ) * ((degCount (deg n) i j : ℝ) / (m n : ℝ))
                = (j : ℝ) * (D.real {j} - (degCount (deg n) i j : ℝ) / (m n : ℝ)) := by ring
              _ ≤ (j : ℝ) * (ε / (4 * (K : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg j)
              _ ≤ (K : ℝ) * (ε / (4 * (K : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_right hj_lt (by positivity)
        _ = ε / 4 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hK_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right
      (show (∑ j ∈ Finset.range K, (j : ℝ) * D.real {j}) - ε / 4 ≤
        ∑ j ∈ Finset.range K, (j : ℝ) * ((degCount (deg n) i j : ℝ) / (m n : ℝ)) by linarith)
      hm_pos.le
    refine hmul.trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, div_mul_cancel₀ _ hm_pos.ne']
  have hK_card : (K : ℝ) * (#S : ℝ) ≤ (ε / 4) * (m n : ℝ) := by
    calc
      (K : ℝ) * (#S : ℝ) ≤ (K : ℝ) * ((ε / (4 * (K : ℝ))) * (m n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard hK_pos.le
      _ = (ε / 4) * (m n : ℝ) := by field_simp [hK_pos.ne']
  have htail_emp :
      ∑ x ∈ (compartmentFinset d (k n) (m n) i).filter (fun x ↦ K ≤ deg n x), (deg n x : ℝ) ≤
        (3 * ε / 4) * (m n : ℝ) := by
    rw [hcomp_split]
    have hcomb :
        ((∫ r : ℕ, (r : ℝ) ∂D) + ε / 4) * (m n : ℝ) -
          ((∑ j ∈ Finset.range K, (j : ℝ) * D.real {j}) - ε / 4) * (m n : ℝ) ≤
            (3 * ε / 4) * (m n : ℝ) := by
      have h1 :
          ((∫ r : ℕ, (r : ℝ) ∂D) + ε / 4) -
            ((∑ j ∈ Finset.range K, (j : ℝ) * D.real {j}) - ε / 4) ≤ 3 * ε / 4 := by
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hm_pos.le
      linarith
    linarith
  linarith

/-! ### 3. Shifted size-biased offspring and two-stage Galton-Watson extinction -/

/-- First-moment identity
$\mathbb{E}[Z_D] = \frac{\mathbb{E}[D(D - 1)]}{\mathbb{E}[D]}$ for
`ProbabilityTheory.shiftedNatSizeBias D`. -/
theorem integral_shiftedNatSizeBias {D : Measure ℕ}
    (hInt : Integrable (fun r : ℕ ↦ (r : ℝ)) D) :
    ∫ j : ℕ, (j : ℝ) ∂ProbabilityTheory.shiftedNatSizeBias D =
      (∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 1) ∂D) / ∫ r : ℕ, (r : ℝ) ∂D := by
  rw [ProbabilityTheory.shiftedNatSizeBias_def,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    ProbabilityTheory.integral_natSizeBias_of_integrable hInt, inv_mul_eq_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  cases r with
  | zero => simp
  | succ m =>
    simp only [Nat.pred_succ]
    push_cast
    ring

/-- Extinction probability $\rho = G_D(q_{\mathrm{ext}}(Z_D))$ of the two-stage Galton-Watson
tree whose root has offspring distribution `D` and all subsequent individuals have offspring
distribution `ProbabilityTheory.shiftedNatSizeBias D`. -/
noncomputable def twoStageExtinctionProb (D : Measure ℕ) : ℝ :=
  TauCeti.Probability.pgf id D
    (ProbabilityTheory.gwExtinctionProb (ProbabilityTheory.shiftedNatSizeBias D))

theorem twoStageExtinctionProb_def (D : Measure ℕ) :
    twoStageExtinctionProb D =
      TauCeti.Probability.pgf id D
        (ProbabilityTheory.gwExtinctionProb (ProbabilityTheory.shiftedNatSizeBias D)) := by
  rfl

/-- Exact survival-probability bridge to `ProbabilityTheory.gwTwoStageTreeMeasure`: the survival
probability of the canonical Ulam-Harris two-stage tree with root law `D` and non-root law
`ProbabilityTheory.shiftedNatSizeBias D` equals `1 - twoStageExtinctionProb D`. -/
theorem gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay_eq (D : Measure ℕ)
    [IsProbabilityMeasure D]
    [IsProbabilityMeasure (ProbabilityTheory.shiftedNatSizeBias D)] :
    (ProbabilityTheory.gwTwoStageTreeMeasure D (ProbabilityTheory.shiftedNatSizeBias D)).real
        {ω | ProbabilityTheory.HasInfiniteUlamHarrisRay ω} =
      1 - twoStageExtinctionProb D := by
  rw [ProbabilityTheory.gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay,
    twoStageExtinctionProb_def]

/-- Moment integrability consequences of a light exponential tail on `D : Measure ℕ`. -/
theorem integrable_moments_of_exp {D : Measure ℕ}
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D) :
    Integrable (fun r : ℕ ↦ (r : ℝ)) D ∧
      Integrable (fun r : ℕ ↦ (r : ℝ) * ((r : ℝ) - 1)) D ∧
      Integrable (fun r : ℕ ↦ (r : ℝ) ^ 2) D := by
  rcases hmgf with ⟨t, ht, hexp⟩
  have hdesc1 :=
    TauCeti.Probability.integrable_descFactorial_of_integrable_exp_mul_natCast ht hexp 1
  have hdesc2 :=
    TauCeti.Probability.integrable_descFactorial_of_integrable_exp_mul_natCast ht hexp 2
  have h1 : Integrable (fun r : ℕ ↦ (r : ℝ)) D := by
    simpa [Nat.descFactorial_one] using hdesc1
  have h2_fall : Integrable (fun r : ℕ ↦ (r : ℝ) * ((r : ℝ) - 1)) D := by
    refine hdesc2.congr (Filter.Eventually.of_forall fun r ↦ ?_)
    cases r with
    | zero => simp
    | succ m =>
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
        Nat.add_sub_cancel]
      push_cast
      ring
  have h2 : Integrable (fun r : ℕ ↦ (r : ℝ) ^ 2) D := by
    refine (h2_fall.add h1).congr (Filter.Eventually.of_forall fun r ↦ ?_)
    simp only [Pi.add_apply]
    ring
  exact ⟨h1, h2_fall, h2⟩

/-- Under a light exponential tail and $\mathbb{E}[D(D - 2)] > 0$, the canonical shifted
size-biased offspring distribution `ProbabilityTheory.shiftedNatSizeBias D` is supercritical
($\mathbb{E}[Z_D] > 1$). -/
theorem isSupercriticalOffspring_shiftedNatSizeBias {D : Measure ℕ}
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D) :
    ProbabilityTheory.IsSupercriticalOffspring (ProbabilityTheory.shiftedNatSizeBias D) := by
  obtain ⟨hInt1, hInt_fall, hInt2⟩ := integrable_moments_of_exp hmgf
  have hmean_nonneg : 0 ≤ ∫ r : ℕ, (r : ℝ) ∂D :=
    integral_nonneg fun r ↦ Nat.cast_nonneg r
  have hmean_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D := by
    refine hmean_nonneg.lt_of_ne' fun hzero ↦ ?_
    have hae : (fun r : ℕ ↦ (r : ℝ)) =ᵐ[D] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun r ↦ Nat.cast_nonneg r) hInt1).mp hzero
    have hae_super : (fun r : ℕ ↦ (r : ℝ) * ((r : ℝ) - 2)) =ᵐ[D] 0 := by
      filter_upwards [hae] with r hr
      simp [hr]
    exact hsuper.ne' (integral_eq_zero_of_ae hae_super)
  have hprob : IsProbabilityMeasure (ProbabilityTheory.shiftedNatSizeBias D) :=
    ProbabilityTheory.isProbabilityMeasure_shiftedNatSizeBias_of_integrable hInt1 hmean_pos
  have hInt_sb : Integrable (fun j : ℕ ↦ (j : ℝ)) (ProbabilityTheory.shiftedNatSizeBias D) := by
    have hInt_nat_sb : Integrable (fun r : ℕ ↦ (r : ℝ)) (ProbabilityTheory.natSizeBias D) :=
      ProbabilityTheory.integrable_natCast_natSizeBias hmean_pos hInt2
    have hInt_pred :
        Integrable (fun r : ℕ ↦ (Nat.pred r : ℝ)) (ProbabilityTheory.natSizeBias D) := by
      refine hInt_nat_sb.mono' Measurable.of_discrete.aestronglyMeasurable
        (Filter.Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Nat.pred_le r)
    rw [ProbabilityTheory.shiftedNatSizeBias_def]
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mpr hInt_pred
  have hdiff :
      ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 1) ∂D - ∫ r : ℕ, (r : ℝ) ∂D =
        ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D := by
    rw [← integral_sub hInt_fall hInt1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦ by ring)
  have hlt : ∫ r : ℕ, (r : ℝ) ∂D < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 1) ∂D := by
    linarith
  rw [ProbabilityTheory.isSupercriticalOffspring_iff]
  refine ⟨⟨hprob, hInt_sb⟩, ?_⟩
  rw [ProbabilityTheory.offspringMean_def, integral_shiftedNatSizeBias hInt1]
  exact (one_lt_div hmean_pos).mpr hlt

/-- Under a light exponential tail and $\mathbb{E}[D(D - 2)] > 0$, the two-stage Galton-Watson
extinction probability $\rho = \mathrm{twoStageExtinctionProb}(D)$ satisfies $\rho \in [0, 1)$. -/
theorem twoStageExtinctionProb_mem_Ico {D : Measure ℕ} [IsProbabilityMeasure D]
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D) :
    twoStageExtinctionProb D ∈ Set.Ico (0 : ℝ) 1 := by
  have hsup_inst :
      ProbabilityTheory.IsSupercriticalOffspring (ProbabilityTheory.shiftedNatSizeBias D) :=
    isSupercriticalOffspring_shiftedNatSizeBias hmgf hsuper
  have _ : IsProbabilityMeasure (ProbabilityTheory.shiftedNatSizeBias D) :=
    hsup_inst.toHasFiniteOffspringMean.toIsProbabilityMeasure
  let q := ProbabilityTheory.gwExtinctionProb (ProbabilityTheory.shiftedNatSizeBias D)
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ProbabilityTheory.gwExtinctionProb_mem_Icc _
  have hq_lt : q < 1 := ProbabilityTheory.gwExtinctionProb_lt_one_of_isSupercriticalOffspring _
  rw [twoStageExtinctionProb_def, TauCeti.Probability.pgf_def]
  simp only [id_eq]
  refine ⟨integral_nonneg fun r ↦ pow_nonneg hq_mem.1 r, ?_⟩
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith [hq_mem.1], hq_mem.2⟩
  have hInt_pow : Integrable (fun r : ℕ ↦ q ^ r) D :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hq_abs
  have hdom : ∀ r : ℕ, q ^ r ≤ 1 - (1 - q) * ({0}ᶜ : Set ℕ).indicator (1 : ℕ → ℝ) r := by
    intro r
    cases r with
    | zero => simp
    | succ m =>
      have hmem : m + 1 ∈ ({0}ᶜ : Set ℕ) := by simp
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hpow : q ^ (m + 1) ≤ q ^ 1 :=
        pow_le_pow_of_le_one hq_mem.1 hq_mem.2 (Nat.succ_pos m)
      linarith
  have hInt_rhs :
      Integrable (fun r : ℕ ↦ 1 - (1 - q) * ({0}ᶜ : Set ℕ).indicator (1 : ℕ → ℝ) r) D :=
    (integrable_const (1 : ℝ)).sub
      (((integrable_indicator_iff (measurableSet_singleton 0).compl).mpr
        (integrable_const (1 : ℝ)).restrict).const_mul (1 - q))
  have hle :
      ∫ r : ℕ, q ^ r ∂D ≤ 1 - (1 - q) * D.real ({0}ᶜ) := by
    calc
      ∫ r : ℕ, q ^ r ∂D
        ≤ ∫ r : ℕ, (1 - (1 - q) * ({0}ᶜ : Set ℕ).indicator (1 : ℕ → ℝ) r) ∂D :=
          integral_mono hInt_pow hInt_rhs hdom
      _ = (∫ _ : ℕ, (1 : ℝ) ∂D) -
            (1 - q) * ∫ r : ℕ, ({0}ᶜ : Set ℕ).indicator (1 : ℕ → ℝ) r ∂D := by
          rw [integral_sub (integrable_const 1), integral_const_mul]
          exact ((integrable_indicator_iff (measurableSet_singleton 0).compl).mpr
            (integrable_const (1 : ℝ)).restrict).const_mul (1 - q)
      _ = 1 - (1 - q) * D.real ({0}ᶜ) := by
          rw [integral_const, probReal_univ, one_smul,
            integral_indicator_one (measurableSet_singleton 0).compl]
  have hpos_compl : 0 < D.real ({0}ᶜ) := by
    refine measureReal_nonneg.lt_of_ne' fun hzero ↦ ?_
    have hD_compl : D ({0}ᶜ) = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top D _)).mp hzero
    have hset : {r : ℕ | ¬ r = 0} = ({0}ᶜ : Set ℕ) := by
      ext r
      simp
    have hae_zero : ∀ᵐ r : ℕ ∂D, r = 0 := by
      rw [ae_iff, hset]
      exact hD_compl
    have hae_super : (fun r : ℕ ↦ (r : ℝ) * ((r : ℝ) - 2)) =ᵐ[D] 0 := by
      filter_upwards [hae_zero] with r hr
      simp [hr]
    exact hsuper.ne' (integral_eq_zero_of_ae hae_super)
  have hprod_pos : 0 < (1 - q) * D.real ({0}ᶜ) := mul_pos (sub_pos.mpr hq_lt) hpos_compl
  linarith

end Papers.arxiv_2108_04112
