module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.RSDFOAlgorithm

/-!
# RSDFO Iteration Classification Sets and Partitions

Formalization of the iteration classification sets (`eq_35`), membership API, finite-horizon
partition identities, and repaired-trajectory `resampleSet`/`reuseSet` invariants from Section 2.3
of Cartis and Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares
Optimization* (`arXiv:2102.12016`).

## Main declarations

- **Iteration classification sets**: `critSet`, `safetySet`, `verySuccSet`, `succSet`, `unsuccSet`,
  `alignedSet`, `unalignedSet`, `largeDeltaSet`, `smallDeltaSet`, `linearSet`, `nonLinearSet`,
  `resampleSet`, `reuseSet`.
- **Membership & partition identities**: `mem_critSet_iff`–`mem_reuseSet_iff`,
  `mem_unsuccSet_iff_of_isAdmissible`, `verySuccSet_subset_succSet`, `*_subset_range`,
  `disjoint_*`, `crit_union_safety_union_succ_union_unsucc`,
  `card_critSet_add_safetySet_add_succSet_add_unsuccSet`, and complementary union/sdiff/card
  lemmas for `alignedSet`/`unalignedSet`, `largeDeltaSet`/`smallDeltaSet`,
  `linearSet`/`nonLinearSet`, and `resampleSet`/`reuseSet`.
- **Trajectory set-membership invariants**: `IsRSDFOTrajectory.zero_mem_resampleSet`,
  `IsRSDFOTrajectory.mem_reuseSet_imp_pos`, `IsRSDFOTrajectory.mem_reuseSet_imp_mem_linearSet`,
  `IsRSDFOTrajectory.mem_reuseSet_succ_mem_resampleSet`,
  `IsRSDFOTrajectory.mem_nonLinearSet_sdiff_verySuccSet_succ_mem_reuseSet`.

## Source correspondence

`dfbgn.tex` (``, Section 2.3, lines 475–498):
`eq_35` (`critSet`–`reuseSet`, partition and cardinality lemmas) and ``
setup (`IsRSDFOTrajectory.mem_nonLinearSet_sdiff_verySuccSet_succ_mem_reuseSet`).

## Formalization Notes

None for the iteration set definitions and partitions; the `IsRSDFOTrajectory` reuse-set invariants
use the repaired transition relation in `RSDFOAlgorithm` (literal Algorithm 1 transition
discrepancies are documented in `RSDFOAlgorithm`).
-/

namespace Papers.arxiv_2102_12016

/-! ### Iteration Classification Sets and Partitions (`eq_35`) -/

section IterationSets

private noncomputable def iterRange (p : ℕ → Prop) (K : ℕ) : Finset ℕ :=
  @Finset.filter ℕ p (Classical.decPred p) (Finset.range (K + 1))
private lemma mem_iterRange_iff (p : ℕ → Prop) (K k : ℕ) :
    k ∈ iterRange p K ↔ k ≤ K ∧ p k := by simp [iterRange]
private lemma iterRange_subset (p : ℕ → Prop) (K : ℕ) : iterRange p K ⊆ Finset.range (K + 1) :=
  @Finset.filter_subset ℕ p (Classical.decPred p) (Finset.range (K + 1))
private lemma iterRange_disjoint {p q : ℕ → Prop} (K : ℕ) (h : ∀ k ≤ K, p k → ¬ q k) :
    Disjoint (iterRange p K) (iterRange q K) := Finset.disjoint_left.mpr fun k hp hq ↦
  let h1 := (mem_iterRange_iff p K k).mp hp; h k h1.1 h1.2 ((mem_iterRange_iff q K k).mp hq).2
private lemma iterRange_compl_lemmas {p q : ℕ → Prop} (K : ℕ) (hpq : ∀ k, q k ↔ ¬ p k) :
    Disjoint (iterRange p K) (iterRange q K) ∧
      iterRange p K ∪ iterRange q K = Finset.range (K + 1) ∧
      iterRange q K = Finset.range (K + 1) \ iterRange p K ∧
      (iterRange p K).card + (iterRange q K).card = K + 1 := by
  have hdisj := iterRange_disjoint K fun k _ hp hq ↦ (hpq k).mp hq hp
  have hunion : iterRange p K ∪ iterRange q K = Finset.range (K + 1) := by
    ext k; simp only [Finset.mem_union, mem_iterRange_iff, Finset.mem_range, Nat.lt_succ_iff, hpq]
    tauto
  have hcard : (iterRange p K).card + (iterRange q K).card = K + 1 := by
    have hc := congrArg Finset.card hunion
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hc
  exact ⟨hdisj, hunion, by rw [← hunion, Finset.union_sdiff_cancel_left hdisj], hcard⟩

public section
variable {n p : ℕ}

/-- Criticality iterations `C ⊆ {0, ..., K}`. -/
noncomputable def critSet (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ IsCriticalityCondition P (traj k).mHat (traj k).Δ
    (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)) K
/-- Safety-step iterations `F ⊆ {0, ..., K}`. -/
noncomputable def safetySet (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
    ‖(traj k).sHat‖ < P.βF * (traj k).Δ) K
/-- Very successful iterations `VS ⊆ {0, ..., K}` where `ρ_k ≥ η₂`. -/
noncomputable def verySuccSet (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
    P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
    P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat) K
/-- Successful iterations `S ⊆ {0, ..., K}` where a ratio step is accepted. -/
noncomputable def succSet (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
    P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
    (P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∨
      (P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∧
        IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat))) K
/-- Unsuccessful iterations `U ⊆ {0, ..., K}` where a ratio step is rejected. -/
noncomputable def unsuccSet (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
    P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
    ¬ (P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∨
      (P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∧
        IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat))) K
/-- Well-aligned iterations `A ⊆ {0, ..., K}`. -/
noncomputable def alignedSet (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ IsWellAligned P.αQ f (traj k).Q (traj k).x) K
/-- Poorly aligned iterations `Aᶜ ⊆ {0, ..., K}`. -/
noncomputable def unalignedSet (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ ¬ IsWellAligned P.αQ f (traj k).Q (traj k).x) K
/-- Large-radius iterations `D(Δ) ⊆ {0, ..., K}` where `(traj k).Δ ≥ Δ`. -/
noncomputable def largeDeltaSet (traj : ℕ → RSDFOState n p) (Δ : ℝ) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ Δ ≤ (traj k).Δ) K
/-- Small-radius iterations `Dᶜ(Δ) ⊆ {0, ..., K}` where `(traj k).Δ < Δ`. -/
noncomputable def smallDeltaSet (traj : ℕ → RSDFOState n p) (Δ : ℝ) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ (traj k).Δ < Δ) K
/-- Fully-linear model iterations `L ⊆ {0, ..., K}`. -/
noncomputable def linearSet (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦
    IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) K
/-- Non-fully-linear model iterations `Lᶜ ⊆ {0, ..., K}`. -/
noncomputable def nonLinearSet (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦
    ¬ IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) K
/-- Subspace-resampling iterations `K₁ ⊆ {0, ..., K}` where `checkModel = false`. -/
noncomputable def resampleSet (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ (traj k).checkModel = false) K
/-- Subspace-reusing iterations `K₁ᶜ ⊆ {0, ..., K}` where `checkModel = true`. -/
noncomputable def reuseSet (traj : ℕ → RSDFOState n p) (K : ℕ) : Finset ℕ :=
  iterRange (fun k ↦ (traj k).checkModel = true) K

section SetMembershipAPI
variable (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (traj : ℕ → RSDFOState n p) (Δ : ℝ) (K k : ℕ)
@[simp, grind =] theorem mem_critSet_iff : k ∈ critSet P f traj K ↔ k ≤ K ∧
    IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) := by
  rw [critSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_safetySet_iff : k ∈ safetySet P f traj K ↔ k ≤ K ∧
    ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
        (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
      ‖(traj k).sHat‖ < P.βF * (traj k).Δ := by rw [safetySet, mem_iterRange_iff]
@[simp, grind =] theorem mem_verySuccSet_iff : k ∈ verySuccSet P f traj K ↔ k ≤ K ∧
    ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
        (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
      P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
      P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat := by
  rw [verySuccSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_succSet_iff : k ∈ succSet P f traj K ↔ k ≤ K ∧
    ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
        (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
      P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
      (P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∨
        (P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∧
          IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)) := by
  rw [succSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_unsuccSet_iff : k ∈ unsuccSet P f traj K ↔ k ≤ K ∧
    ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
        (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
      P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
      ¬ (P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∨
        (P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∧
          IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)) := by
  rw [unsuccSet, mem_iterRange_iff]
theorem mem_unsuccSet_iff_of_isAdmissible (hP : P.IsAdmissible) : k ∈ unsuccSet P f traj K ↔
    k ≤ K ∧ ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
        (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
      P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
      (rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat < P.η₁ ∨
        (rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat < P.η₂ ∧
          ¬ IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)) := by
  rw [mem_unsuccSet_iff]; have hη := hP.η₁_le_η₂
  constructor <;> rintro ⟨hk, hc, hs, h⟩ <;> refine ⟨hk, hc, hs, ?_⟩
  · rcases not_or.mp h with ⟨h2, h1⟩; rw [not_and_or, not_le] at h1
    exact h1.elim Or.inl (fun hn ↦ Or.inr ⟨lt_of_not_ge h2, hn⟩)
  · rintro (h2 | ⟨h1, hl⟩)
    · exact h.elim (fun hlt ↦ not_le_of_gt (lt_of_lt_of_le hlt hη) h2)
        (fun hlt ↦ not_le_of_gt hlt.1 h2)
    · exact h.elim (fun hlt ↦ not_le_of_gt hlt h1) (fun hlt ↦ hlt.2 hl)
@[simp, grind =] theorem mem_alignedSet_iff :
    k ∈ alignedSet P f traj K ↔ k ≤ K ∧ IsWellAligned P.αQ f (traj k).Q (traj k).x := by
  rw [alignedSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_unalignedSet_iff :
    k ∈ unalignedSet P f traj K ↔ k ≤ K ∧ ¬ IsWellAligned P.αQ f (traj k).Q (traj k).x := by
  rw [unalignedSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_largeDeltaSet_iff :
    k ∈ largeDeltaSet traj Δ K ↔ k ≤ K ∧ Δ ≤ (traj k).Δ := by rw [largeDeltaSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_smallDeltaSet_iff :
    k ∈ smallDeltaSet traj Δ K ↔ k ≤ K ∧ (traj k).Δ < Δ := by rw [smallDeltaSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_linearSet_iff : k ∈ linearSet P f traj K ↔ k ≤ K ∧
    IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat := by
  rw [linearSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_nonLinearSet_iff : k ∈ nonLinearSet P f traj K ↔ k ≤ K ∧
    ¬ IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat := by
  rw [nonLinearSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_resampleSet_iff :
    k ∈ resampleSet traj K ↔ k ≤ K ∧ (traj k).checkModel = false := by
  rw [resampleSet, mem_iterRange_iff]
@[simp, grind =] theorem mem_reuseSet_iff :
    k ∈ reuseSet traj K ↔ k ≤ K ∧ (traj k).checkModel = true := by
  rw [reuseSet, mem_iterRange_iff]
end SetMembershipAPI

section Partitions
variable (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (traj : ℕ → RSDFOState n p) (Δ : ℝ) (K : ℕ)
theorem verySuccSet_subset_succSet : verySuccSet P f traj K ⊆ succSet P f traj K := fun _ hk ↦ by
  rw [mem_verySuccSet_iff] at hk; rw [mem_succSet_iff]
  exact ⟨hk.1, hk.2.1, hk.2.2.1, Or.inl hk.2.2.2⟩
theorem critSet_subset_range : critSet P f traj K ⊆ Finset.range (K + 1) := iterRange_subset _ K
theorem safetySet_subset_range : safetySet P f traj K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem verySuccSet_subset_range : verySuccSet P f traj K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem succSet_subset_range : succSet P f traj K ⊆ Finset.range (K + 1) := iterRange_subset _ K
theorem unsuccSet_subset_range : unsuccSet P f traj K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem alignedSet_subset_range : alignedSet P f traj K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem unalignedSet_subset_range : unalignedSet P f traj K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem largeDeltaSet_subset_range : largeDeltaSet traj Δ K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem smallDeltaSet_subset_range : smallDeltaSet traj Δ K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem linearSet_subset_range : linearSet P f traj K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem nonLinearSet_subset_range : nonLinearSet P f traj K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem resampleSet_subset_range : resampleSet traj K ⊆ Finset.range (K + 1) :=
  iterRange_subset _ K
theorem reuseSet_subset_range : reuseSet traj K ⊆ Finset.range (K + 1) := iterRange_subset _ K

theorem disjoint_critSet_safetySet : Disjoint (critSet P f traj K) (safetySet P f traj K) :=
  iterRange_disjoint K fun _ _ hc hs ↦ hs.1 hc
theorem disjoint_critSet_succSet : Disjoint (critSet P f traj K) (succSet P f traj K) :=
  iterRange_disjoint K fun _ _ hc hs ↦ hs.1 hc
theorem disjoint_critSet_unsuccSet : Disjoint (critSet P f traj K) (unsuccSet P f traj K) :=
  iterRange_disjoint K fun _ _ hc hu ↦ hu.1 hc
theorem disjoint_safetySet_succSet : Disjoint (safetySet P f traj K) (succSet P f traj K) :=
  iterRange_disjoint K fun _ _ hs hsu ↦ not_lt_of_ge hsu.2.1 hs.2
theorem disjoint_safetySet_unsuccSet : Disjoint (safetySet P f traj K) (unsuccSet P f traj K) :=
  iterRange_disjoint K fun _ _ hs hu ↦ not_lt_of_ge hu.2.1 hs.2
theorem disjoint_succSet_unsuccSet : Disjoint (succSet P f traj K) (unsuccSet P f traj K) :=
  iterRange_disjoint K fun _ _ hsu hu ↦ hu.2.2 hsu.2.2

/-- Partition `{0, ..., K} = C ∪ F ∪ S ∪ U` (`eq_35`). -/
theorem crit_union_safety_union_succ_union_unsucc :
    critSet P f traj K ∪ safetySet P f traj K ∪ succSet P f traj K ∪ unsuccSet P f traj K =
      Finset.range (K + 1) := by
  ext k; simp only [Finset.mem_union, mem_critSet_iff, mem_safetySet_iff, mem_succSet_iff,
    mem_unsuccSet_iff, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨fun h ↦ by rcases h with (((h | h) | h) | h) <;> exact h.1, fun hk ↦ ?_⟩
  classical
  by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
  · exact Or.inl (Or.inl (Or.inl ⟨hk, hC⟩))
  · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
    · exact Or.inl (Or.inl (Or.inr ⟨hk, hC, hF⟩))
    · by_cases hS : P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∨
          (P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∧
            IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
      · exact Or.inl (Or.inr ⟨hk, hC, not_lt.mp hF, hS⟩)
      · exact Or.inr ⟨hk, hC, not_lt.mp hF, hS⟩
/-- Cardinality sum `(critSet).card + (safetySet).card + (succSet).card + (unsuccSet).card =
K + 1`. -/
theorem card_critSet_add_safetySet_add_succSet_add_unsuccSet :
    (critSet P f traj K).card + (safetySet P f traj K).card +
      (succSet P f traj K).card + (unsuccSet P f traj K).card = K + 1 := by
  have h12 := disjoint_critSet_safetySet P f traj K
  have h123 := Finset.disjoint_union_left.mpr
    ⟨disjoint_critSet_succSet P f traj K, disjoint_safetySet_succSet P f traj K⟩
  have h1234 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
    ⟨disjoint_critSet_unsuccSet P f traj K, disjoint_safetySet_unsuccSet P f traj K⟩,
    disjoint_succSet_unsuccSet P f traj K⟩
  have hcard := congrArg Finset.card (crit_union_safety_union_succ_union_unsucc P f traj K)
  rwa [Finset.card_union_of_disjoint h1234, Finset.card_union_of_disjoint h123,
    Finset.card_union_of_disjoint h12, Finset.card_range] at hcard

theorem disjoint_alignedSet_unalignedSet :
    Disjoint (alignedSet P f traj K) (unalignedSet P f traj K) :=
  (iterRange_compl_lemmas K fun _ ↦ Iff.rfl).1
theorem alignedSet_union_unalignedSet :
    alignedSet P f traj K ∪ unalignedSet P f traj K = Finset.range (K + 1) :=
  (iterRange_compl_lemmas K fun _ ↦ Iff.rfl).2.1
theorem unalignedSet_eq_sdiff :
    unalignedSet P f traj K = Finset.range (K + 1) \ alignedSet P f traj K :=
  (iterRange_compl_lemmas K fun _ ↦ Iff.rfl).2.2.1
theorem card_alignedSet_add_unalignedSet :
    (alignedSet P f traj K).card + (unalignedSet P f traj K).card = K + 1 :=
  (iterRange_compl_lemmas K fun _ ↦ Iff.rfl).2.2.2

theorem disjoint_largeDeltaSet_smallDeltaSet :
    Disjoint (largeDeltaSet traj Δ K) (smallDeltaSet traj Δ K) :=
  (iterRange_compl_lemmas K fun _ ↦ not_le.symm).1
theorem largeDeltaSet_union_smallDeltaSet :
    largeDeltaSet traj Δ K ∪ smallDeltaSet traj Δ K = Finset.range (K + 1) :=
  (iterRange_compl_lemmas K fun _ ↦ not_le.symm).2.1
theorem smallDeltaSet_eq_sdiff :
    smallDeltaSet traj Δ K = Finset.range (K + 1) \ largeDeltaSet traj Δ K :=
  (iterRange_compl_lemmas K fun _ ↦ not_le.symm).2.2.1
theorem card_largeDeltaSet_add_smallDeltaSet :
    (largeDeltaSet traj Δ K).card + (smallDeltaSet traj Δ K).card = K + 1 :=
  (iterRange_compl_lemmas K fun _ ↦ not_le.symm).2.2.2

theorem disjoint_linearSet_nonLinearSet :
    Disjoint (linearSet P f traj K) (nonLinearSet P f traj K) :=
  (iterRange_compl_lemmas K fun _ ↦ Iff.rfl).1
theorem linearSet_union_nonLinearSet :
    linearSet P f traj K ∪ nonLinearSet P f traj K = Finset.range (K + 1) :=
  (iterRange_compl_lemmas K fun _ ↦ Iff.rfl).2.1
theorem nonLinearSet_eq_sdiff :
    nonLinearSet P f traj K = Finset.range (K + 1) \ linearSet P f traj K :=
  (iterRange_compl_lemmas K fun _ ↦ Iff.rfl).2.2.1
theorem card_linearSet_add_nonLinearSet :
    (linearSet P f traj K).card + (nonLinearSet P f traj K).card = K + 1 :=
  (iterRange_compl_lemmas K fun _ ↦ Iff.rfl).2.2.2

theorem disjoint_resampleSet_reuseSet : Disjoint (resampleSet traj K) (reuseSet traj K) :=
  (iterRange_compl_lemmas K fun _ ↦ (Bool.not_eq_false _).symm.to_iff).1
theorem resampleSet_union_reuseSet :
    resampleSet traj K ∪ reuseSet traj K = Finset.range (K + 1) :=
  (iterRange_compl_lemmas K fun _ ↦ (Bool.not_eq_false _).symm.to_iff).2.1
theorem reuseSet_eq_sdiff : reuseSet traj K = Finset.range (K + 1) \ resampleSet traj K :=
  (iterRange_compl_lemmas K fun _ ↦ (Bool.not_eq_false _).symm.to_iff).2.2.1
theorem card_resampleSet_add_reuseSet :
    (resampleSet traj K).card + (reuseSet traj K).card = K + 1 :=
  (iterRange_compl_lemmas K fun _ ↦ (Bool.not_eq_false _).symm.to_iff).2.2.2
end Partitions

end
end IterationSets

/-! ### Repaired-Trajectory Set-Membership Invariants -/

section TrajectorySetMembership
public section

variable {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}

theorem IsRSDFOTrajectory.zero_mem_resampleSet
    (htraj : IsRSDFOTrajectory P f x₀ traj) (K : ℕ) : 0 ∈ resampleSet traj K :=
  (mem_resampleSet_iff traj K 0).mpr ⟨Nat.zero_le K, htraj.checkModel_zero⟩
theorem IsRSDFOTrajectory.mem_reuseSet_imp_pos
    (htraj : IsRSDFOTrajectory P f x₀ traj) {K k : ℕ} (hk : k ∈ reuseSet traj K) : 0 < k := by
  rw [mem_reuseSet_iff] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [htraj.checkModel_zero] at hk; cases hk.2
  · exact hpos
theorem IsRSDFOTrajectory.mem_reuseSet_imp_mem_linearSet
    (htraj : IsRSDFOTrajectory P f x₀ traj) {K k : ℕ} (hk : k ∈ reuseSet traj K) :
    k ∈ linearSet P f traj K := by
  rw [mem_reuseSet_iff] at hk; rw [mem_linearSet_iff]
  exact ⟨hk.1, (htraj.2.2.2 k).isQFullyLinear_of_checkModel hk.2⟩
theorem IsRSDFOTrajectory.mem_reuseSet_succ_mem_resampleSet
    (htraj : IsRSDFOTrajectory P f x₀ traj) {K k : ℕ} (hk : k ∈ reuseSet traj K)
    (hk1 : k + 1 ≤ K) : k + 1 ∈ resampleSet traj K := by
  rw [mem_reuseSet_iff] at hk; rw [mem_resampleSet_iff]
  exact ⟨hk1, htraj.checkModel_succ_false_of_checkModel hk.2⟩
theorem IsRSDFOTrajectory.mem_nonLinearSet_sdiff_verySuccSet_succ_mem_reuseSet
    (htraj : IsRSDFOTrajectory P f x₀ traj) {K k : ℕ}
    (hk : k ∈ nonLinearSet P f traj K \ verySuccSet P f traj K) (hk1 : k + 1 ≤ K) :
    k + 1 ∈ reuseSet traj K := by
  classical
  rw [Finset.mem_sdiff, mem_nonLinearSet_iff, mem_verySuccSet_iff] at hk
  rcases hk with ⟨⟨_, hnlin⟩, hnotVS⟩
  have hstep := htraj.2.2.2 k; rw [mem_reuseSet_iff]; refine ⟨hk1, ?_⟩
  by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
  · exact (hstep.2.2.2.2.2.2.1 hC).2.2.mpr hnlin
  · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
    · exact (hstep.2.2.2.2.2.2.2.1 hC hF).2.2.mpr hnlin
    · have hs := not_lt.mp hF
      have hlt₂ : rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat < P.η₂ := by
        by_contra hge; exact hnotVS ⟨Nat.le_of_succ_le hk1, hC, hs, not_lt.mp hge⟩
      exact (hstep.2.2.2.2.2.2.2.2 hC hs).2.2.2.2.2.mpr ⟨hlt₂, hnlin⟩

end
end TrajectorySetMembership

end Papers.arxiv_2102_12016
