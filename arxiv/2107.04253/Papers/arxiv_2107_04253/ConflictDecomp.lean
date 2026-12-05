module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Aliaj, Michael Molloy, "Adaptable
   and conflict colouring multigraphs with no cycles of length three or four", arXiv:2107.04253
   (v1), https://arxiv.org/abs/2107.04253, DOI: https://doi.org/10.1002/jgt.22956. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04253.ListConcentration

/-!
# Wasteful Colouring Conflict Decomposition and Talagrand Bounds (`arXiv:2107.04253v1`)

Defines the triangle-free / $C_4$-free decomposition of $t'_{i+1}(v, c)$ into non-$v$ and
$v$-mediated conflict contributions ($X_1, X_2, Y_1, Y_2$) and establishes Talagrand concentration
for $X_1$ and $Y_1$ in Lemma 3.10(b) (``) for Aliaj and Molloy
(`arXiv:2107.04253v1`).

## Main declarations

- **Decomposition predicates & variables**: `cSlotsFinset`, `wOtherFinset`, `conflictOtherPred`,
  `conflictVPred`, `lostOtherPred`, `conflictX₁`, `conflictX₂`, `conflictY₁`, `conflictY₂`,
  `conflictXReal`, `conflictYReal`.
- **Structural & sandwich bounds**: `tPrimeTotal_eq_conflictXReal_sub_conflictYReal`,
  `conflictXReal_sandwich`, `conflictYReal_sandwich`, `conflictY₂_le_conflictX₂`.
- **Talagrand concentration bounds**: `measureReal_abs_conflictX₁_sub_gt_le`,
  `measureReal_abs_conflictY₁_sub_gt_le`.

## Source correspondence

- `arXiv:2107.04253v1`, `` (part `b)`, `X₁`/`Y₁` decomposition and
  Talagrand concentration): `tPrimeTotal_eq_conflictXReal_sub_conflictYReal`,
  `conflictXReal_sandwich`, `conflictYReal_sandwich`, `measureReal_abs_conflictX₁_sub_gt_le`,
  `measureReal_abs_conflictY₁_sub_gt_le`.

## Source notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

open Set Finset Graph MeasureTheory ProbabilityTheory
open scoped Graph ENNReal

section ConflictDecomp

variable {α β : Type*} {G : Graph α β}

private lemma log_nat_pos_decomp {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < Real.log (Δ : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))

/-- Uncolored neighbors of `u` excluding `v`. -/
@[expose] def wOtherFinset [Finite V(G)] (S : PartialListColoring V(G)) (v u : V(G)) :
    Finset V(G) :=
  @Finset.erase _ (Classical.decEq V(G)) (uncolNeighbors G S u) v

lemma wOtherFinset_def [Finite V(G)] (S : PartialListColoring V(G)) (v u : V(G)) :
    wOtherFinset S v u =
      @Finset.erase _ (Classical.decEq V(G)) (uncolNeighbors G S u) v := rfl

/-- Membership characterization for `wOtherFinset`. -/
lemma mem_wOtherFinset [Finite V(G)] {S : PartialListColoring V(G)} {v u w : V(G)} :
    w ∈ wOtherFinset S v u ↔ w ≠ v ∧ w ∈ uncolNeighbors G S u := by
  rw [wOtherFinset_def]
  exact @Finset.mem_erase _ (Classical.decEq V(G)) _ _ _

/-- Truncated slots `k'` of `u` conflicting with `(v, c)`. -/
@[expose] def cSlotsFinset (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ) :
    Finset (Fin (truncSize ε Δ i)) :=
  @Finset.filter (Fin (truncSize ε Δ i))
    (fun k' ↦ hasConstraint o τ v u c (slotColor ε Δ i S u k'))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma cSlotsFinset_def (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ) :
    cSlotsFinset ε Δ i S o τ v u c =
      @Finset.filter (Fin (truncSize ε Δ i))
        (fun k' ↦ hasConstraint o τ v u c (slotColor ε Δ i S u k'))
        (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

@[simp]
lemma mem_cSlotsFinset {ε : ℝ} {Δ i : ℕ} {S : PartialListColoring V(G)}
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} {v u : V(G)} {c : ℕ}
    {k' : Fin (truncSize ε Δ i)} :
    k' ∈ cSlotsFinset ε Δ i S o τ v u c ↔
      hasConstraint o τ v u c (slotColor ε Δ i S u k') := by
  rw [cSlotsFinset_def]
  exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).trans
    (and_iff_right (Finset.mem_univ k'))

/-- Predicate that `u` fails to activate or conflicts with a neighbor `w ≠ v`. -/
@[expose] def conflictOtherPred [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G))
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) : Prop :=
  ¬ isActivated ω u ∨
    ∃ w ∈ wOtherFinset S v u, isActivated ω w ∧
      hasConstraint o τ u w (tentativeColor ε Δ i S ω u) (tentativeColor ε Δ i S ω w)

lemma conflictOtherPred_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G))
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) :
    conflictOtherPred ε Δ i S o τ v ω u =
      (¬ isActivated ω u ∨
        ∃ w ∈ wOtherFinset S v u, isActivated ω w ∧
          hasConstraint o τ u w (tentativeColor ε Δ i S ω u)
            (tentativeColor ε Δ i S ω w)) := rfl

/-- Predicate that `u` activates and conflicts with `v`. -/
@[expose] def conflictVPred (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G))
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) : Prop :=
  isActivated ω u ∧ isActivated ω v ∧
    hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (tentativeColor ε Δ i S ω v)

lemma conflictVPred_def (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G))
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) :
    conflictVPred ε Δ i S o τ v ω u =
      (isActivated ω u ∧ isActivated ω v ∧
        hasConstraint o τ u v (tentativeColor ε Δ i S ω u)
          (tentativeColor ε Δ i S ω v)) := rfl

/-- Predicate that slot `k'` of `u` is lost via equalizing coin or a neighbor `w ≠ v`. -/
@[expose] def lostOtherPred [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G))
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) (k' : Fin (truncSize ε Δ i)) : Prop :=
  ¬ (ω (.inr (u, k')) = true ∧
    ∀ w ∈ wOtherFinset S v u, ¬ (isActivated ω w ∧
      hasConstraint o τ u w (slotColor ε Δ i S u k') (tentativeColor ε Δ i S ω w)))

lemma lostOtherPred_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G))
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) (k' : Fin (truncSize ε Δ i)) :
    lostOtherPred ε Δ i S o τ v ω u k' =
      (¬ (ω (.inr (u, k')) = true ∧
        ∀ w ∈ wOtherFinset S v u, ¬ (isActivated ω w ∧
          hasConstraint o τ u w (slotColor ε Δ i S u k')
            (tentativeColor ε Δ i S ω w)))) := rfl

/-- `X₁` component counting slots `cSlotsFinset` at `u ∈ U` with `conflictOtherPred`. -/
@[expose] def conflictX₁ [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) : ℕ :=
  let _ := Classical.propDecidable
  ∑ u ∈ uncolNeighbors G S v,
    if conflictOtherPred ε Δ i S o τ v ω u then (cSlotsFinset ε Δ i S o τ v u c).card else 0

/-- `X₂` component counting slots `cSlotsFinset` at `u ∈ U` with `conflictVPred`. -/
@[expose] def conflictX₂ [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) : ℕ :=
  let _ := Classical.propDecidable
  ∑ u ∈ uncolNeighbors G S v,
    if conflictVPred ε Δ i S o τ v ω u then (cSlotsFinset ε Δ i S o τ v u c).card else 0

lemma conflictX₂_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :
    conflictX₂ ε Δ i S o τ v c ω =
      @Finset.sum V(G) ℕ _ (uncolNeighbors G S v) fun u ↦
        @ite ℕ (conflictVPred ε Δ i S o τ v ω u) (Classical.propDecidable _)
          (cSlotsFinset ε Δ i S o τ v u c).card 0 := rfl

/-- `conflictX₂` vanishes whenever `v` is not activated. -/
lemma conflictX₂_eq_zero_of_not_isActivated [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    {ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    (hv : ¬ isActivated ω v) :
    conflictX₂ ε Δ i S o τ v c ω = 0 := by
  classical
  rw [conflictX₂_def]
  exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hv

/-- Explicit formula for `conflictX₂` conditioned on `v` activating with slot `kv`. -/
lemma conflictX₂_eq_sum_of_inl_true [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    {ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {kv : Fin (truncSize ε Δ i)} (hv : ω (.inl v) = (true, kv)) :
    (conflictX₂ ε Δ i S o τ v c ω : ℝ) =
      ∑ u ∈ uncolNeighbors G S v,
        @ite ℝ (isActivated ω u ∧
          hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (slotColor ε Δ i S v kv))
          (Classical.propDecidable _) ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) 0 := by
  classical
  rw [conflictX₂_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hiff : conflictVPred ε Δ i S o τ v ω u ↔ (isActivated ω u ∧
      hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (slotColor ε Δ i S v kv)) := by
    simp [conflictVPred_def, isActivated_iff, tentativeColor_def, hv]
  by_cases hc : conflictVPred ε Δ i S o τ v ω u
  · have hc2 := hiff.mp hc
    rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hc).elim,
      Eq.comm,
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hc2).elim]
  · have hc2 : ¬ (isActivated ω u ∧
        hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (slotColor ε Δ i S v kv)) :=
      fun h ↦ hc (hiff.mpr h)
    rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hc h).elim,
      Nat.cast_zero, Eq.comm,
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hc2 h).elim]

/-- Finset of slots at `u` contributing to `Y₁`. -/
@[expose] def conflictY₁Set [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) : Finset (Fin (truncSize ε Δ i)) :=
  @Finset.filter (Fin (truncSize ε Δ i))
    (fun k' ↦ conflictOtherPred ε Δ i S o τ v ω u ∧ lostOtherPred ε Δ i S o τ v ω u k')
    (fun _ ↦ Classical.propDecidable _) (cSlotsFinset ε Δ i S o τ v u c)

/-- Single-neighbor contribution `(conflictY₁Set ...).card` to `conflictY₁`. -/
@[expose] def conflictY₁Term [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) : ℕ :=
  (conflictY₁Set ε Δ i S o τ v c ω u).card

/-- `Y₁` component counting slots in `cSlotsFinset` with `conflictOtherPred ∧ lostOtherPred`. -/
@[expose] def conflictY₁ [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) : ℕ :=
  ∑ u ∈ uncolNeighbors G S v, conflictY₁Term ε Δ i S o τ v c ω u

/-- `Y₂` component counting slots in `cSlotsFinset` with `conflictVPred ∧ lostOtherPred`. -/
@[expose] def conflictY₂ [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) : ℕ :=
  ∑ u ∈ uncolNeighbors G S v,
    (@Finset.filter (Fin (truncSize ε Δ i))
      (fun k' ↦ conflictVPred ε Δ i S o τ v ω u ∧ lostOtherPred ε Δ i S o τ v ω u k')
      (fun _ ↦ Classical.propDecidable _) (cSlotsFinset ε Δ i S o τ v u c)).card

/-- Full `X` component as a real sum over `u ∈ uncolNeighbors G S v`. -/
@[expose] def conflictXReal [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) : ℝ :=
  let _ := Classical.propDecidable
  ∑ u ∈ uncolNeighbors G S v,
    if nextColor ε Δ i S o τ ω u = none then
      ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ)
    else 0

/-- Full `Y` component as a real sum over `u ∈ uncolNeighbors G S v`. -/
@[expose] def conflictYReal [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) : ℝ :=
  ∑ u ∈ uncolNeighbors G S v,
    (((@Finset.filter (Fin (truncSize ε Δ i))
      (fun k' ↦ nextColor ε Δ i S o τ ω u = none ∧ lostOtherPred ε Δ i S o τ v ω u k')
      (fun _ ↦ Classical.propDecidable _) (cSlotsFinset ε Δ i S o τ v u c)).card : ℕ) : ℝ)

/-- The number of conflicting truncated slots at `u` is bounded above by `tParam S o τ v u c`. -/
lemma cSlotsFinset_card_le [Finite V(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {S : PartialListColoring V(G)} (hP : SatisfiesPropertyP ε Δ i o τ S)
    (hL : thresh ε Δ ≤ LSeq ε Δ i) {v u : V(G)} (c : ℕ)
    (hu : u ∈ uncolNeighbors G S v) :
    ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) ≤ (tParam S o τ v u c : ℝ) := by
  classical
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  obtain ⟨hadj, hu_col⟩ := mem_uncolNeighbors.mp hu
  have hcu := truncSize_le_card_lists_of_propertyP hP hLpos hu_col
  have heq := tParam_truncState_eq_card_filter ε Δ i S o τ v u c hadj hu_col hcu
  have hcard_eq : (cSlotsFinset ε Δ i S o τ v u c).card =
      ((Finset.univ : Finset (Fin (truncSize ε Δ i))).filter
        fun k' ↦ hasConstraint o τ v u c (slotColor ε Δ i S u k')).card :=
    congrArg Finset.card (Finset.ext fun k' ↦ by simp)
  rw [hcard_eq]
  exact_mod_cast heq.symm.trans_le (tParam_truncState_le ε Δ i S o τ v u c)

/-- Total conflicting truncated slots over `u ∈ uncolNeighbors G S v` are bounded by
`TSeq ε Δ i`. -/
lemma sum_cSlotsFinset_card_le [Finite V(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {S : PartialListColoring V(G)} (hP : SatisfiesPropertyP ε Δ i o τ S)
    (hL : thresh ε Δ ≤ LSeq ε Δ i) {v : V(G)} (hv : S.color v = none)
    {c : ℕ} (hc : c ∈ S.lists v) :
    ∑ u ∈ uncolNeighbors G S v, ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) ≤ TSeq ε Δ i := by
  calc ∑ u ∈ uncolNeighbors G S v, ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ)
      ≤ ∑ u ∈ uncolNeighbors G S v, (tParam S o τ v u c : ℝ) :=
        Finset.sum_le_sum fun u hu ↦ cSlotsFinset_card_le hε hΔ hP hL c hu
    _ = (tTotal S o τ v c : ℝ) := by
        rw [← Nat.cast_sum, ← tTotal_eq_sum_uncolNeighbors]
    _ ≤ TSeq ε Δ i := hP.tTotal_le hv hc

/-- Triangle-freeness guarantees no uncolored neighbor `z` of `v` lies in `wOtherFinset S v u`.
-/
lemma wOtherFinset_disjoint_uncolNeighbors [G.Loopless] [Finite V(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) (S : PartialListColoring V(G)) (v : V(G)) :
    ∀ u ∈ uncolNeighbors G S v, ∀ z ∈ uncolNeighbors G S v, z ∉ wOtherFinset S v u := by
  intro u hu z hz hmem
  have hadj_vu : G.Adj v.1 u.1 := (mem_uncolNeighbors.mp hu).1
  have hadj_vz : G.Adj v.1 z.1 := (mem_uncolNeighbors.mp hz).1
  have hadj_uz : G.Adj u.1 z.1 := (mem_uncolNeighbors.mp (mem_wOtherFinset.mp hmem).2).1
  exact Graph.NoCycleOfLengthThreeOrFour.not_adj_of_adj hcyc hadj_vu hadj_vz hadj_uz

/-- `C_4`-freeness guarantees each `z ≠ v` belongs to `wOtherFinset S v u` for at most one
`u ∈ uncolNeighbors G S v`. -/
lemma wOtherFinset_unique [G.Loopless] [Finite V(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) (S : PartialListColoring V(G)) (v : V(G)) :
    ∀ z : V(G), z ≠ v → ∀ u₁ ∈ uncolNeighbors G S v, ∀ u₂ ∈ uncolNeighbors G S v,
      z ∈ wOtherFinset S v u₁ → z ∈ wOtherFinset S v u₂ → u₁ = u₂ := by
  intro z hzv u₁ hu₁ u₂ hu₂ hz₁ hz₂
  have hadj_vu₁ : G.Adj v.1 u₁.1 := (mem_uncolNeighbors.mp hu₁).1
  have hadj_vu₂ : G.Adj v.1 u₂.1 := (mem_uncolNeighbors.mp hu₂).1
  have hadj_zu₁ : G.Adj z.1 u₁.1 :=
    (G.adj_comm u₁.1 z.1).1 (mem_uncolNeighbors.mp (mem_wOtherFinset.mp hz₁).2).1
  have hadj_zu₂ : G.Adj z.1 u₂.1 :=
    (G.adj_comm u₂.1 z.1).1 (mem_uncolNeighbors.mp (mem_wOtherFinset.mp hz₂).2).1
  exact Subtype.ext (Graph.NoCycleOfLengthThreeOrFour.eq_of_adj_of_adj
    hcyc (fun h ↦ hzv (Subtype.ext h.symm)) hadj_vu₁ hadj_zu₁ hadj_vu₂ hadj_zu₂)

/-- An uncolored neighbor `u` of `v` stays uncolored iff `conflictOtherPred` or `conflictVPred`
holds at `u`. -/
lemma nextColor_eq_none_iff_conflict [Finite V(G)] {ε : ℝ} {Δ i : ℕ}
    {S : PartialListColoring V(G)} (o : G.Orientation) (τ : E(G) → ℕ × ℕ) {v : V(G)}
    (hv : S.color v = none)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    {u : V(G)} (hu : u ∈ uncolNeighbors G S v) :
    nextColor ε Δ i S o τ ω u = none ↔
      conflictOtherPred ε Δ i S o τ v ω u ∨ conflictVPred ε Δ i S o τ v ω u := by
  obtain ⟨hadj_vu, hu_col⟩ := mem_uncolNeighbors.mp hu
  have hv_mem_u : v ∈ uncolNeighbors G S u :=
    mem_uncolNeighbors.mpr ⟨(G.adj_comm v.1 u.1).1 hadj_vu, hv⟩
  rw [nextColor_eq_none_iff hu_col, conflictOtherPred_def, conflictVPred_def]
  constructor
  · rintro (hnot | ⟨w, hw_mem, hw_act, hw_c⟩)
    · exact .inl (.inl hnot)
    · by_cases hwv : w = v
      · subst hwv
        by_cases hu_act : isActivated ω u
        · exact .inr ⟨hu_act, hw_act, hw_c⟩
        · exact .inl (.inl hu_act)
      · exact .inl (.inr ⟨w, mem_wOtherFinset.mpr ⟨hwv, hw_mem⟩, hw_act, hw_c⟩)
  · rintro ((hnot | ⟨w, hw_mem, hw_act, hw_c⟩) | ⟨_, hv_act, hv_c⟩)
    · exact .inl hnot
    · exact .inr ⟨w, (mem_wOtherFinset.mp hw_mem).2, hw_act, hw_c⟩
    · exact .inr ⟨v, hv_mem_u, hv_act, hv_c⟩

/-- Exact difference decomposition `(tPrimeTotal : ℝ) = conflictXReal - conflictYReal`. -/
lemma tPrimeTotal_eq_conflictXReal_sub_conflictYReal [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :
    (tPrimeTotal ε Δ i S o τ ω v c : ℝ) =
      conflictXReal ε Δ i S o τ v c ω - conflictYReal ε Δ i S o τ v c ω := by
  classical
  rw [tPrimeTotal_eq_sum_uncolNeighbors, Nat.cast_sum]
  dsimp [conflictXReal, conflictYReal]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [tPrimeParam_eq_card_filter ε Δ i S o τ ω hu c]
  by_cases hnc : nextColor ε Δ i S o τ ω u = none
  · simp only [hnc, ↓reduceIte, true_and]
    have hfilt_eq : (Finset.univ : Finset (Fin (truncSize ε Δ i))).filter (fun k' ↦
        hasConstraint o τ v u c (slotColor ε Δ i S u k') ∧
          ω (.inr (u, k')) = true ∧
          ∀ w ∈ (uncolNeighbors G S u).erase v,
            ¬ (isActivated ω w ∧
              hasConstraint o τ u w (slotColor ε Δ i S u k')
                (tentativeColor ε Δ i S ω w))) =
        (cSlotsFinset ε Δ i S o τ v u c).filter
          (fun k' ↦ ¬ lostOtherPred ε Δ i S o τ v ω u k') := by
      ext k'; simp [lostOtherPred_def, wOtherFinset_def]
    have hsdiff : (cSlotsFinset ε Δ i S o τ v u c).filter
          (fun k' ↦ ¬ lostOtherPred ε Δ i S o τ v ω u k') =
        cSlotsFinset ε Δ i S o τ v u c \
          (cSlotsFinset ε Δ i S o τ v u c).filter (lostOtherPred ε Δ i S o τ v ω u) := by
      ext k'; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    have hpart : ((cSlotsFinset ε Δ i S o τ v u c).filter
          (fun k' ↦ ¬ lostOtherPred ε Δ i S o τ v ω u k')).card +
        ((cSlotsFinset ε Δ i S o τ v u c).filter
          (lostOtherPred ε Δ i S o τ v ω u)).card =
        (cSlotsFinset ε Δ i S o τ v u c).card := by
      rw [hsdiff, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
    have hpartR : (((cSlotsFinset ε Δ i S o τ v u c).filter
          (fun k' ↦ ¬ lostOtherPred ε Δ i S o τ v ω u k')).card : ℝ) +
        (((cSlotsFinset ε Δ i S o τ v u c).filter
          (lostOtherPred ε Δ i S o τ v ω u)).card : ℝ) =
        ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) := by
      exact_mod_cast hpart
    have hcard_eq : (@Finset.filter (Fin (truncSize ε Δ i))
          (lostOtherPred ε Δ i S o τ v ω u) (fun _ ↦ Classical.propDecidable _)
          (cSlotsFinset ε Δ i S o τ v u c)).card =
        ((cSlotsFinset ε Δ i S o τ v u c).filter
          (lostOtherPred ε Δ i S o τ v ω u)).card :=
      congrArg Finset.card (Finset.ext fun k' ↦ by simp)
    rw [hfilt_eq, hcard_eq]
    linarith
  · have hf1 : (Finset.univ : Finset (Fin (truncSize ε Δ i))).filter (fun k' ↦
        hasConstraint o τ v u c (slotColor ε Δ i S u k') ∧
          nextColor ε Δ i S o τ ω u = none ∧
          ω (.inr (u, k')) = true ∧
          ∀ w ∈ (uncolNeighbors G S u).erase v,
            ¬ (isActivated ω w ∧
              hasConstraint o τ u w (slotColor ε Δ i S u k')
                (tentativeColor ε Δ i S ω w))) = ∅ := by
      ext k'; simp [hnc]
    have hf2 : (cSlotsFinset ε Δ i S o τ v u c).filter
        (fun k' ↦ nextColor ε Δ i S o τ ω u = none ∧
          lostOtherPred ε Δ i S o τ v ω u k') = ∅ := by
      ext k'; simp [hnc]
    have hf2c : (@Finset.filter (Fin (truncSize ε Δ i))
        (fun k' ↦ nextColor ε Δ i S o τ ω u = none ∧ lostOtherPred ε Δ i S o τ v ω u k')
        (fun _ ↦ Classical.propDecidable _) (cSlotsFinset ε Δ i S o τ v u c)).card = 0 := by
      rw [← Finset.card_empty, ← hf2]
      congr 1; ext k'; simp [hnc]
    rw [hf1, hf2c]
    simp [hnc]

/-- Sandwich bound `conflictX₁ ≤ conflictXReal ≤ conflictX₁ + conflictX₂`. -/
lemma conflictXReal_sandwich [Finite V(G)] {ε : ℝ} {Δ i : ℕ} {S : PartialListColoring V(G)}
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} {v : V(G)} (hv : S.color v = none) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :
    (conflictX₁ ε Δ i S o τ v c ω : ℝ) ≤ conflictXReal ε Δ i S o τ v c ω ∧
      conflictXReal ε Δ i S o τ v c ω ≤
        (conflictX₁ ε Δ i S o τ v c ω : ℝ) + (conflictX₂ ε Δ i S o τ v c ω : ℝ) := by
  classical
  dsimp [conflictX₁, conflictX₂, conflictXReal]
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun u hu ↦ ?_, Finset.sum_le_sum fun u hu ↦ ?_⟩ <;>
  · have hiff := nextColor_eq_none_iff_conflict o τ hv ω hu
    by_cases h1 : conflictOtherPred ε Δ i S o τ v ω u <;>
      by_cases h2 : conflictVPred ε Δ i S o τ v ω u <;>
      simp [hiff, h1, h2]

/-- Sandwich bound `conflictY₁ ≤ conflictYReal ≤ conflictY₁ + conflictY₂`. -/
lemma conflictYReal_sandwich [Finite V(G)] {ε : ℝ} {Δ i : ℕ} {S : PartialListColoring V(G)}
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} {v : V(G)} (hv : S.color v = none) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :
    (conflictY₁ ε Δ i S o τ v c ω : ℝ) ≤ conflictYReal ε Δ i S o τ v c ω ∧
      conflictYReal ε Δ i S o τ v c ω ≤
        (conflictY₁ ε Δ i S o τ v c ω : ℝ) + (conflictY₂ ε Δ i S o τ v c ω : ℝ) := by
  classical
  dsimp [conflictY₁, conflictY₂, conflictY₁Term, conflictY₁Set, conflictYReal]
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun u hu ↦ ?_, Finset.sum_le_sum fun u hu ↦ ?_⟩
  · refine Nat.cast_le.mpr (Finset.card_le_card fun k' hk' ↦ ?_)
    simp only [Finset.mem_filter, nextColor_eq_none_iff_conflict o τ hv ω hu] at hk' ⊢
    exact ⟨hk'.1, .inl hk'.2.1, hk'.2.2⟩
  · rw [← Nat.cast_add]
    refine Nat.cast_le.mpr ?_
    have hunion : (cSlotsFinset ε Δ i S o τ v u c).filter (fun k' ↦
          nextColor ε Δ i S o τ ω u = none ∧ lostOtherPred ε Δ i S o τ v ω u k') ⊆
        (cSlotsFinset ε Δ i S o τ v u c).filter
          (fun k' ↦ conflictOtherPred ε Δ i S o τ v ω u ∧ lostOtherPred ε Δ i S o τ v ω u k') ∪
        (cSlotsFinset ε Δ i S o τ v u c).filter
          (fun k' ↦ conflictVPred ε Δ i S o τ v ω u ∧ lostOtherPred ε Δ i S o τ v ω u k') := by
      intro k' hk'
      simp only [Finset.mem_filter, nextColor_eq_none_iff_conflict o τ hv ω hu,
        Finset.mem_union] at hk' ⊢
      rcases hk'.2.1 with h1 | h2
      · exact .inl ⟨hk'.1, h1, hk'.2.2⟩
      · exact .inr ⟨hk'.1, h2, hk'.2.2⟩
    calc (@Finset.filter (Fin (truncSize ε Δ i))
            (fun k' ↦ nextColor ε Δ i S o τ ω u = none ∧ lostOtherPred ε Δ i S o τ v ω u k')
            (fun _ ↦ Classical.propDecidable _) (cSlotsFinset ε Δ i S o τ v u c)).card
        = ((cSlotsFinset ε Δ i S o τ v u c).filter (fun k' ↦
            nextColor ε Δ i S o τ ω u = none ∧ lostOtherPred ε Δ i S o τ v ω u k')).card := by
          congr 1; ext k'; simp
      _ ≤ ((cSlotsFinset ε Δ i S o τ v u c).filter
              (fun k' ↦ conflictOtherPred ε Δ i S o τ v ω u ∧
                lostOtherPred ε Δ i S o τ v ω u k')).card +
            ((cSlotsFinset ε Δ i S o τ v u c).filter
              (fun k' ↦ conflictVPred ε Δ i S o τ v ω u ∧
                lostOtherPred ε Δ i S o τ v ω u k')).card :=
          (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
      _ = _ := by
          congr 1 <;> congr 1 <;> ext k' <;> simp

/-- Pointwise dominance `conflictY₂ ≤ conflictX₂`. -/
lemma conflictY₂_le_conflictX₂ [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :
    (conflictY₂ ε Δ i S o τ v c ω : ℝ) ≤ (conflictX₂ ε Δ i S o τ v c ω : ℝ) := by
  classical
  dsimp [conflictY₂, conflictX₂]
  rw [Nat.cast_sum, Nat.cast_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hcv : conflictVPred ε Δ i S o τ v ω u
  · simp only [hcv, ↓reduceIte]
    exact_mod_cast Finset.card_filter_le _ _
  · have hemp : (@Finset.filter (Fin (truncSize ε Δ i))
        (fun k' ↦ conflictVPred ε Δ i S o τ v ω u ∧ lostOtherPred ε Δ i S o τ v ω u k')
        (fun _ ↦ Classical.propDecidable _) (cSlotsFinset ε Δ i S o τ v u c)) = ∅ := by
      ext k'; simp [hcv]
    rw [hemp]; simp [hcv]

/-- Congruence of `conflictOtherPred` under coordinate agreement on `u` and `wOtherFinset`. -/
lemma conflictOtherPred_congr [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G))
    {x₁ x₂ : ∀ j : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) j} {u : V(G)}
    (hu : x₁ (.inl u) = x₂ (.inl u))
    (hw : ∀ w ∈ wOtherFinset S v u, x₁ (.inl w) = x₂ (.inl w)) :
    conflictOtherPred ε Δ i S o τ v x₁ u ↔ conflictOtherPred ε Δ i S o τ v x₂ u := by
  dsimp [conflictOtherPred]
  rw [isActivated_congr hu, tentativeColor_congr ε Δ i S hu]
  refine or_congr_right (exists_congr fun w ↦ and_congr_right fun hwm ↦ ?_)
  rw [isActivated_congr (hw w hwm), tentativeColor_congr ε Δ i S (hw w hwm)]

/-- Congruence of `lostOtherPred` under coordinate agreement on `(u, k')` and `wOtherFinset`.
-/
lemma lostOtherPred_congr [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G))
    {x₁ x₂ : ∀ j : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) j}
    {u : V(G)} {k' : Fin (truncSize ε Δ i)} (hk' : x₁ (.inr (u, k')) = x₂ (.inr (u, k')))
    (hw : ∀ w ∈ wOtherFinset S v u, x₁ (.inl w) = x₂ (.inl w)) :
    lostOtherPred ε Δ i S o τ v x₁ u k' ↔ lostOtherPred ε Δ i S o τ v x₂ u k' := by
  dsimp [lostOtherPred]
  rw [hk']
  refine not_congr (and_congr_right fun _ ↦ forall₂_congr fun w hwm ↦ ?_)
  rw [isActivated_congr (hw w hwm), tentativeColor_congr ε Δ i S (hw w hwm)]

private lemma conflictStep_qT_ge_one {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    (hT : thresh ε Δ ≤ TSeq ε Δ i) :
    1 ≤ TSeq ε Δ i ^ (1 / 2 - beta ε) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hth1000 := one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ
  exact Real.one_le_rpow (by linarith) (by linarith [beta_lt_half hε])

private lemma sum_uncol_inl_bounded_diff [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    (hT : thresh ε Δ ≤ TSeq ε Δ i) {v : V(G)} (c : ℕ)
    (F : (∀ j : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) j) → V(G) → ℕ)
    (hF_le : ∀ ω, ∀ u ∈ uncolNeighbors G S v, F ω u ≤ (cSlotsFinset ε Δ i S o τ v u c).card)
    (hF_congr : ∀ {x₁ x₂ u}, u ∈ uncolNeighbors G S v →
      x₁ (.inl u) = x₂ (.inl u) →
      (∀ w ∈ wOtherFinset S v u, x₁ (.inl w) = x₂ (.inl w)) →
      (∀ k' : Fin (truncSize ε Δ i), x₁ (.inr (u, k')) = x₂ (.inr (u, k'))) →
      F x₁ u = F x₂ u)
    {z : V(G)} {x₁ x₂ : ∀ j : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) j}
    (hagree : ∀ j, j ≠ .inl z → x₁ j = x₂ j) :
    ((∑ u ∈ uncolNeighbors G S v, F x₁ u : ℕ) : ℝ) -
      ((∑ u ∈ uncolNeighbors G S v, F x₂ u : ℕ) : ℝ) ≤ TSeq ε Δ i ^ (1 / 2 - beta ε) := by
  classical
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hqT1 := conflictStep_qT_ge_one hε hΔ hT
  have hCS_qT : ∀ u ∈ uncolNeighbors G S v,
      ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) ≤ TSeq ε Δ i ^ (1 / 2 - beta ε) :=
    fun u hu ↦ (cSlotsFinset_card_le hε hΔ hP hL c hu).trans
      (tParam_le_rpow_half_sub_beta hε h2 hD S v u c hT)
  have hv_not_U : v ∉ uncolNeighbors G S v :=
    fun h ↦ not_mem_neighborFinset_self v (uncolNeighbors_subset_neighborFinset S v h)
  have hW_disj := wOtherFinset_disjoint_uncolNeighbors hcyc S v
  have hW_uniq := wOtherFinset_unique hcyc S v
  by_cases hzv : z = v
  · rcases hzv with rfl
    have heq : ∑ u ∈ uncolNeighbors G S z, F x₁ u = ∑ u ∈ uncolNeighbors G S z, F x₂ u :=
      Finset.sum_congr rfl fun u hu ↦ hF_congr hu
        (hagree (.inl u) fun h ↦ hv_not_U (Sum.inl.inj h ▸ hu))
        (fun w hwm ↦ hagree (.inl w) fun h ↦ (mem_wOtherFinset.mp hwm).1 (Sum.inl.inj h))
        (fun k' ↦ hagree (.inr (u, k')) (by simp))
    rw [heq]; linarith
  · by_cases hzU : z ∈ uncolNeighbors G S v
    · have herase : ∀ u ∈ (uncolNeighbors G S v).erase z, F x₁ u = F x₂ u := by
        intro u hu
        obtain ⟨huz, huU⟩ := Finset.mem_erase.mp hu
        refine hF_congr huU (hagree (.inl u) fun h ↦ huz (Sum.inl.inj h)) (fun w hwm ↦ ?_)
          (fun k' ↦ hagree (.inr (u, k')) (by simp))
        by_cases hwz : w = z
        · exact absurd (hwz ▸ hwm) (hW_disj u huU z hzU)
        · exact hagree (.inl w) fun h ↦ hwz (Sum.inl.inj h)
      rw [← Finset.add_sum_erase (uncolNeighbors G S v) _ hzU,
        ← Finset.add_sum_erase (uncolNeighbors G S v) _ hzU,
        Finset.sum_congr rfl herase]
      push_cast
      have hle : (F x₁ z : ℝ) ≤ TSeq ε Δ i ^ (1 / 2 - beta ε) :=
        (Nat.cast_le.mpr (hF_le x₁ z hzU)).trans (hCS_qT z hzU)
      linarith [(Nat.cast_nonneg (F x₂ z) : (0 : ℝ) ≤ (F x₂ z : ℝ))]
    · by_cases hex : ∃ u₀ ∈ uncolNeighbors G S v, z ∈ wOtherFinset S v u₀
      · obtain ⟨u₀, hu₀U, hzWu₀⟩ := hex
        have herase : ∀ u ∈ (uncolNeighbors G S v).erase u₀, F x₁ u = F x₂ u := by
          intro u hu
          obtain ⟨huu₀, huU⟩ := Finset.mem_erase.mp hu
          refine hF_congr huU (hagree (.inl u) fun h ↦ hzU (Sum.inl.inj h ▸ huU))
            (fun w hwm ↦ ?_) (fun k' ↦ hagree (.inr (u, k')) (by simp))
          by_cases hwz : w = z
          · exact absurd (hwz ▸ hwm) fun hmem ↦ huu₀ (hW_uniq z hzv u huU u₀ hu₀U hmem hzWu₀)
          · exact hagree (.inl w) fun h ↦ hwz (Sum.inl.inj h)
        rw [← Finset.add_sum_erase (uncolNeighbors G S v) _ hu₀U,
          ← Finset.add_sum_erase (uncolNeighbors G S v) _ hu₀U,
          Finset.sum_congr rfl herase]
        push_cast
        have hle : (F x₁ u₀ : ℝ) ≤ TSeq ε Δ i ^ (1 / 2 - beta ε) :=
          (Nat.cast_le.mpr (hF_le x₁ u₀ hu₀U)).trans (hCS_qT u₀ hu₀U)
        linarith [(Nat.cast_nonneg (F x₂ u₀) : (0 : ℝ) ≤ (F x₂ u₀ : ℝ))]
      · push Not at hex
        have heq : ∑ u ∈ uncolNeighbors G S v, F x₁ u = ∑ u ∈ uncolNeighbors G S v, F x₂ u :=
          Finset.sum_congr rfl fun u hu ↦
            hF_congr hu (hagree (.inl u) fun h ↦ hzU (Sum.inl.inj h ▸ hu))
              (fun w hwm ↦ by
                by_cases hwz : w = z
                · exact absurd (hwz ▸ hwm) (hex u hu)
                · exact hagree (.inl w) fun h ↦ hwz (Sum.inl.inj h))
              (fun k' ↦ hagree (.inr (u, k')) (by simp))
        rw [heq]; linarith

/-- Talagrand concentration for `conflictX₁` within `(1 / 8) * TSeq ε Δ i ^ (1 - beta ε / 2)`. -/
theorem measureReal_abs_conflictX₁_sub_gt_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    (hT : thresh ε Δ ≤ TSeq ε Δ i) {v : V(G)} (hv : S.color v = none)
    {c : ℕ} (hc : c ∈ S.lists v) :
    (stepMeasure ε Δ i S o τ).real {ω |
      (1 / 8 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
        |(conflictX₁ ε Δ i S o τ v c ω : ℝ) -
          ∫ ω', (conflictX₁ ε Δ i S o τ v c ω' : ℝ) ∂(stepMeasure ε Δ i S o τ)|} <
      (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
  classical
  let m := truncSize ε Δ i
  refine talagrand_r_three_bound hε hΔ S o τ hT (conflictX₁ ε Δ i S o τ v c)
    (fun ω ↦ ?_) ?_ ?_
  · refine le_trans ?_ (sum_cSlotsFinset_card_le hε hΔ hP hL hv hc)
    dsimp [conflictX₁]; rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun u _ ↦ by split_ifs <;> simp
  · rw [hasBoundedDifferences_iff]
    intro idx ω₁ ω₂ hdiff
    let F : (∀ j : TrialIdx V(G) m, TrialCoord m j) → V(G) → ℕ := fun ω u ↦
      if conflictOtherPred ε Δ i S o τ v ω u then (cSlotsFinset ε Δ i S o τ v u c).card else 0
    have hF_le : ∀ ω, ∀ u ∈ uncolNeighbors G S v, F ω u ≤ (cSlotsFinset ε Δ i S o τ v u c).card :=
      fun _ _ _ ↦ by dsimp [F]; split_ifs <;> simp
    have hF_congr : ∀ {x₁ x₂ u}, u ∈ uncolNeighbors G S v →
        x₁ (.inl u) = x₂ (.inl u) →
        (∀ w ∈ wOtherFinset S v u, x₁ (.inl w) = x₂ (.inl w)) →
        (∀ k' : Fin m, x₁ (.inr (u, k')) = x₂ (.inr (u, k'))) →
        F x₁ u = F x₂ u := by
      intro x₁ x₂ u _ hu hw _
      dsimp [F]
      simp [conflictOtherPred_congr ε Δ i S o τ v hu hw]
    have hsingle : ∀ x₁ x₂ : ∀ j : TrialIdx V(G) m, TrialCoord m j,
        (∀ j, j ≠ idx → x₁ j = x₂ j) →
        (conflictX₁ ε Δ i S o τ v c x₁ : ℝ) - (conflictX₁ ε Δ i S o τ v c x₂ : ℝ) ≤
          TSeq ε Δ i ^ (1 / 2 - beta ε) := by
      intro x₁ x₂ hagree
      cases idx with
      | inr _ =>
        have heq : conflictX₁ ε Δ i S o τ v c x₁ = conflictX₁ ε Δ i S o τ v c x₂ :=
          Finset.sum_congr rfl fun u _ ↦ by
            have hiff := conflictOtherPred_congr ε Δ i S o τ v (hagree (.inl u) (by simp))
              (fun w _ ↦ hagree (.inl w) (by simp))
            simp [hiff]
        rw [heq]; linarith [conflictStep_qT_ge_one hε hΔ hT]
      | inl z =>
        exact sum_uncol_inl_bounded_diff hcyc hε hΔ hD hP hL hT c F hF_le hF_congr hagree
    exact abs_sub_le_iff.mpr ⟨hsingle ω₁ ω₂ hdiff,
      hsingle ω₂ ω₁ fun j hj ↦ (hdiff j hj).symm⟩
  · intro ω k hk
    let U_act := (uncolNeighbors G S v).filter (fun u ↦ conflictOtherPred ε Δ i S o τ v ω u)
    have hX1_eq : conflictX₁ ε Δ i S o τ v c ω =
        ∑ u ∈ U_act, (cSlotsFinset ε Δ i S o τ v u c).card := by
      dsimp [conflictX₁, U_act]; rw [Finset.sum_filter]
    rw [hX1_eq] at hk
    obtain ⟨U', hU'_sub, hU'_card, hU'_sum⟩ :=
      exists_subset_sum_ge U_act (fun u ↦ (cSlotsFinset ε Δ i S o τ v u c).card) hk
    let coordsU : V(G) → Finset (TrialIdx V(G) m) := fun u ↦
      if _ : isActivated ω u then
        if hw : ∃ w ∈ wOtherFinset S v u, isActivated ω w ∧
            hasConstraint o τ u w (tentativeColor ε Δ i S ω u) (tentativeColor ε Δ i S ω w) then
          {.inl u, .inl (Classical.choose hw)}
        else {.inl u}
      else {.inl u}
    refine ⟨U'.biUnion coordsU, ?_, ?_⟩
    · have hcard_le : ∀ u ∈ U', (coordsU u).card ≤ 3 := fun u _ ↦ by
        dsimp only [coordsU]
        split_ifs
        · exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]; omega)
        · simp
        · simp
      exact Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum hcard_le).trans (by rw [Finset.sum_const, smul_eq_mul]; omega))
    · intro ω' hagree
      have hU'_sub' : U' ⊆ (uncolNeighbors G S v).filter
          (fun u ↦ conflictOtherPred ε Δ i S o τ v ω' u) := by
        intro u hu
        have hu_act := hU'_sub hu
        rw [Finset.mem_filter] at hu_act ⊢
        refine ⟨hu_act.1, ?_⟩
        have hu_eq : ω' (.inl u) = ω (.inl u) := by
          apply hagree _ (Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩)
          dsimp only [coordsU]; split_ifs <;> simp
        by_cases hact : isActivated ω u
        · rcases hu_act.2 with hnot' | hw
          · exact absurd hact hnot'
          · have hcond : ∃ w ∈ wOtherFinset S v u, isActivated ω w ∧
                hasConstraint o τ u w (tentativeColor ε Δ i S ω u)
                  (tentativeColor ε Δ i S ω w) := hw
            have hspec := Classical.choose_spec hcond
            have hw_eq : ω' (.inl (Classical.choose hcond)) =
                ω (.inl (Classical.choose hcond)) := by
              apply hagree _ (Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩)
              dsimp only [coordsU]
              rw [dite_eq_left hact, dite_eq_left hcond]
              simp
            refine .inr ⟨Classical.choose hcond, hspec.1,
              (isActivated_congr hw_eq).mpr hspec.2.1, ?_⟩
            rw [tentativeColor_congr ε Δ i S hu_eq, tentativeColor_congr ε Δ i S hw_eq]
            exact hspec.2.2
        · exact .inl fun h ↦ hact ((isActivated_congr hu_eq).mp h)
      have hX1_eq' : conflictX₁ ε Δ i S o τ v c ω' =
          ∑ u ∈ (uncolNeighbors G S v).filter (fun u ↦ conflictOtherPred ε Δ i S o τ v ω' u),
            (cSlotsFinset ε Δ i S o τ v u c).card := by
        dsimp [conflictX₁]; rw [Finset.sum_filter]
      rw [hX1_eq']
      exact hU'_sum.trans (Finset.sum_le_sum_of_subset hU'_sub')

/-- Talagrand concentration for `conflictY₁` within `(1 / 8) * TSeq ε Δ i ^ (1 - beta ε / 2)`. -/
theorem measureReal_abs_conflictY₁_sub_gt_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    (hT : thresh ε Δ ≤ TSeq ε Δ i) {v : V(G)} (hv : S.color v = none)
    {c : ℕ} (hc : c ∈ S.lists v) :
    (stepMeasure ε Δ i S o τ).real {ω |
      (1 / 8 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
        |(conflictY₁ ε Δ i S o τ v c ω : ℝ) -
          ∫ ω', (conflictY₁ ε Δ i S o τ v c ω' : ℝ) ∂(stepMeasure ε Δ i S o τ)|} <
      (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
  classical
  let m := truncSize ε Δ i
  have hqT1 := conflictStep_qT_ge_one hε hΔ hT
  let F := conflictY₁Term ε Δ i S o τ v c
  have hF_le : ∀ ω, ∀ u ∈ uncolNeighbors G S v, F ω u ≤ (cSlotsFinset ε Δ i S o τ v u c).card :=
    fun ω u _ ↦ @Finset.card_filter_le _ (cSlotsFinset ε Δ i S o τ v u c) _
      (fun _ ↦ Classical.propDecidable _)
  refine talagrand_r_three_bound hε hΔ S o τ hT (conflictY₁ ε Δ i S o τ v c)
    (fun ω ↦ ?_) ?_ ?_
  · refine le_trans ?_ (sum_cSlotsFinset_card_le hε hΔ hP hL hv hc)
    dsimp [conflictY₁]; rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun u hu ↦ Nat.cast_le.mpr (hF_le ω u hu)
  · rw [hasBoundedDifferences_iff]
    intro idx ω₁ ω₂ hdiff
    have hF_congr : ∀ {x₁ x₂ u}, u ∈ uncolNeighbors G S v →
        x₁ (.inl u) = x₂ (.inl u) →
        (∀ w ∈ wOtherFinset S v u, x₁ (.inl w) = x₂ (.inl w)) →
        (∀ k' : Fin m, x₁ (.inr (u, k')) = x₂ (.inr (u, k'))) →
        F x₁ u = F x₂ u := by
      intro x₁ x₂ u _ hu hw hk'
      dsimp [F, conflictY₁Term, conflictY₁Set]; congr 1; ext k'
      simp only [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
      exact and_congr_right fun _ ↦ and_congr
        (conflictOtherPred_congr ε Δ i S o τ v hu hw)
        (lostOtherPred_congr ε Δ i S o τ v (hk' k') hw)
    have hsingle : ∀ x₁ x₂ : ∀ j : TrialIdx V(G) m, TrialCoord m j,
        (∀ j, j ≠ idx → x₁ j = x₂ j) →
        (conflictY₁ ε Δ i S o τ v c x₁ : ℝ) - (conflictY₁ ε Δ i S o τ v c x₂ : ℝ) ≤
          TSeq ε Δ i ^ (1 / 2 - beta ε) := by
      intro x₁ x₂ hagree
      cases idx with
      | inr zs =>
        rcases zs with ⟨z, s⟩
        by_cases hzU : z ∈ uncolNeighbors G S v
        · have herase : ∀ u ∈ (uncolNeighbors G S v).erase z, F x₁ u = F x₂ u := by
            intro u hu
            obtain ⟨huz, huU⟩ := Finset.mem_erase.mp hu
            exact hF_congr huU (hagree (.inl u) (by simp))
              (fun w _ ↦ hagree (.inl w) (by simp))
              (fun k' ↦ hagree (.inr (u, k')) (by simp [huz]))
          dsimp [conflictY₁]
          rw [← Finset.add_sum_erase (uncolNeighbors G S v) _ hzU,
            ← Finset.add_sum_erase (uncolNeighbors G S v) _ hzU, Finset.sum_congr rfl herase]
          push_cast
          let F₁ := conflictY₁Set ε Δ i S o τ v c x₁ z
          let F₂ := conflictY₁Set ε Δ i S o τ v c x₂ z
          have hsub : F₁ \ F₂ ⊆ {s} := by
            intro k' hk'
            dsimp only [F₁, F₂, conflictY₁Set] at hk' ⊢
            rw [Finset.mem_sdiff] at hk'
            have h1 := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hk'.1
            rw [Finset.mem_singleton]
            by_contra hks
            apply hk'.2
            have hco := (conflictOtherPred_congr ε Δ i S o τ v (hagree (.inl z) (by simp))
              (fun w _ ↦ hagree (.inl w) (by simp))).mp h1.2.1
            have hlo := (lostOtherPred_congr ε Δ i S o τ v
              (hagree (.inr (z, k')) (by simp [hks]))
              (fun w _ ↦ hagree (.inl w) (by simp))).mp h1.2.2
            exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
              ⟨h1.1, hco, hlo⟩
          have hs_le : (({s} : Finset (Fin m)).card : ℝ) ≤ TSeq ε Δ i ^ (1 / 2 - beta ε) := by
            rw [Finset.card_singleton, Nat.cast_one]; exact hqT1
          dsimp only [F, conflictY₁Term]
          linarith [card_sdiff_bound_of_subset F₁ F₂ {s} hsub, hs_le]
        · have heq : conflictY₁ ε Δ i S o τ v c x₁ = conflictY₁ ε Δ i S o τ v c x₂ :=
            Finset.sum_congr rfl fun u hu ↦
              hF_congr hu (hagree (.inl u) (by simp))
                (fun w _ ↦ hagree (.inl w) (by simp))
                (fun k' ↦ hagree (.inr (u, k')) fun h ↦
                  hzU (by rcases Prod.mk.inj (Sum.inr.inj h) with ⟨rfl, _⟩; exact hu))
          rw [heq]; linarith
      | inl z =>
        simpa [conflictY₁, F] using
          sum_uncol_inl_bounded_diff hcyc hε hΔ hD hP hL hT c F hF_le hF_congr hagree
    exact abs_sub_le_iff.mpr ⟨hsingle ω₁ ω₂ hdiff,
      hsingle ω₂ ω₁ fun j hj ↦ (hdiff j hj).symm⟩
  · intro ω k hk
    let sig : (∀ idx : TrialIdx V(G) m, TrialCoord m idx) → Finset (Σ _ : V(G), Fin m) :=
      fun ω' ↦ (uncolNeighbors G S v).sigma fun u ↦ conflictY₁Set ε Δ i S o τ v c ω' u
    have hY1_sig : ∀ ω', conflictY₁ ε Δ i S o τ v c ω' = (sig ω').card := fun ω' ↦ by
      dsimp [conflictY₁, conflictY₁Term, sig]; rw [Finset.card_sigma]
    rw [hY1_sig ω] at hk
    obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hk
    let c1Of : V(G) → Finset (TrialIdx V(G) m) := fun u ↦
      if _ : isActivated ω u then
        if hw : ∃ w ∈ wOtherFinset S v u, isActivated ω w ∧
            hasConstraint o τ u w (tentativeColor ε Δ i S ω u) (tentativeColor ε Δ i S ω w) then
          {.inl u, .inl (Classical.choose hw)}
        else {.inl u}
      else {.inl u}
    let c2Of : V(G) → Fin m → Finset (TrialIdx V(G) m) := fun u k' ↦
      if _ : ω (.inr (u, k')) = true then
        if hw : ∃ w ∈ wOtherFinset S v u, isActivated ω w ∧
            hasConstraint o τ u w (slotColor ε Δ i S u k') (tentativeColor ε Δ i S ω w) then
          {.inl (Classical.choose hw)}
        else {.inr (u, k')}
      else {.inr (u, k')}
    let coordsP : (Σ _ : V(G), Fin m) → Finset (TrialIdx V(G) m) := fun p ↦
      c1Of p.1 ∪ c2Of p.1 p.2
    refine ⟨K.biUnion coordsP, ?_, ?_⟩
    · have hcard_le : ∀ p ∈ K, (coordsP p).card ≤ 3 := fun p _ ↦ by
        dsimp [coordsP]
        have hc1 : (c1Of p.1).card ≤ 2 := by
          dsimp only [c1Of]; split_ifs
          · exact (Finset.card_insert_le _ _).trans (by simp)
          · simp
          · simp
        have hc2 : (c2Of p.1 p.2).card ≤ 1 := by
          dsimp only [c2Of]; split_ifs <;> simp
        exact (Finset.card_union_le _ _).trans (by omega)
      exact Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum hcard_le).trans (by rw [Finset.sum_const, smul_eq_mul]; omega))
    · intro ω' hagree
      rw [hY1_sig ω', ← hK_card]
      refine Finset.card_le_card fun p hp ↦ ?_
      have hpS := hK_sub hp
      rw [Finset.mem_sigma] at hpS ⊢
      rcases p with ⟨u, k'⟩
      have hp2 := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hpS.2
      refine ⟨hpS.1, (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
        ⟨hp2.1, ?_, ?_⟩⟩
      · have hu_eq : ω' (.inl u) = ω (.inl u) := by
          apply hagree _ (Finset.mem_biUnion.mpr ⟨⟨u, k'⟩, hp, Finset.mem_union_left _ ?_⟩)
          dsimp only [c1Of]; split_ifs <;> simp
        by_cases hact : isActivated ω u
        · rcases hp2.2.1 with hnot' | hw
          · exact absurd hact hnot'
          · have hcond : ∃ w ∈ wOtherFinset S v u, isActivated ω w ∧
                hasConstraint o τ u w (tentativeColor ε Δ i S ω u)
                  (tentativeColor ε Δ i S ω w) := hw
            have hspec := Classical.choose_spec hcond
            have hw_eq : ω' (.inl (Classical.choose hcond)) =
                ω (.inl (Classical.choose hcond)) := by
              apply hagree _ (Finset.mem_biUnion.mpr ⟨⟨u, k'⟩, hp, Finset.mem_union_left _ ?_⟩)
              dsimp only [c1Of]
              rw [dite_eq_left hact, dite_eq_left hcond]
              simp
            refine .inr ⟨Classical.choose hcond, hspec.1,
              (isActivated_congr hw_eq).mpr hspec.2.1, ?_⟩
            rw [tentativeColor_congr ε Δ i S hu_eq, tentativeColor_congr ε Δ i S hw_eq]
            exact hspec.2.2
        · exact .inl fun h ↦ hact ((isActivated_congr hu_eq).mp h)
      · by_cases hcoin : ω (.inr (u, k')) = true
        · have hnot_all : ¬ ∀ w ∈ wOtherFinset S v u, ¬ (isActivated ω w ∧
              hasConstraint o τ u w (slotColor ε Δ i S u k') (tentativeColor ε Δ i S ω w)) :=
            fun hall ↦ hp2.2.2 ⟨hcoin, hall⟩
          push Not at hnot_all
          have hspec := Classical.choose_spec hnot_all
          have hw_eq : ω' (.inl (Classical.choose hnot_all)) =
              ω (.inl (Classical.choose hnot_all)) := by
            apply hagree _ (Finset.mem_biUnion.mpr ⟨⟨u, k'⟩, hp, Finset.mem_union_right _ ?_⟩)
            dsimp only [c2Of]
            rw [dite_eq_left hcoin, dite_eq_left hnot_all]
            simp
          intro h
          exact h.2 _ hspec.1 ⟨(isActivated_congr hw_eq).mpr hspec.2.1,
            tentativeColor_congr ε Δ i S hw_eq ▸ hspec.2.2⟩
        · have hcoin_eq : ω' (.inr (u, k')) = ω (.inr (u, k')) := by
            apply hagree _ (Finset.mem_biUnion.mpr ⟨⟨u, k'⟩, hp, Finset.mem_union_right _ ?_⟩)
            dsimp only [c2Of]
            rw [dite_eq_right hcoin]
            simp
          intro h; exact hcoin (hcoin_eq ▸ h.1)

end ConflictDecomp

end Papers.arxiv_2107_04253
