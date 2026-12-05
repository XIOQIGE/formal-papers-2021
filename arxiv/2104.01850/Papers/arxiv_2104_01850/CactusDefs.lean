module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01850.Basic

/-!
# Cactus Realization Definitions and Basic Orbit Properties

This module defines the stem-bud cactus objects used to construct the realization matrix $A_0$
in `Papers.arxiv_2104_01850.Cactus` (`arXiv:2104.01850`, Section II-B, citing Lin 1974,
Theorem 1):

1. **Stem reachability (`InStem`)**:
   inductive reachability of a root (`pred r = none`) under a partial predecessor map
   `pred : V → Option V`, together with predecessor propagation lemmas.
2. **Bud orbit periods and cycles (`cactusBudPeriod`, `cactusBudCycle`, `cactusReached`)**:
   the minimal positive period of a bud vertex under a bud permutation `σ`, its finite orbit
   `cactusBudCycle σ b`, and the union `cactusReached σ L` of stem vertices and bud cycles.
3. **Exponentially separated cycle weights and cactus matrix (`cactusCycleWeight`,
   `cactusMatrix`)**: the cycle weights $2^{(|V|+1)^t}$ and the weighted stem-bud-bridge matrix
   $A_0$.

## Main declarations

* `InStem`, `inStem_def`, `InStem.root`, `InStem.step`, `InStem.cases`, `InStem.induction`,
  `InStem.of_pred_eq_some`, `InStem.pred_ne_none_of_not`, `InStem.not_of_pred_eq_some`.
* `cactusBudPeriod`, `cactusBudPeriod_pos`, `cactusBudPeriod_pow_eq`,
  `cactusBudPeriod_pow_mul_eq`, `cactusBudPeriod_pow_inj`.
* `cactusBudCycle`, `cactusBudCycle_def`, `cactusBudCycle_self_mem`, `cactusBudCycle_pow_mem`.
* `cactusReached`, `cactusReached_def`, `mem_cactusReached`.
* `cactusCycleWeight`, `cactusCycleWeight_def`, `cactusCycleWeight_pos`.
* `cactusMatrix`, `cactusMatrix_def`, `cactusMatrix_apply`.

## Source correspondence

* `root.tex`, Section II-B
  (``): stem-bud cactus definitions and weights in the
  sufficiency construction of Lin's structural controllability theorem.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_2104_01850

section CactusDefinitions
variable {V : Type*}

/-- Stem reachability predicate on a partial predecessor map `pred : V → Option V`: `u` is in a
stem if iterating `pred` reaches a root (`pred r = none`), defined via `Relation.ReflTransGen`. -/
def InStem (pred : V → Option V) (u : V) : Prop :=
  ∃ r : V, pred r = none ∧ Relation.ReflTransGen (fun c p ↦ pred c = some p) u r

/-- Definitional unfolding of `InStem`. -/
lemma inStem_def (pred : V → Option V) (u : V) :
    InStem pred u =
      (∃ r : V, pred r = none ∧ Relation.ReflTransGen (fun c p ↦ pred c = some p) u r) := by
  unfold InStem; rfl

/-- Any root vertex (`pred u = none`) lies in a stem. -/
theorem InStem.root {pred : V → Option V} {u : V} (h : pred u = none) : InStem pred u :=
  ⟨u, h, .refl⟩

/-- If `pred u = some w` and `w` lies in a stem, then `u` lies in a stem. -/
theorem InStem.step {pred : V → Option V} {u w : V} (hp : pred u = some w)
    (hw : InStem pred w) : InStem pred u := by
  obtain ⟨r, hr, hwr⟩ := hw
  exact ⟨r, hr, .head hp hwr⟩

/-- Case split on `InStem pred u`: either `pred u = none`, or `pred u = some w` for a stem
vertex `w`. -/
theorem InStem.cases {pred : V → Option V} {u : V} (hu : InStem pred u) :
    pred u = none ∨ ∃ w : V, pred u = some w ∧ InStem pred w := by
  obtain ⟨r, hr, hur⟩ := hu
  rcases Relation.ReflTransGen.cases_head hur with rfl | ⟨w, huw, hwr⟩
  · exact Or.inl hr
  · exact Or.inr ⟨w, huw, ⟨r, hr, hwr⟩⟩

/-- Induction principle for `InStem pred`. -/
theorem InStem.induction {pred : V → Option V} {motive : V → Prop}
    (root : ∀ {u : V}, pred u = none → motive u)
    (step : ∀ {u w : V}, pred u = some w → InStem pred w → motive w → motive u)
    {u : V} (hu : InStem pred u) : motive u := by
  obtain ⟨r, hr, hur⟩ := hu
  induction hur using Relation.ReflTransGen.head_induction_on with
  | refl => exact root hr
  | @head a _ hab hbr ih => exact step hab ⟨r, hr, hbr⟩ ih

/-- If `u` belongs to a stem and `pred u = some w`, then `w` also belongs to a stem. -/
theorem InStem.of_pred_eq_some {pred : V → Option V} {u w : V}
    (hu : InStem pred u) (hp : pred u = some w) : InStem pred w := by
  rcases hu.cases with h0 | ⟨w', h1, hw⟩
  · rw [h0] at hp; cases hp
  · rw [h1] at hp; cases hp; exact hw

/-- A non-stem vertex cannot be a root (`pred u = none`). -/
theorem InStem.pred_ne_none_of_not {pred : V → Option V} {u : V}
    (h : ¬ InStem pred u) : pred u ≠ none :=
  fun h0 ↦ h (InStem.root h0)

/-- The predecessor of a non-stem vertex also lies outside all stems. -/
theorem InStem.not_of_pred_eq_some {pred : V → Option V} {u w : V}
    (h : ¬ InStem pred u) (hp : pred u = some w) : ¬ InStem pred w :=
  fun hw ↦ h (InStem.step hp hw)

/-- Minimal positive period of a bud vertex `b : {u : V // ¬ InStem pred u}` under `σ`. -/
noncomputable def cactusBudPeriod [Fintype V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u}) : ℕ := by
  classical
  have hex : ∃ p : ℕ, 0 < p ∧ (σ ^ p) b = b := by
    have hlt :
        Fintype.card {u : V // ¬ InStem pred u} < Fintype.card (Fin (Fintype.card V + 1)) := by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (Fintype.card_subtype_le _)
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) ↦ (σ ^ k.1) b) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
    · refine ⟨j.1 - i.1, Nat.sub_pos_of_lt h1, ?_⟩
      have h' : (σ ^ i.1) ((σ ^ (j.1 - i.1)) b) = (σ ^ i.1) b := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le h1.le, heq]
      exact (σ ^ i.1).injective h'
    · refine ⟨i.1 - j.1, Nat.sub_pos_of_lt h2, ?_⟩
      have h' : (σ ^ j.1) ((σ ^ (i.1 - j.1)) b) = (σ ^ j.1) b := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le h2.le, ← heq]
      exact (σ ^ j.1).injective h'
  exact Nat.find hex

private lemma cactusBudPeriod_spec [Fintype V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u}) :
    0 < cactusBudPeriod σ b ∧ (σ ^ cactusBudPeriod σ b) b = b := by
  classical
  exact Nat.find_spec (p := fun p : ℕ ↦ 0 < p ∧ (σ ^ p) b = b) _

/-- The bud orbit period `cactusBudPeriod σ b` is strictly positive. -/
lemma cactusBudPeriod_pos [Fintype V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u}) :
    0 < cactusBudPeriod σ b :=
  (cactusBudPeriod_spec σ b).1

/-- Raising `σ` to `cactusBudPeriod σ b` fixes `b`. -/
lemma cactusBudPeriod_pow_eq [Fintype V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u}) :
    (σ ^ cactusBudPeriod σ b) b = b :=
  (cactusBudPeriod_spec σ b).2

/-- Iterating `σ ^ cactusBudPeriod σ b` `m` times fixes `b`. -/
lemma cactusBudPeriod_pow_mul_eq [Fintype V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u}) (m : ℕ) :
    ((σ ^ cactusBudPeriod σ b) ^ m) b = b := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, cactusBudPeriod_pow_eq]

/-- Distinct powers strictly below `cactusBudPeriod σ b` map `b` to distinct underlying vertices. -/
lemma cactusBudPeriod_pow_inj [Fintype V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u})
    {k₁ k₂ : ℕ} (hk₁ : k₁ < cactusBudPeriod σ b) (hk₂ : k₂ < cactusBudPeriod σ b)
    (heq : ((σ ^ k₁) b).1 = ((σ ^ k₂) b).1) : k₁ = k₂ := by
  classical
  have hsub : (σ ^ k₁) b = (σ ^ k₂) b := Subtype.ext heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exfalso
    have h1 : (σ ^ (k₂ - k₁)) b = b := by
      have : (σ ^ k₁) ((σ ^ (k₂ - k₁)) b) = (σ ^ k₁) b := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hsub]
      exact (σ ^ k₁).injective this
    have hm_pos : 0 < k₂ - k₁ := by omega
    have hm_lt : k₂ - k₁ < cactusBudPeriod σ b := by omega
    exact Nat.find_min (p := fun p : ℕ ↦ 0 < p ∧ (σ ^ p) b = b) _ hm_lt ⟨hm_pos, h1⟩
  · rfl
  · exfalso
    have h1 : (σ ^ (k₁ - k₂)) b = b := by
      have : (σ ^ k₂) ((σ ^ (k₁ - k₂)) b) = (σ ^ k₂) b := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hgt.le, ← hsub]
      exact (σ ^ k₂).injective this
    have hm_pos : 0 < k₁ - k₂ := by omega
    have hm_lt : k₁ - k₂ < cactusBudPeriod σ b := by omega
    exact Nat.find_min (p := fun p : ℕ ↦ 0 < p ∧ (σ ^ p) b = b) _ hm_lt ⟨hm_pos, h1⟩

/-- Orbit cycle of a bud vertex `b : {u : V // ¬ InStem pred u}` under the bud permutation `σ`. -/
noncomputable def cactusBudCycle [Fintype V] [DecidableEq V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u}) : Finset V :=
  (Finset.range (cactusBudPeriod σ b)).image fun k ↦ ((σ ^ k) b).1

/-- Definitional unfolding of `cactusBudCycle`. -/
theorem cactusBudCycle_def [Fintype V] [DecidableEq V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u}) :
    cactusBudCycle σ b = (Finset.range (cactusBudPeriod σ b)).image fun k ↦ ((σ ^ k) b).1 := by
  unfold cactusBudCycle; rfl

/-- The base bud vertex `b.1` belongs to its own bud cycle `cactusBudCycle σ b`. -/
lemma cactusBudCycle_self_mem [Fintype V] [DecidableEq V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u}) :
    b.1 ∈ cactusBudCycle σ b :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cactusBudPeriod_pos σ b), by simp⟩

/-- Every iterate `((σ ^ k) b).1` belongs to `cactusBudCycle σ b`. -/
lemma cactusBudCycle_pow_mem [Fintype V] [DecidableEq V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u}) (b : {u : V // ¬ InStem pred u}) (k : ℕ) :
    ((σ ^ k) b).1 ∈ cactusBudCycle σ b := by
  let p := cactusBudPeriod σ b
  have hp : 0 < p := cactusBudPeriod_pos σ b
  refine Finset.mem_image.mpr ⟨k % p, Finset.mem_range.mpr (Nat.mod_lt k hp), ?_⟩
  have hmod : (σ ^ (k % p)) b = (σ ^ k) b := by
    conv_rhs => rw [← Nat.mod_add_div k p, pow_add, Equiv.Perm.mul_apply,
      pow_mul, cactusBudPeriod_pow_mul_eq σ b (k / p)]
  exact congrArg Subtype.val hmod

/-- Vertices covered by the stems together with the bud cycles of `L`. -/
noncomputable def cactusReached [Fintype V] [DecidableEq V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u})
    (L : List ({u : V // ¬ InStem pred u} × V)) : Finset V := by
  classical
  exact (Finset.univ.filter fun u ↦ InStem pred u) ∪
    L.toFinset.biUnion fun p ↦ cactusBudCycle σ p.1

/-- Definitional unfolding of `cactusReached`. -/
theorem cactusReached_def [Fintype V] [DecidableEq V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u})
    (L : List ({u : V // ¬ InStem pred u} × V)) :
    cactusReached σ L =
      (@Finset.filter V (fun u ↦ InStem pred u) (Classical.decPred _) Finset.univ) ∪
        L.toFinset.biUnion fun p ↦ cactusBudCycle σ p.1 := by
  unfold cactusReached; rfl

/-- Membership characterization for `cactusReached`: a vertex is reached iff it lies in a stem
or in one of the bud cycles indexed by `L`. -/
@[simp] theorem mem_cactusReached [Fintype V] [DecidableEq V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u})
    (L : List ({u : V // ¬ InStem pred u} × V)) (u : V) :
    u ∈ cactusReached σ L ↔
      InStem pred u ∨ ∃ p ∈ L, u ∈ cactusBudCycle σ p.1 := by
  rw [cactusReached_def]
  simp

/-- Cactus weight assigned to the `t`-th bud cycle. -/
noncomputable def cactusCycleWeight (n : ℕ) (t : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n + 1) ^ t)

/-- Definitional unfolding of `cactusCycleWeight`. -/
theorem cactusCycleWeight_def (n : ℕ) (t : ℕ) :
    cactusCycleWeight n t = (2 : ℝ) ^ ((n + 1) ^ t) := by
  unfold cactusCycleWeight; rfl

/-- Every cactus cycle weight `cactusCycleWeight n t` is strictly positive. -/
theorem cactusCycleWeight_pos (n : ℕ) (t : ℕ) :
    0 < cactusCycleWeight n t := by
  rw [cactusCycleWeight_def]
  positivity

/-- Cactus realization matrix $A_0$ for a bridge-connected list `L` of bud cycles. -/
noncomputable def cactusMatrix [Fintype V] [DecidableEq V] (pred : V → Option V)
    (σ : Equiv.Perm {u : V // ¬ InStem pred u})
    (L : List ({u : V // ¬ InStem pred u} × V)) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦
    (if pred u = some v then
      if InStem pred u then (1 : ℝ)
      else ∑ t : Fin L.length,
        if u ∈ cactusBudCycle σ (L[t.1]).1 then cactusCycleWeight (Fintype.card V) t.1 else 0
    else 0) +
    (∑ t : Fin L.length, if v = (L[t.1]).2 ∧ u = ((L[t.1]).1).1 then (1 : ℝ) else 0)

/-- Definitional unfolding of `cactusMatrix`. -/
theorem cactusMatrix_def [Fintype V] [DecidableEq V] (pred : V → Option V)
    (σ : Equiv.Perm {u : V // ¬ InStem pred u})
    (L : List ({u : V // ¬ InStem pred u} × V)) :
    cactusMatrix pred σ L = Matrix.of fun u v ↦
      (if pred u = some v then
        @ite _ (InStem pred u) (Classical.propDecidable _) (1 : ℝ)
          (∑ t : Fin L.length,
            if u ∈ cactusBudCycle σ (L[t.1]).1 then cactusCycleWeight (Fintype.card V) t.1 else 0)
      else 0) +
      (∑ t : Fin L.length, if v = (L[t.1]).2 ∧ u = ((L[t.1]).1).1 then (1 : ℝ) else 0) := by
  unfold cactusMatrix; rfl

/-- Entry-wise formula for `cactusMatrix pred σ L u v`. -/
theorem cactusMatrix_apply [Fintype V] [DecidableEq V] (pred : V → Option V)
    (σ : Equiv.Perm {u : V // ¬ InStem pred u})
    (L : List ({u : V // ¬ InStem pred u} × V)) (u v : V) :
    cactusMatrix pred σ L u v =
      (if pred u = some v then
        @ite _ (InStem pred u) (Classical.propDecidable _) (1 : ℝ)
          (∑ t : Fin L.length,
            if u ∈ cactusBudCycle σ (L[t.1]).1 then cactusCycleWeight (Fintype.card V) t.1 else 0)
      else 0) +
      (∑ t : Fin L.length, if v = (L[t.1]).2 ∧ u = ((L[t.1]).1).1 then (1 : ℝ) else 0) := by
  rw [cactusMatrix_def, Matrix.of_apply]

end CactusDefinitions

end Papers.arxiv_2104_01850
