module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_13569.Defs
public import Papers.arxiv_2105_13569.FloeGeometry
public import Papers.arxiv_2105_13569.SuperfloeMerging

import Mathlib.Data.List.Sort

/-!
# Pairwise Floe Merging, Selection Primitives, and List Aggregates (`arXiv:2105.13569`)

Formalizes pairwise superfloe particle merging (`mergeTwoFloes`), minimum-radius and
nearest-neighbor floe extraction primitives (`selectSmallestRadiusFloe`, `selectNearestFloe`) with
length/membership/additivity/optimality lemmas, list-level conserved aggregate evaluators
(`listFloeMass`, `listConcentrationSq`, `listLinearMomentum`, `listSpinAngularMomentum`), `Fin`
indexed sum-to-list bridge (`sum_univ_getElem_map`), and descending-radius `mergeSort` stability
(`mergeSort_desc_radius_eq_self`) for the Section 3.2 coarsening algorithm (Algorithm 1) of
Chen, Deng, and Stechmann, *Superfloe Parameterization with Physics Constraints for Uncertainty
Quantification of Sea Ice Floes* (`arXiv:2105.13569`).

## Main declarations

* `Papers.arxiv_2105_13569.mergeTwoFloes`,
  `Papers.arxiv_2105_13569.mergeTwoFloes_def`,
  `Papers.arxiv_2105_13569.mergeTwoFloes_mass`,
  `Papers.arxiv_2105_13569.mergeTwoFloes_concentrationSq`,
  `Papers.arxiv_2105_13569.mergeTwoFloes_linearMomentum`,
  `Papers.arxiv_2105_13569.mergeTwoFloes_spinAngularMomentum`,
  `Papers.arxiv_2105_13569.isPhysicalFloe_mergeTwoFloes`: binary superfloe cluster merge and exact
  4-invariant additivity + physical admissibility preservation.
* `Papers.arxiv_2105_13569.selectSmallestRadiusFloe`,
  `Papers.arxiv_2105_13569.selectSmallestRadiusFloe_def`,
  `Papers.arxiv_2105_13569.selectSmallestRadiusFloe_snd_length`,
  `Papers.arxiv_2105_13569.selectSmallestRadiusFloe_mem`,
  `Papers.arxiv_2105_13569.selectSmallestRadiusFloe_mem_fst`,
  `Papers.arxiv_2105_13569.selectSmallestRadiusFloe_mem_snd`,
  `Papers.arxiv_2105_13569.selectSmallestRadiusFloe_sum`,
  `Papers.arxiv_2105_13569.selectSmallestRadiusFloe_le`: smallest-radius floe extraction and its
  length, membership, additive conservation, and minimality properties.
* `Papers.arxiv_2105_13569.selectNearestFloe`,
  `Papers.arxiv_2105_13569.selectNearestFloe_def`,
  `Papers.arxiv_2105_13569.selectNearestFloe_snd_length`,
  `Papers.arxiv_2105_13569.selectNearestFloe_mem`,
  `Papers.arxiv_2105_13569.selectNearestFloe_mem_fst`,
  `Papers.arxiv_2105_13569.selectNearestFloe_mem_snd`,
  `Papers.arxiv_2105_13569.selectNearestFloe_sum`,
  `Papers.arxiv_2105_13569.selectNearestFloe_le`: nearest-neighbor floe extraction and its
  length, membership, additive conservation, and minimality properties.
* `Papers.arxiv_2105_13569.listFloeMass`,
  `Papers.arxiv_2105_13569.listConcentrationSq`,
  `Papers.arxiv_2105_13569.listLinearMomentum`,
  `Papers.arxiv_2105_13569.listSpinAngularMomentum`,
  `Papers.arxiv_2105_13569.sum_univ_getElem_map`,
  `Papers.arxiv_2105_13569.mergeSort_desc_radius_eq_self`: list-level conserved quantities, `Fin`
  sum bridge, and descending-radius `mergeSort` fixed-point lemma.

## Source correspondence

In `superfloe_arXiv.tex`:
* Section 3.1–3.2 (Eqs. (3.1), (3.2)–(3.7), Algorithm 1, lines 366–443): pairwise merging,
  smallest-floe and nearest-neighbor selection, descending radius sorting, and list-level invariant
  sums.
-/

public section

namespace Papers.arxiv_2105_13569

open scoped BigOperators

/-! ### 1. Pairwise Superfloe Particle Merging -/

/-- Merges two particles `p₁, p₂` into one superfloe particle using `mergeFloeCluster` on `Fin 2`.
-/
noncomputable def mergeTwoFloes (ρIce : ℝ) (p₁ p₂ : FloeParticle) : FloeParticle :=
  mergeFloeCluster (Finset.univ : Finset (Fin 2))
    (fun i ↦ if i = 0 then p₁.geom else p₂.geom)
    (fun i ↦ if i = 0 then p₁.state else p₂.state) ρIce

theorem mergeTwoFloes_def (ρIce : ℝ) (p₁ p₂ : FloeParticle) :
    mergeTwoFloes ρIce p₁ p₂ =
      mergeFloeCluster (Finset.univ : Finset (Fin 2))
        (fun i ↦ if i = 0 then p₁.geom else p₂.geom)
        (fun i ↦ if i = 0 then p₁.state else p₂.state) ρIce := by rfl

private lemma isPhysical_pair {p₁ p₂ : FloeParticle}
    (hp₁ : IsPhysicalFloe p₁.geom) (hp₂ : IsPhysicalFloe p₂.geom) :
    ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      IsPhysicalFloe ((fun i : Fin 2 ↦ if i = 0 then p₁.geom else p₂.geom) j) := by
  intro j _; fin_cases j <;> [exact hp₁; exact hp₂]

/-- Exact mass additivity when merging two physical floes. -/
theorem mergeTwoFloes_mass {ρIce : ℝ} (hρ : 0 < ρIce) {p₁ p₂ : FloeParticle}
    (hp₁ : IsPhysicalFloe p₁.geom) (hp₂ : IsPhysicalFloe p₂.geom) :
    (mergeTwoFloes ρIce p₁ p₂).geom.mass = p₁.geom.mass + p₂.geom.mass := by
  rw [mergeTwoFloes_def, mergeFloeCluster_def]; dsimp only
  rw [mergeFloeGeom_mass_eq Finset.univ_nonempty _ (isPhysical_pair hp₁ hp₂) hρ,
    totalFloeMass_def, Fin.sum_univ_two]
  simp

/-- Exact squared-radius additivity when merging two floes. -/
theorem mergeTwoFloes_concentrationSq (ρIce : ℝ) (p₁ p₂ : FloeParticle) :
    (mergeTwoFloes ρIce p₁ p₂).geom.radius ^ 2 = p₁.geom.radius ^ 2 + p₂.geom.radius ^ 2 := by
  rw [mergeTwoFloes_def, mergeFloeCluster_def]; dsimp only
  rw [mergeFloeGeom_sq_radius_eq, totalConcentrationSq_def, Fin.sum_univ_two]; simp

/-- Exact linear momentum additivity when merging two physical floes. -/
theorem mergeTwoFloes_linearMomentum {ρIce : ℝ} (hρ : 0 < ρIce) {p₁ p₂ : FloeParticle}
    (hp₁ : IsPhysicalFloe p₁.geom) (hp₂ : IsPhysicalFloe p₂.geom) :
    (mergeTwoFloes ρIce p₁ p₂).geom.mass • (mergeTwoFloes ρIce p₁ p₂).state.vel =
      p₁.geom.mass • p₁.state.vel + p₂.geom.mass • p₂.state.vel := by
  rw [mergeTwoFloes_def, mergeFloeCluster_def]; dsimp only
  rw [mergeFloe_linearMomentum_eq Finset.univ_nonempty _ (isPhysical_pair hp₁ hp₂) _ hρ,
    totalLinearMomentum_def, Fin.sum_univ_two]
  simp

/-- Exact spin angular momentum additivity when merging two physical floes. -/
theorem mergeTwoFloes_spinAngularMomentum {ρIce : ℝ} (hρ : 0 < ρIce) {p₁ p₂ : FloeParticle}
    (hp₁ : IsPhysicalFloe p₁.geom) (hp₂ : IsPhysicalFloe p₂.geom) :
    (mergeTwoFloes ρIce p₁ p₂).geom.momentOfInertia * (mergeTwoFloes ρIce p₁ p₂).state.angVel =
      p₁.geom.momentOfInertia * p₁.state.angVel +
        p₂.geom.momentOfInertia * p₂.state.angVel := by
  rw [mergeTwoFloes_def, mergeFloeCluster_def]; dsimp only
  rw [mergeFloe_spinAngularMomentum_eq Finset.univ_nonempty _ (isPhysical_pair hp₁ hp₂) _ hρ,
    totalSpinAngularMomentum_def, Fin.sum_univ_two]
  simp

/-- Physical admissibility is preserved when merging two physical floes. -/
theorem isPhysicalFloe_mergeTwoFloes {ρIce : ℝ} (hρ : 0 < ρIce) {p₁ p₂ : FloeParticle}
    (hp₁ : IsPhysicalFloe p₁.geom) (hp₂ : IsPhysicalFloe p₂.geom) :
    IsPhysicalFloe (mergeTwoFloes ρIce p₁ p₂).geom := by
  rw [mergeTwoFloes_def, mergeFloeCluster_def]; dsimp only
  exact isPhysicalFloe_mergeFloeGeom Finset.univ_nonempty _ (isPhysical_pair hp₁ hp₂) hρ

/-! ### 2. Smallest-Radius and Nearest-Neighbor Selection Primitives -/

/-- Minimum-radius particle extraction `(minFloe, remainingPool)` from a nonempty candidate pool
`p :: ps`. -/
noncomputable def selectSmallestRadiusFloe (p : FloeParticle) (ps : List FloeParticle) :
    FloeParticle × List FloeParticle :=
  match ps with
  | [] => (p, [])
  | q :: qs =>
    let (m, rest) := selectSmallestRadiusFloe (if q.geom.radius ≤ p.geom.radius then q else p) qs
    let dropped := if q.geom.radius ≤ p.geom.radius then p else q
    (m, dropped :: rest)

theorem selectSmallestRadiusFloe_def (p : FloeParticle) (ps : List FloeParticle) :
    selectSmallestRadiusFloe p ps =
      match ps with
      | [] => (p, [])
      | q :: qs =>
        let (m, rest) :=
          selectSmallestRadiusFloe (if q.geom.radius ≤ p.geom.radius then q else p) qs
        let dropped := if q.geom.radius ≤ p.geom.radius then p else q
        (m, dropped :: rest) := by
  cases ps <;> rfl

/-- Length preservation of the remaining pool under `selectSmallestRadiusFloe`. -/
theorem selectSmallestRadiusFloe_snd_length (p : FloeParticle) (ps : List FloeParticle) :
    (selectSmallestRadiusFloe p ps).2.length = ps.length := by
  induction ps generalizing p with
  | nil => simp [selectSmallestRadiusFloe]
  | cons q qs ih => simp only [selectSmallestRadiusFloe, List.length_cons, ih]

/-- Partition membership equivalence for `selectSmallestRadiusFloe`. -/
theorem selectSmallestRadiusFloe_mem (p : FloeParticle) (ps : List FloeParticle) :
    ∀ x, x = (selectSmallestRadiusFloe p ps).1 ∨ x ∈ (selectSmallestRadiusFloe p ps).2 ↔
      x = p ∨ x ∈ ps := by
  induction ps generalizing p with
  | nil => intro x; simp [selectSmallestRadiusFloe]
  | cons q qs ih =>
    intro x; simp only [selectSmallestRadiusFloe, List.mem_cons]
    have hih := ih (if q.geom.radius ≤ p.geom.radius then q else p) x
    split_ifs at hih ⊢ <;> tauto

/-- The selected smallest-radius floe belongs to the input pool `p :: ps`. -/
theorem selectSmallestRadiusFloe_mem_fst (p : FloeParticle) (ps : List FloeParticle) :
    (selectSmallestRadiusFloe p ps).1 ∈ p :: ps :=
  List.mem_cons.mpr ((selectSmallestRadiusFloe_mem p ps _).mp (Or.inl rfl))

/-- Every element in the remaining pool of `selectSmallestRadiusFloe` belongs to `p :: ps`. -/
theorem selectSmallestRadiusFloe_mem_snd (p : FloeParticle) (ps : List FloeParticle)
    {x : FloeParticle} (hx : x ∈ (selectSmallestRadiusFloe p ps).2) : x ∈ p :: ps :=
  List.mem_cons.mpr ((selectSmallestRadiusFloe_mem p ps x).mp (Or.inr hx))

/-- Additive conservation across `(minFloe, remainingPool)` for any `AddCommMonoid`-valued
observable on `FloeParticle`. -/
theorem selectSmallestRadiusFloe_sum {α : Type*} [AddCommMonoid α] (f : FloeParticle → α)
    (p : FloeParticle) (ps : List FloeParticle) :
    f (selectSmallestRadiusFloe p ps).1 + ((selectSmallestRadiusFloe p ps).2.map f).sum =
      f p + (ps.map f).sum := by
  induction ps generalizing p with
  | nil => simp [selectSmallestRadiusFloe]
  | cons q qs ih =>
    simp only [selectSmallestRadiusFloe, List.map_cons, List.sum_cons]
    have hih := ih (if q.geom.radius ≤ p.geom.radius then q else p)
    split_ifs at hih ⊢ <;> rw [add_left_comm, hih, add_left_comm]

/-- Optimality of `selectSmallestRadiusFloe`: the chosen floe has radius at most every floe in
`p :: ps`. -/
theorem selectSmallestRadiusFloe_le (p : FloeParticle) (ps : List FloeParticle) :
    ∀ x ∈ p :: ps, (selectSmallestRadiusFloe p ps).1.geom.radius ≤ x.geom.radius := by
  induction ps generalizing p with
  | nil =>
    intro x hx
    simp only [selectSmallestRadiusFloe, List.mem_singleton] at hx ⊢
    rw [hx]
  | cons q qs ih =>
    intro x hx
    let p' := if q.geom.radius ≤ p.geom.radius then q else p
    have ih' := ih p'
    have hp'_le_p : p'.geom.radius ≤ p.geom.radius := by
      dsimp [p']; split_ifs with h <;> [exact h; exact le_rfl]
    have hp'_le_q : p'.geom.radius ≤ q.geom.radius := by
      dsimp [p']; split_ifs with h <;> [exact le_rfl; exact (not_le.mp h).le]
    have hm_le_p' : (selectSmallestRadiusFloe p' qs).1.geom.radius ≤ p'.geom.radius :=
      ih' p' (List.mem_cons_self)
    rw [selectSmallestRadiusFloe_def]
    dsimp only
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hm_le_p'.trans hp'_le_p
    · rcases List.mem_cons.mp hmem with rfl | hqs
      · exact hm_le_p'.trans hp'_le_q
      · exact ih' x (List.mem_cons_of_mem p' hqs)

/-- Nearest-neighbor particle extraction `(nearestFloe, remainingPool)` to `anchor` under `distFn`
from `p :: ps`. -/
noncomputable def selectNearestFloe (distFn : FloeParticle → FloeParticle → ℝ)
    (anchor : FloeParticle) (p : FloeParticle) (ps : List FloeParticle) :
    FloeParticle × List FloeParticle :=
  match ps with
  | [] => (p, [])
  | q :: qs =>
    let (m, rest) := selectNearestFloe distFn anchor
      (if distFn anchor q ≤ distFn anchor p then q else p) qs
    let dropped := if distFn anchor q ≤ distFn anchor p then p else q
    (m, dropped :: rest)

theorem selectNearestFloe_def (distFn : FloeParticle → FloeParticle → ℝ)
    (anchor p : FloeParticle) (ps : List FloeParticle) :
    selectNearestFloe distFn anchor p ps =
      match ps with
      | [] => (p, [])
      | q :: qs =>
        let (m, rest) := selectNearestFloe distFn anchor
          (if distFn anchor q ≤ distFn anchor p then q else p) qs
        let dropped := if distFn anchor q ≤ distFn anchor p then p else q
        (m, dropped :: rest) := by
  cases ps <;> rfl

/-- Length preservation of the remaining pool under `selectNearestFloe`. -/
theorem selectNearestFloe_snd_length (distFn : FloeParticle → FloeParticle → ℝ)
    (anchor p : FloeParticle) (ps : List FloeParticle) :
    (selectNearestFloe distFn anchor p ps).2.length = ps.length := by
  induction ps generalizing p with
  | nil => rw [selectNearestFloe_def distFn]
  | cons q qs ih =>
    rw [selectNearestFloe_def distFn]
    simp only [List.length_cons, ih]

/-- Partition membership equivalence for `selectNearestFloe`. -/
theorem selectNearestFloe_mem (distFn : FloeParticle → FloeParticle → ℝ)
    (anchor p : FloeParticle) (ps : List FloeParticle) :
    ∀ x, x = (selectNearestFloe distFn anchor p ps).1 ∨
      x ∈ (selectNearestFloe distFn anchor p ps).2 ↔ x = p ∨ x ∈ ps := by
  induction ps generalizing p with
  | nil => intro x; simp [selectNearestFloe]
  | cons q qs ih =>
    intro x; simp only [selectNearestFloe, List.mem_cons]
    have hih := ih (if distFn anchor q ≤ distFn anchor p then q else p) x
    split_ifs at hih ⊢ <;> tauto

/-- The selected nearest-neighbor floe belongs to the input candidate pool `p :: ps`. -/
theorem selectNearestFloe_mem_fst (distFn : FloeParticle → FloeParticle → ℝ)
    (anchor p : FloeParticle) (ps : List FloeParticle) :
    (selectNearestFloe distFn anchor p ps).1 ∈ p :: ps :=
  List.mem_cons.mpr ((selectNearestFloe_mem distFn anchor p ps _).mp (Or.inl rfl))

/-- Every element in the remaining pool of `selectNearestFloe` belongs to `p :: ps`. -/
theorem selectNearestFloe_mem_snd (distFn : FloeParticle → FloeParticle → ℝ)
    (anchor p : FloeParticle) (ps : List FloeParticle)
    {x : FloeParticle} (hx : x ∈ (selectNearestFloe distFn anchor p ps).2) : x ∈ p :: ps :=
  List.mem_cons.mpr ((selectNearestFloe_mem distFn anchor p ps x).mp (Or.inr hx))

/-- Additive conservation across `(nearestFloe, remainingPool)` for any `AddCommMonoid`-valued
observable on `FloeParticle`. -/
theorem selectNearestFloe_sum {α : Type*} [AddCommMonoid α] (f : FloeParticle → α)
    (distFn : FloeParticle → FloeParticle → ℝ) (anchor p : FloeParticle)
    (ps : List FloeParticle) :
    f (selectNearestFloe distFn anchor p ps).1 +
      ((selectNearestFloe distFn anchor p ps).2.map f).sum = f p + (ps.map f).sum := by
  induction ps generalizing p with
  | nil => simp [selectNearestFloe]
  | cons q qs ih =>
    simp only [selectNearestFloe, List.map_cons (f := f), List.sum_cons]
    have hih := ih (if distFn anchor q ≤ distFn anchor p then q else p)
    split_ifs at hih ⊢ <;> rw [add_left_comm, hih, add_left_comm]

/-- Optimality of `selectNearestFloe`: the chosen floe has distance to `anchor` at most that of
every floe in `p :: ps`. -/
theorem selectNearestFloe_le (distFn : FloeParticle → FloeParticle → ℝ)
    (anchor p : FloeParticle) (ps : List FloeParticle) :
    ∀ x ∈ p :: ps, distFn anchor (selectNearestFloe distFn anchor p ps).1 ≤ distFn anchor x := by
  induction ps generalizing p with
  | nil =>
    intro x hx
    simp only [selectNearestFloe, List.mem_singleton] at hx ⊢
    rw [hx]
  | cons q qs ih =>
    intro x hx
    let p' := if distFn anchor q ≤ distFn anchor p then q else p
    have ih' := ih p'
    have hp'_le_p : distFn anchor p' ≤ distFn anchor p := by
      dsimp [p']; split_ifs with h <;> [exact h; exact le_rfl]
    have hp'_le_q : distFn anchor p' ≤ distFn anchor q := by
      dsimp [p']; split_ifs with h <;> [exact le_rfl; exact (not_le.mp h).le]
    have hm_le_p' :
        distFn anchor (selectNearestFloe distFn anchor p' qs).1 ≤ distFn anchor p' :=
      ih' p' (List.mem_cons_self)
    rw [selectNearestFloe_def]
    dsimp only
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hm_le_p'.trans hp'_le_p
    · rcases List.mem_cons.mp hmem with rfl | hqs
      · exact hm_le_p'.trans hp'_le_q
      · exact ih' x (List.mem_cons_of_mem p' hqs)

/-! ### 3. List-Level Physical Aggregates and Sorting Helpers -/

/-- Aggregate total mass $\sum m_j$ over a list of `FloeParticle`s. -/
noncomputable def listFloeMass (ps : List FloeParticle) : ℝ :=
  (ps.map fun p ↦ p.geom.mass).sum

theorem listFloeMass_def (ps : List FloeParticle) :
    listFloeMass ps = (ps.map fun p ↦ p.geom.mass).sum := by rfl

/-- Aggregate squared radius $\sum r_j^2$ over a list of `FloeParticle`s. -/
noncomputable def listConcentrationSq (ps : List FloeParticle) : ℝ :=
  (ps.map fun p ↦ p.geom.radius ^ 2).sum

theorem listConcentrationSq_def (ps : List FloeParticle) :
    listConcentrationSq ps = (ps.map fun p ↦ p.geom.radius ^ 2).sum := by rfl

/-- Aggregate total linear momentum $\sum m_j \mathbf{v}_j$ over a list of `FloeParticle`s. -/
noncomputable def listLinearMomentum (ps : List FloeParticle) : EuclideanSpace ℝ (Fin 2) :=
  (ps.map fun p ↦ p.geom.mass • p.state.vel).sum

theorem listLinearMomentum_def (ps : List FloeParticle) :
    listLinearMomentum ps = (ps.map fun p ↦ p.geom.mass • p.state.vel).sum := by rfl

/-- Aggregate total spin angular momentum $\sum I_j \omega_j$ over a list of `FloeParticle`s. -/
noncomputable def listSpinAngularMomentum (ps : List FloeParticle) : ℝ :=
  (ps.map fun p ↦ p.geom.momentOfInertia * p.state.angVel).sum

theorem listSpinAngularMomentum_def (ps : List FloeParticle) :
    listSpinAngularMomentum ps = (ps.map fun p ↦ p.geom.momentOfInertia * p.state.angVel).sum := by
  rfl

@[simp, grind =] theorem listFloeMass_nil : listFloeMass [] = 0 := by rfl
@[simp, grind =] theorem listFloeMass_cons (p : FloeParticle) (ps : List FloeParticle) :
    listFloeMass (p :: ps) = p.geom.mass + listFloeMass ps := by simp [listFloeMass]

@[simp, grind =] theorem listConcentrationSq_nil : listConcentrationSq [] = 0 := by rfl
@[simp, grind =] theorem listConcentrationSq_cons (p : FloeParticle) (ps : List FloeParticle) :
    listConcentrationSq (p :: ps) = p.geom.radius ^ 2 + listConcentrationSq ps := by
  simp [listConcentrationSq]

@[simp, grind =] theorem listLinearMomentum_nil : listLinearMomentum [] = 0 := by rfl
@[simp, grind =] theorem listLinearMomentum_cons (p : FloeParticle) (ps : List FloeParticle) :
    listLinearMomentum (p :: ps) = p.geom.mass • p.state.vel + listLinearMomentum ps := by
  simp [listLinearMomentum]

@[simp, grind =] theorem listSpinAngularMomentum_nil : listSpinAngularMomentum [] = 0 := by rfl
@[simp, grind =] theorem listSpinAngularMomentum_cons (p : FloeParticle) (ps : List FloeParticle) :
    listSpinAngularMomentum (p :: ps) =
      p.geom.momentOfInertia * p.state.angVel + listSpinAngularMomentum ps := by
  simp [listSpinAngularMomentum]

/-- Bridge between a `Fin ps.length`-indexed sum over list elements and `List.sum` of `List.map`.
-/
theorem sum_univ_getElem_map {M : Type*} [AddCommMonoid M] (f : FloeParticle → M)
    (ps : List FloeParticle) :
    (∑ i : Fin ps.length, f ps[i]) = (ps.map f).sum := by
  induction ps with
  | nil => simp
  | cons p ps _ => simp [Fin.sum_univ_succ, List.map_cons (f := f)]

/-- A list of `FloeParticle`s strictly decreasing in radius is a fixed point of descending
`List.mergeSort`. -/
theorem mergeSort_desc_radius_eq_self (l : List FloeParticle)
    (hpw : List.Pairwise (fun a b : FloeParticle ↦ b.geom.radius < a.geom.radius) l) :
    l.mergeSort (fun a b ↦ decide (b.geom.radius ≤ a.geom.radius)) = l := by
  induction l with
  | nil => exact List.mergeSort_nil
  | cons a t ih =>
    have hcons := List.pairwise_cons.mp hpw
    have ht := ih hcons.2
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.mergeSort_cons (α := FloeParticle)
      (le := fun x y ↦ decide (y.geom.radius ≤ x.geom.radius))
      (fun x y z hxy hyz ↦ by
        simp only [decide_eq_true_eq] at hxy hyz ⊢; exact hyz.trans hxy)
      (fun x y ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      a t
    rw [ht] at h2
    have hl₁ : l₁ = [] := by
      by_contra hne
      rcases List.exists_cons_of_ne_nil hne with ⟨b, l₁', rfl⟩
      have hb_in : b ∈ t := by rw [h2]; simp
      have hba := hcons.1 b hb_in
      have hnot := h3 b List.mem_cons_self
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
      exact hnot hba.le
    subst hl₁
    rw [List.nil_append] at h1 h2
    rw [h1, h2]

end Papers.arxiv_2105_13569
end
