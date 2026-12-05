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
public import Papers.arxiv_2105_13569.PeriodicTorusDistance
public import Papers.arxiv_2105_13569.FloeSelection

import Mathlib.Data.List.Sort

/-!
# Iterative Superfloe Coarsening Algorithm (`arXiv:2105.13569`)

Formalizes the executable superfloe coarsening algorithm (``, Section 3.2,
lines 408–443) and zero-coarsening / bare-truncation limits (`L₀ = L, Ls = 0`, Section 3.3,
Table 1 ``) of Chen, Deng, and Stechmann, *Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes* (`arXiv:2105.13569`).

## Main declarations

* `superfloePoolStep`, `superfloePoolStep_def`, `superfloePoolStep_length_of_two_le`,
  `superfloePoolStep_keep_conserves`, `superfloePoolStep_delete_mass_balance`: single pool step
  deleting isolated floes (`distFn s n > isolatedThreshold s.geom.radius n.geom.radius`) when
  `allowDelete = true` or merging pairwise via `mergeTwoFloes`.
* `superfloeLoop`, `superfloeLoop_zero`, `superfloeLoop_succ`, `runSuperfloeAlg`,
  `runSuperfloeAlg_def`: fuel-bounded iteration retaining the `L₀` largest floes and coarsening
  the tail to at most `max Ls 1`.
* `runSuperfloeAlg_length`, `runSuperfloeAlg_keep_conserves`,
  `runSuperfloeAlg_hasSuperfloePhysicsConstraints`, `runSuperfloeAlg_mass_balance`,
  `runSuperfloeAlg_large_ge_small`, `runSuperfloeAlg_thickness_mem_Icc`,
  `runSuperfloeAlg_boundary_no_merge`, `runSuperfloeAlg_length_of_ge_length`: termination,
  4-invariant conservation, mass balance, descending-radius optimality, convex-hull thickness
  preservation, and zero-coarsening boundary / bare-truncation limits.
-/

@[expose] public section

namespace Papers.arxiv_2105_13569

/-- Single coarsening step on a small/superfloe pool `pool`: selects a smallest-radius floe `s`
and its nearest neighbor `n` under `distFn`; if
`isolatedThreshold s.geom.radius n.geom.radius < distFn s n` and `allowDelete = true`, removes `s`
and records `some s`; otherwise merges `s` and `n` via `mergeTwoFloes ρIce s n` (retaining exact
four-invariant conservation when `allowDelete = false`). -/
noncomputable def superfloePoolStep (ρIce : ℝ) (distFn : FloeParticle → FloeParticle → ℝ)
    (allowDelete : Bool) (pool : List FloeParticle) :
    List FloeParticle × Option FloeParticle :=
  match pool with
  | [] => ([], none)
  | [p] => ([p], none)
  | p :: q :: rest =>
    let (s, others) := selectSmallestRadiusFloe p (q :: rest)
    match others with
    | [] => ([s], none)
    | o :: os =>
      let (n, rem) := selectNearestFloe distFn s o os
      if allowDelete &&
          decide (isolatedThreshold s.geom.radius n.geom.radius < distFn s n) then
        (o :: os, some s)
      else
        (mergeTwoFloes ρIce s n :: rem, none)

theorem superfloePoolStep_def (ρIce : ℝ) (distFn : FloeParticle → FloeParticle → ℝ)
    (allowDelete : Bool) (pool : List FloeParticle) :
    superfloePoolStep ρIce distFn allowDelete pool =
      match pool with
      | [] => ([], none)
      | [p] => ([p], none)
      | p :: q :: rest =>
        let (s, others) := selectSmallestRadiusFloe p (q :: rest)
        match others with
        | [] => ([s], none)
        | o :: os =>
          let (n, rem) := selectNearestFloe distFn s o os
          if allowDelete &&
              decide (isolatedThreshold s.geom.radius n.geom.radius < distFn s n) then
            (o :: os, some s)
          else
            (mergeTwoFloes ρIce s n :: rem, none) := rfl

/-- Every `superfloePoolStep` on a pool of length at least `2` decreases the pool length by `1`. -/
theorem superfloePoolStep_length_of_two_le (ρIce : ℝ) (distFn : FloeParticle → FloeParticle → ℝ)
    (allowDelete : Bool) {pool : List FloeParticle} (hlen : 2 ≤ pool.length) :
    (superfloePoolStep ρIce distFn allowDelete pool).1.length + 1 = pool.length := by
  rcases pool with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [superfloePoolStep]
    have h1 : (selectSmallestRadiusFloe p (q :: rest)).2.length = rest.length + 1 := by
      simpa using selectSmallestRadiusFloe_snd_length p (q :: rest)
    rcases h_ar : selectSmallestRadiusFloe p (q :: rest) with ⟨s, _ | ⟨o, os⟩⟩
    · rw [h_ar] at h1; simp at h1
    · rw [h_ar] at h1
      have h2 := selectNearestFloe_snd_length distFn s o os
      dsimp only
      split_ifs <;> simp_all [List.length_cons]

/-- In `allowDelete = false` mode, one `superfloePoolStep` preserves total mass, concentration
proxy, linear momentum, spin angular momentum, and `IsPhysicalFloe` admissibility. -/
theorem superfloePoolStep_keep_conserves {ρIce : ℝ} (hρ : 0 < ρIce)
    (distFn : FloeParticle → FloeParticle → ℝ) {pool : List FloeParticle}
    (hphys : ∀ p ∈ pool, IsPhysicalFloe p.geom) :
    let pool' := (superfloePoolStep ρIce distFn false pool).1
    listFloeMass pool' = listFloeMass pool ∧
    listConcentrationSq pool' = listConcentrationSq pool ∧
    listLinearMomentum pool' = listLinearMomentum pool ∧
    listSpinAngularMomentum pool' = listSpinAngularMomentum pool ∧
    (∀ p ∈ pool', IsPhysicalFloe p.geom) := by
  rcases pool with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · simp [superfloePoolStep]
  · simp only [superfloePoolStep, listFloeMass_cons, listFloeMass_nil, add_zero,
      listConcentrationSq_cons, listConcentrationSq_nil, listLinearMomentum_cons,
      listLinearMomentum_nil, listSpinAngularMomentum_cons, listSpinAngularMomentum_nil,
      true_and]
    exact hphys
  · simp only [superfloePoolStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hm1 := selectSmallestRadiusFloe_sum (fun x ↦ x.geom.mass) p (q :: rest)
    have hc1 := selectSmallestRadiusFloe_sum (fun x ↦ x.geom.radius ^ 2) p (q :: rest)
    have hp1 := selectSmallestRadiusFloe_sum (fun x ↦ x.geom.mass • x.state.vel) p (q :: rest)
    have hL1 := selectSmallestRadiusFloe_sum
      (fun x ↦ x.geom.momentOfInertia * x.state.angVel) p (q :: rest)
    have hs_mem := selectSmallestRadiusFloe_mem_fst p (q :: rest)
    have hoth_mem := fun {x} hx ↦ selectSmallestRadiusFloe_mem_snd p (q :: rest) (x := x) hx
    rcases h_ar : selectSmallestRadiusFloe p (q :: rest) with ⟨s, _ | ⟨o, os⟩⟩
    · exfalso
      have hlen := selectSmallestRadiusFloe_snd_length p (q :: rest)
      rw [h_ar] at hlen; simp at hlen
    · rw [h_ar] at hm1 hc1 hp1 hL1 hs_mem hoth_mem
      dsimp only at hm1 hc1 hp1 hL1 hs_mem hoth_mem ⊢
      have hs_phys : IsPhysicalFloe s.geom := hphys s hs_mem
      have hm2 := selectNearestFloe_sum (fun x ↦ x.geom.mass) distFn s o os
      have hc2 := selectNearestFloe_sum (fun x ↦ x.geom.radius ^ 2) distFn s o os
      have hp2 := selectNearestFloe_sum (fun x ↦ x.geom.mass • x.state.vel) distFn s o os
      have hL2 := selectNearestFloe_sum
        (fun x ↦ x.geom.momentOfInertia * x.state.angVel) distFn s o os
      have hn_mem := selectNearestFloe_mem_fst distFn s o os
      have hrem_mem := fun {x} hx ↦ selectNearestFloe_mem_snd distFn s o os (x := x) hx
      rcases h_ad : selectNearestFloe distFn s o os with ⟨n, rem⟩
      rw [h_ad] at hm2 hc2 hp2 hL2 hn_mem hrem_mem
      dsimp only at hm2 hc2 hp2 hL2 hn_mem hrem_mem ⊢
      have hn_phys : IsPhysicalFloe n.geom := hphys n (hoth_mem hn_mem)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [listFloeMass_def, List.map_cons, List.sum_cons] at hm1 hm2 ⊢
        rw [mergeTwoFloes_mass hρ hs_phys hn_phys]; linarith
      · simp only [listConcentrationSq_def, List.map_cons, List.sum_cons] at hc1 hc2 ⊢
        rw [mergeTwoFloes_concentrationSq]; linarith
      · simp only [listLinearMomentum_def, List.map_cons, List.sum_cons] at hp1 hp2 ⊢
        rw [mergeTwoFloes_linearMomentum hρ hs_phys hn_phys, add_assoc, hp2, hp1]
      · simp only [listSpinAngularMomentum_def, List.map_cons, List.sum_cons] at hL1 hL2 ⊢
        rw [mergeTwoFloes_spinAngularMomentum hρ hs_phys hn_phys]; linarith
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_rem
        · exact isPhysicalFloe_mergeTwoFloes hρ hs_phys hn_phys
        · exact hphys x (hoth_mem (hrem_mem hx_rem))

private lemma superfloePoolStep_snd_false (ρIce : ℝ)
    (distFn : FloeParticle → FloeParticle → ℝ) (pool : List FloeParticle) :
    (superfloePoolStep ρIce distFn false pool).2 = none := by
  rcases pool with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · rfl
  · rfl
  · simp only [superfloePoolStep]
    rcases selectSmallestRadiusFloe p (q :: rest) with ⟨s, _ | ⟨o, os⟩⟩ <;> simp

private lemma superfloePoolStep_phys {ρIce : ℝ} (hρ : 0 < ρIce)
    (distFn : FloeParticle → FloeParticle → ℝ) (allowDelete : Bool) {pool : List FloeParticle}
    (hp : ∀ p ∈ pool, IsPhysicalFloe p.geom) :
    ∀ x ∈ (superfloePoolStep ρIce distFn allowDelete pool).1, IsPhysicalFloe x.geom := by
  intro x hx
  rcases pool with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · simp [superfloePoolStep] at hx
  · simp only [superfloePoolStep, List.mem_singleton] at hx; subst hx; exact hp _ (by simp)
  · simp only [superfloePoolStep] at hx
    have hs_mem := selectSmallestRadiusFloe_mem_fst p (q :: rest)
    have hoth_mem := fun {y} hy ↦ selectSmallestRadiusFloe_mem_snd p (q :: rest) (x := y) hy
    rcases h_ar : selectSmallestRadiusFloe p (q :: rest) with ⟨s, _ | ⟨o, os⟩⟩
    · rw [h_ar] at hx hs_mem; simp only [List.mem_singleton] at hx; rw [hx]; exact hp s hs_mem
    · rw [h_ar] at hx hs_mem hoth_mem
      have hs_phys : IsPhysicalFloe s.geom := hp s hs_mem
      have hn_mem := selectNearestFloe_mem_fst distFn s o os
      have hrem_mem := fun {y} hy ↦ selectNearestFloe_mem_snd distFn s o os (x := y) hy
      dsimp only at hx
      split_ifs at hx
      · exact hp x (hoth_mem hx)
      · rcases List.mem_cons.mp hx with rfl | hx_rem
        · exact isPhysicalFloe_mergeTwoFloes hρ hs_phys (hp _ (hoth_mem hn_mem))
        · exact hp x (hoth_mem (hrem_mem hx_rem))

/-- Exact single-step mass balance: retained pool mass plus any deleted isolated-floe mass equals
the initial pool mass. -/
theorem superfloePoolStep_delete_mass_balance {ρIce : ℝ} (hρ : 0 < ρIce)
    (distFn : FloeParticle → FloeParticle → ℝ) (allowDelete : Bool) {pool : List FloeParticle}
    (hphys : ∀ p ∈ pool, IsPhysicalFloe p.geom) :
    let res := superfloePoolStep ρIce distFn allowDelete pool
    listFloeMass res.1 + (res.2.map fun d ↦ d.geom.mass).getD 0 = listFloeMass pool := by
  cases allowDelete
  · dsimp only
    rw [superfloePoolStep_snd_false]
    simp [(superfloePoolStep_keep_conserves hρ distFn hphys).1]
  · rcases pool with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · simp [superfloePoolStep]
    · simp [superfloePoolStep]
    · simp only [superfloePoolStep, Bool.true_and]
      have hm1 := selectSmallestRadiusFloe_sum (fun x ↦ x.geom.mass) p (q :: rest)
      have hs_mem := selectSmallestRadiusFloe_mem_fst p (q :: rest)
      have hoth_mem := fun {x} hx ↦ selectSmallestRadiusFloe_mem_snd p (q :: rest) (x := x) hx
      rcases h_ar : selectSmallestRadiusFloe p (q :: rest) with ⟨s, _ | ⟨o, os⟩⟩
      · exfalso
        have hlen := selectSmallestRadiusFloe_snd_length p (q :: rest)
        rw [h_ar] at hlen; simp at hlen
      · rw [h_ar] at hm1 hs_mem hoth_mem
        dsimp only at hm1 hs_mem hoth_mem ⊢
        have hs_phys : IsPhysicalFloe s.geom := hphys s hs_mem
        have hm2 := selectNearestFloe_sum (fun x ↦ x.geom.mass) distFn s o os
        have hn_mem := selectNearestFloe_mem_fst distFn s o os
        rcases h_ad : selectNearestFloe distFn s o os with ⟨n, rem⟩
        rw [h_ad] at hm2 hn_mem
        dsimp only at hm2 hn_mem ⊢
        have hn_phys : IsPhysicalFloe n.geom := hphys n (hoth_mem hn_mem)
        split_ifs
        · simp only [Option.map_some, Option.getD_some, listFloeMass_def, List.map_cons,
            List.sum_cons] at hm1 ⊢
          linarith
        · simp only [Option.map_none, Option.getD_none, add_zero, listFloeMass_def, List.map_cons,
            List.sum_cons] at hm1 hm2 ⊢
          rw [mergeTwoFloes_mass hρ hs_phys hn_phys]
          linarith

/-- Fuel-bounded coarsening recursion repeatedly applying `superfloePoolStep` until at most `target`
particles remain in `pool`. -/
noncomputable def superfloeLoop (ρIce : ℝ) (distFn : FloeParticle → FloeParticle → ℝ)
    (allowDelete : Bool) (target : ℕ) :
    ℕ → List FloeParticle → List FloeParticle → List FloeParticle × List FloeParticle
  | 0, pool, del => (pool, del)
  | fuel + 1, pool, del =>
    if pool.length ≤ target then (pool, del)
    else
      let (pool', delOpt) := superfloePoolStep ρIce distFn allowDelete pool
      let del' := match delOpt with | none => del | some d => d :: del
      superfloeLoop ρIce distFn allowDelete target fuel pool' del'

theorem superfloeLoop_zero (ρIce : ℝ) (distFn : FloeParticle → FloeParticle → ℝ)
    (allowDelete : Bool) (target : ℕ) (pool del : List FloeParticle) :
    superfloeLoop ρIce distFn allowDelete target 0 pool del = (pool, del) := rfl

theorem superfloeLoop_succ (ρIce : ℝ) (distFn : FloeParticle → FloeParticle → ℝ)
    (allowDelete : Bool) (target fuel : ℕ) (pool del : List FloeParticle) :
    superfloeLoop ρIce distFn allowDelete target (fuel + 1) pool del =
      if pool.length ≤ target then (pool, del)
      else
        let (pool', delOpt) := superfloePoolStep ρIce distFn allowDelete pool
        let del' := match delOpt with | none => del | some d => d :: del
        superfloeLoop ρIce distFn allowDelete target fuel pool' del' := rfl

/-- Iterative superfloe coarsening loop: sorts `floes` in descending radius order, retains the `L₀`
largest floes, and iteratively coarsens the remaining pool until at most `max Ls 1` superfloes
remain (returning `(large ++ superPool, deletedList)`). -/
noncomputable def runSuperfloeAlg (ρIce : ℝ) (distFn : FloeParticle → FloeParticle → ℝ)
    (allowDelete : Bool) (L₀ Ls : ℕ) (floes : List FloeParticle) :
    List FloeParticle × List FloeParticle :=
  let sorted := floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)
  let large := sorted.take L₀
  let smallInit := sorted.drop L₀
  let (finalPool, deleted) :=
    superfloeLoop ρIce distFn allowDelete (max Ls 1) smallInit.length smallInit []
  (large ++ finalPool, deleted)

theorem runSuperfloeAlg_def (ρIce : ℝ) (distFn : FloeParticle → FloeParticle → ℝ)
    (allowDelete : Bool) (L₀ Ls : ℕ) (floes : List FloeParticle) :
    runSuperfloeAlg ρIce distFn allowDelete L₀ Ls floes =
      let sorted := floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)
      let large := sorted.take L₀
      let smallInit := sorted.drop L₀
      let (finalPool, deleted) :=
        superfloeLoop ρIce distFn allowDelete (max Ls 1) smallInit.length smallInit []
      (large ++ finalPool, deleted) := rfl

/-- **Termination & exact length reduction** of `runSuperfloeAlg` when `1 ≤ Ls` and
`L₀ + Ls ≤ floes.length`. -/
theorem runSuperfloeAlg_length (ρIce : ℝ) (distFn : FloeParticle → FloeParticle → ℝ)
    (allowDelete : Bool) {L₀ Ls : ℕ} (hLs : 1 ≤ Ls) (floes : List FloeParticle)
    (hle : L₀ + Ls ≤ floes.length) :
    (runSuperfloeAlg ρIce distFn allowDelete L₀ Ls floes).1.length = L₀ + Ls := by
  have hloop : ∀ (fuel : ℕ) (pool del : List FloeParticle),
      max Ls 1 ≤ pool.length → pool.length ≤ max Ls 1 + fuel →
      (superfloeLoop ρIce distFn allowDelete (max Ls 1) fuel pool del).1.length = max Ls 1 := by
    intro fuel
    induction fuel with
    | zero => intro pool del h1 h2; simp only [superfloeLoop]; omega
    | succ k ih =>
      intro pool del h1 h2
      simp only [superfloeLoop]
      split_ifs with hstop
      · dsimp only; omega
      · have h2pool : 2 ≤ pool.length := by omega
        have hstep := superfloePoolStep_length_of_two_le ρIce distFn allowDelete h2pool
        exact ih _ _ (by omega) (by omega)
  have hsorted :
      (floes.mergeSort (fun a b ↦ decide (b.geom.radius ≤ a.geom.radius))).length =
        floes.length :=
    List.length_mergeSort (l := floes)
  have htake : ((floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)).take L₀).length =
      L₀ := by
    rw [List.length_take, hsorted]; omega
  have hdrop : ((floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)).drop L₀).length =
      floes.length - L₀ := by
    rw [List.length_drop, hsorted]
  have hmax : max Ls 1 = Ls := max_eq_left hLs
  rw [runSuperfloeAlg_def, List.length_append, htake,
    hloop _ _ _ (by rw [hdrop, hmax]; omega) (by rw [hdrop]; omega), hmax]

/-- **Multi-step conservation theorem**: in `allowDelete = false` mode, `runSuperfloeAlg` preserves
total mass, concentration ($\sum r^2$), linear momentum, and spin angular momentum identically
across the entire coarsening loop. -/
theorem runSuperfloeAlg_keep_conserves {ρIce : ℝ} (hρ : 0 < ρIce)
    (distFn : FloeParticle → FloeParticle → ℝ) (L₀ Ls : ℕ) (floes : List FloeParticle)
    (hphys : ∀ p ∈ floes, IsPhysicalFloe p.geom) :
    let res := (runSuperfloeAlg ρIce distFn false L₀ Ls floes).1
    listFloeMass res = listFloeMass floes ∧
    listConcentrationSq res = listConcentrationSq floes ∧
    listLinearMomentum res = listLinearMomentum floes ∧
    listSpinAngularMomentum res = listSpinAngularMomentum floes := by
  have hloop : ∀ (fuel : ℕ) (pool del : List FloeParticle),
      (∀ p ∈ pool, IsPhysicalFloe p.geom) →
      let out := (superfloeLoop ρIce distFn false (max Ls 1) fuel pool del).1
      listFloeMass out = listFloeMass pool ∧
      listConcentrationSq out = listConcentrationSq pool ∧
      listLinearMomentum out = listLinearMomentum pool ∧
      listSpinAngularMomentum out = listSpinAngularMomentum pool := by
    intro fuel
    induction fuel with
    | zero => intro pool del _; simp [superfloeLoop]
    | succ k ih =>
      intro pool del hp
      simp only [superfloeLoop]
      split_ifs
      · simp
      · have hstep := superfloePoolStep_keep_conserves hρ distFn hp
        have hrec := ih (superfloePoolStep ρIce distFn false pool).1
          (match (superfloePoolStep ρIce distFn false pool).2 with
            | none => del | some d => d :: del) hstep.2.2.2.2
        exact ⟨hrec.1.trans hstep.1, hrec.2.1.trans hstep.2.1,
          hrec.2.2.1.trans hstep.2.2.1, hrec.2.2.2.trans hstep.2.2.2.1⟩
  let sorted := floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)
  have hperm : sorted.Perm floes := List.mergeSort_perm floes _
  have hphys_drop : ∀ p ∈ sorted.drop L₀, IsPhysicalFloe p.geom := fun p hp ↦
    hphys p (hperm.mem_iff.mp (List.mem_of_mem_drop hp))
  have hrec := hloop (sorted.drop L₀).length (sorted.drop L₀) [] hphys_drop
  have htake_drop : sorted.take L₀ ++ sorted.drop L₀ = sorted := List.take_append_drop L₀ sorted
  dsimp only [runSuperfloeAlg]
  simp only [listFloeMass_def, listConcentrationSq_def, listLinearMomentum_def,
    listSpinAngularMomentum_def, List.map_append, List.sum_append] at hrec ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrec.1, ← List.sum_append, ← List.map_append, htake_drop]; exact (hperm.map _).sum_eq
  · rw [hrec.2.1, ← List.sum_append, ← List.map_append, htake_drop]; exact (hperm.map _).sum_eq
  · rw [hrec.2.2.1, ← List.sum_append, ← List.map_append, htake_drop]; exact (hperm.map _).sum_eq
  · rw [hrec.2.2.2, ← List.sum_append, ← List.map_append, htake_drop]; exact (hperm.map _).sum_eq

/-- Direct bridge from `runSuperfloeAlg` (`allowDelete = false`) to the `Finset`-indexed
4-invariant predicate `HasSuperfloePhysicsConstraints` (`\eqref{eq:menew}`). -/
theorem runSuperfloeAlg_hasSuperfloePhysicsConstraints {ρIce : ℝ} (hρ : 0 < ρIce)
    (distFn : FloeParticle → FloeParticle → ℝ) (L₀ Ls : ℕ) (floes : List FloeParticle)
    (hphys : ∀ p ∈ floes, IsPhysicalFloe p.geom) :
    let res := (runSuperfloeAlg ρIce distFn false L₀ Ls floes).1
    HasSuperfloePhysicsConstraints
      (Finset.univ : Finset (Fin floes.length))
      (fun i ↦ floes[i].geom) (fun i ↦ floes[i].state)
      (Finset.univ : Finset (Fin res.length))
      (fun i ↦ res[i].geom) (fun i ↦ res[i].state) := by
  intro res
  have hcons := runSuperfloeAlg_keep_conserves hρ distFn L₀ Ls floes hphys
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [totalFloeMass_def, totalFloeMass_def,
      sum_univ_getElem_map (fun p ↦ p.geom.mass), sum_univ_getElem_map (fun p ↦ p.geom.mass)]
    exact hcons.1
  · rw [totalConcentrationSq_def, totalConcentrationSq_def,
      sum_univ_getElem_map (fun p ↦ p.geom.radius ^ 2),
      sum_univ_getElem_map (fun p ↦ p.geom.radius ^ 2)]
    exact hcons.2.1
  · rw [totalLinearMomentum_def, totalLinearMomentum_def,
      sum_univ_getElem_map (fun p ↦ p.geom.mass • p.state.vel),
      sum_univ_getElem_map (fun p ↦ p.geom.mass • p.state.vel)]
    exact hcons.2.2.1
  · rw [totalSpinAngularMomentum_def, totalSpinAngularMomentum_def,
      sum_univ_getElem_map (fun p ↦ p.geom.momentOfInertia * p.state.angVel),
      sum_univ_getElem_map (fun p ↦ p.geom.momentOfInertia * p.state.angVel)]
    exact hcons.2.2.2

/-- **Exact mass-accounting theorem with isolated-floe deletion**: total retained mass plus deleted
isolated-floe mass equals initial total mass identically. -/
theorem runSuperfloeAlg_mass_balance {ρIce : ℝ} (hρ : 0 < ρIce)
    (distFn : FloeParticle → FloeParticle → ℝ) (allowDelete : Bool) (L₀ Ls : ℕ)
    (floes : List FloeParticle) (hphys : ∀ p ∈ floes, IsPhysicalFloe p.geom) :
    let res := runSuperfloeAlg ρIce distFn allowDelete L₀ Ls floes
    listFloeMass res.1 + listFloeMass res.2 = listFloeMass floes := by
  have hloop : ∀ (fuel : ℕ) (pool del : List FloeParticle),
      (∀ p ∈ pool, IsPhysicalFloe p.geom) →
      let out := superfloeLoop ρIce distFn allowDelete (max Ls 1) fuel pool del
      listFloeMass out.1 + listFloeMass out.2 = listFloeMass pool + listFloeMass del := by
    intro fuel
    induction fuel with
    | zero => intro pool del _; simp [superfloeLoop]
    | succ k ih =>
      intro pool del hp
      simp only [superfloeLoop]
      split_ifs
      · rfl
      · have hbal := superfloePoolStep_delete_mass_balance hρ distFn allowDelete hp
        have hrec := ih (superfloePoolStep ρIce distFn allowDelete pool).1
          (match (superfloePoolStep ρIce distFn allowDelete pool).2 with
            | none => del | some d => d :: del) (superfloePoolStep_phys hρ distFn allowDelete hp)
        rw [hrec]
        rcases hstep_res : superfloePoolStep ρIce distFn allowDelete pool with ⟨p', _ | d⟩
        · rw [hstep_res] at hbal; simp only [Option.map_none, Option.getD_none, add_zero] at hbal
          rw [hbal]
        · rw [hstep_res] at hbal; simp only [Option.map_some, Option.getD_some] at hbal
          simp only [listFloeMass_cons]; linarith
  let sorted := floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)
  have hperm : sorted.Perm floes := List.mergeSort_perm floes _
  have hrec := hloop (sorted.drop L₀).length (sorted.drop L₀) [] fun p hp ↦
    hphys p (hperm.mem_iff.mp (List.mem_of_mem_drop hp))
  dsimp only [runSuperfloeAlg]
  simp only [listFloeMass_def, List.map_append, List.sum_append, List.map_nil, List.sum_nil,
    add_zero] at hrec ⊢
  rw [add_assoc, hrec, ← List.sum_append, ← List.map_append, List.take_append_drop]
  exact (hperm.map _).sum_eq

/-- Descending-sort optimality for `runSuperfloeAlg`: every floe in the retained `L₀`
large-floe prefix has radius at least every floe in the parameterized tail. -/
theorem runSuperfloeAlg_large_ge_small (L₀ : ℕ) (floes : List FloeParticle) :
    let sorted := floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)
    ∀ l ∈ sorted.take L₀, ∀ s ∈ sorted.drop L₀, s.geom.radius ≤ l.geom.radius := by
  intro sorted l hl s hs
  have hpw :
      List.Pairwise (fun a b : FloeParticle ↦ decide (b.geom.radius ≤ a.geom.radius) = true)
        sorted := by
    refine List.pairwise_mergeSort ?_ ?_ floes
    · intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  have hpw_app : List.Pairwise
      (fun a b : FloeParticle ↦ decide (b.geom.radius ≤ a.geom.radius) = true)
      (sorted.take L₀ ++ sorted.drop L₀) := by
    rwa [List.take_append_drop]
  have hrel := List.Pairwise.rel_of_mem_append hpw_app hl hs
  simpa only [decide_eq_true_eq] using hrel

private lemma mergeTwoFloes_thickness_mem_Icc {ρIce hMin hMax : ℝ} (hρ : 0 < ρIce)
    {p₁ p₂ : FloeParticle} (hp₁ : IsPhysicalFloe p₁.geom) (hp₂ : IsPhysicalFloe p₂.geom)
    (hd₁ : p₁.geom.density = ρIce) (hd₂ : p₂.geom.density = ρIce)
    (ht₁ : hMin ≤ p₁.geom.thickness ∧ p₁.geom.thickness ≤ hMax)
    (ht₂ : hMin ≤ p₂.geom.thickness ∧ p₂.geom.thickness ≤ hMax) :
    IsPhysicalFloe (mergeTwoFloes ρIce p₁ p₂).geom ∧
      (mergeTwoFloes ρIce p₁ p₂).geom.density = ρIce ∧
      hMin ≤ (mergeTwoFloes ρIce p₁ p₂).geom.thickness ∧
      (mergeTwoFloes ρIce p₁ p₂).geom.thickness ≤ hMax := by
  have hphys := isPhysicalFloe_mergeTwoFloes hρ hp₁ hp₂
  have hd : (mergeTwoFloes ρIce p₁ p₂).geom.density = ρIce := rfl
  have hpair_dens : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      ((fun i : Fin 2 ↦ if i = 0 then p₁.geom else p₂.geom) j).density = ρIce := by
    intro j _; fin_cases j <;> [exact hd₁; exact hd₂]
  have hpair_thick : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      hMin ≤ ((fun i : Fin 2 ↦ if i = 0 then p₁.geom else p₂.geom) j).thickness ∧
        ((fun i : Fin 2 ↦ if i = 0 then p₁.geom else p₂.geom) j).thickness ≤ hMax := by
    intro j _; fin_cases j <;> [exact ht₁; exact ht₂]
  have hpair_phys : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      IsPhysicalFloe ((fun i : Fin 2 ↦ if i = 0 then p₁.geom else p₂.geom) j) := by
    intro j _; fin_cases j <;> [exact hp₁; exact hp₂]
  have hmem := superfloeThickness_mem_Icc Finset.univ_nonempty
    (fun i : Fin 2 ↦ if i = 0 then p₁.geom else p₂.geom) hpair_phys hρ
    hpair_dens hpair_thick
  exact ⟨hphys, hd, hmem⟩

private lemma superfloePoolStep_keep_thickness_mem_Icc {ρIce hMin hMax : ℝ} (hρ : 0 < ρIce)
    (distFn : FloeParticle → FloeParticle → ℝ) {pool : List FloeParticle}
    (hinv : ∀ p ∈ pool, IsPhysicalFloe p.geom ∧ p.geom.density = ρIce ∧
      hMin ≤ p.geom.thickness ∧ p.geom.thickness ≤ hMax) :
    ∀ q ∈ (superfloePoolStep ρIce distFn false pool).1,
      IsPhysicalFloe q.geom ∧ q.geom.density = ρIce ∧
        hMin ≤ q.geom.thickness ∧ q.geom.thickness ≤ hMax := by
  intro q hq
  rcases pool with _ | ⟨p, _ | ⟨r, rest⟩⟩
  · simp [superfloePoolStep] at hq
  · simp only [superfloePoolStep, List.mem_singleton] at hq
    subst hq; exact hinv _ (by simp)
  · simp only [superfloePoolStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hq
    have hs_mem := selectSmallestRadiusFloe_mem_fst p (r :: rest)
    have hoth_mem := fun {x} hx ↦ selectSmallestRadiusFloe_mem_snd p (r :: rest) (x := x) hx
    rcases h_ar : selectSmallestRadiusFloe p (r :: rest) with ⟨s, _ | ⟨o, os⟩⟩
    · rw [h_ar] at hq hs_mem; simp only [List.mem_singleton] at hq; rw [hq]; exact hinv s hs_mem
    · rw [h_ar] at hq hs_mem hoth_mem
      dsimp only at hq hs_mem hoth_mem
      have hs := hinv s hs_mem
      have hn_mem := selectNearestFloe_mem_fst distFn s o os
      have hrem_mem := fun {x} hx ↦ selectNearestFloe_mem_snd distFn s o os (x := x) hx
      rcases h_ad : selectNearestFloe distFn s o os with ⟨n, rem⟩
      rw [h_ad] at hq hn_mem hrem_mem
      dsimp only at hq hn_mem hrem_mem
      rcases List.mem_cons.mp hq with rfl | hq_rem
      · have hn := hinv n (hoth_mem hn_mem)
        exact mergeTwoFloes_thickness_mem_Icc hρ hs.1 hn.1 hs.2.1 hn.2.1 hs.2.2 hn.2.2
      · exact hinv q (hoth_mem (hrem_mem hq_rem))

/-- **Convex-hull thickness preservation across the full algorithm (`allowDelete = false`)**:
when all input floes have density `ρIce > 0` and thicknesses inside `[hMin, hMax]`, every floe in
the coarsened output lies inside `[hMin, hMax]` with density `ρIce` and physical admissibility. -/
theorem runSuperfloeAlg_thickness_mem_Icc {ρIce hMin hMax : ℝ} (hρ : 0 < ρIce)
    (distFn : FloeParticle → FloeParticle → ℝ) (L₀ Ls : ℕ) (floes : List FloeParticle)
    (hinv : ∀ p ∈ floes, IsPhysicalFloe p.geom ∧ p.geom.density = ρIce ∧
      hMin ≤ p.geom.thickness ∧ p.geom.thickness ≤ hMax) :
    ∀ q ∈ (runSuperfloeAlg ρIce distFn false L₀ Ls floes).1,
      IsPhysicalFloe q.geom ∧ q.geom.density = ρIce ∧
        hMin ≤ q.geom.thickness ∧ q.geom.thickness ≤ hMax := by
  have hloop : ∀ (fuel : ℕ) (pool del : List FloeParticle),
      (∀ p ∈ pool, IsPhysicalFloe p.geom ∧ p.geom.density = ρIce ∧
        hMin ≤ p.geom.thickness ∧ p.geom.thickness ≤ hMax) →
      ∀ q ∈ (superfloeLoop ρIce distFn false (max Ls 1) fuel pool del).1,
        IsPhysicalFloe q.geom ∧ q.geom.density = ρIce ∧
          hMin ≤ q.geom.thickness ∧ q.geom.thickness ≤ hMax := by
    intro fuel
    induction fuel with
    | zero => intro pool del hp q hq; simp only [superfloeLoop] at hq; exact hp q hq
    | succ k ih =>
      intro pool del hp q hq
      simp only [superfloeLoop] at hq
      split_ifs at hq
      · exact hp q hq
      · exact ih _ _ (superfloePoolStep_keep_thickness_mem_Icc hρ distFn hp) q hq
  let sorted := floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)
  have hperm : sorted.Perm floes := List.mergeSort_perm floes _
  have hinv_sorted : ∀ p ∈ sorted, IsPhysicalFloe p.geom ∧ p.geom.density = ρIce ∧
      hMin ≤ p.geom.thickness ∧ p.geom.thickness ≤ hMax := fun p hp ↦
    hinv p (hperm.mem_iff.mp hp)
  intro q hq
  rw [runSuperfloeAlg_def] at hq
  dsimp only at hq
  rcases List.mem_append.mp hq with h_large | h_pool
  · exact hinv_sorted q (List.mem_of_mem_take h_large)
  · exact hloop (sorted.drop L₀).length (sorted.drop L₀) []
      (fun p hp ↦ hinv_sorted p (List.mem_of_mem_drop hp)) q h_pool

/-- No-coarsening boundary regime (`L₀ + Ls = floes.length`, `1 ≤ Ls`): zero coarsening iterations
occur, leaving floe count identical and the deleted list empty. -/
theorem runSuperfloeAlg_boundary_no_merge (ρIce : ℝ)
    (distFn : FloeParticle → FloeParticle → ℝ) (allowDelete : Bool) {L₀ Ls : ℕ}
    (hLs : 1 ≤ Ls) (floes : List FloeParticle) (heq : L₀ + Ls = floes.length) :
    (runSuperfloeAlg ρIce distFn allowDelete L₀ Ls floes).1.length = floes.length ∧
      (runSuperfloeAlg ρIce distFn allowDelete L₀ Ls floes).2 = [] := by
  have hlen := runSuperfloeAlg_length ρIce distFn allowDelete hLs floes heq.le
  rw [heq] at hlen
  refine ⟨hlen, ?_⟩
  rw [runSuperfloeAlg_def]; dsimp only
  set small := (floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)).drop L₀
  have hdrop_len : small.length = Ls := by
    dsimp only [small]; rw [List.length_drop, List.length_mergeSort]; omega
  cases hlen_eq : small.length with
  | zero => omega
  | succ k => rw [superfloeLoop_succ]; split_ifs <;> [rfl; omega]

/-- Bare-truncation limit (`floes.length ≤ L₀`, including `L₀ = floes.length, Ls = 0`): all floes
are retained in the large-floe prefix and zero coarsening iterations occur. -/
theorem runSuperfloeAlg_length_of_ge_length (ρIce : ℝ)
    (distFn : FloeParticle → FloeParticle → ℝ) (allowDelete : Bool) (L₀ Ls : ℕ)
    (floes : List FloeParticle) (hle : floes.length ≤ L₀) :
    (runSuperfloeAlg ρIce distFn allowDelete L₀ Ls floes).1.length = floes.length ∧
      (runSuperfloeAlg ρIce distFn allowDelete L₀ Ls floes).2 = [] := by
  have hsorted_len :
      (floes.mergeSort (fun a b ↦ decide (b.geom.radius ≤ a.geom.radius))).length =
        floes.length :=
    List.length_mergeSort (l := floes)
  have hdrop : (floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)).drop L₀ = [] :=
    List.drop_of_length_le (hsorted_len.trans_le hle)
  have htake : (floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)).take L₀ =
      floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius) :=
    List.take_of_length_le (hsorted_len.trans_le hle)
  rw [runSuperfloeAlg_def]; dsimp only
  rw [htake, hdrop, List.length_nil, superfloeLoop_zero, List.append_nil, hsorted_len]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2105_13569
end
