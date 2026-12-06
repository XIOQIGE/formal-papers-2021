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
public import Papers.arxiv_2105_13569.SuperfloeAlgorithm

/-!
# Superfloe Parameterization Witnesses and Unified Export (`arXiv:2105.13569`)

Re-exports the Section 3.2–3.3 coarsening algorithm (Algorithm 1) and Table 1
modules from Chen, Deng, and Stechmann (`arXiv:2105.13569`)—namely
`PeriodicTorusDistance` (`isolatedThreshold`, `periodicTorusDist`, `torusFloeDist`),
`FloeSelection` (`mergeTwoFloes`, `selectSmallestRadiusFloe`, `selectNearestFloe`, list
aggregates), and `SuperfloeAlgorithm` (`superfloePoolStep`, `superfloeLoop`, `runSuperfloeAlg` and
conservation/mass-balance/boundary theorems)—and provides concrete execution witnesses.

## Main declarations

* `Papers.arxiv_2105_13569.sampleFourFloes`, `sampleFourFloes_def`,
  `sampleFourFloes_alg_witness`, `sampleFourFloes_torusFloeDist_witness`: 4-floe coarsening
  witnesses (`L₀ = 1, Ls = 2`) under `periodicTorusDist 50000` and `torusFloeDist 50000` on
  `EuclideanGeometry.PeriodicTorus (Fin 2) 50000`.
* `Papers.arxiv_2105_13569.sampleIsolatedClusterFloes`, `sampleIsolatedClusterFloes_def`,
  `sampleIsolatedClusterFloes_delete_witness`, `sampleIsolatedClusterFloes_keep_witness`,
  `sampleIsolatedClusterFloes_torusFloeDist_witness`: isolated-floe deletion (`allowDelete = true`),
  non-deletion next-smallest search fallback (`allowDelete = false`), concentration-drop, and
  mass-balance witnesses.
* `Papers.arxiv_2105_13569.table1_row1_no_merge_witness`: 40-floe Row 1 witness of Table 1
  (`L₀ = 20`, `Ls = 20`, `L_r = 40`).

## Source correspondence

In `superfloe_arXiv.tex`:
* Section 3.2 (Algorithm 1, lines 402–443) and Section 3.3 / Table 1 (lines 467–495).
-/

public section

namespace Papers.arxiv_2105_13569

/-! ### 1. Congruence and Sorting Helpers for Benchmark Witnesses -/

private lemma selectNearestFloe_congr {d₁ d₂ : FloeParticle → FloeParticle → ℝ}
    {anchor p : FloeParticle} {ps : List FloeParticle}
    (h : ∀ x ∈ p :: ps, d₁ anchor x = d₂ anchor x) :
    selectNearestFloe d₁ anchor p ps = selectNearestFloe d₂ anchor p ps := by
  induction ps generalizing p with
  | nil => rw [selectNearestFloe_def, selectNearestFloe_def]
  | cons q qs ih =>
    rw [selectNearestFloe_def, selectNearestFloe_def]
    dsimp only
    rw [h q (by simp), h p (by simp)]
    split_ifs
    · rw [ih (fun x hx ↦ h x (by simp at hx ⊢; tauto))]
    · rw [ih (fun x hx ↦ h x (by simp at hx ⊢; tauto))]

private lemma superfloePoolStep_congr (ρIce : ℝ) {d₁ d₂ : FloeParticle → FloeParticle → ℝ}
    (allowDelete : Bool) {pool : List FloeParticle}
    (h : ∀ x ∈ pool, ∀ y ∈ pool, d₁ x y = d₂ x y) :
    superfloePoolStep ρIce d₁ allowDelete pool = superfloePoolStep ρIce d₂ allowDelete pool := by
  rcases pool with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · rw [superfloePoolStep_def, superfloePoolStep_def]
  · rw [superfloePoolStep_def, superfloePoolStep_def]
  · rw [superfloePoolStep_def, superfloePoolStep_def]
    dsimp only
    have hs_mem := selectSmallestRadiusFloe_mem_fst p (q :: rest)
    have hoth_mem := fun {x} hx ↦ selectSmallestRadiusFloe_mem_snd p (q :: rest) (x := x) hx
    rcases h_ar : selectSmallestRadiusFloe p (q :: rest) with ⟨s, _ | ⟨o, os⟩⟩
    · simp
    · rw [h_ar] at hs_mem hoth_mem
      dsimp only at hs_mem hoth_mem ⊢
      have hnear : selectNearestFloe d₁ s o os = selectNearestFloe d₂ s o os :=
        selectNearestFloe_congr fun x hx ↦ h s hs_mem x (hoth_mem hx)
      rw [hnear]
      have hn_mem := selectNearestFloe_mem_fst d₂ s o os
      rw [h s hs_mem (selectNearestFloe d₂ s o os).1 (hoth_mem hn_mem)]
      cases allowDelete
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [mergeNextNonIsolated_congr ρIce (p :: q :: rest).length [] (p :: q :: rest) _
          (by simpa using h)]
      · rfl

private lemma runSuperfloeAlg_congr_one_step (ρIce : ℝ)
    {d₁ d₂ : FloeParticle → FloeParticle → ℝ} (allowDelete : Bool) {L₀ Ls : ℕ}
    (hLs : 1 ≤ Ls) {floes : List FloeParticle} (hlen : floes.length = L₀ + Ls + 1)
    (h : ∀ a ∈ floes, ∀ b ∈ floes, d₁ a b = d₂ a b) :
    runSuperfloeAlg ρIce d₁ allowDelete L₀ Ls floes =
      runSuperfloeAlg ρIce d₂ allowDelete L₀ Ls floes := by
  rw [runSuperfloeAlg_def, runSuperfloeAlg_def]; dsimp only
  set sorted := floes.mergeSort (fun a b ↦ b.geom.radius ≤ a.geom.radius)
  set smallInit := sorted.drop L₀
  have hperm : sorted.Perm floes := List.mergeSort_perm floes _
  have hsmall_len : smallInit.length = Ls + 1 := by
    dsimp [smallInit, sorted]; rw [List.length_drop, List.length_mergeSort]; omega
  have hstep : superfloePoolStep ρIce d₁ allowDelete smallInit =
      superfloePoolStep ρIce d₂ allowDelete smallInit :=
    superfloePoolStep_congr ρIce allowDelete fun x hx y hy ↦
      h x (hperm.mem_iff.mp (List.mem_of_mem_drop hx))
        y (hperm.mem_iff.mp (List.mem_of_mem_drop hy))
  have h2 : 2 ≤ smallInit.length := by omega
  have hstep_len : (superfloePoolStep ρIce d₂ allowDelete smallInit).1.length = Ls := by
    have := superfloePoolStep_length_of_two_le ρIce d₂ allowDelete h2; omega
  have hloop_eq :
      superfloeLoop ρIce d₁ allowDelete (max Ls 1) smallInit.length smallInit [] =
        superfloeLoop ρIce d₂ allowDelete (max Ls 1) smallInit.length smallInit [] := by
    rw [hsmall_len, superfloeLoop_succ, superfloeLoop_succ]
    simp only [hsmall_len, max_eq_left hLs, show ¬ (Ls + 1 ≤ Ls) by omega, ↓reduceIte, hstep]
    rcases hs_res : superfloePoolStep ρIce d₂ allowDelete smallInit with ⟨pool', delOpt⟩
    have hpool'_len : pool'.length = Ls := by rw [hs_res] at hstep_len; exact hstep_len
    cases hLs_eq : Ls with
    | zero => omega
    | succ k => rw [superfloeLoop_succ, superfloeLoop_succ]; simp [hpool'_len, hLs_eq]
  rw [hloop_eq]

private lemma four_floes_sorted_and_smallest {p₀ p₁ p₂ p₃ : FloeParticle}
    (h01 : p₁.geom.radius < p₀.geom.radius) (h12 : p₂.geom.radius < p₁.geom.radius)
    (h23 : p₃.geom.radius < p₂.geom.radius) :
    [p₀, p₁, p₂, p₃].mergeSort (fun a b ↦ decide (b.geom.radius ≤ a.geom.radius)) =
        [p₀, p₁, p₂, p₃] ∧
      selectSmallestRadiusFloe p₁ [p₂, p₃] = (p₃, [p₁, p₂]) := by
  have hpw : List.Pairwise (fun a b : FloeParticle ↦ b.geom.radius < a.geom.radius)
      [p₀, p₁, p₂, p₃] := by
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
      List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩
    · rcases by simpa using hx with rfl | rfl | rfl <;> linarith
    · rcases by simpa using hx with rfl | rfl <;> linarith
    · simp only [List.mem_singleton] at hx; subst hx; exact h23
  refine ⟨mergeSort_desc_radius_eq_self [p₀, p₁, p₂, p₃] hpw, ?_⟩
  rw [selectSmallestRadiusFloe_def]; dsimp only
  simp only [ite_eq_left h12.le]
  rw [selectSmallestRadiusFloe_def]; dsimp only
  simp only [ite_eq_left h23.le]
  rw [selectSmallestRadiusFloe_def]

/-! ### 2. Concrete Execution & Benchmark Verification Witnesses -/

/-- Benchmark four-floe physical configuration at marginal-ice-zone scales exercising
`runSuperfloeAlg` coarsening to `(L₀ = 1, Ls = 2, L_r = 3)`. -/
noncomputable def sampleFourFloes : List FloeParticle :=
  [ ⟨sampleLargeFloe, ⟨!₂[10000, 10000], 0, !₂[1 / 10, 0], 1 / 100000⟩⟩,
    ⟨⟨2500, 12 / 10, table2IceDensity⟩, ⟨!₂[15000, 15000], 0, !₂[1 / 20, 1 / 20], 0⟩⟩,
    ⟨sampleSmallFloe, ⟨!₂[20000, 20000], 0, !₂[0, 1 / 10], -(1 / 100000)⟩⟩,
    ⟨⟨1200, 3 / 10, table2IceDensity⟩, ⟨!₂[21000, 20500], 0, !₂[-(1 / 20), 0], 1 / 100000⟩⟩ ]

theorem sampleFourFloes_def :
    sampleFourFloes =
      [ ⟨sampleLargeFloe, ⟨!₂[10000, 10000], 0, !₂[1 / 10, 0], 1 / 100000⟩⟩,
        ⟨⟨2500, 12 / 10, table2IceDensity⟩, ⟨!₂[15000, 15000], 0, !₂[1 / 20, 1 / 20], 0⟩⟩,
        ⟨sampleSmallFloe, ⟨!₂[20000, 20000], 0, !₂[0, 1 / 10], -(1 / 100000)⟩⟩,
        ⟨⟨1200, 3 / 10, table2IceDensity⟩, ⟨!₂[21000, 20500], 0, !₂[-(1 / 20), 0],
          1 / 100000⟩⟩ ] := by rfl

/-- Concrete verification that `runSuperfloeAlg` coarsens `sampleFourFloes` to `3` floes while
conserving total mass, concentration proxy, linear momentum, spin angular momentum, and strictly
increasing the minimum floe radius above `1200`. -/
theorem sampleFourFloes_alg_witness :
    let res := runSuperfloeAlg table2IceDensity
      (fun a b ↦ periodicTorusDist 50000 a.state.pos b.state.pos) false 1 2 sampleFourFloes
    res.1.length = 3 ∧
    listFloeMass res.1 = listFloeMass sampleFourFloes ∧
    listConcentrationSq res.1 = listConcentrationSq sampleFourFloes ∧
    listLinearMomentum res.1 = listLinearMomentum sampleFourFloes ∧
    listSpinAngularMomentum res.1 = listSpinAngularMomentum sampleFourFloes ∧
    (∀ q ∈ res.1, 1200 < q.geom.radius) := by
  have hphys : ∀ p ∈ sampleFourFloes, IsPhysicalFloe p.geom := fun p hp ↦ by
    simp only [sampleFourFloes_def, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · infer_instance
    · exact ⟨by norm_num, by norm_num, table2IceDensity_pos⟩
    · infer_instance
    · exact ⟨by norm_num, by norm_num, table2IceDensity_pos⟩
  let d := fun a b : FloeParticle ↦ periodicTorusDist 50000 a.state.pos b.state.pos
  have hlen := runSuperfloeAlg_length table2IceDensity d false (L₀ := 1) (Ls := 2)
    (by omega) sampleFourFloes (by simp [sampleFourFloes_def])
  have hcons := runSuperfloeAlg_keep_conserves table2IceDensity_pos d 1 2 sampleFourFloes hphys
  have hr_min : ∀ q ∈ (runSuperfloeAlg table2IceDensity d false 1 2 sampleFourFloes).1,
      1200 < q.geom.radius := by
    let p₀ : FloeParticle := ⟨sampleLargeFloe, ⟨!₂[10000, 10000], 0, !₂[1 / 10, 0], 1 / 100000⟩⟩
    let p₁ : FloeParticle :=
      ⟨⟨2500, 12 / 10, table2IceDensity⟩, ⟨!₂[15000, 15000], 0, !₂[1 / 20, 1 / 20], 0⟩⟩
    let p₂ : FloeParticle :=
      ⟨sampleSmallFloe, ⟨!₂[20000, 20000], 0, !₂[0, 1 / 10], -(1 / 100000)⟩⟩
    let p₃ : FloeParticle :=
      ⟨⟨1200, 3 / 10, table2IceDensity⟩, ⟨!₂[21000, 20500], 0, !₂[-(1 / 20), 0], 1 / 100000⟩⟩
    obtain ⟨hsorted, har⟩ := four_floes_sorted_and_smallest
      (show p₁.geom.radius < p₀.geom.radius by simp [p₀, p₁, sampleLargeFloe_def]; norm_num)
      (show p₂.geom.radius < p₁.geom.radius by simp [p₁, p₂, sampleSmallFloe_def]; norm_num)
      (show p₃.geom.radius < p₂.geom.radius by simp [p₂, p₃, sampleSmallFloe_def]; norm_num)
    rw [← sampleFourFloes_def] at hsorted
    rcases h_ad : selectNearestFloe d p₃ p₁ [p₂] with ⟨n, rem⟩
    have hrem_len : rem.length = 1 := by
      have := selectNearestFloe_snd_length d p₃ p₁ [p₂]; rw [h_ad] at this; exact this
    rcases rem with _ | ⟨r₀, _ | ⟨_, _⟩⟩
    · simp at hrem_len
    · have hle_n : d p₃ n ≤ isolatedThreshold p₃.geom.radius n.geom.radius := by
        have hle_p2 : d p₃ n ≤ d p₃ p₂ := by
          have := selectNearestFloe_le d p₃ p₁ [p₂] p₂ (by simp)
          rwa [h_ad] at this
        have hp2_dist : d p₃ p₂ ≤ dist p₃.state.pos p₂.state.pos :=
          periodicTorusDist_le_dist 50000 p₃.state.pos p₂.state.pos
        have hdist_sq : dist p₃.state.pos p₂.state.pos ^ 2 = 1250000 := by
          rw [EuclideanSpace.dist_sq_eq]
          simp [p₃, p₂, Fin.sum_univ_two, Real.dist_eq]; norm_num
        have hdist_le : dist p₃.state.pos p₂.state.pos ≤ 2000 := by
          rw [← Real.sqrt_sq dist_nonneg, hdist_sq]
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hn_mem' : n ∈ [p₁, p₂] := by
          have := selectNearestFloe_mem_fst d p₃ p₁ [p₂]; rwa [h_ad] at this
        have hn_r : 1510 ≤ n.geom.radius := by
          rcases by simpa using hn_mem' with rfl | rfl
          · simp [p₁]; norm_num
          · simp [p₂, sampleSmallFloe_def]
        have hthr_ge : 2000 ≤ isolatedThreshold p₃.geom.radius n.geom.radius := by
          rw [isolatedThreshold_def]
          have hr3 : p₃.geom.radius = 1200 := by simp [p₃]
          have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
            Real.le_sqrt_of_sq_le (by norm_num)
          nlinarith
        exact hle_p2.trans (hp2_dist.trans (hdist_le.trans hthr_ge))
      have hpool : (superfloeLoop table2IceDensity d false (max 2 1) [p₁, p₂, p₃].length
          [p₁, p₂, p₃] []).1 = [mergeTwoFloes table2IceDensity p₃ n, r₀] := by
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          Nat.max_eq_left (show 1 ≤ 2 by omega)]
        rw [superfloeLoop_succ]
        simp only [List.length_cons, List.length_nil, show ¬ (3 ≤ 2) by omega, ↓reduceIte,
          superfloePoolStep_def, har, h_ad, Bool.false_eq_true]
        rw [mergeNextNonIsolated_succ_cons]
        simp only [har, List.nil_append, h_ad, hle_n, ↓reduceIte]
        rw [superfloeLoop_succ]
        simp only [List.length_cons, List.length_nil, le_refl, ↓reduceIte]
      intro q hq
      rw [runSuperfloeAlg_def] at hq
      dsimp only at hq
      rw [show (sampleFourFloes.mergeSort fun a b ↦ decide (b.geom.radius ≤ a.geom.radius)) =
          [p₀, p₁, p₂, p₃] from hsorted] at hq
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hq
      rw [hpool] at hq
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      have hn_mem : n ∈ [p₁, p₂] := by
        have := selectNearestFloe_mem_fst d p₃ p₁ [p₂]; rwa [h_ad] at this
      have hr₀_mem : r₀ ∈ [p₁, p₂] := selectNearestFloe_mem_snd d p₃ p₁ [p₂] (x := r₀)
        (by rw [h_ad]; exact List.mem_cons_self)
      rcases hq with rfl | rfl | rfl
      · simp [p₀, sampleLargeFloe_def]; norm_num
      · have hge := le_mergeFloeGeom_radius
          (fun i : Fin 2 ↦ if i = 0 then p₃.geom else n.geom) table2IceDensity (j := 1)
          (Finset.mem_univ 1)
        have hn_gt : 1200 < n.geom.radius := by
          rcases by simpa using hn_mem with rfl | rfl
          · simp [p₁]; norm_num
          · simp [p₂, sampleSmallFloe_def]; norm_num
        have hmerge_r : (mergeTwoFloes table2IceDensity p₃ n).geom.radius =
            (mergeFloeGeom Finset.univ (fun i : Fin 2 ↦ if i = 0 then p₃.geom else n.geom)
              table2IceDensity).radius := by
          simp only [mergeTwoFloes_def, mergeFloeCluster_def]
        rw [hmerge_r]
        exact lt_of_lt_of_le hn_gt (by simpa using hge)
      · rcases by simpa using hr₀_mem with rfl | rfl
        · simp [p₁]; norm_num
        · simp [p₂, sampleSmallFloe_def]; norm_num
    · simp at hrem_len
  exact ⟨hlen, hcons.1, hcons.2.1, hcons.2.2.1, hcons.2.2.2, hr_min⟩

/-- Canonical `EuclideanGeometry.PeriodicTorus` witness on `sampleFourFloes`: all four floe
centers lie in `[0, 50000)^2`, so `torusFloeDist 50000` agrees with `periodicTorusDist 50000` on
every pair and `runSuperfloeAlg` driven directly by `torusFloeDist 50000` coarsens to `3` floes
while preserving all four physical invariants and raising minimum radius above `1200`. -/
theorem sampleFourFloes_torusFloeDist_witness :
    (∀ a ∈ sampleFourFloes, ∀ b ∈ sampleFourFloes,
      torusFloeDist 50000 a b = periodicTorusDist 50000 a.state.pos b.state.pos) ∧
    let res := runSuperfloeAlg table2IceDensity (torusFloeDist 50000) false 1 2 sampleFourFloes
    res.1.length = 3 ∧
    listFloeMass res.1 = listFloeMass sampleFourFloes ∧
    listConcentrationSq res.1 = listConcentrationSq sampleFourFloes ∧
    listLinearMomentum res.1 = listLinearMomentum sampleFourFloes ∧
    listSpinAngularMomentum res.1 = listSpinAngularMomentum sampleFourFloes ∧
    (∀ q ∈ res.1, 1200 < q.geom.radius) := by
  have hbox : ∀ a ∈ sampleFourFloes, ∀ j : Fin 2, 0 ≤ a.state.pos j ∧ a.state.pos j < 50000 := by
    intro a ha j
    simp only [sampleFourFloes_def, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> fin_cases j <;> norm_num
  have hdist : ∀ a ∈ sampleFourFloes, ∀ b ∈ sampleFourFloes,
      torusFloeDist 50000 a b = periodicTorusDist 50000 a.state.pos b.state.pos := fun a ha b hb ↦
    torusFloeDist_eq_periodicTorusDist (by norm_num) (hbox a ha) (hbox b hb)
  have halg :
      runSuperfloeAlg table2IceDensity (torusFloeDist 50000) false 1 2 sampleFourFloes =
        runSuperfloeAlg table2IceDensity
          (fun a b ↦ periodicTorusDist 50000 a.state.pos b.state.pos) false 1 2 sampleFourFloes :=
    runSuperfloeAlg_congr_one_step table2IceDensity false (L₀ := 1) (Ls := 2) (by omega)
      (by simp [sampleFourFloes_def]) hdist
  refine ⟨hdist, ?_⟩
  dsimp only
  rw [halg]
  exact sampleFourFloes_alg_witness

/-- Four-floe physical configuration on `[0, 50000)^2` containing one well-isolated small floe
at periodic distance strictly greater than `isolatedThreshold` from every neighbor, exercising the
isolated-floe deletion branch (`allowDelete = true`). -/
noncomputable def sampleIsolatedClusterFloes : List FloeParticle :=
  [ ⟨sampleLargeFloe, ⟨!₂[10000, 10000], 0, !₂[1 / 10, 0], 1 / 100000⟩⟩,
    ⟨⟨2500, 12 / 10, table2IceDensity⟩, ⟨!₂[15000, 15000], 0, !₂[1 / 20, 1 / 20], 0⟩⟩,
    ⟨sampleSmallFloe, ⟨!₂[16000, 15000], 0, !₂[0, 1 / 10], -(1 / 100000)⟩⟩,
    ⟨⟨1000, 3 / 10, table2IceDensity⟩, ⟨!₂[40000, 40000], 0, !₂[-(1 / 20), 0], 1 / 100000⟩⟩ ]

theorem sampleIsolatedClusterFloes_def :
    sampleIsolatedClusterFloes =
      [ ⟨sampleLargeFloe, ⟨!₂[10000, 10000], 0, !₂[1 / 10, 0], 1 / 100000⟩⟩,
        ⟨⟨2500, 12 / 10, table2IceDensity⟩, ⟨!₂[15000, 15000], 0, !₂[1 / 20, 1 / 20], 0⟩⟩,
        ⟨sampleSmallFloe, ⟨!₂[16000, 15000], 0, !₂[0, 1 / 10], -(1 / 100000)⟩⟩,
        ⟨⟨1000, 3 / 10, table2IceDensity⟩, ⟨!₂[40000, 40000], 0, !₂[-(1 / 20), 0],
          1 / 100000⟩⟩ ] := by rfl

/-- Deletion + concentration-drop witness (`allowDelete = true`): running `runSuperfloeAlg` on
`sampleIsolatedClusterFloes` with `L₀ = 1`, `Ls = 2` deletes the isolated smallest floe
(`res.2.length = 1`), strictly lowers total concentration `listConcentrationSq`, and satisfies
exact mass balance `listFloeMass res.1 + listFloeMass res.2 = listFloeMass floes`. -/
theorem sampleIsolatedClusterFloes_delete_witness :
    let res := runSuperfloeAlg table2IceDensity
      (fun a b ↦ periodicTorusDist 50000 a.state.pos b.state.pos) true 1 2
      sampleIsolatedClusterFloes
    res.1.length = 3 ∧
    res.2.length = 1 ∧
    listConcentrationSq res.1 < listConcentrationSq sampleIsolatedClusterFloes ∧
    listFloeMass res.1 + listFloeMass res.2 = listFloeMass sampleIsolatedClusterFloes := by
  have hphys : ∀ p ∈ sampleIsolatedClusterFloes, IsPhysicalFloe p.geom := fun p hp ↦ by
    simp only [sampleIsolatedClusterFloes_def, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · infer_instance
    · exact ⟨by norm_num, by norm_num, table2IceDensity_pos⟩
    · infer_instance
    · exact ⟨by norm_num, by norm_num, table2IceDensity_pos⟩
  let d := fun a b : FloeParticle ↦ periodicTorusDist 50000 a.state.pos b.state.pos
  have hlen := runSuperfloeAlg_length table2IceDensity d true (L₀ := 1) (Ls := 2)
    (by omega) sampleIsolatedClusterFloes (by simp [sampleIsolatedClusterFloes_def])
  have hmass := runSuperfloeAlg_mass_balance table2IceDensity_pos d true 1 2
    sampleIsolatedClusterFloes hphys
  let p₀ : FloeParticle := ⟨sampleLargeFloe, ⟨!₂[10000, 10000], 0, !₂[1 / 10, 0], 1 / 100000⟩⟩
  let p₁ : FloeParticle :=
    ⟨⟨2500, 12 / 10, table2IceDensity⟩, ⟨!₂[15000, 15000], 0, !₂[1 / 20, 1 / 20], 0⟩⟩
  let p₂ : FloeParticle :=
    ⟨sampleSmallFloe, ⟨!₂[16000, 15000], 0, !₂[0, 1 / 10], -(1 / 100000)⟩⟩
  let p₃ : FloeParticle :=
    ⟨⟨1000, 3 / 10, table2IceDensity⟩, ⟨!₂[40000, 40000], 0, !₂[-(1 / 20), 0], 1 / 100000⟩⟩
  obtain ⟨hsorted, har⟩ := four_floes_sorted_and_smallest
    (show p₁.geom.radius < p₀.geom.radius by simp [p₀, p₁, sampleLargeFloe_def]; norm_num)
    (show p₂.geom.radius < p₁.geom.radius by simp [p₁, p₂, sampleSmallFloe_def]; norm_num)
    (show p₃.geom.radius < p₂.geom.radius by simp [p₂, p₃, sampleSmallFloe_def]; norm_num)
  rw [← sampleIsolatedClusterFloes_def] at hsorted
  have hisol :
      isolatedThreshold p₃.geom.radius (selectNearestFloe d p₃ p₁ [p₂]).1.geom.radius <
        d p₃ (selectNearestFloe d p₃ p₁ [p₂]).1 := by
    have hn_mem := selectNearestFloe_mem_fst d p₃ p₁ [p₂]
    have hpair := periodicTorusDist_50000_isolated_gt
    rcases by simpa using hn_mem with h_eq | h_eq
    · rw [h_eq]; simpa [p₃, p₁, d] using hpair.1
    · rw [h_eq]; simpa [p₃, p₂, sampleSmallFloe_def, d] using hpair.2
  have hres_eq :
      runSuperfloeAlg table2IceDensity d true 1 2 sampleIsolatedClusterFloes =
        ([p₀, p₁, p₂], [p₃]) := by
    rw [runSuperfloeAlg_def]; dsimp only
    rw [show (sampleIsolatedClusterFloes.mergeSort fun a b ↦
        decide (b.geom.radius ≤ a.geom.radius)) = [p₀, p₁, p₂, p₃] from hsorted]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.max_eq_left (show 1 ≤ 2 by omega)]
    rw [superfloeLoop_succ]
    simp only [List.length_cons, List.length_nil, show ¬ (3 ≤ 2) by omega, ↓reduceIte,
      superfloePoolStep_def, har, hisol, ↓reduceIte]
    rw [superfloeLoop_succ]; simp
  have hdel_len : (runSuperfloeAlg table2IceDensity d true 1 2
      sampleIsolatedClusterFloes).2.length = 1 := by rw [hres_eq]; rfl
  have hconc_lt : listConcentrationSq
      (runSuperfloeAlg table2IceDensity d true 1 2 sampleIsolatedClusterFloes).1 <
      listConcentrationSq sampleIsolatedClusterFloes := by
    rw [hres_eq]; dsimp only
    simp only [sampleIsolatedClusterFloes_def, listConcentrationSq_cons, listConcentrationSq_nil]
    have hp3 : 0 < p₃.geom.radius ^ 2 := by simp [p₃]
    linarith
  exact ⟨hlen, hdel_len, hconc_lt, hmass⟩

/-- Non-deletion fallback witness (`allowDelete = false`, `superfloe_arXiv.tex:437-438`): running
`runSuperfloeAlg` on `sampleIsolatedClusterFloes` with `L₀ = 1`, `Ls = 2` keeps the isolated
smallest floe `p₃` intact in the output, skips it to merge the next smallest floe `p₂` with its
nearby neighbor `p₁`, leaves `deleted = []`, and conserves all four physical invariants. -/
theorem sampleIsolatedClusterFloes_keep_witness :
    let res := runSuperfloeAlg table2IceDensity
      (fun a b ↦ periodicTorusDist 50000 a.state.pos b.state.pos) false 1 2
      sampleIsolatedClusterFloes
    let p₃ : FloeParticle :=
      ⟨⟨1000, 3 / 10, table2IceDensity⟩, ⟨!₂[40000, 40000], 0, !₂[-(1 / 20), 0], 1 / 100000⟩⟩
    res.1.length = 3 ∧
    res.2 = [] ∧
    p₃ ∈ res.1 ∧
    listFloeMass res.1 = listFloeMass sampleIsolatedClusterFloes ∧
    listConcentrationSq res.1 = listConcentrationSq sampleIsolatedClusterFloes ∧
    listLinearMomentum res.1 = listLinearMomentum sampleIsolatedClusterFloes ∧
    listSpinAngularMomentum res.1 = listSpinAngularMomentum sampleIsolatedClusterFloes := by
  have hphys : ∀ p ∈ sampleIsolatedClusterFloes, IsPhysicalFloe p.geom := fun p hp ↦ by
    simp only [sampleIsolatedClusterFloes_def, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · infer_instance
    · exact ⟨by norm_num, by norm_num, table2IceDensity_pos⟩
    · infer_instance
    · exact ⟨by norm_num, by norm_num, table2IceDensity_pos⟩
  let d := fun a b : FloeParticle ↦ periodicTorusDist 50000 a.state.pos b.state.pos
  have hlen := runSuperfloeAlg_length table2IceDensity d false (L₀ := 1) (Ls := 2)
    (by omega) sampleIsolatedClusterFloes (by simp [sampleIsolatedClusterFloes_def])
  have hcons := runSuperfloeAlg_keep_conserves table2IceDensity_pos d 1 2
    sampleIsolatedClusterFloes hphys
  let p₀ : FloeParticle := ⟨sampleLargeFloe, ⟨!₂[10000, 10000], 0, !₂[1 / 10, 0], 1 / 100000⟩⟩
  let p₁ : FloeParticle :=
    ⟨⟨2500, 12 / 10, table2IceDensity⟩, ⟨!₂[15000, 15000], 0, !₂[1 / 20, 1 / 20], 0⟩⟩
  let p₂ : FloeParticle :=
    ⟨sampleSmallFloe, ⟨!₂[16000, 15000], 0, !₂[0, 1 / 10], -(1 / 100000)⟩⟩
  let p₃ : FloeParticle :=
    ⟨⟨1000, 3 / 10, table2IceDensity⟩, ⟨!₂[40000, 40000], 0, !₂[-(1 / 20), 0], 1 / 100000⟩⟩
  obtain ⟨hsorted, har⟩ := four_floes_sorted_and_smallest
    (show p₁.geom.radius < p₀.geom.radius by simp [p₀, p₁, sampleLargeFloe_def]; norm_num)
    (show p₂.geom.radius < p₁.geom.radius by simp [p₁, p₂, sampleSmallFloe_def]; norm_num)
    (show p₃.geom.radius < p₂.geom.radius by simp [p₂, p₃, sampleSmallFloe_def]; norm_num)
  rw [← sampleIsolatedClusterFloes_def] at hsorted
  have hisol :
      isolatedThreshold p₃.geom.radius (selectNearestFloe d p₃ p₁ [p₂]).1.geom.radius <
        d p₃ (selectNearestFloe d p₃ p₁ [p₂]).1 := by
    have hn_mem := selectNearestFloe_mem_fst d p₃ p₁ [p₂]
    have hpair := periodicTorusDist_50000_isolated_gt
    rcases by simpa using hn_mem with h_eq | h_eq
    · rw [h_eq]; simpa [p₃, p₁, d] using hpair.1
    · rw [h_eq]; simpa [p₃, p₂, sampleSmallFloe_def, d] using hpair.2
  have har2 : selectSmallestRadiusFloe p₁ [p₂] = (p₂, [p₁]) := by
    rw [selectSmallestRadiusFloe_def]; dsimp only
    have h21 : p₂.geom.radius ≤ p₁.geom.radius := by
      simp [p₂, p₁, sampleSmallFloe_def]; norm_num
    simp only [h21, ↓reduceIte]
    rw [selectSmallestRadiusFloe_def]
  have hd21 : d p₂ p₁ ≤ 1000 := by
    have h1 := periodicTorusDist_le_dist 50000 p₂.state.pos p₁.state.pos
    have hdist : dist p₂.state.pos p₁.state.pos = 1000 := by
      have hsq : dist p₂.state.pos p₁.state.pos ^ 2 = 1000 ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]
        simp [p₂, p₁, Fin.sum_univ_two, Real.dist_eq]; norm_num
      rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq (by norm_num)]
    exact h1.trans_eq hdist
  have hd23 : 2000 < d p₂ p₃ := by
    have hsym : d p₂ p₃ = d p₃ p₂ := periodicTorusDist_symm 50000 _ _
    have hpair := periodicTorusDist_50000_isolated_gt.2
    have hthr : 2000 < isolatedThreshold 1000 1510 := by
      rw [isolatedThreshold_def]
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      nlinarith
    have hp32 : isolatedThreshold 1000 1510 < d p₃ p₂ := by
      simpa [p₃, p₂, sampleSmallFloe_def, d] using hpair
    linarith
  have hnear2 : selectNearestFloe d p₂ p₃ [p₁] = (p₁, [p₃]) := by
    rw [selectNearestFloe_def]; dsimp only
    have hle : d p₂ p₁ ≤ d p₂ p₃ := by linarith
    simp only [hle, ↓reduceIte]
    rw [selectNearestFloe_def]
  have hthr21 : d p₂ p₁ ≤ isolatedThreshold p₂.geom.radius p₁.geom.radius := by
    have hthr : 1000 ≤ isolatedThreshold p₂.geom.radius p₁.geom.radius := by
      rw [isolatedThreshold_def]
      have hr2 : p₂.geom.radius = 1510 := by simp [p₂, sampleSmallFloe_def]
      have hr1 : p₁.geom.radius = 2500 := by simp [p₁]
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      nlinarith
    exact hd21.trans hthr
  have hres_eq :
      runSuperfloeAlg table2IceDensity d false 1 2 sampleIsolatedClusterFloes =
        ([p₀, mergeTwoFloes table2IceDensity p₂ p₁, p₃], []) := by
    rw [runSuperfloeAlg_def]; dsimp only
    rw [show (sampleIsolatedClusterFloes.mergeSort fun a b ↦
        decide (b.geom.radius ≤ a.geom.radius)) = [p₀, p₁, p₂, p₃] from hsorted]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.max_eq_left (show 1 ≤ 2 by omega)]
    rw [superfloeLoop_succ]
    simp only [List.length_cons, List.length_nil, show ¬ (3 ≤ 2) by omega, ↓reduceIte,
      superfloePoolStep_def, har, Bool.false_eq_true]
    rw [mergeNextNonIsolated_succ_cons]
    simp only [har, List.nil_append, not_le.mpr hisol, ↓reduceIte]
    rw [mergeNextNonIsolated_succ_cons]
    simp only [har2, List.singleton_append, hnear2, hthr21, ↓reduceIte]
    rw [superfloeLoop_succ]; simp
  refine ⟨hlen, ?_, ?_, hcons.1, hcons.2.1, hcons.2.2.1, hcons.2.2.2⟩
  · rw [hres_eq]
  · rw [hres_eq]; simp [p₃]

/-- Canonical `EuclideanGeometry.PeriodicTorus` deletion witness on `sampleIsolatedClusterFloes`:
all four floe centers lie in `[0, 50000)^2`, so `torusFloeDist 50000` agrees with
`periodicTorusDist 50000` on every pair and `runSuperfloeAlg` (`allowDelete = true`) driven by
`torusFloeDist 50000` deletes the isolated smallest floe, strictly lowers concentration, and
satisfies exact mass balance. -/
theorem sampleIsolatedClusterFloes_torusFloeDist_witness :
    (∀ a ∈ sampleIsolatedClusterFloes, ∀ b ∈ sampleIsolatedClusterFloes,
      torusFloeDist 50000 a b = periodicTorusDist 50000 a.state.pos b.state.pos) ∧
    let res := runSuperfloeAlg table2IceDensity (torusFloeDist 50000) true 1 2
      sampleIsolatedClusterFloes
    res.1.length = 3 ∧
    res.2.length = 1 ∧
    listConcentrationSq res.1 < listConcentrationSq sampleIsolatedClusterFloes ∧
    listFloeMass res.1 + listFloeMass res.2 = listFloeMass sampleIsolatedClusterFloes := by
  have hbox : ∀ a ∈ sampleIsolatedClusterFloes, ∀ j : Fin 2,
      0 ≤ a.state.pos j ∧ a.state.pos j < 50000 := by
    intro a ha j
    simp only [sampleIsolatedClusterFloes_def, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> fin_cases j <;> norm_num
  have hdist : ∀ a ∈ sampleIsolatedClusterFloes, ∀ b ∈ sampleIsolatedClusterFloes,
      torusFloeDist 50000 a b = periodicTorusDist 50000 a.state.pos b.state.pos := fun a ha b hb ↦
    torusFloeDist_eq_periodicTorusDist (by norm_num) (hbox a ha) (hbox b hb)
  have halg :
      runSuperfloeAlg table2IceDensity (torusFloeDist 50000) true 1 2 sampleIsolatedClusterFloes =
        runSuperfloeAlg table2IceDensity
          (fun a b ↦ periodicTorusDist 50000 a.state.pos b.state.pos) true 1 2
          sampleIsolatedClusterFloes :=
    runSuperfloeAlg_congr_one_step table2IceDensity true (L₀ := 1) (Ls := 2) (by omega)
      (by simp [sampleIsolatedClusterFloes_def]) hdist
  refine ⟨hdist, ?_⟩
  dsimp only
  rw [halg]
  exact sampleIsolatedClusterFloes_delete_witness

/-- Concrete 40-floe witness for Row 1 of Table 1 (`L₀ = 20`, `Ls = 20`, `L_r = 40`):
`runSuperfloeAlg` leaves all 40 floes unmerged with empty deleted list and preserves all four
physical conservation invariants. -/
theorem table1_row1_no_merge_witness :
    ∃ floes : List FloeParticle,
      floes.length = 40 ∧
      (∀ p ∈ floes, IsPhysicalFloe p.geom) ∧
      let res := runSuperfloeAlg table2IceDensity
        (fun a b ↦ periodicTorusDist 50000 a.state.pos b.state.pos) false 20 20 floes
      res.1.length = 40 ∧
      res.2 = [] ∧
      listFloeMass res.1 = listFloeMass floes ∧
      listConcentrationSq res.1 = listConcentrationSq floes ∧
      listLinearMomentum res.1 = listLinearMomentum floes ∧
      listSpinAngularMomentum res.1 = listSpinAngularMomentum floes := by
  let floes : List FloeParticle := List.ofFn fun i : Fin 40 ↦
    if i.1 < 20 then ⟨sampleLargeFloe, ⟨!₂[(i.1 : ℝ) * 1000, 0], 0, !₂[1 / 10, 0], 0⟩⟩
    else ⟨sampleSmallFloe, ⟨!₂[(i.1 : ℝ) * 1000, 5000], 0, !₂[0, 1 / 10], 0⟩⟩
  let d := fun a b : FloeParticle ↦ periodicTorusDist 50000 a.state.pos b.state.pos
  have hlen : floes.length = 40 := List.length_ofFn
  have hphys : ∀ p ∈ floes, IsPhysicalFloe p.geom := fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; split_ifs <;> infer_instance
  have hnm := runSuperfloeAlg_boundary_no_merge table2IceDensity d false (L₀ := 20) (Ls := 20)
    (by omega) floes (by omega)
  have hcons := runSuperfloeAlg_keep_conserves table2IceDensity_pos d 20 20 floes hphys
  exact ⟨floes, hlen, hphys, hlen ▸ hnm.1, hnm.2, hcons.1, hcons.2.1, hcons.2.2.1, hcons.2.2.2⟩

end Papers.arxiv_2105_13569
end
