module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2107_09481.Defs
public import Papers.arxiv_2107_09481.FPTApprox
public import Papers.arxiv_2107_09481.MetricCenters

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Probability Amplification and Non-Vacuity Witnesses

Formalizes independent-repetition probability amplification (`main.tex:740`) and provides
concrete, non-degenerate joint-hypothesis witnesses for both the general-metric and Euclidean
cases of Theorem `thm:fpt_approx`.

## Main definitions

* `pickBestOption`: selects the minimum-cost solution from a list of optional `(C, φ)` outputs.
* `amplifyBestFairSolution`: boosts success probability from $1/2$ to $1 - 2^{-r}$ via $r$
  independent repetitions (`main.tex:740`).

## Main results

* `amplifyBestFairSolution_spec`: high-probability amplification bound $1 - 2^{-r}$.
* `witness_fptApproxMetric_nonvacuous`: concrete non-degenerate general-metric FMLkC witness
  on $\mathbb{R}$ ($k = 2$, $\ell = 2$, $|P| = 4$, $|F| = 3$, $\mathrm{OPT} = 1 > 0$).
* `witness_fptApproxEuclidean_nonvacuous`: concrete non-degenerate Euclidean FMLkC witness in
  $\mathbb{R}^2$ ($d = 2$, $k = 2$, $\ell = 2$, $|P| = 4$, $\mathrm{OPT} = 1 > 0$).
-/

public section

namespace Papers.arxiv_2107_09481

open scoped ENNReal
open Cslib.Probability.PMF

section ProbabilityAmplification

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- Picks the minimum-cost solution from a list of optional `(C, φ)` outputs. -/
noncomputable def pickBestOption (P : Finset X) :
    List (Option (Finset X × (X → X))) → Option (Finset X × (X → X))
  | [] => none
  | none :: rest => pickBestOption P rest
  | some (C, φ) :: rest =>
    match pickBestOption P rest with
    | none => some (C, φ)
    | some (C', φ') =>
      if assignCost P C φ ≤ assignCost P C' φ' then some (C, φ) else some (C', φ')

/-- Runs `r` independent trials of a randomized FMLkC algorithm `alg` and selects the best
output (`main.tex:740`). -/
noncomputable def amplifyBestFairSolution (P : Finset X)
    (alg : PMF (Option (Finset X × (X → X)))) (r : ℕ) :
    PMF (Option (Finset X × (X → X))) :=
  (iid alg r).map fun trials ↦ pickBestOption P (List.ofFn trials)

private theorem pickBestOption_mem {P : Finset X} :
    ∀ {l : List (Option (Finset X × (X → X)))} {C φ},
      pickBestOption P l = some (C, φ) → some (C, φ) ∈ l
  | [], _, _, h => by simp [pickBestOption] at h
  | none :: rest, C, φ, h => List.mem_cons_of_mem none (pickBestOption_mem h)
  | some (C₁, φ₁) :: rest, C, φ, h => by
    unfold pickBestOption at h
    cases hrec : pickBestOption P rest with
    | none =>
      rw [hrec] at h
      have := Option.some.inj h
      cases Prod.mk.inj this |>.1
      cases Prod.mk.inj this |>.2
      exact List.mem_cons_self
    | some p =>
      rcases p with ⟨C₂, φ₂⟩
      rw [hrec] at h
      dsimp only at h
      split_ifs at h
      · have := Option.some.inj h
        cases Prod.mk.inj this |>.1
        cases Prod.mk.inj this |>.2
        exact List.mem_cons_self
      · have := Option.some.inj h
        cases Prod.mk.inj this |>.1
        cases Prod.mk.inj this |>.2
        exact List.mem_cons_of_mem _ (pickBestOption_mem hrec)

private theorem pickBestOption_spec {P : Finset X} {Feas : Finset X → (X → X) → Prop} :
    ∀ {l : List (Option (Finset X × (X → X)))},
      (∀ C φ, some (C, φ) ∈ l → Feas C φ) →
      ∀ {C₀ φ₀}, some (C₀, φ₀) ∈ l →
        ∃ C φ, pickBestOption P l = some (C, φ) ∧ Feas C φ ∧
          assignCost P C φ ≤ assignCost P C₀ φ₀
  | [], _, _, _, h => by cases h
  | none :: rest, hall, C₀, φ₀, hmem => by
    simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
    exact pickBestOption_spec (fun C φ h ↦ hall C φ (List.mem_cons_of_mem none h)) hmem
  | some (C₁, φ₁) :: rest, hall, C₀, φ₀, hmem => by
    have hF₁ : Feas C₁ φ₁ := hall C₁ φ₁ List.mem_cons_self
    unfold pickBestOption
    simp only [List.mem_cons] at hmem
    rcases hmem with hEq | hrest
    · have h1 := Option.some.inj hEq
      cases Prod.mk.inj h1 |>.1
      cases Prod.mk.inj h1 |>.2
      cases hrec : pickBestOption P rest with
      | none => exact ⟨C₁, φ₁, rfl, hF₁, le_rfl⟩
      | some p =>
        rcases p with ⟨C₂, φ₂⟩
        dsimp only
        split_ifs with hle
        · exact ⟨C₁, φ₁, rfl, hF₁, le_rfl⟩
        · exact ⟨C₂, φ₂, rfl,
            hall C₂ φ₂ (List.mem_cons_of_mem _ (pickBestOption_mem hrec)),
            le_of_lt (not_le.mp hle)⟩
    · obtain ⟨C₂, φ₂, hrec, hF₂, hcost₂⟩ :=
        pickBestOption_spec (fun C φ h ↦ hall C φ (List.mem_cons_of_mem _ h)) hrest
      rw [hrec]
      dsimp only
      split_ifs with hle
      · exact ⟨C₁, φ₁, rfl, hF₁, le_trans hle hcost₂⟩
      · exact ⟨C₂, φ₂, rfl, hF₂, hcost₂⟩

/-- **Probability amplification (`main.tex:740`)**: if `alg` outputs feasible solutions in its
support and succeeds (cost `≤ target`) with probability at least `1 / 2`, then `r` independent
repetitions succeed with probability at least `1 - (1 / 2) ^ r`. -/
theorem amplifyBestFairSolution_spec {P : Finset X} {Feas : Finset X → (X → X) → Prop}
    {alg : PMF (Option (Finset X × (X → X)))} {target : ℝ}
    (hsound : ∀ C φ, some (C, φ) ∈ alg.support → Feas C φ)
    (hhalf : (1 / 2 : ℝ) ≤ (alg.toOuterMeasure
      {res | ∃ C φ, res = some (C, φ) ∧ Feas C φ ∧ assignCost P C φ ≤ target}).toReal)
    (r : ℕ) :
    1 - (1 / 2 : ℝ) ^ r ≤
      ((amplifyBestFairSolution P alg r).toOuterMeasure
        {res | ∃ C φ, res = some (C, φ) ∧ Feas C φ ∧ assignCost P C φ ≤ target}).toReal := by
  set Good : Set (Option (Finset X × (X → X))) :=
    {res | ∃ C φ, res = some (C, φ) ∧ Feas C φ ∧ assignCost P C φ ≤ target}
  have hcompl_le : (alg.toOuterMeasure Goodᶜ).toReal ≤ 1 / 2 := by
    have hadd := toOuterMeasure_toReal_add_compl alg Good
    linarith
  have hiid_fail : ((iid alg r).toOuterMeasure {v : Fin r → _ | ∀ i, v i ∉ Good}).toReal ≤
      (1 / 2 : ℝ) ^ r := by
    rw [toOuterMeasure_iid_forall_not_mem, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hcompl_le r
  have hsub : ((fun trials ↦ pickBestOption P (List.ofFn trials)) ⁻¹' Goodᶜ) ∩
      (iid alg r).support ⊆ {v : Fin r → _ | ∀ i, v i ∉ Good} := by
    intro v ⟨hv_bad, hv_sup⟩ i hvi
    rcases hvi with ⟨C₀, φ₀, hEq₀, _, hcost₀⟩
    have hmem_all : ∀ C φ, some (C, φ) ∈ List.ofFn v → Feas C φ := by
      intro C φ hmem
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
      have hsup_j : ∀ {m : ℕ} (w : Fin m → Option (Finset X × (X → X))),
          w ∈ (iid alg m).support → ∀ t : Fin m, w t ∈ alg.support := by
        intro m
        induction m with
        | zero => intro _ _ t; exact Fin.elim0 t
        | succ m ih =>
          intro w hw t
          have hbind : iid alg (m + 1) = alg.bind fun a ↦ (iid alg m).map (Fin.cons a) := rfl
          rw [hbind, PMF.mem_support_bind_iff] at hw
          rcases hw with ⟨a, ha, hw'⟩
          rw [PMF.mem_support_map_iff] at hw'
          rcases hw' with ⟨w', hw', rfl⟩
          refine Fin.cases ?_ (fun t' ↦ ?_) t
          · simpa using ha
          · simpa using ih w' hw' t'
      exact hsound C φ (hj ▸ hsup_j v hv_sup j)
    have hmem₀ : some (C₀, φ₀) ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i, hEq₀⟩
    obtain ⟨C, φ, hbest, hFeas, hcost⟩ := pickBestOption_spec hmem_all hmem₀
    exact hv_bad ⟨C, φ, hbest, hFeas, le_trans hcost hcost₀⟩
  have hfail_amp : ((amplifyBestFairSolution P alg r).toOuterMeasure Goodᶜ).toReal ≤
      (1 / 2 : ℝ) ^ r := by
    unfold amplifyBestFairSolution
    rw [PMF.toOuterMeasure_map_apply]
    exact le_trans
      (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ hsub))
      hiid_fail
  have hadd := toOuterMeasure_toReal_add_compl (amplifyBestFairSolution P alg r) Good
  linarith

end ProbabilityAmplification

section NonVacuityWitnesses

/-- Concrete non-degenerate joint-hypothesis witness for the general metric case
(`fptApproxMetric_spec`): on `ℝ` with `k = 2`, `ℓ = 2`, `P = {0, 1, 10, 11}`, `F = {0, 5, 10}`,
balanced groups (`α = β = 1 / 2`), all theorem hypotheses hold jointly and
`0 < optFMLkCCost`. -/
theorem witness_fptApproxMetric_nonvacuous :
    let P : Finset ℝ := {0, 1, 10, 11}
    let F : Finset ℝ := {0, 5, 10}
    let group : ℝ → Fin 2 := fun x ↦ if x = 0 ∨ x = 10 then 0 else 1
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let β : Fin 2 → ℝ := fun _ ↦ 1 / 2
    P.Nonempty ∧
      (∃ C φ, IsFeasibleFMLkC P (F : Set ℝ) 2 group α β C φ) ∧
      0 < optFMLkCCost P (F : Set ℝ) 2 group α β := by
  intro P F group α β
  have hP : P.Nonempty := ⟨0, by simp [P]⟩
  let C₀ : Finset ℝ := {0, 10}
  let φ₀ : ℝ → ℝ := fun x ↦ if x = 0 ∨ x = 1 then 0 else 10
  have hfeas₀ : IsFeasibleFMLkC P (F : Set ℝ) 2 group α β C₀ φ₀ := by
    rw [isFeasibleFMLkC_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [C₀, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [F]
    · simp [C₀]
    · rw [isFairAssignment_iff]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [φ₀, C₀]
      · intro c hc g
        simp only [C₀, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · have hf : assignedPoints P φ₀ 0 = {0, 1} := by
            ext x
            simp only [mem_assignedPoints_iff, P, Finset.mem_insert, Finset.mem_singleton, φ₀]
            constructor
            · rintro ⟨(rfl | rfl | rfl | rfl), hx⟩ <;> simp_all
            · rintro (rfl | rfl) <;> simp
          have hcard : (assignedPoints P φ₀ 0).card = 2 := by rw [hf]; norm_num
          have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
          rcases hg with rfl | rfl
          · have hgf : assignedGroupPoints P group φ₀ 0 0 = {0} := by
              ext x
              simp only [mem_assignedGroupPoints_iff, P, Finset.mem_insert, Finset.mem_singleton,
                group, φ₀]
              constructor
              · rintro ⟨(rfl | rfl | rfl | rfl), h1, h2⟩ <;> simp_all
              · rintro rfl; simp
            rw [hcard, hgf]; norm_num [α, β]
          · have hgf : assignedGroupPoints P group φ₀ 1 0 = {1} := by
              ext x
              simp only [mem_assignedGroupPoints_iff, P, Finset.mem_insert, Finset.mem_singleton,
                group, φ₀]
              constructor
              · rintro ⟨(rfl | rfl | rfl | rfl), h1, h2⟩ <;> simp_all
              · rintro rfl; simp
            rw [hcard, hgf]; norm_num [α, β]
        · have hf : assignedPoints P φ₀ 10 = {10, 11} := by
            ext x
            simp only [mem_assignedPoints_iff, P, Finset.mem_insert, Finset.mem_singleton, φ₀]
            constructor
            · rintro ⟨(rfl | rfl | rfl | rfl), hx⟩ <;> simp_all
            · rintro (rfl | rfl) <;> simp
          have hcard : (assignedPoints P φ₀ 10).card = 2 := by rw [hf]; norm_num
          have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
          rcases hg with rfl | rfl
          · have hgf : assignedGroupPoints P group φ₀ 0 10 = {10} := by
              ext x
              simp only [mem_assignedGroupPoints_iff, P, Finset.mem_insert, Finset.mem_singleton,
                group, φ₀]
              constructor
              · rintro ⟨(rfl | rfl | rfl | rfl), h1, h2⟩ <;> simp_all
              · rintro rfl; simp
            rw [hcard, hgf]; norm_num [α, β]
          · have hgf : assignedGroupPoints P group φ₀ 1 10 = {11} := by
              ext x
              simp only [mem_assignedGroupPoints_iff, P, Finset.mem_insert, Finset.mem_singleton,
                group, φ₀]
              constructor
              · rintro ⟨(rfl | rfl | rfl | rfl), h1, h2⟩ <;> simp_all
              · rintro rfl; simp
            rw [hcard, hgf]; norm_num [α, β]
  refine ⟨hP, ⟨C₀, φ₀, hfeas₀⟩, ?_⟩
  have h1_le : (1 : ℝ) ≤ optFMLkCCost P (F : Set ℝ) 2 group α β := by
    refine le_optFMLkCCost ⟨C₀, φ₀, hfeas₀⟩ fun C φ hCφ ↦ ?_
    obtain ⟨_, _, hfair⟩ := isFeasibleFMLkC_iff.mp hCφ
    obtain ⟨hfair_map, hfair_bal⟩ := isFairAssignment_iff.mp hfair
    set c := φ 0
    have hcC : c ∈ C := hfair_map 0 (by simp [P])
    have h0_mem : (0 : ℝ) ∈ assignedPoints P φ c :=
      mem_assignedPoints_iff.mpr ⟨by simp [P], rfl⟩
    have hcard_pos : 0 < (assignedPoints P φ c).card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    have hg0 : 0 < (assignedGroupPoints P group φ 0 c).card := by
      have h := (hfair_bal c hcC 0).1
      have hpos : (0 : ℝ) < ((assignedGroupPoints P group φ 0 c).card : ℝ) := by
        dsimp only [β] at h
        have : (1 : ℝ) ≤ ((assignedPoints P φ c).card : ℝ) := by exact_mod_cast hcard_pos
        linarith
      exact_mod_cast hpos
    have hg1 : 0 < (assignedGroupPoints P group φ 1 c).card := by
      have h := (hfair_bal c hcC 1).1
      have hpos : (0 : ℝ) < ((assignedGroupPoints P group φ 1 c).card : ℝ) := by
        dsimp only [β] at h
        have : (1 : ℝ) ≤ ((assignedPoints P φ c).card : ℝ) := by exact_mod_cast hcard_pos
        linarith
      exact_mod_cast hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hg0
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hg1
    obtain ⟨hxP, hxg, hxφ⟩ := mem_assignedGroupPoints_iff.mp hx
    obtain ⟨hyP, hyg, hyφ⟩ := mem_assignedGroupPoints_iff.mp hy
    have hxy : x ≠ y := fun heq ↦ by rw [heq, hyg] at hxg; exact absurd hxg (by decide)
    have hdist_ge1 : (1 : ℝ) ≤ dist x y := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP hyP
      rcases hxP with rfl | rfl | rfl | rfl <;> rcases hyP with rfl | rfl | rfl | rfl <;>
        (try exact absurd rfl hxy) <;> simp [Real.dist_eq] <;> norm_num
    have htri : dist x y ≤ dist x c + dist y c := by
      have := dist_triangle x c y; rwa [dist_comm c y] at this
    have hload_ge : dist x c + dist y c ≤ assignLoad P φ c := by
      rw [assignLoad_eq_sum]
      have hsub : ({x, y} : Finset ℝ) ⊆ assignedPoints P φ c := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_assignedPoints_iff.mpr ⟨hxP, hxφ⟩
        · exact mem_assignedPoints_iff.mpr ⟨hyP, hyφ⟩
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z ↦ dist z c) hsub
        fun _ _ _ ↦ dist_nonneg
      rwa [Finset.sum_pair hxy] at hsum
    exact le_trans hdist_ge1
      (le_trans htri (le_trans hload_ge (assignLoad_le_assignCost P C φ hcC)))
  linarith

/-- Concrete non-degenerate joint-hypothesis witness for the Euclidean case
(`fptApproxEuclidean_spec`): in $\mathbb{R}^2$ (`d = 2`, `k = 2`, `ℓ = 2`) with 4 points
`(0,0), (1,0), (10,0), (11,0)` and balanced groups (`α = β = 1 / 2`), all theorem hypotheses hold
jointly and `0 < optFMLkCCost`. -/
theorem witness_fptApproxEuclidean_nonvacuous :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let p0 : EuclideanSpace ℝ (Fin 2) := 0
    let p1 : EuclideanSpace ℝ (Fin 2) := e0
    let p2 : EuclideanSpace ℝ (Fin 2) := (10 : ℝ) • e0
    let p3 : EuclideanSpace ℝ (Fin 2) := (11 : ℝ) • e0
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p0, p1, p2, p3}
    let group : EuclideanSpace ℝ (Fin 2) → Fin 2 := fun x ↦ if x = p0 ∨ x = p2 then 0 else 1
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let β : Fin 2 → ℝ := fun _ ↦ 1 / 2
    P.Nonempty ∧
      (∃ C φ, IsFeasibleFMLkC P Set.univ 2 group α β C φ) ∧
      0 < optFMLkCCost P Set.univ 2 group α β := by
  intro e0 p0 p1 p2 p3 P group α β
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hdist_smul : ∀ a b : ℝ, dist (a • e0) (b • e0) = |a - b| := by
    intro a b
    rw [dist_eq_norm, ← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
  have hp01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg (‖·‖) h; simp [p0, p1, he0_norm] at this
  have hp02 : p0 ≠ p2 := fun h ↦ by
    have := congrArg (‖·‖) h; simp [p0, p2, norm_smul, he0_norm] at this
  have hp03 : p0 ≠ p3 := fun h ↦ by
    have := congrArg (‖·‖) h; simp [p0, p3, norm_smul, he0_norm] at this
  have hp12 : p1 ≠ p2 := fun h ↦ by
    have h1 : dist ((1 : ℝ) • e0) ((10 : ℝ) • e0) = 0 := by
      simpa [p1, p2, one_smul] using congrArg (dist p1) h.symm
    rw [hdist_smul] at h1; norm_num at h1
  have hp13 : p1 ≠ p3 := fun h ↦ by
    have h1 : dist ((1 : ℝ) • e0) ((11 : ℝ) • e0) = 0 := by
      simpa [p1, p3, one_smul] using congrArg (dist p1) h.symm
    rw [hdist_smul] at h1; norm_num at h1
  have hp23 : p2 ≠ p3 := fun h ↦ by
    have h1 : dist ((10 : ℝ) • e0) ((11 : ℝ) • e0) = 0 := by
      simpa [p2, p3] using congrArg (dist p2) h.symm
    rw [hdist_smul] at h1; norm_num at h1
  have hP : P.Nonempty := ⟨p0, by simp [P]⟩
  let C₀ : Finset (EuclideanSpace ℝ (Fin 2)) := {p0, p2}
  let φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if x = p0 ∨ x = p1 then p0 else p2
  have hfeas₀ : IsFeasibleFMLkC P Set.univ 2 group α β C₀ φ₀ := by
    rw [isFeasibleFMLkC_iff]
    refine ⟨fun _ _ ↦ trivial, by rw [Finset.card_pair hp02], ?_⟩
    rw [isFairAssignment_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [φ₀, C₀, hp02.symm, hp12.symm, hp03.symm, hp13.symm]
    · intro c hc g
      simp only [C₀, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · have hf : assignedPoints P φ₀ p0 = {p0, p1} := by
          ext x
          simp only [mem_assignedPoints_iff, P, Finset.mem_insert, Finset.mem_singleton, φ₀]
          constructor
          · rintro ⟨(rfl | rfl | rfl | rfl), hx⟩ <;>
              simp_all [hp02.symm, hp12.symm, hp03.symm, hp13.symm]
          · rintro (rfl | rfl) <;> simp
        have hcard : (assignedPoints P φ₀ p0).card = 2 := by
          rw [hf, Finset.card_pair hp01]
        have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
        rcases hg with rfl | rfl
        · have hgf : assignedGroupPoints P group φ₀ 0 p0 = {p0} := by
            ext x
            simp only [mem_assignedGroupPoints_iff, P, Finset.mem_insert, Finset.mem_singleton,
              group, φ₀]
            constructor
            · rintro ⟨(rfl | rfl | rfl | rfl), h1, h2⟩ <;>
                simp_all [hp01.symm, hp02.symm, hp12.symm]
            · rintro rfl; simp
          rw [hcard, hgf]; norm_num [α, β]
        · have hgf : assignedGroupPoints P group φ₀ 1 p0 = {p1} := by
            ext x
            simp only [mem_assignedGroupPoints_iff, P, Finset.mem_insert, Finset.mem_singleton,
              group, φ₀]
            constructor
            · rintro ⟨(rfl | rfl | rfl | rfl), h1, h2⟩ <;>
                simp_all [hp01.symm, hp02.symm]
            · rintro rfl; simp [hp01.symm, hp12]
          rw [hcard, hgf]; norm_num [α, β]
      · have hf : assignedPoints P φ₀ p2 = {p2, p3} := by
          ext x
          simp only [mem_assignedPoints_iff, P, Finset.mem_insert, Finset.mem_singleton, φ₀]
          constructor
          · rintro ⟨(rfl | rfl | rfl | rfl), hx⟩ <;>
              simp_all [hp02.symm, hp12.symm]
          · rintro (rfl | rfl) <;> simp [hp02.symm, hp12.symm, hp03.symm, hp13.symm]
        have hcard : (assignedPoints P φ₀ p2).card = 2 := by
          rw [hf, Finset.card_pair hp23]
        have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
        rcases hg with rfl | rfl
        · have hgf : assignedGroupPoints P group φ₀ 0 p2 = {p2} := by
            ext x
            simp only [mem_assignedGroupPoints_iff, P, Finset.mem_insert, Finset.mem_singleton,
              group, φ₀]
            constructor
            · rintro ⟨(rfl | rfl | rfl | rfl), h1, h2⟩ <;>
                simp_all [hp02.symm, hp12.symm, hp23.symm]
            · rintro rfl; simp [hp02.symm, hp12.symm]
          rw [hcard, hgf]; norm_num [α, β]
        · have hgf : assignedGroupPoints P group φ₀ 1 p2 = {p3} := by
            ext x
            simp only [mem_assignedGroupPoints_iff, P, Finset.mem_insert, Finset.mem_singleton,
              group, φ₀]
            constructor
            · rintro ⟨(rfl | rfl | rfl | rfl), h1, h2⟩ <;>
                simp_all [hp03.symm, hp13.symm, hp23.symm]
            · rintro rfl; simp [hp03.symm, hp13.symm, hp23.symm]
          rw [hcard, hgf]; norm_num [α, β]
  refine ⟨hP, ⟨C₀, φ₀, hfeas₀⟩, ?_⟩
  have h1_le : (1 : ℝ) ≤ optFMLkCCost P Set.univ 2 group α β := by
    refine le_optFMLkCCost ⟨C₀, φ₀, hfeas₀⟩ fun C φ hCφ ↦ ?_
    obtain ⟨_, _, hfair⟩ := isFeasibleFMLkC_iff.mp hCφ
    obtain ⟨hfair_map, hfair_bal⟩ := isFairAssignment_iff.mp hfair
    set c := φ p0
    have hcC : c ∈ C := hfair_map p0 (by simp [P])
    have h0_mem : p0 ∈ assignedPoints P φ c := mem_assignedPoints_iff.mpr ⟨by simp [P], rfl⟩
    have hcard_pos : 0 < (assignedPoints P φ c).card := Finset.card_pos.mpr ⟨p0, h0_mem⟩
    have hg0 : 0 < (assignedGroupPoints P group φ 0 c).card := by
      have h := (hfair_bal c hcC 0).1
      have hpos : (0 : ℝ) < ((assignedGroupPoints P group φ 0 c).card : ℝ) := by
        dsimp only [β] at h
        have : (1 : ℝ) ≤ ((assignedPoints P φ c).card : ℝ) := by exact_mod_cast hcard_pos
        linarith
      exact_mod_cast hpos
    have hg1 : 0 < (assignedGroupPoints P group φ 1 c).card := by
      have h := (hfair_bal c hcC 1).1
      have hpos : (0 : ℝ) < ((assignedGroupPoints P group φ 1 c).card : ℝ) := by
        dsimp only [β] at h
        have : (1 : ℝ) ≤ ((assignedPoints P φ c).card : ℝ) := by exact_mod_cast hcard_pos
        linarith
      exact_mod_cast hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hg0
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hg1
    obtain ⟨hxP, hxg, hxφ⟩ := mem_assignedGroupPoints_iff.mp hx
    obtain ⟨hyP, hyg, hyφ⟩ := mem_assignedGroupPoints_iff.mp hy
    have hxy : x ≠ y := fun heq ↦ by rw [heq, hyg] at hxg; exact absurd hxg (by decide)
    have hdist_ge1 : (1 : ℝ) ≤ dist x y := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP hyP
      have hp0_eq : p0 = (0 : ℝ) • e0 := by simp [p0]
      have hp1_eq : p1 = (1 : ℝ) • e0 := by simp [p1]
      rcases hxP with rfl | rfl | rfl | rfl <;> rcases hyP with rfl | rfl | rfl | rfl <;>
        (try exact absurd rfl hxy) <;>
        simp only [hp0_eq, hp1_eq, p2, p3, hdist_smul] <;> norm_num
    have htri : dist x y ≤ dist x c + dist y c := by
      have := dist_triangle x c y; rwa [dist_comm c y] at this
    have hload_ge : dist x c + dist y c ≤ assignLoad P φ c := by
      rw [assignLoad_eq_sum]
      have hsub : ({x, y} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ assignedPoints P φ c := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_assignedPoints_iff.mpr ⟨hxP, hxφ⟩
        · exact mem_assignedPoints_iff.mpr ⟨hyP, hyφ⟩
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z ↦ dist z c) hsub
        fun _ _ _ ↦ dist_nonneg
      rwa [Finset.sum_pair hxy] at hsum
    exact le_trans hdist_ge1
      (le_trans htri (le_trans hload_ge (assignLoad_le_assignCost P C φ hcC)))
  linarith

end NonVacuityWitnesses

end Papers.arxiv_2107_09481
