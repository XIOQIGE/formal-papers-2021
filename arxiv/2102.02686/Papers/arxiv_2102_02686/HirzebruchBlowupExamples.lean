module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.ToricWallEquations
public import Papers.arxiv_2102_02686.VSITAdjunctionAndTopology
public import Papers.arxiv_2102_02686.SimplicialPicard

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Setup & Projections: Blow-up of the Hirzebruch Surface `F₁` at a Point

This module formalizes under standard Lean axioms Sections 7.1.1–7.1.2 (`Bl₁(F₁)`, lines 2138–2293)
of Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`), directly on
the canonical `Fan`, `PicardReal`, `OneParamEuclidean`, `toricStateSubspace`, and `orthProj` APIs.
Sections 7.1.3–7.1.7 (piecewise `λ^D_S`, type-one walls, `W_{0,03} = Z_{01,02}`, `Z_{3,24}`,
`Z_{1,4}`, Claim 7.1, and the primitive-relation counterexample) are formalized in
`HirzebruchBlowupWalls.lean`.

## Main declarations

- **§7.1.1 Fan & ample cone**: `bl1F1CyclicRays`, `bl1F1Fan`, `isRegular_bl1F1Fan`,
  `bl1F1RayEquiv`, `bl1F1Ray`, `bl1F1_isPrimitiveCollection_iff`,
  `bl1F1_mem_unstableStateFinset_iff`, `isProjectiveToricFan_bl1F1Fan`, `bl1F1Divisor`,
  `bl1F1_finrank_picardReal`, `bl1F1_mem_ampleCone_iff`.
- **§7.1.2 Potential 1-PS projections**: `bl1F1_neg_orthProj_eq_projVec`, the 14 nonzero
  projection formulas (`bl1F1_neg_orthProj_empty`, ..., `bl1F1_neg_orthProj_02`), equality of
  `W_{03} = W_{04} = W_{34} = W_{034}` (`bl1F1_toricStateSubspace_034_eq`), and the 4 zero
  subspaces (`bl1F1_toricStateSubspace_eq_bot`).

## Source correspondence

`main.tex` §7.1.1–§7.1.2 (lines 2138–2293): `\label{Blow-up of the
Hirzebruch surface at a point}`, `\label{The potential one parameter subgroups}`.

## Formalization notes

1. **`-Proj_{W_{23}} χ_D^*` (`main.tex` line 2264)**: prints `1/3*a` in the second coordinate;
   the orthogonal projection coefficient is `1/3*a₄` (a printed omission of the subscript `4`).
2. **Defining linear form of `Z_{01,02}` (`main.tex` line 2384)**: prints `-a₂ + 2a₃ - a₄ = 0`
   after canceling `a₂/3` from `-1/3*a₂^2 + 2/3*a₂*a₃ - 2/3*a₂*a₄ = 0` (line 2383); the true
   factor is `-a₂ + 2a₃ - 2a₄ = 0` (matching `W_{0,03}`).
3. **Subspace sum for `Z_{1,4}` (`main.tex` line 2407)**: prints `W₁ + W₂ = Γ(G)_ℝ` instead of
   `W₁ + W₄ = Γ(G)_ℝ`.
-/

public section

open Set TauCeti TauCeti.Toric
open scoped Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Setup: 5-Ray Fan, Primitive Collections, Unstable States, and Ample Cone (§7.1.1) -/

section FanSetup

/-- Counterclockwise primitive ray generators of `Bl₁(F₁)`:
`(1,0), (0,1), (-1,2), (-1,1), (0,-1)`. -/
@[expose] def bl1F1CyclicRays : Fin 5 → (Fin 2 → ℤ) :=
  ![![1, 0], ![0, 1], ![-1, 2], ![-1, 1], ![0, -1]]

@[simp, grind =] theorem bl1F1CyclicRays_zero : bl1F1CyclicRays 0 = ![1, 0] := rfl
@[simp, grind =] theorem bl1F1CyclicRays_one : bl1F1CyclicRays 1 = ![0, 1] := rfl
@[simp, grind =] theorem bl1F1CyclicRays_two : bl1F1CyclicRays 2 = ![-1, 2] := rfl
@[simp, grind =] theorem bl1F1CyclicRays_three : bl1F1CyclicRays 3 = ![-1, 1] := rfl
@[simp, grind =] theorem bl1F1CyclicRays_four : bl1F1CyclicRays 4 = ![0, -1] := rfl

private lemma cyc5 (k : Fin 5) : cyclicNext k = ![1, 2, 3, 4, 0] k := by
  fin_cases k <;> apply Fin.ext <;> simp [cyclicNext_val]

private lemma isPrim1 {v : Fin 2 → ℤ} (k : Fin 2) (hk : v k = 1) : IsPrimitive v :=
  isPrimitive_def.2 ⟨LinearMap.proj k, hk⟩

private lemma isPrimNeg1 {v : Fin 2 → ℤ} (k : Fin 2) (hk : v k = -1) : IsPrimitive v :=
  isPrimitive_def.2 ⟨-LinearMap.proj k, by simp [hk]⟩

private lemma mem_cone_pos {u v : Fin 2 → ℤ} {x : Fin 2 → ℝ} (hdet : 0 < finTwoDet u v)
    (h1 : 0 ≤ (u 0 : ℝ) * x 1 - (u 1 : ℝ) * x 0)
    (h2 : 0 ≤ x 0 * (v 1 : ℝ) - x 1 * (v 0 : ℝ)) :
    x ∈ planarTwoRayCone (intCastVec u) (intCastVec v) :=
  (mem_planarTwoRayCone_iff_det (by rw [finTwoDet_intCastVec]; exact_mod_cast hdet)).2 ⟨h1, h2⟩

private lemma maxCone_disj {i j : Fin 5} (w : Fin 2 → ℤ)
    (h1 : finTwoDet w (bl1F1CyclicRays i) < 0)
    (h2 : finTwoDet w (bl1F1CyclicRays (cyclicNext i)) < 0)
    (h3 : 0 ≤ finTwoDet w (bl1F1CyclicRays j))
    (h4 : 0 ≤ finTwoDet w (bl1F1CyclicRays (cyclicNext j))) :
    planarCyclicMaxCone bl1F1CyclicRays i ⊓ planarCyclicMaxCone bl1F1CyclicRays j = ⊥ :=
  planarTwoRayCone_inf_eq_bot_of_separating w h1.le h2.le h3 h4 (Or.inl ⟨h1, h2⟩)

/-- `bl1F1CyclicRays` is a complete cyclic planar fan ray system. -/
theorem isCyclicPlanarFanRays_bl1F1 : IsCyclicPlanarFanRays bl1F1CyclicRays := by
  refine isCyclicPlanarFanRays_of_nonadjacent_disjoint (by decide) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [isPrim1 0 rfl, isPrim1 1 rfl, isPrimNeg1 0 rfl, isPrimNeg1 0 rfl, isPrimNeg1 1 rfl]
  · intro i; fin_cases i <;> decide
  · intro x
    by_cases hx0 : 0 ≤ x 0
    · by_cases hx1 : 0 ≤ x 1
      · exact ⟨0, mem_cone_pos (u := ![1, 0]) (v := ![0, 1]) (by decide)
          (by norm_num; linarith) (by norm_num; linarith)⟩
      · exact ⟨4, mem_cone_pos (u := ![0, -1]) (v := ![1, 0]) (by decide)
          (by norm_num; linarith) (by norm_num; linarith)⟩
    · by_cases h1 : 0 ≤ 2 * x 0 + x 1
      · exact ⟨1, mem_cone_pos (u := ![0, 1]) (v := ![-1, 2]) (by decide)
          (by norm_num; linarith) (by norm_num; linarith)⟩
      · by_cases h2 : 0 ≤ x 0 + x 1
        · exact ⟨2, mem_cone_pos (u := ![-1, 2]) (v := ![-1, 1]) (by decide)
            (by norm_num; linarith) (by norm_num; linarith)⟩
        · exact ⟨3, mem_cone_pos (u := ![-1, 1]) (v := ![0, -1]) (by decide)
            (by norm_num; linarith) (by norm_num; linarith)⟩
  · intro i j hji hjn hin; fin_cases i <;> fin_cases j <;> first
      | exact (hji rfl).elim | exact (hjn rfl).elim | exact (hin rfl).elim
      | exact maxCone_disj ![-1, 2] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![-1, 1] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![-1, 0] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![0, -1] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![1, -2] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![1, 1] (by decide) (by decide) (by decide) (by decide)

/-- The smooth complete fan `Σ` of `Bl₁(F₁)` (`main.tex` §7.1.1). -/
@[expose] noncomputable def bl1F1Fan : Fan (intCastVec (d := 2)) :=
  planarCyclicFan isCyclicPlanarFanRays_bl1F1

/-- `bl1F1Fan` is complete. -/
theorem isComplete_bl1F1Fan : bl1F1Fan.IsComplete :=
  isComplete_planarCyclicFan isCyclicPlanarFanRays_bl1F1

/-- `bl1F1Fan` is simplicial. -/
theorem isSimplicial_bl1F1Fan : bl1F1Fan.IsSimplicial :=
  isSimplicial_planarCyclicFan isCyclicPlanarFanRays_bl1F1

/-- `bl1F1Fan` is regular (smooth). -/
theorem isRegular_bl1F1Fan : bl1F1Fan.IsRegular :=
  (isRegular_planarCyclicFan_iff isCyclicPlanarFanRays_bl1F1).2 fun i ↦ by fin_cases i <;> decide

private noncomputable abbrev bl1F1CycEquiv : Fin 5 ≃ bl1F1Fan.Ray :=
  planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1F1

private lemma bl1F1Fan_rayGenerator_cyc (k : Fin 5) :
    bl1F1Fan.rayGenerator (bl1F1CycEquiv k) = bl1F1CyclicRays k :=
  rayGenerator_planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1F1 k

private lemma bl1F1CycEquiv_toCone (k : Fin 5) :
    (bl1F1CycEquiv k).toCone.1 = PointedCone.hull ℝ {intCastVec (bl1F1CyclicRays k)} :=
  toCone_planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1F1 k

/-- Bijection `Fin 5 ≃ bl1F1Fan.Ray` matching the paper's ray numbering `ρ₀, ρ₁, ρ₂, ρ₃, ρ₄`. -/
@[expose] noncomputable def bl1F1RayEquiv : Fin 5 ≃ bl1F1Fan.Ray :=
  (Equiv.swap (2 : Fin 5) 4).trans (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1F1)

/-- The `k`-th ray `ρ_k` of `bl1F1Fan` (`0 ↦ (1,0)`, `1 ↦ (0,1)`, `2 ↦ (0,-1)`, `3 ↦ (-1,1)`,
`4 ↦ (-1,2)`). -/
@[expose] noncomputable def bl1F1Ray (k : Fin 5) : bl1F1Fan.Ray := bl1F1RayEquiv k

theorem bl1F1Ray_injective : Function.Injective bl1F1Ray := bl1F1RayEquiv.injective

/-- Paper ray generators indexed by `Fin 5`. -/
@[expose] def bl1F1Rays : Fin 5 → (Fin 2 → ℤ) :=
  ![![1, 0], ![0, 1], ![0, -1], ![-1, 1], ![-1, 2]]

private lemma bl1F1Ray_eq (k : Fin 5) :
    bl1F1Ray k = bl1F1CycEquiv (Equiv.swap (2 : Fin 5) 4 k) := rfl

@[simp, grind =] theorem bl1F1Fan_rayGenerator (k : Fin 5) :
    bl1F1Fan.rayGenerator (bl1F1Ray k) = bl1F1Rays k := by
  rw [bl1F1Ray_eq, bl1F1Fan_rayGenerator_cyc]
  fin_cases k <;> simp [bl1F1CyclicRays, bl1F1Rays, Equiv.swap_apply_def]

theorem bl1F1_sum_ray {M : Type*} [AddCommMonoid M] (f : bl1F1Fan.Ray → M) :
    ∑ ρ : bl1F1Fan.Ray, f ρ = ∑ k : Fin 5, f (bl1F1Ray k) :=
  (Fintype.sum_equiv bl1F1RayEquiv _ _ fun _ ↦ rfl).symm

/-- Maximal cones `σ_k = cone(c_k, c_{k+1})` in cyclic order. -/
@[expose] noncomputable def bl1F1MaxCone (k : Fin 5) : PointedCone ℝ (Fin 2 → ℝ) :=
  planarCyclicMaxCone bl1F1CyclicRays k

private theorem bl1F1MaxCone_eq_of_le {k j : Fin 5}
    (hle : bl1F1MaxCone k ≤ bl1F1MaxCone j) : k = j := by
  by_contra hkj
  have h1 : intCastVec (bl1F1CyclicRays k) ∈ bl1F1MaxCone j :=
    hle (by rw [bl1F1MaxCone, planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
  have h2 : intCastVec (bl1F1CyclicRays (cyclicNext k)) ∈ bl1F1MaxCone j :=
    hle (by rw [bl1F1MaxCone, planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
  have hk_eq : k = cyclicNext j := by
    by_contra hkn; exact isCyclicPlanarFanRays_bl1F1.notMem_cone_of_ne hkj hkn h1
  have hne1 : cyclicNext (cyclicNext j) ≠ j := by fin_cases j <;> simp [cyc5]
  exact isCyclicPlanarFanRays_bl1F1.notMem_cone_of_ne (hk_eq ▸ hne1)
    (hk_eq ▸ cyclicNext_ne_self (by decide) k) h2

private theorem bl1F1_maximal_cones_iff {σ : PointedCone ℝ (Fin 2 → ℝ)} :
    Maximal (· ∈ bl1F1Fan.cones) σ ↔ ∃ k : Fin 5, σ = bl1F1MaxCone k := by
  refine ⟨fun hσ ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸
    ⟨planarCyclicMaxCone_mem_planarCyclicFan isCyclicPlanarFanRays_bl1F1 k, fun τ hτ hle ↦ ?_⟩⟩
  · rcases (mem_planarCyclicFan_cones_iff_cases isCyclicPlanarFanRays_bl1F1).mp hσ.prop with
      rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h0 := hσ.eq_of_ge (planarCyclicMaxCone_mem_planarCyclicFan isCyclicPlanarFanRays_bl1F1 0)
        bot_le
      have hm : intCastVec (bl1F1CyclicRays 0) ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)) := by
        rw [← h0, planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp)
      exact ((isCyclicPlanarFanRays_bl1F1.isPrimitive 0).ne_zero
        ((isIntegralLattice_intCastVec 2).injective (by simp at hm))).elim
    · exact ⟨k, (hσ.eq_of_ge
        (planarCyclicMaxCone_mem_planarCyclicFan isCyclicPlanarFanRays_bl1F1 k)
        (by rw [planarCyclicMaxCone_def]; exact Submodule.span_mono (by simp))).symm⟩
    · exact ⟨k, rfl⟩
  · rcases (mem_planarCyclicFan_cones_iff_cases isCyclicPlanarFanRays_bl1F1).mp hτ with
      rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hm : intCastVec (bl1F1CyclicRays k) ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)) :=
        hle (by rw [bl1F1MaxCone, planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
      exact ((isCyclicPlanarFanRays_bl1F1.isPrimitive k).ne_zero
        ((isIntegralLattice_intCastVec 2).injective (by simpa using hm))).elim
    · exfalso
      obtain ⟨a, ha⟩ := (Submodule.mem_span_singleton (R := Nonneg ℝ)).mp <| hle <|
        (by rw [bl1F1MaxCone, planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp) :
          intCastVec (bl1F1CyclicRays k) ∈ bl1F1MaxCone k)
      obtain ⟨b, hb⟩ := (Submodule.mem_span_singleton (R := Nonneg ℝ)).mp <| hle <|
        (by rw [bl1F1MaxCone, planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp) :
          intCastVec (bl1F1CyclicRays (cyclicNext k)) ∈ bl1F1MaxCone k)
      have hdet0 : finTwoDet (intCastVec (bl1F1CyclicRays k))
          (intCastVec (bl1F1CyclicRays (cyclicNext k))) = 0 := by
        rw [← ha, ← hb, finTwoDet_apply]; simp only [HSMul.hSMul, SMul.smul]; ring
      have hpos : (0 : ℝ) < ((finTwoDet (bl1F1CyclicRays k)
          (bl1F1CyclicRays (cyclicNext k)) : ℤ) : ℝ) := by
        exact_mod_cast isCyclicPlanarFanRays_bl1F1.det_pos k
      rw [← finTwoDet_intCastVec] at hpos; linarith
    · change bl1F1MaxCone k ≤ bl1F1MaxCone j at hle
      have hkj := bl1F1MaxCone_eq_of_le hle
      subst hkj; exact le_rfl

private theorem bl1F1_cyclicRay_le_maxCone_iff (j k : Fin 5) :
    (bl1F1CycEquiv j).toCone.1 ≤ bl1F1MaxCone k ↔ j = k ∨ j = cyclicNext k := by
  refine ⟨fun hle ↦ ?_, fun hjk ↦ ?_⟩
  · by_contra hne; push Not at hne
    exact isCyclicPlanarFanRays_bl1F1.notMem_cone_of_ne hne.1 hne.2 <| hle <| by
      rw [bl1F1CycEquiv_toCone]; exact PointedCone.subset_hull (Set.mem_singleton _)
  · rcases hjk with rfl | rfl <;>
      · rw [bl1F1CycEquiv_toCone, bl1F1MaxCone, planarCyclicMaxCone_def]
        exact Submodule.span_mono (by simp)

private theorem bl1F1_ray_le_maxCone_iff (j k : Fin 5) :
    (bl1F1Ray j).toCone.1 ≤ bl1F1MaxCone k ↔
      Equiv.swap (2 : Fin 5) 4 j = k ∨ Equiv.swap (2 : Fin 5) 4 j = cyclicNext k :=
  bl1F1_cyclicRay_le_maxCone_iff (Equiv.swap (2 : Fin 5) 4 j) k

/-- The 5 primitive collections of `bl1F1Fan` as subsets of `Fin 5`:
`{0,3}, {0,4}, {1,2}, {1,3}, {2,4}`. -/
def bl1F1PrimList5 : Finset (Finset (Fin 5)) :=
  {{0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 4}}

private def bl1F1PrimCyc5 : Finset (Finset (Fin 5)) :=
  {{0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}}

private lemma exists_edge_fin5_iff (S : Finset (Fin 5)) :
    (∃ m : Fin 5, S ⊆ {m, cyclicNext m}) ↔
      ¬ ((0 : Fin 5) ∈ S ∧ 2 ∈ S) ∧ ¬ ((0 : Fin 5) ∈ S ∧ 3 ∈ S) ∧
        ¬ ((1 : Fin 5) ∈ S ∧ 3 ∈ S) ∧ ¬ ((1 : Fin 5) ∈ S ∧ 4 ∈ S) ∧
        ¬ ((2 : Fin 5) ∈ S ∧ 4 ∈ S) := by
  constructor
  · rintro ⟨m, hm⟩
    have h (a b : Fin 5) (hn : a ∉ ({m, cyclicNext m} : Finset (Fin 5)) ∨
        b ∉ ({m, cyclicNext m} : Finset (Fin 5))) : ¬ (a ∈ S ∧ b ∈ S) :=
      fun ⟨ha, hb⟩ ↦ hn.elim (· (hm ha)) (· (hm hb))
    fin_cases m <;> refine ⟨h _ _ (by decide), h _ _ (by decide), h _ _ (by decide),
      h _ _ (by decide), h _ _ (by decide)⟩
  · rintro ⟨h02, h03, h13, h14, h24⟩
    by_cases h0 : (0 : Fin 5) ∈ S
    · by_cases h4 : (4 : Fin 5) ∈ S
      · refine ⟨4, fun k hk ↦ ?_⟩; fin_cases k <;> simp_all [cyc5]
      · refine ⟨0, fun k hk ↦ ?_⟩; fin_cases k <;> simp_all [cyc5]
    · by_cases h1 : (1 : Fin 5) ∈ S
      · refine ⟨1, fun k hk ↦ ?_⟩; fin_cases k <;> simp_all [cyc5]
      · by_cases h2 : (2 : Fin 5) ∈ S
        · refine ⟨2, fun k hk ↦ ?_⟩; fin_cases k <;> simp_all [cyc5]
        · refine ⟨3, fun k hk ↦ ?_⟩; fin_cases k <;> simp_all [cyc5]

private lemma exists_cone_bl1F1_cyc_iff (S : Finset (Fin 5)) :
    (∃ τ ∈ bl1F1Fan.cones, ∀ k ∈ S, (bl1F1CycEquiv k).toCone.1 ≤ τ) ↔
      ∃ m : Fin 5, S ⊆ {m, cyclicNext m} := by
  refine ⟨fun ⟨τ, hτ, hall⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (mem_planarCyclicFan_cones isCyclicPlanarFanRays_bl1F1).mp hτ
    exact ⟨m, fun k hk ↦ by
      simpa using (bl1F1_cyclicRay_le_maxCone_iff k m).mp ((hall k hk).trans hm.le)⟩
  · refine ⟨bl1F1MaxCone m,
      planarCyclicMaxCone_mem_planarCyclicFan isCyclicPlanarFanRays_bl1F1 m, fun k hk ↦ ?_⟩
    exact (bl1F1_cyclicRay_le_maxCone_iff k m).mpr (by simpa using hm hk)

private theorem bl1F1_isPrimitiveCollection_cyc_iff (S : Finset (Fin 5)) :
    bl1F1Fan.IsPrimitiveCollection (S.image bl1F1CycEquiv) ↔ S ∈ bl1F1PrimCyc5 := by
  rw [bl1F1Fan.isPrimitiveCollection_def]
  have h1 : (¬ ∃ τ ∈ bl1F1Fan.cones, ∀ ρ ∈ S.image bl1F1CycEquiv, ρ.toCone.1 ≤ τ) ↔
      ¬ ∃ m : Fin 5, S ⊆ {m, cyclicNext m} := by
    refine not_congr ?_; rw [← exists_cone_bl1F1_cyc_iff]
    exact exists_congr fun τ ↦ and_congr_right fun _ ↦
      ⟨fun h k hk ↦ h _ (Finset.mem_image_of_mem _ hk),
        fun h ρ hρ ↦ by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ; exact h k hk⟩
  have h2 : (∀ Q ⊂ S.image bl1F1CycEquiv, ∃ τ ∈ bl1F1Fan.cones, ∀ ρ ∈ Q, ρ.toCone.1 ≤ τ) ↔
      ∀ T ⊂ S, ∃ m : Fin 5, T ⊆ {m, cyclicNext m} := by
    refine ⟨fun H T hT ↦ (exists_cone_bl1F1_cyc_iff T).mp ?_, fun H Q hQ ↦ ?_⟩
    · obtain ⟨τ, hτ, hsub⟩ := H _ ((Finset.image_ssubset_image bl1F1CycEquiv.injective).mpr hT)
      exact ⟨τ, hτ, fun k hk ↦ hsub _ (Finset.mem_image_of_mem _ hk)⟩
    · let T : Finset (Fin 5) := S.filter fun k ↦ bl1F1CycEquiv k ∈ Q
      have hTS : T ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ hQ.ne ?_⟩
        refine Finset.Subset.antisymm hQ.subset fun ρ hρ ↦ ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
        have hmem : k ∈ T := heq ▸ hk
        exact (Finset.mem_filter.mp hmem).2
      obtain ⟨τ, hτ, hsub⟩ := (exists_cone_bl1F1_cyc_iff T).mpr (H T hTS)
      refine ⟨τ, hτ, fun ρ hρQ ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hQ.subset hρQ)
      exact hsub k (Finset.mem_filter.mpr ⟨hk, hρQ⟩)
  rw [h1, h2]; constructor
  · rintro ⟨hnot, hmin⟩; rw [exists_edge_fin5_iff] at hnot
    have hpair {a b : Fin 5} (ha : a ∈ S) (hb : b ∈ S)
        (hnotP : ¬ ∃ m, ({a, b} : Finset (Fin 5)) ⊆ {m, cyclicNext m}) :
        S = {a, b} := by
      by_contra hne
      have hss : {a, b} ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩, Ne.symm hne⟩
      exact hnotP (hmin _ hss)
    have hdisj : (0 ∈ S ∧ 2 ∈ S) ∨ (0 ∈ S ∧ 3 ∈ S) ∨ (1 ∈ S ∧ 3 ∈ S) ∨
        (1 ∈ S ∧ 4 ∈ S) ∨ (2 ∈ S ∧ 4 ∈ S) := by tauto
    rcases hdisj with ⟨h0, h2⟩ | ⟨h0, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h4⟩
    · rw [hpair h0 h2 (by rw [exists_edge_fin5_iff]; decide)]; decide
    · rw [hpair h0 h3 (by rw [exists_edge_fin5_iff]; decide)]; decide
    · rw [hpair h1 h3 (by rw [exists_edge_fin5_iff]; decide)]; decide
    · rw [hpair h1 h4 (by rw [exists_edge_fin5_iff]; decide)]; decide
    · rw [hpair h2 h4 (by rw [exists_edge_fin5_iff]; decide)]; decide
  · intro hS
    have hlt1 (T : Finset (Fin 5)) (hcard : T.card ≤ 1) : ∃ m : Fin 5, T ⊆ {m, cyclicNext m} := by
      rw [exists_edge_fin5_iff]
      have hn {a b : Fin 5} (hab : a ≠ b) : ¬ (a ∈ T ∧ b ∈ T) := fun ⟨ha, hb⟩ ↦ by
        have := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩; omega
      exact ⟨hn (by decide), hn (by decide), hn (by decide), hn (by decide), hn (by decide)⟩
    simp only [bl1F1PrimCyc5, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by rw [exists_edge_fin5_iff]; decide, fun T hT ↦ hlt1 T ?_⟩ <;>
      have := Finset.card_lt_card hT <;> simp_all

/-- Complete list of the 5 primitive collections of `bl1F1Fan` (`main.tex` lines 2150–2157):
`{ρ₀, ρ₃}, {ρ₀, ρ₄}, {ρ₁, ρ₂}, {ρ₁, ρ₃}, {ρ₂, ρ₄}`. -/
theorem bl1F1_isPrimitiveCollection_iff (C : Finset bl1F1Fan.Ray) :
    bl1F1Fan.IsPrimitiveCollection C ↔ C.image bl1F1RayEquiv.symm ∈ bl1F1PrimList5 := by
  let sw : Fin 5 ≃ Fin 5 := Equiv.swap (2 : Fin 5) 4
  have himg : C = ((C.image bl1F1RayEquiv.symm).image sw).image bl1F1CycEquiv := by
    ext ρ; simp only [Finset.mem_image]; constructor
    · intro hρ
      refine ⟨sw (bl1F1RayEquiv.symm ρ), ⟨bl1F1RayEquiv.symm ρ, ⟨ρ, hρ, rfl⟩, rfl⟩, ?_⟩
      exact bl1F1RayEquiv.apply_symm_apply ρ
    · rintro ⟨_, ⟨_, ⟨ρ', hρ', rfl⟩, rfl⟩, rfl⟩
      rwa [show bl1F1CycEquiv (sw (bl1F1RayEquiv.symm ρ')) =
        bl1F1RayEquiv (bl1F1RayEquiv.symm ρ') from rfl, bl1F1RayEquiv.apply_symm_apply]
  conv_lhs => rw [himg]
  rw [bl1F1_isPrimitiveCollection_cyc_iff]
  constructor
  · intro hS
    have hinv : C.image bl1F1RayEquiv.symm = ((C.image bl1F1RayEquiv.symm).image sw).image sw := by
      ext k; simp [sw]
    rw [hinv]
    simp only [bl1F1PrimCyc5, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with h | h | h | h | h <;> rw [h] <;> decide
  · intro hS
    simp only [bl1F1PrimList5, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with h | h | h | h | h <;> rw [h] <;> decide

theorem bl1F1_isPrimitiveCollection_image_iff (S : Finset (Fin 5)) :
    bl1F1Fan.IsPrimitiveCollection (S.image bl1F1Ray) ↔ S ∈ bl1F1PrimList5 := by
  rw [bl1F1_isPrimitiveCollection_iff]
  have heq : (S.image bl1F1Ray).image bl1F1RayEquiv.symm = S := by ext k; simp [bl1F1Ray]
  rw [heq]

/-- The 21 unstable states `𝓛` of `bl1F1Fan` (`main.tex` lines 2158–2180). -/
def bl1F1UnstableList5 : Finset (Finset (Fin 5)) :=
  {∅, {1}, {2}, {1, 2}, {4}, {1, 4}, {2, 4}, {1, 2, 4}, {3}, {1, 3}, {2, 3}, {1, 2, 3},
    {0}, {0, 3}, {0, 4}, {3, 4}, {0, 3, 4}, {0, 2}, {0, 2, 4}, {0, 1}, {0, 1, 3}}

theorem bl1F1_mem_unstableStateFinset_iff (S : Finset bl1F1Fan.Ray) :
    S ∈ unstableStateFinset bl1F1Fan ↔ S.image bl1F1RayEquiv.symm ∈ bl1F1UnstableList5 := by
  classical
  rw [mem_unstableStateFinset_iff]
  constructor
  · rintro ⟨C, hC, hdisj⟩
    rw [bl1F1_isPrimitiveCollection_iff] at hC
    have hdisj' : Disjoint (S.image bl1F1RayEquiv.symm) (C.image bl1F1RayEquiv.symm) :=
      Finset.disjoint_image bl1F1RayEquiv.symm.injective |>.mpr hdisj
    have hall : ∀ A : Finset (Fin 5), ∀ B ∈ bl1F1PrimList5,
        Disjoint A B → A ∈ bl1F1UnstableList5 := by decide
    exact hall _ _ hC hdisj'
  · intro hS
    have hex : ∀ A ∈ bl1F1UnstableList5, ∃ B ∈ bl1F1PrimList5, Disjoint A B := by decide
    obtain ⟨B, hB, hdisj⟩ := hex _ hS
    refine ⟨B.image bl1F1Ray, (bl1F1_isPrimitiveCollection_image_iff B).mpr hB, ?_⟩
    rw [Finset.disjoint_left]
    intro ρ hρS hρB
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρB
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_image.mpr ⟨bl1F1Ray k, hρS, by simp [bl1F1Ray]⟩) hk

theorem bl1F1_mem_unstableStateFinset_image_iff (S : Finset (Fin 5)) :
    S.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan ↔ S ∈ bl1F1UnstableList5 := by
  rw [bl1F1_mem_unstableStateFinset_iff]
  have heq : (S.image bl1F1Ray).image bl1F1RayEquiv.symm = S := by ext k; simp [bl1F1Ray]
  rw [heq]

private theorem bl1F1_ratRelation (k j : Fin 5) :
    ((finTwoDet (bl1F1CyclicRays j) (bl1F1CyclicRays (cyclicNext k)) : ℤ) : ℚ) •
        ((1 : ℚ) ⊗ₜ[ℤ] bl1F1Fan.rayGenerator (bl1F1CycEquiv k)) +
      ((finTwoDet (bl1F1CyclicRays k) (bl1F1CyclicRays j) : ℤ) : ℚ) •
        ((1 : ℚ) ⊗ₜ[ℤ] bl1F1Fan.rayGenerator (bl1F1CycEquiv (cyclicNext k))) =
      (1 : ℚ) ⊗ₜ[ℤ] bl1F1Fan.rayGenerator (bl1F1CycEquiv j) := by
  have hd : finTwoDet (bl1F1CyclicRays k) (bl1F1CyclicRays (cyclicNext k)) = 1 := by
    fin_cases k <;> decide
  rw [bl1F1Fan_rayGenerator_cyc, bl1F1Fan_rayGenerator_cyc, bl1F1Fan_rayGenerator_cyc]
  have hztmul (z : ℤ) (v : Fin 2 → ℤ) :
      ((z : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] v)) = (1 : ℚ) ⊗ₜ[ℤ] (z • v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      zsmul_eq_mul, mul_one]
  have hsm := finTwoDet_smul_eq (bl1F1CyclicRays k) (bl1F1CyclicRays (cyclicNext k))
    (bl1F1CyclicRays j)
  rw [hd, one_smul] at hsm
  rw [hztmul, hztmul, ← TensorProduct.tmul_add, ← hsm]

private noncomputable def bl1F1RatCoeff :
    PointedCone ℝ (Fin 2 → ℝ) → bl1F1Fan.Ray → bl1F1Fan.Ray → ℚ := by
  classical
  exact fun σ ρ' ρ ↦
    if hσ : ∃ k : Fin 5, σ = bl1F1MaxCone k then
      let k := hσ.choose; let j := bl1F1CycEquiv.symm ρ'; let i := bl1F1CycEquiv.symm ρ
      if i = k then ((finTwoDet (bl1F1CyclicRays j) (bl1F1CyclicRays (cyclicNext k)) : ℤ) : ℚ)
      else if i = cyclicNext k then
        ((finTwoDet (bl1F1CyclicRays k) (bl1F1CyclicRays j) : ℤ) : ℚ)
      else 0
    else 0

private theorem bl1F1RatCoeff_apply (k j i : Fin 5) :
    bl1F1RatCoeff (bl1F1MaxCone k) (bl1F1CycEquiv j) (bl1F1CycEquiv i) =
      if i = k then ((finTwoDet (bl1F1CyclicRays j) (bl1F1CyclicRays (cyclicNext k)) : ℤ) : ℚ)
      else if i = cyclicNext k then
        ((finTwoDet (bl1F1CyclicRays k) (bl1F1CyclicRays j) : ℤ) : ℚ)
      else 0 := by
  classical
  have hex : ∃ k' : Fin 5, bl1F1MaxCone k = bl1F1MaxCone k' := ⟨k, rfl⟩
  simp [bl1F1RatCoeff, hex, bl1F1MaxCone_eq_of_le hex.choose_spec.symm.le]

private theorem bl1F1RatCoeff_supp :
    ∀ σ, Maximal (· ∈ bl1F1Fan.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∀ ρ, ¬ ρ.toCone.1 ≤ σ → bl1F1RatCoeff σ ρ' ρ = 0 := by
  intro σ hσ ρ' _ ρ hρ; obtain ⟨k, rfl⟩ := bl1F1_maximal_cones_iff.mp hσ
  rw [← bl1F1CycEquiv.apply_symm_apply ρ', ← bl1F1CycEquiv.apply_symm_apply ρ, bl1F1RatCoeff_apply]
  have h1 : bl1F1CycEquiv.symm ρ ≠ k := fun he ↦ hρ <| by
    rw [← bl1F1CycEquiv.apply_symm_apply ρ, he]
    exact (bl1F1_cyclicRay_le_maxCone_iff k k).mpr (Or.inl rfl)
  have h2 : bl1F1CycEquiv.symm ρ ≠ cyclicNext k := fun he ↦ hρ <| by
    rw [← bl1F1CycEquiv.apply_symm_apply ρ, he]
    exact (bl1F1_cyclicRay_le_maxCone_iff (cyclicNext k) k).mpr (Or.inr rfl)
  simp [h1, h2]

private theorem bl1F1RatCoeff_sum {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (k j : Fin 5) (f : bl1F1Fan.Ray → M) :
    ∑ ρ : bl1F1Fan.Ray, bl1F1RatCoeff (bl1F1MaxCone k) (bl1F1CycEquiv j) ρ • f ρ =
      ((finTwoDet (bl1F1CyclicRays j) (bl1F1CyclicRays (cyclicNext k)) : ℤ) : ℚ) •
          f (bl1F1CycEquiv k) +
        ((finTwoDet (bl1F1CyclicRays k) (bl1F1CyclicRays j) : ℤ) : ℚ) •
          f (bl1F1CycEquiv (cyclicNext k)) := by
  have hne : cyclicNext k ≠ k := cyclicNext_ne_self (by decide) k
  rw [← bl1F1CycEquiv.sum_comp,
    ← Finset.sum_subset (Finset.subset_univ ({k, cyclicNext k} : Finset (Fin 5)))]
  · rw [Finset.sum_pair hne.symm]; simp only [bl1F1RatCoeff_apply, ↓reduceIte, hne]
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [bl1F1RatCoeff_apply]; simp [hi.1, hi.2]

private theorem bl1F1RatCoeff_rel :
    ∀ σ, Maximal (· ∈ bl1F1Fan.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∑ ρ : bl1F1Fan.Ray, bl1F1RatCoeff σ ρ' ρ • ((1 : ℚ) ⊗ₜ[ℤ] bl1F1Fan.rayGenerator ρ) =
        (1 : ℚ) ⊗ₜ[ℤ] bl1F1Fan.rayGenerator ρ' := by
  intro σ hσ ρ' _; obtain ⟨k, rfl⟩ := bl1F1_maximal_cones_iff.mp hσ
  rw [← bl1F1CycEquiv.apply_symm_apply ρ', bl1F1RatCoeff_sum]
  exact bl1F1_ratRelation k (bl1F1CycEquiv.symm ρ')

/-- `bl1F1Fan` is a projective toric fan (`2D₂ + 3D₃ + 2D₄` is ample). -/
theorem isProjectiveToricFan_bl1F1Fan : IsProjectiveToricFan bl1F1Fan := by
  let D : bl1F1Fan.Ray →₀ ℤ :=
    2 • bl1F1Fan.primeDivisor (bl1F1Ray 2) +
    3 • bl1F1Fan.primeDivisor (bl1F1Ray 3) +
    2 • bl1F1Fan.primeDivisor (bl1F1Ray 4)
  obtain ⟨ψ, hψ⟩ := bl1F1Fan.divisorOfSupportFunction_surjective isRegular_bl1F1Fan D
  rw [isProjectiveToricFan_iff]
  refine ⟨isComplete_bl1F1Fan, bl1F1Fan.toToricPicardGroup ψ, ?_⟩
  rw [isAmplePicardClass_toToricPicardGroup, ← isAmpleCartierDivisor_divisorOfSupportFunction, hψ,
    isAmpleCartierDivisor_iff_forall_ratRelation isComplete_bl1F1Fan ⟨ψ, hψ⟩
      bl1F1RatCoeff bl1F1RatCoeff_supp bl1F1RatCoeff_rel]
  have hD (i : Fin 5) : (D (bl1F1CycEquiv i) : ℚ) = ((![0, 0, 2, 3, 2] i : ℤ) : ℚ) := by
    have hr (k : Fin 5) : bl1F1Ray k = bl1F1CycEquiv (Equiv.swap (2 : Fin 5) 4 k) := rfl
    have hz : D (bl1F1CycEquiv i) = ![0, 0, 2, 3, 2] i := by
      simp only [D, Finsupp.add_apply, Finsupp.smul_apply, Fan.primeDivisor_def,
        Finsupp.single_apply, hr, bl1F1CycEquiv.injective.eq_iff]
      fin_cases i <;> decide
    exact_mod_cast hz
  have hrat : ∀ k j : Fin 5, j ≠ k → j ≠ cyclicNext k →
      ((finTwoDet (bl1F1CyclicRays j) (bl1F1CyclicRays (cyclicNext k)) : ℤ) : ℚ) *
          (![0, 0, 2, 3, 2] k : ℤ) +
        ((finTwoDet (bl1F1CyclicRays k) (bl1F1CyclicRays j) : ℤ) : ℚ) *
          (![0, 0, 2, 3, 2] (cyclicNext k) : ℤ) <
        (![0, 0, 2, 3, 2] j : ℤ) := by
    have hz : ∀ k j : Fin 5, j ≠ k → j ≠ cyclicNext k →
        finTwoDet (bl1F1CyclicRays j) (bl1F1CyclicRays (cyclicNext k)) *
            (![0, 0, 2, 3, 2] k : ℤ) +
          finTwoDet (bl1F1CyclicRays k) (bl1F1CyclicRays j) *
            (![0, 0, 2, 3, 2] (cyclicNext k) : ℤ) <
          (![0, 0, 2, 3, 2] j : ℤ) := by decide
    intro k j h1 h2; exact_mod_cast hz k j h1 h2
  intro σ hσ ρ' hρ'; obtain ⟨k, rfl⟩ := bl1F1_maximal_cones_iff.mp hσ
  have hj : ¬ (bl1F1CycEquiv (bl1F1CycEquiv.symm ρ')).toCone.1 ≤ bl1F1MaxCone k := by
    simpa using hρ'
  rw [bl1F1_cyclicRay_le_maxCone_iff] at hj; push Not at hj
  have hsum := bl1F1RatCoeff_sum k (bl1F1CycEquiv.symm ρ') (fun ρ ↦ (D ρ : ℚ))
  simp only [smul_eq_mul] at hsum
  rw [← bl1F1CycEquiv.apply_symm_apply ρ', hsum, hD k, hD (cyclicNext k),
    hD (bl1F1CycEquiv.symm ρ')]
  exact hrat k (bl1F1CycEquiv.symm ρ') hj.1 hj.2

/-- Reference smooth maximal cone `σ₀ = cone(ρ₀, ρ₁)` (`main.tex` line 2181). -/
@[expose] noncomputable def bl1F1MaxCone0 : PointedCone ℝ (Fin 2 → ℝ) := bl1F1MaxCone 0

theorem bl1F1MaxCone0_mem : bl1F1MaxCone0 ∈ bl1F1Fan.cones :=
  planarCyclicMaxCone_mem_planarCyclicFan isCyclicPlanarFanRays_bl1F1 0

theorem bl1F1MaxCone0_span : Submodule.span ℝ (bl1F1MaxCone0 : Set (Fin 2 → ℝ)) = ⊤ :=
  isComplete_span_eq_top_of_maximal isComplete_bl1F1Fan (bl1F1_maximal_cones_iff.mpr ⟨0, rfl⟩)

/-- Real Picard class `a₂ D₂ + a₃ D₃ + a₄ D₄ ∈ Pic(X_Σ)_ℝ` in the basis `{D₂, D₃, D₄}` off
`cone(ρ₀, ρ₁)`. -/
noncomputable def bl1F1Divisor (a₂ a₃ a₄ : ℝ) : PicardReal bl1F1Fan :=
  a₂ • picardToReal bl1F1Fan (picardPrimeDivisorOfIsRegular isRegular_bl1F1Fan (bl1F1Ray 2)) +
  a₃ • picardToReal bl1F1Fan (picardPrimeDivisorOfIsRegular isRegular_bl1F1Fan (bl1F1Ray 3)) +
  a₄ • picardToReal bl1F1Fan (picardPrimeDivisorOfIsRegular isRegular_bl1F1Fan (bl1F1Ray 4))

private lemma bl1F1_not_le_maxCone0 {k : Fin 5} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    ¬ (bl1F1Ray k).toCone.1 ≤ bl1F1MaxCone0 := by
  rw [bl1F1MaxCone0, bl1F1_ray_le_maxCone_iff]
  fin_cases k <;> first | exact absurd rfl h0 | exact absurd rfl h1 | decide

private lemma bl1F1_offCone_cases (ρ : {r : bl1F1Fan.Ray // ¬ r.toCone.1 ≤ bl1F1MaxCone0}) :
    ρ.1 = bl1F1Ray 2 ∨ ρ.1 = bl1F1Ray 3 ∨ ρ.1 = bl1F1Ray 4 := by
  obtain ⟨k, hk⟩ := bl1F1RayEquiv.surjective ρ.1
  have hle : ¬ (bl1F1Ray k).toCone.1 ≤ bl1F1MaxCone0 := by
    change ¬ (bl1F1RayEquiv k).toCone.1 ≤ bl1F1MaxCone0; rw [hk]; exact ρ.2
  rw [bl1F1MaxCone0, bl1F1_ray_le_maxCone_iff] at hle
  fin_cases k <;> first
    | exact absurd (by decide) hle | exact Or.inl hk.symm
    | exact Or.inr (Or.inl hk.symm) | exact Or.inr (Or.inr hk.symm)

private lemma bl1F1_picardOffConeMap_primeDivisor (j : Fin 5)
    (hj : ¬ (bl1F1Ray j).toCone.1 ≤ bl1F1MaxCone0) :
    picardOffConeMap bl1F1Fan bl1F1MaxCone0_mem bl1F1MaxCone0_span
      (picardPrimeDivisorOfIsRegular isRegular_bl1F1Fan (bl1F1Ray j)) =
      Pi.single ⟨bl1F1Ray j, hj⟩ (1 : ℤ) := by
  let D : picardConeZeroSubgroup bl1F1Fan bl1F1MaxCone0 :=
    ⟨bl1F1Fan.primeDivisor (bl1F1Ray j), (mem_picardConeZeroSubgroup_iff bl1F1Fan _ _).mpr
      ⟨let ⟨ψ, hψ⟩ := bl1F1Fan.divisorOfSupportFunction_surjective isRegular_bl1F1Fan
          (bl1F1Fan.primeDivisor (bl1F1Ray j)); ⟨ψ, hψ⟩,
       fun ν hν ↦ by simp [Fan.primeDivisor_def, show bl1F1Ray j ≠ ν from fun h ↦ hj (h ▸ hν)]⟩⟩
  have hp_eq : picardPrimeDivisorOfIsRegular isRegular_bl1F1Fan (bl1F1Ray j) =
      picardSublatticeEquiv bl1F1MaxCone0_mem bl1F1MaxCone0_span D := by
    apply bl1F1Fan.picardToClassGroupHom_injective
    rw [picardToClassGroupHom_picardPrimeDivisorOfIsRegular]
    have hval := DFunLike.congr_fun
      (exact_principalCartierRangeHom_cartierRangeToPicardHom bl1F1Fan).2
      ⟨D.1, ((mem_picardConeZeroSubgroup_iff bl1F1Fan bl1F1MaxCone0 D.1).mp D.2).1⟩
    simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] at hval
    simpa [D] using hval.symm
  rw [hp_eq]; ext ν
  rw [picardOffConeMap_apply,
    (picardSublatticeEquiv bl1F1MaxCone0_mem bl1F1MaxCone0_span).symm_apply_apply]
  by_cases heq : ν = ⟨bl1F1Ray j, hj⟩
  · subst heq; simp [D, Fan.primeDivisor_def]
  · simp [D, Fan.primeDivisor_def, show bl1F1Ray j ≠ ν.1 from fun h ↦ heq (Subtype.ext h.symm), heq]

theorem bl1F1Divisor_offCone (a₂ a₃ a₄ : ℝ) (k : Fin 5)
    (hk : ¬ (bl1F1Ray k).toCone.1 ≤ bl1F1MaxCone0) :
    picardOffConeRealMap bl1F1Fan bl1F1MaxCone0_mem bl1F1MaxCone0_span
      (bl1F1Divisor a₂ a₃ a₄) ⟨bl1F1Ray k, hk⟩ = ![0, 0, a₂, a₃, a₄] k := by
  simp only [bl1F1Divisor, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    picardToReal_apply, picardOffConeRealMap_tmul, one_mul,
    bl1F1_picardOffConeMap_primeDivisor 2 (bl1F1_not_le_maxCone0 (by decide) (by decide)),
    bl1F1_picardOffConeMap_primeDivisor 3 (bl1F1_not_le_maxCone0 (by decide) (by decide)),
    bl1F1_picardOffConeMap_primeDivisor 4 (bl1F1_not_le_maxCone0 (by decide) (by decide))]
  fin_cases k <;> first
    | exact absurd (by rw [bl1F1MaxCone0, bl1F1_ray_le_maxCone_iff]; decide) hk
    | simp [bl1F1Ray_injective.eq_iff]

/-- Every `D : PicardReal bl1F1Fan` is uniquely of the form `bl1F1Divisor a₂ a₃ a₄`. -/
theorem bl1F1Divisor_surjective :
    Function.Surjective fun p : ℝ × ℝ × ℝ ↦ bl1F1Divisor p.1 p.2.1 p.2.2 := by
  intro D
  let φ := picardOffConeRealMap bl1F1Fan bl1F1MaxCone0_mem bl1F1MaxCone0_span D
  refine ⟨⟨φ ⟨bl1F1Ray 2, bl1F1_not_le_maxCone0 (by decide) (by decide)⟩,
      φ ⟨bl1F1Ray 3, bl1F1_not_le_maxCone0 (by decide) (by decide)⟩,
      φ ⟨bl1F1Ray 4, bl1F1_not_le_maxCone0 (by decide) (by decide)⟩⟩, ?_⟩
  apply (picardOffConeRealMap_injective bl1F1Fan bl1F1MaxCone0_mem bl1F1MaxCone0_span)
  ext ν; rcases bl1F1_offCone_cases ν with h2 | h3 | h4
  · rw [show ν = ⟨bl1F1Ray 2, _⟩ from Subtype.ext h2, bl1F1Divisor_offCone]; rfl
  · rw [show ν = ⟨bl1F1Ray 3, _⟩ from Subtype.ext h3, bl1F1Divisor_offCone]; rfl
  · rw [show ν = ⟨bl1F1Ray 4, _⟩ from Subtype.ext h4, bl1F1Divisor_offCone]; rfl

theorem bl1F1Divisor_injective :
    Function.Injective fun p : ℝ × ℝ × ℝ ↦ bl1F1Divisor p.1 p.2.1 p.2.2 := by
  intro ⟨a₂, a₃, a₄⟩ ⟨b₂, b₃, b₄⟩ hab
  have hc (k : Fin 5) (hk : ¬ (bl1F1Ray k).toCone.1 ≤ bl1F1MaxCone0) :
      ![0, 0, a₂, a₃, a₄] k = ![0, 0, b₂, b₃, b₄] k := by
    have h := congrArg (fun D ↦ picardOffConeRealMap bl1F1Fan bl1F1MaxCone0_mem
      bl1F1MaxCone0_span D ⟨bl1F1Ray k, hk⟩) hab
    simpa [bl1F1Divisor_offCone] using h
  have h2 := hc 2 (bl1F1_not_le_maxCone0 (by decide) (by decide))
  have h3 := hc 3 (bl1F1_not_le_maxCone0 (by decide) (by decide))
  have h4 := hc 4 (bl1F1_not_le_maxCone0 (by decide) (by decide))
  ext <;> simp_all

/-- `Pic(X_Σ)_ℝ` has dimension `3` with basis `{D₂, D₃, D₄}` (`main.tex` lines 2181–2182). -/
theorem bl1F1_finrank_picardReal : Module.finrank ℝ (PicardReal bl1F1Fan) = 3 := by
  let _ := Fintype.ofFinite {r : bl1F1Fan.Ray // ¬ r.toCone.1 ≤ bl1F1MaxCone0}
  let b := (TensorProduct.isBaseChange ℤ bl1F1Fan.ToricPicardGroup ℝ).basis
    (picardBasisOfIsRegular isRegular_bl1F1Fan bl1F1MaxCone0_mem bl1F1MaxCone0_span)
  rw [Module.finrank_eq_card_basis b]
  let f : {r : bl1F1Fan.Ray // ¬ r.toCone.1 ≤ bl1F1MaxCone0} ≃ Fin 3 :=
    { toFun := fun r ↦ if r.1 = bl1F1Ray 2 then 0 else if r.1 = bl1F1Ray 3 then 1 else 2
      invFun := ![⟨bl1F1Ray 2, bl1F1_not_le_maxCone0 (by decide) (by decide)⟩,
        ⟨bl1F1Ray 3, bl1F1_not_le_maxCone0 (by decide) (by decide)⟩,
        ⟨bl1F1Ray 4, bl1F1_not_le_maxCone0 (by decide) (by decide)⟩]
      left_inv := fun r ↦ by
        rcases bl1F1_offCone_cases r with h | h | h <;> ext <;> simp [h, bl1F1Ray_injective.eq_iff]
      right_inv := fun k ↦ by fin_cases k <;> simp [bl1F1Ray_injective.eq_iff] }
  rw [Fintype.card_congr f, Fintype.card_fin]

/-- Exact ampleness criterion (`main.tex` line 2184): `a₂ D₂ + a₃ D₃ + a₄ D₄ ∈ ampleCone` iff
`a₂ + a₄ > a₃ ∧ a₃ > a₄ ∧ a₄ > 0`. -/
theorem bl1F1_mem_ampleCone_iff (a₂ a₃ a₄ : ℝ) :
    bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan ↔
      a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ := by
  let a : bl1F1Fan.Ray → ℝ := fun ρ ↦ ![0, 0, a₂, a₃, a₄] (bl1F1RayEquiv.symm ρ)
  have ha0 : ∀ ρ : bl1F1Fan.Ray, ρ.toCone.1 ≤ bl1F1MaxCone0 → a ρ = 0 := by
    intro ρ hρ; obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
    have hρ' : (bl1F1Ray k).toCone.1 ≤ bl1F1MaxCone0 := hρ
    rw [bl1F1MaxCone0, bl1F1_ray_le_maxCone_iff] at hρ'
    change ![0, 0, a₂, a₃, a₄] (bl1F1RayEquiv.symm (bl1F1Ray k)) = 0
    rw [show bl1F1Ray k = bl1F1RayEquiv k from rfl, bl1F1RayEquiv.symm_apply_apply]
    fin_cases k <;> first | rfl | exact absurd hρ' (by decide)
  have harep : ∀ (ρ : bl1F1Fan.Ray) (hρ : ¬ ρ.toCone.1 ≤ bl1F1MaxCone0),
      picardOffConeRealMap bl1F1Fan bl1F1MaxCone0_mem bl1F1MaxCone0_span
        (bl1F1Divisor a₂ a₃ a₄) ⟨ρ, hρ⟩ = a ρ := by
    intro ρ hρ; obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
    change picardOffConeRealMap bl1F1Fan bl1F1MaxCone0_mem bl1F1MaxCone0_span
      (bl1F1Divisor a₂ a₃ a₄) ⟨bl1F1Ray k, hρ⟩ = ![0, 0, a₂, a₃, a₄] _
    rw [bl1F1Divisor_offCone a₂ a₃ a₄ k hρ]; simp [bl1F1RayEquiv.symm_apply_apply]
  rw [mem_ampleCone_iff_forall_ratRelation isProjectiveToricFan_bl1F1Fan bl1F1MaxCone0_mem
    bl1F1MaxCone0_span bl1F1RatCoeff bl1F1RatCoeff_supp bl1F1RatCoeff_rel _ a ha0 harep]
  have ha_cyc (k : Fin 5) : a (bl1F1CycEquiv k) = ![0, 0, a₄, a₃, a₂] k := by
    have hsw : bl1F1RayEquiv.symm (bl1F1CycEquiv k) = Equiv.swap (2 : Fin 5) 4 k :=
      (Equiv.symm_apply_eq bl1F1RayEquiv).mpr (by
        change bl1F1CycEquiv k =
          bl1F1CycEquiv (Equiv.swap (2 : Fin 5) 4 (Equiv.swap (2 : Fin 5) 4 k))
        simp)
    dsimp only [a]; rw [hsw]; fin_cases k <;> rfl
  have hsum (k j : Fin 5) :
      ∑ ρ : bl1F1Fan.Ray, (bl1F1RatCoeff (bl1F1MaxCone k) (bl1F1CycEquiv j) ρ : ℝ) * a ρ =
        ((finTwoDet (bl1F1CyclicRays j) (bl1F1CyclicRays (cyclicNext k)) : ℤ) : ℝ) *
            a (bl1F1CycEquiv k) +
          ((finTwoDet (bl1F1CyclicRays k) (bl1F1CyclicRays j) : ℤ) : ℝ) *
            a (bl1F1CycEquiv (cyclicNext k)) := by
    simpa [Rat.smul_def] using bl1F1RatCoeff_sum k j a
  constructor
  · intro H
    have h0 := H (bl1F1MaxCone 0) (bl1F1_maximal_cones_iff.mpr ⟨0, rfl⟩)
    have h1 := h0 (bl1F1CycEquiv 2) (by rw [bl1F1_cyclicRay_le_maxCone_iff]; decide)
    have h2 := H (bl1F1MaxCone 1) (bl1F1_maximal_cones_iff.mpr ⟨1, rfl⟩) (bl1F1CycEquiv 3)
      (by rw [bl1F1_cyclicRay_le_maxCone_iff]; decide)
    have h3 := H (bl1F1MaxCone 2) (bl1F1_maximal_cones_iff.mpr ⟨2, rfl⟩) (bl1F1CycEquiv 4)
      (by rw [bl1F1_cyclicRay_le_maxCone_iff]; decide)
    rw [hsum, ha_cyc, ha_cyc, ha_cyc] at h1 h2 h3
    norm_num [cyc5, finTwoDet_apply] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro ⟨h3, h4, h0⟩ σ hσ ρ' hρ'
    obtain ⟨k, rfl⟩ := bl1F1_maximal_cones_iff.mp hσ
    have hj : ¬ (bl1F1CycEquiv (bl1F1CycEquiv.symm ρ')).toCone.1 ≤ bl1F1MaxCone k := by
      simpa using hρ'
    rw [bl1F1_cyclicRay_le_maxCone_iff] at hj; push Not at hj
    rw [← bl1F1CycEquiv.apply_symm_apply ρ', hsum, ha_cyc, ha_cyc, ha_cyc]
    generalize bl1F1CycEquiv.symm ρ' = j at hj
    fin_cases k <;> fin_cases j <;>
      first | exact absurd rfl hj.1 | exact absurd rfl hj.2 |
        (dsimp only [cyc5, finTwoDet_apply, bl1F1CyclicRays]; norm_num [cyc5]; linarith)

end FanSetup

/-! ### 2. Potential Real One-Parameter Subgroups and Orthogonal Projections (§7.1.2) -/

section Projections

private lemma bl1F1_sum_rayGenerator_eq_zero {u : Fin 5 → ℝ}
    (h0 : u 0 = u 3 + u 4) (h2 : u 2 = u 1 + u 3 + 2 * u 4) :
    rayRelationReal bl1F1Fan
      (Finsupp.equivFunOnFinite.symm (WithLp.toLp 2 (u ∘ bl1F1RayEquiv.symm)).ofLp) = 0 := by
  let f : bl1F1Fan.Ray →₀ ℝ :=
    Finsupp.equivFunOnFinite.symm (WithLp.toLp 2 (u ∘ bl1F1RayEquiv.symm)).ofLp
  have hf_eq : f = ∑ k : Fin 5, Finsupp.single (bl1F1Ray k) (u k) := by
    ext ρ; obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
    change u (bl1F1RayEquiv.symm (bl1F1Ray k)) = _
    rw [show bl1F1Ray k = bl1F1RayEquiv k from rfl, bl1F1RayEquiv.symm_apply_apply]
    simp [Finsupp.single_apply, bl1F1Ray]
  change rayRelationReal bl1F1Fan f = 0
  rw [hf_eq, map_sum]
  simp only [rayRelationReal_single, bl1F1Fan_rayGenerator, Fin.sum_univ_five, bl1F1Rays]
  have hr2 : (1 : ℝ) ⊗ₜ[ℤ] (![0, -1] : Fin 2 → ℤ) =
      -((1 : ℝ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ)) := by
    rw [← TensorProduct.tmul_neg]; congr 1; ext i; fin_cases i <;> decide
  have hr3 : (1 : ℝ) ⊗ₜ[ℤ] (![-1, 1] : Fin 2 → ℤ) =
      -((1 : ℝ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ)) + (1 : ℝ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ) := by
    rw [← TensorProduct.tmul_neg, ← TensorProduct.tmul_add]; congr 1; ext i; fin_cases i <;> decide
  have hr4 : (1 : ℝ) ⊗ₜ[ℤ] (![-1, 2] : Fin 2 → ℤ) =
      -((1 : ℝ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ)) +
        (2 : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ)) := by
    rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.cast_smul_eq_zsmul,
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_neg, ← TensorProduct.tmul_add]
    congr 1; ext i; fin_cases i <;> decide
  have hs (r : ℝ) (v : Fin 2 → ℤ) : r ⊗ₜ[ℤ] v = r • ((1 : ℝ) ⊗ₜ[ℤ] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs (u 0), hs (u 1), hs (u 2), hs (u 3), hs (u 4)]
  change u 0 • ((1 : ℝ) ⊗ₜ[ℤ] ![1, 0]) + u 1 • ((1 : ℝ) ⊗ₜ[ℤ] ![0, 1]) +
      u 2 • ((1 : ℝ) ⊗ₜ[ℤ] ![0, -1]) + u 3 • ((1 : ℝ) ⊗ₜ[ℤ] ![-1, 1]) +
      u 4 • ((1 : ℝ) ⊗ₜ[ℤ] ![-1, 2]) = 0
  rw [hr2, hr3, hr4, smul_neg, smul_add, smul_neg, smul_add, smul_neg, smul_smul]
  have hcomb : (u 0 - u 3 - u 4) • ((1 : ℝ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ)) +
      (u 1 - u 2 + u 3 + 2 * u 4) • ((1 : ℝ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ)) = 0 := by
    rw [show u 0 - u 3 - u 4 = 0 by linarith, show u 1 - u 2 + u 3 + 2 * u 4 = 0 by linarith,
      zero_smul, zero_smul, add_zero]
  rw [← hcomb]; module

/-- Construct a real one-parameter subgroup `OneParamEuclidean bl1F1Fan` from `u : Fin 5 → ℝ`
satisfying `u₀ = u₃ + u₄` and `u₂ = u₁ + u₃ + 2u₄`. -/
noncomputable def bl1F1Vec (u : Fin 5 → ℝ)
    (h0 : u 0 = u 3 + u 4) (h2 : u 2 = u 1 + u 3 + 2 * u 4) : OneParamEuclidean bl1F1Fan :=
  ⟨WithLp.toLp 2 (u ∘ bl1F1RayEquiv.symm),
    (mem_oneParamEuclideanSubmodule_iff bl1F1Fan _).mpr (bl1F1_sum_rayGenerator_eq_zero h0 h2)⟩

@[simp, grind =] theorem bl1F1Vec_ofLp (u : Fin 5 → ℝ)
    (h0 : u 0 = u 3 + u 4) (h2 : u 2 = u 1 + u 3 + 2 * u 4) (k : Fin 5) :
    (bl1F1Vec u h0 h2).1.ofLp (bl1F1Ray k) = u k := by simp [bl1F1Vec, bl1F1Ray]

private theorem mem_oneParamEuclidean_bl1F1_rel (w : OneParamEuclidean bl1F1Fan) :
    w.1.ofLp (bl1F1Ray 0) = w.1.ofLp (bl1F1Ray 3) + w.1.ofLp (bl1F1Ray 4) ∧
    w.1.ofLp (bl1F1Ray 2) =
      w.1.ofLp (bl1F1Ray 1) + w.1.ofLp (bl1F1Ray 3) + 2 * w.1.ofLp (bl1F1Ray 4) := by
  have hrel := (mem_oneParamEuclideanSubmodule_iff bl1F1Fan w.1).mp w.2
  let evalF : (Fin 2 → ℤ) →+ ℝ :=
    { toFun := fun v ↦ (v 0 : ℝ), map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  let evalG : (Fin 2 → ℤ) →+ ℝ :=
    { toFun := fun v ↦ (v 1 : ℝ), map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  let lF : (ℝ ⊗[ℤ] (Fin 2 → ℤ)) →ₗ[ℤ] ℝ :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun (r : ℝ) (v : Fin 2 → ℤ) ↦ r * evalF v)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [zsmul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp [mul_add]) (fun c r v ↦ by simp [zsmul_eq_mul, evalF]; ring))
  let lG : (ℝ ⊗[ℤ] (Fin 2 → ℤ)) →ₗ[ℤ] ℝ :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun (r : ℝ) (v : Fin 2 → ℤ) ↦ r * evalG v)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [zsmul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp [mul_add]) (fun c r v ↦ by simp [zsmul_eq_mul, evalG]; ring))
  have hlF := congrArg lF hrel; have hlG := congrArg lG hrel
  rw [map_zero] at hlF hlG
  have hsum (m : (ℝ ⊗[ℤ] (Fin 2 → ℤ)) →ₗ[ℤ] ℝ)
      (hm : ∀ (r : ℝ) (v : Fin 2 → ℤ), m (r ⊗ₜ[ℤ] v) = r * (m ((1 : ℝ) ⊗ₜ[ℤ] v))) :
      m (rayRelationReal bl1F1Fan (Finsupp.equivFunOnFinite.symm w.1.ofLp)) =
        ∑ k : Fin 5, w.1.ofLp (bl1F1Ray k) * m ((1 : ℝ) ⊗ₜ[ℤ] bl1F1Rays k) := by
    have hexp : Finsupp.equivFunOnFinite.symm w.1.ofLp =
        ∑ ρ : bl1F1Fan.Ray, Finsupp.single ρ (w.1.ofLp ρ) := by
      ext ρ; simp [Finsupp.single_apply]
    rw [hexp, map_sum, map_sum, bl1F1_sum_ray]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rayRelationReal_single, bl1F1Fan_rayGenerator, hm]
  have heF (r : ℝ) (v : Fin 2 → ℤ) : lF (r ⊗ₜ[ℤ] v) = r * (v 0 : ℝ) :=
    TensorProduct.lift.tmul r v
  have heG (r : ℝ) (v : Fin 2 → ℤ) : lG (r ⊗ₜ[ℤ] v) = r * (v 1 : ℝ) :=
    TensorProduct.lift.tmul r v
  rw [hsum lF fun r v ↦ by rw [heF r v, heF 1 v, one_mul], Fin.sum_univ_five] at hlF
  rw [hsum lG fun r v ↦ by rw [heG r v, heG 1 v, one_mul], Fin.sum_univ_five] at hlG
  simp only [heF (1 : ℝ), heG (1 : ℝ), one_mul] at hlF hlG
  simp only [bl1F1Rays, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlF hlG
  norm_num at hlF hlG; exact ⟨by linarith, by linarith⟩

theorem picardRealFunctional_bl1F1Divisor (a₂ a₃ a₄ : ℝ)
    (w : OneParamEuclidean bl1F1Fan) :
    picardRealFunctional bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) w =
      a₂ * w.1.ofLp (bl1F1Ray 2) + a₃ * w.1.ofLp (bl1F1Ray 3) + a₄ * w.1.ofLp (bl1F1Ray 4) := by
  have hp (k : Fin 5) : picardRealFunctional bl1F1Fan
      (picardToReal bl1F1Fan (picardPrimeDivisorOfIsRegular isRegular_bl1F1Fan (bl1F1Ray k))) w =
      w.1.ofLp (bl1F1Ray k) := by
    rw [picardRealFunctional_apply, picardToReal_apply, picardToClassReal_tmul,
      picardToClassGroupHom_picardPrimeDivisorOfIsRegular, ← Fan.coxRayWeight_apply,
      classRealFunctional_coxRayWeight_apply]
  simp only [bl1F1Divisor, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hp]

private def vec3 (x₀ x₁ x₂ : ℤ) : Fin 3 → ℤ
  | 0 => x₀ | 1 => x₁ | 2 => x₂

private def mat5 (r₀ r₁ r₂ r₃ r₄ : Fin 3 → ℤ) : Fin 5 → Fin 3 → ℤ
  | 0 => r₀ | 1 => r₁ | 2 => r₂ | 3 => r₃ | 4 => r₄

/-- `60`-scaled integer projection coefficients for `-Proj_{W_Z} χ_D^*` on `bl1F1Fan`. -/
def bl1F1ProjCoeff60 : Bool → Bool → Bool → Bool → Bool → Fin 5 → Fin 3 → ℤ
  | false, false, false, false, false => mat5 (vec3 (-15) (-20) (-5)) (vec3 (-15) 0 15)
      (vec3 (-45) 0 (-15)) (vec3 0 (-40) 20) (vec3 (-15) 20 (-25))
  | true, false, false, false, false => mat5 (vec3 0 0 0) (vec3 (-24) (-12) 12)
      (vec3 (-36) 12 (-12)) (vec3 12 (-24) 24) (vec3 (-12) 24 (-24))
  | false, true, false, false, false => mat5 (vec3 (-20) (-20) 0) (vec3 0 0 0)
      (vec3 (-40) 0 (-20)) (vec3 0 (-40) 20) (vec3 (-20) 20 (-20))
  | false, false, true, false, false => mat5 (vec3 0 (-20) 0) (vec3 0 0 20)
      (vec3 0 0 0) (vec3 0 (-40) 20) (vec3 0 20 (-20))
  | false, false, false, true, false => mat5 (vec3 (-15) 0 (-15)) (vec3 (-15) 0 15)
      (vec3 (-45) 0 (-15)) (vec3 0 0 0) (vec3 (-15) 0 (-15))
  | false, false, false, false, true => mat5 (vec3 (-12) (-24) 0) (vec3 (-24) 12 0)
      (vec3 (-36) (-12) 0) (vec3 (-12) (-24) 0) (vec3 0 0 0)
  | false, true, false, false, true => mat5 (vec3 (-20) (-20) 0) (vec3 0 0 0)
      (vec3 (-20) (-20) 0) (vec3 (-20) (-20) 0) (vec3 0 0 0)
  | true, true, false, false, false => mat5 (vec3 0 0 0) (vec3 0 0 0)
      (vec3 (-20) 20 (-20)) (vec3 20 (-20) 20) (vec3 (-20) 20 (-20))
  | false, true, true, false, false => mat5 (vec3 0 (-20) 10) (vec3 0 0 0)
      (vec3 0 0 0) (vec3 0 (-40) 20) (vec3 0 20 (-10))
  | false, true, false, true, false => mat5 (vec3 (-20) 0 (-10)) (vec3 0 0 0)
      (vec3 (-40) 0 (-20)) (vec3 0 0 0) (vec3 (-20) 0 (-10))
  | false, false, true, true, false => mat5 (vec3 0 0 (-10)) (vec3 0 0 20)
      (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 (-10))
  | true, false, false, true, false => mat5 (vec3 0 0 0) (vec3 (-30) 0 0)
      (vec3 (-30) 0 0) (vec3 0 0 0) (vec3 0 0 0)
  | true, false, false, false, true => mat5 (vec3 0 0 0) (vec3 (-30) 0 0)
      (vec3 (-30) 0 0) (vec3 0 0 0) (vec3 0 0 0)
  | false, false, false, true, true => mat5 (vec3 0 0 0) (vec3 (-30) 0 0)
      (vec3 (-30) 0 0) (vec3 0 0 0) (vec3 0 0 0)
  | true, false, false, true, true => mat5 (vec3 0 0 0) (vec3 (-30) 0 0)
      (vec3 (-30) 0 0) (vec3 0 0 0) (vec3 0 0 0)
  | false, false, true, false, true => mat5 (vec3 0 (-20) 0) (vec3 0 20 0)
      (vec3 0 0 0) (vec3 0 (-20) 0) (vec3 0 0 0)
  | true, false, true, false, false => mat5 (vec3 0 0 0) (vec3 0 (-20) 20)
      (vec3 0 0 0) (vec3 0 (-20) 20) (vec3 0 20 (-20))
  | _, _, _, _, _ => fun _ _ ↦ 0

private def bl1F1Dual60 : Bool → Bool → Bool → Bool → Bool → Fin 5 → Fin 3 → ℤ
  | false, false, false, false, false => fun _ _ ↦ 0
  | true, false, false, false, false => mat5 (vec3 36 48 12) (vec3 0 0 0)
      (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
  | false, true, false, false, false => mat5 (vec3 0 0 0) (vec3 20 0 (-20))
      (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
  | false, false, true, false, false => mat5 (vec3 0 0 0) (vec3 0 0 0)
      (vec3 60 0 20) (vec3 0 0 0) (vec3 0 0 0)
  | false, false, false, true, false => mat5 (vec3 0 0 0) (vec3 0 0 0)
      (vec3 0 0 0) (vec3 0 60 (-30)) (vec3 0 0 0)
  | false, false, false, false, true => mat5 (vec3 0 0 0) (vec3 0 0 0)
      (vec3 0 0 0) (vec3 0 0 0) (vec3 36 (-48) 60)
  | false, true, false, false, true => mat5 (vec3 0 0 0) (vec3 40 (-20) 0)
      (vec3 0 0 0) (vec3 0 0 0) (vec3 60 (-60) 60)
  | true, true, false, false, false => mat5 (vec3 60 60 0) (vec3 40 20 (-20))
      (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
  | false, true, true, false, false => mat5 (vec3 0 0 0) (vec3 0 0 (-30))
      (vec3 60 0 30) (vec3 0 0 0) (vec3 0 0 0)
  | false, true, false, true, false => mat5 (vec3 0 0 0) (vec3 20 0 (-20))
      (vec3 0 0 0) (vec3 0 60 (-30)) (vec3 0 0 0)
  | false, false, true, true, false => mat5 (vec3 0 0 0) (vec3 0 0 0)
      (vec3 60 0 20) (vec3 0 60 (-30)) (vec3 0 0 0)
  | true, false, false, true, false => mat5 (vec3 60 0 60) (vec3 0 0 0)
      (vec3 0 0 0) (vec3 (-30) 60 (-60)) (vec3 0 0 0)
  | true, false, false, false, true => mat5 (vec3 30 60 0) (vec3 0 0 0)
      (vec3 0 0 0) (vec3 0 0 0) (vec3 30 (-60) 60)
  | false, false, false, true, true => mat5 (vec3 0 0 0) (vec3 0 0 0)
      (vec3 0 0 0) (vec3 30 60 0) (vec3 60 0 60)
  | true, false, false, true, true => mat5 (vec3 0 0 0) (vec3 0 0 0)
      (vec3 0 0 0) (vec3 30 60 0) (vec3 60 0 60)
  | false, false, true, false, true => mat5 (vec3 0 0 0) (vec3 0 0 0)
      (vec3 60 20 0) (vec3 0 0 0) (vec3 0 (-60) 60)
  | true, false, true, false, false => mat5 (vec3 0 60 0) (vec3 0 0 0)
      (vec3 60 (-20) 20) (vec3 0 0 0) (vec3 0 0 0)
  | false, true, true, false, true => mat5 (vec3 0 0 0) (vec3 0 (-60) 0)
      (vec3 60 60 0) (vec3 0 0 0) (vec3 0 (-120) 60)
  | false, true, true, true, false => mat5 (vec3 0 0 0) (vec3 0 0 (-30))
      (vec3 60 0 30) (vec3 0 60 (-30)) (vec3 0 0 0)
  | true, false, true, false, true => mat5 (vec3 0 60 0) (vec3 0 0 0)
      (vec3 60 0 0) (vec3 0 0 0) (vec3 0 (-60) 60)
  | true, true, false, true, false => mat5 (vec3 120 0 60) (vec3 60 0 0)
      (vec3 0 0 0) (vec3 (-60) 60 (-60)) (vec3 0 0 0)
  | _, _, _, _, _ => fun _ _ ↦ 0

private def isUnstableMask5 (b₀ b₁ b₂ b₃ b₄ : Bool) : Bool :=
  (!b₀ && !b₃) || (!b₀ && !b₄) || (!b₁ && !b₂) || (!b₁ && !b₃) || (!b₂ && !b₄)

private lemma isUnstableMask5_of_mem {Z : Finset (Fin 5)} (hZ : Z ∈ bl1F1UnstableList5) :
    isUnstableMask5 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) = true := by
  have hdec : ∀ Z' ∈ bl1F1UnstableList5,
      isUnstableMask5 (0 ∈ Z') (1 ∈ Z') (2 ∈ Z') (3 ∈ Z') (4 ∈ Z') = true := by decide
  exact hdec Z hZ

private lemma bl1F1ProjCoeff60_rel0 :
    ∀ b₀ b₁ b₂ b₃ b₄ j, bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 0 j =
      bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 3 j + bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 4 j := by decide

private lemma bl1F1ProjCoeff60_rel2 :
    ∀ b₀ b₁ b₂ b₃ b₄ j, bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 2 j =
      bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 1 j + bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 3 j +
        2 * bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 4 j := by decide

private lemma bl1F1ProjCoeff60_zero_on :
    ∀ b₀ b₁ b₂ b₃ b₄ k j,
      (if k = (0 : Fin 5) then b₀ else if k = 1 then b₁ else if k = 2 then b₂ else
        if k = 3 then b₃ else b₄) = true →
      bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ k j = 0 := by decide

private lemma bl1F1Dual60_supp :
    ∀ b₀ b₁ b₂ b₃ b₄ k j,
      (if k = (0 : Fin 5) then b₀ else if k = 1 then b₁ else if k = 2 then b₂ else
        if k = 3 then b₃ else b₄) = false →
      bl1F1Dual60 b₀ b₁ b₂ b₃ b₄ k j = 0 := by decide

private lemma bl1F1Dual60_g1 :
    ∀ b₀ b₁ b₂ b₃ b₄ j, isUnstableMask5 b₀ b₁ b₂ b₃ b₄ = true →
      bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 1 j + bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 2 j +
          (if j = (0 : Fin 3) then 60 else 0) =
        bl1F1Dual60 b₀ b₁ b₂ b₃ b₄ 1 j + bl1F1Dual60 b₀ b₁ b₂ b₃ b₄ 2 j := by decide

private lemma bl1F1Dual60_g3 :
    ∀ b₀ b₁ b₂ b₃ b₄ j, isUnstableMask5 b₀ b₁ b₂ b₃ b₄ = true →
      bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 0 j + bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 2 j +
          bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 3 j +
          (if j = (0 : Fin 3) then 60 else 0) + (if j = (1 : Fin 3) then 60 else 0) =
        bl1F1Dual60 b₀ b₁ b₂ b₃ b₄ 0 j + bl1F1Dual60 b₀ b₁ b₂ b₃ b₄ 2 j +
          bl1F1Dual60 b₀ b₁ b₂ b₃ b₄ 3 j := by decide

private lemma bl1F1Dual60_g4 :
    ∀ b₀ b₁ b₂ b₃ b₄ j, isUnstableMask5 b₀ b₁ b₂ b₃ b₄ = true →
      bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 0 j + 2 * bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 2 j +
          bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ 4 j +
          (if j = (0 : Fin 3) then 120 else 0) + (if j = (2 : Fin 3) then 60 else 0) =
        bl1F1Dual60 b₀ b₁ b₂ b₃ b₄ 0 j + 2 * bl1F1Dual60 b₀ b₁ b₂ b₃ b₄ 2 j +
          bl1F1Dual60 b₀ b₁ b₂ b₃ b₄ 4 j := by decide

/-- Rational coefficients of `a₂, a₃, a₄` in the `k`-th coordinate of `-Proj_{W_Z} χ_D^*`
for `Z ⊆ Fin 5`. -/
def bl1F1ProjCoeffQ (Z : Finset (Fin 5)) (k : Fin 5) (j : Fin 3) : ℚ :=
  (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) k j : ℚ) / 60

private noncomputable def bl1F1ProjFun (Z : Finset (Fin 5)) (a₂ a₃ a₄ : ℝ) (k : Fin 5) : ℝ :=
  (bl1F1ProjCoeffQ Z k 0 : ℝ) * a₂ + (bl1F1ProjCoeffQ Z k 1 : ℝ) * a₃ +
    (bl1F1ProjCoeffQ Z k 2 : ℝ) * a₄

private theorem bl1F1ProjFun_rel0 (Z : Finset (Fin 5)) (a₂ a₃ a₄ : ℝ) :
    bl1F1ProjFun Z a₂ a₃ a₄ 0 = bl1F1ProjFun Z a₂ a₃ a₄ 3 + bl1F1ProjFun Z a₂ a₃ a₄ 4 := by
  have h (j : Fin 3) : (bl1F1ProjCoeffQ Z 0 j : ℝ) =
      (bl1F1ProjCoeffQ Z 3 j : ℝ) + (bl1F1ProjCoeffQ Z 4 j : ℝ) := by
    simp only [bl1F1ProjCoeffQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    have hc : (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 0 j : ℝ) =
        (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 3 j : ℝ) +
        (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 4 j : ℝ) := by
      exact_mod_cast bl1F1ProjCoeff60_rel0 _ _ _ _ _ j
    linarith
  simp only [bl1F1ProjFun, h 0, h 1, h 2]; ring

private theorem bl1F1ProjFun_rel2 (Z : Finset (Fin 5)) (a₂ a₃ a₄ : ℝ) :
    bl1F1ProjFun Z a₂ a₃ a₄ 2 = bl1F1ProjFun Z a₂ a₃ a₄ 1 + bl1F1ProjFun Z a₂ a₃ a₄ 3 +
      2 * bl1F1ProjFun Z a₂ a₃ a₄ 4 := by
  have h (j : Fin 3) : (bl1F1ProjCoeffQ Z 2 j : ℝ) =
      (bl1F1ProjCoeffQ Z 1 j : ℝ) + (bl1F1ProjCoeffQ Z 3 j : ℝ) +
        2 * (bl1F1ProjCoeffQ Z 4 j : ℝ) := by
    simp only [bl1F1ProjCoeffQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    have hc : (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ) =
        (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 1 j : ℝ) +
        (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 3 j : ℝ) +
        2 * (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 4 j : ℝ) := by
      exact_mod_cast bl1F1ProjCoeff60_rel2 _ _ _ _ _ j
    linarith
  simp only [bl1F1ProjFun, h 0, h 1, h 2]; ring

/-- Potential 1-PS `-Proj_{W_Z} χ_D^*` as an element of `OneParamEuclidean bl1F1Fan`. -/
noncomputable def bl1F1ProjVec (Z : Finset (Fin 5)) (a₂ a₃ a₄ : ℝ) :
    OneParamEuclidean bl1F1Fan :=
  bl1F1Vec (bl1F1ProjFun Z a₂ a₃ a₄) (bl1F1ProjFun_rel0 Z a₂ a₃ a₄)
    (bl1F1ProjFun_rel2 Z a₂ a₃ a₄)

@[simp, grind =] theorem bl1F1ProjVec_ofLp (Z : Finset (Fin 5)) (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) =
      (bl1F1ProjCoeffQ Z k 0 : ℝ) * a₂ + (bl1F1ProjCoeffQ Z k 1 : ℝ) * a₃ +
        (bl1F1ProjCoeffQ Z k 2 : ℝ) * a₄ :=
  bl1F1Vec_ofLp _ _ _ k

/-- Unified master formula: for every unstable state `Z ∈ bl1F1UnstableList5` and every
`D = bl1F1Divisor a₂ a₃ a₄`, `-orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
(picardRieszDual bl1F1Fan D)` equals `bl1F1ProjVec Z a₂ a₃ a₄`. -/
theorem bl1F1_neg_orthProj_eq_projVec {Z : Finset (Fin 5)} (hZ : Z ∈ bl1F1UnstableList5)
    (a₂ a₃ a₄ : ℝ) :
    -orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄)) =
      bl1F1ProjVec Z a₂ a₃ a₄ := by
  rw [neg_eq_iff_eq_neg, eq_comm, eq_orthProj_iff]
  have hmem : bl1F1ProjVec Z a₂ a₃ a₄ ∈ toricStateSubspace bl1F1Fan (Z.image bl1F1Ray) := by
    rw [mem_toricStateSubspace_iff]
    intro ρ hρ; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    rw [bl1F1ProjVec_ofLp]
    have hm : (if k = (0 : Fin 5) then decide ((0 : Fin 5) ∈ Z) else if k = 1 then
        decide ((1 : Fin 5) ∈ Z) else if k = 2 then decide ((2 : Fin 5) ∈ Z) else
        if k = 3 then decide ((3 : Fin 5) ∈ Z) else decide ((4 : Fin 5) ∈ Z)) = true := by
      fin_cases k <;> exact decide_eq_true hk
    simp [bl1F1ProjCoeffQ, bl1F1ProjCoeff60_zero_on _ _ _ _ _ k _ hm]
  refine ⟨Submodule.neg_mem _ hmem, fun w hw ↦ ?_⟩
  rw [inner_sub_left, inner_neg_left, inner_picardRieszDual_left, sub_neg_eq_add,
    picardRealFunctional_bl1F1Divisor, oneParamEuclidean_inner_eq_sum, bl1F1_sum_ray,
    Fin.sum_univ_five]
  obtain ⟨hw0, hw2⟩ := mem_oneParamEuclidean_bl1F1_rel w
  have hwZ (k : Fin 5) (hk : k ∈ Z) : w.1.ofLp (bl1F1Ray k) = 0 :=
    mem_toricStateSubspace_iff.mp hw (bl1F1Ray k) (Finset.mem_image_of_mem bl1F1Ray hk)
  have hmask := isUnstableMask5_of_mem hZ
  let d (k : Fin 5) : ℝ :=
    ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) k 0 : ℝ) / 60) * a₂ +
    ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) k 1 : ℝ) / 60) * a₃ +
    ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) k 2 : ℝ) / 60) * a₄
  have hd_zero (k : Fin 5) : d k * w.1.ofLp (bl1F1Ray k) = 0 := by
    by_cases hk : k ∈ Z
    · rw [hwZ k hk, mul_zero]
    · have hf : (if k = (0 : Fin 5) then decide ((0 : Fin 5) ∈ Z) else if k = 1 then
          decide ((1 : Fin 5) ∈ Z) else if k = 2 then decide ((2 : Fin 5) ∈ Z) else
          if k = 3 then decide ((3 : Fin 5) ∈ Z) else decide ((4 : Fin 5) ∈ Z)) = false := by
        fin_cases k <;> exact decide_eq_false hk
      simp [d, bl1F1Dual60_supp _ _ _ _ _ k _ hf]
  have hg1 (j : Fin 3) : (bl1F1ProjCoeffQ Z 1 j : ℝ) + (bl1F1ProjCoeffQ Z 2 j : ℝ) +
      (if j = 0 then 1 else 0) =
      ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 1 j : ℝ) / 60) +
      ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ) / 60) := by
    have hz : ((bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 1 j : ℝ) +
        (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ) +
        (if j = 0 then 60 else 0 : ℝ)) =
        ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 1 j : ℝ) +
        (bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ)) := by
      exact_mod_cast bl1F1Dual60_g1 _ _ _ _ _ j hmask
    simp only [bl1F1ProjCoeffQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    fin_cases j <;> simp at hz ⊢ <;> linarith
  have hg3 (j : Fin 3) : (bl1F1ProjCoeffQ Z 0 j : ℝ) + (bl1F1ProjCoeffQ Z 2 j : ℝ) +
      (bl1F1ProjCoeffQ Z 3 j : ℝ) + (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0) =
      ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 0 j : ℝ) / 60) +
      ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ) / 60) +
      ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 3 j : ℝ) / 60) := by
    have hz : ((bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 0 j : ℝ) +
        (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ) +
        (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 3 j : ℝ) +
        (if j = 0 then 60 else 0 : ℝ) + (if j = 1 then 60 else 0 : ℝ)) =
        ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 0 j : ℝ) +
        (bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ) +
        (bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 3 j : ℝ)) := by
      exact_mod_cast bl1F1Dual60_g3 _ _ _ _ _ j hmask
    simp only [bl1F1ProjCoeffQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    fin_cases j <;> simp at hz ⊢ <;> linarith
  have hg4 (j : Fin 3) : (bl1F1ProjCoeffQ Z 0 j : ℝ) + 2 * (bl1F1ProjCoeffQ Z 2 j : ℝ) +
      (bl1F1ProjCoeffQ Z 4 j : ℝ) + (if j = 0 then 2 else 0) + (if j = 2 then 1 else 0) =
      ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 0 j : ℝ) / 60) +
      2 * ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ) / 60) +
      ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 4 j : ℝ) / 60) := by
    have hz : ((bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 0 j : ℝ) +
        2 * (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ) +
        (bl1F1ProjCoeff60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 4 j : ℝ) +
        (if j = 0 then 120 else 0 : ℝ) + (if j = 2 then 60 else 0 : ℝ)) =
        ((bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 0 j : ℝ) +
        2 * (bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 2 j : ℝ) +
        (bl1F1Dual60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) 4 j : ℝ)) := by
      exact_mod_cast bl1F1Dual60_g4 _ _ _ _ _ j hmask
    simp only [bl1F1ProjCoeffQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    fin_cases j <;> simp at hz ⊢ <;> linarith
  have hg1_0 := hg1 0; have hg1_1 := hg1 1; have hg1_2 := hg1 2
  have hg3_0 := hg3 0; have hg3_1 := hg3 1; have hg3_2 := hg3 2
  have hg4_0 := hg4 0; have hg4_1 := hg4 1; have hg4_2 := hg4 2
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
    Fin.reduceEq] at hg1_0 hg1_1 hg1_2 hg3_0 hg3_1 hg3_2 hg4_0 hg4_1 hg4_2
  have hg1_r : (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 1) +
      (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 2) + a₂ = d 1 + d 2 := by
    simp only [bl1F1ProjVec_ofLp, d]; linear_combination a₂ * hg1_0 + a₃ * hg1_1 + a₄ * hg1_2
  have hg3_r : (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 0) +
      (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 2) +
      (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 3) + a₂ + a₃ = d 0 + d 2 + d 3 := by
    simp only [bl1F1ProjVec_ofLp, d]; linear_combination a₂ * hg3_0 + a₃ * hg3_1 + a₄ * hg3_2
  have hg4_r : (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 0) +
      2 * (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 2) +
      (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 4) + 2 * a₂ + a₄ = d 0 + 2 * d 2 + d 4 := by
    simp only [bl1F1ProjVec_ofLp, d]; linear_combination a₂ * hg4_0 + a₃ * hg4_1 + a₄ * hg4_2
  calc
    a₂ * w.1.ofLp (bl1F1Ray 2) + a₃ * w.1.ofLp (bl1F1Ray 3) + a₄ * w.1.ofLp (bl1F1Ray 4) +
        ((bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 0) * w.1.ofLp (bl1F1Ray 0) +
          (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 1) * w.1.ofLp (bl1F1Ray 1) +
          (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 2) * w.1.ofLp (bl1F1Ray 2) +
          (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 3) * w.1.ofLp (bl1F1Ray 3) +
          (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 4) * w.1.ofLp (bl1F1Ray 4))
      = ((bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 1) +
            (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 2) + a₂) * w.1.ofLp (bl1F1Ray 1) +
          ((bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 0) +
            (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 2) +
            (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 3) + a₂ + a₃) * w.1.ofLp (bl1F1Ray 3) +
          ((bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 0) +
            2 * (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 2) +
            (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray 4) + 2 * a₂ + a₄) *
            w.1.ofLp (bl1F1Ray 4) := by rw [hw0, hw2]; ring
    _ = (d 1 + d 2) * w.1.ofLp (bl1F1Ray 1) + (d 0 + d 2 + d 3) * w.1.ofLp (bl1F1Ray 3) +
          (d 0 + 2 * d 2 + d 4) * w.1.ofLp (bl1F1Ray 4) := by rw [hg1_r, hg3_r, hg4_r]
    _ = ∑ k : Fin 5, d k * w.1.ofLp (bl1F1Ray k) := by rw [Fin.sum_univ_five, hw0, hw2]; ring
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ hd_zero k

private theorem bl1F1_vec_eq_iff {u v : OneParamEuclidean bl1F1Fan}
    (h : ∀ k : Fin 5, u.1.ofLp (bl1F1Ray k) = v.1.ofLp (bl1F1Ray k)) : u = v :=
  oneParamEuclidean_ext fun ρ ↦ by obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ; exact h k

private lemma bl1F1_proj_eval {Z : Finset (Fin 5)} (hZ : Z ∈ bl1F1UnstableList5)
    (b₀ b₁ b₂ b₃ b₄ : Bool)
    (hb : decide ((0 : Fin 5) ∈ Z) = b₀ ∧ decide ((1 : Fin 5) ∈ Z) = b₁ ∧
      decide ((2 : Fin 5) ∈ Z) = b₂ ∧ decide ((3 : Fin 5) ∈ Z) = b₃ ∧
      decide ((4 : Fin 5) ∈ Z) = b₄) (a₂ a₃ a₄ : ℝ) (f : Fin 5 → ℝ)
    (hf : ∀ k : Fin 5, ((bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ k 0 : ℝ) / 60) * a₂ +
      ((bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ k 1 : ℝ) / 60) * a₃ +
      ((bl1F1ProjCoeff60 b₀ b₁ b₂ b₃ b₄ k 2 : ℝ) / 60) * a₄ = f k) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
      (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) = f k := by
  rw [bl1F1_neg_orthProj_eq_projVec hZ a₂ a₃ a₄, bl1F1ProjVec_ofLp, ← hf k]
  simp [bl1F1ProjCoeffQ, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]

/-- Formula 1 (`-χ_D^*`, `main.tex` lines 2189–2194). -/
theorem bl1F1_neg_orthProj_empty (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan ∅)
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/4 * a₂ - 1/3 * a₃ - 1/12 * a₄, -1/4 * a₂ + 1/4 * a₄, -3/4 * a₂ - 1/4 * a₄,
        -2/3 * a₃ + 1/3 * a₄, -1/4 * a₂ + 1/3 * a₃ - 5/12 * a₄] k := by
  rw [show (∅ : Finset bl1F1Fan.Ray) = (∅ : Finset (Fin 5)).image bl1F1Ray by simp]
  refine bl1F1_proj_eval (by decide) false false false false false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3] <;> ring

/-- Formula 2 (`-Proj_{W_0} χ_D^*`, `main.tex` lines 2196–2202). -/
theorem bl1F1_neg_orthProj_0 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({0} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![0, -2/5 * a₂ - 1/5 * a₃ + 1/5 * a₄, -3/5 * a₂ + 1/5 * a₃ - 1/5 * a₄,
        1/5 * a₂ - 2/5 * a₃ + 2/5 * a₄, -1/5 * a₂ + 2/5 * a₃ - 2/5 * a₄] k := by
  refine bl1F1_proj_eval (by decide) true false false false false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3] <;> ring

/-- Formula 3 (`-Proj_{W_1} χ_D^*`, `main.tex` lines 2204–2209). -/
theorem bl1F1_neg_orthProj_1 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/3 * a₂ - 1/3 * a₃, 0, -2/3 * a₂ - 1/3 * a₄, -2/3 * a₃ + 1/3 * a₄,
        -1/3 * a₂ + 1/3 * a₃ - 1/3 * a₄] k := by
  refine bl1F1_proj_eval (by decide) false true false false false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3] <;> ring

/-- Formula 4 (`-Proj_{W_2} χ_D^*`, `main.tex` lines 2211–2216). -/
theorem bl1F1_neg_orthProj_2 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({2} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/3 * a₃, 1/3 * a₄, 0, -2/3 * a₃ + 1/3 * a₄, 1/3 * a₃ - 1/3 * a₄] k := by
  refine bl1F1_proj_eval (by decide) false false true false false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3]; ring

/-- Formula 5 (`-Proj_{W_3} χ_D^*`, `main.tex` lines 2218–2223). -/
theorem bl1F1_neg_orthProj_3 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({3} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/4 * a₂ - 1/4 * a₄, -1/4 * a₂ + 1/4 * a₄, -3/4 * a₂ - 1/4 * a₄, 0,
        -1/4 * a₂ - 1/4 * a₄] k := by
  refine bl1F1_proj_eval (by decide) false false false true false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3] <;> ring

/-- Formula 6 (`-Proj_{W_4} χ_D^*`, `main.tex` lines 2224–2229). -/
theorem bl1F1_neg_orthProj_4 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({4} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/5 * a₂ - 2/5 * a₃, -2/5 * a₂ + 1/5 * a₃, -3/5 * a₂ - 1/5 * a₃,
        -1/5 * a₂ - 2/5 * a₃, 0] k := by
  refine bl1F1_proj_eval (by decide) false false false false true (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3] <;> ring

/-- Formula 7 (`-Proj_{W_{14}} χ_D^*`, `main.tex` lines 2230–2237). -/
theorem bl1F1_neg_orthProj_14 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({1, 4} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/3 * a₂ - 1/3 * a₃, 0, -1/3 * a₂ - 1/3 * a₃, -1/3 * a₂ - 1/3 * a₃, 0] k := by
  refine bl1F1_proj_eval (by decide) false true false false true (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3] <;> ring

/-- Formula 8 (`-Proj_{W_{01}} χ_D^*`, `main.tex` lines 2238–2245). -/
theorem bl1F1_neg_orthProj_01 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({0, 1} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![0, 0, -1/3 * a₂ + 1/3 * a₃ - 1/3 * a₄, 1/3 * a₂ - 1/3 * a₃ + 1/3 * a₄,
        -1/3 * a₂ + 1/3 * a₃ - 1/3 * a₄] k := by
  refine bl1F1_proj_eval (by decide) true true false false false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3] <;> ring

/-- Formula 9 (`-Proj_{W_{12}} χ_D^*`, `main.tex` lines 2246–2253). -/
theorem bl1F1_neg_orthProj_12 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({1, 2} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/3 * a₃ + 1/6 * a₄, 0, 0, -2/3 * a₃ + 1/3 * a₄, 1/3 * a₃ - 1/6 * a₄] k := by
  refine bl1F1_proj_eval (by decide) false true true false false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3]; ring

/-- Formula 10 (`-Proj_{W_{13}} χ_D^*`, `main.tex` lines 2254–2261). -/
theorem bl1F1_neg_orthProj_13 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({1, 3} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/3 * a₂ - 1/6 * a₄, 0, -2/3 * a₂ - 1/3 * a₄, 0, -1/3 * a₂ - 1/6 * a₄] k := by
  refine bl1F1_proj_eval (by decide) false true false true false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3] <;> ring

/-- Formula 11 (`-Proj_{W_{23}} χ_D^*`, `main.tex` lines 2262–2269; correcting printed `1/3*a` at
line 2264 to `1/3*a₄`). -/
theorem bl1F1_neg_orthProj_23 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({2, 3} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/6 * a₄, 1/3 * a₄, 0, 0, -1/6 * a₄] k := by
  refine bl1F1_proj_eval (by decide) false false true true false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3]

/-- Equality of the 1D state subspaces `W_{03} = W_{04} = W_{34} = W_{034}`. -/
theorem bl1F1_toricStateSubspace_034_eq :
    toricStateSubspace bl1F1Fan (({0, 3} : Finset (Fin 5)).image bl1F1Ray) =
      toricStateSubspace bl1F1Fan (({0, 3, 4} : Finset (Fin 5)).image bl1F1Ray) ∧
    toricStateSubspace bl1F1Fan (({0, 4} : Finset (Fin 5)).image bl1F1Ray) =
      toricStateSubspace bl1F1Fan (({0, 3, 4} : Finset (Fin 5)).image bl1F1Ray) ∧
    toricStateSubspace bl1F1Fan (({3, 4} : Finset (Fin 5)).image bl1F1Ray) =
      toricStateSubspace bl1F1Fan (({0, 3, 4} : Finset (Fin 5)).image bl1F1Ray) := by
  have hmk (Z : Finset (Fin 5)) (hZ : ∀ w : OneParamEuclidean bl1F1Fan,
      w ∈ toricStateSubspace bl1F1Fan (Z.image bl1F1Ray) →
      w.1.ofLp (bl1F1Ray 0) = 0 ∧ w.1.ofLp (bl1F1Ray 3) = 0 ∧ w.1.ofLp (bl1F1Ray 4) = 0)
      (hsub : Z ⊆ {0, 3, 4}) :
      toricStateSubspace bl1F1Fan (Z.image bl1F1Ray) =
        toricStateSubspace bl1F1Fan (({0, 3, 4} : Finset (Fin 5)).image bl1F1Ray) := by
    refine le_antisymm (fun w hw ↦ ?_)
      (toricStateSubspace_antitone (Finset.image_subset_image hsub))
    rw [mem_toricStateSubspace_iff]
    intro ρ hρ; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨h0, h3, h4⟩ := hZ w hw
    fin_cases k <;> simp_all
  refine ⟨hmk {0, 3} (fun w hw ↦ ?_) (by decide), hmk {0, 4} (fun w hw ↦ ?_) (by decide),
      hmk {3, 4} (fun w hw ↦ ?_) (by decide)⟩
  · have hw0 := (mem_oneParamEuclidean_bl1F1_rel w).1
    have h0 := mem_toricStateSubspace_iff.mp hw (bl1F1Ray 0) (Finset.mem_image_of_mem _ (by decide))
    have h3 := mem_toricStateSubspace_iff.mp hw (bl1F1Ray 3) (Finset.mem_image_of_mem _ (by decide))
    exact ⟨h0, h3, by linarith⟩
  · have hw0 := (mem_oneParamEuclidean_bl1F1_rel w).1
    have h0 := mem_toricStateSubspace_iff.mp hw (bl1F1Ray 0) (Finset.mem_image_of_mem _ (by decide))
    have h4 := mem_toricStateSubspace_iff.mp hw (bl1F1Ray 4) (Finset.mem_image_of_mem _ (by decide))
    exact ⟨h0, by linarith, h4⟩
  · have hw0 := (mem_oneParamEuclidean_bl1F1_rel w).1
    have h3 := mem_toricStateSubspace_iff.mp hw (bl1F1Ray 3) (Finset.mem_image_of_mem _ (by decide))
    have h4 := mem_toricStateSubspace_iff.mp hw (bl1F1Ray 4) (Finset.mem_image_of_mem _ (by decide))
    exact ⟨by linarith, h3, h4⟩

/-- Formula 12 (`-Proj_{W_{03}} = -Proj_{W_{04}} = -Proj_{W_{34}} = -Proj_{W_{034}}`,
`main.tex` lines 2271–2277). -/
theorem bl1F1_neg_orthProj_034 (Z : Finset (Fin 5))
    (hZ : Z ∈ ({ {0, 3}, {0, 4}, {3, 4}, {0, 3, 4} } : Finset (Finset (Fin 5))))
    (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![0, -1/2 * a₂, -1/2 * a₂, 0, 0] k := by
  have hmem : Z ∈ bl1F1UnstableList5 :=
    (by decide : ∀ T ∈ ({ {0, 3}, {0, 4}, {3, 4}, {0, 3, 4} } : Finset (Finset (Fin 5))),
      T ∈ bl1F1UnstableList5) Z hZ
  have hc : ∀ j : Fin 5, (bl1F1ProjCoeffQ Z j 0 : ℝ) * a₂ + (bl1F1ProjCoeffQ Z j 1 : ℝ) * a₃ +
      (bl1F1ProjCoeffQ Z j 2 : ℝ) * a₄ = ![0, -1/2 * a₂, -1/2 * a₂, 0, 0] j := by
    have hd : ∀ T ∈ ({ {0, 3}, {0, 4}, {3, 4}, {0, 3, 4} } : Finset (Finset (Fin 5))),
        ∀ j m, bl1F1ProjCoeff60 (0 ∈ T) (1 ∈ T) (2 ∈ T) (3 ∈ T) (4 ∈ T) j m =
        mat5 (vec3 0 0 0) (vec3 (-30) 0 0) (vec3 (-30) 0 0) (vec3 0 0 0) (vec3 0 0 0) j m := by
      decide
    intro j
    have h0 := hd Z hZ j 0; have h1 := hd Z hZ j 1; have h2 := hd Z hZ j 2
    simp only [bl1F1ProjCoeffQ, h0, h1, h2]
    fin_cases j <;> norm_num [mat5, vec3]
  rw [bl1F1_neg_orthProj_eq_projVec hmem a₂ a₃ a₄, bl1F1ProjVec_ofLp, hc k]

/-- Formula 13 (`-Proj_{W_{24}} χ_D^*`, `main.tex` lines 2278–2284). -/
theorem bl1F1_neg_orthProj_24 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({2, 4} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![-1/3 * a₃, 1/3 * a₃, 0, -1/3 * a₃, 0] k := by
  refine bl1F1_proj_eval (by decide) false false true false true (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3]

/-- Formula 14 (`-Proj_{W_{02}} χ_D^*`, `main.tex` lines 2285–2291). -/
theorem bl1F1_neg_orthProj_02 (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (-orthProj (toricStateSubspace bl1F1Fan (({0, 2} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      ![0, -1/3 * a₃ + 1/3 * a₄, 0, -1/3 * a₃ + 1/3 * a₄, 1/3 * a₃ - 1/3 * a₄] k := by
  refine bl1F1_proj_eval (by decide) true false true false false (by decide) a₂ a₃ a₄ _
    (fun j ↦ ?_) k
  fin_cases j <;> norm_num [bl1F1ProjCoeff60, mat5, vec3]; ring

/-- The four zero state subspaces `W_Z = ⊥` (`{1,2,4}`, `{1,2,3}`, `{0,2,4}`, `{0,1,3}`,
`main.tex` line 2293). -/
theorem bl1F1_toricStateSubspace_eq_bot (Z : Finset (Fin 5))
    (hZ : Z ∈ ({ {1, 2, 4}, {1, 2, 3}, {0, 2, 4}, {0, 1, 3} } : Finset (Finset (Fin 5)))) :
    toricStateSubspace bl1F1Fan (Z.image bl1F1Ray) = ⊥ := by
  rw [eq_bot_iff]; intro w hw
  have ⟨hw0, hw2⟩ := mem_oneParamEuclidean_bl1F1_rel w
  have h (k : Fin 5) (hk : k ∈ Z) : w.1.ofLp (bl1F1Ray k) = 0 :=
    mem_toricStateSubspace_iff.mp hw _ (Finset.mem_image_of_mem bl1F1Ray hk)
  rw [Submodule.mem_bot]; refine bl1F1_vec_eq_iff fun k ↦ ?_
  have hall : w.1.ofLp (bl1F1Ray 0) = 0 ∧ w.1.ofLp (bl1F1Ray 1) = 0 ∧
      w.1.ofLp (bl1F1Ray 2) = 0 ∧ w.1.ofLp (bl1F1Ray 3) = 0 ∧ w.1.ofLp (bl1F1Ray 4) = 0 := by
    rcases Finset.mem_insert.mp hZ with rfl | hZ
    · have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h4 := h 4 (by decide)
      exact ⟨by linarith, h1, h2, by linarith, h4⟩
    · rcases Finset.mem_insert.mp hZ with rfl | hZ
      · have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
        exact ⟨by linarith, h1, h2, h3, by linarith⟩
      · rcases Finset.mem_insert.mp hZ with rfl | hZ
        · have h0 := h 0 (by decide); have h2 := h 2 (by decide); have h4 := h 4 (by decide)
          exact ⟨h0, by linarith, h2, by linarith, h4⟩
        · rw [Finset.mem_singleton.mp hZ] at h
          have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h3 := h 3 (by decide)
          exact ⟨h0, h1, by linarith, h3, by linarith⟩
  fin_cases k <;> simp [hall]

end Projections

end Papers.arxiv_2102_02686
