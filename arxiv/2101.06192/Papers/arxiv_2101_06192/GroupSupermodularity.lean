module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Eugenio
   Angriman, Maria Predari, Henning Meyerhenke, "New Approximation Algorithms for Forest
   Closeness Centrality -- for Individual Vertices and Vertex Groups", arXiv:2101.06192,
   https://arxiv.org/abs/2101.06192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import Papers.arxiv_2101_06192.ForestResistance

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supermodularity and Greedy Approximation for Group Forest Closeness (Section 5.2)

This module proves the rank-1 Schur-complement inverse update underlying Algorithm 2
(`algo:li-greedy`, `main.tex:851-870`), strict monotonicity and supermodularity of group forest
farness (**Lemma 2**, `main.tex:833-836`), and the `(1 - k / (e (k - 1)))` greedy approximation
guarantee (**Corollary 3**, `main.tex:844-849`) via `Cslib.Algorithms.Lean.Submodular`.

## Main definitions

- `WeightedGraph.groupForestGain`: the monotone submodular marginal-reduction objective
  `g(A) = ρ({v₀}) - ρ(insert v₀ A)` initialized at a seed vertex `v₀`.
- `WeightedGraph.greedyGroup`: greedy selection of size `k` starting from `v₀` and running `k - 1`
  greedy steps on `V \ {v₀}` (`algo:li-greedy`, correcting the `|S| ≤ k` loop-condition off-by-one
  at `main.tex:860`).

## Main results

- `WeightedGraph.groupLaplacianSub_inv_insert`: exact rank-1 inverse update (Algorithm 2 Line 9,
  `main.tex:862-864`):
  `((L_⋆)_{-(S ∪ {u})})⁻¹ = (M - (M e_u e_uᵀ M) / M[u, u])_{-{u}}`.
- `WeightedGraph.groupForestFarness_sub_insert`: exact marginal farness reduction (Algorithm 2
  Line 8, `main.tex:861`):
  `ρ(S) - ρ(S ∪ {u}) = ‖M e_u‖₂² / M[u, u] > 0`.
- `WeightedGraph.groupForestFarness_strictAnti`, `WeightedGraph.groupForestFarness_anti`,
  `WeightedGraph.groupForestFarness_supermodular_step`,
  `WeightedGraph.groupForestFarness_supermodular`: **Lemma 2** (`main.tex:833-836`): `ρ(·)` is
  monotonically non-increasing (in fact strictly decreasing) and supermodular on nonempty vertex
  sets.
- `WeightedGraph.isSubmodular_groupForestGain`, `WeightedGraph.monotone_groupForestGain`:
  `groupForestGain` is nonnegative, monotone, and submodular (`Cslib.Algorithms.Lean.Submodular`).
- `WeightedGraph.greedyGroup_approx`, `WeightedGraph.corollary3_greedy_groupForestFarness`:
  **Corollary 3** (`main.tex:844-849`):
  `ρ({v₀}) - ρ(S) ≥ (1 - k / (e * (k - 1))) * (ρ({v₀}) - ρ(S_opt))`.
-/

public section

open Finset Matrix Cslib.Algorithms.Lean.Submodular

namespace Papers.arxiv_2101_06192

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Rank-1 Schur-Complement Inverse Update (Algorithm 2 Lines 8–9) -/

/-- Inclusion of remaining augmented vertices `{x // x ∉ (insert u S).image some}` into
`{x // x ∉ S.image some}`. -/
def embedInsertSub {S : Finset V} {u : V}
    (x : {x : Option V // x ∉ (insert u S).image some}) :
    {x : Option V // x ∉ S.image some} :=
  ⟨x.1, fun h ↦ x.2 (Finset.image_subset_image (Finset.subset_insert u S) h)⟩

omit [Fintype V] in
private theorem embedInsertSub_injective {S : Finset V} {u : V} :
    Function.Injective (embedInsertSub (S := S) (u := u)) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : {x : Option V // x ∉ S.image some} ↦ z.1) h)

omit [Fintype V] in
private theorem embedInsertSub_ne_some {S : Finset V} {u : V} (hu : u ∉ S)
    (x : {x : Option V // x ∉ (insert u S).image some}) :
    embedInsertSub x ≠ ⟨some u, by simpa using hu⟩ := by
  intro h
  have hx : x.1 = some u := congrArg Subtype.val h
  exact x.2 (hx ▸ Finset.mem_image_of_mem some (Finset.mem_insert_self u S))

private theorem sum_sub_insert_split {S : Finset V} {u : V} (hu : u ∉ S)
    (f : {x : Option V // x ∉ S.image some} → ℝ) :
    (∑ z : {x : Option V // x ∉ S.image some}, f z) =
      f ⟨some u, by simpa using hu⟩ +
        ∑ z : {x : Option V // x ∉ (insert u S).image some}, f (embedInsertSub z) := by
  set u' : {x : Option V // x ∉ S.image some} := ⟨some u, by simpa using hu⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u')]
  congr 1
  refine (Finset.sum_bij
    (fun (z : {x : Option V // x ∉ (insert u S).image some}) _ ↦ embedInsertSub z)
    (fun z _ ↦ Finset.mem_erase.mpr ⟨embedInsertSub_ne_some hu z, Finset.mem_univ _⟩)
    (fun z₁ _ z₂ _ h ↦ embedInsertSub_injective h)
    (fun z hz ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  have hzne : z ≠ u' := (Finset.mem_erase.mp hz).1
  have hz_not : z.1 ∉ (insert u S).image some := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hw, hweq⟩
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · exact hzne (Subtype.ext hweq.symm)
    · exact z.2 (hweq ▸ Finset.mem_image_of_mem some hwS)
  exact ⟨⟨z.1, hz_not⟩, Finset.mem_univ _, Subtype.ext rfl⟩

/-- **Rank-1 inverse update (Algorithm 2 Line 9, `main.tex:862-864`)**:
for any nonempty `S ⊆ V` and `u ∉ S`, letting `M = (L_⋆)_{-S}⁻¹`, the inverse of
`(L_⋆)_{-(S ∪ {u})}` is obtained by one rank-1 Schur update:
`((L_⋆)_{-(S ∪ {u})})⁻¹[x, y] = M[x, y] - M[x, u] * M[u, y] / M[u, u]`. -/
theorem groupLaplacianSub_inv_insert (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {S : Finset V} (hS : S.Nonempty) {u : V} (hu : u ∉ S)
    (x y : {x : Option V // x ∉ (insert u S).image some}) :
    let M := (G.groupLaplacianSub α hα S)⁻¹
    let u' : {x : Option V // x ∉ S.image some} := ⟨some u, by simpa using hu⟩
    (G.groupLaplacianSub α hα (insert u S))⁻¹ x y =
      M (embedInsertSub x) (embedInsertSub y) -
        M (embedInsertSub x) u' * M u' (embedInsertSub y) / M u' u' := by
  intro M u'
  have hM_pd : M.PosDef := (G.posDef_groupLaplacianSub α hα hS).inv
  have hdiag_pos : 0 < M u' u' := hM_pd.diag_pos
  have hS_unit := G.isUnit_groupLaplacianSub α hα hS
  have hSu_unit := G.isUnit_groupLaplacianSub α hα (Finset.insert_nonempty u S)
  let Q : Matrix {x : Option V // x ∉ (insert u S).image some}
      {x : Option V // x ∉ (insert u S).image some} ℝ :=
    Matrix.of fun a b ↦
      M (embedInsertSub a) (embedInsertSub b) -
        M (embedInsertSub a) u' * M u' (embedInsertSub b) / M u' u'
  have hmul : G.groupLaplacianSub α hα (insert u S) * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    let f : {z : Option V // z ∉ S.image some} → ℝ := fun z ↦
      G.groupLaplacianSub α hα S (embedInsertSub a) z *
        (M z (embedInsertSub b) - M z u' * M u' (embedInsertSub b) / M u' u')
    have hf_u' : f u' = 0 := by
      dsimp only [f]
      rw [mul_div_cancel_left₀ _ hdiag_pos.ne', sub_self, mul_zero]
    have hsplit := sum_sub_insert_split hu f
    rw [hf_u', zero_add] at hsplit
    have hterm : ∑ z : {z : Option V // z ∉ (insert u S).image some},
          G.groupLaplacianSub α hα (insert u S) a z * Q z b =
        ∑ z : {z : Option V // z ∉ S.image some}, f z := by
      rw [hsplit]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [f, Q, groupLaplacianSub_eq, embedInsertSub]
    rw [hterm]
    dsimp only [f]
    have hLS_M : G.groupLaplacianSub α hα S * M = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hS_unit)
    have h1 : ∑ z : {z : Option V // z ∉ S.image some},
          G.groupLaplacianSub α hα S (embedInsertSub a) z * M z (embedInsertSub b) =
        if a = b then 1 else 0 := by
      have h := congr_fun (congr_fun hLS_M (embedInsertSub a)) (embedInsertSub b)
      simp only [Matrix.mul_apply, Matrix.one_apply] at h
      rw [h]
      by_cases hab : a = b
      · subst hab; simp
      · have hab' : embedInsertSub a ≠ embedInsertSub b := fun heq ↦
          hab (embedInsertSub_injective heq)
        simp [hab, hab']
    have h2 : ∑ z : {z : Option V // z ∉ S.image some},
          G.groupLaplacianSub α hα S (embedInsertSub a) z * M z u' = 0 := by
      have h := congr_fun (congr_fun hLS_M (embedInsertSub a)) u'
      have hne : embedInsertSub a ≠ u' := embedInsertSub_ne_some hu a
      simp only [Matrix.mul_apply, Matrix.one_apply, hne, ite_false] at h
      exact h
    have hexpand : ∑ z : {z : Option V // z ∉ S.image some},
          G.groupLaplacianSub α hα S (embedInsertSub a) z *
            (M z (embedInsertSub b) - M z u' * M u' (embedInsertSub b) / M u' u') =
        (∑ z, G.groupLaplacianSub α hα S (embedInsertSub a) z * M z (embedInsertSub b)) -
          (∑ z, G.groupLaplacianSub α hα S (embedInsertSub a) z * M z u') *
            (M u' (embedInsertSub b) / M u' u') := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hexpand, h1, h2, zero_mul, sub_zero]
  have hQeq : (G.groupLaplacianSub α hα (insert u S))⁻¹ = Q := by
    calc
      (G.groupLaplacianSub α hα (insert u S))⁻¹
          = (G.groupLaplacianSub α hα (insert u S))⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (G.groupLaplacianSub α hα (insert u S))⁻¹ *
            (G.groupLaplacianSub α hα (insert u S) * Q) := by rw [hmul]
      _ = ((G.groupLaplacianSub α hα (insert u S))⁻¹ *
            G.groupLaplacianSub α hα (insert u S)) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Q := by
            rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hSu_unit)]
      _ = Q := Matrix.one_mul _
  rw [hQeq]
  rfl

/-- **Exact marginal reduction formula (Algorithm 2 Line 8, `main.tex:861`)**:
`ρ(S) - ρ(S ∪ {u}) = (∑_z M[z, u]²) / M[u, u] = ((M e_u)ᵀ (M e_u)) / (e_uᵀ M e_u)`. -/
theorem groupForestFarness_sub_insert (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {S : Finset V} (hS : S.Nonempty) {u : V} (hu : u ∉ S) :
    let M := (G.groupLaplacianSub α hα S)⁻¹
    let u' : {x : Option V // x ∉ S.image some} := ⟨some u, by simpa using hu⟩
    G.groupForestFarness α hα S - G.groupForestFarness α hα (insert u S) =
      (∑ z : {x : Option V // x ∉ S.image some}, (M z u') ^ 2) / M u' u' := by
  intro M u'
  have hM_pd : M.PosDef := (G.posDef_groupLaplacianSub α hα hS).inv
  have hM_symm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM_pd.isHermitian
  have hdiag_pos : 0 < M u' u' := hM_pd.diag_pos
  rw [groupForestFarness_eq_trace, groupForestFarness_eq_trace]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_sub_insert_split hu (fun z ↦ M z z), sum_sub_insert_split hu (fun z ↦ (M z u') ^ 2)]
  have hupd : ∑ z : {x : Option V // x ∉ (insert u S).image some},
        (G.groupLaplacianSub α hα (insert u S))⁻¹ z z =
      (∑ z : {x : Option V // x ∉ (insert u S).image some},
        M (embedInsertSub z) (embedInsertSub z)) -
      (∑ z : {x : Option V // x ∉ (insert u S).image some},
        (M (embedInsertSub z) u') ^ 2) / M u' u' := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [G.groupLaplacianSub_inv_insert hα hS hu z z]
    change M (embedInsertSub z) (embedInsertSub z) -
        M (embedInsertSub z) u' * M u' (embedInsertSub z) / M u' u' =
      M (embedInsertSub z) (embedInsertSub z) - (M (embedInsertSub z) u') ^ 2 / M u' u'
    rw [hM_symm.apply u' (embedInsertSub z)]
    ring
  rw [hupd]
  field_simp [hdiag_pos.ne']
  ring

/-- Quadratic-form version of `groupForestFarness_sub_insert` matching Algorithm 2 Line 8
(`main.tex:861`): `ρ(S) - ρ(S ∪ {u}) = ((M e_u)ᵀ (M e_u)) / (e_uᵀ M e_u)`. -/
theorem groupForestFarness_sub_insert_eq_quad (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {S : Finset V} (hS : S.Nonempty) {u : V} (hu : u ∉ S) :
    let M := (G.groupLaplacianSub α hα S)⁻¹
    let u' : {x : Option V // x ∉ S.image some} := ⟨some u, by simpa using hu⟩
    G.groupForestFarness α hα S - G.groupForestFarness α hα (insert u S) =
      ((M *ᵥ Pi.single u' (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single u' (1 : ℝ))) /
        (Pi.single u' (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single u' (1 : ℝ))) := by
  intro M u'
  rw [G.groupForestFarness_sub_insert hα hS hu]
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, dotProduct, Matrix.col_apply,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sq]
  rfl

/-! ### 2. Lemma 2: Monotonicity and Supermodularity (`main.tex:833-836`) -/

/-- **Lemma 2 (strict monotonicity)**: inserting any new vertex `u ∉ S` into a nonempty set `S`
strictly decreases `groupForestFarness`. -/
theorem groupForestFarness_insert_lt (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {S : Finset V} (hS : S.Nonempty) {u : V} (hu : u ∉ S) :
    G.groupForestFarness α hα (insert u S) < G.groupForestFarness α hα S := by
  set M := (G.groupLaplacianSub α hα S)⁻¹
  set u' : {x : Option V // x ∉ S.image some} := ⟨some u, by simpa using hu⟩
  have hdiag_pos : 0 < M u' u' := (G.posDef_groupLaplacianSub α hα hS).inv.diag_pos
  have hdrop := G.groupForestFarness_sub_insert hα hS hu
  have hsum_pos : 0 < ∑ z : {x : Option V // x ∉ S.image some}, (M z u') ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hdiag_pos)
      (Finset.single_le_sum (fun z _ ↦ sq_nonneg (M z u')) (Finset.mem_univ u'))
  have hpos : 0 < (∑ z : {x : Option V // x ∉ S.image some}, (M z u') ^ 2) / M u' u' :=
    div_pos hsum_pos hdiag_pos
  linarith

/-- **Lemma 2 (part 1, non-increasing)**: for nonempty `S₁ ⊆ S₂`, `ρ(S₂) ≤ ρ(S₁)`. -/
theorem groupForestFarness_anti (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {S₁ S₂ : Finset V} (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) :
    G.groupForestFarness α hα S₂ ≤ G.groupForestFarness α hα S₁ := by
  have hdiff : S₁ ∪ (S₂ \ S₁) = S₂ := Finset.union_sdiff_of_subset hsub
  rw [← hdiff]
  generalize hD : S₂ \ S₁ = D
  clear hdiff hsub hD S₂
  induction D using Finset.induction_on with
  | empty => simp
  | @insert u D' huD' ih =>
    rw [Finset.union_insert]
    by_cases hu : u ∈ S₁ ∪ D'
    · rw [Finset.insert_eq_of_mem hu]; exact ih
    · exact (G.groupForestFarness_insert_lt hα (hS₁.mono Finset.subset_union_left) hu).le.trans ih

/-- **Lemma 2 (part 2, 1-step supermodularity / diminishing returns)**: for any nonempty `S ⊆ V`
and distinct `u, w ∉ S`,
`ρ(insert w S) - ρ(insert u (insert w S)) ≤ ρ(S) - ρ(insert u S)`. -/
theorem groupForestFarness_supermodular_step (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {S : Finset V} (hS : S.Nonempty) {u w : V} (hu : u ∉ S) (hw : w ∉ S) (huw : u ≠ w) :
    G.groupForestFarness α hα (insert w S) -
        G.groupForestFarness α hα (insert u (insert w S)) ≤
      G.groupForestFarness α hα S - G.groupForestFarness α hα (insert u S) := by
  have huw_not : u ∉ insert w S := by simp [hu, huw]
  have hwu_not : w ∉ insert u S := by simp [hw, huw.symm]
  set M := (G.groupLaplacianSub α hα S)⁻¹
  set Mw := (G.groupLaplacianSub α hα (insert w S))⁻¹
  set Mu := (G.groupLaplacianSub α hα (insert u S))⁻¹
  set u' : {x : Option V // x ∉ S.image some} := ⟨some u, by simpa using hu⟩
  set w' : {x : Option V // x ∉ S.image some} := ⟨some w, by simpa using hw⟩
  set u_w : {x : Option V // x ∉ (insert w S).image some} := ⟨some u, by simpa using huw_not⟩
  set w_u : {x : Option V // x ∉ (insert u S).image some} := ⟨some w, by simpa using hwu_not⟩
  have hM_pd : M.PosDef := (G.posDef_groupLaplacianSub α hα hS).inv
  have hM_symm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM_pd.isHermitian
  have hMw_pd : Mw.PosDef := (G.posDef_groupLaplacianSub α hα (Finset.insert_nonempty w S)).inv
  set a : ℝ := M u' u'
  set b : ℝ := M w' w'
  set c : ℝ := M u' w'
  have ha_pos : 0 < a := hM_pd.diag_pos
  have hb_pos : 0 < b := hM_pd.diag_pos
  have hM_nn : ∀ x y, 0 ≤ M x y := fun x y ↦ by
    change 0 ≤ (G.groupLaplacianSub α hα S)⁻¹ x y
    rw [groupLaplacianSub_eq]
    exact (G.augmentedGraph α hα).laplacianSub_inv_entry_nonneg (G.augmentedGraph_connected α hα)
      (hS.image some) x y
  have hMw_nn : ∀ x y, 0 ≤ Mw x y := fun x y ↦ by
    change 0 ≤ (G.groupLaplacianSub α hα (insert w S))⁻¹ x y
    rw [groupLaplacianSub_eq]
    exact (G.augmentedGraph α hα).laplacianSub_inv_entry_nonneg (G.augmentedGraph_connected α hα)
      ((Finset.insert_nonempty w S).image some) x y
  have hMu_nn : ∀ x y, 0 ≤ Mu x y := fun x y ↦ by
    change 0 ≤ (G.groupLaplacianSub α hα (insert u S))⁻¹ x y
    rw [groupLaplacianSub_eq]
    exact (G.augmentedGraph α hα).laplacianSub_inv_entry_nonneg (G.augmentedGraph_connected α hα)
      ((Finset.insert_nonempty u S).image some) x y
  have hc_nn : 0 ≤ c := hM_nn u' w'
  have hc_symm : M w' u' = c := hM_symm.apply u' w'
  have hMw_diag : Mw u_w u_w = (a * b - c ^ 2) / b := by
    have h := G.groupLaplacianSub_inv_insert hα hS hw u_w u_w
    change Mw u_w u_w = a - c * M w' u' / b at h
    rw [h, hc_symm]
    field_simp [hb_pos.ne']
  have hab_c2_pos : 0 < a * b - c ^ 2 := by
    have hdiag_w : 0 < Mw u_w u_w := hMw_pd.diag_pos
    rw [hMw_diag] at hdiag_w
    exact (div_pos_iff_of_pos_right hb_pos).mp hdiag_w
  rw [G.groupForestFarness_sub_insert hα (Finset.insert_nonempty w S) huw_not,
    G.groupForestFarness_sub_insert hα hS hu]
  change (∑ z, (Mw z u_w) ^ 2) / Mw u_w u_w ≤ (∑ z, (M z u') ^ 2) / a
  rw [sum_sub_insert_split hw (fun z ↦ (M z u') ^ 2), add_div, Finset.sum_div, Finset.sum_div]
  have hfirst_nn : 0 ≤ (M w' u') ^ 2 / a := div_nonneg (sq_nonneg _) ha_pos.le
  suffices hterm : ∀ x : {x : Option V // x ∉ (insert w S).image some},
      (Mw x u_w) ^ 2 / Mw u_w u_w ≤ (M (embedInsertSub x) u') ^ 2 / a by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
    linarith
  intro x
  set p : ℝ := M (embedInsertSub x) u'
  set q : ℝ := M (embedInsertSub x) w'
  have hp_nn : 0 ≤ p := hM_nn (embedInsertSub x) u'
  have hq_nn : 0 ≤ q := hM_nn (embedInsertSub x) w'
  have hMwx : Mw x u_w = (b * p - c * q) / b := by
    have h := G.groupLaplacianSub_inv_insert hα hS hw x u_w
    change Mw x u_w = p - q * M w' u' / b at h
    rw [h, hc_symm]
    field_simp [hb_pos.ne']
  have hbp_cq_nn : 0 ≤ b * p - c * q := by
    have hnn : 0 ≤ Mw x u_w := hMw_nn x u_w
    rw [hMwx] at hnn
    exact (div_nonneg_iff.mp hnn).elim (fun h ↦ h.1) (fun h ↦ False.elim (not_lt_of_ge h.2 hb_pos))
  have haq_cp_nn : 0 ≤ a * q - c * p := by
    by_cases hxu : x.1 = some u
    · have hx_eq : embedInsertSub x = u' := Subtype.ext hxu
      have hp_eq : p = a := by simp [p, hx_eq, a]
      have hq_eq : q = c := by simp [q, hx_eq, c]
      rw [hp_eq, hq_eq]; ring_nf; exact le_rfl
    · have hx_not_uS : x.1 ∉ (insert u S).image some := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact hxu hveq.symm
        · exact x.2 (hveq ▸ Finset.mem_image_of_mem some (Finset.mem_insert_of_mem hvS))
      let x_u : {z : Option V // z ∉ (insert u S).image some} := ⟨x.1, hx_not_uS⟩
      have hMux : Mu x_u w_u = (a * q - c * p) / a := by
        have h := G.groupLaplacianSub_inv_insert hα hS hu x_u w_u
        have hemb : embedInsertSub x_u = embedInsertSub x := Subtype.ext rfl
        change Mu x_u w_u = M (embedInsertSub x_u) w' -
          M (embedInsertSub x_u) u' * M u' w' / M u' u' at h
        rw [hemb] at h
        change Mu x_u w_u = q - p * c / a at h
        rw [h]
        field_simp [ha_pos.ne']
      have hnn : 0 ≤ Mu x_u w_u := hMu_nn x_u w_u
      rw [hMux] at hnn
      exact (div_nonneg_iff.mp hnn).elim (fun h ↦ h.1)
        (fun h ↦ False.elim (not_lt_of_ge h.2 ha_pos))
  rw [hMwx, hMw_diag]
  have hden1 : 0 < (a * b - c ^ 2) / b := div_pos hab_c2_pos hb_pos
  rw [div_le_div_iff₀ hden1 ha_pos]
  have hid : p ^ 2 * ((a * b - c ^ 2) / b) - ((b * p - c * q) / b) ^ 2 * a =
      c * (b * p * (a * q - c * p) + a * q * (b * p - c * q)) / b ^ 2 := by
    field_simp [hb_pos.ne']
    ring
  have hdiff_nn : 0 ≤ p ^ 2 * ((a * b - c ^ 2) / b) - ((b * p - c * q) / b) ^ 2 * a := by
    rw [hid]
    positivity
  linarith

/-! ### 3. Monotone Submodular Gain Objective and Lattice Supermodularity -/

/-- The normalized marginal reduction objective `g(A) = ρ({v₀}) - ρ(insert v₀ A)` for a fixed
seed vertex `v₀ ∈ V`. -/
noncomputable def groupForestGain (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v₀ : V)
    (A : Finset V) : ℝ :=
  G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα (insert v₀ A)

@[simp]
theorem groupForestGain_empty (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v₀ : V) :
    G.groupForestGain hα v₀ ∅ = 0 := by
  simp [groupForestGain]

/-- `groupForestGain G hα v₀` is monotone on `Finset V`. -/
theorem monotone_groupForestGain (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v₀ : V) :
    Monotone (G.groupForestGain hα v₀) := by
  intro A B hAB
  unfold groupForestGain
  have hle := G.groupForestFarness_anti hα (Finset.insert_nonempty v₀ A)
    (Finset.insert_subset_insert v₀ hAB)
  linarith

/-- `groupForestGain G hα v₀` is submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`). -/
theorem isSubmodular_groupForestGain (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v₀ : V) :
    IsSubmodular (G.groupForestGain hα v₀) := by
  refine isSubmodular_of_insert_add_le fun A B u hAB huB ↦ ?_
  have huA : u ∉ A := fun h ↦ huB (hAB h)
  have hstep : ∀ D : Finset V, u ∉ D →
      G.groupForestGain hα v₀ (insert u (A ∪ D)) + G.groupForestGain hα v₀ A ≤
        G.groupForestGain hα v₀ (A ∪ D) + G.groupForestGain hα v₀ (insert u A) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp [add_comm]
    | @insert w D' hwD' ih =>
      intro huwD
      have huw : u ≠ w := fun h ↦ huwD (h ▸ Finset.mem_insert_self w D')
      have huD' : u ∉ D' := fun h ↦ huwD (Finset.mem_insert_of_mem h)
      have hih := ih huD'
      rw [Finset.union_insert]
      by_cases hwAD : w ∈ insert v₀ (A ∪ D')
      · have heq1 : insert v₀ (insert w (A ∪ D')) = insert v₀ (A ∪ D') := by
          rw [Finset.insert_comm, Finset.insert_eq_of_mem hwAD]
        have heq2 : insert v₀ (insert u (insert w (A ∪ D'))) =
            insert v₀ (insert u (A ∪ D')) := by
          ext x
          have hw' : w = v₀ ∨ w ∈ A ∪ D' := by simpa using hwAD
          simp only [Finset.mem_insert]
          constructor
          · rintro (rfl | rfl | rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · rcases hw' with rfl | hw''
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hw'')
            · exact Or.inr (Or.inr hx)
          · rintro (rfl | rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr hx))
        unfold groupForestGain at hih ⊢
        rw [heq1, heq2]
        exact hih
      · by_cases huv0 : u = v₀
        · subst huv0
          have heq1 : insert u (insert u (insert w (A ∪ D'))) = insert u (insert w (A ∪ D')) := by
            simp
          have heq2 : insert u (insert u A) = insert u A := by simp
          unfold groupForestGain
          rw [heq1, heq2, add_comm]
        · have huAD : u ∉ insert v₀ (A ∪ D') := by
            simp [huv0, huA, huD']
          have hsup := G.groupForestFarness_supermodular_step hα
            (Finset.insert_nonempty v₀ (A ∪ D')) huAD hwAD huw
          have h1 : insert v₀ (insert u (insert w (A ∪ D'))) =
              insert u (insert w (insert v₀ (A ∪ D'))) := by
            ext x; simp [or_left_comm]
          have h2 : insert v₀ (insert w (A ∪ D')) = insert w (insert v₀ (A ∪ D')) := by
            ext x; simp [or_left_comm]
          have h3 : insert v₀ (insert u (A ∪ D')) = insert u (insert v₀ (A ∪ D')) := by
            ext x; simp [or_left_comm]
          unfold groupForestGain at hih ⊢
          rw [h1, h2]
          rw [h3] at hih
          linarith
  have hB : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  have huBA : u ∉ B \ A := fun h ↦ huB (Finset.mem_sdiff.mp h).1
  simpa only [hB] using hstep (B \ A) huBA

/-- **Lemma 2 (part 2, lattice supermodularity, `main.tex:833-836`)**: for all `A, B : Finset V`
whose intersection is nonempty,
`ρ(A) + ρ(B) ≤ ρ(A ∪ B) + ρ(A ∩ B)`. -/
theorem groupForestFarness_supermodular (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {A B : Finset V} (hAB : (A ∩ B).Nonempty) :
    G.groupForestFarness α hα A + G.groupForestFarness α hα B ≤
      G.groupForestFarness α hα (A ∪ B) + G.groupForestFarness α hα (A ∩ B) := by
  obtain ⟨v₀, hv₀⟩ := hAB
  have hvA : v₀ ∈ A := (Finset.mem_inter.mp hv₀).1
  have hvB : v₀ ∈ B := (Finset.mem_inter.mp hv₀).2
  have hsub := G.isSubmodular_groupForestGain hα v₀ A B
  unfold groupForestGain at hsub
  rw [Finset.insert_eq_of_mem hvA, Finset.insert_eq_of_mem hvB,
    Finset.insert_eq_of_mem (Finset.mem_union_left B hvA),
    Finset.insert_eq_of_mem hv₀] at hsub
  linarith

/-! ### 4. Corollary 3: Greedy Approximation Guarantee (`main.tex:844-849`) -/

/-- The greedy group of size `k` starting from seed vertex `v₀` and running `k - 1` greedy
marginal-gain maximization steps on `V \ {v₀}` (`algo:li-greedy`, `main.tex:851-870`). -/
noncomputable def greedyGroup (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v₀ : V) (k : ℕ) :
    Finset V :=
  insert v₀ (submodularGreedy (G.groupForestGain hα v₀) (Finset.univ.erase v₀).toList (k - 1))

/-- Cardinality of `greedyGroup G hα v₀ k` equals `k` whenever `1 ≤ k` and `k ≤ |V|`. -/
theorem card_greedyGroup (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v₀ : V) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (G.greedyGroup hα v₀ k).card = k := by
  unfold greedyGroup
  set T := submodularGreedy (G.groupForestGain hα v₀) (Finset.univ.erase v₀).toList (k - 1)
  have hv₀_not : v₀ ∉ T := by
    intro hmem
    have hlist := mem_of_mem_submodularGreedy hmem
    rw [Finset.mem_toList] at hlist
    exact (Finset.mem_erase.mp hlist).1 rfl
  have hcardT : T.card = min (k - 1) ((Finset.univ.erase v₀).toList.toFinset.card) :=
    card_submodularGreedy_eq_min _ _ _
  have htoFinset : (Finset.univ.erase v₀).toList.toFinset = Finset.univ.erase v₀ := by
    ext x; simp
  rw [htoFinset, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hcardT
  rw [Finset.card_insert_of_notMem hv₀_not, hcardT]
  omega

/-- Elementary factor inequality `1 - k / (e * (k - 1)) ≤ 1 - exp(-(k - 1) / k)` for `2 ≤ k`. -/
theorem one_sub_div_exp_le_one_sub_exp_neg_div {k : ℕ} (hk : 2 ≤ k) :
    1 - (k : ℝ) / (Real.exp 1 * ((k : ℝ) - 1)) ≤
      1 - Real.exp (-(((k - 1 : ℕ) : ℝ)) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) (show 1 ≤ k by omega)
  have hstep1 : ((k : ℝ) - 1) / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have h := Real.one_sub_le_exp_neg (1 / (k : ℝ))
    have heq : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hk_pos.ne']
    linarith
  have hstep2 : Real.exp (1 / (k : ℝ)) ≤ (k : ℝ) / ((k : ℝ) - 1) := by
    have hexp_pos : 0 < Real.exp (1 / (k : ℝ)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hstep1 hexp_pos.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    rw [le_div_iff₀ hk1_pos]
    have hmul2 := mul_le_mul_of_nonneg_left hmul hk_pos.le
    have hsimp : (k : ℝ) * (((k : ℝ) - 1) / (k : ℝ) * Real.exp (1 / (k : ℝ))) =
        Real.exp (1 / (k : ℝ)) * ((k : ℝ) - 1) := by field_simp [hk_pos.ne']
    linarith
  have hstep3 : Real.exp (-(((k - 1 : ℕ) : ℝ)) / (k : ℝ)) =
      Real.exp (1 / (k : ℝ)) / Real.exp 1 := by
    rw [hcast, ← Real.exp_sub]
    congr 1
    field_simp [hk_pos.ne']
    ring
  have hstep4 : Real.exp (-(((k - 1 : ℕ) : ℝ)) / (k : ℝ)) ≤
      (k : ℝ) / (Real.exp 1 * ((k : ℝ) - 1)) := by
    rw [hstep3, div_le_iff₀ (Real.exp_pos 1)]
    have heq : (k : ℝ) / (Real.exp 1 * ((k : ℝ) - 1)) * Real.exp 1 =
        (k : ℝ) / ((k : ℝ) - 1) := by
      field_simp [(Real.exp_pos 1).ne', hk1_pos.ne']
    linarith [hstep2]
  linarith

/-- **Corollary 3 (general seed form, `main.tex:844-849`)**: for any `k ≥ 2`, any seed vertex
`v₀ ∈ V`, and any nonempty `S_opt ⊆ V` with `S_opt.card ≤ k` and `ρ(S_opt) ≤ ρ({v₀})`,
`ρ({v₀}) - ρ(greedyGroup G hα v₀ k) ≥ (1 - k / (e * (k - 1))) * (ρ({v₀}) - ρ(S_opt))`. -/
theorem greedyGroup_approx (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v₀ : V) {k : ℕ}
    (hk : 2 ≤ k) {S_opt : Finset V} (hS_ne : S_opt.Nonempty) (hS_card : S_opt.card ≤ k)
    (hS_better : G.groupForestFarness α hα S_opt ≤ G.groupForestFarness α hα {v₀}) :
    (1 - (k : ℝ) / (Real.exp 1 * ((k : ℝ) - 1))) *
        (G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα S_opt) ≤
      G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα (G.greedyGroup hα v₀ k) := by
  set OPT : Finset V := S_opt.erase v₀
  have hOPT_sub : OPT ⊆ (Finset.univ.erase v₀).toList.toFinset := by
    intro x hx
    rw [List.mem_toFinset, Finset.mem_toList]
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  have hOPT_card : OPT.card ≤ k := (Finset.card_erase_le).trans hS_card
  have hg_nwf := one_sub_exp_neg_div_mul_le_submodularGreedy
    (G.isSubmodular_groupForestGain hα v₀) (G.monotone_groupForestGain hα v₀)
    (by rw [groupForestGain_empty]) (show 0 < k by omega) (k - 1) hOPT_sub hOPT_card
  have hgain_OPT : G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα S_opt ≤
      G.groupForestGain hα v₀ OPT := by
    unfold groupForestGain
    have hins : insert v₀ OPT = insert v₀ S_opt := by
      ext x; by_cases hx : x = v₀ <;> simp [OPT, hx]
    rw [hins]
    have hanti := G.groupForestFarness_anti hα hS_ne (Finset.subset_insert v₀ S_opt)
    linarith
  have hgain_nn : 0 ≤ G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα S_opt :=
    sub_nonneg.mpr hS_better
  have hfac_le := one_sub_div_exp_le_one_sub_exp_neg_div hk
  have hfac_nn : 0 ≤ 1 - Real.exp (-(((k - 1 : ℕ) : ℝ)) / (k : ℝ)) := by
    have hneg : -(((k - 1 : ℕ) : ℝ)) / (k : ℝ) ≤ 0 := by
      have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ‹_›) (le_of_lt ‹_›)
    linarith [Real.exp_le_one_iff.mpr hneg]
  calc
    (1 - (k : ℝ) / (Real.exp 1 * ((k : ℝ) - 1))) *
        (G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα S_opt)
        ≤ (1 - Real.exp (-(((k - 1 : ℕ) : ℝ)) / (k : ℝ))) *
            (G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα S_opt) :=
          mul_le_mul_of_nonneg_right hfac_le hgain_nn
    _ ≤ (1 - Real.exp (-(((k - 1 : ℕ) : ℝ)) / (k : ℝ))) * G.groupForestGain hα v₀ OPT :=
          mul_le_mul_of_nonneg_left hgain_OPT hfac_nn
    _ ≤ G.groupForestGain hα v₀
          (submodularGreedy (G.groupForestGain hα v₀) (Finset.univ.erase v₀).toList (k - 1)) :=
          hg_nwf
    _ = G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα (G.greedyGroup hα v₀ k) := rfl

/-- **Corollary 3 (verbatim optimal-set form, `main.tex:844-849`)**:
if `2 ≤ k ≤ |V|`, `v₀` is a vertex of `G`, and `S_opt` maximizes `groupForestCloseness` over all
sets of cardinality `k`, then `S := G.greedyGroup hα v₀ k` has cardinality `k` and satisfies
`ρ({v₀}) - ρ(S) ≥ (1 - k / (e * (k - 1))) * (ρ({v₀}) - ρ(S_opt))`. -/
theorem corollary3_greedy_groupForestFarness (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    (v₀ : V) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    {S_opt : Finset V} (hS_card : S_opt.card = k)
    (hS_opt : ∀ T : Finset V, T.card = k →
      G.groupForestCloseness α hα T ≤ G.groupForestCloseness α hα S_opt) :
    (G.greedyGroup hα v₀ k).card = k ∧
      (1 - (k : ℝ) / (Real.exp 1 * ((k : ℝ) - 1))) *
          (G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα S_opt) ≤
        G.groupForestFarness α hα {v₀} - G.groupForestFarness α hα (G.greedyGroup hα v₀ k) := by
  have hS_ne : S_opt.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_g : (G.greedyGroup hα v₀ k).card = k := G.card_greedyGroup hα v₀ (by omega) hkn
  have hbest_le : G.groupForestFarness α hα S_opt ≤ G.groupForestFarness α hα {v₀} := by
    have hcl := hS_opt (G.greedyGroup hα v₀ k) hcard_g
    have hpos_opt : 0 < G.groupForestFarness α hα S_opt := G.groupForestFarness_pos α hα hS_ne
    have hpos_g : 0 < G.groupForestFarness α hα (G.greedyGroup hα v₀ k) :=
      G.groupForestFarness_pos α hα (Finset.insert_nonempty _ _)
    rw [groupForestCloseness_eq, groupForestCloseness_eq, one_div_le_one_div hpos_g hpos_opt] at hcl
    exact hcl.trans (G.groupForestFarness_anti hα (Finset.singleton_nonempty v₀)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v₀ _)))
  exact ⟨hcard_g, G.greedyGroup_approx hα v₀ hk hS_ne hS_card.le hbest_le⟩

/-- Algorithm 2 Line 4 (`main.tex:856`) seed equivalence: for `|V| ≥ 2`, minimizing
`n * L_⋆†[v, v] + tr(L_⋆†)` over `v ∈ V` is equivalent to maximizing individual `forestCloseness`
and to minimizing singleton `groupForestFarness`. -/
theorem alg2_seed_equiv (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    (hcard : 2 ≤ Fintype.card V) (u v : V) :
    (Fintype.card V : ℝ) * (G.augmentedGraph α hα).laplacian.pinv (some u) (some u) +
        (G.augmentedGraph α hα).laplacian.pinv.trace ≤
      (Fintype.card V : ℝ) * (G.augmentedGraph α hα).laplacian.pinv (some v) (some v) +
        (G.augmentedGraph α hα).laplacian.pinv.trace ↔
      G.forestCloseness α v ≤ G.forestCloseness α u := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  rw [G.augmentedLaplacian_pinv_some_some hα u u, G.augmentedLaplacian_pinv_some_some hα v v]
  have h1 : (Fintype.card V : ℝ) *
        (G.forestMatrix α u u - ((Fintype.card V : ℝ) + 2) / ((Fintype.card V : ℝ) + 1) ^ 2) +
        (G.augmentedGraph α hα).laplacian.pinv.trace ≤
      (Fintype.card V : ℝ) *
        (G.forestMatrix α v v - ((Fintype.card V : ℝ) + 2) / ((Fintype.card V : ℝ) + 1) ^ 2) +
        (G.augmentedGraph α hα).laplacian.pinv.trace ↔
      G.forestMatrix α u u ≤ G.forestMatrix α v v := by
    constructor <;> intro h <;> nlinarith
  have hfu : 0 < G.forestFarness α u := G.forestFarness_pos hα hcard u
  have hfv : 0 < G.forestFarness α v := G.forestFarness_pos hα hcard v
  rw [h1, forestCloseness_eq, forestCloseness_eq, div_le_div_iff₀ hfv hfu,
    mul_le_mul_iff_right₀ hn_pos,
    G.forestFarness_eq_card_mul_diag_add_trace_sub_two hα u,
    G.forestFarness_eq_card_mul_diag_add_trace_sub_two hα v]
  constructor <;> intro h <;> nlinarith

end WeightedGraph

end Papers.arxiv_2101_06192
