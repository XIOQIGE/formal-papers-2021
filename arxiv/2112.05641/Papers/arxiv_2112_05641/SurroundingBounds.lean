module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Bridged Hamiltonian
   Cycles in Sub-critical Random Geometric Graphs", arXiv:2112.05641,
   https://arxiv.org/abs/2112.05641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05641.SurroundingCycle

import Mathlib.Tactic.FinCases

/-!
# Case I / II / III Lower Bounds for the Surrounding Sparse Boundary

This module formalizes the geometric lower bounds on `surroundingBoundary N dense A ∩ inBox N N`
for isolated dense components `T(A)` (`≥ 3` in Case I, `≥ 5` in Case II, `≥ 8` in Case III) and
extracts `Finset (Fin N × Fin N)` subsets of sparse cells within `intLInfDist ≤ 2 * M` of `A`
(`exists_sparse_ballCells_subset_of_isolated`).
-/

public section

namespace Papers.arxiv_2112_05641

open Combinatorics.Grid SimpleGraph Set

section SurroundingCardinalityBounds

private lemma vec2_zero (a b : ℤ) : (![a, b] : Fin 2 → ℤ) 0 = a := rfl
private lemma vec2_one (a b : ℤ) : (![a, b] : Fin 2 → ℤ) 1 = b := rfl
private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private lemma vec2_eq_iff {u v : Fin 2 → ℤ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩,
    fun ⟨h0, h1⟩ ↦ by ext i; match i with | 0 => exact h0 | 1 => exact h1⟩

private def flip0Equiv (N : ℕ) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := ![(N : ℤ) - 1 - v 0, v 1]
  invFun v := ![(N : ℤ) - 1 - v 0, v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

private def flip1Equiv (N : ℕ) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := ![v 0, (N : ℤ) - 1 - v 1]
  invFun v := ![v 0, (N : ℤ) - 1 - v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

private def swapCoordEquiv : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private lemma flip0Equiv_inBox {N : ℕ} {v : Fin 2 → ℤ} :
    flip0Equiv N v ∈ inBox N N ↔ v ∈ inBox N N := by
  simp only [flip0Equiv, Equiv.coe_fn_mk, mem_inBox_iff, vec2_zero, vec2_one]; omega

private lemma flip1Equiv_inBox {N : ℕ} {v : Fin 2 → ℤ} :
    flip1Equiv N v ∈ inBox N N ↔ v ∈ inBox N N := by
  simp only [flip1Equiv, Equiv.coe_fn_mk, mem_inBox_iff, vec2_zero, vec2_one]; omega

private lemma swapCoordEquiv_inBox {N : ℕ} {v : Fin 2 → ℤ} :
    swapCoordEquiv v ∈ inBox N N ↔ v ∈ inBox N N := by
  simp only [swapCoordEquiv, Equiv.coe_fn_mk, mem_inBox_iff, vec2_zero, vec2_one]; omega

private lemma intLInfDist_flip0Equiv (N : ℕ) (u v : Fin 2 → ℤ) :
    intLInfDist (flip0Equiv N u) (flip0Equiv N v) = intLInfDist u v := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [intLInfDist_def, intLInfNorm_def, intLInfDist_def, intLInfNorm_def, hu,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_insert, Finset.sup_singleton]
  simp only [flip0Equiv, Equiv.coe_fn_mk, Pi.sub_apply, vec2_zero, vec2_one]
  rw [show (N : ℤ) - 1 - u 0 - ((N : ℤ) - 1 - v 0) = -(u 0 - v 0) by ring, Int.natAbs_neg]

private lemma intLInfDist_flip1Equiv (N : ℕ) (u v : Fin 2 → ℤ) :
    intLInfDist (flip1Equiv N u) (flip1Equiv N v) = intLInfDist u v := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [intLInfDist_def, intLInfNorm_def, intLInfDist_def, intLInfNorm_def, hu,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_insert, Finset.sup_singleton]
  simp only [flip1Equiv, Equiv.coe_fn_mk, Pi.sub_apply, vec2_zero, vec2_one]
  rw [show (N : ℤ) - 1 - u 1 - ((N : ℤ) - 1 - v 1) = -(u 1 - v 1) by ring, Int.natAbs_neg]

private lemma intLInfDist_swapCoordEquiv (u v : Fin 2 → ℤ) :
    intLInfDist (swapCoordEquiv u) (swapCoordEquiv v) = intLInfDist u v := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp only [intLInfDist_def, intLInfNorm_def, hu, Finset.sup_insert, Finset.sup_singleton,
    swapCoordEquiv, Equiv.coe_fn_mk, Pi.sub_apply, vec2_zero, vec2_one, Fin.isValue, sup_comm]

private lemma starPreconnected_image_of_dist_iso (φ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ))
    (hdist : ∀ u v, intLInfDist (φ u) (φ v) = intLInfDist u v) {K : Set (Fin 2 → ℤ)}
    (hK : ((intStarGraph 2).induce K).Preconnected) :
    ((intStarGraph 2).induce (φ '' K)).Preconnected := by
  rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
  obtain ⟨w⟩ := hK ⟨u, hu⟩ ⟨v, hv⟩
  let f : ((intStarGraph 2).induce K) →g ((intStarGraph 2).induce (φ '' K)) :=
    ⟨fun x ↦ ⟨φ x.1, x.1, x.2, rfl⟩, fun {x y} hadj ↦ by
      change (intStarGraph 2).Adj (φ x.1) (φ y.1)
      change (intStarGraph 2).Adj x.1 y.1 at hadj
      rwa [intStarGraph_adj_iff, hdist, ← intStarGraph_adj_iff]⟩
  exact ⟨w.map f⟩

private lemma ncard_outerStarBoundary_inter_inBox_image {N : ℕ}
    (φ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ)) (hbox : ∀ v, φ v ∈ inBox N N ↔ v ∈ inBox N N)
    (hdist : ∀ u v, intLInfDist (φ u) (φ v) = intLInfDist u v) (K : Set (Fin 2 → ℤ)) :
    (outerStarBoundary (φ '' K) (φ '' K)ᶜ ∩ inBox N N).ncard =
      (outerStarBoundary K Kᶜ ∩ inBox N N).ncard := by
  have hEq : outerStarBoundary (φ '' K) (φ '' K)ᶜ ∩ inBox N N =
      φ '' (outerStarBoundary K Kᶜ ∩ inBox N N) := by
    ext v; constructor
    · rintro ⟨hvL, hvB⟩
      rw [mem_outerStarBoundary_iff] at hvL
      rcases hvL with ⟨hv_not, u', ⟨u, hu, rfl⟩, hadj⟩
      refine ⟨φ.symm v, ⟨mem_outerStarBoundary_iff.mpr
        ⟨fun hmem ↦ hv_not ⟨φ.symm v, hmem, by simp⟩, u, hu, ?_⟩,
        (hbox _).mp (by simpa using hvB)⟩, by simp⟩
      rw [intStarGraph_adj_iff, ← hdist u (φ.symm v), Equiv.apply_symm_apply,
        ← intStarGraph_adj_iff]
      exact hadj
    · rintro ⟨w, ⟨hwL, hwB⟩, rfl⟩
      rw [mem_outerStarBoundary_iff] at hwL
      rcases hwL with ⟨hw_not, u, hu, hadj⟩
      refine ⟨mem_outerStarBoundary_iff.mpr ⟨fun ⟨u', hu', hEq⟩ ↦ hw_not (φ.injective hEq ▸ hu'),
        φ u, ⟨u, hu, rfl⟩, ?_⟩, (hbox w).mpr hwB⟩
      rw [intStarGraph_adj_iff, hdist, ← intStarGraph_adj_iff]; exact hadj
  rw [hEq, Set.ncard_image_of_injective _ φ.injective]

private lemma exists_coord_extremes (i : Fin 2) {K : Set (Fin 2 → ℤ)}
    (hfin : K.Finite) (hne : K.Nonempty) :
    ∃ cMin cMax : ℤ,
      (∃ u ∈ K, u i = cMin) ∧ (∃ u ∈ K, u i = cMax) ∧
      (∀ u ∈ K, cMin ≤ u i ∧ u i ≤ cMax) := by
  let S := hfin.toFinset.image (· i)
  have hS : S.Nonempty :=
    let ⟨u, hu⟩ := hne
    ⟨u i, Finset.mem_image.mpr ⟨u, (Set.Finite.mem_toFinset hfin).mpr hu, rfl⟩⟩
  obtain ⟨u₁, hu₁, h1⟩ := Finset.mem_image.mp (S.min'_mem hS)
  obtain ⟨u₂, hu₂, h2⟩ := Finset.mem_image.mp (S.max'_mem hS)
  exact ⟨S.min' hS, S.max' hS, ⟨u₁, (Set.Finite.mem_toFinset hfin).mp hu₁, h1⟩,
    ⟨u₂, (Set.Finite.mem_toFinset hfin).mp hu₂, h2⟩, fun u hu ↦
      ⟨S.min'_le _ (Finset.mem_image.mpr ⟨u, (Set.Finite.mem_toFinset hfin).mpr hu, rfl⟩),
       S.le_max' _ (Finset.mem_image.mpr ⟨u, (Set.Finite.mem_toFinset hfin).mpr hu, rfl⟩)⟩⟩

private lemma exists_col_top_bot {K : Set (Fin 2 → ℤ)} (hfin : K.Finite) {c : ℤ}
    (hc : ∃ u ∈ K, u 0 = c) :
    ∃ (yBot yTop : ℤ),
      ![c, yBot] ∈ K ∧ ![c, yTop] ∈ K ∧
      (∀ v ∈ K, v 0 = c → yBot ≤ v 1 ∧ v 1 ≤ yTop) := by
  classical
  let col : Finset ℤ := (hfin.toFinset.filter (fun v ↦ v 0 = c)).image (· 1)
  have hne : col.Nonempty := by
    obtain ⟨u, hu, hu0⟩ := hc
    exact ⟨u 1, Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr hu, hu0⟩, rfl⟩⟩
  obtain ⟨u₁, hu₁, h1⟩ := Finset.mem_image.mp (col.min'_mem hne)
  obtain ⟨u₂, hu₂, h2⟩ := Finset.mem_image.mp (col.max'_mem hne)
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hu₁ hu₂
  have eq1 : ![c, col.min' hne] = u₁ := vec2_eq_iff.mpr ⟨hu₁.2.symm, h1.symm⟩
  have eq2 : ![c, col.max' hne] = u₂ := vec2_eq_iff.mpr ⟨hu₂.2.symm, h2.symm⟩
  refine ⟨col.min' hne, col.max' hne, eq1 ▸ hu₁.1, eq2 ▸ hu₂.1, fun v hv hv0 ↦ ?_⟩
  have hmem : v 1 ∈ col := Finset.mem_image.mpr
    ⟨v, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr hv, hv0⟩, rfl⟩
  exact ⟨col.min'_le _ hmem, col.le_max' _ hmem⟩

private lemma exists_row_right {K : Set (Fin 2 → ℤ)} (hfin : K.Finite) {r : ℤ}
    (hr : ∃ u ∈ K, u 1 = r) :
    ∃ xRight : ℤ, ![xRight, r] ∈ K ∧ (∀ v ∈ K, v 1 = r → v 0 ≤ xRight) := by
  classical
  let row : Finset ℤ := (hfin.toFinset.filter (fun v ↦ v 1 = r)).image (· 0)
  have hne : row.Nonempty := by
    obtain ⟨u, hu, hu1⟩ := hr
    exact ⟨u 0, Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr hu, hu1⟩, rfl⟩⟩
  obtain ⟨u₂, hu₂, h2⟩ := Finset.mem_image.mp (row.max'_mem hne)
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hu₂
  have eq2 : ![row.max' hne, r] = u₂ := vec2_eq_iff.mpr ⟨h2.symm, hu₂.2.symm⟩
  refine ⟨row.max' hne, eq2 ▸ hu₂.1, fun v hv hv1 ↦ ?_⟩
  have hmem : v 0 ∈ row := Finset.mem_image.mpr
    ⟨v, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr hv, hv1⟩, rfl⟩
  exact row.le_max' _ hmem

private lemma starPreconnected_coord_ivt {K : Set (Fin 2 → ℤ)}
    (hconn : ((intStarGraph 2).induce K).Preconnected) (i : Fin 2)
    {u v : Fin 2 → ℤ} (hu : u ∈ K) (hv : v ∈ K) {c : ℤ} (hl : u i ≤ c) (hr : c ≤ v i) :
    ∃ w ∈ K, w i = c := by
  obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  have hwalk : ∀ {a b : K} (q : ((intStarGraph 2).induce K).Walk a b),
      a.1 i ≤ c → c ≤ b.1 i → ∃ w ∈ K, w i = c := by
    intro _ _ q; induction q with
    | nil => exact fun ha hb ↦ ⟨_, Subtype.coe_prop _, le_antisymm ha hb⟩
    | @cons a m b hadj _ ih =>
      intro ha hb
      by_cases hm : c ≤ m.1 i
      · have hdist : intLInfDist a.1 m.1 = 1 := (intStarGraph_adj_iff (d := 2)).mp hadj
        have hstep := (intLInfDist_le_iff.mp hdist.le) i
        have hle : m.1 i ≤ c ∨ m.1 i = c ∨ a.1 i = c := by omega
        rcases hle with h | h | h
        · exact ⟨m.1, m.2, by omega⟩
        · exact ⟨m.1, m.2, h⟩
        · exact ⟨a.1, a.2, h⟩
      · push Not at hm
        exact ih hm.le hb
  exact hwalk p hl hr

private lemma mem_boundary_vec2 {K : Set (Fin 2 → ℤ)} {N : ℕ} {u₀ u₁ v₀ v₁ : ℤ}
    (hu : ![u₀, u₁] ∈ K) (hv_not : ![v₀, v₁] ∉ K)
    (h0lo : 0 ≤ v₀) (h0hi : v₀ < (N : ℤ)) (h1lo : 0 ≤ v₁) (h1hi : v₁ < (N : ℤ))
    (hd0 : (u₀ - v₀).natAbs ≤ 1) (hd1 : (u₁ - v₁).natAbs ≤ 1) (hne : u₀ ≠ v₀ ∨ u₁ ≠ v₁) :
    ![v₀, v₁] ∈ outerStarBoundary K Kᶜ ∩ inBox N N := by
  refine ⟨mem_outerStarBoundary_iff.mpr
    ⟨hv_not, ![u₀, u₁], hu, (intStarGraph_adj_iff (d := 2)).mpr ?_⟩,
    mem_inBox_iff.mpr ⟨h0lo, h0hi, h1lo, h1hi⟩⟩
  refine Nat.le_antisymm (intLInfDist_le_iff.mpr fun i ↦ ?_) ?_
  · rcases fin2_cases i with rfl | rfl <;> [exact hd0; exact hd1]
  · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hEq := intLInfDist_eq_zero_iff.mp h0
    rcases hne with h | h
    · exact h (congr_fun hEq 0)
    · exact h (congr_fun hEq 1)

private lemma ncard_ge_of_finset_subset {S : Set (Fin 2 → ℤ)} (hfin : S.Finite)
    (T : Finset (Fin 2 → ℤ)) (hsub : (T : Set (Fin 2 → ℤ)) ⊆ S) : T.card ≤ S.ncard := by
  simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hfin

private lemma ncard_ge_three_of_canon {N : ℕ} {K : Set (Fin 2 → ℤ)} (hfin : K.Finite)
    (hne : K.Nonempty) (hsub : K ⊆ inBox N N) (hx_lt : ∀ u ∈ K, u 0 < (N : ℤ) - 1)
    (hy_lt : ∀ u ∈ K, u 1 < (N : ℤ) - 1) :
    3 ≤ (outerStarBoundary K Kᶜ ∩ inBox N N).ncard := by
  obtain ⟨_, xMax, _, hxMax_mem, hx_bd⟩ := exists_coord_extremes 0 hfin hne
  obtain ⟨_, yTop, _, htop_mem, htop_bd⟩ := exists_col_top_bot hfin hxMax_mem
  have hxm_bd := hsub htop_mem
  rw [mem_inBox_iff, vec2_zero, vec2_one] at hxm_bd
  have hxm_lt := hx_lt _ htop_mem; have hyt_lt := hy_lt _ htop_mem
  simp only [vec2_zero] at hxm_lt; simp only [vec2_one] at hyt_lt
  let p₁ : Fin 2 → ℤ := ![xMax, yTop + 1]
  let p₂ : Fin 2 → ℤ := ![xMax + 1, yTop]
  let p₃ : Fin 2 → ℤ := ![xMax + 1, yTop + 1]
  have hp₁ : p₁ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
    mem_boundary_vec2 htop_mem (fun h ↦ by have := (htop_bd _ h rfl).2; simp at this)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
  have hp₂ : p₂ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
    mem_boundary_vec2 htop_mem (fun h ↦ by have := (hx_bd _ h).2; simp at this)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have hp₃ : p₃ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
    mem_boundary_vec2 htop_mem (fun h ↦ by have := (hx_bd _ h).2; simp at this)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  let T : Finset (Fin 2 → ℤ) := {p₁, p₂, p₃}
  have hcard : T.card = 3 := by
    have h12 : p₁ ≠ p₂ := fun h ↦ by have := congr_fun h 0; simp [p₁, p₂] at this
    have h13 : p₁ ≠ p₃ := fun h ↦ by have := congr_fun h 0; simp [p₁, p₃] at this
    have h23 : p₂ ≠ p₃ := fun h ↦ by have := congr_fun h 1; simp [p₂, p₃] at this
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hT_sub : (T : Set (Fin 2 → ℤ)) ⊆ outerStarBoundary K Kᶜ ∩ inBox N N := by
    intro v hv; simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hSfin : (outerStarBoundary K Kᶜ ∩ inBox N N).Finite :=
    (finite_inBox N N).subset Set.inter_subset_right
  exact hcard ▸ ncard_ge_of_finset_subset hSfin T hT_sub

private lemma ncard_ge_five_of_canon {N : ℕ} {K : Set (Fin 2 → ℤ)} (hfin : K.Finite)
    (hne : K.Nonempty) (hsub : K ⊆ inBox N N) (hconn : ((intStarGraph 2).induce K).Preconnected)
    {a b : ℤ} (hab : ![a, b] ∈ K) (ha_lo : 2 ≤ a) (hx_lt : ∀ u ∈ K, u 0 < (N : ℤ) - 1)
    (hy_lt : ∀ u ∈ K, u 1 < (N : ℤ) - 1) :
    5 ≤ (outerStarBoundary K Kᶜ ∩ inBox N N).ncard := by
  obtain ⟨xMin, xMax, hxMin_mem, hxMax_mem, hx_bd⟩ := exists_coord_extremes 0 hfin hne
  have ha_le : a ≤ xMax := (hx_bd _ hab).2
  have hxMin_le : xMin ≤ a := (hx_bd _ hab).1
  obtain ⟨_, yTopMax, _, htopMax_mem, htopMax_bd⟩ := exists_col_top_bot hfin hxMax_mem
  have hxm_bd := hsub htopMax_mem; rw [mem_inBox_iff, vec2_zero, vec2_one] at hxm_bd
  have hxm_lt := hx_lt _ htopMax_mem; have hyt_lt := hy_lt _ htopMax_mem
  simp only [vec2_zero] at hxm_lt; simp only [vec2_one] at hyt_lt
  have hSfin : (outerStarBoundary K Kᶜ ∩ inBox N N).Finite :=
    (finite_inBox N N).subset Set.inter_subset_right
  let q₄ : Fin 2 → ℤ := ![xMax + 1, yTopMax]
  let q₅ : Fin 2 → ℤ := ![xMax + 1, yTopMax + 1]
  have hq₄ : q₄ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
    mem_boundary_vec2 htopMax_mem (fun h ↦ by have := (hx_bd _ h).2; simp at this)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have hq₅ : q₅ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
    mem_boundary_vec2 htopMax_mem (fun h ↦ by have := (hx_bd _ h).2; simp at this)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  by_cases hxMin0 : 0 < xMin
  · obtain ⟨_, yTopMin, _, htopMin_mem, _⟩ := exists_col_top_bot hfin hxMin_mem
    have hxn_bd := hsub htopMin_mem; rw [mem_inBox_iff, vec2_zero, vec2_one] at hxn_bd
    have hyn_lt := hy_lt _ htopMin_mem; simp only [vec2_one] at hyn_lt
    let p₁ : Fin 2 → ℤ := ![xMin - 1, yTopMin]
    let p₂ : Fin 2 → ℤ := ![xMin - 1, yTopMin + 1]
    let p₃ : Fin 2 → ℤ := ![xMax, yTopMax + 1]
    have hp₁ : p₁ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMin_mem (fun h ↦ by have := (hx_bd _ h).1; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hp₂ : p₂ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMin_mem (fun h ↦ by have := (hx_bd _ h).1; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hp₃ : p₃ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMax_mem (fun h ↦ by have := (htopMax_bd _ h rfl).2; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hle_mm : xMin ≤ xMax := le_trans hxMin_le ha_le
    let L5 : List (Fin 2 → ℤ) := [p₁, p₂, p₃, q₄, q₅]
    have hnd : L5.Nodup := by
      dsimp only [L5]
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, and_true]
      repeat' apply And.intro
      all_goals
        intro h; have h0 := congr_fun h 0; have h1 := congr_fun h 1
        simp only [p₁, p₂, p₃, q₄, q₅, vec2_zero, vec2_one] at h0 h1; omega
    have hT_sub : (L5.toFinset : Set (Fin 2 → ℤ)) ⊆ outerStarBoundary K Kᶜ ∩ inBox N N := by
      intro v hv; simp only [L5, Finset.mem_coe, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact (by rw [List.toFinset_card_of_nodup hnd]; rfl : L5.toFinset.card = 5) ▸
      ncard_ge_of_finset_subset hSfin L5.toFinset hT_sub
  · obtain ⟨ux, hux_K, hux0⟩ := hxMin_mem
    have hux_box := hsub hux_K; rw [mem_inBox_iff] at hux_box
    have hcol : ∀ c : ℤ, 0 ≤ c → c ≤ 2 → ∃ u ∈ K, u 0 = c := fun c hc0 hc2 ↦
      starPreconnected_coord_ivt hconn 0 hux_K hab (by omega) (by simp only [vec2_zero]; omega)
    obtain ⟨_, y0, _, h0_mem, h0_bd⟩ := exists_col_top_bot hfin (hcol 0 le_rfl (by omega))
    obtain ⟨_, y1, _, h1_mem, h1_bd⟩ := exists_col_top_bot hfin (hcol 1 (by omega) (by omega))
    obtain ⟨_, y2, _, h2_mem, h2_bd⟩ := exists_col_top_bot hfin (hcol 2 (by omega) le_rfl)
    have hb0 := hsub h0_mem; have hy0_lt := hy_lt _ h0_mem
    have hb1 := hsub h1_mem; have hy1_lt := hy_lt _ h1_mem
    have hb2 := hsub h2_mem; have hy2_lt := hy_lt _ h2_mem
    rw [mem_inBox_iff, vec2_zero, vec2_one] at hb0 hb1 hb2
    simp only [vec2_one] at hy0_lt hy1_lt hy2_lt
    let p₀ : Fin 2 → ℤ := ![0, y0 + 1]
    let p₁ : Fin 2 → ℤ := ![1, y1 + 1]
    let p₂ : Fin 2 → ℤ := ![2, y2 + 1]
    have hp₀ : p₀ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 h0_mem (fun h ↦ by have := (h0_bd _ h rfl).2; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hp₁ : p₁ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 h1_mem (fun h ↦ by have := (h1_bd _ h rfl).2; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hp₂ : p₂ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 h2_mem (fun h ↦ by have := (h2_bd _ h rfl).2; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    let L5 : List (Fin 2 → ℤ) := [p₀, p₁, p₂, q₄, q₅]
    have hnd : L5.Nodup := by
      dsimp only [L5]
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, and_true]
      repeat' apply And.intro
      all_goals
        intro h; have h0 := congr_fun h 0; have h1 := congr_fun h 1
        simp only [p₀, p₁, p₂, q₄, q₅, vec2_zero, vec2_one] at h0 h1; omega
    have hT_sub : (L5.toFinset : Set (Fin 2 → ℤ)) ⊆ outerStarBoundary K Kᶜ ∩ inBox N N := by
      intro v hv; simp only [L5, Finset.mem_coe, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact (by rw [List.toFinset_card_of_nodup hnd]; rfl : L5.toFinset.card = 5) ▸
      ncard_ge_of_finset_subset hSfin L5.toFinset hT_sub

private lemma ncard_ge_eight_of_canon_no_y0 {N : ℕ} {K : Set (Fin 2 → ℤ)} (hfin : K.Finite)
    (hne : K.Nonempty) (hsub : K ⊆ inBox N N) (hconn : ((intStarGraph 2).induce K).Preconnected)
    {a b : ℤ} (hab : ![a, b] ∈ K) (ha_lo : 3 ≤ a) (hx_lt : ∀ u ∈ K, u 0 < (N : ℤ) - 1)
    (hy_lo : ∀ u ∈ K, 0 < u 1) (hy_lt : ∀ u ∈ K, u 1 < (N : ℤ) - 1) :
    8 ≤ (outerStarBoundary K Kᶜ ∩ inBox N N).ncard := by
  obtain ⟨xMin, xMax, hxMin_mem, hxMax_mem, hx_bd⟩ := exists_coord_extremes 0 hfin hne
  have ha_le : a ≤ xMax := (hx_bd _ hab).2
  have hxMin_le : xMin ≤ a := (hx_bd _ hab).1
  have hSfin : (outerStarBoundary K Kᶜ ∩ inBox N N).Finite :=
    (finite_inBox N N).subset Set.inter_subset_right
  by_cases hxMin0 : 0 < xMin
  · obtain ⟨yBotMin, yTopMin, hbotMin_mem, htopMin_mem, hcolMin_bd⟩ :=
      exists_col_top_bot hfin hxMin_mem
    obtain ⟨_, yTopMax, _, htopMax_mem, _⟩ := exists_col_top_bot hfin hxMax_mem
    have hb1 := hsub htopMin_mem; rw [mem_inBox_iff, vec2_zero, vec2_one] at hb1
    have hb2 := hsub hbotMin_mem; rw [mem_inBox_iff, vec2_zero, vec2_one] at hb2
    have hb3 := hsub htopMax_mem; rw [mem_inBox_iff, vec2_zero, vec2_one] at hb3
    have h1y_lo := hy_lo _ htopMin_mem; have h1y_lt := hy_lt _ htopMin_mem
    have h2y_lo := hy_lo _ hbotMin_mem; have h3y_lt := hy_lt _ htopMax_mem
    have h4y_lo := hy_lo _ htopMax_mem; have h3x_lt := hx_lt _ htopMax_mem
    simp only [vec2_one] at h1y_lo h1y_lt h2y_lo h3y_lt h4y_lo
    simp only [vec2_zero] at h3x_lt
    have hbotTopMin : yBotMin ≤ yTopMin := (hcolMin_bd _ hbotMin_mem rfl).2
    let p₁ : Fin 2 → ℤ := ![xMin - 1, yTopMin - 1]
    let p₂ : Fin 2 → ℤ := ![xMin - 1, yTopMin]
    let p₃ : Fin 2 → ℤ := ![xMin - 1, yTopMin + 1]
    let p₄ : Fin 2 → ℤ := ![xMin, yBotMin - 1]
    let p₅ : Fin 2 → ℤ := ![xMin, yTopMin + 1]
    let p₆ : Fin 2 → ℤ := ![xMax + 1, yTopMax - 1]
    let p₇ : Fin 2 → ℤ := ![xMax + 1, yTopMax]
    let p₈ : Fin 2 → ℤ := ![xMax + 1, yTopMax + 1]
    have hp₁ : p₁ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMin_mem (fun h ↦ by have := (hx_bd _ h).1; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hp₂ : p₂ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMin_mem (fun h ↦ by have := (hx_bd _ h).1; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hp₃ : p₃ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMin_mem (fun h ↦ by have := (hx_bd _ h).1; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hp₄ : p₄ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 hbotMin_mem (fun h ↦ by have := (hcolMin_bd _ h rfl).1; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hp₅ : p₅ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMin_mem (fun h ↦ by have := (hcolMin_bd _ h rfl).2; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hp₆ : p₆ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMax_mem (fun h ↦ by have := (hx_bd _ h).2; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hp₇ : p₇ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMax_mem (fun h ↦ by have := (hx_bd _ h).2; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hp₈ : p₈ ∈ outerStarBoundary K Kᶜ ∩ inBox N N :=
      mem_boundary_vec2 htopMax_mem (fun h ↦ by have := (hx_bd _ h).2; simp at this)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hmm : xMin ≤ xMax := le_trans hxMin_le ha_le
    let L1 : List (Fin 2 → ℤ) := [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈]
    have hnd : L1.Nodup := by
      dsimp only [L1]
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, and_true]
      repeat' apply And.intro
      all_goals
        intro h; have h0 := congr_fun h 0; have h1 := congr_fun h 1
        simp only [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, vec2_zero, vec2_one] at h0 h1; omega
    have hT_sub : (L1.toFinset : Set (Fin 2 → ℤ)) ⊆ outerStarBoundary K Kᶜ ∩ inBox N N := by
      intro v hv; simp only [L1, Finset.mem_coe, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact (by rw [List.toFinset_card_of_nodup hnd]; rfl : L1.toFinset.card = 8) ▸
      ncard_ge_of_finset_subset hSfin L1.toFinset hT_sub
  · obtain ⟨ux, hux_K, hux0⟩ := hxMin_mem
    have hux_box := hsub hux_K; rw [mem_inBox_iff] at hux_box
    have hcol : ∀ c : ℤ, 0 ≤ c → c ≤ 3 → ∃ u ∈ K, u 0 = c := fun c hc0 hc3 ↦
      starPreconnected_coord_ivt hconn 0 hux_K hab (by omega) (by simp only [vec2_zero]; omega)
    have hbotTop : ∀ c : Fin 4, ∃ yB yT : ℤ, ![((c.1 : ℤ)), yB] ∈ K ∧
        ![((c.1 : ℤ)), yT] ∈ K ∧
        (∀ v ∈ K, v 0 = (c.1 : ℤ) → yB ≤ v 1 ∧ v 1 ≤ yT) := fun c ↦
      exists_col_top_bot hfin (hcol c.1 (by omega) (by omega))
    choose yB yT hyB hyT hbd using hbotTop
    let mkPt : (Fin 4 × Bool) → Fin 2 → ℤ := fun ⟨c, top⟩ ↦
      if top then ![((c.1 : ℤ)), yT c + 1] else ![((c.1 : ℤ)), yB c - 1]
    have hinj : Function.Injective mkPt := by
      rintro ⟨c₁, t₁⟩ ⟨c₂, t₂⟩ hEq
      have h0 := congr_fun hEq 0
      have hc : c₁ = c₂ := Fin.ext (by
        dsimp only [mkPt] at h0
        split_ifs at h0 <;> simp only [vec2_zero] at h0 <;> omega)
      subst hc
      by_cases ht : t₁ = t₂
      · subst ht; rfl
      · exfalso
        have h1 := congr_fun hEq 1
        have hle := (hbd c₁ _ (hyB c₁) rfl).2
        simp only [vec2_one] at hle
        cases t₁ <;> cases t₂ <;> simp_all [mkPt] <;> omega
    have hmem_L : ∀ x : Fin 4 × Bool, mkPt x ∈ outerStarBoundary K Kᶜ ∩ inBox N N := by
      rintro ⟨c, top⟩
      have hbot_box := hsub (hyB c); rw [mem_inBox_iff, vec2_zero, vec2_one] at hbot_box
      have htop_box := hsub (hyT c); rw [mem_inBox_iff, vec2_zero, vec2_one] at htop_box
      have hbot_lo := hy_lo _ (hyB c); simp only [vec2_one] at hbot_lo
      have htop_lt := hy_lt _ (hyT c); simp only [vec2_one] at htop_lt
      cases top
      · exact mem_boundary_vec2 (hyB c)
          (fun h ↦ by have := (hbd c _ h rfl).1; simp only [vec2_one] at this; omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
      · exact mem_boundary_vec2 (hyT c)
          (fun h ↦ by have := (hbd c _ h rfl).2; simp only [vec2_one] at this; omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    let T : Finset (Fin 2 → ℤ) := Finset.univ.image mkPt
    have hcard : T.card = 8 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; decide
    have hT_sub : (T : Set (Fin 2 → ℤ)) ⊆ outerStarBoundary K Kᶜ ∩ inBox N N := by
      intro v hv; rw [Finset.mem_coe, Finset.mem_image] at hv
      obtain ⟨x, _, rfl⟩ := hv; exact hmem_L x
    exact hcard ▸ ncard_ge_of_finset_subset hSfin T hT_sub

private lemma corner_ray_contradiction {K : Set (Fin 2 → ℤ)}
    (hconn : ((intStarGraph 2).induce K).Preconnected)
    {a b x y : ℤ} (hab : ![a, b] ∈ K) (hx_a : x < a) (hy_b : y < b)
    (hray_top : ∀ v ∈ K, v 0 = x → v 1 < y) (hray_right : ∀ v ∈ K, v 1 = y → v 0 < x)
    {ux : Fin 2 → ℤ} (hux_K : ux ∈ K) (hux0 : ux 0 ≤ x) : False := by
  let Ray : Set (Fin 2 → ℤ) := {v | (x ≤ v 0 ∧ v 1 = y) ∨ (v 0 = x ∧ y ≤ v 1)}
  have hdisj_Ray : ∀ v ∈ K, v ∉ Ray := fun v hv hvRay ↦ by
    rcases hvRay with ⟨hx_v, hy_v⟩ | ⟨hx_v, hy_v⟩
    · have := hray_right v hv hy_v; omega
    · have := hray_top v hv hx_v; omega
  let Q : Set (Fin 2 → ℤ) := {v | x < v 0 ∧ y < v 1}
  have hab_Q : ![a, b] ∈ Q := ⟨by simp [hx_a], by simp [hy_b]⟩
  have hux_not_Q : ux ∉ Q := fun h ↦ absurd h.1 (not_lt_of_ge hux0)
  obtain ⟨p⟩ := hconn ⟨ux, hux_K⟩ ⟨![a, b], hab⟩
  have hcross : ∀ {u v : K} (q : ((intStarGraph 2).induce K).Walk u v),
      u.1 ∉ Q → v.1 ∈ Q → False := by
    intro _ _ q; induction q with
    | nil => exact fun hu hv ↦ hu hv
    | @cons u m v hadj _ ih =>
      intro hu hv
      by_cases hmQ : m.1 ∈ Q
      · obtain ⟨hm0, hm1⟩ := hmQ
        have hdist : intLInfDist u.1 m.1 = 1 := (intStarGraph_adj_iff (d := 2)).mp hadj
        have h0d := (intLInfDist_le_iff.mp hdist.le) 0
        have h1d := (intLInfDist_le_iff.mp hdist.le) 1
        refine hdisj_Ray u.1 u.2 ?_
        rcases le_or_gt (u.1 0) x with hu0 | hu0
        · exact Or.inr ⟨by omega, by omega⟩
        · have hy_le : u.1 1 ≤ y := not_lt.mp fun hy ↦ hu ⟨hu0, hy⟩
          exact Or.inl ⟨by omega, by omega⟩
      · exact ih hmQ hv
  exact hcross p hux_not_Q hab_Q

private lemma ncard_ge_eight_of_canon_corner {N : ℕ} {K : Set (Fin 2 → ℤ)} (hfin : K.Finite)
    (hsub : K ⊆ inBox N N) (hconn : ((intStarGraph 2).induce K).Preconnected)
    {a b : ℤ} (hab : ![a, b] ∈ K) (ha_lo : 3 ≤ a) (hb_lo : 3 ≤ b)
    (hx_lt : ∀ u ∈ K, u 0 < (N : ℤ) - 1) (hy_lt : ∀ u ∈ K, u 1 < (N : ℤ) - 1)
    (hx0 : ∃ u ∈ K, u 0 = 0) (hy0 : ∃ u ∈ K, u 1 = 0) :
    8 ≤ (outerStarBoundary K Kᶜ ∩ inBox N N).ncard := by
  classical
  have hSfin : (outerStarBoundary K Kᶜ ∩ inBox N N).Finite :=
    (finite_inBox N N).subset Set.inter_subset_right
  obtain ⟨ux, hux_K, hux0⟩ := hx0
  obtain ⟨uy, huy_K, huy1⟩ := hy0
  have hcol : ∀ c : ℤ, 0 ≤ c → c ≤ 3 → ∃ u ∈ K, u 0 = c := fun c hc0 hc3 ↦
    starPreconnected_coord_ivt hconn 0 hux_K hab (by omega) (by simp only [vec2_zero]; omega)
  have hrow : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → ∃ u ∈ K, u 1 = r := fun r hr0 hr3 ↦
    starPreconnected_coord_ivt hconn 1 huy_K hab (by omega) (by simp only [vec2_one]; omega)
  have htop_ex : ∀ c : Fin 4, ∃ yB yT : ℤ, ![((c.1 : ℤ)), yB] ∈ K ∧
      ![((c.1 : ℤ)), yT] ∈ K ∧ (∀ v ∈ K, v 0 = (c.1 : ℤ) → yB ≤ v 1 ∧ v 1 ≤ yT) := fun c ↦
    exists_col_top_bot hfin (hcol c.1 (by omega) (by omega))
  choose _ yT _ hyT hbdT using htop_ex
  have hright_ex : ∀ r : Fin 4, ∃ xR : ℤ, ![xR, ((r.1 : ℤ))] ∈ K ∧
      (∀ v ∈ K, v 1 = (r.1 : ℤ) → v 0 ≤ xR) := fun r ↦
    exists_row_right hfin (hrow r.1 (by omega) (by omega))
  choose xR hxR hbdR using hright_ex
  let mkPt : Fin 4 ⊕ Fin 4 → Fin 2 → ℤ
    | Sum.inl c => ![((c.1 : ℤ)), yT c + 1]
    | Sum.inr r => ![xR r + 1, ((r.1 : ℤ))]
  have hmem_L : ∀ x : Fin 4 ⊕ Fin 4, mkPt x ∈ outerStarBoundary K Kᶜ ∩ inBox N N := by
    rintro (c | r)
    · have hb := hsub (hyT c); rw [mem_inBox_iff, vec2_zero, vec2_one] at hb
      have hyt := hy_lt _ (hyT c); simp only [vec2_one] at hyt
      exact mem_boundary_vec2 (hyT c)
        (fun h ↦ by have := (hbdT c _ h rfl).2; simp only [vec2_one] at this; omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    · have hb := hsub (hxR r); rw [mem_inBox_iff, vec2_zero, vec2_one] at hb
      have hxr := hx_lt _ (hxR r); simp only [vec2_zero] at hxr
      exact mem_boundary_vec2 (hxR r)
        (fun h ↦ by have := hbdR r _ h rfl; simp only [vec2_zero] at this; omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have hinj_cross : ∀ (c r : Fin 4),
      ![((c.1 : ℤ)), yT c + 1] = ![xR r + 1, ((r.1 : ℤ))] → False := by
    intro c r hEq
    have h0 := congr_fun hEq 0; have h1 := congr_fun hEq 1
    simp only [vec2_zero, vec2_one] at h0 h1
    have htop_not : ∀ v ∈ K, v 0 = (c.1 : ℤ) → v 1 < (r.1 : ℤ) := fun v hv hv0 ↦ by
      have := (hbdT c v hv hv0).2; omega
    have hright_not : ∀ v ∈ K, v 1 = (r.1 : ℤ) → v 0 < (c.1 : ℤ) := fun v hv hv1 ↦ by
      have := hbdR r v hv hv1; omega
    have hlt_a : (c.1 : ℤ) < a := by
      by_contra hle
      have hca : (c.1 : ℤ) = a := by omega
      have hb_le := (hbdT c ![a, b] hab (by simp [hca])).2
      simp only [vec2_one] at hb_le; omega
    have hlt_b : (r.1 : ℤ) < b := by
      by_contra hle
      have hrb : (r.1 : ℤ) = b := by omega
      have ha_le := hbdR r ![a, b] hab (by simp [hrb])
      simp only [vec2_zero] at ha_le; omega
    exact corner_ray_contradiction hconn hab hlt_a hlt_b htop_not hright_not hux_K (by omega)
  have hinj : Function.Injective mkPt := by
    rintro (c₁ | r₁) (c₂ | r₂) hEq
    · have h0 := congr_fun hEq 0; simp only [mkPt, vec2_zero] at h0
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact absurd hEq (hinj_cross c₁ r₂)
    · exact absurd hEq.symm (hinj_cross c₂ r₁)
    · have h1 := congr_fun hEq 1; simp only [mkPt, vec2_one] at h1
      exact congrArg Sum.inr (Fin.ext (by omega))
  let T : Finset (Fin 2 → ℤ) := Finset.univ.image mkPt
  have hcard : T.card = 8 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; decide
  have hT_sub : (T : Set (Fin 2 → ℤ)) ⊆ outerStarBoundary K Kᶜ ∩ inBox N N := by
    intro v hv; rw [Finset.mem_coe, Finset.mem_image] at hv
    obtain ⟨x, _, rfl⟩ := hv; exact hmem_L x
  exact hcard ▸ ncard_ge_of_finset_subset hSfin T hT_sub

private lemma intLInfBall_coord_diff {M : ℕ} {c u v : Fin 2 → ℤ}
    (hu : u ∈ (intLInfBall c (2 * M - 1) : Set (Fin 2 → ℤ)))
    (hv : v ∈ (intLInfBall c (2 * M - 1) : Set (Fin 2 → ℤ))) (i : Fin 2) :
    (u i - v i).natAbs ≤ 4 * M - 2 := by
  rw [Finset.mem_coe, mem_intLInfBall] at hu hv
  have hu' := (intLInfDist_le_iff.mp hu) i
  have hv' := (intLInfDist_le_iff.mp hv) i
  omega

private lemma maybe_flip_upper {N M : ℕ} (hM : 2 ≤ M) (hNM : 4 * M ≤ N)
    {K : Set (Fin 2 → ℤ)} (hfin : K.Finite) (hne : K.Nonempty) (hsub : K ⊆ inBox N N)
    {c : Fin 2 → ℤ} (hball : K ⊆ (intLInfBall c (2 * M - 1) : Set (Fin 2 → ℤ))) :
    ∃ (φ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ)),
      (∀ v, φ v ∈ inBox N N ↔ v ∈ inBox N N) ∧
      (∀ u v, intLInfDist (φ u) (φ v) = intLInfDist u v) ∧
      (∀ v ∈ φ '' K, v 0 < (N : ℤ) - 1 ∧ v 1 < (N : ℤ) - 1) ∧
      (∀ v ∈ K, ∃ s₀ s₁ : Bool, (φ v) 0 = (if s₀ then (N : ℤ) - 1 - v 0 else v 0) ∧
        (φ v) 1 = (if s₁ then (N : ℤ) - 1 - v 1 else v 1)) := by
  obtain ⟨_, xMax, _, hxMax_mem, hx_bd⟩ := exists_coord_extremes 0 hfin hne
  obtain ⟨_, yMax, _, hyMax_mem, hy_bd⟩ := exists_coord_extremes 1 hfin hne
  have hxMax_lt : xMax < (N : ℤ) := by
    obtain ⟨ux, hux, rfl⟩ := hxMax_mem; exact (mem_inBox_iff.mp (hsub hux)).2.1
  have hyMax_lt : yMax < (N : ℤ) := by
    obtain ⟨uy, huy, rfl⟩ := hyMax_mem; exact (mem_inBox_iff.mp (hsub huy)).2.2.2
  let φ₀ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := if xMax = (N : ℤ) - 1 then flip0Equiv N else Equiv.refl _
  let φ₁ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := if yMax = (N : ℤ) - 1 then flip1Equiv N else Equiv.refl _
  let φ := φ₀.trans φ₁
  have hφ0_coord : ∀ w : Fin 2 → ℤ,
      (φ₀ w) 0 = (if xMax = (N : ℤ) - 1 then (N : ℤ) - 1 - w 0 else w 0) ∧ (φ₀ w) 1 = w 1 :=
    fun w ↦ by dsimp only [φ₀]; split_ifs <;> simp [flip0Equiv]
  have hφ1_coord : ∀ w : Fin 2 → ℤ,
      (φ₁ w) 0 = w 0 ∧ (φ₁ w) 1 = (if yMax = (N : ℤ) - 1 then (N : ℤ) - 1 - w 1 else w 1) :=
    fun w ↦ by dsimp only [φ₁]; split_ifs <;> simp [flip1Equiv]
  have hdiam0 : ∀ u ∈ K, (u 0 - xMax).natAbs ≤ 4 * M - 2 := by
    obtain ⟨ux, hux, hux0⟩ := hxMax_mem
    intro u hu; rw [← hux0]; exact intLInfBall_coord_diff (hball hu) (hball hux) 0
  have hdiam1 : ∀ u ∈ K, (u 1 - yMax).natAbs ≤ 4 * M - 2 := by
    obtain ⟨uy, huy, huy1⟩ := hyMax_mem
    intro u hu; rw [← huy1]; exact intLInfBall_coord_diff (hball hu) (hball huy) 1
  refine ⟨φ, fun v ↦ ?_, fun u v ↦ ?_, fun v hv ↦ ?_, fun v _ ↦ ?_⟩
  · have h0 : ∀ w, φ₀ w ∈ inBox N N ↔ w ∈ inBox N N := fun w ↦ by
      dsimp only [φ₀]; split_ifs <;> [exact flip0Equiv_inBox; rfl]
    have h1 : ∀ w, φ₁ w ∈ inBox N N ↔ w ∈ inBox N N := fun w ↦ by
      dsimp only [φ₁]; split_ifs <;> [exact flip1Equiv_inBox; rfl]
    exact (h1 (φ₀ v)).trans (h0 v)
  · have h0 : ∀ a b, intLInfDist (φ₀ a) (φ₀ b) = intLInfDist a b := fun a b ↦ by
      dsimp only [φ₀]; split_ifs <;> [exact intLInfDist_flip0Equiv N a b; rfl]
    have h1 : ∀ a b, intLInfDist (φ₁ a) (φ₁ b) = intLInfDist a b := fun a b ↦ by
      dsimp only [φ₁]; split_ifs <;> [exact intLInfDist_flip1Equiv N a b; rfl]
    exact (h1 (φ₀ u) (φ₀ v)).trans (h0 u v)
  · obtain ⟨u, hu, rfl⟩ := hv
    have hub := hsub hu; rw [mem_inBox_iff] at hub
    have hbx := hx_bd u hu; have hby := hy_bd u hu
    have hdx := hdiam0 u hu; have hdy := hdiam1 u hu
    change (φ₁ (φ₀ u)) 0 < (N : ℤ) - 1 ∧ (φ₁ (φ₀ u)) 1 < (N : ℤ) - 1
    rw [(hφ1_coord (φ₀ u)).1, (hφ0_coord u).1, (hφ1_coord (φ₀ u)).2, (hφ0_coord u).2]
    split_ifs <;> omega
  · refine ⟨decide (xMax = (N : ℤ) - 1), decide (yMax = (N : ℤ) - 1), ?_, ?_⟩
    · change (φ₁ (φ₀ v)) 0 = _
      rw [(hφ1_coord (φ₀ v)).1, (hφ0_coord v).1]; simp
    · change (φ₁ (φ₀ v)) 1 = _
      rw [(hφ1_coord (φ₀ v)).2, (hφ0_coord v).2]; simp

theorem card_surroundingBoundary_inter_inBox_ge_three {N M : ℕ} (hM : 2 ≤ M) (hNM : 4 * M ≤ N)
    {dense : Fin N × Fin N → Bool} {A : Fin N × Fin N} (hA : dense A = true)
    (hiso : ∀ z ∈ denseComp N dense A, intLInfDist (gridCoord N A) (gridCoord N z) ≤ 2 * M - 1) :
    3 ≤ (surroundingBoundary N dense A ∩ inBox N N).ncard := by
  let D := gridCoord N '' denseComp N dense A
  let K := (infiniteComplComponent D)ᶜ
  obtain ⟨hK_fin, hK_ne, hK_box, _, _, hK_ball⟩ :=
    compl_infiniteComplComponent_core hA hiso
  obtain ⟨φ, hbox, hdist, hlt, _⟩ :=
    maybe_flip_upper hM hNM hK_fin hK_ne hK_box hK_ball
  have hSB_eq : surroundingBoundary N dense A = outerStarBoundary K Kᶜ := by
    rw [surroundingBoundary_def, ← outerStarBoundary_compl_infiniteComplComponent D, compl_compl]
  rw [hSB_eq, ← ncard_outerStarBoundary_inter_inBox_image φ hbox hdist K]
  exact ncard_ge_three_of_canon (hK_fin.image φ) (hK_ne.image φ)
    (fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ (hbox u).mpr (hK_box hu))
    (fun v hv ↦ (hlt v hv).1) (fun v hv ↦ (hlt v hv).2)

theorem card_surroundingBoundary_inter_inBox_ge_five {N M : ℕ} (hM : 2 ≤ M) (hNM : 4 * M ≤ N)
    {dense : Fin N × Fin N → Bool} {A : Fin N × Fin N} (hA : dense A = true)
    (hnotI : ¬ isCaseI N A)
    (hiso : ∀ z ∈ denseComp N dense A, intLInfDist (gridCoord N A) (gridCoord N z) ≤ 2 * M - 1) :
    5 ≤ (surroundingBoundary N dense A ∩ inBox N N).ncard := by
  let D := gridCoord N '' denseComp N dense A
  let K := (infiniteComplComponent D)ᶜ
  obtain ⟨hK_fin, hK_ne, hK_box, hK_conn, hA_K, hK_ball⟩ :=
    compl_infiniteComplComponent_core hA hiso
  obtain ⟨φ, hbox, hdist, hlt, hform⟩ :=
    maybe_flip_upper hM hNM hK_fin hK_ne hK_box hK_ball
  obtain ⟨s₀, s₁, hs₀, hs₁⟩ := hform (gridCoord N A) hA_K
  have hSB_eq : surroundingBoundary N dense A = outerStarBoundary K Kᶜ := by
    rw [surroundingBoundary_def, ← outerStarBoundary_compl_infiniteComplComponent D, compl_compl]
  rw [hSB_eq, ← ncard_outerStarBoundary_inter_inBox_image φ hbox hdist K]
  let K' := φ '' K
  have hK'_fin : K'.Finite := hK_fin.image φ
  have hK'_ne : K'.Nonempty := hK_ne.image φ
  have hK'_box : K' ⊆ inBox N N := fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ (hbox u).mpr (hK_box hu)
  have hK'_conn : ((intStarGraph 2).induce K').Preconnected :=
    starPreconnected_image_of_dist_iso φ hdist hK_conn
  have hA' : φ (gridCoord N A) ∈ K' := ⟨gridCoord N A, hA_K, rfl⟩
  rw [isCaseI_iff] at hnotI
  have hcoord : (2 ≤ (φ (gridCoord N A)) 0) ∨ (2 ≤ (φ (gridCoord N A)) 1) := by
    rw [hs₀, hs₁, gridCoord_apply_zero, gridCoord_apply_one]
    by_cases h0 : A.1.1 < 2 ∨ N ≤ A.1.1 + 2
    · have h1 : ¬ (A.2.1 < 2 ∨ N ≤ A.2.1 + 2) := fun h ↦ hnotI ⟨h0, h⟩
      right; split_ifs <;> omega
    · left; split_ifs <;> omega
  rcases hcoord with h0 | h1
  · have hEqA : φ (gridCoord N A) = ![(φ (gridCoord N A)) 0, (φ (gridCoord N A)) 1] :=
      vec2_eq_iff.mpr ⟨rfl, rfl⟩
    exact ncard_ge_five_of_canon hK'_fin hK'_ne hK'_box hK'_conn (hEqA ▸ hA') h0
      (fun v hv ↦ (hlt v hv).1) (fun v hv ↦ (hlt v hv).2)
  · rw [← ncard_outerStarBoundary_inter_inBox_image swapCoordEquiv
      (fun _ ↦ swapCoordEquiv_inBox) intLInfDist_swapCoordEquiv K']
    let K'' := swapCoordEquiv '' K'
    have hA'' : ![(φ (gridCoord N A)) 1, (φ (gridCoord N A)) 0] ∈ K'' :=
      ⟨φ (gridCoord N A), hA', rfl⟩
    exact ncard_ge_five_of_canon (hK'_fin.image _) (hK'_ne.image _)
      (fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ swapCoordEquiv_inBox.mpr (hK'_box hu))
      (starPreconnected_image_of_dist_iso swapCoordEquiv intLInfDist_swapCoordEquiv hK'_conn)
      hA'' h1 (fun _ ⟨u, hu, hEq⟩ ↦ by subst hEq; exact (hlt u hu).2)
      (fun _ ⟨u, hu, hEq⟩ ↦ by subst hEq; exact (hlt u hu).1)

theorem card_surroundingBoundary_inter_inBox_ge_eight {N M : ℕ} (hM : 2 ≤ M) (hNM : 4 * M ≤ N)
    {dense : Fin N × Fin N → Bool} {A : Fin N × Fin N} (hA : dense A = true)
    (hIII : isCaseIII N A)
    (hiso : ∀ z ∈ denseComp N dense A, intLInfDist (gridCoord N A) (gridCoord N z) ≤ 2 * M - 1) :
    8 ≤ (surroundingBoundary N dense A ∩ inBox N N).ncard := by
  let D := gridCoord N '' denseComp N dense A
  let K := (infiniteComplComponent D)ᶜ
  obtain ⟨hK_fin, hK_ne, hK_box, hK_conn, hA_K, hK_ball⟩ :=
    compl_infiniteComplComponent_core hA hiso
  obtain ⟨φ, hbox, hdist, hlt, hform⟩ :=
    maybe_flip_upper hM hNM hK_fin hK_ne hK_box hK_ball
  obtain ⟨s₀, s₁, hs₀, hs₁⟩ := hform (gridCoord N A) hA_K
  rw [isCaseIII_iff] at hIII
  have h3a : 3 ≤ (φ (gridCoord N A)) 0 := by
    rw [hs₀, gridCoord_apply_zero]; split_ifs <;> omega
  have h3b : 3 ≤ (φ (gridCoord N A)) 1 := by
    rw [hs₁, gridCoord_apply_one]; split_ifs <;> omega
  have hSB_eq : surroundingBoundary N dense A = outerStarBoundary K Kᶜ := by
    rw [surroundingBoundary_def, ← outerStarBoundary_compl_infiniteComplComponent D, compl_compl]
  rw [hSB_eq, ← ncard_outerStarBoundary_inter_inBox_image φ hbox hdist K]
  let K' := φ '' K
  have hK'_fin : K'.Finite := hK_fin.image φ
  have hK'_ne : K'.Nonempty := hK_ne.image φ
  have hK'_box : K' ⊆ inBox N N := fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ (hbox u).mpr (hK_box hu)
  have hK'_conn : ((intStarGraph 2).induce K').Preconnected :=
    starPreconnected_image_of_dist_iso φ hdist hK_conn
  have hA' : ![(φ (gridCoord N A)) 0, (φ (gridCoord N A)) 1] ∈ K' :=
    ⟨gridCoord N A, hA_K, vec2_eq_iff.mpr ⟨rfl, rfl⟩⟩
  by_cases hy0 : ∃ u ∈ K', u 1 = 0
  · by_cases hx0 : ∃ u ∈ K', u 0 = 0
    · exact ncard_ge_eight_of_canon_corner hK'_fin hK'_box hK'_conn hA' h3a h3b
        (fun v hv ↦ (hlt v hv).1) (fun v hv ↦ (hlt v hv).2) hx0 hy0
    · push Not at hx0
      rw [← ncard_outerStarBoundary_inter_inBox_image swapCoordEquiv
        (fun _ ↦ swapCoordEquiv_inBox) intLInfDist_swapCoordEquiv K']
      let K'' := swapCoordEquiv '' K'
      have hA'' : ![(φ (gridCoord N A)) 1, (φ (gridCoord N A)) 0] ∈ K'' :=
        ⟨![(φ (gridCoord N A)) 0, (φ (gridCoord N A)) 1], hA', rfl⟩
      exact ncard_ge_eight_of_canon_no_y0 (hK'_fin.image _) (hK'_ne.image _)
        (fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ swapCoordEquiv_inBox.mpr (hK'_box hu))
        (starPreconnected_image_of_dist_iso swapCoordEquiv intLInfDist_swapCoordEquiv hK'_conn)
        hA'' h3b (fun _ ⟨u, hu, hEq⟩ ↦ by subst hEq; exact (hlt u hu).2)
        (fun _ ⟨u, hu, hEq⟩ ↦ by
          subst hEq
          have hb := hK'_box hu; rw [mem_inBox_iff] at hb
          simp only [swapCoordEquiv, Equiv.coe_fn_mk, vec2_one]
          have hne0 := hx0 u hu; omega)
        (fun _ ⟨u, hu, hEq⟩ ↦ by subst hEq; exact (hlt u hu).1)
  · push Not at hy0
    exact ncard_ge_eight_of_canon_no_y0 hK'_fin hK'_ne hK'_box hK'_conn hA' h3a
      (fun v hv ↦ (hlt v hv).1)
      (fun v hv ↦ by have hb := hK'_box hv; rw [mem_inBox_iff] at hb; have hne0 := hy0 v hv; omega)
      (fun v hv ↦ (hlt v hv).2)

/-- Bridge extracting a `Finset` of `q` distinct sparse cells within `intLInfDist ≤ 2 * M` of `A`
from the surrounding boundary `surroundingBoundary N dense A`. -/
theorem exists_sparse_ballCells_subset_of_isolated {N M q : ℕ} (hM : 1 ≤ M)
    {dense : Fin N × Fin N → Bool} {A : Fin N × Fin N}
    (hiso : ∀ z ∈ denseComp N dense A, intLInfDist (gridCoord N A) (gridCoord N z) ≤ 2 * M - 1)
    (hq : q ≤ (surroundingBoundary N dense A ∩ inBox N N).ncard) :
    ∃ S : Finset (Fin N × Fin N), S.card = q ∧
      ∀ ij ∈ S, intLInfDist (gridCoord N A) (gridCoord N ij) ≤ 2 * M ∧ dense ij = false := by
  classical
  let hSfin : (surroundingBoundary N dense A ∩ inBox N N).Finite :=
    (finite_inBox N N).subset Set.inter_subset_right
  let F : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun ij ↦ gridCoord N ij ∈ surroundingBoundary N dense A
  have hF_img : F.image (gridCoord N) = hSfin.toFinset := by
    ext v
    rw [Finset.mem_image, (Set.Finite.mem_toFinset hSfin), Set.mem_inter_iff]
    constructor
    · rintro ⟨ij, hij, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact ⟨hij, gridCoord_mem_inBox N ij⟩
    · rintro ⟨hvL, hvB⟩
      obtain ⟨ij, hij_eq, _⟩ := surroundingBoundary_inter_inBox_sparse ⟨hvL, hvB⟩
      exact ⟨ij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_eq.symm ▸ hvL⟩, hij_eq⟩
  have hF_card : F.card = (surroundingBoundary N dense A ∩ inBox N N).ncard := by
    rw [← Set.ncard_coe_finset, ← hSfin.coe_toFinset, ← hF_img, Finset.coe_image,
      Set.ncard_image_of_injective _ (gridCoord_injective N), Set.ncard_coe_finset]
  obtain ⟨S, hSF, hSq⟩ := Finset.exists_subset_card_eq (hF_card.symm ▸ hq)
  refine ⟨S, hSq, fun ij hij ↦ ?_⟩
  have hijF := hSF hij
  rw [Finset.mem_filter] at hijF
  have hball := surroundingBoundary_subset_intLInfBall hM hiso hijF.2
  rw [Finset.mem_coe, mem_intLInfBall] at hball
  obtain ⟨ij', hij'_eq, hij'_false⟩ :=
    surroundingBoundary_inter_inBox_sparse ⟨hijF.2, gridCoord_mem_inBox N ij⟩
  exact ⟨hball, (gridCoord_injective N hij'_eq) ▸ hij'_false⟩

end SurroundingCardinalityBounds

end Papers.arxiv_2112_05641
