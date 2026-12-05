module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remie Janssen, Leonie van Steijn,
   "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets", arXiv:2102.12815,
   https://arxiv.org/abs/2102.12815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12815.Simplices

/-!
# General Simplices and Short Radial Paths

This module formalizes Proposition 3.7 (`\label{prop:SimplexConnected}`) and Lemma 3.8
(`\label{lem:OneRadiusThenAllRadii}`) of Remie Janssen and Leonie van Steijn,
"Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets" (`arXiv:2102.12815`):

- `simplex_connected` (`\label{prop:SimplexConnected}`): every simplex `S` of dimension `k ≥ 2`
  with minimal enclosing ball radius `1` has a connected induced unit-distance subgraph.
- `oneRadiusThenAllRadii` (`\label{lem:OneRadiusThenAllRadii}`): if `S` has minimal enclosing
  ball `closedBall C 1` and `n` vertices at unit distance from `C`, then every point on a radial
  segment `segment ℝ C Pᵢ` can reach some point on `segment ℝ C Pⱼ` in at most `n - 1` unit steps
  within `S.closedInterior`.

## Main declarations

- `Papers.«arxiv-2102.12815».simplex_connected`
- `Papers.«arxiv-2102.12815».oneRadiusThenAllRadii`

## Source correspondence

- `\label{prop:SimplexConnected}`: `simplex_connected`.
- `\label{lem:OneRadiusThenAllRadii}`: `oneRadiusThenAllRadii`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph
open scoped Pointwise RealInnerProductSpace

private lemma simplex_isMinimalEnclosingBall_mem_convexHull_sphere_inter {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (S : Affine.Simplex ℝ E k) {C : E}
    {r : ℝ} (hmeb : IsMinimalEnclosingBall S.closedInterior C r) :
    C ∈ convexHull ℝ (sphere C r ∩ S.closedInterior) := by
  let W : Submodule ℝ E := Submodule.span ℝ (insert C (range S.points))
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((finite_range S.points).insert C)
  let CW : W := ⟨C, Submodule.subset_span (mem_insert C _)⟩
  let ptsW : Fin (k + 1) → W := fun j ↦
    ⟨S.points j, Submodule.subset_span (mem_insert_of_mem C (mem_range_self j))⟩
  have hindW : AffineIndependent ℝ ptsW :=
    AffineIndependent.of_comp W.subtypeₗᵢ.toAffineIsometry.toAffineMap S.independent
  let SW : Affine.Simplex ℝ W k := ⟨ptsW, hindW⟩
  have hSW_closed : W.subtype '' SW.closedInterior = S.closedInterior := by
    have hmap : SW.map W.subtypeₗᵢ.toAffineIsometry.toAffineMap W.subtype_injective = S := by
      ext j; rfl
    rw [← hmap, SW.closedInterior_map (f := W.subtypeₗᵢ.toAffineIsometry.toAffineMap)
      W.subtype_injective]
    rfl
  have hmebW : IsMinimalEnclosingBall SW.closedInterior CW r := by
    refine ⟨⟨hmeb.1.1, fun x hx ↦ mem_closedBall'.2 ?_⟩,
      fun w s hws ↦ hmeb.2 (w : E) s ⟨hws.1, ?_⟩⟩
    · rw [Subtype.dist_eq]
      exact hmeb.1.dist_le (hSW_closed ▸ mem_image_of_mem _ hx)
    · rw [← hSW_closed]
      rintro _ ⟨x, hx, rfl⟩
      exact mem_closedBall'.2
        (by change dist (w : E) (x : E) ≤ s; rw [← Subtype.dist_eq]; exact hws.dist_le hx)
  have hCW_mem := isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact
    SW.nonempty_closedInterior SW.isCompact_closedInterior hmebW
  have himg : C ∈ convexHull ℝ (W.subtype '' (sphere CW r ∩ SW.closedInterior)) := by
    rw [← W.subtype.image_convexHull]
    exact mem_image_of_mem W.subtype hCW_mem
  refine convexHull_mono ?_ himg
  rintro _ ⟨w, ⟨hw_sph, hw_mem⟩, rfl⟩
  refine ⟨mem_sphere.2 ?_, hSW_closed ▸ mem_image_of_mem W.subtype hw_mem⟩
  have hdist := mem_sphere.1 hw_sph
  rwa [Subtype.dist_eq] at hdist

/-- **Proposition 3.7 (`\label{prop:SimplexConnected}`)**: every simplex `S` of dimension `k ≥ 2`
with minimal enclosing ball radius `1` has a connected induced unit-distance subgraph. -/
theorem simplex_connected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (hk : 2 ≤ k) (S : Affine.Simplex ℝ E k) {C : E}
    (hmeb : IsMinimalEnclosingBall S.closedInterior C 1) :
    ((unitDistGraph E).induce S.closedInterior).Connected := by
  have hC_sph := simplex_isMinimalEnclosingBall_mem_convexHull_sphere_inter S hmeb
  let V_on : Set (Fin (k + 1)) := {i : Fin (k + 1) | dist C (S.points i) = 1}
  have hC_vert : C ∈ convexHull ℝ (S.points '' V_on) :=
    convexHull_min (simplex_sphere_inter_subset_convexHull S hmeb.1)
      (convex_convexHull ℝ _) hC_sph
  rw [mem_convexHull_iff_exists_fintype] at hC_vert
  obtain ⟨ι, _, w₀, z, hw₀_nonneg, hw₀_sum, hz_mem, hC_sum0⟩ := hC_vert
  choose idx hidx_on hidx_eq using hz_mem
  let w : Fin (k + 1) → ℝ := fun i ↦ ∑ a : ι with idx a = i, w₀ a
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun a _ ↦ hw₀_nonneg a
  have hw_sum : ∑ i : Fin (k + 1), w i = 1 := by
    rw [← hw₀_sum]
    simpa [w] using (Finset.sum_fiberwise (Finset.univ : Finset ι) idx w₀)
  have hC_sum : ∑ i : Fin (k + 1), w i • S.points i = C := by
    rw [← hC_sum0]
    have hcongr : ∑ a : ι, w₀ a • z a = ∑ a : ι, w₀ a • S.points (idx a) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hidx_eq a]
    rw [hcongr]
    have hfib :=
      Finset.sum_fiberwise (Finset.univ : Finset ι) idx (fun a ↦ w₀ a • S.points (idx a))
    rw [← hfib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(Finset.mem_filter.1 ha).2]
  let I : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ 0 < w i
  have hI_on : ∀ i ∈ I, dist C (S.points i) = 1 := by
    intro i hi
    have hpos : 0 < w i := (Finset.mem_filter.1 hi).2
    have hex : ∃ a ∈ (Finset.univ : Finset ι).filter (fun a ↦ idx a = i), w₀ a ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hw0 : w i = 0 := Finset.sum_eq_zero fun a ha ↦ hnone a ha
      linarith
    obtain ⟨a, ha, _⟩ := hex
    rw [← (Finset.mem_filter.1 ha).2]
    exact hidx_on a
  have hsum_I : ∑ i ∈ I, w i = 1 := by
    rw [← hw_sum]
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ ?_
    have hle : w i ≤ 0 := by simpa [I] using hi
    exact le_antisymm hle (hw_nonneg i)
  have hC_sum_I : ∑ i ∈ I, w i • S.points i = C := by
    rw [← hC_sum]
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ ?_
    have hle : w i ≤ 0 := by simpa [I] using hi
    simp [le_antisymm hle (hw_nonneg i)]
  have hI_card_ge2 : 2 ≤ I.card := by
    by_contra hlt
    interval_cases hcard : I.card
    · rw [Finset.card_eq_zero] at hcard
      simp [hcard] at hsum_I
    · rw [Finset.card_eq_one] at hcard
      obtain ⟨i₀, hI_eq⟩ := hcard
      rw [hI_eq] at hsum_I hC_sum_I
      simp only [Finset.sum_singleton] at hsum_I hC_sum_I
      have hC_eq : C = S.points i₀ := by simpa [hsum_I] using hC_sum_I.symm
      have hd1 := hI_on i₀ (hI_eq ▸ Finset.mem_singleton_self i₀)
      rw [hC_eq, _root_.dist_self] at hd1
      norm_num at hd1
  have hC_mem : C ∈ S.closedInterior := by
    rw [← S.convexHull_eq_closedInterior, ← hC_sum_I]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nonneg i) hsum_I
      (fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i))
  let G := (unitDistGraph E).induce S.closedInterior
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨C, hC_mem⟩, fun u ↦ ?_⟩
  rcases hI_card_ge2.eq_or_lt with hcard2 | hcard_gt2
  · obtain ⟨i₀, i₁, hi₀₁, hI_eq⟩ := Finset.card_eq_two.1 hcard2.symm
    have hd0 : dist C (S.points i₀) = 1 := hI_on i₀ (by rw [hI_eq]; simp)
    have hd1 : dist C (S.points i₁) = 1 := hI_on i₁ (by rw [hI_eq]; simp)
    have hw_sum2 : w i₀ + w i₁ = 1 := by
      rw [hI_eq, Finset.sum_pair hi₀₁] at hsum_I; exact hsum_I
    have hC_comb2 : w i₀ • S.points i₀ + w i₁ • S.points i₁ = C := by
      rw [hI_eq, Finset.sum_pair hi₀₁] at hC_sum_I; exact hC_sum_I
    have hw_half : w i₀ = 1 / 2 ∧ w i₁ = 1 / 2 := by
      have hsub0 : S.points i₀ - C = w i₁ • (S.points i₀ - S.points i₁) := by
        calc S.points i₀ - C
            = (w i₀ + w i₁) • S.points i₀ - (w i₀ • S.points i₀ + w i₁ • S.points i₁) := by
              rw [hw_sum2, one_smul, hC_comb2]
          _ = w i₁ • (S.points i₀ - S.points i₁) := by module
      have hsub1 : S.points i₁ - C = w i₀ • (S.points i₁ - S.points i₀) := by
        calc S.points i₁ - C
            = (w i₀ + w i₁) • S.points i₁ - (w i₀ • S.points i₀ + w i₁ • S.points i₁) := by
              rw [hw_sum2, one_smul, hC_comb2]
          _ = w i₀ • (S.points i₁ - S.points i₀) := by module
      have hdist_ne : dist (S.points i₀) (S.points i₁) ≠ 0 :=
        dist_ne_zero.2 (S.independent.injective.ne hi₀₁)
      have hn0 : 1 = w i₁ * dist (S.points i₀) (S.points i₁) := by
        rw [← hd0, _root_.dist_comm, dist_eq_norm, hsub0, norm_smul,
          Real.norm_of_nonneg (hw_nonneg i₁), ← dist_eq_norm]
      have hn1 : 1 = w i₀ * dist (S.points i₀) (S.points i₁) := by
        rw [← hd1, _root_.dist_comm, dist_eq_norm, hsub1, norm_smul,
          Real.norm_of_nonneg (hw_nonneg i₀), ← dist_eq_norm, _root_.dist_comm (S.points i₁)]
      have heq_w : w i₀ = w i₁ := mul_right_cancel₀ hdist_ne (by linarith)
      constructor <;> linarith
    have hC_mid : C = midpoint ℝ (S.points i₀) (S.points i₁) := by
      rw [← hC_comb2, hw_half.1, hw_half.2, midpoint_eq_smul_add, invOf_eq_inv, smul_add]
      norm_num
    have hd01 : dist (S.points i₀) (S.points i₁) = 2 := by
      have h1 : dist C (S.points i₀) = dist (S.points i₀) (S.points i₁) / 2 := by
        rw [hC_mid, dist_midpoint_left, Real.norm_of_nonneg zero_le_two, inv_mul_eq_div]
      linarith
    have hex_i₂ : ∃ i₂ : Fin (k + 1), i₂ ≠ i₀ ∧ i₂ ≠ i₁ := by
      have hne : (Finset.univ \ ({i₀, i₁} : Finset (Fin (k + 1)))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        have hsub_le : ({i₀, i₁} : Finset (Fin (k + 1))).card ≤ 2 := Finset.card_le_two
        have huniv_card : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
        omega
      obtain ⟨i₂, hi₂⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hi₂
      exact ⟨i₂, hi₂.1, hi₂.2⟩
    obtain ⟨i₂, hi₂₀, hi₂₁⟩ := hex_i₂
    let P₂' : E := (3 / 4 : ℝ) • C + (1 / 4 : ℝ) • S.points i₂
    have hP₂'_mem : P₂' ∈ S.closedInterior := by
      rw [← S.convexHull_eq_closedInterior]
      exact (convex_convexHull ℝ _) (S.convexHull_eq_closedInterior ▸ hC_mem)
        (subset_convexHull ℝ _ (mem_range_self i₂)) (by norm_num) (by norm_num) (by norm_num)
    have haff' : AffineIndependent ℝ ![S.points i₀, S.points i₁, P₂'] := by
      rw [affineIndependent_iff]
      intro s c hc_sum hc_comb
      let c₀ := if (0 : Fin 3) ∈ s then c 0 else 0
      let c₁ := if (1 : Fin 3) ∈ s then c 1 else 0
      let c₂ := if (2 : Fin 3) ∈ s then c 2 else 0
      have hc_univ_sum : c₀ + c₁ + c₂ = 0 := by
        have hfilt : Finset.univ.filter (fun m ↦ m ∈ s) = s := by ext m; simp
        have h1 : ∑ m : Fin 3, (if m ∈ s then c m else 0) = 0 := by
          rw [← Finset.sum_filter, hfilt]; exact hc_sum
        simp only [Fin.sum_univ_three] at h1
        linarith
      have hc_univ_comb : c₀ • S.points i₀ + c₁ • S.points i₁ + c₂ • P₂' = 0 := by
        have hfilt : Finset.univ.filter (fun m ↦ m ∈ s) = s := by ext m; simp
        have h1 : ∑ m : Fin 3, (if m ∈ s then c m else 0) • (![S.points i₀, S.points i₁, P₂'] m) =
            0 := by
          simp_rw [ite_smul, zero_smul]
          rw [← Finset.sum_filter, hfilt]
          exact hc_comb
        simp only [Fin.sum_univ_three] at h1
        calc c₀ • S.points i₀ + c₁ • S.points i₁ + c₂ • P₂'
            = (if (0 : Fin 3) ∈ s then c 0 else 0) • (![S.points i₀, S.points i₁, P₂'] 0) +
              (if (1 : Fin 3) ∈ s then c 1 else 0) • (![S.points i₀, S.points i₁, P₂'] 1) +
              (if (2 : Fin 3) ∈ s then c 2 else 0) • (![S.points i₀, S.points i₁, P₂'] 2) := rfl
          _ = 0 := h1
      let c' : Fin (k + 1) → ℝ := fun j ↦
        if j = i₀ then c₀ + (3 / 8 : ℝ) * c₂
        else if j = i₁ then c₁ + (3 / 8 : ℝ) * c₂
        else if j = i₂ then (1 / 4 : ℝ) * c₂
        else 0
      have hc'_sum : ∑ j : Fin (k + 1), c' j = 0 := by
        have hsub : ({i₀, i₁, i₂} : Finset (Fin (k + 1))) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [c', hj.1, hj.2.1, hj.2.2])]
        rw [Finset.sum_insert (by simp [hi₀₁, hi₂₀.symm]), Finset.sum_pair hi₂₁.symm]
        simp only [c', ↓reduceIte, hi₀₁.symm, hi₂₀, hi₂₁]
        linarith
      have hc'_comb : ∑ j : Fin (k + 1), c' j • S.points j = 0 := by
        have hsub : ({i₀, i₁, i₂} : Finset (Fin (k + 1))) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [c', hj.1, hj.2.1, hj.2.2])]
        rw [Finset.sum_insert (by simp [hi₀₁, hi₂₀.symm]), Finset.sum_pair hi₂₁.symm]
        simp only [c', ↓reduceIte, hi₀₁.symm, hi₂₀, hi₂₁]
        have hP₂'_exp : P₂' =
            (3 / 8 : ℝ) • S.points i₀ + (3 / 8 : ℝ) • S.points i₁ +
              (1 / 4 : ℝ) • S.points i₂ := by
          dsimp [P₂']
          rw [← hC_comb2, hw_half.1, hw_half.2]
          module
        rw [hP₂'_exp] at hc_univ_comb
        calc (c₀ + 3 / 8 * c₂) • S.points i₀ +
              ((c₁ + 3 / 8 * c₂) • S.points i₁ + (1 / 4 * c₂) • S.points i₂)
            = c₀ • S.points i₀ + c₁ • S.points i₁ +
                c₂ • ((3 / 8 : ℝ) • S.points i₀ + (3 / 8 : ℝ) • S.points i₁ +
                  (1 / 4 : ℝ) • S.points i₂) := by module
          _ = 0 := hc_univ_comb
      have hc'_zero := affineIndependent_iff.1 S.independent Finset.univ c' hc'_sum hc'_comb
      have hc2 : c₂ = 0 := by
        have hval := hc'_zero i₂ (Finset.mem_univ i₂)
        simp only [c', hi₂₀, hi₂₁, ↓reduceIte] at hval
        linarith
      have hc0 : c₀ = 0 := by
        have hval := hc'_zero i₀ (Finset.mem_univ i₀)
        simp only [c', ↓reduceIte, hc2, mul_zero, add_zero] at hval
        exact hval
      have hc1 : c₁ = 0 := by
        have hval := hc'_zero i₁ (Finset.mem_univ i₁)
        simp only [c', hi₀₁.symm, ↓reduceIte, hc2, mul_zero, add_zero] at hval
        exact hval
      intro m hm
      fin_cases m <;> simp_all [c₀, c₁, c₂]
    let T' : Affine.Simplex ℝ E 2 := ⟨![S.points i₀, S.points i₁, P₂'], haff'⟩
    have hT'_sub : T'.closedInterior ⊆ S.closedInterior := by
      rw [← T'.convexHull_eq_closedInterior, ← S.convexHull_eq_closedInterior]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro y ⟨m, rfl⟩
      fin_cases m
      · exact subset_convexHull ℝ _ (mem_range_self i₀)
      · exact subset_convexHull ℝ _ (mem_range_self i₁)
      · exact S.convexHull_eq_closedInterior ▸ hP₂'_mem
    have hdCP₂' : dist C P₂' ≤ 1 / 4 := by
      have hsub : P₂' - C = (1 / 4 : ℝ) • (S.points i₂ - C) := by
        dsimp [P₂']; module
      rw [_root_.dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num),
        ← dist_eq_norm, _root_.dist_comm]
      have hd2 := hmeb.1.dist_le (S.point_mem_closedInterior i₂)
      linarith
    have hobt_ip : ⟪S.points i₀ - P₂', S.points i₁ - P₂'⟫ < 0 := by
      have hd_p0 : dist (S.points i₀) P₂' ≤ 5 / 4 := by
        have htri : dist (S.points i₀) P₂' ≤ dist (S.points i₀) C + dist C P₂' :=
          dist_triangle _ _ _
        rw [_root_.dist_comm (S.points i₀) C, hd0] at htri
        linarith
      have hd_p1 : dist (S.points i₁) P₂' ≤ 5 / 4 := by
        have htri : dist (S.points i₁) P₂' ≤ dist (S.points i₁) C + dist C P₂' :=
          dist_triangle _ _ _
        rw [_root_.dist_comm (S.points i₁) C, hd1] at htri
        linarith
      have hdiff : S.points i₀ - S.points i₁ =
          (S.points i₀ - P₂') - (S.points i₁ - P₂') := by abel
      have hsq := @norm_sub_sq_real E _ _ (S.points i₀ - P₂') (S.points i₁ - P₂')
      rw [← hdiff, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hd01] at hsq
      nlinarith [dist_nonneg (x := S.points i₀) (y := P₂'),
        dist_nonneg (x := S.points i₁) (y := P₂')]
    have hobt' : IsObtuseTriangle T' := ⟨2, 0, 1, by decide, by decide, by decide, hobt_ip⟩
    have hmeb_T' : IsMinimalEnclosingBall T'.closedInterior C 1 := by
      have hm := IsObtuseAt.isMinimalEnclosingBall_midpoint (T := T') (i := 2) (j := 0) (k := 1)
        (by decide) (by decide) (by decide) hobt_ip
      have hmid_T' : midpoint ℝ (T'.points 0) (T'.points 1) = C := hC_mid.symm
      have hrad_T' : dist (T'.points 0) (T'.points 1) / 2 = 1 := by
        change dist (S.points i₀) (S.points i₁) / 2 = 1
        linarith
      rwa [hmid_T', hrad_T'] at hm
    have hT'_conn : ((unitDistGraph E).induce T'.closedInterior).Connected :=
      obtuseTriangle_connected T' hobt' hmeb_T'
    have hC_T' : C ∈ T'.closedInterior := by
      rw [← T'.convexHull_eq_closedInterior]
      have hC01 : (1 / 2 : ℝ) • T'.points 0 + (1 / 2 : ℝ) • T'.points 1 = C := by
        change (1 / 2 : ℝ) • S.points i₀ + (1 / 2 : ℝ) • S.points i₁ = C
        rw [← hC_comb2, hw_half.1, hw_half.2]
      rw [← hC01]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self 0))
        (subset_convexHull ℝ _ (mem_range_self 1)) (by norm_num) (by norm_num) (by norm_num)
    have hC_cov2 : C ∈ convexHull ℝ ({S.points i₀, S.points i₁} : Set E) := by
      rw [← hC_comb2]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (hw_nonneg i₀) (hw_nonneg i₁) hw_sum2
    have hu_cov : u.1 ∈ ⋃ P ∈ ({S.points i₀, S.points i₁} : Set E), perpHalfSpace C P := by
      rw [iUnion_perpHalfSpace_eq_univ hC_cov2]; exact mem_univ u.1
    simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff, exists_prop] at hu_cov
    obtain ⟨P, rfl | rfl, hu_half⟩ := hu_cov
    · obtain ⟨U, hU_seg, hdQU⟩ :=
        exists_dist_eq_one_on_segment_of_mem_perpHalfSpace hd0 hu_half (hmeb.1.2 u.2)
      have hU_T' : U ∈ T'.closedInterior := by
        rw [← T'.convexHull_eq_closedInterior]
        exact (convex_convexHull ℝ _).segment_subset
          (T'.convexHull_eq_closedInterior ▸ hC_T')
          (T'.convexHull_eq_closedInterior ▸ T'.point_mem_closedInterior 0) hU_seg
      have hreach_U := unitDistInduce_reachable_of_isometry isometry_id hT'_sub
        (hT'_conn ⟨C, hC_T'⟩ ⟨U, hU_T'⟩)
      have hadj : G.Adj ⟨U, hT'_sub hU_T'⟩ u := by
        change dist U u.1 = 1
        rwa [_root_.dist_comm]
      exact hreach_U.trans (Adj.reachable hadj)
    · obtain ⟨U, hU_seg, hdQU⟩ :=
        exists_dist_eq_one_on_segment_of_mem_perpHalfSpace hd1 hu_half (hmeb.1.2 u.2)
      have hU_T' : U ∈ T'.closedInterior := by
        rw [← T'.convexHull_eq_closedInterior]
        exact (convex_convexHull ℝ _).segment_subset
          (T'.convexHull_eq_closedInterior ▸ hC_T')
          (T'.convexHull_eq_closedInterior ▸ T'.point_mem_closedInterior 1) hU_seg
      have hreach_U := unitDistInduce_reachable_of_isometry isometry_id hT'_sub
        (hT'_conn ⟨C, hC_T'⟩ ⟨U, hU_T'⟩)
      have hadj : G.Adj ⟨U, hT'_sub hU_T'⟩ u := by
        change dist U u.1 = 1
        rwa [_root_.dist_comm]
      exact hreach_U.trans (Adj.reachable hadj)
  · set m := I.card - 1
    have hm_ge2 : 2 ≤ m := by omega
    have hm_card : m + 1 = I.card := by omega
    let e : Fin (m + 1) ≃ I := (Finset.equivFinOfCardEq hm_card.symm).symm
    let emb : Fin (m + 1) ↪ Fin (k + 1) :=
      ⟨fun j ↦ (e j).1, fun a b hab ↦ e.injective (Subtype.ext hab)⟩
    let F : Affine.Simplex ℝ E m := ⟨fun j ↦ S.points (e j).1, S.independent.comp_embedding emb⟩
    have hF_sub : F.closedInterior ⊆ S.closedInterior := by
      rw [← F.convexHull_eq_closedInterior, ← S.convexHull_eq_closedInterior]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro y ⟨j, rfl⟩
      exact subset_convexHull ℝ _ (mem_range_self (e j).1)
    let w' : Fin (m + 1) → ℝ := fun j ↦ w (e j).1
    have hw'_sum : ∑ j : Fin (m + 1), w' j = 1 := by
      rw [← hsum_I, ← Finset.sum_coe_sort I w]
      exact Equiv.sum_comp e (fun x : I ↦ w x.1)
    have hC_combF : Finset.univ.affineCombination ℝ F.points w' = C := by
      rw [Finset.affineCombination_eq_linear_combination Finset.univ F.points w' hw'_sum,
        ← hC_sum_I, ← Finset.sum_coe_sort I (fun i ↦ w i • S.points i)]
      exact Equiv.sum_comp e (fun x : I ↦ w x.1 • S.points x.1)
    have hC_F_int : C ∈ F.interior := by
      rw [← hC_combF, F.affineCombination_mem_interior_iff hw'_sum]
      have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      intro j
      have hj_pos : 0 < w' j := (Finset.mem_filter.1 (e j).2).2
      obtain ⟨j', hjj'⟩ := exists_ne j
      have hj'_pos : 0 < w' j' := (Finset.mem_filter.1 (e j').2).2
      refine ⟨hj_pos, ?_⟩
      rw [← hw'_sum]
      exact Finset.single_lt_sum hjj' (Finset.mem_univ j) (Finset.mem_univ j') hj'_pos
        (fun l _ _ ↦ (hw_nonneg (e l).1))
    have hF_sph : range F.points ⊆ sphere C 1 := by
      rintro _ ⟨j, rfl⟩
      exact mem_sphere.2 (_root_.dist_comm C (S.points (e j).1) ▸ hI_on (e j).1 (e j).2)
    have hC_F_mem : C ∈ F.closedInterior := F.interior_subset_closedInterior hC_F_int
    have hmeb_F : IsMinimalEnclosingBall F.closedInterior C 1 := by
      rw [← F.convexHull_eq_closedInterior] at hC_F_mem ⊢
      exact isMinimalEnclosingBall_convexHull_iff.2
        (isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere hF_sph hC_F_mem)
    have hF_conn : ((unitDistGraph E).induce F.closedInterior).Connected :=
      wellCenteredSimplex_connected hm_ge2 F ⟨C, 1, hmeb_F, hC_F_int⟩ hmeb_F
    have hC_covI : C ∈ convexHull ℝ (S.points '' (I : Set (Fin (k + 1)))) := by
      rw [← hC_sum_I]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nonneg i) hsum_I
        (fun i hi ↦ subset_convexHull ℝ _ (mem_image_of_mem S.points hi))
    have hu_cov : u.1 ∈ ⋃ P ∈ S.points '' (I : Set (Fin (k + 1))), perpHalfSpace C P := by
      rw [iUnion_perpHalfSpace_eq_univ hC_covI]; exact mem_univ u.1
    simp only [mem_iUnion, mem_image, Finset.mem_coe, exists_prop, exists_exists_and_eq_and]
      at hu_cov
    obtain ⟨i, hiI, hu_half⟩ := hu_cov
    obtain ⟨U, hU_seg, hdQU⟩ :=
      exists_dist_eq_one_on_segment_of_mem_perpHalfSpace (hI_on i hiI) hu_half (hmeb.1.2 u.2)
    let j_i : Fin (m + 1) := e.symm ⟨i, hiI⟩
    have hji_pt : F.points j_i = S.points i := by
      dsimp [F, j_i]
      rw [e.apply_symm_apply]
    have hU_F : U ∈ F.closedInterior := by
      rw [← F.convexHull_eq_closedInterior]
      exact (convex_convexHull ℝ _).segment_subset
        (F.convexHull_eq_closedInterior ▸ hC_F_mem)
        (F.convexHull_eq_closedInterior ▸ hji_pt ▸ F.point_mem_closedInterior j_i) hU_seg
    have hreach_U := unitDistInduce_reachable_of_isometry isometry_id hF_sub
      (hF_conn ⟨C, hC_F_mem⟩ ⟨U, hU_F⟩)
    have hadj : G.Adj ⟨U, hF_sub hU_F⟩ u := by
      change dist U u.1 = 1
      rwa [_root_.dist_comm]
    exact hreach_U.trans (Adj.reachable hadj)

/-! ### Short radial paths (`lem:OneRadiusThenAllRadii`) -/

/-- **Lemma 3.8 (`\label{lem:OneRadiusThenAllRadii}`)**: if `S` has minimal enclosing ball
`closedBall C 1` and `n` vertices at unit distance from `C`, then every point `u` on a radial
segment `segment ℝ C (S.points i₀)` can reach some point `v` on `segment ℝ C (S.points i₁)`
in at most `n - 1` unit steps inside `S.closedInterior`. -/
theorem oneRadiusThenAllRadii {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (S : Affine.Simplex ℝ E k) {C : E}
    (hmeb : IsMinimalEnclosingBall S.closedInterior C 1)
    {i₀ i₁ : Fin (k + 1)} (hi₀ : dist C (S.points i₀) = 1) (hi₁ : dist C (S.points i₁) = 1)
    {u : E} (hu : u ∈ segment ℝ C (S.points i₀)) :
    ∃ v ∈ segment ℝ C (S.points i₁),
      ∃ (hu_mem : u ∈ S.closedInterior) (hv_mem : v ∈ S.closedInterior),
        ((unitDistGraph E).induce S.closedInterior).Reachable ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ ∧
        ((unitDistGraph E).induce S.closedInterior).dist ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ ≤
          Fintype.card {i : Fin (k + 1) // dist C (S.points i) = 1} - 1 := by
  let V := {i : Fin (k + 1) // dist C (S.points i) = 1}
  let H : SimpleGraph V :=
    { Adj := fun a b ↦ a ≠ b ∧ S.points b.1 ∈ perpHalfSpace C (S.points a.1)
      symm := ⟨fun a b ⟨hne, hhalf⟩ ↦ by
        refine ⟨hne.symm, ?_⟩
        rw [mem_perpHalfSpace, real_inner_comm] at hhalf
        exact hhalf⟩
      loopless := ⟨fun a ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hC_sph := simplex_isMinimalEnclosingBall_mem_convexHull_sphere_inter S hmeb
  have hC_vert : C ∈ convexHull ℝ (S.points '' {i : Fin (k + 1) | dist C (S.points i) = 1}) :=
    convexHull_min (simplex_sphere_inter_subset_convexHull S hmeb.1)
      (convex_convexHull ℝ _) hC_sph
  have hC_mem : C ∈ S.closedInterior := by
    rw [← S.convexHull_eq_closedInterior]
    exact convexHull_mono (image_subset_range _ _) hC_vert
  have hH_conn : H.Connected := by
    rw [connected_iff_exists_forall_reachable]
    let a₀ : V := ⟨i₀, hi₀⟩
    refine ⟨a₀, fun b_target ↦ ?_⟩
    by_contra hnot_reach
    let A : Set V := {a : V | H.Reachable a₀ a}
    have ha₀_A : a₀ ∈ A := Reachable.refl a₀
    have hb_not_A : b_target ∉ A := hnot_reach
    let P_A : Set E := (fun a : V ↦ S.points a.1) '' A
    have hPA_ne : P_A.Nonempty := ⟨S.points a₀.1, mem_image_of_mem _ ha₀_A⟩
    have hPA_fin : P_A.Finite := (Set.toFinite A).image _
    have hPA_comp : IsCompact P_A := hPA_fin.isCompact
    let W : Submodule ℝ E := Submodule.span ℝ (insert C P_A)
    have hW_fin : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ (hPA_fin.insert C)
    let PA_W : Set W := {w : W | (w : E) ∈ P_A}
    have hPAW_ne : PA_W.Nonempty :=
      ⟨⟨S.points a₀.1, Submodule.subset_span (mem_insert_of_mem C (mem_image_of_mem _ ha₀_A))⟩,
        mem_image_of_mem _ ha₀_A⟩
    have hPAW_bdd : Bornology.IsBounded PA_W := by
      refine (Metric.isBounded_closedBall (x := ⟨C, Submodule.subset_span (mem_insert C _)⟩)
        (r := 1)).subset ?_
      rintro ⟨x, hxW⟩ ⟨a, _, rfl⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq]
      change dist (S.points a.1) C ≤ 1
      rw [_root_.dist_comm]
      exact a.2.le
    obtain ⟨⟨mW, r⟩, hmeb_W, _⟩ := existsUnique_isMinimalEnclosingBall hPAW_ne hPAW_bdd
    let m : E := (mW : E)
    have hr_nonneg : 0 ≤ r := hmeb_W.1.1
    have hm_dist_le : ∀ a ∈ A, dist m (S.points a.1) ≤ r := by
      intro a haA
      have hw : (⟨S.points a.1,
          Submodule.subset_span (mem_insert_of_mem C (mem_image_of_mem _ haA))⟩ : W) ∈ PA_W :=
        mem_image_of_mem _ haA
      have hd := hmeb_W.1.dist_le hw
      rwa [Subtype.dist_eq] at hd
    have hPAW_fin : PA_W.Finite := hPA_fin.preimage Subtype.val_injective.injOn
    have hmW_conv : mW ∈ convexHull ℝ (sphere mW r ∩ PA_W) :=
      isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact
        hPAW_ne hPAW_fin.isCompact hmeb_W
    have hm_conv_PA : m ∈ convexHull ℝ P_A := by
      have hsub : (W.subtype '' (sphere mW r ∩ PA_W)) ⊆ P_A := by
        rintro _ ⟨w, ⟨_, hwPA⟩, rfl⟩
        exact hwPA
      have himg : m ∈ convexHull ℝ (W.subtype '' (sphere mW r ∩ PA_W)) := by
        rw [← W.subtype.image_convexHull]
        exact mem_image_of_mem W.subtype hmW_conv
      exact convexHull_mono hsub himg
    let CW : W := ⟨C, Submodule.subset_span (mem_insert C _)⟩
    have henc_CW : IsEnclosingBall PA_W CW 1 := by
      refine ⟨zero_le_one, ?_⟩
      rintro ⟨x, hxW⟩ ⟨a, _, rfl⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq]
      change dist (S.points a.1) C ≤ 1
      rw [_root_.dist_comm]
      exact a.2.le
    have hr_le_one : r ≤ 1 := hmeb_W.2 CW 1 henc_CW
    have hm_ne_C : m ≠ C := by
      intro hmC
      have hC_conv_PA : C ∈ convexHull ℝ P_A := hmC ▸ hm_conv_PA
      have hcov_b : S.points b_target.1 ∈ ⋃ P ∈ P_A, perpHalfSpace C P := by
        rw [iUnion_perpHalfSpace_eq_univ hC_conv_PA]
        exact mem_univ _
      simp only [P_A, mem_iUnion, mem_image, exists_prop, exists_exists_and_eq_and] at hcov_b
      obtain ⟨a, haA, hhalf⟩ := hcov_b
      have hne_ab : a ≠ b_target := fun h ↦ hb_not_A (h ▸ haA)
      exact hb_not_A (haA.trans (Adj.reachable ⟨hne_ab, hhalf⟩))
    have hr_lt_one : r < 1 := by
      refine lt_of_le_of_ne hr_le_one fun hr1 ↦ hm_ne_C ?_
      have hmeb_CW : IsMinimalEnclosingBall PA_W CW 1 :=
        ⟨henc_CW, fun w s hws ↦ hr1 ▸ hmeb_W.2 w s hws⟩
      exact congrArg Subtype.val (hmeb_W.unique hPAW_ne hmeb_CW).1
    have hinner_A : ∀ a ∈ A, 0 < ⟪m - C, S.points a.1 - C⟫ := by
      intro a haA
      have hda := hm_dist_le a haA
      have hsplit : S.points a.1 - m = (S.points a.1 - C) - (m - C) := by abel
      have hsq_le : dist m (S.points a.1) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hda 2
      have hinner_comm : ⟪S.points a.1 - C, m - C⟫ = ⟪m - C, S.points a.1 - C⟫ :=
        (real_inner_comm (S.points a.1 - C) (m - C)).symm
      rw [_root_.dist_comm, dist_eq_norm, hsplit, @norm_sub_sq_real E,
        ← dist_eq_norm, _root_.dist_comm (S.points a.1) C, a.2, hinner_comm] at hsq_le
      have hnorm_pos : 0 < ‖m - C‖ := norm_pos_iff.2 (sub_ne_zero.2 hm_ne_C)
      nlinarith [sq_pos_of_pos hnorm_pos]
    have hinner_not_A : ∀ b : V, b ∉ A → 0 < ⟪m - C, S.points b.1 - C⟫ := by
      intro b hb_not
      let Hb : Set E := {x : E | 0 < ⟪S.points b.1 - C, x - C⟫}
      have hPA_Hb : P_A ⊆ Hb := by
        rintro _ ⟨a, haA, rfl⟩
        change 0 < ⟪S.points b.1 - C, S.points a.1 - C⟫
        by_contra hle
        push Not at hle
        have hne_ab : a ≠ b := fun h ↦ hb_not (h ▸ haA)
        have hadj : H.Adj a b := ⟨hne_ab, by
          rw [mem_perpHalfSpace, real_inner_comm]
          exact hle⟩
        exact hb_not (haA.trans (Adj.reachable hadj))
      have hHb_conv : Convex ℝ Hb := by
        intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
        change 0 < ⟪S.points b.1 - C, (α • x₁ + β • x₂) - C⟫
        have hsplit : (α • x₁ + β • x₂) - C = α • (x₁ - C) + β • (x₂ - C) := by
          calc (α • x₁ + β • x₂) - C = (α • x₁ + β • x₂) - (α + β) • C := by rw [hαβ, one_smul]
            _ = α • (x₁ - C) + β • (x₂ - C) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hsplit, inner_add_right, inner_smul_right, inner_smul_right]
        rcases hα.eq_or_lt with rfl | hα_pos
        · have hβ1 : β = 1 := by linarith
          change 0 < ⟪S.points b.1 - C, x₂ - C⟫ at hx₂
          rw [hβ1]; linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos hx₁) (mul_nonneg hβ (le_of_lt hx₂))
      have hm_Hb : m ∈ Hb := convexHull_min hPA_Hb hHb_conv hm_conv_PA
      change 0 < ⟪S.points b.1 - C, m - C⟫ at hm_Hb
      rwa [real_inner_comm]
    let Hm : Set E := {x : E | 0 < ⟪m - C, x - C⟫}
    have hV_Hm : S.points '' {i : Fin (k + 1) | dist C (S.points i) = 1} ⊆ Hm := by
      rintro _ ⟨i, hi, rfl⟩
      by_cases hiA : (⟨i, hi⟩ : V) ∈ A
      · exact hinner_A ⟨i, hi⟩ hiA
      · exact hinner_not_A ⟨i, hi⟩ hiA
    have hHm_conv : Convex ℝ Hm := by
      intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
      change 0 < ⟪m - C, (α • x₁ + β • x₂) - C⟫
      have hsplit : (α • x₁ + β • x₂) - C = α • (x₁ - C) + β • (x₂ - C) := by
        calc (α • x₁ + β • x₂) - C = (α • x₁ + β • x₂) - (α + β) • C := by rw [hαβ, one_smul]
          _ = α • (x₁ - C) + β • (x₂ - C) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsplit, inner_add_right, inner_smul_right, inner_smul_right]
      rcases hα.eq_or_lt with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        change 0 < ⟪m - C, x₂ - C⟫ at hx₂
        rw [hβ1]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos hx₁) (mul_nonneg hβ (le_of_lt hx₂))
    have hC_Hm : C ∈ Hm := convexHull_min hV_Hm hHm_conv hC_vert
    change 0 < ⟪m - C, C - C⟫ at hC_Hm
    simp at hC_Hm
  let G := (unitDistGraph E).induce S.closedInterior
  have hseg_sub : ∀ a : V, segment ℝ C (S.points a.1) ⊆ S.closedInterior := fun a ↦ by
    rw [← S.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ _).segment_subset
      (S.convexHull_eq_closedInterior ▸ hC_mem)
      (S.convexHull_eq_closedInterior ▸ S.point_mem_closedInterior a.1)
  have hwalk_bridge : ∀ {a b : V} (p : H.Walk a b) {x : E}
      (hx : x ∈ segment ℝ C (S.points a.1)),
      ∃ y ∈ segment ℝ C (S.points b.1),
        ∃ (hx_mem : x ∈ S.closedInterior) (hy_mem : y ∈ S.closedInterior),
          G.Reachable ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ ∧
          G.dist ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ ≤ p.length := by
    intro a b p
    induction p with
    | nil =>
      intro x hx
      exact ⟨x, hx, hseg_sub _ hx, hseg_sub _ hx, Reachable.refl _, by simp⟩
    | @cons a c b hadj p' ih =>
      intro x hx
      rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
      have hx_seg : s • C + t • S.points a.1 ∈ segment ℝ C (S.points a.1) :=
        ⟨s, t, hs, ht, hst, rfl⟩
      have hs_eq : s = 1 - t := by linarith
      have hsplit : (s • C + t • S.points a.1) - C = t • (S.points a.1 - C) := by
        rw [hs_eq]; module
      have hx_ball : s • C + t • S.points a.1 ∈ closedBall C 1 := by
        rw [mem_closedBall, dist_eq_norm, hsplit, norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm,
          _root_.dist_comm (S.points a.1) C, a.2, mul_one]
        linarith
      have hx_half_c : s • C + t • S.points a.1 ∈ perpHalfSpace C (S.points c.1) := by
        rw [mem_perpHalfSpace, hsplit, inner_smul_right]
        have hca : ⟪S.points c.1 - C, S.points a.1 - C⟫ ≤ 0 := by
          rw [real_inner_comm]
          exact hadj.2
        exact mul_nonpos_of_nonneg_of_nonpos ht hca
      obtain ⟨w, hw_seg, hdxw⟩ :=
        exists_dist_eq_one_on_segment_of_mem_perpHalfSpace c.2 hx_half_c hx_ball
      obtain ⟨y, hy_seg, hw_mem, hy_mem, hreach_wy, hdist_wy⟩ := ih hw_seg
      let u_pt : S.closedInterior := ⟨s • C + t • S.points a.1, hseg_sub a hx_seg⟩
      have hadj_G : G.Adj u_pt ⟨w, hw_mem⟩ := hdxw
      refine ⟨y, hy_seg, hseg_sub a hx_seg, hy_mem,
        (Adj.reachable hadj_G).trans hreach_wy, ?_⟩
      have htri := (Adj.reachable hadj_G).dist_triangle_left ⟨y, hy_mem⟩
      rw [G.dist_eq_one_iff_adj.2 hadj_G] at htri
      dsimp only [u_pt] at htri
      simp only [Walk.length_cons]
      omega
  obtain ⟨p, hp_path, _⟩ := hH_conn.exists_path_of_dist ⟨i₀, hi₀⟩ ⟨i₁, hi₁⟩
  have hp_len := hp_path.support_nodup.length_le_card
  rw [Walk.length_support] at hp_len
  obtain ⟨v, hv_seg, hu_mem, hv_mem, hreach, hdist⟩ := hwalk_bridge p hu
  dsimp only [G, V] at hdist hp_len
  exact ⟨v, hv_seg, hu_mem, hv_mem, hreach, by omega⟩

end Papers.arxiv_2102_12815
