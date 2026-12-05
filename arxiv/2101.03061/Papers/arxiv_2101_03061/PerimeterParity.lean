module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterOrbits

/-!
# Parity Dichotomy, Theorem 3, and Even-`n` Fagnano Families

Establishes the parity dichotomy for the full unfolding reflection of a convex `n`-gon (`5 ≤ n`),
Theorem 3 (``), and Remark 3 (``).

## Main declarations

* `unfold_parity_dichotomy`: for any unfolded minimum-perimeter orbit of `C`, the linear part of
  `fullUnfoldReflect C` fixes `C.edgeVec 0` when `Even n` and moves it when `Odd n`.
* `thm_perim_struct_part1`: uniqueness (up to convex hull) when `Odd n` or `s ≠ allUnusedSeq n`.
* `rem_evenn`: when `Even n` and an all-`N` minimizer exists, `validUnfoldedParams C = Ioo a b`
  with `0 ≤ a < b ≤ 1`, and every `τ ∈ Ioo a b` yields an all-`N` minimizer.
* `thm_perim_struct_part2`: when `Even n` and `s = allUnusedSeq n`, either no minimizer exists
  or infinitely many with distinct convex hulls exist and corresponding sides are positively
  parallel.
* `thm_perim_struct`: combined statement of Theorem 3 (``).

## Source correspondence

* `arxiv_re_revised.tex` (``,
  lines 253–298):
  - ``: `thm_perim_struct`, `thm_perim_struct_part1`,
    `thm_perim_struct_part2`.
  - ``: `rem_evenn`.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2101_03061

section Helpers

private lemma finRotate_val_eq {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

private lemma val_iterate_finRotate {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih => rw [Function.iterate_succ_apply', finRotate_val_eq, ih, Nat.mod_add_mod, add_assoc]

private lemma iterate_finRotate_zero_eq {n : ℕ} [NeZero n] (k : Fin n) :
    (finRotate n)^[k.val] (0 : Fin n) = k :=
  Fin.ext (by rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt k.isLt])

private lemma iterate_finRotate_n {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n)^[n] i = i :=
  Fin.ext (by rw [val_iterate_finRotate, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])

private lemma iterate_rotate_apply {P : Type*} {m : ℕ} (Q : Polygon P m) (r : ℕ) (k : Fin m) :
    (Polygon.rotate^[r] Q) k = Q ((finRotate m)^[r] k) := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, rotate_apply, Function.iterate_succ_apply']

private lemma hull_iterate_rotate {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (Q : Polygon E m) (r : ℕ) : (Polygon.rotate^[r] Q).hull ℝ = Q.hull ℝ := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, hull_rotate]

private lemma edgeVec_iterate_rotate {E : Type*} [AddCommGroup E] {m : ℕ}
    (Q : Polygon E m) (r : ℕ) (k : Fin m) :
    (Polygon.rotate^[r] Q).edgeVec k = Q.edgeVec ((finRotate m)^[r] k) := by
  rw [edgeVec_def, edgeVec_def, iterate_rotate_apply, iterate_rotate_apply,
    ← Function.iterate_succ_apply (finRotate m) r k, Function.iterate_succ_apply']

private lemma linearIsometryEquiv_eq_id_of_det_one_of_fix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}
    (M : E ≃ₗᵢ[ℝ] E) (hdet : LinearMap.det M.toLinearMap = 1) {d : E} (hd : d ≠ 0)
    (hfix : M d = d) (x : E) : M x = x := by
  have hi : ⟪d, M x - x⟫ = 0 := by
    rw [inner_sub_right]; nth_rw 1 [← hfix]; rw [M.inner_map_map, sub_self]
  have ha : o.areaForm d (M x - x) = 0 := by
    rw [map_sub]; nth_rw 1 [← hfix]
    have hcomp := o.areaForm_comp_linearMap M.toLinearMap d x
    change o.areaForm (M d) (M x) = LinearMap.det M.toLinearMap * o.areaForm d x at hcomp
    rw [hfix, hdet, one_mul] at hcomp; rw [hfix, hcomp, sub_self]
  have hpyth := o.inner_sq_add_areaForm_sq d (M x - x)
  rw [hi, ha] at hpyth; simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hpyth
  have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hpyth.symm).resolve_left hd2)))

private lemma edgeReflection_linear_involutive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (C : Polygon E n) (i : Fin n) (v : E) :
    (edgeReflection C i).linear ((edgeReflection C i).linear v) = v := by
  have h := (edgeReflection C i).map_vsub (C i + v) (C i)
  have h2 := (edgeReflection C i).map_vsub (edgeReflection C i (C i + v)) (edgeReflection C i (C i))
  rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left] at h
  rw [vsub_eq_sub, vsub_eq_sub, edgeReflection_involutive C i, edgeReflection_involutive C i,
    add_sub_cancel_left] at h2
  change (edgeReflection C i).linear v = _ at h
  change (edgeReflection C i).linear _ = _ at h2
  rwa [← h] at h2

private lemma areaForm_edgeVec_openEdge_next_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (e : Fin n) {x : E}
    (hx : x ∈ openEdgeSet C (finRotate n e)) :
    0 < o.areaForm (C.edgeVec e) (x - C e) := by
  obtain ⟨s, ⟨hs0, -⟩, hse⟩ := (mem_openEdgeSet_iff_mem_edgePath C _).mp hx
  have hsub : x - C e = (1 - s) • (C (finRotate n e) - C e) +
      s • (C (finRotate n (finRotate n e)) - C e) := by
    rw [← hse]; change AffineMap.lineMap _ _ s - C e = _
    rw [AffineMap.lineMap_apply_module]; module
  rw [edgeVec_def, vsub_eq_sub, hsub, map_add, map_smul, map_smul, o.areaForm_apply_self,
    smul_zero, zero_add, smul_eq_mul]
  have hpos := hC.areaForm_edgeVec_pos e
  rw [edgeVec_def, edgeVec_def, vsub_eq_sub, vsub_eq_sub] at hpos
  rw [show C (finRotate n (finRotate n e)) - C e =
      (C (finRotate n (finRotate n e)) - C (finRotate n e)) + (C (finRotate n e) - C e) by abel,
    map_add, o.areaForm_apply_self, add_zero]
  exact mul_pos hs0 hpos

end Helpers

section ParityTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

/-- **Parity dichotomy for the full unfolding reflection**: if `Q` is a minimum-perimeter
inscribed polygon realizing an unfolded orbit `IsUnfoldedOrbit C τ₀ Q`, then the linear part of
`fullUnfoldReflect C` fixes `C.edgeVec 0` if `Even n`, and moves `C.edgeVec 0` if `Odd n`. -/
theorem unfold_parity_dichotomy {n : ℕ} [NeZero n] {C Q : Polygon E n} {τ₀ : ℝ}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    (hOrb : IsUnfoldedOrbit C τ₀ Q) :
    (Odd n → (fullUnfoldReflect C).linear (C.edgeVec 0) ≠ C.edgeVec 0) ∧
      (Even n → (fullUnfoldReflect C).linear (C.edgeVec 0) = C.edgeVec 0) := by
  let L : E ≃ₗᵢ[ℝ] E := (fullUnfoldReflect C).linearIsometryEquiv
  let R₀ : E ≃ᵃⁱ[ℝ] E := edgeReflection C 0
  let M : E ≃ₗᵢ[ℝ] E := L.trans R₀.linearIsometryEquiv
  have hdetM : LinearMap.det M.toLinearMap = (-1 : ℝ) ^ n := by
    have hcomp : M.toLinearMap = R₀.linear.toLinearMap.comp L.toLinearMap := by ext x; rfl
    have hL : LinearMap.det L.toLinearMap = (-1 : ℝ) ^ (n - 1) := by
      change LinearMap.det (fullUnfoldReflect C).linear.toLinearMap = _
      rw [fullUnfoldReflect_def]
      exact det_linear_unfoldReflect o hC (finRotate n 0) (n - 1)
    rw [hcomp, LinearMap.det_comp, det_linear_edgeReflection o hC 0, hL,
      show (-1 : ℝ) * (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ ((n - 1) + 1) by rw [pow_succ'],
      Nat.sub_add_cancel (by omega)]
  set d := Q (finRotate n 0) - Q 0
  have hd0 : d ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hinj := hQ.isInscribedIn.isStrictlyPosConvex.injective h
    have hv := congrArg Fin.val hinj
    rw [finRotate_val_eq, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  obtain ⟨μ, hμ0, hμn, hμm, hμeq⟩ := unfolded_points_param (by omega) hOrb
  have hLd : L d = μ 1 • unfoldVec C τ₀ := by
    have hy0 := hμeq 0 (by omega); simp only [show (0 : ℕ) < n by omega, ↓reduceIte,
      Function.iterate_zero_apply, suffixUnfold_zero, hμ0, AffineMap.lineMap_apply_zero] at hy0
    have hy1 := hμeq 1 (by omega); simp only [show (1 : ℕ) < n by omega, ↓reduceIte,
      Function.iterate_one] at hy1
    have hF1 : fullUnfoldReflect C (Q (finRotate n 0)) =
        suffixUnfold C 1 (Q (finRotate n 0)) := by
      rw [← suffixUnfold_zero, suffixUnfold_step C (by omega)]
      change suffixUnfold C 1 (edgeReflection C (finRotate n 0) (Q (finRotate n 0))) = _
      rw [edgeReflection_apply_of_mem_edgeLine C _
        (openEdgeSet_subset_edgeLine C _ (hOrb.mem_openEdge _))]
    have hmap := (fullUnfoldReflect C).map_vsub (Q (finRotate n 0)) (Q 0)
    rw [vsub_eq_sub, vsub_eq_sub, hF1, hy1, hy0] at hmap
    change L d = _ at hmap
    rw [hmap, unfoldVec_def, AffineMap.lineMap_apply_module]; module
  have hprev_eq : (finRotate n)^[n - 1] (0 : Fin n) = (finRotate n).symm 0 :=
    (finRotate n).eq_symm_apply.mpr (by
      rw [← Function.iterate_succ_apply' (finRotate n), show (n - 1).succ = n by omega,
        iterate_finRotate_n])
  have hlast : Q 0 - Q ((finRotate n).symm 0) = (1 - μ (n - 1)) • unfoldVec C τ₀ := by
    have hy_last := hμeq (n - 1) (by omega)
    simp only [show n - 1 < n by omega, ↓reduceIte, suffixUnfold_last, hprev_eq] at hy_last
    have hy_n := hμeq n le_rfl; simp only [lt_irrefl, ↓reduceIte, hμn,
      AffineMap.lineMap_apply_one] at hy_n
    change Q ((finRotate n).symm 0) = _ at hy_last
    rw [hy_last, hy_n, unfoldVec_def, AffineMap.lineMap_apply_module]; module
  have hopt0 := hQ.mem_openSegment_edgeReflection_at_openEdgeSet hC hn (hOrb.mem_openEdge 0)
  rw [openSegment_eq_image_lineMap] at hopt0
  obtain ⟨s, ⟨hs0, hs1⟩, hse⟩ := hopt0
  have hRd_eq : R₀.linear d = ((1 - s) / s * (1 - μ (n - 1))) • unfoldVec C τ₀ := by
    have hfix0 : R₀ (Q 0) = Q 0 :=
      edgeReflection_apply_of_mem_edgeLine C 0
        (openEdgeSet_subset_edgeLine C 0 (hOrb.mem_openEdge 0))
    have hmap := R₀.map_vsub (Q (finRotate n 0)) (Q 0)
    rw [vsub_eq_sub, vsub_eq_sub, hfix0] at hmap
    change R₀.linear d = R₀ (Q (finRotate n 0)) - Q 0 at hmap
    rw [AffineMap.lineMap_apply_module] at hse
    have hsc : s • (R₀ (Q (finRotate n 0)) - Q 0) =
        (1 - s) • (Q 0 - Q ((finRotate n).symm 0)) := by
      have h1 : (1 - s) • Q ((finRotate n).symm 0) + s • R₀ (Q (finRotate n 0)) = Q 0 := hse
      have h2 : (1 - s) • Q 0 + s • Q 0 = Q 0 := by rw [← add_smul, sub_add_cancel, one_smul]
      have h3 : s • R₀ (Q (finRotate n 0)) - s • Q 0 =
          (1 - s) • Q 0 - (1 - s) • Q ((finRotate n).symm 0) := by
        have := h1.trans h2.symm
        calc s • R₀ (Q (finRotate n 0)) - s • Q 0
            = ((1 - s) • Q ((finRotate n).symm 0) + s • R₀ (Q (finRotate n 0))) -
                (1 - s) • Q ((finRotate n).symm 0) - s • Q 0 := by abel
          _ = ((1 - s) • Q 0 + s • Q 0) - (1 - s) • Q ((finRotate n).symm 0) - s • Q 0 := by
                rw [this]
          _ = _ := by abel
      rw [smul_sub, smul_sub]; exact h3
    have hdiv := congrArg (s⁻¹ • ·) hsc
    rw [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, smul_smul, hlast, smul_smul, ← hmap] at hdiv
    rw [hdiv]; congr 1; field_simp [hs0.ne']
  have hμ1_pos : 0 < μ 1 := by rw [← hμ0]; exact hμm 0 (by omega)
  have hμlast_pos : 0 < 1 - μ (n - 1) := by
    have := hμm (n - 1) (by omega); rw [show n - 1 + 1 = n by omega, hμn] at this; linarith
  have hc2_pos : 0 < (1 - s) / s * (1 - μ (n - 1)) :=
    mul_pos (div_pos (sub_pos.mpr hs1) hs0) hμlast_pos
  have hv0 : unfoldVec C τ₀ ≠ 0 := fun hv ↦ hd0 (by
    have h0 : L d = 0 := by rw [hLd, hv, smul_zero]
    exact L.injective (h0.trans (map_zero L).symm))
  have hnorm_eq : μ 1 * ‖unfoldVec C τ₀‖ = ((1 - s) / s * (1 - μ (n - 1))) * ‖unfoldVec C τ₀‖ := by
    have h1 : ‖L d‖ = ‖d‖ := L.norm_map d
    have h2 : ‖R₀.linear d‖ = ‖d‖ := R₀.linearIsometryEquiv.norm_map d
    rw [hLd, norm_smul, Real.norm_eq_abs, abs_of_pos hμ1_pos] at h1
    rw [hRd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc2_pos] at h2
    linarith
  have hc_eq : μ 1 = (1 - s) / s * (1 - μ (n - 1)) :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0) hnorm_eq
  have hLR_d : L d = R₀.linear d := by rw [hLd, hRd_eq, hc_eq]
  have hMd : M d = d := by
    change R₀.linear (L d) = d
    rw [hLR_d]; exact edgeReflection_linear_involutive C 0 d
  have hR0_u : R₀.linear (C.edgeVec 0) = C.edgeVec 0 := edgeReflection_linear_apply_edgeVec C 0
  refine ⟨fun hodd hLu ↦ ?_, fun heven ↦ ?_⟩
  · have hMu : M (C.edgeVec 0) = C.edgeVec 0 := by
      change R₀.linear (L (C.edgeVec 0)) = C.edgeVec 0
      rw [show L (C.edgeVec 0) = C.edgeVec 0 from hLu, hR0_u]
    have harea := o.areaForm_comp_linearMap M.toLinearMap (C.edgeVec 0) d
    change o.areaForm (M (C.edgeVec 0)) (M d) = LinearMap.det M.toLinearMap * _ at harea
    rw [hMu, hMd, hdetM, hodd.neg_one_pow] at harea
    have hpos : 0 < o.areaForm (C.edgeVec 0) d := by
      have h1 := areaForm_edgeVec_openEdge_next_pos hC 0 (hOrb.mem_openEdge (finRotate n 0))
      have hq0 : Q 0 - C 0 = τ₀ • C.edgeVec 0 := by
        rw [hOrb.start_eq, startPoint_eq_add_smul]; abel
      rw [show d = (Q (finRotate n 0) - C 0) - τ₀ • C.edgeVec 0 by
            rw [← hq0]; dsimp only [d]; abel,
        map_sub, map_smul, o.areaForm_apply_self, smul_zero, sub_zero]
      exact h1
    linarith
  · have hdet1 : LinearMap.det M.toLinearMap = 1 := by rw [hdetM, heven.neg_one_pow]
    have hMu := linearIsometryEquiv_eq_id_of_det_one_of_fix (o := o) M hdet1 hd0 hMd (C.edgeVec 0)
    change R₀.linear (L (C.edgeVec 0)) = C.edgeVec 0 at hMu
    have h2 := congrArg R₀.linear hMu
    rw [edgeReflection_linear_involutive C 0, hR0_u] at h2
    exact h2

/-- **Theorem 3(i)** (``): if `Odd n` or `s ≠ allUnusedSeq n`, then any
two minimum-perimeter inscribed polygons `Q₁, Q₂` with `cyclicSeq C Q₁ = cyclicSeq C Q₂ = s` have
the same convex hull. -/
theorem thm_perim_struct_part1 {n m₁ m₂ : ℕ} {C : Polygon E n} {Q₁ : Polygon E m₁}
    {Q₂ : Polygon E m₂} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ₁ : IsMinPerimeterInscribed o C Q₁) (hQ₂ : IsMinPerimeterInscribed o C Q₂)
    {s : Fin n → VertexStatus} (hs₁ : cyclicSeq C Q₁ = s) (hs₂ : cyclicSeq C Q₂ = s)
    (hcond : Odd n ∨ s ≠ allUnusedSeq n) : Q₁.hull ℝ = Q₂.hull ℝ := by
  by_cases hne : s ≠ allUnusedSeq n
  · exact exists_unique_hull_of_cyclicSeq_ne_allUnused hC hn hQ₁ hQ₂ (hs₁.trans hs₂.symm)
      (hs₁.symm ▸ hne)
  · push Not at hne; subst hne
    have hodd : Odd n := hcond.resolve_right (not_not.mpr rfl)
    have hm₁ : m₁ = n := hQ₁.card_vertices_eq_of_cyclicSeq_eq_allUnused hC hn hs₁
    have hm₂ : m₂ = n := hQ₂.card_vertices_eq_of_cyclicSeq_eq_allUnused hC hn hs₂
    subst m₁; subst m₂
    have : NeZero n := ⟨by omega⟩
    obtain ⟨τ₁, r₁, hOrb₁, hmin₁⟩ := rem_alln_forward hC hn hQ₁ hs₁
    obtain ⟨τ₂, r₂, hOrb₂, hmin₂⟩ := rem_alln_forward hC hn hQ₂ hs₂
    have hQ₁_rot : IsMinPerimeterInscribed o C (Polygon.rotate^[r₁] Q₁) :=
      (rem_alln_converse hC hn hOrb₁ hmin₁).1
    have hw_ne : C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0) ≠ 0 :=
      sub_ne_zero.mpr ((unfold_parity_dichotomy hC hn hQ₁_rot hOrb₁).1 hodd).symm
    have hlen_eq : unfoldedLength C τ₁ = unfoldedLength C τ₂ :=
      le_antisymm (hmin₁ τ₂ (by rw [validUnfoldedParams_def]; exact ⟨_, hOrb₂⟩))
        (hmin₂ τ₁ (by rw [validUnfoldedParams_def]; exact ⟨_, hOrb₁⟩))
    have hinner := inner_unfoldVec_eq_zero_of_isLocalMin (isOpen_validUnfoldedParams hC (by omega))
      (by rw [validUnfoldedParams_def]; exact ⟨_, hOrb₁⟩) hmin₁
    have hsq := unfoldedLength_sq_expand C τ₁ (τ₂ - τ₁)
    rw [add_sub_cancel, hinner, mul_zero, add_zero, hlen_eq] at hsq
    have hzero :
        (τ₂ - τ₁) ^ 2 * ‖C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)‖ ^ 2 = 0 := by
      linarith
    have hτ_eq : τ₂ = τ₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))))
    subst hτ_eq
    have heq := IsUnfoldedOrbit.eq_of_eq_param hC (by omega) hOrb₁ hOrb₂
    rw [← hull_iterate_rotate Q₁ r₁, ← hull_iterate_rotate Q₂ r₂, heq]

/-- **Remark 3** (``): if `Even n` and there exists a minimum-perimeter inscribed
polygon with `cyclicSeq C Q = allUnusedSeq n`, then `validUnfoldedParams C = Ioo a b` for some
`0 ≤ a < b ≤ 1`, and every `τ ∈ Ioo a b` produces a minimum-perimeter inscribed polygon
`IsUnfoldedOrbit C τ Q` with `cyclicSeq C Q = allUnusedSeq n`. -/
theorem rem_evenn {n : ℕ} [NeZero n] {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (heven : Even n)
    (hex : ∃ (m : ℕ) (Q : Polygon E m),
      IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ validUnfoldedParams C = Ioo a b ∧
      ∀ τ ∈ Ioo a b, ∃ Q : Polygon E n, IsUnfoldedOrbit C τ Q ∧
        IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n := by
  obtain ⟨m₀, Q₀, hQ₀, hs₀⟩ := hex
  have hm₀ : m₀ = n := hQ₀.card_vertices_eq_of_cyclicSeq_eq_allUnused hC hn hs₀
  subst m₀
  obtain ⟨τ₀, r₀, hOrb₀, hmin₀⟩ := rem_alln_forward hC hn hQ₀ hs₀
  have hQ₀' := (rem_alln_converse hC hn hOrb₀ hmin₀).1
  have hLu : (fullUnfoldReflect C).linear (C.edgeVec 0) = C.edgeVec 0 :=
    (unfold_parity_dichotomy hC hn hQ₀' hOrb₀).2 heven
  have hv_const : ∀ τ : ℝ, unfoldVec C τ = unfoldVec C τ₀ := fun τ ↦ by
    rw [unfoldVec_eq_affine, unfoldVec_eq_affine, hLu, sub_self, smul_zero, smul_zero]
  have hlen_const : ∀ τ : ℝ, unfoldedLength C τ = unfoldedLength C τ₀ := fun τ ↦ by
    rw [unfoldedLength_def, unfoldedLength_def, dist_eq_norm, dist_eq_norm,
      ← unfoldVec_def, ← unfoldVec_def, hv_const τ]
  have hps_aff : ∀ (τ₁ τ₂ α β : ℝ), α + β = 1 →
      unfoldedEndPoint C (α * τ₁ + β * τ₂) =
        α • unfoldedEndPoint C τ₁ + β • unfoldedEndPoint C τ₂ := fun τ₁ τ₂ α β hab ↦ by
    rw [unfoldedEndPoint_eq_add_smul, unfoldedEndPoint_eq_add_smul, unfoldedEndPoint_eq_add_smul]
    calc fullUnfoldReflect C (C 0) + (α * τ₁ + β * τ₂) • (fullUnfoldReflect C).linear (C.edgeVec 0)
        = (α + β) • fullUnfoldReflect C (C 0) +
            (α * τ₁ + β * τ₂) • (fullUnfoldReflect C).linear (C.edgeVec 0) := by rw [hab, one_smul]
      _ = _ := by module
  have hlam_aff : ∀ (r : ℕ) (τ₁ τ₂ α β : ℝ), α + β = 1 →
      orbitLam o C r (α * τ₁ + β * τ₂) = α * orbitLam o C r τ₁ + β * orbitLam o C r τ₂ := by
    intro r τ₁ τ₂ α β hab
    by_cases hr0 : r = 0
    · subst hr0; simp [orbitLam_def]
    · by_cases hrn : r < n
      · simp only [orbitLam_def, hr0, hrn, ↓reduceIte, hv_const]
        have hdiff : unfoldVert C r - unfoldedEndPoint C (α * τ₁ + β * τ₂) =
            α • (unfoldVert C r - unfoldedEndPoint C τ₁) +
              β • (unfoldVert C r - unfoldedEndPoint C τ₂) := by
          rw [hps_aff τ₁ τ₂ α β hab]
          calc unfoldVert C r - (α • unfoldedEndPoint C τ₁ + β • unfoldedEndPoint C τ₂)
              = (α + β) • unfoldVert C r -
                  (α • unfoldedEndPoint C τ₁ + β • unfoldedEndPoint C τ₂) := by rw [hab, one_smul]
            _ = _ := by module
        rw [hdiff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      · simp only [orbitLam_def, hr0, hrn, ↓reduceIte]; linarith
  have hsfun_aff : ∀ (r : ℕ) (τ₁ τ₂ α β : ℝ), α + β = 1 →
      orbitSfun o C r (α * τ₁ + β * τ₂) = α * orbitSfun o C r τ₁ + β * orbitSfun o C r τ₂ := by
    intro r τ₁ τ₂ α β hab
    simp only [orbitSfun_def, hv_const]
    have hdiff : unfoldVert C r - unfoldedEndPoint C (α * τ₁ + β * τ₂) =
        α • (unfoldVert C r - unfoldedEndPoint C τ₁) +
          β • (unfoldVert C r - unfoldedEndPoint C τ₂) := by
      rw [hps_aff τ₁ τ₂ α β hab]
      calc unfoldVert C r - (α • unfoldedEndPoint C τ₁ + β • unfoldedEndPoint C τ₂)
          = (α + β) • unfoldVert C r -
              (α • unfoldedEndPoint C τ₁ + β • unfoldedEndPoint C τ₂) := by rw [hab, one_smul]
        _ = _ := by module
    rw [hdiff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hconv : Convex ℝ (validUnfoldedParams C) := by
    intro τ₁ hτ₁ τ₂ hτ₂ α β hα hβ hab
    rw [validUnfoldedParams_def] at hτ₁ hτ₂ ⊢
    simp only [smul_eq_mul]
    obtain ⟨Q₁, hQ₁⟩ := hτ₁
    obtain ⟨Q₂, hQ₂⟩ := hτ₂
    obtain ⟨htr₁, hs₁, hm₁, -⟩ := orbit_params_of_isUnfoldedOrbit hC (by omega) hQ₁
    obtain ⟨-, hs₂, hm₂, -⟩ := orbit_params_of_isUnfoldedOrbit hC (by omega) hQ₂
    have hpos_comb : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < α * x + β * y := fun hx hy ↦ by
      rcases eq_or_lt_of_le hα with rfl | hαp
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simpa using hy
      · nlinarith
    have hlt_comb : ∀ {x y : ℝ}, x < 1 → y < 1 → α * x + β * y < 1 := fun hx hy ↦ by
      have := hpos_comb (sub_pos.mpr hx) (sub_pos.mpr hy); nlinarith
    refine ⟨orbitPoly o C (α * τ₁ + β * τ₂), isUnfoldedOrbit_orbitPoly (by omega)
      ⟨hpos_comb hQ₁.param_mem.1 hQ₂.param_mem.1, hlt_comb hQ₁.param_mem.2 hQ₂.param_mem.2⟩
      (fun r _ ↦ by rw [hv_const (α * τ₁ + β * τ₂), ← hv_const τ₁]; exact htr₁ r)
      (fun r hr1 ↦ by
        rw [hsfun_aff r.val τ₁ τ₂ α β hab]
        exact ⟨hpos_comb (hs₁ r hr1).1 (hs₂ r hr1).1, hlt_comb (hs₁ r hr1).2 (hs₂ r hr1).2⟩)
      (fun r ↦ by
        rw [hlam_aff r.val τ₁ τ₂ α β hab, hlam_aff (r.val + 1) τ₁ τ₂ α β hab]
        have := hpos_comb (sub_pos.mpr (hm₁ r)) (sub_pos.mpr (hm₂ r)); linarith)⟩
  have hopen := isOpen_validUnfoldedParams hC (by omega)
  have hsub := validUnfoldedParams_subset_Ioo C
  have hτ₀_mem : τ₀ ∈ validUnfoldedParams C := by rw [validUnfoldedParams_def]; exact ⟨_, hOrb₀⟩
  have hne : (validUnfoldedParams C).Nonempty := ⟨τ₀, hτ₀_mem⟩
  have hbdd_below : BddBelow (validUnfoldedParams C) := ⟨0, fun x hx ↦ (hsub hx).1.le⟩
  have hbdd_above : BddAbove (validUnfoldedParams C) := ⟨1, fun x hx ↦ (hsub hx).2.le⟩
  set a := sInf (validUnfoldedParams C)
  set b := sSup (validUnfoldedParams C)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen τ₀ hτ₀_mem
  have hmem_l : τ₀ - δ / 2 ∈ validUnfoldedParams C :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hmem_r : τ₀ + δ / 2 ∈ validUnfoldedParams C :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have ha_lt : a < τ₀ := lt_of_le_of_lt (csInf_le hbdd_below hmem_l) (by linarith)
  have hb_gt : τ₀ < b := lt_of_lt_of_le (by linarith) (le_csSup hbdd_above hmem_r)
  have ha0 : 0 ≤ a := le_csInf hne fun x hx ↦ (hsub hx).1.le
  have hb1 : b ≤ 1 := csSup_le hne fun x hx ↦ (hsub hx).2.le
  have heq_Ioo : validUnfoldedParams C = Ioo a b := by
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨ε, hε_pos, hεb⟩ := Metric.isOpen_iff.mp hopen x hx
      have hxl : x - ε / 2 ∈ validUnfoldedParams C :=
        hεb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have hxr : x + ε / 2 ∈ validUnfoldedParams C :=
        hεb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hbdd_below hxl) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hbdd_above hxr)⟩
    · obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hne hx.1
      obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hne hx.2
      have hden : 0 < y₂ - y₁ := by linarith
      have hmem := hconv hy₁ hy₂ (a := (y₂ - x) / (y₂ - y₁)) (b := (x - y₁) / (y₂ - y₁))
        (div_nonneg (by linarith) hden.le) (div_nonneg (by linarith) hden.le)
        (by field_simp [hden.ne']; ring)
      have hx_eq : (y₂ - x) / (y₂ - y₁) * y₁ + (x - y₁) / (y₂ - y₁) * y₂ = x := by
        field_simp [hden.ne']; ring
      simpa only [smul_eq_mul, hx_eq] using hmem
  refine ⟨a, b, ha0, ha_lt.trans hb_gt, hb1, heq_Ioo, fun τ hτ ↦ ?_⟩
  have hτ_val : τ ∈ validUnfoldedParams C := heq_Ioo ▸ hτ
  rw [validUnfoldedParams_def] at hτ_val
  obtain ⟨Q, hOrb⟩ := hτ_val
  obtain ⟨hminQ, hsQ⟩ := rem_alln_converse hC hn hOrb
    (fun τ' _ ↦ by rw [hlen_const τ, hlen_const τ'])
  exact ⟨Q, hOrb, hminQ, hsQ⟩

private lemma eq_zero_of_mem_hull_of_areaForm_edgeVec_zero {n : ℕ} [NeZero n] {C Q : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : ∀ k : Fin n, Q k ∈ openEdgeSet C k)
    {x : E} (hx : x ∈ Q.hull ℝ) (hzero : o.areaForm (C.edgeVec 0) (x - C 0) = 0) : x = Q 0 := by
  have hmem_range : x ∈ convexHull ℝ (Set.range Q) := by rwa [hull_def] at hx
  rw [convexHull_range_eq_exists_affineCombination] at hmem_range
  obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hmem_range
  have hq_pos : ∀ k : Fin n, k ≠ 0 → 0 < o.areaForm (C.edgeVec 0) (Q k - C 0) := fun k hk ↦ by
    obtain ⟨t, ⟨ht0, ht1⟩, htk⟩ := (mem_openEdgeSet_iff_mem_edgePath C k).mp (hQ k)
    have hsub : Q k - C 0 = (1 - t) • (C k - C 0) + t • (C (finRotate n k) - C 0) := by
      rw [← htk]; change AffineMap.lineMap _ _ t - C 0 = _
      rw [AffineMap.lineMap_apply_module]; module
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : 0 ≤ o.areaForm (C.edgeVec 0) (C k - C 0) :=
      mem_closedEdgeHalfPlane_iff.mp (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane 0 k)
    have h2 : 0 ≤ o.areaForm (C.edgeVec 0) (C (finRotate n k) - C 0) :=
      mem_closedEdgeHalfPlane_iff.mp
        (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane 0 (finRotate n k))
    by_cases hk1 : k = finRotate n 0
    · have h2p : 0 < o.areaForm (C.edgeVec 0) (C (finRotate n k) - C 0) := by
        refine mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane 0 (finRotate n k)
          (fun h ↦ by
            have hv := congrArg Fin.val h
            rw [hk1, finRotate_val_eq, finRotate_val_eq, Fin.val_zero, zero_add,
              Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv
            omega)
          (fun h ↦ by
            have := (finRotate n).injective h
            rw [hk1] at this; have hv := congrArg Fin.val this
            rw [finRotate_val_eq, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega)] at hv
            omega))
      nlinarith [mul_nonneg (sub_pos.mpr ht1).le h1, mul_pos ht0 h2p]
    · have h1p : 0 < o.areaForm (C.edgeVec 0) (C k - C 0) :=
        mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane 0 k hk hk1)
      nlinarith [mul_pos (sub_pos.mpr ht1) h1p, mul_nonneg ht0.le h2]
  have hq0_zero : o.areaForm (C.edgeVec 0) (Q 0 - C 0) = 0 := by
    obtain ⟨t, -, ht0⟩ := (mem_openEdgeSet_iff_mem_edgePath C 0).mp (hQ 0)
    rw [← ht0, show C.edgePath ℝ 0 t - C 0 = t • C.edgeVec 0 by
      change AffineMap.lineMap _ _ t - C 0 = _
      rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module,
      map_smul, o.areaForm_apply_self, smul_zero]
  have hsum_eq : x - C 0 = ∑ k ∈ s, w k • (Q k - C 0) := by
    rw [← hcomb, Finset.affineCombination_eq_linear_combination s Q w hw_sum]
    calc ∑ k ∈ s, w k • Q k - C 0
        = ∑ k ∈ s, w k • Q k - (∑ k ∈ s, w k) • C 0 := by rw [hw_sum, one_smul]
      _ = ∑ k ∈ s, (w k • Q k - w k • C 0) := by rw [Finset.sum_smul, Finset.sum_sub_distrib]
      _ = ∑ k ∈ s, w k • (Q k - C 0) := Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  rw [hsum_eq, map_sum] at hzero
  have hall_zero : ∀ k ∈ s, w k * o.areaForm (C.edgeVec 0) (Q k - C 0) = 0 := by
    have hnn : ∀ k ∈ s, 0 ≤ w k * o.areaForm (C.edgeVec 0) (Q k - C 0) := fun k hk ↦ by
      by_cases hk0 : k = 0
      · subst hk0; rw [hq0_zero, mul_zero]
      · exact mul_nonneg (hw_nn k hk) (hq_pos k hk0).le
    have hsum0 : ∑ k ∈ s, w k * o.areaForm (C.edgeVec 0) (Q k - C 0) = 0 := by
      simpa only [map_smul, smul_eq_mul] using hzero
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
  have hw_zero : ∀ k ∈ s, k ≠ 0 → w k = 0 := fun k hk hk0 ↦
    (mul_eq_zero.mp (hall_zero k hk)).resolve_right (hq_pos k hk0).ne'
  rw [← hcomb, Finset.affineCombination_eq_linear_combination s Q w hw_sum]
  by_cases h0s : (0 : Fin n) ∈ s
  · have hw0 : w 0 = 1 := by
      rw [← hw_sum, ← Finset.add_sum_erase s w h0s]
      have : ∑ k ∈ s.erase 0, w k = 0 := Finset.sum_eq_zero fun k hk ↦
        hw_zero k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
      linarith
    rw [← Finset.add_sum_erase s (fun k ↦ w k • Q k) h0s, hw0, one_smul]
    have : ∑ k ∈ s.erase 0, w k • Q k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [hw_zero k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk), zero_smul]
    rw [this, add_zero]
  · exfalso
    have : ∑ k ∈ s, w k = 0 := Finset.sum_eq_zero fun k hk ↦ hw_zero k hk (fun h ↦ h0s (h ▸ hk))
    linarith

/-- **Theorem 3(ii)** (``): if `Even n` and `s = allUnusedSeq n`, then
either there is no minimum-perimeter inscribed polygon with `cyclicSeq C Q = allUnusedSeq n`, or
there are infinitely many (with distinct convex hulls), and for any two such `Q₁, Q₂`,
corresponding pairs of sides are positively parallel. -/
theorem thm_perim_struct_part2 {n : ℕ} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (hn : 5 ≤ n) (heven : Even n) :
    (¬∃ (m : ℕ) (Q : Polygon E m),
      IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n) ∨
    (Set.Infinite {K : Set E | ∃ (m : ℕ) (Q : Polygon E m),
        IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n ∧ Q.hull ℝ = K} ∧
      ∀ {m₁ m₂ : ℕ} {Q₁ : Polygon E m₁} {Q₂ : Polygon E m₂},
        IsMinPerimeterInscribed o C Q₁ → IsMinPerimeterInscribed o C Q₂ →
        cyclicSeq C Q₁ = allUnusedSeq n → cyclicSeq C Q₂ = allUnusedSeq n →
        ∃ (h : m₁ = m₂) (r : ℕ), ∀ k : Fin m₁,
          (∀ i : Fin n, Q₁ k ∈ openEdgeSet C i ↔
            (Polygon.rotate^[r] Q₂) (k.cast h) ∈ openEdgeSet C i) ∧
          ∃ c : ℝ, 0 < c ∧ (Polygon.rotate^[r] Q₂).edgeVec (k.cast h) = c • Q₁.edgeVec k) := by
  by_cases hex : ∃ (m : ℕ) (Q : Polygon E m),
      IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n
  · right
    have : NeZero n := ⟨by omega⟩
    obtain ⟨a, b, -, hab, -, hIoo, hfam⟩ := rem_evenn hC hn heven hex
    refine ⟨?_, ?_⟩
    · have hinf : (Ioo a b).Infinite := Set.Ioo_infinite hab
      let f : ℝ → Set E := fun τ ↦ (orbitPoly o C τ).hull ℝ
      have hsub : f '' Ioo a b ⊆ {K : Set E | ∃ (m : ℕ) (Q : Polygon E m),
          IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n ∧ Q.hull ℝ = K} := by
        rintro _ ⟨τ, hτ, rfl⟩
        obtain ⟨Q, hOrb, hminQ, hsQ⟩ := hfam τ hτ
        obtain ⟨-, -, -, hQeq⟩ := orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb
        exact ⟨n, Q, hminQ, hsQ, hQeq ▸ rfl⟩
      have hinj : Set.InjOn f (Ioo a b) := by
        intro τ₁ hτ₁ τ₂ hτ₂ hfeq
        change (orbitPoly o C τ₁).hull ℝ = (orbitPoly o C τ₂).hull ℝ at hfeq
        obtain ⟨Q₁, hOrb₁, -, -⟩ := hfam τ₁ hτ₁
        obtain ⟨Q₂, hOrb₂, -, -⟩ := hfam τ₂ hτ₂
        obtain ⟨-, -, -, rfl⟩ := orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb₁
        obtain ⟨-, -, -, rfl⟩ := orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb₂
        have h0_mem : orbitPoly o C τ₁ 0 ∈ (orbitPoly o C τ₂).hull ℝ :=
          hfeq ▸ (orbitPoly o C τ₁).apply_mem_hull ℝ 0
        have h0_zero : o.areaForm (C.edgeVec 0) (orbitPoly o C τ₁ 0 - C 0) = 0 := by
          rw [hOrb₁.start_eq, startPoint_eq_add_smul, add_sub_cancel_left, map_smul,
            o.areaForm_apply_self, smul_zero]
        have h0_eq := eq_zero_of_mem_hull_of_areaForm_edgeVec_zero hC hn hOrb₂.mem_openEdge
          h0_mem h0_zero
        rw [hOrb₁.start_eq, hOrb₂.start_eq, startPoint_eq_add_smul, startPoint_eq_add_smul] at h0_eq
        have hsm : (τ₁ - τ₂) • C.edgeVec 0 = 0 := by
          rw [sub_smul, sub_eq_zero]; exact add_left_cancel h0_eq
        have hev : C.edgeVec 0 ≠ 0 :=
          sub_ne_zero.mpr (hC.isWeaklyPosConvex.hasNondegenerateEdges 0).symm
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_right hev)
      exact (hinf.image hinj).mono hsub
    · intro m₁ m₂ Q₁ Q₂ hQ₁ hQ₂ hs₁ hs₂
      have hm₁ : m₁ = n := hQ₁.card_vertices_eq_of_cyclicSeq_eq_allUnused hC hn hs₁
      have hm₂ : m₂ = n := hQ₂.card_vertices_eq_of_cyclicSeq_eq_allUnused hC hn hs₂
      subst m₁; subst m₂
      obtain ⟨τ₁, r₁, hOrb₁, hmin₁⟩ := rem_alln_forward hC hn hQ₁ hs₁
      obtain ⟨τ₂, r₂, hOrb₂, -⟩ := rem_alln_forward hC hn hQ₂ hs₂
      have hQ₁' := (rem_alln_converse hC hn hOrb₁ hmin₁).1
      have hLu : (fullUnfoldReflect C).linear (C.edgeVec 0) = C.edgeVec 0 :=
        (unfold_parity_dichotomy hC hn hQ₁' hOrb₁).2 heven
      have hv_eq : unfoldVec C τ₂ = unfoldVec C τ₁ := by
        rw [unfoldVec_eq_affine, unfoldVec_eq_affine, hLu, sub_self, smul_zero, smul_zero]
      obtain ⟨htr₁, -, hm₁, hP₁⟩ := orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb₁
      obtain ⟨htr₂, -, hm₂, hP₂⟩ := orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb₂
      let r : ℕ := r₂ + (n - r₁ % n)
      have hrot_eq : ∀ k : Fin n,
          (finRotate n)^[r] k = (finRotate n)^[r₂] ((finRotate n)^[n - r₁ % n] k) := fun k ↦ by
        rw [Function.iterate_add_apply]
      have hrot_id : ∀ k : Fin n,
          (finRotate n)^[r₁] ((finRotate n)^[n - r₁ % n] k) = k := fun k ↦ Fin.ext (by
        rw [← Function.iterate_add_apply, val_iterate_finRotate,
          show r₁ + (n - r₁ % n) = (r₁ / n + 1) * n by
            have := Nat.div_add_mod r₁ n; have := Nat.mod_lt r₁ (NeZero.pos n)
            rw [add_mul, one_mul, mul_comm (r₁ / n) n]; omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt])
      refine ⟨rfl, r, fun k ↦ ?_⟩
      let j : Fin n := (finRotate n)^[n - r₁ % n] k
      have hk_eq : (finRotate n)^[r₁] j = k := hrot_id k
      have hQ1j : (Polygon.rotate^[r₁] Q₁) j = Q₁ k := by rw [iterate_rotate_apply, hk_eq]
      have hQ2j : (Polygon.rotate^[r₂] Q₂) j = (Polygon.rotate^[r] Q₂) k := by
        rw [iterate_rotate_apply, iterate_rotate_apply, hrot_eq]
      refine ⟨fun i ↦ ?_, ?_⟩
      · have h1m : Q₁ k ∈ openEdgeSet C j := hQ1j ▸ hOrb₁.mem_openEdge j
        have h2m : (Polygon.rotate^[r] Q₂) k ∈ openEdgeSet C j := hQ2j ▸ hOrb₂.mem_openEdge j
        exact ⟨fun hi ↦ (IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC h1m
            (openEdgeSet_subset_edgeSet C i hi)) ▸ h2m,
          fun hi ↦ (IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC h2m
            (openEdgeSet_subset_edgeSet C i hi)) ▸ h1m⟩
      · have hd₁ := orbitPoly_step_diff (fun r _ ↦ htr₁ r) j.isLt
        have hd₂ := orbitPoly_step_diff (fun r _ ↦ htr₂ r) j.isLt
        rw [← hP₁, Function.iterate_succ_apply', iterate_finRotate_zero_eq,
          show (Polygon.rotate^[r₁] Q₁) (finRotate n j) - (Polygon.rotate^[r₁] Q₁) j =
            (Polygon.rotate^[r₁] Q₁).edgeVec j from rfl, edgeVec_iterate_rotate, hk_eq] at hd₁
        rw [← hP₂, Function.iterate_succ_apply', iterate_finRotate_zero_eq,
          show (Polygon.rotate^[r₂] Q₂) (finRotate n j) - (Polygon.rotate^[r₂] Q₂) j =
            (Polygon.rotate^[r₂] Q₂).edgeVec j from rfl, edgeVec_iterate_rotate,
          ← hrot_eq k, ← edgeVec_iterate_rotate, hv_eq] at hd₂
        have hc1 : 0 < orbitLam o C (j.val + 1) τ₁ - orbitLam o C j.val τ₁ := sub_pos.mpr (hm₁ j)
        have hc2 : 0 < orbitLam o C (j.val + 1) τ₂ - orbitLam o C j.val τ₂ := sub_pos.mpr (hm₂ j)
        refine ⟨(orbitLam o C (j.val + 1) τ₂ - orbitLam o C j.val τ₂) /
            (orbitLam o C (j.val + 1) τ₁ - orbitLam o C j.val τ₁), div_pos hc2 hc1, ?_⟩
        apply (suffixUnfold C j.val).linearIsometryEquiv.injective
        change (suffixUnfold C j.val).linear ((Polygon.rotate^[r] Q₂).edgeVec k) =
          (suffixUnfold C j.val).linear (_ • Q₁.edgeVec k)
        rw [map_smul, hd₁, hd₂, smul_smul, div_mul_cancel₀ _ hc1.ne']
  · exact Or.inl hex

/-- **Theorem 3** (``): complete dichotomy for minimum-perimeter convex
polygons inscribed in a strictly positively convex `n`-gon `C` (`5 ≤ n`) with prescribed cyclic
sequence `s : Fin n → VertexStatus`. -/
theorem thm_perim_struct {n : ℕ} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) :
    ((Odd n ∨ s ≠ allUnusedSeq n) →
      ∀ {m₁ m₂ : ℕ} {Q₁ : Polygon E m₁} {Q₂ : Polygon E m₂},
        IsMinPerimeterInscribed o C Q₁ → IsMinPerimeterInscribed o C Q₂ →
        cyclicSeq C Q₁ = s → cyclicSeq C Q₂ = s → Q₁.hull ℝ = Q₂.hull ℝ) ∧
    ((Even n ∧ s = allUnusedSeq n) →
      (¬∃ (m : ℕ) (Q : Polygon E m), IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = s) ∨
      (Set.Infinite {K : Set E | ∃ (m : ℕ) (Q : Polygon E m),
          IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = s ∧ Q.hull ℝ = K} ∧
        ∀ {m₁ m₂ : ℕ} {Q₁ : Polygon E m₁} {Q₂ : Polygon E m₂},
          IsMinPerimeterInscribed o C Q₁ → IsMinPerimeterInscribed o C Q₂ →
          cyclicSeq C Q₁ = s → cyclicSeq C Q₂ = s →
          ∃ (h : m₁ = m₂) (r : ℕ), ∀ k : Fin m₁,
            (∀ i : Fin n, Q₁ k ∈ openEdgeSet C i ↔
              (Polygon.rotate^[r] Q₂) (k.cast h) ∈ openEdgeSet C i) ∧
            ∃ c : ℝ, 0 < c ∧ (Polygon.rotate^[r] Q₂).edgeVec (k.cast h) = c • Q₁.edgeVec k)) :=
  ⟨fun hcond _ _ _ _ hQ₁ hQ₂ hs₁ hs₂ ↦ thm_perim_struct_part1 hC hn hQ₁ hQ₂ hs₁ hs₂ hcond,
   fun ⟨heven, hs⟩ ↦ hs ▸ thm_perim_struct_part2 hC hn heven⟩

end ParityTheorem

end Papers.arxiv_2101_03061
