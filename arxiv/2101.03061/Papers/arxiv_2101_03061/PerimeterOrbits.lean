module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterUnfolding

/-!
# Unfolded Billiard Orbits, Openness, Perimeter Lower Bound, and Remark 4

Unfolded reflection orbits `Γ(τ)` (`IsUnfoldedOrbit`, `validUnfoldedParams`), suffix-unfolding
coordinates (`suffixUnfold`, `orbitLam`, `orbitSfun`, `orbitPoly`), openness of the valid
parameter set (`isOpen_validUnfoldedParams`), the global unfolded perimeter lower bound
(`dist_unfoldReflect_le_perimeter`), and Remark 4 (``).

## Main declarations

* **Unfolded orbit definitions**: `fullUnfoldReflect`, `startPoint`, `unfoldedEndPoint`,
  `unfoldedLength`, `IsUnfoldedOrbit`, `validUnfoldedParams`, `validUnfoldedParams_subset_Ioo`,
  `IsUnfoldedOrbit.perimeter_eq`, `IsUnfoldedOrbit.eq_of_eq_param`.
* **Suffix-unfolding coordinates**: `suffixUnfold`, `unfoldVec`, `unfoldEdgeVec`, `unfoldVert`,
  `orbitLam`, `orbitSfun`, `orbitPoly`, `unfolded_points_param`, `orbitPoly_point_eq`,
  `orbitPoly_step_diff`, `orbit_params_of_isUnfoldedOrbit`, `isUnfoldedOrbit_orbitPoly`.
* **Openness, lower bound, and Remark 4**: `isOpen_validUnfoldedParams`,
  `dist_unfoldReflect_le_perimeter`, `unfoldedLength_sq_expand`,
  `inner_unfoldVec_eq_zero_of_isLocalMin`, `unfoldedLength_le_of_isLocalMin`,
  `rem_alln_forward`, `rem_alln_converse`, `rem_alln`.

## Source correspondence

* `arxiv_re_revised.tex` (``,
  lines 280–290, 300–303):
  - `` unfolded orbit construction `Γ(τ)`, valid parameter set `I`,
    openness of `I`, and quadratic local-minimum analysis.
  - ``: `rem_alln_forward`, `rem_alln_converse`, `rem_alln`.

## Formalization notes

None.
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

private lemma perimeter_iterate_rotate {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    (Q : Polygon E m) (r : ℕ) : (Polygon.rotate^[r] Q).perimeter = Q.perimeter := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, perimeter_rotate]

private lemma cyclicSeq_iterate_rotate_left {P : Type*} {n m : ℕ} (C : Polygon P n)
    (Q : Polygon P m) (r : ℕ) : cyclicSeq C (Polygon.rotate^[r] Q) = cyclicSeq C Q := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, cyclicSeq_rotate_left]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lineMap_mem_openSegment_lineMap {a b : E} {u v w : ℝ} (huv : u < v) (hvw : v < w) :
    AffineMap.lineMap a b v ∈
      openSegment ℝ (AffineMap.lineMap a b u) (AffineMap.lineMap a b w) := by
  rw [openSegment_eq_image_lineMap]
  have hden : 0 < w - u := by linarith
  refine ⟨(v - u) / (w - u), ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  simp only [AffineMap.lineMap_apply_module]
  have h1 : (1 - (v - u) / (w - u)) * (1 - u) + (v - u) / (w - u) * (1 - w) = 1 - v := by
    field_simp [hden.ne']; ring
  have h2 : (1 - (v - u) / (w - u)) * u + (v - u) / (w - u) * w = v := by
    field_simp [hden.ne']; ring
  calc _ = ((1 - (v - u) / (w - u)) * (1 - u) + (v - u) / (w - u) * (1 - w)) • a +
        ((1 - (v - u) / (w - u)) * u + (v - u) / (w - u) * w) • b := by module
    _ = _ := by rw [h1, h2]

private lemma mem_openSegment_trans_left {a b c d : E}
    (hb : b ∈ openSegment ℝ a c) (hc : c ∈ openSegment ℝ b d) :
    c ∈ openSegment ℝ a d := by
  rw [openSegment_eq_image_lineMap] at hb hc ⊢
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hb; obtain ⟨t, ⟨ht0, ht1⟩, hce⟩ := hc
  have hden : 0 < (1 - t) * (1 - s) + t := by nlinarith
  refine ⟨t / ((1 - t) * (1 - s) + t), ⟨div_pos ht0 hden, (div_lt_one hden).mpr (by nlinarith)⟩, ?_⟩
  simp only [AffineMap.lineMap_apply_module] at hce ⊢
  have hlin : ((1 - t) * (1 - s) + t) • c = ((1 - t) * (1 - s)) • a + t • d := by
    have h1 : c - ((1 - t) * s) • c = ((1 - t) * (1 - s)) • a + t • d := by
      nth_rw 1 [← hce]; module
    rw [← h1, show (1 - t) * (1 - s) + t = 1 - (1 - t) * s by ring]; module
  have hsc := congrArg (((1 - t) * (1 - s) + t)⁻¹ • ·) hlin
  rw [smul_smul, inv_mul_cancel₀ hden.ne', one_smul, smul_add, smul_smul, smul_smul] at hsc
  rw [hsc, show 1 - t / ((1 - t) * (1 - s) + t) =
      ((1 - t) * (1 - s) + t)⁻¹ * ((1 - t) * (1 - s)) by field_simp [hden.ne']; ring,
    show t / ((1 - t) * (1 - s) + t) = ((1 - t) * (1 - s) + t)⁻¹ * t by field_simp [hden.ne']]

private lemma map_mem_openSegment (f : E ≃ᵃⁱ[ℝ] E) {a b x : E} (hx : x ∈ openSegment ℝ a b) :
    f x ∈ openSegment ℝ (f a) (f b) := by
  rw [openSegment_eq_image_lineMap] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx; exact ⟨t, ht, (f.toAffineMap.apply_lineMap a b t).symm⟩

private lemma openSegment_chain_param :
    ∀ (k : ℕ) (y : ℕ → E),
      (∀ t : ℕ, t < k → y (t + 1) ∈ openSegment ℝ (y t) (y (t + 2))) →
      ∃ μ : ℕ → ℝ, μ 0 = 0 ∧ μ (k + 1) = 1 ∧
        (∀ t : ℕ, t ≤ k → μ t < μ (t + 1)) ∧
        ∀ t : ℕ, t ≤ k + 1 → y t = AffineMap.lineMap (y 0) (y (k + 1)) (μ t)
  | 0, y, _ => ⟨fun t ↦ if t = 0 then 0 else 1, rfl, by simp,
      fun t ht ↦ by rcases Nat.le_zero.mp ht with rfl; norm_num,
      fun t ht ↦ by have : t = 0 ∨ t = 1 := by omega
                    rcases this with rfl | rfl <;> simp⟩
  | k + 1, y, hy => by
    obtain ⟨ν, hν0, hνlast, hνmono, hνeq⟩ :=
      openSegment_chain_param k y (fun t ht ↦ hy t (Nat.lt_succ_of_lt ht))
    have hstep : y (k + 1) ∈ openSegment ℝ (y 0) (y (k + 2)) := by
      cases k with
      | zero => exact hy 0 (Nat.lt_succ_self 0)
      | succ k' =>
        have h0 : ∀ s : ℕ, s ≤ k' + 1 → 0 ≤ ν s := fun s hs ↦ by
          induction s with
          | zero => rw [hν0]
          | succ s ih => exact (ih (by omega)).trans (hνmono s (by omega)).le
        have hseg : y (k' + 1) ∈ openSegment ℝ (y 0) (y (k' + 2)) := by
          rw [openSegment_eq_image_lineMap]
          exact ⟨ν (k' + 1), ⟨lt_of_le_of_lt (h0 k' (by omega)) (hνmono k' (by omega)),
            hνlast ▸ hνmono (k' + 1) (by omega)⟩, (hνeq (k' + 1) (by omega)).symm⟩
        exact mem_openSegment_trans_left hseg (hy (k' + 1) (Nat.lt_succ_self _))
    rw [openSegment_eq_image_lineMap] at hstep
    obtain ⟨c, ⟨hc0, hc1⟩, hce⟩ := hstep
    refine ⟨fun t ↦ if t ≤ k + 1 then c * ν t else 1, by simp [hν0], by simp, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩
    · by_cases htk : t ≤ k
      · simp only [show t ≤ k + 1 by omega, show t + 1 ≤ k + 1 by omega, ↓reduceIte]
        exact mul_lt_mul_of_pos_left (hνmono t htk) hc0
      · have hteq : t = k + 1 := by omega
        subst hteq; simp [hνlast, hc1]
    · by_cases htk : t ≤ k + 1
      · simp only [htk, ↓reduceIte]; rw [hνeq t htk, ← hce]
        simp only [AffineMap.lineMap_apply_module]; module
      · have hteq : t = k + 2 := by omega
        subst hteq; simp

private lemma not_mem_edgeLine_of_areaForm_pos [Fact (finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {C : Polygon E n} {i : Fin n} {x : E}
    (h : 0 < o.areaForm (C (finRotate n i) - C i) (x - C i)) : x ∉ edgeLine C i := by
  intro hx
  rw [edgeLine_def, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
  obtain ⟨t, rfl⟩ := hx
  rw [show AffineMap.lineMap (C i) (C (finRotate n i)) t - C i =
        t • (C (finRotate n i) - C i) by rw [AffineMap.lineMap_apply_module]; module,
    map_smul, o.areaForm_apply_self, smul_zero] at h
  exact lt_irrefl 0 h

private lemma areaForm_edgeVec_openEdge_next_pos [Fact (finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (e : Fin n) {x : E} (hx : x ∈ openEdgeSet C (finRotate n e)) :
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

omit [InnerProductSpace ℝ E] in
private lemma dist_iterate_finRotate_le_sum_Ico {m : ℕ} [NeZero m] (Q : Polygon E m) {u v : ℕ}
    (huv : u ≤ v) :
    dist (Q ((finRotate m)^[u] 0)) (Q ((finRotate m)^[v] 0)) ≤
      ∑ s ∈ Finset.Ico u v, Q.edgeLength ((finRotate m)^[s] 0) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show u + (d + 1) = (u + d) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega), Function.iterate_succ_apply' (finRotate m) (u + d) 0]
    have htri := dist_triangle (Q ((finRotate m)^[u] 0)) (Q ((finRotate m)^[u + d] 0))
      (Q (finRotate m ((finRotate m)^[u + d] 0)))
    rw [edgeLength_def]; linarith [ih (by omega)]

omit [InnerProductSpace ℝ E] in
private lemma sum_Ico_edgeLength_eq_perimeter {m : ℕ} [NeZero m] (Q : Polygon E m) (u : ℕ) :
    ∑ s ∈ Finset.Ico u (u + m), Q.edgeLength ((finRotate m)^[s] 0) = Q.perimeter := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range,
    perimeter_def]
  have heq : ∑ k : Fin m, Q.edgeLength ((finRotate m)^[u + k.val] 0) =
      ∑ k : Fin m, Q.edgeLength (((finRotate m) ^ u) k) := by
    refine Finset.sum_congr rfl fun k _ ↦ congrArg Q.edgeLength ?_
    rw [Function.iterate_add_apply, iterate_finRotate_zero_eq]; rfl
  rw [heq]; exact Equiv.sum_comp ((finRotate m) ^ u) Q.edgeLength

end Helpers

/-! ### Section 1: Unfolded Orbits and Suffix-Unfolding Coordinates -/

section UnfoldedOrbits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} [NeZero n]

/-- Full unfolding reflection across the `n - 1` edges `1, 2, ..., n - 1` of `C`. -/
noncomputable def fullUnfoldReflect (C : Polygon E n) : E ≃ᵃⁱ[ℝ] E :=
  unfoldReflect C (finRotate n 0) (n - 1)

theorem fullUnfoldReflect_def (C : Polygon E n) :
    fullUnfoldReflect C = unfoldReflect C (finRotate n 0) (n - 1) := by rfl

/-- Starting point `q(τ) = C.edgePath ℝ 0 τ` on edge `0` of `C`. -/
noncomputable def startPoint (C : Polygon E n) (τ : ℝ) : E := C.edgePath ℝ 0 τ

theorem startPoint_def (C : Polygon E n) (τ : ℝ) : startPoint C τ = C.edgePath ℝ 0 τ := by rfl

/-- Unfolded endpoint `q*(τ) = fullUnfoldReflect C (startPoint C τ)`. -/
noncomputable def unfoldedEndPoint (C : Polygon E n) (τ : ℝ) : E :=
  fullUnfoldReflect C (startPoint C τ)

theorem unfoldedEndPoint_def (C : Polygon E n) (τ : ℝ) :
    unfoldedEndPoint C τ = fullUnfoldReflect C (startPoint C τ) := by rfl

/-- Unfolded length `|q(τ) q*(τ)| = dist (startPoint C τ) (unfoldedEndPoint C τ)`. -/
noncomputable def unfoldedLength (C : Polygon E n) (τ : ℝ) : ℝ :=
  dist (startPoint C τ) (unfoldedEndPoint C τ)

theorem unfoldedLength_def (C : Polygon E n) (τ : ℝ) :
    unfoldedLength C τ = dist (startPoint C τ) (unfoldedEndPoint C τ) := by rfl

/-- `Q` is the unfolded reflection orbit `Γ(τ)` satisfying condition (a) of Theorem 3 / Remark 4:
`τ ∈ (0, 1)`, `Q 0 = startPoint C τ`, every `Q k ∈ openEdgeSet C k`, and every `Q k` (`k ≠ 0`)
satisfies the optic reflection collinearity law. -/
structure IsUnfoldedOrbit (C : Polygon E n) (τ : ℝ) (Q : Polygon E n) : Prop where
  param_mem : τ ∈ Ioo (0 : ℝ) 1
  start_eq : Q 0 = startPoint C τ
  mem_openEdge : ∀ k : Fin n, Q k ∈ openEdgeSet C k
  reflect_collinear : ∀ k : Fin n, k ≠ 0 →
    Q k ∈ openSegment ℝ (Q ((finRotate n).symm k)) (edgeReflection C k (Q (finRotate n k)))

/-- The set `I ⊆ (0, 1)` of parameters `τ` admitting an unfolded orbit `Γ(τ)` satisfying (a). -/
def validUnfoldedParams (C : Polygon E n) : Set ℝ :=
  {τ : ℝ | ∃ Q : Polygon E n, IsUnfoldedOrbit C τ Q}

theorem validUnfoldedParams_def (C : Polygon E n) :
    validUnfoldedParams C = {τ : ℝ | ∃ Q : Polygon E n, IsUnfoldedOrbit C τ Q} := by rfl

theorem validUnfoldedParams_subset_Ioo (C : Polygon E n) :
    validUnfoldedParams C ⊆ Ioo (0 : ℝ) 1 := fun _ ⟨_, hQ⟩ ↦ hQ.param_mem

private lemma orbit_reflect_step {C Q : Polygon E n} {τ : ℝ} (hQ : IsUnfoldedOrbit C τ Q)
    {t : ℕ} (ht : t < n - 1) :
    Q ((finRotate n)^[t + 1] 0) ∈ openSegment ℝ (Q ((finRotate n)^[t] 0))
      (edgeReflection C ((finRotate n)^[t] (finRotate n 0)) (Q ((finRotate n)^[t + 2] 0))) := by
  have hne : (finRotate n)^[t + 1] (0 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hopt := hQ.reflect_collinear ((finRotate n)^[t + 1] 0) hne
  rw [← Function.iterate_succ_apply (finRotate n) t 0]
  rw [Function.iterate_succ_apply' (finRotate n) t, (finRotate n).symm_apply_apply] at hopt
  simpa only [Function.iterate_succ_apply' (finRotate n)] using hopt

/-- The perimeter of an unfolded orbit `IsUnfoldedOrbit C τ Q` equals `unfoldedLength C τ`. -/
theorem IsUnfoldedOrbit.perimeter_eq {C Q : Polygon E n} {τ : ℝ} (hn : 3 ≤ n)
    (hQ : IsUnfoldedOrbit C τ Q) : Q.perimeter = unfoldedLength C τ := by
  let q : ℕ → E := fun t ↦ Q ((finRotate n)^[t] 0)
  have hchain := (unfoldReflect_chain_collinear_and_dist C (finRotate n 0) (n - 1) q
    (fun t _ ↦ by
      dsimp only [q]; rw [← Function.iterate_succ_apply (finRotate n) t 0]
      exact openEdgeSet_subset_edgeLine C _ (hQ.mem_openEdge _))
    (fun t ht ↦ orbit_reflect_step hQ ht)).2
  have hqn : q (n - 1 + 1) = q 0 := by
    dsimp only [q]; rw [show n - 1 + 1 = n by omega, iterate_finRotate_n]; rfl
  rw [unfoldedLength_def, dist_comm, unfoldedEndPoint_def, fullUnfoldReflect_def, ← hQ.start_eq,
    show Q 0 = q 0 from rfl]
  rw [show dist (unfoldReflect C (finRotate n 0) (n - 1) (q 0)) (q 0) =
      dist (unfoldReflect C (finRotate n 0) (n - 1) (q 0)) (q (n - 1 + 1)) by rw [hqn],
    hchain, perimeter_def, show n - 1 + 1 = n by omega, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [edgeLength_def]; dsimp only [q]
  rw [iterate_finRotate_zero_eq, Function.iterate_succ_apply', iterate_finRotate_zero_eq]

/-- For a fixed `τ`, there is at most one `Q` with `IsUnfoldedOrbit C τ Q`. -/
theorem IsUnfoldedOrbit.eq_of_eq_param [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}
    {C Q₁ Q₂ : Polygon E n} {τ : ℝ} (hC : C.IsStrictlyPosConvex o) (hn : 3 ≤ n)
    (h1 : IsUnfoldedOrbit C τ Q₁) (h2 : IsUnfoldedOrbit C τ Q₂) : Q₁ = Q₂ := by
  let q₁ : ℕ → E := fun t ↦ Q₁ ((finRotate n)^[t] 0)
  let q₂ : ℕ → E := fun t ↦ Q₂ ((finRotate n)^[t] 0)
  have huniq := unfoldReflect_chain_unique C (finRotate n 0) (n - 1) q₁ q₂
    (h1.start_eq.trans h2.start_eq.symm)
    (by dsimp only [q₁, q₂]; rw [show n - 1 + 1 = n by omega, iterate_finRotate_n]
        exact h1.start_eq.trans h2.start_eq.symm)
    (fun t _ ↦ by
      dsimp only [q₁]; rw [← Function.iterate_succ_apply (finRotate n) t 0]
      exact openEdgeSet_subset_edgeLine C _ (h1.mem_openEdge _))
    (fun t _ ↦ by
      dsimp only [q₂]; rw [← Function.iterate_succ_apply (finRotate n) t 0]
      exact openEdgeSet_subset_edgeLine C _ (h2.mem_openEdge _))
    (fun t _ ↦ by
      dsimp only [q₁]; rw [← Function.iterate_succ_apply (finRotate n) t 0]
      refine not_mem_edgeLine_of_areaForm_pos (o := o) ?_
      have hmem : Q₁ ((finRotate n)^[t + 2] 0) ∈
          openEdgeSet C (finRotate n ((finRotate n)^[t + 1] 0)) := by
        rw [← Function.iterate_succ_apply' (finRotate n) (t + 1) 0]
        exact h1.mem_openEdge _
      simpa only [edgeVec_def, vsub_eq_sub] using
        areaForm_edgeVec_openEdge_next_pos hC ((finRotate n)^[t + 1] 0) hmem)
    (fun t ht ↦ orbit_reflect_step h1 ht) (fun t ht ↦ orbit_reflect_step h2 ht)
  ext k; have hk := huniq k.val (by omega); dsimp only [q₁, q₂] at hk
  rwa [iterate_finRotate_zero_eq] at hk

/-- Suffix unfolding reflection across edges `r + 1, ..., n - 1` of `C`. -/
noncomputable def suffixUnfold (C : Polygon E n) (r : ℕ) : E ≃ᵃⁱ[ℝ] E :=
  unfoldReflect C ((finRotate n)^[r + 1] 0) (n - 1 - r)

theorem suffixUnfold_def (C : Polygon E n) (r : ℕ) :
    suffixUnfold C r = unfoldReflect C ((finRotate n)^[r + 1] 0) (n - 1 - r) := by rfl

theorem suffixUnfold_zero (C : Polygon E n) :
    suffixUnfold C 0 = fullUnfoldReflect C := by
  simp [suffixUnfold_def, fullUnfoldReflect_def]

theorem suffixUnfold_last (C : Polygon E n) :
    suffixUnfold C (n - 1) = AffineIsometryEquiv.refl ℝ E := by simp [suffixUnfold_def]

theorem suffixUnfold_step (C : Polygon E n) {r : ℕ} (hr : r + 1 < n) :
    suffixUnfold C r =
      (edgeReflection C ((finRotate n)^[r + 1] 0)).trans (suffixUnfold C (r + 1)) := by
  rw [suffixUnfold_def, suffixUnfold_def, show n - 1 - r = (n - 1 - (r + 1)) + 1 by omega,
    unfoldReflect_succ_left, ← Function.iterate_succ_apply' (finRotate n)]

/-- Unfolded displacement vector `q(τ) - q*(τ)`. -/
noncomputable def unfoldVec (C : Polygon E n) (τ : ℝ) : E :=
  startPoint C τ - unfoldedEndPoint C τ

theorem unfoldVec_def (C : Polygon E n) (τ : ℝ) :
    unfoldVec C τ = startPoint C τ - unfoldedEndPoint C τ := by rfl

/-- Unfolded edge direction `(suffixUnfold C r).linear (C.edgeVec r)`. -/
noncomputable def unfoldEdgeVec (C : Polygon E n) (r : ℕ) : E :=
  (suffixUnfold C r).linear (C.edgeVec ((finRotate n)^[r] 0))

theorem unfoldEdgeVec_def (C : Polygon E n) (r : ℕ) :
    unfoldEdgeVec C r = (suffixUnfold C r).linear (C.edgeVec ((finRotate n)^[r] 0)) := by rfl

/-- Unfolded base vertex `suffixUnfold C r (C r)`. -/
noncomputable def unfoldVert (C : Polygon E n) (r : ℕ) : E :=
  suffixUnfold C r (C ((finRotate n)^[r] 0))

theorem unfoldVert_def (C : Polygon E n) (r : ℕ) :
    unfoldVert C r = suffixUnfold C r (C ((finRotate n)^[r] 0)) := by rfl

theorem startPoint_eq_add_smul (C : Polygon E n) (τ : ℝ) :
    startPoint C τ = C 0 + τ • C.edgeVec 0 := by
  change AffineMap.lineMap (C 0) (C (finRotate n 0)) τ = C 0 + τ • (C (finRotate n 0) - C 0)
  rw [AffineMap.lineMap_apply_module]; module

theorem unfoldedEndPoint_eq_add_smul (C : Polygon E n) (τ : ℝ) :
    unfoldedEndPoint C τ =
      fullUnfoldReflect C (C 0) + τ • (fullUnfoldReflect C).linear (C.edgeVec 0) := by
  have h := (fullUnfoldReflect C).map_vsub (startPoint C τ) (C 0)
  rw [vsub_eq_sub, vsub_eq_sub, ← unfoldedEndPoint_def] at h
  rw [startPoint_eq_add_smul, add_sub_cancel_left, map_smul] at h
  change τ • (fullUnfoldReflect C).linear (C.edgeVec 0) =
    unfoldedEndPoint C τ - fullUnfoldReflect C (C 0) at h
  calc unfoldedEndPoint C τ
      = fullUnfoldReflect C (C 0) + (unfoldedEndPoint C τ - fullUnfoldReflect C (C 0)) := by abel
    _ = _ := by rw [← h]

theorem unfoldVec_eq_affine (C : Polygon E n) (τ : ℝ) :
    unfoldVec C τ = (C 0 - fullUnfoldReflect C (C 0)) +
      τ • (C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)) := by
  rw [unfoldVec_def, startPoint_eq_add_smul, unfoldedEndPoint_eq_add_smul]; module

/-- For an unfolded orbit `IsUnfoldedOrbit C τ Q`, the suffix-unfolded vertices lie in strictly
increasing order along the segment from `unfoldedEndPoint C τ` to `startPoint C τ`. -/
theorem unfolded_points_param {C Q : Polygon E n} {τ : ℝ} (hn : 3 ≤ n)
    (hQ : IsUnfoldedOrbit C τ Q) :
    let y : ℕ → E := fun r ↦ if r < n then suffixUnfold C r (Q ((finRotate n)^[r] 0)) else Q 0
    ∃ μ : ℕ → ℝ, μ 0 = 0 ∧ μ n = 1 ∧ (∀ r < n, μ r < μ (r + 1)) ∧
      ∀ r ≤ n, y r = AffineMap.lineMap (unfoldedEndPoint C τ) (startPoint C τ) (μ r) := by
  intro y
  have hy0 : y 0 = unfoldedEndPoint C τ := by
    simp only [y, show (0 : ℕ) < n by omega, ↓reduceIte, Function.iterate_zero_apply,
      suffixUnfold_zero, hQ.start_eq, unfoldedEndPoint_def]
  have hyn : y n = startPoint C τ := by simp [y, hQ.start_eq]
  have hseg : ∀ t < n - 1, y (t + 1) ∈ openSegment ℝ (y t) (y (t + 2)) := fun t ht ↦ by
    have hopt := orbit_reflect_step hQ ht
    rw [← Function.iterate_succ_apply (finRotate n) t 0] at hopt
    set R := edgeReflection C ((finRotate n)^[t + 1] 0)
    have hfix : R (Q ((finRotate n)^[t + 1] 0)) = Q ((finRotate n)^[t + 1] 0) :=
      edgeReflection_apply_of_mem_edgeLine C _ (openEdgeSet_subset_edgeLine C _ (hQ.mem_openEdge _))
    have h1 := map_mem_openSegment R hopt
    rw [hfix, edgeReflection_involutive C _] at h1
    have h2 := map_mem_openSegment (suffixUnfold C (t + 1)) h1
    have hleft : suffixUnfold C (t + 1) (R (Q ((finRotate n)^[t] 0))) = y t := by
      simp only [y, show t < n by omega, ↓reduceIte]
      symm; rw [suffixUnfold_step C (by omega)]; rfl
    have hmid : suffixUnfold C (t + 1) (Q ((finRotate n)^[t + 1] 0)) = y (t + 1) := by
      simp only [y, show t + 1 < n by omega, ↓reduceIte]
    have hright : suffixUnfold C (t + 1) (Q ((finRotate n)^[t + 2] 0)) = y (t + 2) := by
      by_cases hlt : t + 2 < n
      · simp only [y, hlt, ↓reduceIte]; rw [suffixUnfold_step C hlt]
        change suffixUnfold C (t + 2) (edgeReflection C ((finRotate n)^[t + 2] 0)
          (Q ((finRotate n)^[t + 2] 0))) = _
        rw [edgeReflection_apply_of_mem_edgeLine C _
          (openEdgeSet_subset_edgeLine C _ (hQ.mem_openEdge _))]
      · have heq : t + 2 = n := by omega
        have heq1 : t + 1 = n - 1 := by omega
        simp only [y, heq, lt_irrefl, ↓reduceIte, heq1, suffixUnfold_last, iterate_finRotate_n]; rfl
    rwa [hleft, hmid, hright] at h2
  obtain ⟨μ, hμ0, hμn, hμm, hμeq⟩ := openSegment_chain_param (n - 1) y hseg
  rw [show n - 1 + 1 = n by omega] at hμn hμeq
  rw [hy0, hyn] at hμeq
  exact ⟨μ, hμ0, hμn, fun r hr ↦ hμm r (by omega), hμeq⟩

section OrientedOrbits

variable [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}

/-- Segment parameter `λ_r(τ)` along `q*(τ) → q(τ)` of the unfolded `r`-th reflection vertex. -/
noncomputable def orbitLam (o : Orientation ℝ E (Fin 2)) (C : Polygon E n)
    (r : ℕ) (τ : ℝ) : ℝ :=
  if r = 0 then 0 else if r < n then
    o.areaForm (unfoldEdgeVec C r) (unfoldVert C r - unfoldedEndPoint C τ) /
      o.areaForm (unfoldEdgeVec C r) (unfoldVec C τ)
  else 1

theorem orbitLam_def (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) (r : ℕ) (τ : ℝ) :
    orbitLam o C r τ = if r = 0 then 0 else if r < n then
      o.areaForm (unfoldEdgeVec C r) (unfoldVert C r - unfoldedEndPoint C τ) /
        o.areaForm (unfoldEdgeVec C r) (unfoldVec C τ)
    else 1 := by rfl

/-- Edge coordinate `s_r(τ)` along edge `r` of `C` for the `r`-th vertex of `Γ(τ)`. -/
noncomputable def orbitSfun (o : Orientation ℝ E (Fin 2)) (C : Polygon E n)
    (r : ℕ) (τ : ℝ) : ℝ :=
  -(o.areaForm (unfoldVec C τ) (unfoldVert C r - unfoldedEndPoint C τ) /
      o.areaForm (unfoldVec C τ) (unfoldEdgeVec C r))

theorem orbitSfun_def (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) (r : ℕ) (τ : ℝ) :
    orbitSfun o C r τ = -(o.areaForm (unfoldVec C τ) (unfoldVert C r - unfoldedEndPoint C τ) /
      o.areaForm (unfoldVec C τ) (unfoldEdgeVec C r)) := by rfl

/-- Candidate unfolded orbit polygon `Γ(τ)` built from `startPoint` and `orbitSfun`. -/
noncomputable def orbitPoly (o : Orientation ℝ E (Fin 2)) (C : Polygon E n)
    (τ : ℝ) : Polygon E n :=
  ⟨fun k ↦ if k = 0 then startPoint C τ else C.edgePath ℝ k (orbitSfun o C k.val τ)⟩

theorem orbitPoly_def (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) (τ : ℝ) :
    orbitPoly o C τ =
      ⟨fun k ↦ if k = 0 then startPoint C τ else C.edgePath ℝ k (orbitSfun o C k.val τ)⟩ := by rfl

private lemma eq_smul_add_smul_of_areaForm_ne_zero {w v d : E} (hne : o.areaForm w v ≠ 0) :
    d = (o.areaForm v d / o.areaForm v w) • w + (o.areaForm w d / o.areaForm w v) • v := by
  set z := (o.areaForm v d / o.areaForm v w) • w + (o.areaForm w d / o.areaForm w v) • v - d
  have hvw : o.areaForm v w ≠ 0 := by rw [o.areaForm_swap]; exact neg_ne_zero.mpr hne
  have hwz : o.areaForm w z = 0 := by
    dsimp only [z]; simp only [map_sub, map_add, map_smul, smul_eq_mul, o.areaForm_apply_self]
    field_simp [hne]; ring
  have hvz : o.areaForm v z = 0 := by
    dsimp only [z]; simp only [map_sub, map_add, map_smul, smul_eq_mul, o.areaForm_apply_self]
    field_simp [hvw]; ring
  have hw0 : w ≠ 0 := fun h ↦ hne (by rw [h, map_zero, LinearMap.zero_apply])
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0)
  have hspan : z = (⟪w, z⟫ / ‖w‖ ^ 2) • w := by
    have hpyth := o.inner_sq_add_areaForm_sq w (z - (⟪w, z⟫ / ‖w‖ ^ 2) • w)
    have hi : ⟪w, z - (⟪w, z⟫ / ‖w‖ ^ 2) • w⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hw2]; ring
    have ha : o.areaForm w (z - (⟪w, z⟫ / ‖w‖ ^ 2) • w) = 0 := by
      rw [map_sub, map_smul, hwz, o.areaForm_apply_self, smul_zero, sub_zero]
    rw [hi, ha] at hpyth; simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hpyth
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hpyth.symm).resolve_left hw2)))
  rw [hspan, map_smul, smul_eq_mul] at hvz
  have hz0 : z = 0 := by rw [hspan, (mul_eq_zero.mp hvz).resolve_right hvw, zero_smul]
  exact (sub_eq_zero.mp hz0).symm

/-- Under transversality, the `r`-th suffix-unfolded vertex of `orbitPoly o C τ` lies on the
unfolded line `unfoldedEndPoint C τ → startPoint C τ` at parameter `orbitLam o C r τ`. -/
theorem orbitPoly_point_eq {C : Polygon E n} {τ : ℝ}
    (htr : ∀ r : Fin n, 1 ≤ r.val → o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ) ≠ 0)
    {r : ℕ} (hrn : r < n) :
    suffixUnfold C r (orbitPoly o C τ ((finRotate n)^[r] 0)) =
      AffineMap.lineMap (unfoldedEndPoint C τ) (startPoint C τ) (orbitLam o C r τ) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [orbitLam_def, suffixUnfold_zero, orbitPoly_def, unfoldedEndPoint_def]
  · have hne0 : (finRotate n)^[r] (0 : Fin n) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h
      rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt hrn] at hv; omega
    have hvalr : ((finRotate n)^[r] (0 : Fin n)).val = r := by
      rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt hrn]
    have hmap := (suffixUnfold C r).map_vsub (orbitPoly o C τ ((finRotate n)^[r] 0))
      (C ((finRotate n)^[r] 0))
    rw [vsub_eq_sub, vsub_eq_sub] at hmap
    have hqdiff : orbitPoly o C τ ((finRotate n)^[r] 0) - C ((finRotate n)^[r] 0) =
        orbitSfun o C r τ • C.edgeVec ((finRotate n)^[r] 0) := by
      simp only [orbitPoly_def, hne0, ↓reduceIte, hvalr]
      change AffineMap.lineMap (C _) (C _) (orbitSfun o C r τ) - C _ = _
      rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module
    rw [hqdiff, map_smul] at hmap
    have hsum : suffixUnfold C r (orbitPoly o C τ ((finRotate n)^[r] 0)) =
        unfoldVert C r + orbitSfun o C r τ • unfoldEdgeVec C r := by
      change orbitSfun o C r τ • unfoldEdgeVec C r =
        suffixUnfold C r (orbitPoly o C τ ((finRotate n)^[r] 0)) - unfoldVert C r at hmap
      calc suffixUnfold C r (orbitPoly o C τ ((finRotate n)^[r] 0))
          = unfoldVert C r +
              (suffixUnfold C r (orbitPoly o C τ ((finRotate n)^[r] 0)) -
                unfoldVert C r) := by abel
        _ = unfoldVert C r + orbitSfun o C r τ • unfoldEdgeVec C r := by rw [← hmap]
    have hcram := eq_smul_add_smul_of_areaForm_ne_zero (o := o)
      (d := unfoldVert C r - unfoldedEndPoint C τ) (htr ⟨r, hrn⟩ (by simp; omega))
    have hlam : orbitLam o C r τ = o.areaForm (unfoldEdgeVec C r)
        (unfoldVert C r - unfoldedEndPoint C τ) /
        o.areaForm (unfoldEdgeVec C r) (unfoldVec C τ) := by simp [orbitLam_def, hr0, hrn]
    set c := o.areaForm (unfoldEdgeVec C r) (unfoldVert C r - unfoldedEndPoint C τ) /
      o.areaForm (unfoldEdgeVec C r) (unfoldVec C τ)
    rw [hsum, hlam, AffineMap.lineMap_apply_module,
      show (1 - c) • unfoldedEndPoint C τ + c • startPoint C τ =
        unfoldedEndPoint C τ + c • unfoldVec C τ by rw [unfoldVec_def]; module,
      orbitSfun_def]
    have hdiff : unfoldVert C r + (-(o.areaForm (unfoldVec C τ)
          (unfoldVert C r - unfoldedEndPoint C τ) /
          o.areaForm (unfoldVec C τ) (unfoldEdgeVec C r))) • unfoldEdgeVec C r -
        unfoldedEndPoint C τ = c • unfoldVec C τ := by
      calc _ = (unfoldVert C r - unfoldedEndPoint C τ) -
            (o.areaForm (unfoldVec C τ) (unfoldVert C r - unfoldedEndPoint C τ) /
              o.areaForm (unfoldVec C τ) (unfoldEdgeVec C r)) • unfoldEdgeVec C r := by module
        _ = _ := by nth_rw 1 [hcram]; dsimp only [c]; abel
    rw [← hdiff]; abel

/-- Suffix-unfolded displacement of consecutive vertices of `orbitPoly o C τ`. -/
theorem orbitPoly_step_diff {C : Polygon E n} {τ : ℝ}
    (htr : ∀ r : Fin n, 1 ≤ r.val → o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ) ≠ 0)
    {r : ℕ} (hrn : r < n) :
    (suffixUnfold C r).linear (orbitPoly o C τ ((finRotate n)^[r + 1] 0) -
        orbitPoly o C τ ((finRotate n)^[r] 0)) =
      (orbitLam o C (r + 1) τ - orbitLam o C r τ) • unfoldVec C τ := by
  have h1 := orbitPoly_point_eq htr hrn
  have h2 : suffixUnfold C r (orbitPoly o C τ ((finRotate n)^[r + 1] 0)) =
      AffineMap.lineMap (unfoldedEndPoint C τ) (startPoint C τ) (orbitLam o C (r + 1) τ) := by
    by_cases hlt : r + 1 < n
    · rw [suffixUnfold_step C hlt]
      have hne0 : (finRotate n)^[r + 1] (0 : Fin n) ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h
        rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt hlt] at hv; omega
      change suffixUnfold C (r + 1) (edgeReflection C ((finRotate n)^[r + 1] 0)
        (orbitPoly o C τ ((finRotate n)^[r + 1] 0))) = _
      rw [edgeReflection_apply_of_mem_edgeLine C _ (by
        simp only [orbitPoly_def, hne0, ↓reduceIte]; exact edgePath_mem_edgeLine C _ _)]
      exact orbitPoly_point_eq htr hlt
    · have heqr : r = n - 1 := by omega
      have hlam1 : orbitLam o C (r + 1) τ = 1 := by
        simp [orbitLam_def, show r + 1 = n by omega, NeZero.ne n]
      rw [hlam1, AffineMap.lineMap_apply_one, heqr, suffixUnfold_last,
        show n - 1 + 1 = n by omega, iterate_finRotate_n]
      simp [orbitPoly_def]
  have hmap := (suffixUnfold C r).map_vsub (orbitPoly o C τ ((finRotate n)^[r + 1] 0))
    (orbitPoly o C τ ((finRotate n)^[r] 0))
  rw [vsub_eq_sub, vsub_eq_sub, h1, h2] at hmap
  change (suffixUnfold C r).linear _ = _ at hmap
  rw [hmap, unfoldVec_def]; simp only [AffineMap.lineMap_apply_module]; module

/-- Necessity of transversality, interior edge coordinates, strictly increasing `orbitLam`, and
identification `Q = orbitPoly o C τ` for any unfolded orbit `IsUnfoldedOrbit C τ Q`. -/
theorem orbit_params_of_isUnfoldedOrbit {C Q : Polygon E n} {τ : ℝ}
    (hC : C.IsStrictlyPosConvex o) (hn : 3 ≤ n) (hQ : IsUnfoldedOrbit C τ Q) :
    (∀ r : Fin n, o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ) ≠ 0) ∧
    (∀ r : Fin n, 1 ≤ r.val → orbitSfun o C r.val τ ∈ Ioo (0 : ℝ) 1) ∧
    (∀ r : Fin n, orbitLam o C r.val τ < orbitLam o C (r.val + 1) τ) ∧
    Q = orbitPoly o C τ := by
  obtain ⟨μ, hμ0, hμn, hμm, hμeq⟩ := unfolded_points_param hn hQ
  have hstep : ∀ r : ℕ, r < n →
      (suffixUnfold C r).linear (Q ((finRotate n)^[r + 1] 0) - Q ((finRotate n)^[r] 0)) =
        (μ (r + 1) - μ r) • unfoldVec C τ := fun r hrn ↦ by
    have hyr := hμeq r (by omega); simp only [hrn, ↓reduceIte] at hyr
    have hyr1 := hμeq (r + 1) (by omega); dsimp only at hyr1
    have hG_next : suffixUnfold C r (Q ((finRotate n)^[r + 1] 0)) =
        if r + 1 < n then suffixUnfold C (r + 1) (Q ((finRotate n)^[r + 1] 0)) else Q 0 := by
      by_cases hlt : r + 1 < n
      · simp only [hlt, ↓reduceIte]; rw [suffixUnfold_step C hlt]
        change suffixUnfold C (r + 1) (edgeReflection C ((finRotate n)^[r + 1] 0)
          (Q ((finRotate n)^[r + 1] 0))) = _
        rw [edgeReflection_apply_of_mem_edgeLine C _
          (openEdgeSet_subset_edgeLine C _ (hQ.mem_openEdge _))]
      · have heqr : r = n - 1 := by omega
        simp only [hlt, ↓reduceIte]
        rw [heqr, suffixUnfold_last, show n - 1 + 1 = n by omega, iterate_finRotate_n]; rfl
    have hmap := (suffixUnfold C r).map_vsub (Q ((finRotate n)^[r + 1] 0)) (Q ((finRotate n)^[r] 0))
    rw [vsub_eq_sub, vsub_eq_sub, hG_next, hyr, hyr1] at hmap
    change (suffixUnfold C r).linear _ = _ at hmap
    rw [hmap, unfoldVec_def]; simp only [AffineMap.lineMap_apply_module]; module
  have htrans : ∀ r : ℕ, r < n → o.areaForm (unfoldEdgeVec C r) (unfoldVec C τ) ≠ 0 := by
    intro r hrn hzero
    have hdet : LinearMap.det (suffixUnfold C r).linear.toLinearMap = (-1 : ℝ) ^ (n - 1 - r) :=
      det_linear_unfoldReflect o hC _ _
    have harea := o.areaForm_comp_linearMap (suffixUnfold C r).linear.toLinearMap
      (C.edgeVec ((finRotate n)^[r] 0)) (Q ((finRotate n)^[r + 1] 0) - Q ((finRotate n)^[r] 0))
    change o.areaForm (unfoldEdgeVec C r) ((suffixUnfold C r).linear _) = _ at harea
    rw [hstep r hrn, map_smul, smul_eq_mul, hzero, mul_zero, hdet] at harea
    have hq_zero : o.areaForm (C.edgeVec ((finRotate n)^[r] 0))
        (Q ((finRotate n)^[r + 1] 0) - Q ((finRotate n)^[r] 0)) = 0 :=
      (mul_eq_zero.mp harea.symm).resolve_left (pow_ne_zero _ (by norm_num))
    obtain ⟨s, -, hse⟩ := (mem_openEdgeSet_iff_mem_edgePath C _).mp
      (hQ.mem_openEdge ((finRotate n)^[r] 0))
    have hpos : 0 < o.areaForm (C.edgeVec ((finRotate n)^[r] 0))
        (Q ((finRotate n)^[r + 1] 0) - C ((finRotate n)^[r] 0)) := by
      have hmem : Q ((finRotate n)^[r + 1] 0) ∈
          openEdgeSet C (finRotate n ((finRotate n)^[r] 0)) := by
        rw [← Function.iterate_succ_apply' (finRotate n) r 0]; exact hQ.mem_openEdge _
      exact areaForm_edgeVec_openEdge_next_pos hC ((finRotate n)^[r] 0) hmem
    have hdiff : Q ((finRotate n)^[r + 1] 0) - Q ((finRotate n)^[r] 0) =
        (Q ((finRotate n)^[r + 1] 0) - C ((finRotate n)^[r] 0)) -
          s • C.edgeVec ((finRotate n)^[r] 0) := by
      rw [← hse]; change _ - AffineMap.lineMap _ _ s = _
      rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module
    rw [hdiff, map_sub, map_smul, o.areaForm_apply_self, smul_zero, sub_zero] at hq_zero; linarith
  have hcoord : ∀ r : ℕ, 1 ≤ r → r < n →
      orbitLam o C r τ = μ r ∧
      (∃ s₀ ∈ Ioo (0 : ℝ) 1, orbitSfun o C r τ = s₀ ∧
        C.edgePath ℝ ((finRotate n)^[r] 0) s₀ = Q ((finRotate n)^[r] 0)) := by
    intro r hr1 hrn
    obtain ⟨s₀, hs₀_mem, hs₀⟩ := (mem_openEdgeSet_iff_mem_edgePath C _).mp
      (hQ.mem_openEdge ((finRotate n)^[r] 0))
    have hyr := hμeq r (by omega); simp only [hrn, ↓reduceIte] at hyr
    have heq : unfoldVert C r - unfoldedEndPoint C τ =
        μ r • unfoldVec C τ - s₀ • unfoldEdgeVec C r := by
      have h1 : suffixUnfold C r (Q ((finRotate n)^[r] 0)) - unfoldVert C r =
          s₀ • unfoldEdgeVec C r := by
        rw [unfoldVert_def, unfoldEdgeVec_def, ← hs₀]
        have hmap := (suffixUnfold C r).map_vsub (C.edgePath ℝ ((finRotate n)^[r] 0) s₀)
          (C ((finRotate n)^[r] 0))
        rw [vsub_eq_sub, vsub_eq_sub,
          show C.edgePath ℝ ((finRotate n)^[r] 0) s₀ - C ((finRotate n)^[r] 0) =
            s₀ • C.edgeVec ((finRotate n)^[r] 0) by
              change AffineMap.lineMap _ _ s₀ - C _ = _
              rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module,
          map_smul] at hmap
        exact hmap.symm
      have h2 : suffixUnfold C r (Q ((finRotate n)^[r] 0)) - unfoldedEndPoint C τ =
          μ r • unfoldVec C τ := by
        rw [hyr, unfoldVec_def, AffineMap.lineMap_apply_module]; module
      calc unfoldVert C r - unfoldedEndPoint C τ
          = (suffixUnfold C r (Q ((finRotate n)^[r] 0)) - unfoldedEndPoint C τ) -
              (suffixUnfold C r (Q ((finRotate n)^[r] 0)) - unfoldVert C r) := by abel
        _ = _ := by rw [h1, h2]
    have hvw_ne : o.areaForm (unfoldVec C τ) (unfoldEdgeVec C r) ≠ 0 := by
      rw [o.areaForm_swap]; exact neg_ne_zero.mpr (htrans r hrn)
    refine ⟨?_, s₀, hs₀_mem, ?_, hs₀⟩
    · simp only [orbitLam_def, show r ≠ 0 by omega, hrn, ↓reduceIte]
      rw [heq, map_sub, map_smul, map_smul, o.areaForm_apply_self, smul_zero, sub_zero,
        smul_eq_mul, mul_div_cancel_right₀ _ (htrans r hrn)]
    · rw [orbitSfun_def, heq, map_sub, map_smul, map_smul, o.areaForm_apply_self, smul_zero,
        zero_sub, smul_eq_mul, neg_div, neg_neg, mul_div_cancel_right₀ _ hvw_ne]
  refine ⟨fun r ↦ htrans r.val r.isLt, fun r hr1 ↦ ?_, fun r ↦ ?_, ?_⟩
  · obtain ⟨-, s₀, hs₀, hsf, -⟩ := hcoord r.val hr1 r.isLt; rwa [hsf]
  · have h1 : orbitLam o C r.val τ = μ r.val := by
      by_cases h0 : r.val = 0
      · simp [orbitLam_def, h0, hμ0]
      · exact (hcoord r.val (by omega) r.isLt).1
    have h2 : orbitLam o C (r.val + 1) τ = μ (r.val + 1) := by
      by_cases hlt : r.val + 1 < n
      · exact (hcoord (r.val + 1) (by omega) hlt).1
      · simp [orbitLam_def, show r.val + 1 = n by omega, NeZero.ne n, hμn]
    rw [h1, h2]; exact hμm r.val r.isLt
  · ext k; by_cases hk0 : k = 0
    · subst hk0; simp [orbitPoly_def, hQ.start_eq]
    · simp only [orbitPoly_def, hk0, ↓reduceIte]
      have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      obtain ⟨-, s₀, -, hsf, hs₀⟩ := hcoord k.val hk1 k.isLt
      rw [← hsf, iterate_finRotate_zero_eq] at hs₀; exact hs₀.symm

/-- Sufficiency of transversality, interior edge coordinates, and strictly increasing `orbitLam`
for `orbitPoly o C τ` to be an unfolded orbit `IsUnfoldedOrbit C τ`. -/
theorem isUnfoldedOrbit_orbitPoly {C : Polygon E n} {τ : ℝ} (hn : 3 ≤ n)
    (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (htr : ∀ r : Fin n, 1 ≤ r.val → o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ) ≠ 0)
    (hs : ∀ r : Fin n, 1 ≤ r.val → orbitSfun o C r.val τ ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ r : Fin n, orbitLam o C r.val τ < orbitLam o C (r.val + 1) τ) :
    IsUnfoldedOrbit C τ (orbitPoly o C τ) := by
  refine ⟨hτ, by simp [orbitPoly_def], fun k ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hk0 : k = 0
    · subst hk0; simp only [orbitPoly_def, ↓reduceIte, startPoint_def]
      exact (mem_openEdgeSet_iff_mem_edgePath C 0).mpr ⟨τ, hτ, rfl⟩
    · simp only [orbitPoly_def, hk0, ↓reduceIte]
      have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      exact (mem_openEdgeSet_iff_mem_edgePath C k).mpr ⟨orbitSfun o C k.val τ, hs k hk1, rfl⟩
  · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
    have hlt1 : orbitLam o C (k.val - 1) τ < orbitLam o C k.val τ := by
      have := hmono ⟨k.val - 1, by omega⟩; simpa only [Nat.sub_add_cancel hk1] using this
    have hseg := lineMap_mem_openSegment_lineMap (a := unfoldedEndPoint C τ) (b := startPoint C τ)
      hlt1 (hmono k)
    have hmid : AffineMap.lineMap (unfoldedEndPoint C τ) (startPoint C τ) (orbitLam o C k.val τ) =
        suffixUnfold C k.val (orbitPoly o C τ k) := by
      rw [← orbitPoly_point_eq htr k.isLt, iterate_finRotate_zero_eq]
    have hleft : AffineMap.lineMap (unfoldedEndPoint C τ) (startPoint C τ)
          (orbitLam o C (k.val - 1) τ) =
        suffixUnfold C k.val (edgeReflection C k (orbitPoly o C τ ((finRotate n).symm k))) := by
      rw [← orbitPoly_point_eq htr (by omega), suffixUnfold_step C (by omega)]
      have hrot : (finRotate n)^[k.val - 1 + 1] (0 : Fin n) = k := by
        rw [Nat.sub_add_cancel hk1, iterate_finRotate_zero_eq]
      have hprev : (finRotate n)^[k.val - 1] (0 : Fin n) = (finRotate n).symm k :=
        (finRotate n).eq_symm_apply.mpr (by rw [← Function.iterate_succ_apply' (finRotate n), hrot])
      rw [hrot, hprev, Nat.sub_add_cancel hk1]; rfl
    have hright : AffineMap.lineMap (unfoldedEndPoint C τ) (startPoint C τ)
          (orbitLam o C (k.val + 1) τ) =
        suffixUnfold C k.val (orbitPoly o C τ (finRotate n k)) := by
      by_cases hlt : k.val + 1 < n
      · rw [← orbitPoly_point_eq htr hlt, suffixUnfold_step C hlt]
        have hrot : (finRotate n)^[k.val + 1] (0 : Fin n) = finRotate n k := by
          rw [Function.iterate_succ_apply', iterate_finRotate_zero_eq]
        rw [hrot]
        change suffixUnfold C (k.val + 1) (orbitPoly o C τ (finRotate n k)) =
          suffixUnfold C (k.val + 1) (edgeReflection C (finRotate n k)
            (orbitPoly o C τ (finRotate n k)))
        congr 1; refine (edgeReflection_apply_of_mem_edgeLine C _ ?_).symm
        have hne1 : finRotate n k ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h
          rw [← hrot, val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt hlt] at hv
          omega
        simp only [orbitPoly_def, hne1, ↓reduceIte]; exact edgePath_mem_edgeLine C _ _
      · have hklast : k.val = n - 1 := by omega
        have hrot : finRotate n k = 0 := by
          rw [← iterate_finRotate_zero_eq k, ← Function.iterate_succ_apply' (finRotate n),
            show k.val.succ = n by omega, iterate_finRotate_n]
        have h1 : orbitLam o C (k.val + 1) τ = 1 := by
          simp [orbitLam_def, show k.val + 1 = n by omega, NeZero.ne n]
        rw [h1, AffineMap.lineMap_apply_one, hklast, suffixUnfold_last, hrot]
        simp [orbitPoly_def]
    rw [hmid, hleft, hright] at hseg
    have hinv := map_mem_openSegment (suffixUnfold C k.val).symm hseg
    simp only [AffineIsometryEquiv.symm_apply_apply] at hinv
    have hR := map_mem_openSegment (edgeReflection C k) hinv
    have hfixk : edgeReflection C k (orbitPoly o C τ k) = orbitPoly o C τ k :=
      edgeReflection_apply_of_mem_edgeLine C k (by
        simp only [orbitPoly_def, hk, ↓reduceIte]; exact edgePath_mem_edgeLine C k _)
    rwa [hfixk, edgeReflection_involutive C k] at hR

/-- The set `validUnfoldedParams C` of valid starting parameters `τ ∈ (0, 1)` is open in `ℝ`. -/
theorem isOpen_validUnfoldedParams {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 3 ≤ n) :
    IsOpen (validUnfoldedParams C) := by
  rw [isOpen_iff_eventually]; intro τ₀ ⟨Q₀, hQ₀⟩
  obtain ⟨htr0, hs0, hmono0, -⟩ := orbit_params_of_isUnfoldedOrbit hC hn hQ₀
  have hcont_p0 : Continuous (startPoint C) := by
    have : startPoint C = fun τ ↦ C 0 + τ • C.edgeVec 0 := funext (startPoint_eq_add_smul C)
    rw [this]; exact continuous_const.add (continuous_id.smul continuous_const)
  have hcont_ps : Continuous (unfoldedEndPoint C) := (fullUnfoldReflect C).continuous.comp hcont_p0
  have hcont_v : Continuous (unfoldVec C) := hcont_p0.sub hcont_ps
  have hcont_af : ∀ (f g : ℝ → E), Continuous f → Continuous g →
      Continuous (fun τ ↦ o.areaForm (f τ) (g τ)) := fun f g hf hg ↦ by
    have : (fun τ ↦ o.areaForm (f τ) (g τ)) = fun τ ↦ ⟪o.rightAngleRotation (f τ), g τ⟫ :=
      funext fun τ ↦ (o.inner_rightAngleRotation_left (f τ) (g τ)).symm
    rw [this]; exact (o.rightAngleRotation.continuous.comp hf).inner hg
  have hcont_lam : ∀ r : ℕ, r ≤ n → ContinuousAt (orbitLam o C r) τ₀ := fun r hrn ↦ by
    by_cases hr0 : r = 0
    · subst hr0
      have hfun : orbitLam o C 0 = fun _ ↦ (0 : ℝ) := funext fun τ ↦ by simp [orbitLam_def]
      rw [hfun]; exact continuousAt_const
    · by_cases hlt : r < n
      · have hfun : orbitLam o C r = fun τ ↦
            o.areaForm (unfoldEdgeVec C r) (unfoldVert C r - unfoldedEndPoint C τ) /
              o.areaForm (unfoldEdgeVec C r) (unfoldVec C τ) := funext fun τ ↦ by
          simp [orbitLam_def, hr0, hlt]
        rw [hfun]
        exact (hcont_af _ _ continuous_const (continuous_const.sub hcont_ps)).continuousAt.div
          (hcont_af _ _ continuous_const hcont_v).continuousAt (htr0 ⟨r, hlt⟩)
      · have hfun : orbitLam o C r = fun _ ↦ (1 : ℝ) := funext fun τ ↦ by
          simp [orbitLam_def, hr0, hlt]
        rw [hfun]; exact continuousAt_const
  have hev_tr : ∀ᶠ τ in nhds τ₀, ∀ r : Fin n, 1 ≤ r.val →
      o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ) ≠ 0 := by
    rw [Filter.eventually_all]; intro r
    filter_upwards [(isOpen_ne.preimage (hcont_af _ _ continuous_const hcont_v)).mem_nhds
      (htr0 r)] with τ hτ _; exact hτ
  have hev_s : ∀ᶠ τ in nhds τ₀, ∀ r : Fin n, 1 ≤ r.val → orbitSfun o C r.val τ ∈ Ioo (0 : ℝ) 1 := by
    rw [Filter.eventually_all]; intro r
    by_cases hr1 : 1 ≤ r.val
    · have hvw_ne : o.areaForm (unfoldVec C τ₀) (unfoldEdgeVec C r.val) ≠ 0 := by
        rw [o.areaForm_swap]; exact neg_ne_zero.mpr (htr0 r)
      have hc : ContinuousAt (orbitSfun o C r.val) τ₀ :=
        ((hcont_af _ _ hcont_v (continuous_const.sub hcont_ps)).continuousAt.div
          (hcont_af _ _ hcont_v continuous_const).continuousAt hvw_ne).neg
      filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds (hs0 r hr1))] with τ hτ _; exact hτ
    · exact Filter.Eventually.of_forall fun _ h ↦ (hr1 h).elim
  have hev_m : ∀ᶠ τ in nhds τ₀, ∀ r : Fin n,
      orbitLam o C r.val τ < orbitLam o C (r.val + 1) τ := by
    rw [Filter.eventually_all]; intro r
    exact (hcont_lam r.val r.isLt.le).eventually_lt (hcont_lam (r.val + 1) r.isLt) (hmono0 r)
  filter_upwards [isOpen_Ioo.mem_nhds hQ₀.param_mem, hev_tr, hev_s, hev_m]
    with τ hτ htr hs hm
  exact ⟨orbitPoly o C τ, isUnfoldedOrbit_orbitPoly hn hτ htr hs hm⟩

/-! ### Section 2: Perimeter Lower Bound and Remark 4 (``) -/

omit [NeZero n] in
private lemma exists_boundary_inscribed_perimeter_le {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    ∀ {m : ℕ} (Q : Polygon E m), IsInscribedIn o Q C →
      ∃ (m₁ : ℕ) (Q₁ : Polygon E m₁), IsInscribedIn o Q₁ C ∧
        Q₁.vertexSet ⊆ C.boundary ℝ ∧ Q₁.perimeter ≤ Q.perimeter := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q hQ
    by_cases hbd : Q.vertexSet ⊆ C.boundary ℝ
    · exact ⟨m, Q, hQ, hbd, le_rfl⟩
    · rw [Set.not_subset] at hbd; obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hbd
      have hred : ∀ i : Fin n, ∃ j' : Fin m, j' ≠ j ∧ Q j' ∈ C.edgeSet ℝ i := fun i ↦ by
        obtain ⟨j', hj'⟩ := hQ.side_contains_vertex i
        exact ⟨j', fun h ↦ hj (mem_iUnion.mpr ⟨i, h ▸ hj'⟩), hj'⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hQ.three_le; omega⟩
      obtain ⟨-, hQ', -, hp⟩ := hQ.eraseVertex_of_redundant hC hn j hred
      obtain ⟨m₁, Q₁, hQ₁, hbd₁, hp₁⟩ := ih m' (Nat.lt_succ_self m') (Q.eraseVertex j) hQ'
      exact ⟨m₁, Q₁, hQ₁, hbd₁, hp₁.trans hp.le⟩

/-- **Unfolded perimeter lower bound**: for every convex polygon `Q'` inscribed in `C` (`5 ≤ n`),
there exists `τ ∈ [0, 1]` such that `unfoldedLength C τ ≤ Q'.perimeter`. -/
theorem dist_unfoldReflect_le_perimeter {m : ℕ} {C : Polygon E n} {Q' : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ' : IsInscribedIn o Q' C) :
    ∃ τ ∈ Icc (0 : ℝ) 1, unfoldedLength C τ ≤ Q'.perimeter := by
  obtain ⟨m₁, Q₁, hQ₁, hbd₁, hp₁⟩ := exists_boundary_inscribed_perimeter_le hC hn Q' hQ'
  have : NeZero m₁ := ⟨by have := hQ₁.three_le; omega⟩
  obtain ⟨r, hr_sm⟩ := IsStrictlyPosConvex.exists_strictMono_boundaryCoord_rotate hC
    hQ₁.isStrictlyPosConvex hbd₁
  let Q₂ := Polygon.rotate^[r] Q₁
  have hQ₂ : IsInscribedIn o Q₂ C := by
    have : ∀ t : ℕ, IsInscribedIn o (Polygon.rotate^[t] Q₁) C := fun t ↦ by
      induction t with
      | zero => exact hQ₁
      | succ t ih => rw [Function.iterate_succ_apply']; exact ih.rotate_left
    exact this r
  have hbd₂ : ∀ j : Fin m₁, Q₂ j ∈ C.boundary ℝ := fun j ↦ by
    rw [iterate_rotate_apply]; exact hbd₁ (Q₁.apply_mem_vertexSet _)
  have hcoord_lt : ∀ {i : Fin n} {j : Fin m₁}, i.val + 1 < n → Q₂ j ∈ C.edgeSet ℝ i →
      boundaryCoord C (Q₂ j) ∈ Icc (i.val : ℝ) (i.val + 1) := fun {_ j} hi hj ↦
    (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC hi (hbd₂ j)).mp hj
  have hj_ex : ∀ i : Fin n, ∃ j : Fin m₁, Q₂ j ∈ C.edgeSet ℝ i := hQ₂.side_contains_vertex
  let jof : Fin n → Fin m₁ := fun i ↦ Classical.choose (hj_ex i)
  have hjof : ∀ i : Fin n, Q₂ (jof i) ∈ C.edgeSet ℝ i := fun i ↦ Classical.choose_spec (hj_ex i)
  have hmono_lt : ∀ i : ℕ, ∀ hi : i + 1 < n - 1,
      (jof ⟨i, by omega⟩).val ≤ (jof ⟨i + 1, by omega⟩).val := fun i hi ↦ by
    have h1 := (hcoord_lt (i := ⟨i, by omega⟩) (by simp; omega) (hjof ⟨i, by omega⟩)).2
    have h2 := (hcoord_lt (i := ⟨i + 1, by omega⟩) (by simp; omega) (hjof ⟨i + 1, by omega⟩)).1
    exact Fin.le_def.mp (hr_sm.le_iff_le.mp (by push_cast at h1 h2; linarith))
  have hex_seq : ∃ a : ℕ → ℕ, (∀ t < n, a t ≤ a (t + 1)) ∧ a n = a 0 + m₁ ∧
      ∀ t < n, Q₂ ((finRotate m₁)^[a t] 0) ∈ C.edgeSet ℝ ((finRotate n)^[t] 0) := by
    by_cases h0 : Q₂ (jof ⟨n - 1, by omega⟩) = C 0
    · have hj0_zero : jof ⟨n - 1, by omega⟩ = 0 := by
        have hmin : boundaryCoord C (Q₂ (jof ⟨n - 1, by omega⟩)) = 0 := by
          rw [h0, IsStrictlyPosConvex.boundaryCoord_apply hC 0]; simp
        exact le_antisymm (hr_sm.le_iff_le.mp (by
          rw [hmin]; exact (boundaryCoord_mem_Ico C (hbd₂ 0)).1)) (Fin.zero_le _)
      have hQ20 : Q₂ 0 = C 0 := hj0_zero ▸ h0
      refine ⟨fun t ↦ if t = 0 then 0 else if h : t < n - 1 then (jof ⟨t, by omega⟩).val else m₁,
        fun t ht ↦ ?_, by simp [show n ≠ 0 by omega, show ¬n < n - 1 by omega], fun t ht ↦ ?_⟩
      · by_cases ht0 : t = 0
        · subst ht0; simp [show (1 : ℕ) < n - 1 by omega]
        · by_cases hlt : t + 1 < n - 1
          · simp only [ht0, show t + 1 ≠ 0 by omega, show t < n - 1 by omega, hlt, ↓reduceIte,
              ↓reduceDIte]
            exact hmono_lt t hlt
          · by_cases htn : t < n - 1
            · simp only [ht0, show t + 1 ≠ 0 by omega, htn, hlt, ↓reduceIte, ↓reduceDIte]
              exact (jof ⟨t, by omega⟩).isLt.le
            · simp [ht0, htn, hlt]
      · by_cases ht0 : t = 0
        · subst ht0; simp [hQ20, C.apply_mem_edgeSet_self ℝ 0]
        · by_cases htn : t < n - 1
          · simp only [ht0, htn, ↓reduceIte, ↓reduceDIte, iterate_finRotate_zero_eq]
            rw [show (finRotate n)^[t] (0 : Fin n) = ⟨t, ht⟩ from
              Fin.ext (by rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt ht])]
            exact hjof ⟨t, ht⟩
          · simp only [ht0, htn, ↓reduceIte, ↓reduceDIte, iterate_finRotate_n, hQ20]
            have hrot : finRotate n ((finRotate n)^[t] (0 : Fin n)) = 0 := by
              rw [← Function.iterate_succ_apply' (finRotate n), show t.succ = n by omega,
                iterate_finRotate_n]
            have hmem := C.apply_finRotate_mem_edgeSet ℝ ((finRotate n)^[t] 0)
            rwa [hrot] at hmem
    · have hlast_ge : ((n - 1 : ℕ) : ℝ) ≤ boundaryCoord C (Q₂ (jof ⟨n - 1, by omega⟩)) := by
        have hm := hjof ⟨n - 1, by omega⟩
        rw [edgeSet_eq_image_edgePath] at hm
        obtain ⟨s, ⟨hs0, hs1⟩, hse⟩ := hm
        have hs_lt : s < 1 := lt_of_le_of_ne hs1 fun h1 ↦ h0 (by
          rw [← hse, h1, show C.edgePath ℝ ⟨n - 1, by omega⟩ 1 =
            C (finRotate n ⟨n - 1, by omega⟩) by simp [edgePath]]
          have hrot : finRotate n ⟨n - 1, by omega⟩ = 0 := Fin.ext (by
            rw [finRotate_val_eq]; simp [Nat.sub_add_cancel (by omega : 1 ≤ n)])
          rw [hrot])
        rw [← hse, IsStrictlyPosConvex.boundaryCoord_edgePath hC ⟨n - 1, by omega⟩ ⟨hs0, hs_lt⟩]
        simp; linarith
      have hmono_last : (jof ⟨n - 2, by omega⟩).val ≤ (jof ⟨n - 1, by omega⟩).val := by
        have h1 := (hcoord_lt (i := ⟨n - 2, by omega⟩) (by simp; omega) (hjof ⟨n - 2, by omega⟩)).2
        have : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n - 2 + 1 = n - 1)
        exact Fin.le_def.mp (hr_sm.le_iff_le.mp (by linarith))
      refine ⟨fun t ↦ if h : t < n then (jof ⟨t, h⟩).val else (jof ⟨0, by omega⟩).val + m₁,
        fun t ht ↦ ?_, by simp [NeZero.pos n], fun t ht ↦ ?_⟩
      · by_cases hlt : t + 1 < n
        · simp only [ht, hlt, ↓reduceDIte]
          by_cases hlt2 : t + 1 < n - 1
          · exact hmono_lt t hlt2
          · have hteq : t = n - 2 := by omega
            subst hteq; simpa [show n - 2 + 1 = n - 1 by omega] using hmono_last
        · simp only [ht, hlt, ↓reduceDIte]; have := (jof ⟨t, ht⟩).isLt; omega
      · simp only [ht, ↓reduceDIte, iterate_finRotate_zero_eq]
        rw [show (finRotate n)^[t] (0 : Fin n) = ⟨t, ht⟩ from
          Fin.ext (by rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt ht])]
        exact hjof ⟨t, ht⟩
  obtain ⟨a, ha_mono, ha_end, ha_mem⟩ := hex_seq
  let x : ℕ → E := fun t ↦ Q₂ ((finRotate m₁)^[a t] 0)
  have hx0 : x 0 ∈ C.edgeSet ℝ 0 := by simpa [x] using ha_mem 0 (by omega)
  rw [edgeSet_eq_image_edgePath] at hx0; obtain ⟨τ, hτ, hτ_eq⟩ := hx0
  refine ⟨τ, hτ, ?_⟩
  have hxn : x n = x 0 := by
    dsimp only [x]; rw [ha_end, add_comm, Function.iterate_add_apply, iterate_finRotate_n]
  have hunf := dist_unfoldReflect_le_sum C (finRotate n 0) (n - 1) x fun t ht ↦ by
    rw [← Function.iterate_succ_apply (finRotate n) t 0]
    exact edgeSet_subset_edgeLine C _ (ha_mem (t + 1) (by omega))
  rw [show n - 1 + 1 = n by omega, hxn] at hunf
  have hstep_sum : ∑ t ∈ Finset.range n, dist (x t) (x (t + 1)) ≤
      ∑ t ∈ Finset.range n, ∑ s ∈ Finset.Ico (a t) (a (t + 1)),
        Q₂.edgeLength ((finRotate m₁)^[s] 0) :=
    Finset.sum_le_sum fun t ht ↦ dist_iterate_finRotate_le_sum_Ico Q₂
      (ha_mono t (Finset.mem_range.mp ht))
  have htele : ∀ k : ℕ, k ≤ n →
      ∑ t ∈ Finset.range k, ∑ s ∈ Finset.Ico (a t) (a (t + 1)),
        Q₂.edgeLength ((finRotate m₁)^[s] 0) =
      ∑ s ∈ Finset.Ico (a 0) (a k), Q₂.edgeLength ((finRotate m₁)^[s] 0) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have ha0k : a 0 ≤ a k := by
        clear ih; induction k with
        | zero => exact le_rfl
        | succ k' ih' => exact (ih' (by omega)).trans (ha_mono k' (by omega))
      rw [Finset.sum_range_succ, ih (by omega),
        Finset.sum_Ico_consecutive _ ha0k (ha_mono k (by omega))]
  have hle_Q2 : unfoldedLength C τ ≤ Q₂.perimeter := by
    rw [unfoldedLength_def, dist_comm, unfoldedEndPoint_def, fullUnfoldReflect_def, startPoint_def,
      hτ_eq]
    calc dist (unfoldReflect C (finRotate n 0) (n - 1) (x 0)) (x 0)
        ≤ ∑ t ∈ Finset.range n, dist (x t) (x (t + 1)) := hunf
      _ ≤ ∑ s ∈ Finset.Ico (a 0) (a n), Q₂.edgeLength ((finRotate m₁)^[s] 0) :=
            hstep_sum.trans_eq (htele n le_rfl)
      _ = Q₂.perimeter := by rw [ha_end]; exact sum_Ico_edgeLength_eq_perimeter Q₂ (a 0)
  exact hle_Q2.trans (by
    rw [show Q₂.perimeter = Q₁.perimeter from perimeter_iterate_rotate Q₁ r]; exact hp₁)

omit [Fact (finrank ℝ E = 2)] in
/-- Quadratic expansion of `unfoldedLength C (τ₀ + h) ^ 2` around `τ₀`. -/
theorem unfoldedLength_sq_expand (C : Polygon E n) (τ₀ h : ℝ) :
    unfoldedLength C (τ₀ + h) ^ 2 =
      unfoldedLength C τ₀ ^ 2 +
        2 * h * ⟪unfoldVec C τ₀, C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)⟫ +
        h ^ 2 * ‖C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)‖ ^ 2 := by
  set w := C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)
  have hlen : ∀ τ : ℝ, unfoldedLength C τ = ‖unfoldVec C τ‖ := fun τ ↦ by
    rw [unfoldedLength_def, dist_eq_norm, unfoldVec_def]
  have hv : unfoldVec C (τ₀ + h) = unfoldVec C τ₀ + h • w := by
    rw [unfoldVec_eq_affine, unfoldVec_eq_affine]; module
  rw [hlen, hlen, hv, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]; ring

omit [Fact (finrank ℝ E = 2)] in
/-- At any local minimum `τ₀` of `unfoldedLength C` on an open set `U`, `unfoldVec C τ₀` is
orthogonal to the linear-velocity vector `C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)`.
-/
theorem inner_unfoldVec_eq_zero_of_isLocalMin {C : Polygon E n} {U : Set ℝ} {τ₀ : ℝ}
    (hU : IsOpen U) (hτ₀ : τ₀ ∈ U) (hmin : ∀ τ ∈ U, unfoldedLength C τ₀ ≤ unfoldedLength C τ) :
    ⟪unfoldVec C τ₀, C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)⟫ = 0 := by
  set w := C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)
  set c := ⟪unfoldVec C τ₀, w⟫
  by_contra hc
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU τ₀ hτ₀
  set s := min (δ / (2 * |c|)) (1 / (‖w‖ ^ 2 + 1))
  have hs_pos : 0 < s := lt_min (div_pos hδ_pos (by positivity)) (by positivity)
  have hs1 : s ≤ δ / (2 * |c|) := min_le_left _ _
  have hs2 : s ≤ 1 / (‖w‖ ^ 2 + 1) := min_le_right _ _
  set h := -(s * c)
  have hmem : τ₀ + h ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hs_pos]
    have hmul : s * |c| ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_right hs1 (abs_nonneg c)
      rwa [div_mul_eq_mul_div, show δ * |c| / (2 * |c|) = δ / 2 by
        field_simp [abs_ne_zero.mpr hc]] at this
    linarith)
  have hle : unfoldedLength C τ₀ ^ 2 ≤ unfoldedLength C (τ₀ + h) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hmin _ hmem) 2
  rw [unfoldedLength_sq_expand] at hle
  have hbound : s * ‖w‖ ^ 2 < 2 := by
    have : s * (‖w‖ ^ 2 + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hs2 (by positivity : 0 ≤ ‖w‖ ^ 2 + 1)
      rwa [one_div_mul_cancel (by positivity)] at this
    nlinarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hneg : 2 * h * c + h ^ 2 * ‖w‖ ^ 2 < 0 := by
    have hfac : 2 * h * c + h ^ 2 * ‖w‖ ^ 2 = -(s * c ^ 2 * (2 - s * ‖w‖ ^ 2)) := by
      dsimp only [h]; ring
    rw [hfac]; nlinarith [mul_pos (mul_pos hs_pos hc2) (show 0 < 2 - s * ‖w‖ ^ 2 by linarith)]
  linarith

omit [Fact (finrank ℝ E = 2)] in
/-- Any local minimum `τ₀` of `unfoldedLength C` on an open set `U` is a global minimum on `ℝ`. -/
theorem unfoldedLength_le_of_isLocalMin {C : Polygon E n} {U : Set ℝ} {τ₀ : ℝ}
    (hU : IsOpen U) (hτ₀ : τ₀ ∈ U) (hmin : ∀ τ ∈ U, unfoldedLength C τ₀ ≤ unfoldedLength C τ)
    (τ : ℝ) : unfoldedLength C τ₀ ≤ unfoldedLength C τ := by
  have hinner := inner_unfoldVec_eq_zero_of_isLocalMin hU hτ₀ hmin
  have hsq := unfoldedLength_sq_expand C τ₀ (τ - τ₀)
  rw [add_sub_cancel, hinner, mul_zero, add_zero] at hsq
  have hle : unfoldedLength C τ₀ ^ 2 ≤ unfoldedLength C τ ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (τ - τ₀),
      sq_nonneg ‖C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)‖]
  have h0 : 0 ≤ unfoldedLength C τ₀ := dist_nonneg
  have h1 : 0 ≤ unfoldedLength C τ := dist_nonneg
  nlinarith

/-- **Remark 4 (forward direction)** (``): any minimum-perimeter inscribed polygon
`Q` with `cyclicSeq C Q = allUnusedSeq n` admits a cyclic rotation equal to an unfolded orbit
`IsUnfoldedOrbit C τ₀` minimizing `unfoldedLength C` over `validUnfoldedParams C`. -/
theorem rem_alln_forward {C Q : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinPerimeterInscribed o C Q) (hs : cyclicSeq C Q = allUnusedSeq n) :
    ∃ (τ₀ : ℝ) (r : ℕ), IsUnfoldedOrbit C τ₀ (Polygon.rotate^[r] Q) ∧
      ∀ τ ∈ validUnfoldedParams C, unfoldedLength C τ₀ ≤ unfoldedLength C τ := by
  obtain ⟨r, hr⟩ := exists_rotate_mem_openEdgeSet_of_cyclicSeq_eq_allUnused hC hn hQ hs
  obtain ⟨τ₀, hτ₀, hq0⟩ := (mem_openEdgeSet_iff_mem_edgePath C 0).mp (hr 0)
  have hQ' : IsMinPerimeterInscribed o C (Polygon.rotate^[r] Q) := by
    rw [isMinPerimeterInscribed_iff] at hQ ⊢
    refine ⟨?_, by rw [perimeter_iterate_rotate]; exact hQ.2⟩
    have : ∀ t : ℕ, IsInscribedIn o (Polygon.rotate^[t] Q) C := fun t ↦ by
      induction t with
      | zero => exact hQ.1
      | succ t ih => rw [Function.iterate_succ_apply']; exact ih.rotate_left
    exact this r
  have horb : IsUnfoldedOrbit C τ₀ (Polygon.rotate^[r] Q) :=
    ⟨hτ₀, hq0.symm, hr, fun k _ ↦ hQ'.mem_openSegment_edgeReflection_at_openEdgeSet hC hn (hr k)⟩
  refine ⟨τ₀, r, horb, fun τ ⟨Qτ, hQτ⟩ ↦ ?_⟩
  rw [← horb.perimeter_eq (by omega), ← hQτ.perimeter_eq (by omega)]
  exact (isMinPerimeterInscribed_iff_forall_le.mp hQ').2 n Qτ
    (isStrictlyPosConvex_of_mem_openEdgeSet hC hQτ.mem_openEdge).2.1

/-- **Remark 4 (converse direction)** (``): if `IsUnfoldedOrbit C τ₀ Q` minimizes
`unfoldedLength C` over `validUnfoldedParams C`, then `Q` is minimum-perimeter inscribed in `C`
with `cyclicSeq C Q = allUnusedSeq n`. -/
theorem rem_alln_converse {C Q : Polygon E n} {τ₀ : ℝ} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsUnfoldedOrbit C τ₀ Q)
    (hmin : ∀ τ ∈ validUnfoldedParams C, unfoldedLength C τ₀ ≤ unfoldedLength C τ) :
    IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n := by
  obtain ⟨-, hins, hseq⟩ := isStrictlyPosConvex_of_mem_openEdgeSet hC hQ.mem_openEdge
  refine ⟨isMinPerimeterInscribed_iff_forall_le.mpr ⟨hins, fun k Q' hQ' ↦ ?_⟩, hseq⟩
  obtain ⟨τ, -, hle⟩ := dist_unfoldReflect_le_perimeter hC hn hQ'
  rw [hQ.perimeter_eq (by omega)]
  exact (unfoldedLength_le_of_isLocalMin (isOpen_validUnfoldedParams hC (by omega))
    ⟨Q, hQ⟩ hmin τ).trans hle

/-- **Remark 4** (``): an `n`-gon `Q` is minimum-perimeter inscribed with
`cyclicSeq C Q = allUnusedSeq n` iff some cyclic rotation of `Q` is an unfolded orbit
`IsUnfoldedOrbit C τ₀` minimizing `unfoldedLength C` over `validUnfoldedParams C`. -/
theorem rem_alln {C Q : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    (IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n) ↔
      ∃ (τ₀ : ℝ) (r : ℕ), IsUnfoldedOrbit C τ₀ (Polygon.rotate^[r] Q) ∧
        ∀ τ ∈ validUnfoldedParams C, unfoldedLength C τ₀ ≤ unfoldedLength C τ := by
  refine ⟨fun ⟨hQ, hs⟩ ↦ rem_alln_forward hC hn hQ hs, fun ⟨τ₀, r, horb, hmin⟩ ↦ ?_⟩
  obtain ⟨hQ', hs'⟩ := rem_alln_converse hC hn horb hmin
  rw [cyclicSeq_iterate_rotate_left] at hs'
  rw [isMinPerimeterInscribed_iff, perimeter_iterate_rotate] at hQ'
  have hins : IsInscribedIn o Q C := by
    have hrot : ∀ (t : ℕ) (P : Polygon E n),
        IsInscribedIn o (Polygon.rotate^[t] P) C → IsInscribedIn o P C := fun t ↦ by
      induction t with
      | zero => exact fun _ h ↦ h
      | succ t ih =>
        intro P h; rw [Function.iterate_succ_apply] at h
        exact (isInscribedIn_rotate_left_iff o P C).mp (ih P.rotate h)
    exact hrot r Q hQ'.1
  exact ⟨isMinPerimeterInscribed_iff.mpr ⟨hins, hQ'.2⟩, hs'⟩

end OrientedOrbits

end UnfoldedOrbits

end Papers.arxiv_2101_03061
