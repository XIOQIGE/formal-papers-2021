module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterReflection

/-!
# Reflection Unfolding Chains, Vertex Counts, and Non-Fagnano Uniqueness

Successive edge-line reflections (`unfoldReflect`), chain collinearity, length, and uniqueness,
the exact vertex-count identity correcting line 249 of the paper, and uniqueness for
minimum-perimeter inscribed polygons whose cyclic sequence is not `allUnusedSeq n`
(the `s ≠ NN...N` part of Theorem 3, ``).

## Main declarations

* **Cyclic sequence and reflection unfolding**: `allUnusedSeq`, `unfoldReflect`,
  `unfoldReflect_add`, `unfoldReflect_succ_left`, `det_linear_unfoldReflect`,
  `dist_unfoldReflect_le_sum`, `unfoldReflect_chain_collinear_and_dist`,
  `unfoldReflect_chain_unique`.
* **Exact vertex count and non-`NN...N` uniqueness**:
  `IsMinPerimeterInscribed.card_vertices_add_used_eq_add_consecUsed`,
  `IsMinPerimeterInscribed.card_vertices_eq_of_cyclicSeq_eq_allUnused`,
  `IsMinPerimeterInscribed.card_vertices_gt_sub_used_of_consecUsed`,
  `vertexSet_eq_of_cyclicSeq_eq_of_ne_allUnused`,
  `exists_unique_hull_of_cyclicSeq_ne_allUnused`.
* **All-unused alignment**: `isStrictlyPosConvex_of_mem_openEdgeSet`,
  `exists_rotate_mem_openEdgeSet_of_cyclicSeq_eq_allUnused`.

## Source correspondence

* `arxiv_re_revised.tex` (``,
  lines 246–279):
  - Line 249 vertex-count observation:
    `IsMinPerimeterInscribed.card_vertices_add_used_eq_add_consecUsed`.
  - `` Part (i) for `s ≠ NN...N`:
    `vertexSet_eq_of_cyclicSeq_eq_of_ne_allUnused`,
    `exists_unique_hull_of_cyclicSeq_ne_allUnused`.

## Formalization notes

* Line 249 claims that if `s(Q)` contains `k` `U`s then `Q` has `n - k` vertices. The exact
  identity is `m + k = n + a` where `a` is the number of consecutive `UU` pairs
  (`IsMinPerimeterInscribed.card_vertices_add_used_eq_add_consecUsed`), so `m = n - k` fails
  whenever `s(Q)` has adjacent `U`s (`a > 0`;
  `IsMinPerimeterInscribed.card_vertices_gt_sub_used_of_consecUsed`).
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Cyclic Sequences, Unfolding Reflection Chains, and Segment Geometry -/

section UnfoldReflect

/-- The all-unused cyclic sequence `NN...N` of length `n`. -/
def allUnusedSeq (n : ℕ) : Fin n → VertexStatus := fun _ ↦ .unused

/-- Definitional unfolding of `allUnusedSeq`. -/
theorem allUnusedSeq_def (n : ℕ) : allUnusedSeq n = fun _ ↦ .unused := by rfl

@[simp, grind =] theorem allUnusedSeq_apply (n : ℕ) (i : Fin n) :
    allUnusedSeq n i = .unused := by rfl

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

private lemma iterate_finRotate_symm_cancel {n : ℕ} (a : ℕ) (i : Fin n) :
    (finRotate n)^[a] ((finRotate n).symm^[a] i) = i := by
  induction a generalizing i with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih,
      (finRotate n).apply_symm_apply]

private lemma iterate_finRotate_symm_left {n : ℕ} (d : ℕ) (i : Fin n) :
    (finRotate n).symm^[d] ((finRotate n)^[d] i) = i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply (finRotate n), Function.iterate_succ_apply' (finRotate n).symm,
      ih, (finRotate n).symm_apply_apply]

private lemma iterate_finRotate_exists {n : ℕ} [NeZero n] (a b : Fin n) :
    ∃ d : ℕ, (finRotate n)^[d] a = b :=
  ⟨(b.val + (n - a.val)) % n, Fin.ext (by
    rw [val_iterate_finRotate, Nat.add_mod_mod, show a.val + (b.val + (n - a.val)) = b.val + n by
      have := a.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt])⟩

private lemma iterate_rotate_apply {P : Type*} {m : ℕ} (Q : Polygon P m) (r : ℕ) (k : Fin m) :
    (Polygon.rotate^[r] Q) k = Q ((finRotate m)^[r] k) := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, rotate_apply, Function.iterate_succ_apply']

section AffineUnfold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Successive affine reflection across `k` consecutive edge lines of `C` starting at edge `i`:
reflecting first across `edgeLine C i`, then `edgeLine C (finRotate n i)`, ..., up to
`edgeLine C ((finRotate n)^[k - 1] i)`. -/
noncomputable def unfoldReflect (C : Polygon E n) (i : Fin n) : ℕ → (E ≃ᵃⁱ[ℝ] E)
  | 0 => AffineIsometryEquiv.refl ℝ E
  | k + 1 => (unfoldReflect C i k).trans (edgeReflection C ((finRotate n)^[k] i))

/-- Definitional zero case of `unfoldReflect`. -/
@[simp] theorem unfoldReflect_zero (C : Polygon E n) (i : Fin n) :
    unfoldReflect C i 0 = AffineIsometryEquiv.refl ℝ E := by rfl

/-- Definitional successor recurrence of `unfoldReflect`. -/
theorem unfoldReflect_succ (C : Polygon E n) (i : Fin n) (k : ℕ) :
    unfoldReflect C i (k + 1) =
      (unfoldReflect C i k).trans (edgeReflection C ((finRotate n)^[k] i)) := by rfl

theorem unfoldReflect_succ_apply (C : Polygon E n) (i : Fin n) (k : ℕ) (x : E) :
    unfoldReflect C i (k + 1) x =
      edgeReflection C ((finRotate n)^[k] i) (unfoldReflect C i k x) := by rfl

theorem unfoldReflect_one (C : Polygon E n) (i : Fin n) :
    unfoldReflect C i 1 = edgeReflection C i := by
  ext x; simp [unfoldReflect_succ_apply]

/-- Concatenation law for `unfoldReflect`: reflecting across `a` edges starting at `i` followed by
`b` edges starting at `(finRotate n)^[a] i` equals reflecting across `a + b` edges starting at `i`.
-/
theorem unfoldReflect_add (C : Polygon E n) (i : Fin n) (a b : ℕ) :
    (unfoldReflect C i a).trans (unfoldReflect C ((finRotate n)^[a] i) b) =
      unfoldReflect C i (a + b) := by
  induction b with
  | zero => ext x; simp
  | succ b ih =>
    ext x
    change edgeReflection C ((finRotate n)^[b] ((finRotate n)^[a] i))
        (((unfoldReflect C i a).trans (unfoldReflect C ((finRotate n)^[a] i) b)) x) =
      edgeReflection C ((finRotate n)^[a + b] i) (unfoldReflect C i (a + b) x)
    rw [ih, ← Function.iterate_add_apply, add_comm b a]

/-- Left-step recurrence for `unfoldReflect`: reflect across `i`, then across `k` edges from
`finRotate n i`. -/
theorem unfoldReflect_succ_left (C : Polygon E n) (i : Fin n) (k : ℕ) :
    unfoldReflect C i (k + 1) =
      (edgeReflection C i).trans (unfoldReflect C (finRotate n i) k) := by
  have h := unfoldReflect_add C i 1 k
  rw [unfoldReflect_one, Function.iterate_one, Nat.add_comm] at h; exact h.symm

theorem unfoldReflect_succ_left_apply (C : Polygon E n) (i : Fin n) (k : ℕ) (x : E) :
    unfoldReflect C i (k + 1) x =
      unfoldReflect C (finRotate n i) k (edgeReflection C i x) := by
  rw [unfoldReflect_succ_left]; rfl

/-- Determinant of the linear part of `unfoldReflect C i k` is `(-1)^k`. -/
theorem det_linear_unfoldReflect [Fact (finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (i : Fin n) (k : ℕ) :
    LinearMap.det (unfoldReflect C i k).linear.toLinearMap = (-1 : ℝ) ^ k := by
  induction k with
  | zero => exact LinearMap.det_id
  | succ k ih =>
    have hcomp : (unfoldReflect C i (k + 1)).linear.toLinearMap =
        (edgeReflection C ((finRotate n)^[k] i)).linear.toLinearMap.comp
          (unfoldReflect C i k).linear.toLinearMap := by ext x; rfl
    rw [hcomp, LinearMap.det_comp, det_linear_edgeReflection o hC, ih, pow_succ']

/-- Unfolded triangle inequality: if intermediate vertices `x 1, ..., x k` lie on the consecutive
edge lines `edgeLine C i, ..., edgeLine C ((finRotate n)^[k - 1] i)`, then
`dist (unfoldReflect C i k (x 0)) (x (k + 1)) ≤ ∑ t ∈ Finset.range (k + 1), dist (x t) (x (t + 1))`.
-/
theorem dist_unfoldReflect_le_sum (C : Polygon E n) (i : Fin n) :
    ∀ (k : ℕ) (x : ℕ → E),
      (∀ t : ℕ, t < k → x (t + 1) ∈ edgeLine C ((finRotate n)^[t] i)) →
      dist (unfoldReflect C i k (x 0)) (x (k + 1)) ≤
        ∑ t ∈ Finset.range (k + 1), dist (x t) (x (t + 1))
  | 0, x, _ => by simp
  | k + 1, x, hx => by
    rw [Finset.sum_range_succ, unfoldReflect_succ_apply]
    set R := edgeReflection C ((finRotate n)^[k] i)
    have hfix : R (x (k + 1)) = x (k + 1) :=
      edgeReflection_apply_of_mem_edgeLine C _ (hx k (Nat.lt_succ_self k))
    have hih := dist_unfoldReflect_le_sum C i k x (fun t ht ↦ hx t (Nat.lt_succ_of_lt ht))
    have hdist : dist (R (unfoldReflect C i k (x 0))) (x (k + 1)) =
        dist (unfoldReflect C i k (x 0)) (x (k + 1)) := by
      conv_lhs => rw [← hfix]
      exact R.isometry.dist_eq _ _
    linarith [dist_triangle (R (unfoldReflect C i k (x 0))) (x (k + 1)) (x (k + 2))]

end AffineUnfold

section OpenSegmentHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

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

private lemma openSegment_inter_affineSubspace_unique {L : AffineSubspace ℝ E} {a b x y : E}
    (hb : b ∉ L) (hx_seg : x ∈ openSegment ℝ a b) (hx_L : x ∈ L)
    (hy_seg : y ∈ openSegment ℝ a b) (hy_L : y ∈ L) : x = y := by
  rw [openSegment_eq_image_lineMap] at hx_seg hy_seg
  obtain ⟨s, -, rfl⟩ := hx_seg; obtain ⟨t, -, rfl⟩ := hy_seg
  by_contra hne
  have hst : t - s ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (congrArg _ h.symm)
  have hb_eq : b = AffineMap.lineMap (AffineMap.lineMap a b s) (AffineMap.lineMap a b t)
      ((1 - s) / (t - s)) := by
    simp only [AffineMap.lineMap_apply_module]
    have hc1 : (1 - (1 - s) / (t - s)) * (1 - s) + (1 - s) / (t - s) * (1 - t) = 0 := by
      field_simp [hst]; ring
    have hc2 : (1 - (1 - s) / (t - s)) * s + (1 - s) / (t - s) * t = 1 := by
      field_simp [hst]; ring
    calc b = (0 : ℝ) • a + (1 : ℝ) • b := by simp
      _ = ((1 - (1 - s) / (t - s)) * (1 - s) + (1 - s) / (t - s) * (1 - t)) • a +
            ((1 - (1 - s) / (t - s)) * s + (1 - s) / (t - s) * t) • b := by rw [hc1, hc2]
      _ = _ := by module
  exact hb (hb_eq ▸ AffineMap.lineMap_mem ((1 - s) / (t - s)) hx_L hy_L)

/-- **Unfolding chain collinearity and length**: if `q 1, ..., q k` lie on consecutive edge lines
`edgeLine C i, ..., edgeLine C ((finRotate n)^[k - 1] i)` and satisfy the reflected-collinearity
optic reflection condition at each interior vertex, then:
1. for `k ≥ 1`, `q k ∈ openSegment ℝ (unfoldReflect C i k (q 0)) (q (k + 1))`;
2. `dist (unfoldReflect C i k (q 0)) (q (k + 1))`
   `= ∑ t ∈ Finset.range (k + 1), dist (q t) (q (t + 1))`.
-/
theorem unfoldReflect_chain_collinear_and_dist {n : ℕ} (C : Polygon E n) (i : Fin n) :
    ∀ (k : ℕ) (q : ℕ → E),
      (∀ t : ℕ, t < k → q (t + 1) ∈ edgeLine C ((finRotate n)^[t] i)) →
      (∀ t : ℕ, t < k → q (t + 1) ∈ openSegment ℝ (q t)
        (edgeReflection C ((finRotate n)^[t] i) (q (t + 2)))) →
      (1 ≤ k → q k ∈ openSegment ℝ (unfoldReflect C i k (q 0)) (q (k + 1))) ∧
        dist (unfoldReflect C i k (q 0)) (q (k + 1)) =
          ∑ t ∈ Finset.range (k + 1), dist (q t) (q (t + 1))
  | 0, q, _, _ => ⟨fun h ↦ by omega, by simp⟩
  | k + 1, q, hline, hrefl => by
    have hih := unfoldReflect_chain_collinear_and_dist C i k q
      (fun t ht ↦ hline t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hrefl t (Nat.lt_succ_of_lt ht))
    set R := edgeReflection C ((finRotate n)^[k] i)
    have hfix : R (q (k + 1)) = q (k + 1) :=
      edgeReflection_apply_of_mem_edgeLine C _ (hline k (Nat.lt_succ_self k))
    have hstep_seg : q (k + 1) ∈ openSegment ℝ (R (q k)) (q (k + 2)) := by
      have h := map_mem_openSegment R (hrefl k (Nat.lt_succ_self k))
      rwa [hfix, edgeReflection_involutive C _ (q (k + 2))] at h
    have hseg : q (k + 1) ∈ openSegment ℝ (unfoldReflect C i (k + 1) (q 0)) (q (k + 2)) := by
      rw [unfoldReflect_succ_apply]
      cases k with
      | zero => simpa [R] using hstep_seg
      | succ k' =>
        have hprev := map_mem_openSegment R (hih.1 (Nat.succ_le_succ (Nat.zero_le k')))
        rw [hfix] at hprev; exact mem_openSegment_trans_left hprev hstep_seg
    refine ⟨fun _ ↦ hseg, ?_⟩
    rw [Finset.sum_range_succ, ← hih.2]; rw [openSegment_eq_image_lineMap] at hseg
    obtain ⟨t, ⟨ht0, ht1⟩, hqt⟩ := hseg
    have hadd := dist_add_eq_of_lineMap (a := unfoldReflect C i (k + 1) (q 0)) (b := q (k + 2))
      ht0 ht1
    rw [hqt] at hadd
    have hdist : dist (unfoldReflect C i (k + 1) (q 0)) (q (k + 1)) =
        dist (unfoldReflect C i k (q 0)) (q (k + 1)) := by
      rw [unfoldReflect_succ_apply]; conv_lhs => rw [← hfix]
      exact R.isometry.dist_eq _ _
    linarith

/-- **Unfolding chain uniqueness**: two reflected-collinear chains of `k` reflections with the same
endpoints `q 0 = q' 0` and `q (k + 1) = q' (k + 1)`, where each `q (t + 2) ∉ edgeLine C (i + t)`,
coincide at every index `t ≤ k + 1`. -/
theorem unfoldReflect_chain_unique {n : ℕ} (C : Polygon E n) (i : Fin n) :
    ∀ (k : ℕ) (q q' : ℕ → E),
      q 0 = q' 0 → q (k + 1) = q' (k + 1) →
      (∀ t : ℕ, t < k → q (t + 1) ∈ edgeLine C ((finRotate n)^[t] i)) →
      (∀ t : ℕ, t < k → q' (t + 1) ∈ edgeLine C ((finRotate n)^[t] i)) →
      (∀ t : ℕ, t < k → q (t + 2) ∉ edgeLine C ((finRotate n)^[t] i)) →
      (∀ t : ℕ, t < k → q (t + 1) ∈ openSegment ℝ (q t)
        (edgeReflection C ((finRotate n)^[t] i) (q (t + 2)))) →
      (∀ t : ℕ, t < k → q' (t + 1) ∈ openSegment ℝ (q' t)
        (edgeReflection C ((finRotate n)^[t] i) (q' (t + 2)))) →
      ∀ t : ℕ, t ≤ k + 1 → q t = q' t
  | 0, q, q', h0, h1, _, _, _, _, _, t, ht => by
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl <;> assumption
  | k + 1, q, q', h0, hlast, hl, hl', hnot, hr, hr', t, ht => by
    have hq_seg := (unfoldReflect_chain_collinear_and_dist C i (k + 1) q hl hr).1 (by omega)
    have hq'_seg := (unfoldReflect_chain_collinear_and_dist C i (k + 1) q' hl' hr').1 (by omega)
    rw [← h0, ← hlast] at hq'_seg
    have hk1 : q (k + 1) = q' (k + 1) := openSegment_inter_affineSubspace_unique
      (hnot k (Nat.lt_succ_self k)) hq_seg (hl k (Nat.lt_succ_self k))
      hq'_seg (hl' k (Nat.lt_succ_self k))
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact hlast
    · exact unfoldReflect_chain_unique C i k q q' h0 hk1
        (fun s hs ↦ hl s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ hl' s (Nat.lt_succ_of_lt hs))
        (fun s hs ↦ hnot s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ hr s (Nat.lt_succ_of_lt hs))
        (fun s hs ↦ hr' s (Nat.lt_succ_of_lt hs)) t (by omega)

end OpenSegmentHelpers

end UnfoldReflect

/-! ### Section 2: Vertex-Count Formula, Uniqueness for `s ≠ allUnusedSeq`, and Alignment -/

section VertexCountAndChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

private lemma not_mem_edgeLine_of_areaForm_pos {n : ℕ} {C : Polygon E n} {i : Fin n} {x : E}
    (h : 0 < o.areaForm (C (finRotate n i) - C i) (x - C i)) : x ∉ edgeLine C i := by
  intro hx
  rw [edgeLine_def, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
  obtain ⟨t, rfl⟩ := hx
  rw [show AffineMap.lineMap (C i) (C (finRotate n i)) t - C i =
        t • (C (finRotate n i) - C i) by rw [AffineMap.lineMap_apply_module]; module,
    map_smul, o.areaForm_apply_self, smul_zero] at h
  exact lt_irrefl 0 h

private lemma finRotate_ne_self_of_three {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    finRotate m j ≠ j := by
  have : NeZero m := ⟨by omega⟩; simpa [finRotate_apply] using TauCeti.add_one_ne_self (by omega) j

private lemma unused_endpoints_of_mem_openEdgeSet {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    {i : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C i) :
    cyclicSeq C Q i = .unused ∧ cyclicSeq C Q (finRotate n i) = .unused := by
  refine ⟨cyclicSeq_apply_eq_unused_iff.mpr fun ⟨j', hj'⟩ ↦ ?_,
    cyclicSeq_apply_eq_unused_iff.mpr fun ⟨j', hj'⟩ ↦ ?_⟩
  · have heq := hQ.unique_on_side_of_mem_openEdgeSet hC hn hj
      (hj'.symm ▸ C.apply_mem_edgeSet_self ℝ i)
    exact IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hj
      (heq ▸ hj' ▸ C.apply_mem_vertexSet i)
  · have heq := hQ.unique_on_side_of_mem_openEdgeSet hC hn hj
      (hj'.symm ▸ C.apply_finRotate_mem_edgeSet ℝ i)
    exact IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hj
      (heq ▸ hj' ▸ C.apply_mem_vertexSet (finRotate n i))

private lemma exists_unique_openEdgeSet_of_unused_pair {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinPerimeterInscribed o C Q) {i : Fin n} (hi : cyclicSeq C Q i = .unused)
    (hi' : cyclicSeq C Q (finRotate n i) = .unused) :
    ∃! j : Fin m, Q j ∈ openEdgeSet C i := by
  obtain ⟨j, hj⟩ := hQ.isInscribedIn.side_contains_vertex i
  rw [edgeSet_eq_openEdgeSet_union] at hj
  have hopen : Q j ∈ openEdgeSet C i := by
    rcases hj with h | (h | h)
    · exact h
    · exact ((cyclicSeq_apply_eq_unused_iff.mp hi) ⟨j, h⟩).elim
    · exact ((cyclicSeq_apply_eq_unused_iff.mp hi') ⟨j, h⟩).elim
  exact ⟨j, hopen, fun j' hj' ↦
    hQ.unique_on_side_of_mem_openEdgeSet hC hn hopen (openEdgeSet_subset_edgeSet C i hj')⟩

/-- **Exact vertex-count formula** (correcting line 249 of the paper): for any minimum-perimeter
inscribed polygon `Q : Polygon E m` in a strictly positively convex `n`-gon `C` (`5 ≤ n`),
`m + k = n + a`, where `k` is the number of used vertices (`cyclicSeq C Q i = .used`) and `a` is
the number of consecutive `UU` pairs
(`cyclicSeq C Q i = .used ∧ cyclicSeq C Q (finRotate n i) = .used`). -/
theorem IsMinPerimeterInscribed.card_vertices_add_used_eq_add_consecUsed {n m : ℕ}
    {C : Polygon E n} {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinPerimeterInscribed o C Q) :
    m + (Finset.univ.filter (fun i : Fin n ↦ cyclicSeq C Q i = .used)).card =
      n + (Finset.univ.filter (fun i : Fin n ↦
        cyclicSeq C Q i = .used ∧ cyclicSeq C Q (finRotate n i) = .used)).card := by
  classical
  let V_used := Finset.univ.filter (fun j : Fin m ↦ Q j ∈ C.vertexSet)
  let V_open := Finset.univ.filter (fun j : Fin m ↦ Q j ∉ C.vertexSet)
  let U := Finset.univ.filter (fun i : Fin n ↦ cyclicSeq C Q i = .used)
  let U' := Finset.univ.filter (fun i : Fin n ↦ cyclicSeq C Q (finRotate n i) = .used)
  let E_nn := Finset.univ.filter
    (fun i : Fin n ↦ cyclicSeq C Q i = .unused ∧ cyclicSeq C Q (finRotate n i) = .unused)
  have hm_split : m = V_used.card + V_open.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      Finset.filter_union_filter_not_eq, Finset.card_fin]
  have hV_used : V_used.card = U.card := by
    refine Finset.card_bij (fun j hj ↦ Classical.choose (Finset.mem_filter.mp hj).2)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        cyclicSeq_apply_eq_used_iff.mpr
          ⟨j, (Classical.choose_spec (Finset.mem_filter.mp hj).2).symm⟩⟩)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ hQ.isInscribedIn.isStrictlyPosConvex.injective
        ((Classical.choose_spec (Finset.mem_filter.mp hj₁).2).symm.trans
          ((congrArg C heq).trans (Classical.choose_spec (Finset.mem_filter.mp hj₂).2))))
      (fun i hi ↦ ?_)
    obtain ⟨j, hj⟩ := cyclicSeq_apply_eq_used_iff.mp (Finset.mem_filter.mp hi).2
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hj.symm⟩⟩,
      hC.injective ((Classical.choose_spec (⟨i, hj.symm⟩ : Q j ∈ C.vertexSet)).trans hj)⟩
  have hV_open : V_open.card = E_nn.card := by
    have hbd := hQ.vertexSet_subset_boundary hC hn
    have hmem_open : ∀ j ∈ V_open, ∃ i : Fin n, Q j ∈ openEdgeSet C i := fun j hj ↦ by
      have hnot := (Finset.mem_filter.mp hj).2
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hbd (Q.apply_mem_vertexSet j))
      rw [edgeSet_eq_openEdgeSet_union] at hi
      rcases hi with h | (h | h)
      exacts [⟨i, h⟩, (hnot ⟨i, h.symm⟩).elim, (hnot ⟨finRotate n i, h.symm⟩).elim]
    refine Finset.card_bij (fun j hj ↦ Classical.choose (hmem_open j hj))
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        unused_endpoints_of_mem_openEdgeSet hC hn hQ (Classical.choose_spec (hmem_open j hj))⟩)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ (hQ.unique_on_side_of_mem_openEdgeSet hC hn
        (Classical.choose_spec (hmem_open j₁ hj₁))
        (heq ▸ openEdgeSet_subset_edgeSet C _ (Classical.choose_spec (hmem_open j₂ hj₂)))).symm)
      (fun i hi ↦ ?_)
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj, -⟩ := exists_unique_openEdgeSet_of_unused_pair hC hn hQ h1 h2
    have hnot := IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hj
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩,
      IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC
        (Classical.choose_spec (hmem_open j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)))
        (openEdgeSet_subset_edgeSet C i hj)⟩
  have hU'_card : U'.card = U.card := Finset.card_bij (fun i _ ↦ finRotate n i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ (finRotate n).injective h)
    (fun i hi ↦ ⟨(finRotate n).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [(finRotate n).apply_symm_apply]; exact (Finset.mem_filter.mp hi).2⟩,
      (finRotate n).apply_symm_apply i⟩)
  have hcompl : (U ∪ U') ∪ E_nn = Finset.univ := by
    ext i; simp only [U, U', E_nn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases cyclicSeq C Q i <;> cases cyclicSeq C Q (finRotate n i) <;> simp
  have hdisj : Disjoint (U ∪ U') E_nn := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [U, U', E_nn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h | h
    · rw [h] at h2; cases h2.1
    · rw [h] at h2; cases h2.2
  have hinter : U ∩ U' = Finset.univ.filter (fun i : Fin n ↦
      cyclicSeq C Q i = .used ∧ cyclicSeq C Q (finRotate n i) = .used) := by
    ext i; simp only [U, U', Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hcompl, Finset.card_fin] at htot
  have hunion := Finset.card_union_add_card_inter U U'
  rw [hU'_card, hinter] at hunion
  change m + U.card = n + (Finset.univ.filter (fun i : Fin n ↦
    cyclicSeq C Q i = .used ∧ cyclicSeq C Q (finRotate n i) = .used)).card
  omega

/-- Corollary of the exact vertex-count formula: if `cyclicSeq C Q = allUnusedSeq n`, then `m = n`.
-/
theorem IsMinPerimeterInscribed.card_vertices_eq_of_cyclicSeq_eq_allUnused {n m : ℕ}
    {C : Polygon E n} {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinPerimeterInscribed o C Q) (hs : cyclicSeq C Q = allUnusedSeq n) : m = n := by
  have h := hQ.card_vertices_add_used_eq_add_consecUsed hC hn
  have h1 : (Finset.univ.filter (fun i : Fin n ↦ cyclicSeq C Q i = .used)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp [hs]
  have h2 : (Finset.univ.filter (fun i : Fin n ↦
      cyclicSeq C Q i = .used ∧ cyclicSeq C Q (finRotate n i) = .used)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp [hs]
  omega

/-- Corollary documenting the line-249 discrepancy: whenever `cyclicSeq C Q` contains two
consecutive `.used` entries, `m > n - k` (so `m ≠ n - k`). -/
theorem IsMinPerimeterInscribed.card_vertices_gt_sub_used_of_consecUsed {n m : ℕ}
    {C : Polygon E n} {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinPerimeterInscribed o C Q)
    (hconsec : ∃ i : Fin n, cyclicSeq C Q i = .used ∧ cyclicSeq C Q (finRotate n i) = .used) :
    n - (Finset.univ.filter (fun i : Fin n ↦ cyclicSeq C Q i = .used)).card < m := by
  have h := hQ.card_vertices_add_used_eq_add_consecUsed hC hn
  obtain ⟨i, hi1, hi2⟩ := hconsec
  have ha : 0 < (Finset.univ.filter (fun r : Fin n ↦
      cyclicSeq C Q r = .used ∧ cyclicSeq C Q (finRotate n r) = .used)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩⟩
  have hk : (Finset.univ.filter (fun r : Fin n ↦ cyclicSeq C Q r = .used)).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  omega

private lemma step_prev_of_mem_openEdgeSet {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    {r : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C r) :
    (cyclicSeq C Q ((finRotate n).symm r) = .used →
      Q ((finRotate m).symm j) = C ((finRotate n).symm r)) ∧
    (cyclicSeq C Q ((finRotate n).symm r) = .unused →
      Q ((finRotate m).symm j) ∈ openEdgeSet C ((finRotate n).symm r)) := by
  have hadj := (hQ.isInscribedIn.adjacent_edges_of_unique_mem_openEdgeSet hC hn
    (hQ.vertexSet_subset_boundary hC hn) hj
    (fun j' hj' ↦ hQ.unique_on_side_of_mem_openEdgeSet hC hn hj hj')).1
  have hr_un := (unused_endpoints_of_mem_openEdgeSet hC hn hQ hj).1
  rw [edgeSet_eq_openEdgeSet_union, (finRotate n).apply_symm_apply] at hadj
  refine ⟨fun hu ↦ ?_, fun hun ↦ ?_⟩ <;> rcases hadj with hopen | (h | h)
  · exfalso; exact (unused_endpoints_of_mem_openEdgeSet hC hn hQ hopen).1.symm.trans hu |>
      (by decide : VertexStatus.unused ≠ VertexStatus.used)
  · exact h
  · exact ((cyclicSeq_apply_eq_unused_iff.mp hr_un) ⟨_, h⟩).elim
  · exact hopen
  · exact ((cyclicSeq_apply_eq_unused_iff.mp hun) ⟨_, h⟩).elim
  · exact ((cyclicSeq_apply_eq_unused_iff.mp hr_un) ⟨_, h⟩).elim

private lemma step_next_of_mem_openEdgeSet {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    {r : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C r) :
    (cyclicSeq C Q (finRotate n (finRotate n r)) = .used →
      Q (finRotate m j) = C (finRotate n (finRotate n r))) ∧
    (cyclicSeq C Q (finRotate n (finRotate n r)) = .unused →
      Q (finRotate m j) ∈ openEdgeSet C (finRotate n r)) := by
  have hadj := (hQ.isInscribedIn.adjacent_edges_of_unique_mem_openEdgeSet hC hn
    (hQ.vertexSet_subset_boundary hC hn) hj
    (fun j' hj' ↦ hQ.unique_on_side_of_mem_openEdgeSet hC hn hj hj')).2
  have hr_un := (unused_endpoints_of_mem_openEdgeSet hC hn hQ hj).2
  rw [edgeSet_eq_openEdgeSet_union] at hadj
  refine ⟨fun hu ↦ ?_, fun hun ↦ ?_⟩ <;> rcases hadj with hopen | (h | h)
  · exfalso; exact (unused_endpoints_of_mem_openEdgeSet hC hn hQ hopen).2.symm.trans hu |>
      (by decide : VertexStatus.unused ≠ VertexStatus.used)
  · exact ((cyclicSeq_apply_eq_unused_iff.mp hr_un) ⟨_, h⟩).elim
  · exact h
  · exact hopen
  · exact ((cyclicSeq_apply_eq_unused_iff.mp hr_un) ⟨_, h⟩).elim
  · exact ((cyclicSeq_apply_eq_unused_iff.mp hun) ⟨_, h⟩).elim

private lemma chain_walk_from_openEdge {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    {r : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C r)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hused_a : cyclicSeq C Q ((finRotate n).symm^[a] r) = .used)
    (hused_b : cyclicSeq C Q ((finRotate n)^[b] r) = .used)
    (hun_a : ∀ d : ℕ, d < a → cyclicSeq C Q ((finRotate n).symm^[d] r) = .unused)
    (hun_b : ∀ d : ℕ, 1 ≤ d → d < b → cyclicSeq C Q ((finRotate n)^[d] r) = .unused) :
    let i₀ := (finRotate n).symm^[a] r
    let j₀ := (finRotate m).symm^[a] j
    Q j₀ = C i₀ ∧
    Q ((finRotate m)^[a + b - 1] j₀) = C ((finRotate n)^[b] r) ∧
    ∀ t : ℕ, t < a + b - 2 →
      Q ((finRotate m)^[t + 1] j₀) ∈ openEdgeSet C ((finRotate n)^[t] (finRotate n i₀)) := by
  intro i₀ j₀
  have hback : ∀ d : ℕ, d < a →
      Q ((finRotate m).symm^[d] j) ∈ openEdgeSet C ((finRotate n).symm^[d] r) := fun d hd ↦ by
    induction d with
    | zero => exact hj
    | succ d ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (step_prev_of_mem_openEdgeSet hC hn hQ (ih (by omega))).2 ?_
      rw [← Function.iterate_succ_apply' (finRotate n).symm]; exact hun_a (d + 1) hd
  have hfwd : ∀ d : ℕ, d < b - 1 →
      Q ((finRotate m)^[d] j) ∈ openEdgeSet C ((finRotate n)^[d] r) := fun d hd ↦ by
    induction d with
    | zero => exact hj
    | succ d ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (step_next_of_mem_openEdgeSet hC hn hQ (ih (by omega))).2 ?_
      rw [← Function.iterate_succ_apply' (finRotate n),
        ← Function.iterate_succ_apply' (finRotate n)]
      exact hun_b (d + 2) (by omega) (by omega)
  have hsh : ∀ {k : ℕ} (x : Fin k) (c : ℕ), (finRotate k)^[a + c] ((finRotate k).symm^[a] x) =
      (finRotate k)^[c] x := fun {k} x c ↦ by
    rw [add_comm, Function.iterate_add_apply, iterate_finRotate_symm_cancel]
  have hshb : ∀ {k : ℕ} (x : Fin k) (d : ℕ), d ≤ a →
      (finRotate k)^[a - d] ((finRotate k).symm^[a] x) = (finRotate k).symm^[d] x :=
    fun {k} x d hd ↦ by
    have h := iterate_finRotate_symm_cancel (n := k) (a - d) ((finRotate k).symm^[d] x)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hd] at h
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · have ha1 : a = (a - 1) + 1 := by omega
    dsimp only [j₀, i₀]; rw [ha1, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (step_prev_of_mem_openEdgeSet hC hn hQ (hback (a - 1) (by omega))).1 ?_
    rwa [← Function.iterate_succ_apply' (finRotate n).symm, show (a - 1).succ = a by omega]
  · rw [show a + b - 1 = a + (b - 1) by omega, hsh j (b - 1),
      show b - 1 = (b - 2) + 1 by omega, Function.iterate_succ_apply',
      show b = (b - 2) + 2 by omega, Function.iterate_succ_apply' (finRotate n),
      Function.iterate_succ_apply' (finRotate n)]
    refine (step_next_of_mem_openEdgeSet hC hn hQ (hfwd (b - 2) (by omega))).1 ?_
    rwa [← Function.iterate_succ_apply' (finRotate n), ← Function.iterate_succ_apply' (finRotate n),
      show (b - 2).succ.succ = b by omega]
  · rw [← Function.iterate_succ_apply (finRotate n) t i₀]
    change Q ((finRotate m)^[t + 1] j₀) ∈ openEdgeSet C ((finRotate n)^[t + 1] i₀)
    by_cases hta : t + 1 ≤ a
    · rw [show t + 1 = a - (a - (t + 1)) by omega, hshb j _ (by omega), hshb r _ (by omega)]
      exact hback (a - (t + 1)) (by omega)
    · rw [show t + 1 = a + (t + 1 - a) by omega, hsh j _, hsh r _]
      exact hfwd (t + 1 - a) (by omega)

/-- **Theorem 3(i) for `s ≠ allUnusedSeq`** (``): if two minimum-perimeter
inscribed polygons `Q₁, Q₂` share the same cyclic sequence `s ≠ allUnusedSeq n`, then they have the
same vertex set (and hence the same convex hull). -/
theorem vertexSet_eq_of_cyclicSeq_eq_of_ne_allUnused {n m₁ m₂ : ℕ} {C : Polygon E n}
    {Q₁ : Polygon E m₁} {Q₂ : Polygon E m₂} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ₁ : IsMinPerimeterInscribed o C Q₁) (hQ₂ : IsMinPerimeterInscribed o C Q₂)
    (hseq : cyclicSeq C Q₁ = cyclicSeq C Q₂) (hne : cyclicSeq C Q₁ ≠ allUnusedSeq n) :
    Q₁.vertexSet = Q₂.vertexSet := by
  have : NeZero n := ⟨by omega⟩
  have hsub : ∀ {k₁ k₂ : ℕ} {P₁ : Polygon E k₁} {P₂ : Polygon E k₂},
      IsMinPerimeterInscribed o C P₁ → IsMinPerimeterInscribed o C P₂ →
      cyclicSeq C P₁ = cyclicSeq C P₂ → cyclicSeq C P₁ ≠ allUnusedSeq n →
      P₁.vertexSet ⊆ P₂.vertexSet := by
    intro k₁ k₂ P₁ P₂ hP₁ hP₂ hsq hne'
    rintro _ ⟨j₁, rfl⟩
    by_cases hv : P₁ j₁ ∈ C.vertexSet
    · obtain ⟨i, hi⟩ := hv; rw [← hi]
      exact cyclicSeq_apply_eq_used_iff.mp (hsq ▸ cyclicSeq_apply_eq_used_iff.mpr ⟨j₁, hi.symm⟩)
    · obtain ⟨r, hr⟩ := mem_iUnion.mp
        (hP₁.vertexSet_subset_boundary hC hn (P₁.apply_mem_vertexSet j₁))
      rw [edgeSet_eq_openEdgeSet_union] at hr
      have hr_open : P₁ j₁ ∈ openEdgeSet C r := by
        rcases hr with h | (h | h)
        exacts [h, (hv ⟨r, h.symm⟩).elim, (hv ⟨finRotate n r, h.symm⟩).elim]
      have ⟨hrun0, hrun1⟩ := unused_endpoints_of_mem_openEdgeSet hC hn hP₁ hr_open
      obtain ⟨j₂, hj₂, -⟩ := exists_unique_openEdgeSet_of_unused_pair hC hn hP₂
        (hsq ▸ hrun0) (hsq ▸ hrun1)
      have hex_used : ∃ u : Fin n, cyclicSeq C P₁ u = .used := by
        by_contra hall; push Not at hall
        exact hne' (funext fun u ↦ VertexStatus.ne_used_iff.mp (hall u))
      obtain ⟨u, hu⟩ := hex_used
      have hex_a : ∃ d : ℕ, cyclicSeq C P₁ ((finRotate n).symm^[d] r) = .used := by
        obtain ⟨d, hd⟩ := iterate_finRotate_exists u r
        exact ⟨d, by rw [← hd, iterate_finRotate_symm_left]; exact hu⟩
      classical
      let a := Nat.find hex_a
      have ha_used : cyclicSeq C P₁ ((finRotate n).symm^[a] r) = .used := Nat.find_spec hex_a
      have ha_min : ∀ d < a, cyclicSeq C P₁ ((finRotate n).symm^[d] r) = .unused := fun d hd ↦
        VertexStatus.ne_used_iff.mp (Nat.find_min hex_a hd)
      have ha_pos : 1 ≤ a := by
        by_contra h0; rw [show a = 0 by omega] at ha_used; simp [hrun0] at ha_used
      have hex_b : ∃ d : ℕ, 1 ≤ d ∧ cyclicSeq C P₁ ((finRotate n)^[d] r) = .used := by
        obtain ⟨d, hd⟩ := iterate_finRotate_exists r u
        exact ⟨d + n, by omega, by
          rw [Function.iterate_add_apply, iterate_finRotate_n, hd]; exact hu⟩
      let b := Nat.find hex_b
      have hb_pos : 1 ≤ b := (Nat.find_spec hex_b).1
      have hb_used : cyclicSeq C P₁ ((finRotate n)^[b] r) = .used := (Nat.find_spec hex_b).2
      have hb_min : ∀ d, 1 ≤ d → d < b → cyclicSeq C P₁ ((finRotate n)^[d] r) = .unused :=
        fun d hd1 hdb ↦ VertexStatus.ne_used_iff.mp fun hu' ↦ Nat.find_min hex_b hdb ⟨hd1, hu'⟩
      have hb2 : 2 ≤ b := by
        by_contra hlt
        rw [show b = 1 by omega, Function.iterate_one, hrun1] at hb_used; cases hb_used
      have hw₁ := chain_walk_from_openEdge hC hn hP₁ hr_open ha_pos hb2 ha_used hb_used
        ha_min hb_min
      have hw₂ := chain_walk_from_openEdge hC hn hP₂ hj₂ ha_pos hb2 (hsq ▸ ha_used) (hsq ▸ hb_used)
        (fun d hd ↦ hsq ▸ ha_min d hd) (fun d hd1 hdb ↦ hsq ▸ hb_min d hd1 hdb)
      set i₀ := (finRotate n).symm^[a] r
      let q₁ : ℕ → E := fun t ↦ P₁ ((finRotate k₁)^[t] ((finRotate k₁).symm^[a] j₁))
      let q₂ : ℕ → E := fun t ↦ P₂ ((finRotate k₂)^[t] ((finRotate k₂).symm^[a] j₂))
      have hrefl : ∀ {k : ℕ} {P : Polygon E k} (hP : IsMinPerimeterInscribed o C P) (j₀ : Fin k)
          (hw : ∀ t < a + b - 2,
            P ((finRotate k)^[t + 1] j₀) ∈ openEdgeSet C ((finRotate n)^[t] (finRotate n i₀)))
          (t : ℕ) (ht : t < a + b - 2),
          P ((finRotate k)^[t + 1] j₀) ∈ openSegment ℝ (P ((finRotate k)^[t] j₀))
            (edgeReflection C ((finRotate n)^[t] (finRotate n i₀))
              (P ((finRotate k)^[t + 2] j₀))) := fun hP j₀ hw t ht ↦ by
        have hopt := hP.mem_openSegment_edgeReflection_at_openEdgeSet hC hn (hw t ht)
        rw [Function.iterate_succ_apply' (finRotate _) t, (finRotate _).symm_apply_apply] at hopt
        simpa only [Function.iterate_succ_apply' (finRotate _)] using hopt
      have huniq := unfoldReflect_chain_unique C (finRotate n i₀) (a + b - 2) q₁ q₂
        (hw₁.1.trans hw₂.1.symm)
        (by dsimp only [q₁, q₂]; rw [show a + b - 2 + 1 = a + b - 1 by omega]
            exact hw₁.2.1.trans hw₂.2.1.symm)
        (fun t ht ↦ openEdgeSet_subset_edgeLine C _ (hw₁.2.2 t ht))
        (fun t ht ↦ openEdgeSet_subset_edgeLine C _ (hw₂.2.2 t ht))
        (fun t ht ↦ not_mem_edgeLine_of_areaForm_pos (areaForm_pos_other_vertex_of_mem_openEdgeSet
          hC hn hP₁ (hw₁.2.2 t ht) (by
            rw [Function.iterate_succ_apply' (finRotate k₁) (t + 1)]
            exact finRotate_ne_self_of_three hP₁.isInscribedIn.three_le _)))
        (hrefl hP₁ _ hw₁.2.2) (hrefl hP₂ _ hw₂.2.2) a (by omega)
      dsimp only [q₁, q₂] at huniq
      rw [iterate_finRotate_symm_cancel, iterate_finRotate_symm_cancel] at huniq
      exact huniq ▸ P₂.apply_mem_vertexSet j₂
  exact Subset.antisymm (hsub hQ₁ hQ₂ hseq hne) (hsub hQ₂ hQ₁ hseq.symm (hseq ▸ hne))

/-- Hull-uniqueness form of Theorem 3(i) for `s ≠ allUnusedSeq n`. -/
theorem exists_unique_hull_of_cyclicSeq_ne_allUnused {n m₁ m₂ : ℕ} {C : Polygon E n}
    {Q₁ : Polygon E m₁} {Q₂ : Polygon E m₂} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ₁ : IsMinPerimeterInscribed o C Q₁) (hQ₂ : IsMinPerimeterInscribed o C Q₂)
    (hseq : cyclicSeq C Q₁ = cyclicSeq C Q₂) (hne : cyclicSeq C Q₁ ≠ allUnusedSeq n) :
    Q₁.hull ℝ = Q₂.hull ℝ := by
  rw [hull_def, hull_def, vertexSet_eq_of_cyclicSeq_eq_of_ne_allUnused hC hn hQ₁ hQ₂ hseq hne]

/-- Any `n`-gon `Q` with `Q k ∈ openEdgeSet C k` for every `k : Fin n` (where `C` is strictly
positively convex) is strictly positively convex, inscribed in `C`, with
`cyclicSeq C Q = allUnusedSeq n`. -/
theorem isStrictlyPosConvex_of_mem_openEdgeSet {n : ℕ} {C Q : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hQ : ∀ k : Fin n, Q k ∈ openEdgeSet C k) :
    Q.IsStrictlyPosConvex o ∧ IsInscribedIn o Q C ∧ cyclicSeq C Q = allUnusedSeq n := by
  have hconv : Q.IsStrictlyPosConvex o := by
    refine ⟨hC.three_le, fun i k hki hkr ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, edgeVec_def]
    obtain ⟨s, ⟨hs0, hs1⟩, hqi⟩ := (mem_openEdgeSet_iff_mem_edgePath C i).mp (hQ i)
    obtain ⟨t, ⟨ht0, ht1⟩, hqi1⟩ :=
      (mem_openEdgeSet_iff_mem_edgePath C (finRotate n i)).mp (hQ (finRotate n i))
    obtain ⟨r, ⟨hr0, hr1⟩, hqk⟩ := (mem_openEdgeSet_iff_mem_edgePath C k).mp (hQ k)
    set p := C (finRotate n i); set a := C i - p; set b := C (finRotate n (finRotate n i)) - p
    have hq_i : Q i - p = (1 - s) • a := by
      rw [← hqi]; change AffineMap.lineMap (C i) p s - p = _
      rw [AffineMap.lineMap_apply_module]; module
    have hq_i1 : Q (finRotate n i) - p = t • b := by
      rw [← hqi1]; change AffineMap.lineMap p _ t - p = _
      rw [AffineMap.lineMap_apply_module]; module
    have hba_pos : 0 < o.areaForm b a := by
      have h := hC.areaForm_edgeVec_pos i
      rw [edgeVec_def, edgeVec_def, vsub_eq_sub, vsub_eq_sub] at h
      have hneg : p - C i = -a := by dsimp only [a, p]; abel
      rw [hneg, map_neg, LinearMap.neg_apply, o.areaForm_swap a b, neg_neg] at h; exact h
    have hv_pos : ∀ j : Fin n, j ≠ finRotate n i →
        0 < o.areaForm (Q (finRotate n i) - Q i) (C j - Q i) := fun j hj ↦ by
      have h1 : 0 ≤ o.areaForm b (C j - p) := by
        simpa [edgeVec_def, vsub_eq_sub, b, p] using mem_closedEdgeHalfPlane_iff.mp
          (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane (finRotate n i) j)
      have h2 : 0 ≤ o.areaForm (C j - p) a := by
        have h := mem_closedEdgeHalfPlane_iff.mp
          (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i j)
        rw [edgeVec_def, vsub_eq_sub, vsub_eq_sub,
          show C j - C i = (C j - p) - a by dsimp only [a, p]; abel,
          show p - C i = -a by dsimp only [a, p]; abel, map_neg, LinearMap.neg_apply, map_sub,
          o.areaForm_apply_self, sub_zero, o.areaForm_swap a (C j - p), neg_neg] at h; exact h
      have h3 : 0 ≤ o.areaForm (b - a) (C j - C i) := by
        have : NeZero n := ⟨by have := hC.three_le; omega⟩
        let C' := Polygon.rotate^[i.val] C
        have hC' : C'.IsStrictlyPosConvex o := by
          have : ∀ k : ℕ, (Polygon.rotate^[k] C).IsStrictlyPosConvex o := fun k ↦ by
            induction k with
            | zero => exact hC
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              exact (isStrictlyPosConvex_rotate_iff o _).mpr ih
          exact this i.val
        let d : Fin n := ⟨(j.val + (n - i.val)) % n, Nat.mod_lt _ (NeZero.pos n)⟩
        have hCi : C' 0 = C i := by
          rw [iterate_rotate_apply, iterate_finRotate_zero_eq]
        have hCi2 : C' ⟨2, by have := hC.three_le; omega⟩ = C (finRotate n (finRotate n i)) := by
          rw [iterate_rotate_apply]; congr 1
          exact Fin.ext (by
            rw [val_iterate_finRotate, finRotate_val_eq, finRotate_val_eq, Nat.mod_add_mod,
              Fin.val_mk, show 2 + i.val = i.val + 1 + 1 by omega])
        have hCj : C' d = C j := by
          rw [iterate_rotate_apply]; congr 1; exact Fin.ext (by
            rw [val_iterate_finRotate]; dsimp only [d]; rw [Nat.mod_add_mod]
            rw [show j.val + (n - i.val) + i.val = j.val + n by have := i.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
        have hd1 : d.val ≠ 1 := fun h1' ↦ hj (by
          have : C j = C (finRotate n i) := by
            rw [← hCj, show d = finRotate n 0 from Fin.ext (by
              rw [h1', finRotate_val_eq, Fin.val_zero, zero_add,
                Nat.mod_eq_of_lt (by have := hC.three_le; omega)]),
              iterate_rotate_apply, ← Function.iterate_succ_apply (finRotate n),
              Function.iterate_succ_apply', iterate_finRotate_zero_eq]
          exact hC.injective this)
        have hba_eq : b - a = C' ⟨2, by have := hC.three_le; omega⟩ - C' 0 := by
          rw [hCi, hCi2]; dsimp only [a, b, p]; abel
        rw [hba_eq, ← hCi, ← hCj]
        by_cases hd0 : d.val = 0
        · rw [show d = 0 from Fin.ext hd0, sub_self, map_zero]
        · have hd2 : 2 ≤ d.val := by omega
          have hbp := IsStrictlyPosConvex.areaForm_boundaryParam_sub_nonneg hC'
            (a := 0) (v := 2) (u := d.val) (by norm_num) (by exact_mod_cast hd2)
            (by rw [zero_add]; exact_mod_cast d.isLt.le)
          have hp0 : C'.boundaryParam 0 = C' 0 := by simpa using C'.boundaryParam_natCast 0
          have hp2 : C'.boundaryParam 2 = C' ⟨2, by have := hC.three_le; omega⟩ := by
            simpa using C'.boundaryParam_natCast ⟨2, by have := hC.three_le; omega⟩
          have hpd : C'.boundaryParam d.val = C' d := C'.boundaryParam_natCast d
          rwa [hp0, hp2, hpd, vsub_eq_sub, vsub_eq_sub] at hbp
      have hdecomp : o.areaForm (Q (finRotate n i) - Q i) (C j - Q i) =
          t * (1 - s) * o.areaForm (b - a) (C j - C i) +
            t * s * o.areaForm b (C j - p) +
            (1 - s) * (1 - t) * o.areaForm (C j - p) a := by
        set v := C j - p
        rw [show Q (finRotate n i) - Q i = t • b - (1 - s) • a by rw [← hq_i, ← hq_i1]; abel,
          show C j - Q i = v - (1 - s) • a by rw [← hq_i]; dsimp only [v]; abel,
          show C j - C i = v - a by dsimp only [v, a, p]; abel]
        have hL : o.areaForm (t • b - (1 - s) • a) (v - (1 - s) • a) =
            t * o.areaForm b v + (1 - s) * o.areaForm v a - t * (1 - s) * o.areaForm b a := by
          simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
            o.areaForm_apply_self, smul_eq_mul]
          rw [o.areaForm_swap a v]; ring
        have hR : o.areaForm (b - a) (v - a) =
            o.areaForm b v + o.areaForm v a - o.areaForm b a := by
          simp only [map_sub, LinearMap.sub_apply, o.areaForm_apply_self]
          rw [o.areaForm_swap a v]; ring
        rw [hL, hR]; ring
      rw [hdecomp]
      have hs1' : 0 < 1 - s := sub_pos.mpr hs1
      have ht1' : 0 < 1 - t := sub_pos.mpr ht1
      by_cases hji : j = i
      · have h1pos : 0 < o.areaForm b (C j - p) := by
          subst hji; simpa [a, p] using hba_pos
        nlinarith [mul_nonneg (mul_pos ht0 hs1').le h3,
          mul_pos (mul_pos ht0 hs0) h1pos, mul_nonneg (mul_pos hs1' ht1').le h2]
      · have h2pos : 0 < o.areaForm (C j - p) a := by
          have h := mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane i j hji hj)
          rw [edgeVec_def, vsub_eq_sub, vsub_eq_sub,
            show C j - C i = (C j - p) - a by dsimp only [a, p]; abel,
            show p - C i = -a by dsimp only [a, p]; abel, map_neg, LinearMap.neg_apply, map_sub,
            o.areaForm_apply_self, sub_zero, o.areaForm_swap a (C j - p), neg_neg] at h; exact h
        nlinarith [mul_nonneg (mul_pos ht0 hs1').le h3,
          mul_nonneg (mul_pos ht0 hs0).le h1, mul_pos (mul_pos hs1' ht1') h2pos]
    have hqk_sub : Q k - Q i = (1 - r) • (C k - Q i) + r • (C (finRotate n k) - Q i) := by
      rw [← hqk]; change AffineMap.lineMap _ _ r - Q i = _
      rw [AffineMap.lineMap_apply_module]; module
    rw [vsub_eq_sub, vsub_eq_sub, hqk_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hv_pos k hkr, hv_pos (finRotate n k) (fun h ↦ hki ((finRotate n).injective h)),
      sub_pos.mpr hr1]
  refine ⟨hconv, ⟨hconv, ?_, fun k ↦ ⟨k, openEdgeSet_subset_edgeSet C k (hQ k)⟩⟩, ?_⟩
  · rw [hull_def]; refine convexHull_min ?_ (C.convex_hull ℝ)
    rintro _ ⟨k, rfl⟩; exact C.edgeSet_subset_hull ℝ k (openEdgeSet_subset_edgeSet C k (hQ k))
  · ext i; exact cyclicSeq_apply_eq_unused_iff.mpr fun ⟨k, hk⟩ ↦
      IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC (hQ k)
        (hk.symm ▸ C.apply_mem_vertexSet i)

/-- Any minimum-perimeter `n`-gon `Q` with `cyclicSeq C Q = allUnusedSeq n` admits a cyclic
rotation whose `k`-th vertex lies in `openEdgeSet C k` for every `k : Fin n`. -/
theorem exists_rotate_mem_openEdgeSet_of_cyclicSeq_eq_allUnused {n : ℕ} {C Q : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    (hs : cyclicSeq C Q = allUnusedSeq n) :
    ∃ r : ℕ, ∀ k : Fin n, (Polygon.rotate^[r] Q) k ∈ openEdgeSet C k := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j₀, hj₀, -⟩ := exists_unique_openEdgeSet_of_unused_pair hC hn hQ
    (by simp [hs]) (by simp [hs])
  refine ⟨j₀.val, fun k ↦ ?_⟩
  rw [iterate_rotate_apply, ← iterate_finRotate_zero_eq k, ← Function.iterate_add_apply,
    add_comm j₀.val k.val, Function.iterate_add_apply, iterate_finRotate_zero_eq]
  have hstep : ∀ t : ℕ,
      Q ((finRotate n)^[t] j₀) ∈ openEdgeSet C ((finRotate n)^[t] (0 : Fin n)) := by
    intro t; induction t with
    | zero => exact hj₀
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (step_next_of_mem_openEdgeSet hC hn hQ ih).2 (by simp [hs])
  simpa only [iterate_finRotate_zero_eq] using hstep k.val

end VertexCountAndChain

end Papers.arxiv_2101_03061
