module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.ReflectionSymmetry
public import Papers.arxiv_2108_06620.CyclicSymmetry
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Methods Beyond Symmetry: Figures 2, 9, 10, and 11

This module formalizes Figure 2 (``, lines 108--197) and Section 4
(``, lines 1809--2262) of Schulze, Millar, Mazurek, and Baker
(`arXiv:2108.06620v1`):

* **Figure 2 (``)**: certified planar frameworks for Figure 2(a) ($v = 7, e = 11,
  k = 0, e_\sigma = 1$, isostatic), Figure 2(b) ($v = 8, e = 12, k = 1, e_\sigma = 4$,
  symmetry-detectable self-stress and mechanisms), and Figure 2(c) ($v = 6, e = 9, k = 0, v_c = 0,
  e_2 = 1$, half-turn $\mathcal{C}_2$ symmetry).
* **Pure conditions and Figure 9 (``)**: graph isomorphism `fig2aGraphIsoFig9`,
  general pure-condition sufficiency theorem (`fig9_exists_nonzero_selfStress_of_pureCondition`),
  and a rational planar $\mathcal{C}_s$-equivariant Figure-9 witness carrying an explicit nonzero
  $A'$-symmetric self-stress and $A'$-symmetric mechanism despite $k = 0, e_\sigma = 1$.
* **Mirror duplication and face subdivision**: Section 4's mirror duplication (Figure 10) and
  freedom-preserving face subdivision (Figure 11) are formalized in
  `Papers.arxiv_2108_06620.MirrorDuplication` and `Papers.arxiv_2108_06620.FaceSubdivision`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry

/-! ### Private concrete framework and planar algebra helpers -/

section BeyondSymmetryHelpers

private noncomputable def cross2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private theorem cross2_decomp (u₁ u₂ v : Plane) :
    cross2 u₁ u₂ • v = cross2 v u₂ • u₁ + cross2 u₁ v • u₂ := by
  ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
    (simp [cross2]; ring)

private theorem cross2_eq_zero_of_cross2_eq_zero {u v w : Plane} (hu : u ≠ 0)
    (h1 : cross2 u v = 0) (h2 : cross2 u w = 0) : cross2 v w = 0 := by
  simp only [cross2] at h1 h2 ⊢
  by_cases h0 : u 0 = 0
  · have h1' : u 1 ≠ 0 := fun h ↦ hu (by
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> assumption)
    rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h1 h2
    rw [h1.resolve_left h1', h2.resolve_left h1']; ring
  · have h : u 0 * (v 0 * w 1 - v 1 * w 0) =
        v 0 * (u 0 * w 1 - u 1 * w 0) - w 0 * (u 0 * v 1 - u 1 * v 0) := by ring
    rw [h2, h1] at h; simp only [mul_zero, sub_self, mul_eq_zero] at h
    exact h.resolve_left h0

private theorem affineSpan_eq_top_of_cross2_ne_zero {ι : Type*} (p : ι → Plane) (i₀ i₁ i₂ : ι)
    (hdet : cross2 (p i₁ - p i₀) (p i₂ - p i₀) ≠ 0) : affineSpan ℝ (Set.range p) = ⊤ := by
  rw [eq_top_iff]; intro w _
  set D := cross2 (p i₁ - p i₀) (p i₂ - p i₀)
  let α := cross2 (w - p i₀) (p i₂ - p i₀) / D; let β := cross2 (p i₁ - p i₀) (w - p i₀) / D
  let idx : Fin 3 → ι := ![i₀, i₁, i₂]; let wts : Fin 3 → ℝ := ![1 - α - β, α, β]
  have hw_sum : ∑ k : Fin 3, wts k = 1 := by simp [wts, Fin.sum_univ_three]; ring
  have hlin : w - p i₀ = α • (p i₁ - p i₀) + β • (p i₂ - p i₀) := by
    have hd := cross2_decomp (p i₁ - p i₀) (p i₂ - p i₀) (w - p i₀)
    calc w - p i₀ = D⁻¹ • (D • (w - p i₀)) := by rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
      _ = D⁻¹ • (cross2 (w - p i₀) (p i₂ - p i₀) • (p i₁ - p i₀) +
          cross2 (p i₁ - p i₀) (w - p i₀) • (p i₂ - p i₀)) := by dsimp [D]; rw [hd]
      _ = α • (p i₁ - p i₀) + β • (p i₂ - p i₀) := by
          simp only [α, β, div_eq_inv_mul, smul_add, smul_smul, mul_comm D⁻¹]
  have hw_eq : Finset.univ.affineCombination ℝ (p ∘ idx) wts = w := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum (p i₀)]
    simp [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, idx, wts, vadd_eq_add,
      vsub_eq_sub, ← hlin]
  rw [← hw_eq]; exact affineSpan_mono ℝ (Set.range_comp_subset_range idx p)
    (affineCombination_mem_affineSpan hw_sum (p ∘ idx))

private def ratScaled (d : ℕ) (xy : ℤ × ℤ) : ℚ × ℚ := ((xy.1 : ℚ) / d, (xy.2 : ℚ) / d)

private def adjOfEdges {n : ℕ} (edges : List (Fin n × Fin n)) (i j : Fin n) : Bool :=
  edges.any fun e ↦ (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)

private theorem adjOfEdges_symm {n : ℕ} (edges : List (Fin n × Fin n)) (i j : Fin n) :
    adjOfEdges edges i j = adjOfEdges edges j i := by
  simp only [adjOfEdges]; congr 1; ext e; exact Bool.or_comm _ _

private theorem adjOfEdges_diag {n : ℕ} {edges : List (Fin n × Fin n)}
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true) (i : Fin n) :
    adjOfEdges edges i i = false := by
  rw [Bool.eq_false_iff]; intro h
  simp only [adjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only [List.all_eq_true, decide_eq_true_eq] at hord
  rcases h with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact (hord e he).ne (h1.trans h2.symm)

private def upperEdges {n : ℕ} (edges : List (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ decide (p.1 < p.2) && adjOfEdges edges p.1 p.2

private theorem mem_edgeSet_of_adjOfEdges {n : ℕ} {edges : List (Fin n × Fin n)}
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true) {u v : Fin n}
    (h : adjOfEdges edges u v = true) :
    s(u, v) ∈ (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord)).edgeSet :=
  (graphOfBoolAdj_adj _ _ _ _ _).mpr h

private theorem card_and_fixed_of_edges {n : ℕ} (edges : List (Fin n × Fin n))
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true)
    {Γ : Type*} [Group Γ] [MulAction Γ (Fin n)]
    (hG : IsGraphSymmetry Γ (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord))) (g : Γ) :
    Nat.card (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord)).edgeSet = (upperEdges edges).card ∧
    freedomNumber (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord)) = 2 * (n : ℤ) - ((upperEdges edges).card : ℤ) - 3 ∧
    fixedEdgeCount hG g = ((upperEdges edges).filter fun p ↦
      (decide (g • p.1 = p.1) && decide (g • p.2 = p.2)) ||
      (decide (g • p.1 = p.2) && decide (g • p.2 = p.1))).card := by
  let G := graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges) (adjOfEdges_diag hord)
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  let toEdge : upperEdges edges → G.edgeSet := fun p ↦ ⟨s(p.1.1, p.1.2), by
    have hp := (Finset.mem_filter.mp p.2).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact G.mem_edgeSet.mpr ((graphOfBoolAdj_adj _ _ _ _ _).mpr hp.2)⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨fun ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      rcases Sym2.eq_iff.mp (congr_arg Subtype.val heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (lt_asymm h1.1 h2.1)
    · induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp he
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [hlt, (graphOfBoolAdj_adj _ _ _ _ _).mp hadj]⟩⟩, rfl⟩
      · exact ⟨⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [hgt, (graphOfBoolAdj_adj _ _ _ _ _).mp hadj.symm]⟩⟩, Subtype.ext Sym2.eq_swap⟩
  have hcard : Nat.card G.edgeSet = (upperEdges edges).card := by
    rw [Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨hcard, by rw [freedomNumber_def, hcard, Nat.card_eq_fintype_card, Fintype.card_fin], ?_⟩
  rw [fixedEdgeCount_eq_card_filter, eq_comm]
  refine Finset.card_bij (fun p hp ↦ toEdge ⟨p, (Finset.mem_filter.mp hp).1⟩)
    (fun ⟨i, j⟩ hp ↦ ?_) (fun _ _ _ _ heq ↦ congr_arg Subtype.val (hbij.1 heq)) (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    change smulEdge hG g ⟨s(i, j), _⟩ = ⟨s(i, j), _⟩
    rw [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff]
    simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hp.2
  · obtain ⟨⟨⟨i, j⟩, hp_mem⟩, rfl⟩ := hbij.2 e
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨hp_mem, ?_⟩, rfl⟩
    have hfix := (Finset.mem_filter.mp he).2
    change smulEdge hG g ⟨s(i, j), _⟩ = ⟨s(i, j), _⟩ at hfix
    rw [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff] at hfix
    simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hfix

private theorem freedomNumber_of_edges {n : ℕ} (edges : List (Fin n × Fin n))
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true) :
    freedomNumber (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord)) = 2 * (n : ℤ) - ((upperEdges edges).card : ℤ) - 3 := by
  let _ : MulAction (DihedralGroup 1) (Fin n) :=
    { smul := fun _ i ↦ i, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  exact (card_and_fixed_of_edges edges hord (isGraphSymmetry_iff.mpr fun _ _ _ h ↦ h) csId).2.1

private def crossZ (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
private def dotZ (a b c d : ℤ × ℤ) : ℤ := (a.1 - b.1) * (c.1 - d.1) + (a.2 - b.2) * (c.2 - d.2)

private def sepZ (a b c d : ℤ × ℤ) : Bool :=
  let s1 := crossZ a b c; let s2 := crossZ a b d
  decide ((0 ≤ s1 ∧ 0 ≤ s2 ∧ (0 < s1 ∨ 0 < s2)) ∨ (s1 ≤ 0 ∧ s2 ≤ 0 ∧ (s1 < 0 ∨ s2 < 0)))

private def disjSegZ (a b c d : ℤ × ℤ) : Bool :=
  sepZ a b c d || sepZ c d a b || decide (crossZ a b c = 0 ∧ crossZ a b d = 0 ∧
    ((dotZ c a b a ≤ 0 ∧ dotZ d a b a ≤ 0) ∨ (0 ≤ dotZ c b b a ∧ 0 ≤ dotZ d b b a)))

private def checkEdgesInt {n : ℕ} (edges : List (Fin n × Fin n)) (z : Fin n → ℤ × ℤ)
    (i₀ i₁ i₂ : Fin n) : Bool :=
  edges.all (fun e ↦ decide (e.1 < e.2)) &&
  ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦ (i == j) || decide (z i ≠ z j)) &&
  decide (crossZ (z i₀) (z i₁) (z i₂) ≠ 0) &&
  (edges.all fun e ↦ (List.finRange n).all fun k ↦
    decide (crossZ (z e.1) (z e.2) (z k) ≠ 0 ∨ 0 ≤ dotZ (z k) (z e.1) (z k) (z e.2))) &&
  (edges.all fun e₁ ↦ edges.all fun e₂ ↦
    (e₁ == e₂) || disjSegZ (z e₁.1) (z e₁.2) (z e₂.1) (z e₂.2))

private noncomputable def intPt (a : ℤ × ℤ) : Plane := ratPoint (a.1, a.2)

private theorem mem_openSeg_intPt {a b : ℤ × ℤ} {x : Plane}
    (hx : x ∈ openSegment ℝ (intPt a) (intPt b)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x 0 = (1 - t) * a.1 + t * b.1 ∧ x 1 = (1 - t) * a.2 + t * b.2 := by
  rw [openSegment_eq_image_lineMap, Set.mem_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  exact ⟨t, ht0, ht1, by simp [intPt, AffineMap.lineMap_apply_module],
    by simp [intPt, AffineMap.lineMap_apply_module]⟩

private theorem sq_sum_pos_neZ {a b : ℤ × ℤ} (hab : a ≠ b) :
    0 < ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 := by
  by_contra hle
  have h1 : (b.1 : ℝ) - a.1 = 0 := by
    nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
  have h2 : (b.2 : ℝ) - a.2 = 0 := by
    nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
  exact hab (Prod.ext (Int.cast_injective (sub_eq_zero.mp h1)).symm
    (Int.cast_injective (sub_eq_zero.mp h2)).symm)

private theorem not_sepZ_inter {a b c d : ℤ × ℤ} {x : Plane}
    (hab : x ∈ openSegment ℝ (intPt a) (intPt b))
    (hcd : x ∈ openSegment ℝ (intPt c) (intPt d)) : sepZ a b c d = false := by
  by_contra htr; have hs := Bool.eq_true_of_not_eq_false htr
  obtain ⟨_, _, _, htx0, htx1⟩ := mem_openSeg_intPt hab
  obtain ⟨s, _, _, hsx0, hsx1⟩ := mem_openSeg_intPt hcd
  have hzero : (1 - s) * (crossZ a b c : ℝ) + s * (crossZ a b d : ℝ) = 0 := by
    calc _ = ((b.1 : ℝ) - a.1) * (x 1 - a.2) - ((b.2 : ℝ) - a.2) * (x 0 - a.1) := by
          simp only [crossZ, Int.cast_sub, Int.cast_mul]; rw [hsx0, hsx1]; ring
      _ = 0 := by rw [htx0, htx1]; ring
  simp only [sepZ, decide_eq_true_eq] at hs
  have h1c : (crossZ a b c : ℝ) = crossZ a b c := rfl
  rcases hs with ⟨h1, h2, hp | hp⟩ | ⟨h1, h2, hn | hn⟩
  · nlinarith [show (0 : ℝ) ≤ crossZ a b c by exact_mod_cast h1,
      show (0 : ℝ) ≤ crossZ a b d by exact_mod_cast h2,
      show (0 : ℝ) < crossZ a b c by exact_mod_cast hp]
  · nlinarith [show (0 : ℝ) ≤ crossZ a b c by exact_mod_cast h1,
      show (0 : ℝ) ≤ crossZ a b d by exact_mod_cast h2,
      show (0 : ℝ) < crossZ a b d by exact_mod_cast hp]
  · nlinarith [show (crossZ a b c : ℝ) ≤ 0 by exact_mod_cast h1,
      show (crossZ a b d : ℝ) ≤ 0 by exact_mod_cast h2,
      show (crossZ a b c : ℝ) < 0 by exact_mod_cast hn]
  · nlinarith [show (crossZ a b c : ℝ) ≤ 0 by exact_mod_cast h1,
      show (crossZ a b d : ℝ) ≤ 0 by exact_mod_cast h2,
      show (crossZ a b d : ℝ) < 0 by exact_mod_cast hn]

private theorem isPlanar_of_checkEdgesInt {n : ℕ} (edges : List (Fin n × Fin n))
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true) {d : ℕ} (hd : 0 < d)
    (z : Fin n → ℤ × ℤ) {i₀ i₁ i₂ : Fin n} (hchk : checkEdgesInt edges z i₀ i₁ i₂ = true) :
    IsPlanarFramework (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord)) (fun i ↦ ratPoint (ratScaled d (z i))) := by
  simp only [checkEdgesInt, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, hinj_raw⟩, hcross⟩, hvtx⟩, hedge⟩
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  set p : Fin n → Plane := fun i ↦ ratPoint (ratScaled d (z i))
  set p₀ : Fin n → Plane := fun i ↦ intPt (z i)
  have hp_smul : ∀ i : Fin n, p i = (d : ℝ)⁻¹ • p₀ i := fun i ↦ by
    ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [p, p₀, intPt, ratScaled, div_eq_inv_mul]
  have hinjZ : ∀ i j : Fin n, i ≠ j → z i ≠ z j := fun i j hne ↦
    (hinj_raw i (List.mem_finRange i) j (List.mem_finRange j)).resolve_left hne
  have hinj : Function.Injective p := fun i j hij ↦ by
    by_contra hne
    have hq := ratPoint_injective (smul_right_injective Plane (inv_ne_zero hdR)
      (show (d : ℝ)⁻¹ • p₀ i = (d : ℝ)⁻¹ • p₀ j by simpa [← hp_smul] using hij))
    exact hinjZ i j hne (Prod.ext (Int.cast_injective (congr_arg Prod.fst hq))
      (Int.cast_injective (congr_arg Prod.snd hq)))
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := by
    refine affineSpan_eq_top_of_cross2_ne_zero p i₀ i₁ i₂ ?_
    have hdet : (crossZ (z i₀) (z i₁) (z i₂) : ℝ) ≠ 0 := by exact_mod_cast hcross
    have heq : cross2 (p i₁ - p i₀) (p i₂ - p i₀) =
        (d : ℝ)⁻¹ ^ 2 * (crossZ (z i₀) (z i₁) (z i₂) : ℝ) := by
      simp only [cross2, PiLp.sub_apply, p, ratScaled, ratPoint_apply_zero, ratPoint_apply_one,
        Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, crossZ, Int.cast_sub, Int.cast_mul]
      field_simp [hdR]
    rw [heq]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hdR)) hdet
  have hmem_seg : ∀ {i j : Fin n} {x : Plane},
      x ∈ openSegment ℝ (p i) (p j) → (d : ℝ) • x ∈ openSegment ℝ (p₀ i) (p₀ j) := by
    intro i j x hx; rw [hp_smul i, hp_smul j] at hx
    simp only [openSegment_eq_image_lineMap, Set.mem_image, AffineMap.lineMap_apply_module] at hx ⊢
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨t, ht, by rw [smul_add, smul_comm (d : ℝ) (1 - t), smul_comm (d : ℝ) t,
      smul_inv_smul₀ hdR, smul_inv_smul₀ hdR]⟩
  have edge_mem : ∀ {u v : Fin n}, (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord)).Adj u v →
      ∃ e ∈ edges, e.1 ≠ e.2 ∧ (s(u, v) : Sym2 (Fin n)) = s(e.1, e.2) ∧
        openSegment ℝ (p₀ u) (p₀ v) = openSegment ℝ (p₀ e.1) (p₀ e.2) := by
    intro u v huv; rw [graphOfBoolAdj_adj] at huv
    have hne : u ≠ v := fun h ↦ by subst h; rw [adjOfEdges_diag hord u] at huv; cases huv
    simp only [adjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
    · exact ⟨e, he, hne, rfl, rfl⟩
    · exact ⟨e, he, hne.symm, Sym2.eq_swap, openSegment_symm ℝ _ _⟩
  rw [isPlanarFramework_iff]; refine ⟨hinj, hspan, isNonCrossingBars_iff.mpr ⟨?_, ?_⟩⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne_sym
    obtain ⟨e₁, he₁, hne₁, hs₁, hseg₁⟩ := edge_mem h₁
    obtain ⟨e₂, he₂, _, hs₂, hseg₂⟩ := edge_mem h₂
    have hdisjZ := (hedge e₁ he₁ e₂ he₂).resolve_left
      fun heq ↦ by subst heq; exact hne_sym (hs₁.trans hs₂.symm)
    rw [Set.disjoint_left]; intro y hy1 hy2
    have hx1 : (d : ℝ) • y ∈ openSegment ℝ (p₀ e₁.1) (p₀ e₁.2) := hseg₁ ▸ hmem_seg hy1
    have hx2 : (d : ℝ) • y ∈ openSegment ℝ (p₀ e₂.1) (p₀ e₂.2) := hseg₂ ▸ hmem_seg hy2
    set x := (d : ℝ) • y
    simp only [disjSegZ, not_sepZ_inter hx1 hx2, not_sepZ_inter hx2 hx1,
      Bool.false_or, decide_eq_true_eq] at hdisjZ
    obtain ⟨t, ht0, _, htx0, htx1⟩ := mem_openSeg_intPt hx1
    obtain ⟨s, _, _, hsx0, hsx1⟩ := mem_openSeg_intPt hx2
    have hsq := sq_sum_pos_neZ (hinjZ e₁.1 e₁.2 hne₁)
    rcases hdisjZ.2.2 with ⟨hc, hd'⟩ | ⟨hc, hd'⟩
    · have hpos : (1 - s) * (dotZ (z e₂.1) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) +
          s * (dotZ (z e₂.2) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) =
          t * (((z e₁.2).1 - (z e₁.1).1) ^ 2 + ((z e₁.2).2 - (z e₁.1).2) ^ 2) := by
        calc _ = (x 0 - (z e₁.1).1) * ((z e₁.2).1 - (z e₁.1).1) +
                (x 1 - (z e₁.1).2) * ((z e₁.2).2 - (z e₁.1).2) := by
              simp only [dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hsx0, hsx1]; ring
          _ = _ := by rw [htx0, htx1]; ring
      nlinarith [mul_pos ht0 hsq,
        show (dotZ (z e₂.1) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) ≤ 0 by exact_mod_cast hc,
        show (dotZ (z e₂.2) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) ≤ 0 by exact_mod_cast hd']
    · have hneg : (1 - s) * (dotZ (z e₂.1) (z e₁.2) (z e₁.2) (z e₁.1) : ℝ) +
          s * (dotZ (z e₂.2) (z e₁.2) (z e₁.2) (z e₁.1) : ℝ) =
          -(1 - t) * (((z e₁.2).1 - (z e₁.1).1) ^ 2 + ((z e₁.2).2 - (z e₁.1).2) ^ 2) := by
        calc _ = (x 0 - (z e₁.2).1) * ((z e₁.2).1 - (z e₁.1).1) +
                (x 1 - (z e₁.2).2) * ((z e₁.2).2 - (z e₁.1).2) := by
              simp only [dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hsx0, hsx1]; ring
          _ = _ := by rw [htx0, htx1]; ring
      nlinarith [mul_pos (by linarith : 0 < 1 - t) hsq,
        show (0 : ℝ) ≤ dotZ (z e₂.1) (z e₁.2) (z e₁.2) (z e₁.1) by exact_mod_cast hc,
        show (0 : ℝ) ≤ dotZ (z e₂.2) (z e₁.2) (z e₁.2) (z e₁.1) by exact_mod_cast hd']
  · intro u v k huv hmem
    obtain ⟨e, he, hne_e, _, hseg⟩ := edge_mem huv
    have hmem₀ : p₀ k ∈ openSegment ℝ (p₀ e.1) (p₀ e.2) := by
      have := hseg ▸ hmem_seg hmem; rwa [hp_smul k, smul_inv_smul₀ hdR] at this
    obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSeg_intPt hmem₀
    simp only [p₀, intPt, ratPoint_apply_zero, ratPoint_apply_one, Rat.cast_intCast] at hx0 hx1
    have hcr0 : crossZ (z e.1) (z e.2) (z k) = 0 := (Int.cast_eq_zero (α := ℝ)).mp (by
      simp only [crossZ, Int.cast_sub, Int.cast_mul]; rw [hx0, hx1]; ring)
    have hdot_neg : ((dotZ (z k) (z e.1) (z k) (z e.2) : ℤ) : ℝ) < 0 := by
      have heq : ((dotZ (z k) (z e.1) (z k) (z e.2) : ℤ) : ℝ) =
          -t * (1 - t) * (((z e.2).1 - (z e.1).1) ^ 2 + ((z e.2).2 - (z e.1).2) ^ 2) := by
        simp only [dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hx0, hx1]; ring
      rw [heq]; nlinarith [mul_pos (mul_pos ht0 (by linarith : 0 < 1 - t))
        (sq_sum_pos_neZ (hinjZ e.1 e.2 hne_e))]
    exact (hvtx e he k (List.mem_finRange k)).elim (· hcr0)
      fun hge ↦ not_lt_of_ge (by exact_mod_cast hge) hdot_neg

@[instance_reducible]
private def csMulActionOfSwap {n : ℕ} (swap : Fin n → Fin n)
    (hinv : ∀ i : Fin n, swap (swap i) = i) : MulAction (DihedralGroup 1) (Fin n) where
  smul g i := match g with | .r _ => i | .sr _ => swap i
  one_smul _ := rfl
  mul_smul g₁ g₂ i := by cases g₁ <;> cases g₂ <;> first | rfl | exact (hinv i).symm

private theorem csMirror_smul_ofSwap {n : ℕ} (swap : Fin n → Fin n)
    (hinv : ∀ i : Fin n, swap (swap i) = i) (i : Fin n) :
    let _ := csMulActionOfSwap swap hinv; csMirror • i = swap i := by rw [csMirror_def]; rfl

private theorem isGraphSymmetry_csOfSwap {n : ℕ} (edges : List (Fin n × Fin n))
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true) (swap : Fin n → Fin n)
    (hinv : ∀ i : Fin n, swap (swap i) = i)
    (hswap : ((List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
      !(adjOfEdges edges u v) || adjOfEdges edges (swap u) (swap v)) = true) :
    let _ := csMulActionOfSwap swap hinv
    IsGraphSymmetry (DihedralGroup 1)
      (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges) (adjOfEdges_diag hord)) := by
  let _ := csMulActionOfSwap swap hinv; rw [isGraphSymmetry_iff]; intro g u v huv
  cases g with
  | r _ => exact huv
  | sr _ =>
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hswap
    rw [graphOfBoolAdj_adj] at huv ⊢
    exact (hswap u (List.mem_finRange u) v (List.mem_finRange v)).resolve_left (by rw [huv]; decide)

private theorem isEquivariant_csOfSwap {n : ℕ} (d : ℕ) (z : Fin n → ℤ × ℤ) (swap : Fin n → Fin n)
    (hinv : ∀ i : Fin n, swap (swap i) = i)
    (hz : ∀ i : Fin n, z (swap i) = (-(z i).1, (z i).2)) :
    let _ := csMulActionOfSwap swap hinv
    IsEquivariantConfig (dihedralPlaneRep 1) (fun i ↦ ratPoint (ratScaled d (z i))) := by
  let _ := csMulActionOfSwap swap hinv; rw [isEquivariantConfig_iff]; intro g i
  rcases eq_csId_or_csMirror g with rfl | rfl
  · simp
  · rw [csMirror_smul_ofSwap, dihedralPlaneRep_one_csMirror, hz i]
    ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [ratScaled, neg_div]

@[instance_reducible]
private def c2MulActionOfSwap {n : ℕ} (swap : Fin n → Fin n)
    (hinv : ∀ i : Fin n, swap (swap i) = i) : MulAction (Multiplicative (ZMod 2)) (Fin n) where
  smul g i := if g = 1 then i else swap i
  one_smul _ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  mul_smul g₁ g₂ i := by
    change (if g₁ * g₂ = 1 then i else swap i) =
      if g₁ = 1 then (if g₂ = 1 then i else swap i) else swap (if g₂ = 1 then i else swap i)
    rcases eq_c2Id_or_c2HalfTurn g₁ with rfl | rfl <;>
      rcases eq_c2Id_or_c2HalfTurn g₂ with rfl | rfl <;>
      simp [c2Id_eq_one, c2HalfTurn_mul_self, hinv i,
        show c2HalfTurn ≠ (1 : Multiplicative (ZMod 2)) from
          fun h ↦ c2Id_ne_c2HalfTurn (c2Id_eq_one.trans h.symm)]

private theorem c2HalfTurn_smul_ofSwap {n : ℕ} (swap : Fin n → Fin n)
    (hinv : ∀ i : Fin n, swap (swap i) = i) (i : Fin n) :
    let _ := c2MulActionOfSwap swap hinv; c2HalfTurn • i = swap i :=
  ite_eq_right_iff.mpr fun h ↦ absurd (c2Id_eq_one.trans h.symm) c2Id_ne_c2HalfTurn

private def symEdgeStress {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ → ℕ → ℝ) : G.edgeSet → ℝ :=
  fun e ↦ Sym2.lift ⟨fun i j ↦ if i < j then w i.val j.val else w j.val i.val, fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]⟩ e.1

private theorem symEdgeStress_mk {n : ℕ} {G : SimpleGraph (Fin n)} {w : ℕ → ℕ → ℝ}
    {i j : Fin n} (hij : i < j) (hmem : s(i, j) ∈ G.edgeSet) :
    symEdgeStress G w ⟨s(i, j), hmem⟩ = w i.val j.val := by
  change (if i < j then w i.val j.val else w j.val i.val) = _; simp [hij]

private theorem adj_min_max {n : ℕ} (edges : List (Fin n × Fin n)) {i j : Fin n}
    (h : adjOfEdges edges i j = true) : adjOfEdges edges (min i j) (max i j) = true := by
  rcases le_total i j with hij | hji
  · rwa [min_eq_left hij, max_eq_right hij]
  · rwa [min_eq_right hji, max_eq_left hji, adjOfEdges_symm]

private theorem plane_sum_apply {α : Type*} (s : Finset α) (f : α → Plane) (c : Fin 2) :
    (∑ j ∈ s, f j) c = ∑ j ∈ s, f j c := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem isSelfStress_iff_sum_adj_eq_zero {n : ℕ} (edges : List (Fin n × Fin n))
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true) {d : ℕ} (hd : 0 < d)
    (z : Fin n → ℤ × ℤ) (ω : (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord)).edgeSet → ℝ) :
    IsSelfStress _ (fun i ↦ ratPoint (ratScaled d (z i))) ω ↔
      ∀ (i : Fin n) (c : Fin 2), ∑ j : Fin n,
        (if h : adjOfEdges edges i j = true then
          ω ⟨s(min i j, max i j), (graphOfBoolAdj_adj _ _ _ _ _).mpr (adj_min_max edges h)⟩
        else 0) * (if c = 0 then ((z i).1 - (z j).1 : ℝ) else ((z i).2 - (z j).2 : ℝ)) = 0 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsc : ∀ i c, (d : ℝ) * (∑ j : Fin n,
      (if h : (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
          (adjOfEdges_diag hord)).Adj i j then
          ω ⟨s(i, j), (graphOfBoolAdj _ _ _).mem_edgeSet.mpr h⟩ else 0) •
        (ratPoint (ratScaled d (z i)) - ratPoint (ratScaled d (z j)))) c =
      ∑ j : Fin n, (if h : adjOfEdges edges i j = true then
          ω ⟨s(min i j, max i j), (graphOfBoolAdj_adj _ _ _ _ _).mpr (adj_min_max edges h)⟩
        else 0) * (if c = 0 then ((z i).1 - (z j).1 : ℝ) else ((z i).2 - (z j).2 : ℝ)) := by
    intro i c; rw [plane_sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff := graphOfBoolAdj_adj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord) i j
    by_cases h2 : adjOfEdges edges i j = true
    · have h1 := hiff.mpr h2
      have hω : ω ⟨s(i, j), (graphOfBoolAdj _ _ _).mem_edgeSet.mpr h1⟩ =
          ω ⟨s(min i j, max i j), (graphOfBoolAdj_adj _ _ _ _ _).mpr (adj_min_max edges h2)⟩ :=
        congr_arg ω (Subtype.ext (by rcases le_total i j with h | h <;> simp [h, Sym2.eq_swap]))
      simp only [h1, h2, ↓reduceDIte, hω]
      rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
        (simp [ratScaled]; field_simp [hdR])
    · have h1 : ¬(graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
          (adjOfEdges_diag hord)).Adj i j := fun ha ↦ h2 (hiff.mp ha)
      simp [h2]
  rw [isSelfStress_iff]; refine ⟨fun hω i c ↦ ?_, fun hsum i ↦ ?_⟩
  · rw [← hsc]
    simpa only [PiLp.zero_apply, mul_zero] using congr_arg (fun x : Plane ↦ (d : ℝ) * x c) (hω i)
  · ext c; exact (mul_eq_zero.mp ((hsc i c).trans (hsum i c))).resolve_left hdR

private theorem eq_zero_of_forall_mem_edges {n : ℕ} {edges : List (Fin n × Fin n)}
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true)
    {ω : (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord)).edgeSet → ℝ}
    (hmem : ∀ p (hp : p ∈ edges), ω ⟨s(p.1, p.2), mem_edgeSet_of_adjOfEdges hord
      (by simp only [adjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)⟩ = 0) : ω = 0 := by
  ext ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have hadj : adjOfEdges edges u v = true :=
      (graphOfBoolAdj_adj _ _ _ _ _).mp ((graphOfBoolAdj _ _ _).mem_edgeSet.mp he)
    simp only [adjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
    rcases hadj with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hmem p hp
    · exact (congr_arg ω (Subtype.ext Sym2.eq_swap)).trans (hmem p hp)

private theorem rigidityOp_eq_zero_of_edges {n : ℕ} (edges : List (Fin n × Fin n))
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true) {d : ℕ} (hd : 0 < d)
    (z : Fin n → ℤ × ℤ) (u : Fin n → Plane)
    (hdot : ∀ e ∈ edges, ((z e.1).1 - (z e.2).1 : ℝ) * (u e.1 0 - u e.2 0) +
      ((z e.1).2 - (z e.2).2 : ℝ) * (u e.1 1 - u e.2 1) = 0) :
    rigidityOp (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
      (adjOfEdges_diag hord)) (fun i ↦ ratPoint (ratScaled d (z i))) u = 0 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; ext ⟨s, hs⟩
  induction s using Sym2.ind with | _ i j =>
    have hadj : (graphOfBoolAdj (adjOfEdges edges) (adjOfEdges_symm edges)
        (adjOfEdges_diag hord)).Adj i j := hs
    rw [rigidityOp_apply_mk _ _ _ hadj, Pi.zero_apply]
    have hadj' : adjOfEdges edges i j = true := (graphOfBoolAdj_adj _ _ _ _ _).mp hadj
    simp only [adjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hadj'
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj' <;>
      (simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial, ratPoint_apply_zero, ratPoint_apply_one, ratScaled, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_natCast];
       have h := hdot e he;
       calc _ = (d : ℝ)⁻¹ * (((z e.1).1 - (z e.2).1 : ℝ) * (u e.1 0 - u e.2 0) +
           ((z e.1).2 - (z e.2).2 : ℝ) * (u e.1 1 - u e.2 1)) := by ring
         _ = 0 := by rw [h, mul_zero])

private theorem one_le_finrank_of_ne_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    [Module.Finite ℝ M] (W : Submodule ℝ M) {x : M} (hx : x ∈ W) (hne : x ≠ 0) :
    1 ≤ Module.finrank ℝ W :=
  Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr
    (nontrivial_iff.mpr ⟨⟨x, hx⟩, 0, fun h ↦ hne (congr_arg Subtype.val h)⟩))

end BeyondSymmetryHelpers

/-! ### Figure 2 (``): Planar $\mathcal{C}_s$ and $\mathcal{C}_2$ Frameworks -/

section Figure2

private def fig2aEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4), (2, 6), (4, 6), (1, 5), (3, 5), (5, 6)]

private def fig2aInt : Fin 7 → ℤ × ℤ :=
  ![(0, 0), (-2, -2), (-4, -2), (2, -2), (4, -2), (0, -3), (0, -5)]

/-- Underlying 7-vertex, 11-bar graph of Figure 2(a) (``, lines 113--134). -/
def fig2aGraph : SimpleGraph (Fin 7) :=
  graphOfBoolAdj (adjOfEdges fig2aEdges) (adjOfEdges_symm fig2aEdges) (adjOfEdges_diag (by decide))

/-- Planar joint configuration of Figure 2(a). -/
noncomputable def fig2aConfig : Fin 7 → Plane := fun i ↦ ratPoint (ratScaled 2 (fig2aInt i))

/-- $\mathcal{C}_s$ vertex permutation action on Figure 2(a). -/
@[instance_reducible]
def fig2aMulAction : MulAction (DihedralGroup 1) (Fin 7) :=
  csMulActionOfSwap ![0, 3, 4, 1, 2, 5, 6] (by decide)

section Fig2aProofs
attribute [local instance] fig2aMulAction

/-- Figure 2(a) is a valid non-crossing planar framework. -/
theorem fig2a_isPlanarFramework : IsPlanarFramework fig2aGraph fig2aConfig :=
  isPlanar_of_checkEdgesInt fig2aEdges (by decide) (by decide) fig2aInt (i₀ := 0) (i₁ := 1)
    (i₂ := 3) (by decide)

/-- Figure 2(a) has $\mathcal{C}_s$ graph symmetry. -/
theorem fig2a_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 1) fig2aGraph :=
  isGraphSymmetry_csOfSwap fig2aEdges (by decide) ![0, 3, 4, 1, 2, 5, 6] (by decide) (by decide)

/-- Figure 2(a) is $\mathcal{C}_s$-equivariant under `dihedralPlaneRep 1`. -/
theorem fig2a_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 1) fig2aConfig :=
  isEquivariant_csOfSwap 2 fig2aInt ![0, 3, 4, 1, 2, 5, 6] (by decide) (by decide)

private theorem fig2a_selfStress_eq_zero {ω : fig2aGraph.edgeSet → ℝ}
    (hω : IsSelfStress fig2aGraph fig2aConfig ω) : ω = 0 := by
  have hsum :=
    (isSelfStress_iff_sum_adj_eq_zero fig2aEdges (by decide) (by decide) fig2aInt ω).mp hω
  have h0x := hsum 0 0; have h0y := hsum 0 1; have h1x := hsum 1 0; have h1y := hsum 1 1
  have h2x := hsum 2 0; have h2y := hsum 2 1; have h3x := hsum 3 0; have h3y := hsum 3 1
  have h4x := hsum 4 0; have h4y := hsum 4 1; have h5y := hsum 5 1
  simp only [Fin.sum_univ_seven, Fin.isValue, fig2aInt]
    at h0x h0y h1x h1y h2x h2y h3x h3y h4x h4y h5y
  norm_num [adjOfEdges, fig2aEdges] at h0x h0y h1x h1y h2x h2y h3x h3y h4x h4y h5y
  refine eq_zero_of_forall_mem_edges (by decide) fun p hp ↦ ?_
  simp only [fig2aEdges, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- Figure 2(a) is isostatic ($m = 0$ and $s = 0$). -/
theorem fig2a_isIsostatic : IsIsostatic fig2aGraph fig2aConfig := by
  have hs0 : selfStressDim fig2aGraph fig2aConfig = 0 := by
    rw [selfStressDim_def, finrank_zero_iff_forall_zero]
    exact fun ⟨ω, hω⟩ ↦ Subtype.ext (fig2a_selfStress_eq_zero (mem_selfStressSubmodule_iff.mp hω))
  have hk : freedomNumber fig2aGraph = 0 := (freedomNumber_of_edges fig2aEdges (by decide)).trans
    (by decide)
  have hm := maxwell_rule fig2aGraph fig2a_isPlanarFramework.affineSpan_eq_top
  rw [hk, hs0] at hm; rw [isIsostatic_iff]; exact ⟨by omega, hs0⟩

/-- **Figure 2(a) (``)**: $e = 11$, $k = 0$, $e_\sigma = 1$, zero
symmetry-detected multiplicities, and isostaticity. -/
theorem fig2a_counts_and_isostatic :
    Nat.card fig2aGraph.edgeSet = 11 ∧ freedomNumber fig2aGraph = 0 ∧
      fixedEdgeCount fig2a_isGraphSymmetry csMirror = 1 ∧
      charCoeff (fun g ↦
        (mechanismRep fig2a_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig2a_isEquivariantConfig).character g -
        (selfStressRep fig2a_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig2a_isEquivariantConfig).character g) csCharAp = 0 ∧
      charCoeff (fun g ↦
        (mechanismRep fig2a_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig2a_isEquivariantConfig).character g -
        (selfStressRep fig2a_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig2a_isEquivariantConfig).character g) csCharApp = 0 ∧
      IsIsostatic fig2aGraph fig2aConfig := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_of_edges fig2aEdges (by decide) fig2a_isGraphSymmetry
    csMirror
  have hk : freedomNumber fig2aGraph = 0 := hfr.trans (by decide)
  have he : fixedEdgeCount fig2a_isGraphSymmetry csMirror = 1 :=
    hfx.trans (by simp only [csMirror_smul_ofSwap ![0, 3, 4, 1, 2, 5, 6] (by decide)]; decide)
  have hobs := cs_obs_three_eq_one fig2a_isGraphSymmetry fig2a_isEquivariantConfig
    fig2a_isPlanarFramework.affineSpan_eq_top hk he
  exact ⟨hc.trans (by decide), hk, he, hobs.1, hobs.2, fig2a_isIsostatic⟩

end Fig2aProofs

private def fig2bEdges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 7), (6, 7), (0, 4), (1, 5), (2, 6), (3, 7)]

private def fig2bInt : Fin 8 → ℤ × ℤ :=
  ![(-1, -1), (1, -1), (-1, -3), (1, -3), (-2, 0), (2, 0), (-3, -5), (3, -5)]

/-- Underlying 8-vertex, 12-bar cube graph of Figure 2(b) (``). -/
def fig2bGraph : SimpleGraph (Fin 8) :=
  graphOfBoolAdj (adjOfEdges fig2bEdges) (adjOfEdges_symm fig2bEdges) (adjOfEdges_diag (by decide))

/-- Planar joint configuration of Figure 2(b). -/
noncomputable def fig2bConfig : Fin 8 → Plane := fun i ↦ ratPoint (ratScaled 2 (fig2bInt i))

/-- $\mathcal{C}_s$ vertex permutation action on Figure 2(b). -/
@[instance_reducible]
def fig2bMulAction : MulAction (DihedralGroup 1) (Fin 8) :=
  csMulActionOfSwap ![1, 0, 3, 2, 5, 4, 7, 6] (by decide)

section Fig2bProofs
attribute [local instance] fig2bMulAction

/-- Figure 2(b) is a valid non-crossing planar framework. -/
theorem fig2b_isPlanarFramework : IsPlanarFramework fig2bGraph fig2bConfig :=
  isPlanar_of_checkEdgesInt fig2bEdges (by decide) (by decide) fig2bInt (i₀ := 0) (i₁ := 1)
    (i₂ := 2) (by decide)

/-- Figure 2(b) has $\mathcal{C}_s$ graph symmetry. -/
theorem fig2b_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 1) fig2bGraph :=
  isGraphSymmetry_csOfSwap fig2bEdges (by decide) ![1, 0, 3, 2, 5, 4, 7, 6] (by decide) (by decide)

/-- Figure 2(b) is $\mathcal{C}_s$-equivariant under `dihedralPlaneRep 1`. -/
theorem fig2b_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 1) fig2bConfig :=
  isEquivariant_csOfSwap 2 fig2bInt ![1, 0, 3, 2, 5, 4, 7, 6] (by decide) (by decide)

/-- **Figure 2(b) (``)**: $e = 12$, $k = 1$, $e_\sigma = 4$, at least one
$A'$-symmetric self-stress, and at least two $A''$-symmetric mechanisms via `cs_obs_four_ge_three`.
-/
theorem fig2b_counts_and_bounds :
    Nat.card fig2bGraph.edgeSet = 12 ∧ freedomNumber fig2bGraph = 1 ∧
      fixedEdgeCount fig2b_isGraphSymmetry csMirror = 4 ∧
      1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig2bGraph fig2bConfig ⊓
        isotypicSubmodule (edgePermRep fig2b_isGraphSymmetry) 1 csCharAp) ∧
      2 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep fig2b_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig2b_isEquivariantConfig) 1 csCharApp) ∧
      1 ≤ selfStressDim fig2bGraph fig2bConfig := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_of_edges fig2bEdges (by decide) fig2b_isGraphSymmetry
    csMirror
  have hk : freedomNumber fig2bGraph = 1 := hfr.trans (by decide)
  have he : fixedEdgeCount fig2b_isGraphSymmetry csMirror = 4 :=
    hfx.trans (by simp only [csMirror_smul_ofSwap ![1, 0, 3, 2, 5, 4, 7, 6] (by decide)]; decide)
  have hobs := cs_obs_four_ge_three fig2b_isGraphSymmetry fig2b_isEquivariantConfig
    fig2b_isPlanarFramework.affineSpan_eq_top (by omega) (by omega)
  rw [hk, he] at hobs; exact ⟨hc.trans (by decide), hk, he, hobs.2.2.1, hobs.2.2.2.1, hobs.2.2.2.2⟩

end Fig2bProofs

private def fig2cEdges : List (Fin 6 × Fin 6) :=
  [(0, 4), (2, 4), (0, 2), (1, 3), (3, 5), (1, 5), (0, 1), (2, 3), (4, 5)]

private def fig2cInt : Fin 6 → ℤ × ℤ :=
  ![(-30, 25), (30, 25), (-30, -25), (30, -25), (-16, 7), (16, -7)]

/-- Underlying 6-vertex, 9-bar graph of Figure 2(c) (``). -/
def fig2cGraph : SimpleGraph (Fin 6) :=
  graphOfBoolAdj (adjOfEdges fig2cEdges) (adjOfEdges_symm fig2cEdges) (adjOfEdges_diag (by decide))

/-- Planar joint configuration of Figure 2(c) centered at the half-turn center. -/
noncomputable def fig2cConfig : Fin 6 → Plane := fun i ↦ ratPoint (ratScaled 20 (fig2cInt i))

/-- $\mathcal{C}_2$ half-turn vertex permutation action on Figure 2(c). -/
@[instance_reducible]
def fig2cMulAction : MulAction (Multiplicative (ZMod 2)) (Fin 6) :=
  c2MulActionOfSwap ![3, 2, 1, 0, 5, 4] (by decide)

section Fig2cProofs
attribute [local instance] fig2cMulAction

/-- Figure 2(c) is a valid non-crossing planar framework. -/
theorem fig2c_isPlanarFramework : IsPlanarFramework fig2cGraph fig2cConfig :=
  isPlanar_of_checkEdgesInt fig2cEdges (by decide) (by decide) fig2cInt (i₀ := 0) (i₁ := 1)
    (i₂ := 2) (by decide)

/-- Figure 2(c) has $\mathcal{C}_2$ graph symmetry. -/
theorem fig2c_isGraphSymmetry : IsGraphSymmetry (Multiplicative (ZMod 2)) fig2cGraph := by
  rw [isGraphSymmetry_iff]; intro g u v huv
  rcases eq_c2Id_or_c2HalfTurn g with rfl | rfl
  · rw [c2Id_eq_one, one_smul, one_smul]; exact huv
  · have hswap : ((List.finRange 6).all fun a ↦ (List.finRange 6).all fun b ↦
        !(adjOfEdges fig2cEdges a b) ||
          adjOfEdges fig2cEdges (![3, 2, 1, 0, 5, 4] a) (![3, 2, 1, 0, 5, 4] b)) = true := by decide
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hswap
    dsimp only [fig2cGraph] at huv ⊢; rw [graphOfBoolAdj_adj] at huv ⊢
    rw [c2HalfTurn_smul_ofSwap, c2HalfTurn_smul_ofSwap]
    exact (hswap u (List.mem_finRange u) v (List.mem_finRange v)).resolve_left (by rw [huv]; decide)

/-- Figure 2(c) is $\mathcal{C}_2$-equivariant under `cyclicPlaneRep 2`. -/
theorem fig2c_isEquivariantConfig : IsEquivariantConfig (cyclicPlaneRep 2) fig2cConfig := by
  rw [isEquivariantConfig_iff]; intro g i
  rcases eq_c2Id_or_c2HalfTurn g with rfl | rfl
  · simp
  · rw [c2HalfTurn_smul_ofSwap, cyclicPlaneRep_two_c2HalfTurn, rotPlane_pi,
      LinearMap.neg_apply, LinearMap.id_apply]
    have hz : fig2cInt (![3, 2, 1, 0, 5, 4] i) = (-(fig2cInt i).1, -(fig2cInt i).2) := by
      revert i; decide
    dsimp only [fig2cConfig]; rw [hz]
    ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [ratScaled, neg_div]

/-- **Figure 2(c) (``)**: $e = 9$, $k = 0$, $v_c = 0$, $e_2 = 1$, and zero
symmetry-detected multiplicities under $\mathcal{C}_2$. -/
theorem fig2c_counts :
    Nat.card fig2cGraph.edgeSet = 9 ∧ freedomNumber fig2cGraph = 0 ∧
      fixedVertexCount (Fin 6) c2HalfTurn = 0 ∧
      fixedEdgeCount fig2c_isGraphSymmetry c2HalfTurn = 1 ∧
      charCoeff (fun g ↦
        (mechanismRep fig2c_isGraphSymmetry (isOrthogonalRepresentation_cyclicPlaneRep 2)
          fig2c_isEquivariantConfig).character g -
        (selfStressRep fig2c_isGraphSymmetry (isOrthogonalRepresentation_cyclicPlaneRep 2)
          fig2c_isEquivariantConfig).character g) c2CharA = 0 ∧
      charCoeff (fun g ↦
        (mechanismRep fig2c_isGraphSymmetry (isOrthogonalRepresentation_cyclicPlaneRep 2)
          fig2c_isEquivariantConfig).character g -
        (selfStressRep fig2c_isGraphSymmetry (isOrthogonalRepresentation_cyclicPlaneRep 2)
          fig2c_isEquivariantConfig).character g) c2CharB = 0 := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_of_edges fig2cEdges (by decide) fig2c_isGraphSymmetry
    c2HalfTurn
  have hk : freedomNumber fig2cGraph = 0 := hfr.trans (by decide)
  have hvc : fixedVertexCount (Fin 6) c2HalfTurn = 0 := by
    rw [fixedVertexCount_eq_card_filter]
    simp only [c2HalfTurn_smul_ofSwap ![3, 2, 1, 0, 5, 4] (by decide)]; decide
  have he2 : fixedEdgeCount fig2c_isGraphSymmetry c2HalfTurn = 1 :=
    hfx.trans (by simp only [c2HalfTurn_smul_ofSwap ![3, 2, 1, 0, 5, 4] (by decide)]; decide)
  have hcc := c2_charCoeff_of_vc_zero_e2_one fig2c_isGraphSymmetry fig2c_isEquivariantConfig
    fig2c_isPlanarFramework.affineSpan_eq_top hvc he2
  rw [hk] at hcc; simp only [Int.cast_zero, zero_div] at hcc
  exact ⟨hc.trans (by decide), hk, hvc, he2, hcc.1, hcc.2⟩

end Fig2cProofs

end Figure2

/-! ### Section 4: Pure Condition and Figure 9 (``) -/

section PureConditionFigure9

private theorem collinear_cross2 {x y z : Plane} (h : Collinear ℝ ({x, y, z} : Set Plane)) :
    cross2 (y - x) (z - x) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : x ∈ ({x, y, z} : Set Plane))).mp h
  obtain ⟨ry, hry⟩ := hv y (by simp); obtain ⟨rz, hrz⟩ := hv z (by simp)
  simp only [hry, hrz, vadd_eq_add, add_sub_cancel_right, cross2, PiLp.smul_apply, smul_eq_mul]
  ring

private def fig9Edges : List (Fin 7 × Fin 7) :=
  [(0, 2), (0, 1), (0, 3), (0, 4), (1, 2), (3, 4), (5, 6), (2, 6), (4, 6), (1, 5), (3, 5)]

/-- Underlying 7-vertex, 11-bar graph of Figure 9 (``, lines 1843--1853). -/
def fig9Graph : SimpleGraph (Fin 7) :=
  graphOfBoolAdj (adjOfEdges fig9Edges) (adjOfEdges_symm fig9Edges) (adjOfEdges_diag (by decide))

/-- Figure 9 has the exact same underlying graph as Figure 2(a) (``). -/
def fig2aGraphIsoFig9 : fig2aGraph ≃g fig9Graph where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' := by
    intro i j; dsimp only [fig9Graph, fig2aGraph]; rw [graphOfBoolAdj_adj, graphOfBoolAdj_adj]
    revert i j; decide

private theorem exists_nonzero_stress_triangle {V : Type*} [Fintype V]
    {G : SimpleGraph V} (p : V → Plane) {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he1 : G.Adj i j) (he2 : G.Adj i k) (he3 : G.Adj j k)
    (hco : cross2 (p j - p i) (p k - p i) = 0) :
    ∃ ω : G.edgeSet → ℝ, ω ≠ 0 ∧ IsSelfStress G p ω := by
  classical
  have htri : ∃ w12 w13 w23 : ℝ, (w12 ≠ 0 ∨ w13 ≠ 0 ∨ w23 ≠ 0) ∧
      w12 • (p i - p j) + w13 • (p i - p k) = 0 ∧
      w12 • (p j - p i) + w23 • (p j - p k) = 0 ∧
      w13 • (p k - p i) + w23 • (p k - p j) = 0 := by
    by_cases h1 : p i = p j
    · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [h1], by simp [h1], by simp⟩
    · have ht : ∃ t : ℝ, p k - p i = t • (p j - p i) := by
        by_cases h0 : (p j - p i) 0 = 0
        · have h1' : (p j - p i) 1 ≠ 0 := fun hz ↦ h1 (by
            ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl
            · exact (sub_eq_zero.mp h0).symm
            · exact (sub_eq_zero.mp hz).symm)
          have hk0 : (p k - p i) 0 = 0 := by
            simp only [cross2, h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hco
            exact hco.resolve_left h1'
          refine ⟨(p k - p i) 1 / (p j - p i) 1, ?_⟩
          ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl
          · simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, hk0]
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1' ⊢
            exact (div_mul_cancel₀ _ h1').symm
        · refine ⟨(p k - p i) 0 / (p j - p i) 0, ?_⟩
          ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
            exact (div_mul_cancel₀ _ h0).symm
          · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h0 ⊢
            simp only [cross2, PiLp.sub_apply] at hco
            rw [div_mul_eq_mul_div, eq_div_iff h0]; linarith
      obtain ⟨t, ht⟩ := ht
      have hne : t * (1 - t) ≠ 0 ∨ -(1 - t) ≠ 0 ∨ -t ≠ 0 := by
        by_cases ht1 : t = 1 <;> [exact Or.inr (Or.inr (by simp [ht1]));
          exact Or.inr (Or.inl (neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ht1))))]
      have hjk' : p k - p j = (t - 1) • (p j - p i) := by
        calc p k - p j = (p k - p i) - (p j - p i) := by abel
          _ = (t - 1) • (p j - p i) := by rw [ht, sub_smul, one_smul]
      refine ⟨t * (1 - t), -(1 - t), -t, hne, ?_, ?_, ?_⟩
      · have hij' : p i - p j = -(p j - p i) := by abel
        have hik' : p i - p k = -(p k - p i) := by abel
        calc _ = (-(t * (1 - t)) + (1 - t) * t) • (p j - p i) := by
              rw [hij', hik', ht]; module
          _ = 0 := by rw [show -(t * (1 - t)) + (1 - t) * t = 0 by ring, zero_smul]
      · have hkj' : p j - p k = -(p k - p j) := by abel
        calc _ = (t * (1 - t) + t * (t - 1)) • (p j - p i) := by rw [hkj', hjk']; module
          _ = 0 := by rw [show t * (1 - t) + t * (t - 1) = 0 by ring, zero_smul]
      · rw [ht, hjk', smul_smul, smul_smul, ← add_smul,
          show -(1 - t) * t + -t * (t - 1) = 0 by ring, zero_smul]
  obtain ⟨w12, w13, w23, hne, hi, hj, hk⟩ := htri
  let ω : G.edgeSet → ℝ := fun e ↦
    if e.1 = s(i, j) then w12 else if e.1 = s(i, k) then w13
    else if e.1 = s(j, k) then w23 else 0
  have hsum2 : ∀ (v a b : V), a ≠ b →
      (∀ x, x ≠ a → x ≠ b → (if h : G.Adj v x then ω ⟨s(v, x), G.mem_edgeSet.mpr h⟩ else 0) •
        (p v - p x) = 0) →
      (∑ x : V, (if h : G.Adj v x then ω ⟨s(v, x), G.mem_edgeSet.mpr h⟩ else 0) • (p v - p x)) =
        (if h : G.Adj v a then ω ⟨s(v, a), G.mem_edgeSet.mpr h⟩ else 0) • (p v - p a) +
        (if h : G.Adj v b then ω ⟨s(v, b), G.mem_edgeSet.mpr h⟩ else 0) • (p v - p b) := by
    intro v a b hab hz
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.sum_eq_zero fun x hx ↦ hz x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        (Finset.mem_erase.mp hx).1, add_zero]
  refine ⟨ω, fun h0 ↦ ?_, isSelfStress_iff.mpr fun v ↦ ?_⟩
  · have hs12 : (s(i, k) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hs13 : (s(j, k) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hs23 : (s(j, k) : Sym2 V) ≠ s(i, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have h1 : w12 = 0 := by simpa [ω] using congr_fun h0 ⟨s(i, j), G.mem_edgeSet.mpr he1⟩
    have h2 : w13 = 0 := by simpa [ω, hs12] using congr_fun h0 ⟨s(i, k), G.mem_edgeSet.mpr he2⟩
    have h3 : w23 = 0 := by
      simpa [ω, hs13, hs23] using congr_fun h0 ⟨s(j, k), G.mem_edgeSet.mpr he3⟩
    tauto
  · by_cases hvi : v = i
    · rw [hvi, hsum2 i j k hjk]
      · have hs : (s(i, k) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
        simpa [he1, he2, ω, hs] using hi
      · intro x hxj hxk
        have hs1 : (s(i, x) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
        have hs2 : (s(i, x) : Sym2 V) ≠ s(i, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
        have hs3 : (s(i, x) : Sym2 V) ≠ s(j, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
        simp [ω, hs1, hs2, hs3]
    · by_cases hvj : v = j
      · rw [hvj, hsum2 j i k hik]
        · have hs1 : (s(j, k) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
          have hs2 : (s(j, k) : Sym2 V) ≠ s(i, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
          simpa [he1.symm, he3, ω, Sym2.eq_swap, hs1, hs2] using hj
        · intro x hxi hxk
          have hs1 : (s(j, x) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
          have hs2 : (s(j, x) : Sym2 V) ≠ s(i, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
          have hs3 : (s(j, x) : Sym2 V) ≠ s(j, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
          simp [ω, hs1, hs2, hs3]
      · by_cases hvk : v = k
        · rw [hvk, hsum2 k i j hij]
          · have hs1 : (s(i, k) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
            have hs2 : (s(j, k) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
            have hs3 : (s(j, k) : Sym2 V) ≠ s(i, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
            simpa [he2.symm, he3.symm, ω, Sym2.eq_swap, hs1, hs2, hs3] using hk
          · intro x hxi hxj
            have hs1 : (s(k, x) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
            have hs2 : (s(k, x) : Sym2 V) ≠ s(i, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
            have hs3 : (s(k, x) : Sym2 V) ≠ s(j, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
            simp [ω, hs1, hs2, hs3]
        · exact Finset.sum_eq_zero fun x _ ↦ by
            have hs1 : (s(v, x) : Sym2 V) ≠ s(i, j) := by rw [ne_eq, Sym2.eq_iff]; tauto
            have hs2 : (s(v, x) : Sym2 V) ≠ s(i, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
            have hs3 : (s(v, x) : Sym2 V) ≠ s(j, k) := by rw [ne_eq, Sym2.eq_iff]; tauto
            simp [ω, hs1, hs2, hs3]

private theorem solve_triangle_stress (q₀ q₁ q₂ F₁ F₂ : Plane)
    (hdet : cross2 (q₁ - q₀) (q₂ - q₀) ≠ 0)
    (hmom : cross2 (q₁ - q₀) F₁ + cross2 (q₂ - q₀) F₂ = 0) :
    ∃ w01 w02 w12 : ℝ, w01 • (q₀ - q₁) + w12 • (q₂ - q₁) = F₁ ∧
      w02 • (q₀ - q₂) + w12 • (q₁ - q₂) = F₂ := by
  set D := cross2 (q₁ - q₀) (q₂ - q₀); let w12 := cross2 (q₁ - q₀) F₁ / D
  let v₁ := F₁ - w12 • (q₂ - q₁); let v₂ := F₂ - w12 • (q₁ - q₂)
  refine ⟨-cross2 v₁ (q₂ - q₀) / D, -cross2 (q₁ - q₀) v₂ / D, w12, ?_, ?_⟩
  · have hc1 : cross2 (q₁ - q₀) v₁ = 0 := by
      simp only [v₁, w12, cross2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hdet]; dsimp only [D, cross2]; simp only [PiLp.sub_apply]; ring
    have hd := cross2_decomp (q₁ - q₀) (q₂ - q₀) v₁; rw [hc1, zero_smul, add_zero] at hd
    calc _ = D⁻¹ • (cross2 v₁ (q₂ - q₀) • (q₁ - q₀)) + w12 • (q₂ - q₁) := by
          rw [neg_div, neg_smul, ← smul_neg, neg_sub, div_eq_inv_mul, smul_smul]
      _ = D⁻¹ • (D • v₁) + w12 • (q₂ - q₁) := by rw [← hd]
      _ = F₁ := by rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]; simp [v₁]
  · have hc2 : cross2 v₂ (q₂ - q₀) = 0 := by
      have hm : cross2 (q₁ - q₀) F₁ = -cross2 (q₂ - q₀) F₂ := by linarith
      simp only [v₂, w12, cross2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [cross2, PiLp.sub_apply] at hm
      field_simp [hdet]; rw [hm]; dsimp only [D, cross2]; simp only [PiLp.sub_apply]; ring
    have hd := cross2_decomp (q₁ - q₀) (q₂ - q₀) v₂; rw [hc2, zero_smul, zero_add] at hd
    calc _ = D⁻¹ • (cross2 (q₁ - q₀) v₂ • (q₂ - q₀)) + w12 • (q₁ - q₂) := by
          rw [neg_div, neg_smul, ← smul_neg, neg_sub, div_eq_inv_mul, smul_smul]
      _ = D⁻¹ • (D • v₂) + w12 • (q₁ - q₂) := by rw [← hd]
      _ = F₂ := by rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]; simp [v₂]

private def fig9Weights (w01 w02 w03 w04 w12 w34 x0 x1 x2 x3 x4 : ℝ) : ℕ → ℕ → ℝ
  | 0, 1 => w01 | 0, 2 => w02 | 0, 3 => w03 | 0, 4 => w04
  | 1, 2 => w12 | 3, 4 => w34 | 1, 5 => x0 | 2, 6 => x1
  | 3, 5 => x2 | 4, 6 => x3 | 5, 6 => x4 | _, _ => 0

private theorem fig9_isSelfStress_of_weights (p : Fin 7 → Plane) (w : ℕ → ℕ → ℝ)
    (h0 : w 0 1 • (p 0 - p 1) + w 0 2 • (p 0 - p 2) + w 0 3 • (p 0 - p 3) +
      w 0 4 • (p 0 - p 4) = 0)
    (h1 : w 0 1 • (p 1 - p 0) + w 1 2 • (p 1 - p 2) + w 1 5 • (p 1 - p 5) = 0)
    (h2 : w 0 2 • (p 2 - p 0) + w 1 2 • (p 2 - p 1) + w 2 6 • (p 2 - p 6) = 0)
    (h3 : w 0 3 • (p 3 - p 0) + w 3 4 • (p 3 - p 4) + w 3 5 • (p 3 - p 5) = 0)
    (h4 : w 0 4 • (p 4 - p 0) + w 3 4 • (p 4 - p 3) + w 4 6 • (p 4 - p 6) = 0)
    (h5 : w 1 5 • (p 5 - p 1) + w 3 5 • (p 5 - p 3) + w 5 6 • (p 5 - p 6) = 0)
    (h6 : w 2 6 • (p 6 - p 2) + w 4 6 • (p 6 - p 4) + w 5 6 • (p 6 - p 5) = 0) :
    IsSelfStress fig9Graph p (symEdgeStress fig9Graph w) := by
  let _ : DecidableRel fig9Graph.Adj := instDecidableRelGraphOfBoolAdj _ _ _
  rw [isSelfStress_iff]; intro i
  have hadj : ∀ u v : Fin 7, fig9Graph.Adj u v ↔ adjOfEdges fig9Edges u v = true := fun u v ↦
    graphOfBoolAdj_adj _ _ _ u v
  fin_cases i <;>
    (simp only [Fin.sum_univ_seven, Fin.isValue, hadj];
     norm_num [adjOfEdges, fig9Edges, symEdgeStress]) <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

/-- **Pure condition of Figure 9 (``, lines 1811--1865)**: if `p 0` is collinear
with the intersections `a` (of lines `p 1 - p 5` and `p 2 - p 6`) and `c` (of lines `p 3 - p 5` and
`p 4 - p 6`), then `(fig9Graph, p)` admits a nonzero state of self-stress. -/
theorem fig9_exists_nonzero_selfStress_of_pureCondition (p : Fin 7 → Plane) (a c : Plane)
    (ha15 : Collinear ℝ ({a, p 1, p 5} : Set Plane))
    (ha26 : Collinear ℝ ({a, p 2, p 6} : Set Plane))
    (hc35 : Collinear ℝ ({c, p 3, p 5} : Set Plane))
    (hc46 : Collinear ℝ ({c, p 4, p 6} : Set Plane))
    (hac0 : Collinear ℝ ({a, p 0, c} : Set Plane)) :
    ∃ ω : fig9Graph.edgeSet → ℝ, ω ≠ 0 ∧ IsSelfStress fig9Graph p ω := by
  have hAdj : ∀ {u v : Fin 7}, adjOfEdges fig9Edges u v = true → fig9Graph.Adj u v := fun h ↦
    mem_edgeSet_of_adjOfEdges (by decide) h
  by_cases h012 : cross2 (p 1 - p 0) (p 2 - p 0) = 0
  · exact exists_nonzero_stress_triangle p (by decide) (by decide) (by decide)
      (hAdj (by decide)) (hAdj (by decide)) (hAdj (by decide)) h012
  by_cases h034 : cross2 (p 3 - p 0) (p 4 - p 0) = 0
  · exact exists_nonzero_stress_triangle p (by decide) (by decide) (by decide)
      (hAdj (by decide)) (hAdj (by decide)) (hAdj (by decide)) h034
  by_cases h56 : p 5 = p 6
  · have he56 : s((5 : Fin 7), (6 : Fin 7)) ∈ fig9Graph.edgeSet := hAdj (by decide)
    let w56 := fig9Weights 0 0 0 0 0 0 0 0 0 0 1
    refine ⟨symEdgeStress fig9Graph w56, fun h0 ↦ (one_ne_zero (α := ℝ)) (by
        simpa [symEdgeStress_mk (by decide : (5 : Fin 7) < 6) he56, w56, fig9Weights] using
          congr_fun h0 ⟨s((5 : Fin 7), (6 : Fin 7)), he56⟩),
      fig9_isSelfStress_of_weights p w56 (by simp [w56, fig9Weights])
        (by simp [w56, fig9Weights]) (by simp [w56, fig9Weights]) (by simp [w56, fig9Weights])
        (by simp [w56, fig9Weights]) (by simp [w56, fig9Weights, h56])
        (by simp [w56, fig9Weights, h56])⟩
  have ca15 := collinear_cross2 ha15; have ca26 := collinear_cross2 ha26
  have cc35 := collinear_cross2 hc35; have cc46 := collinear_cross2 hc46
  let L : (Fin 5 → ℝ) →ₗ[ℝ] (Plane × Plane × ℝ) :=
    { toFun := fun x ↦
        (x 0 • (p 5 - p 1) + x 2 • (p 5 - p 3) + x 4 • (p 5 - p 6),
         x 1 • (p 6 - p 2) + x 3 • (p 6 - p 4) + x 4 • (p 6 - p 5),
         cross2 (x 0 • (p 1 - p 5) + x 1 • (p 2 - p 6)) (p 0 - a))
      map_add' := fun x y ↦ Prod.ext
        (by ext c; simp [add_smul]; ring)
        (Prod.ext (by ext c; simp [add_smul]; ring) (by simp [cross2]; ring))
      map_smul' := fun r x ↦ Prod.ext
        (by ext c; simp [smul_smul])
        (Prod.ext (by ext c; simp [smul_smul]) (by simp [cross2]; ring)) }
  have hL_id : ∀ x : Fin 5 → ℝ, cross2 (p 5 - c) (L x).1 + cross2 (p 6 - c) (L x).2.1 =
      cross2 (c - a) (x 0 • (p 1 - p 5) + x 1 • (p 2 - p 6)) := fun x ↦ by
    change cross2 (p 5 - c) (x 0 • (p 5 - p 1) + x 2 • (p 5 - p 3) + x 4 • (p 5 - p 6)) +
      cross2 (p 6 - c) (x 1 • (p 6 - p 2) + x 3 • (p 6 - p 4) + x 4 • (p 6 - p 5)) = _
    simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      at ca15 ca26 cc35 cc46 ⊢
    linear_combination x 0 * ca15 + x 1 * ca26 + x 2 * cc35 + x 3 * cc46
  have hex : ∃ φ : (Plane × Plane × ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ φ.comp L = 0 := by
    by_cases hac : a = c
    · subst hac
      have hne : p 5 - a ≠ 0 ∨ p 6 - a ≠ 0 := by
        by_contra h; push Not at h
        exact h56 (sub_eq_zero.mp (by rw [show p 5 - p 6 = (p 5 - a) - (p 6 - a) by abel, h.1,
          h.2, sub_zero]))
      refine ⟨{ toFun := fun z ↦ cross2 (p 5 - a) z.1 + cross2 (p 6 - a) z.2.1
                map_add' := fun z₁ z₂ ↦ by simp [cross2]; ring
                map_smul' := fun r z ↦ by simp [cross2]; ring }, ?_,
        LinearMap.ext fun x ↦ by
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
          rw [hL_id x, sub_self]; simp [cross2]⟩
      intro h0
      have nz_sq : ∀ {v : Plane}, v ≠ 0 → v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun {v} hv hsq ↦ hv (by
        have h0' : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        have h1' : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
          simp [h0', h1'])
      rcases hne with hv | hv
      · have hev := congr_arg (· ((!₂[-(p 5 - a) 1, (p 5 - a) 0] : Plane), (0 : Plane), (0 : ℝ))) h0
        simp only [cross2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          PiLp.zero_apply, mul_zero, sub_zero, add_zero, PiLp.sub_apply] at hev
        exact nz_sq hv (by simp only [PiLp.sub_apply]; linear_combination hev)
      · have hev := congr_arg (· ((0 : Plane), (!₂[-(p 6 - a) 1, (p 6 - a) 0] : Plane), (0 : ℝ))) h0
        simp only [cross2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          PiLp.zero_apply, mul_zero, sub_zero, zero_add, PiLp.sub_apply] at hev
        exact nz_sq hv (by simp only [PiLp.sub_apply]; linear_combination hev)
    · obtain ⟨v, hp₀⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, p 0, c} : Set Plane))).mp hac0
      obtain ⟨r0, hr0⟩ := hp₀ (p 0) (by simp); obtain ⟨rc, hrc⟩ := hp₀ c (by simp)
      have hrc_ne : rc ≠ 0 := fun h ↦ hac (by rw [hrc, h, zero_smul, zero_vadd])
      let t := r0 / rc
      have hp0_eq : p 0 - a = t • (c - a) := by
        rw [hr0, hrc, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right,
          smul_smul, div_mul_cancel₀ _ hrc_ne]
      refine ⟨{ toFun := fun z ↦ t * (cross2 (p 5 - c) z.1 + cross2 (p 6 - c) z.2.1) + z.2.2
                map_add' := fun z₁ z₂ ↦ by simp [cross2]; ring
                map_smul' := fun r z ↦ by simp [cross2]; ring },
        fun h0 ↦ by
          have hv := congr_arg (· ((0 : Plane), (0 : Plane), (1 : ℝ))) h0; simp [cross2] at hv,
        LinearMap.ext fun x ↦ by
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
          rw [hL_id x]; change t * cross2 (c - a) _ + cross2 _ (p 0 - a) = 0
          rw [hp0_eq]; simp [cross2]; ring⟩
  obtain ⟨φ, hφ_ne, hφL⟩ := hex
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hlt : LinearMap.range L < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hφ_ne (LinearMap.ext fun z ↦ by
        obtain ⟨x, rfl⟩ := (htop ▸ trivial : z ∈ LinearMap.range L)
        exact DFunLike.congr_fun hφL x)
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_top] at hfin
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hd1 : Module.finrank ℝ (Fin 5 → ℝ) = 5 := by simp
    have hd2 : Module.finrank ℝ (Plane × Plane × ℝ) = 5 := by simp [Module.finrank_prod]
    omega
  have : Nontrivial (LinearMap.ker L) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨x, hx_ker⟩, hx_ne⟩ := exists_ne (0 : LinearMap.ker L)
  have hx_ne' : x ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
  have hr5 : x 0 • (p 5 - p 1) + x 2 • (p 5 - p 3) + x 4 • (p 5 - p 6) = 0 :=
    congr_arg Prod.fst hx_ker
  have hr6 : x 1 • (p 6 - p 2) + x 3 • (p 6 - p 4) + x 4 • (p 6 - p 5) = 0 :=
    congr_arg (fun z ↦ z.2.1) hx_ker
  have htau : cross2 (x 0 • (p 1 - p 5) + x 1 • (p 2 - p 6)) (p 0 - a) = 0 :=
    congr_arg (fun z ↦ z.2.2) hx_ker
  let F₁ := x 0 • (p 1 - p 5); let F₂ := x 1 • (p 2 - p 6)
  let F₃ := x 2 • (p 3 - p 5); let F₄ := x 3 • (p 4 - p 6)
  have hF_sum : F₁ + F₂ + F₃ + F₄ = 0 := by
    have hadd := congr_arg₂ (· + ·) hr5 hr6; rw [add_zero] at hadd
    calc _ = -(x 0 • (p 5 - p 1) + x 2 • (p 5 - p 3) + x 4 • (p 5 - p 6) +
          (x 1 • (p 6 - p 2) + x 3 • (p 6 - p 4) + x 4 • (p 6 - p 5))) := by
          simp only [F₁, F₂, F₃, F₄]; module
      _ = 0 := by rw [hadd, neg_zero]
  have hmom12 : cross2 (p 1 - p 0) F₁ + cross2 (p 2 - p 0) F₂ = 0 := by
    simp only [F₁, F₂, cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      at htau ca15 ca26 ⊢
    linear_combination htau - x 0 * ca15 - x 1 * ca26
  have hca_F : cross2 (c - a) (F₁ + F₂) = 0 := by
    have h := hL_id x
    change cross2 (p 5 - c) (x 0 • (p 5 - p 1) + x 2 • (p 5 - p 3) + x 4 • (p 5 - p 6)) +
      cross2 (p 6 - c) (x 1 • (p 6 - p 2) + x 3 • (p 6 - p 4) + x 4 • (p 6 - p 5)) =
      cross2 (c - a) (F₁ + F₂) at h
    rw [hr5, hr6] at h
    simpa only [cross2, PiLp.zero_apply, mul_zero, sub_zero, add_zero] using h.symm
  have hF34_c : cross2 (F₃ + F₄) (p 0 - c) = 0 := by
    have hF34_eq : F₃ + F₄ = -(F₁ + F₂) := by
      have h' : (F₁ + F₂) + (F₃ + F₄) = 0 := by simpa only [add_assoc] using hF_sum
      exact eq_neg_of_add_eq_zero_right h'
    rw [hF34_eq]
    by_cases hac : a = c
    · subst hac; simp only [cross2, PiLp.neg_apply, PiLp.add_apply] at htau ⊢; linarith
    · have hc0 : cross2 (c - a) (p 0 - c) = 0 := by
        have hc_a := collinear_cross2 hac0; simp only [cross2, PiLp.sub_apply] at hc_a ⊢; linarith
      have h12 := cross2_eq_zero_of_cross2_eq_zero (sub_ne_zero.mpr (Ne.symm hac)) hca_F hc0
      simp only [cross2, PiLp.neg_apply] at h12 ⊢; linarith
  have hmom34 : cross2 (p 3 - p 0) F₃ + cross2 (p 4 - p 0) F₄ = 0 := by
    simp only [F₃, F₄, cross2, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      PiLp.add_apply] at hF34_c cc35 cc46 ⊢
    linear_combination hF34_c - x 2 * cc35 - x 3 * cc46
  obtain ⟨w01, w02, w12, hw1, hw2⟩ := solve_triangle_stress (p 0) (p 1) (p 2) F₁ F₂ h012 hmom12
  obtain ⟨w03, w04, w34, hw3, hw4⟩ := solve_triangle_stress (p 0) (p 3) (p 4) F₃ F₄ h034 hmom34
  let w := fig9Weights w01 w02 w03 w04 w12 w34 (x 0) (x 1) (x 2) (x 3) (x 4)
  refine ⟨symEdgeStress fig9Graph w, fun h0 ↦ hx_ne' (funext fun k ↦ ?_),
    fig9_isSelfStress_of_weights p w ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · fin_cases k <;>
      first
      | simpa [symEdgeStress_mk (by decide : (1 : Fin 7) < 5) (hAdj (by decide)), w, fig9Weights]
          using congr_fun h0 ⟨s((1 : Fin 7), (5 : Fin 7)), hAdj (by decide)⟩
      | simpa [symEdgeStress_mk (by decide : (2 : Fin 7) < 6) (hAdj (by decide)), w, fig9Weights]
          using congr_fun h0 ⟨s((2 : Fin 7), (6 : Fin 7)), hAdj (by decide)⟩
      | simpa [symEdgeStress_mk (by decide : (3 : Fin 7) < 5) (hAdj (by decide)), w, fig9Weights]
          using congr_fun h0 ⟨s((3 : Fin 7), (5 : Fin 7)), hAdj (by decide)⟩
      | simpa [symEdgeStress_mk (by decide : (4 : Fin 7) < 6) (hAdj (by decide)), w, fig9Weights]
          using congr_fun h0 ⟨s((4 : Fin 7), (6 : Fin 7)), hAdj (by decide)⟩
      | simpa [symEdgeStress_mk (by decide : (5 : Fin 7) < 6) (hAdj (by decide)), w, fig9Weights]
          using congr_fun h0 ⟨s((5 : Fin 7), (6 : Fin 7)), hAdj (by decide)⟩
  · calc _ = (w01 • (p 0 - p 1) + w12 • (p 2 - p 1)) + (w02 • (p 0 - p 2) + w12 • (p 1 - p 2)) +
          ((w03 • (p 0 - p 3) + w34 • (p 4 - p 3)) + (w04 • (p 0 - p 4) + w34 • (p 3 - p 4))) := by
          simp only [w, fig9Weights]; module
      _ = 0 := by rw [hw1, hw2, hw3, hw4, ← add_assoc, hF_sum]
  · calc _ = -(w01 • (p 0 - p 1) + w12 • (p 2 - p 1) - F₁) := by simp [w, fig9Weights, F₁]; module
      _ = 0 := by rw [hw1, sub_self, neg_zero]
  · calc _ = -(w02 • (p 0 - p 2) + w12 • (p 1 - p 2) - F₂) := by simp [w, fig9Weights, F₂]; module
      _ = 0 := by rw [hw2, sub_self, neg_zero]
  · calc _ = -(w03 • (p 0 - p 3) + w34 • (p 4 - p 3) - F₃) := by simp [w, fig9Weights, F₃]; module
      _ = 0 := by rw [hw3, sub_self, neg_zero]
  · calc _ = -(w04 • (p 0 - p 4) + w34 • (p 3 - p 4) - F₄) := by simp [w, fig9Weights, F₄]; module
      _ = 0 := by rw [hw4, sub_self, neg_zero]
  · simpa [w, fig9Weights] using hr5
  · simpa [w, fig9Weights] using hr6

/-- Whenever a planar realization of `fig9Graph` satisfies the pure condition, both `selfStressDim`
and `mechanismDim` are at least `1`. -/
theorem fig9_dim_ge_one_of_pureCondition {p : Fin 7 → Plane}
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (a c : Plane)
    (ha15 : Collinear ℝ ({a, p 1, p 5} : Set Plane))
    (ha26 : Collinear ℝ ({a, p 2, p 6} : Set Plane))
    (hc35 : Collinear ℝ ({c, p 3, p 5} : Set Plane))
    (hc46 : Collinear ℝ ({c, p 4, p 6} : Set Plane))
    (hac0 : Collinear ℝ ({a, p 0, c} : Set Plane)) :
    1 ≤ selfStressDim fig9Graph p ∧ 1 ≤ mechanismDim fig9Graph p := by
  obtain ⟨ω, hne, hω⟩ := fig9_exists_nonzero_selfStress_of_pureCondition p a c
    ha15 ha26 hc35 hc46 hac0
  have hs : 1 ≤ selfStressDim fig9Graph p := by
    rw [selfStressDim_def]
    exact one_le_finrank_of_ne_zero (selfStressSubmodule fig9Graph p)
      (mem_selfStressSubmodule_iff.mpr hω) hne
  have hk : freedomNumber fig9Graph = 0 :=
    (freedomNumber_of_edges fig9Edges (by decide)).trans (by decide)
  have hm := maxwell_rule fig9Graph hspan; rw [hk] at hm; exact ⟨hs, by omega⟩

private def fig9Int : Fin 7 → ℤ × ℤ :=
  ![(0, 24), (-24, 8), (-12, 9), (24, 8), (12, 9), (0, 0), (0, 6)]

/-- Rational planar realization of Figure 9 (``) satisfying the pure condition
with $a = (-6, 2), b = (0, 2), c = (6, 2)$. -/
noncomputable def fig9Config : Fin 7 → Plane := fun i ↦ ratPoint (ratScaled 12 (fig9Int i))

/-- $\mathcal{C}_s$ vertex permutation action on Figure 9. -/
@[instance_reducible]
def fig9MulAction : MulAction (DihedralGroup 1) (Fin 7) :=
  csMulActionOfSwap ![0, 3, 4, 1, 2, 5, 6] (by decide)

section Fig9Proofs
attribute [local instance] fig9MulAction

/-- The Figure-9 witness is a valid non-crossing planar framework. -/
theorem fig9_isPlanarFramework : IsPlanarFramework fig9Graph fig9Config :=
  isPlanar_of_checkEdgesInt fig9Edges (by decide) (by decide) fig9Int (i₀ := 0) (i₁ := 1)
    (i₂ := 3) (by decide)

/-- The Figure-9 witness has $\mathcal{C}_s$ graph symmetry. -/
theorem fig9_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 1) fig9Graph :=
  isGraphSymmetry_csOfSwap fig9Edges (by decide) ![0, 3, 4, 1, 2, 5, 6] (by decide) (by decide)

/-- The Figure-9 witness is $\mathcal{C}_s$-equivariant under `dihedralPlaneRep 1`. -/
theorem fig9_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 1) fig9Config :=
  isEquivariant_csOfSwap 12 fig9Int ![0, 3, 4, 1, 2, 5, 6] (by decide) (by decide)

/-- Explicit nonzero fully-symmetric ($A'$) self-stress on the Figure-9 witness. -/
def fig9Stress : fig9Graph.edgeSet → ℝ :=
  symEdgeStress fig9Graph (fig9Weights 15 (-16) 15 (-16) (-72) (-72) 21 (-56) 21 (-56) (-56))

/-- Explicit nonzero fully-symmetric ($A'$) velocity assignment on the Figure-9 witness. -/
noncomputable def fig9Mech : Fin 7 → Plane :=
  ![!₂[(0 : ℝ), 0], !₂[(16 : ℝ), -24], !₂[(15 : ℝ), -12], !₂[(-16 : ℝ), -24],
    !₂[(-15 : ℝ), -12], !₂[(0 : ℝ), -72], !₂[(0 : ℝ), -72]]

/-- **Figure 9 (``, lines 1811, 1861)**: $k = 0$, $e_\sigma = 1$, zero
symmetry-detected multiplicities, yet at least one $A'$-symmetric self-stress, one $A'$-symmetric
mechanism (witnessed explicitly by `fig9Mech`), and non-isostaticity. -/
theorem fig9_stress_and_mechanism :
    freedomNumber fig9Graph = 0 ∧ fixedEdgeCount fig9_isGraphSymmetry csMirror = 1 ∧
      charCoeff (fun g ↦
        (mechanismRep fig9_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig9_isEquivariantConfig).character g -
        (selfStressRep fig9_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig9_isEquivariantConfig).character g) csCharAp = 0 ∧
      charCoeff (fun g ↦
        (mechanismRep fig9_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig9_isEquivariantConfig).character g -
        (selfStressRep fig9_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig9_isEquivariantConfig).character g) csCharApp = 0 ∧
      1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig9Graph fig9Config ⊓
        isotypicSubmodule (edgePermRep fig9_isGraphSymmetry) 1 csCharAp) ∧
      1 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep fig9_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig9_isEquivariantConfig) 1 csCharAp) ∧
      (fig9Mech ∈ infinitesimalFlexSubmodule fig9Graph fig9Config ∧
        velocityRep (Fin 7) (dihedralPlaneRep 1) csMirror fig9Mech = fig9Mech ∧
        fig9Mech ∉ trivialFlexSubmodule fig9Config) ∧
      ¬ IsIsostatic fig9Graph fig9Config := by
  obtain ⟨_, hfr, hfx⟩ := card_and_fixed_of_edges fig9Edges (by decide) fig9_isGraphSymmetry
    csMirror
  have hk : freedomNumber fig9Graph = 0 := hfr.trans (by decide)
  have he : fixedEdgeCount fig9_isGraphSymmetry csMirror = 1 :=
    hfx.trans (by simp only [csMirror_smul_ofSwap ![0, 3, 4, 1, 2, 5, 6] (by decide)]; decide)
  have hobs := cs_obs_three_eq_one fig9_isGraphSymmetry fig9_isEquivariantConfig
    fig9_isPlanarFramework.affineSpan_eq_top hk he
  have hs_mem : fig9Stress ∈ selfStressSubmodule fig9Graph fig9Config := by
    rw [mem_selfStressSubmodule_iff]
    refine fig9_isSelfStress_of_weights fig9Config _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
        norm_num [fig9Weights, fig9Config, ratScaled, fig9Int])
  have hs_ap : fig9Stress ∈ isotypicSubmodule (edgePermRep fig9_isGraphSymmetry) 1 csCharAp := by
    rw [mem_isotypicSubmodule_csCharAp_iff]; intro ⟨e, he_mem⟩
    induction e using Sym2.ind with | _ u v =>
      rw [smulEdge_mk]; simp only [fig9Stress, symEdgeStress, Sym2.lift_mk]
      rw [csMirror_smul_ofSwap ![0, 3, 4, 1, 2, 5, 6] (by decide),
        csMirror_smul_ofSwap ![0, 3, 4, 1, 2, 5, 6] (by decide)]
      dsimp only [fig9Graph] at he_mem; rw [SimpleGraph.mem_edgeSet, graphOfBoolAdj_adj] at he_mem
      fin_cases u <;> fin_cases v <;>
        first | (exfalso; revert he_mem; decide) | simp [fig9Weights]
  have hs_ne : fig9Stress ≠ 0 := fun h0 ↦ by
    have he56 : s((5 : Fin 7), (6 : Fin 7)) ∈ fig9Graph.edgeSet :=
      mem_edgeSet_of_adjOfEdges (by decide) (by decide)
    have h := congr_fun h0 ⟨s((5 : Fin 7), (6 : Fin 7)), he56⟩
    simp [fig9Stress, symEdgeStress_mk (by decide : (5 : Fin 7) < 6) he56, fig9Weights] at h
  have hs1 := one_le_finrank_of_ne_zero _ (Submodule.mem_inf.mpr ⟨hs_mem, hs_ap⟩) hs_ne
  have hm_ap : 1 ≤ Module.finrank ℝ (isotypicSubmodule
      (mechanismRep fig9_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
        fig9_isEquivariantConfig) 1 csCharAp) := by
    have hdiff := cs_finrank_sub_csCharAp_int fig9_isGraphSymmetry fig9_isEquivariantConfig
      fig9_isPlanarFramework.affineSpan_eq_top
    rw [hk, he] at hdiff; omega
  have hker : fig9Mech ∈ infinitesimalFlexSubmodule fig9Graph fig9Config := by
    rw [← ker_rigidityOp, LinearMap.mem_ker]
    refine rigidityOp_eq_zero_of_edges fig9Edges (by decide) (by decide) fig9Int fig9Mech
      fun e he_mem ↦ ?_
    simp only [fig9Edges, List.mem_cons, List.not_mem_nil, or_false] at he_mem
    rcases he_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [fig9Int, fig9Mech]
  have hfix : velocityRep (Fin 7) (dihedralPlaneRep 1) csMirror fig9Mech = fig9Mech := by
    ext i c; rw [velocityRep_apply, dihedralPlaneRep_one_csMirror]
    have hinv : csMirror⁻¹ • i = ![0, 3, 4, 1, 2, 5, 6] i := by
      rw [csMirror_inv, csMirror_smul_ofSwap ![0, 3, 4, 1, 2, 5, 6] (by decide)]
    rw [hinv]; fin_cases i <;>
      (rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp [fig9Mech])
  have hntriv : fig9Mech ∉ trivialFlexSubmodule fig9Config := by
    intro ⟨v, hv, hv_eq⟩
    obtain ⟨A, _, b, hvb⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
    have hpt : ∀ i : Fin 7, fig9Mech i = A (fig9Config i) + b := fun i ↦ by
      simpa [restrictToConfig_apply, hvb] using (congr_fun hv_eq i).symm
    have hb : b = -A (fig9Config 0) := by
      have h := hpt 0
      have h0' : fig9Mech 0 = 0 := by
        ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
          simp [fig9Mech]
      rw [h0'] at h; exact eq_neg_of_add_eq_zero_right h.symm
    have hlin : ∀ i : Fin 7, fig9Mech i = A (fig9Config i - fig9Config 0) := fun i ↦ by
      rw [hpt i, hb, map_sub]; abel
    have hcol : (3 : ℝ) • (fig9Config 5 - fig9Config 0) =
        (4 : ℝ) • (fig9Config 6 - fig9Config 0) := by
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
        norm_num [fig9Config, ratScaled, fig9Int]
    have hmeq := congr_arg A hcol; rw [map_smul, map_smul, ← hlin 5, ← hlin 6] at hmeq
    have hc1 := congr_arg (· 1) hmeq; norm_num [fig9Mech] at hc1
  refine ⟨hk, he, hobs.1, hobs.2, hs1, hm_ap, ⟨hker, hfix, hntriv⟩, fun hiso ↦ ?_⟩
  rw [isIsostatic_iff, selfStressDim_def] at hiso
  have := one_le_finrank_of_ne_zero _ hs_mem hs_ne; omega

end Fig9Proofs

end PureConditionFigure9

end Papers.arxiv_2108_06620
