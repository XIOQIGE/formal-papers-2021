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

public import Papers.arxiv_2102_12815.Hypercubes

/-!
# Connectedness and Diameter Bounds for Hyperrectangles

This module formalizes Proposition 5.3 (`\label{prop:HyperrectangleDiamBound}`) of Remie Janssen
and Leonie van Steijn, "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets"
(`arXiv:2102.12815`), building on Proposition 5.1 and Lemma 5.2 in
`Papers.«arxiv-2102.12815».Hypercubes`:

- `hyperrectangle_connected_iff`: for `d ≥ 2` and `∀ i, 0 < l i`, `(unitDistGraph _).induce
  (hyperrectangle l)` is connected if and only if `2 ≤ ‖l‖`.
- `hyperrectangle_critical_diam_bound`: when `‖l‖ = 2` and `∅ ≠ I ≠ Finset.univ`,
  `diam(G[R^d(l)]) ≤ diam(G[R^2(l₁', l₂')]) + 2`.
- `hypercube_critical_diam_le_ten`: independent `diam(G[C^d(2 / √d)]) ≤ 10` corollary.

## Main declarations

- `Papers.«arxiv-2102.12815».hyperrectangle_connected_iff`
- `Papers.«arxiv-2102.12815».hyperrectangle_critical_diam_bound`
- `Papers.«arxiv-2102.12815».hypercube_critical_diam_le_ten`

## Source correspondence

- Proposition 5.3 (`\label{prop:HyperrectangleDiamBound}`): `hyperrectangle_connected_iff`,
  `hyperrectangle_critical_diam_bound`, `hypercube_critical_diam_le_ten`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph
open scoped ENNReal Pointwise RealInnerProductSpace

private lemma finset_sum_euclidean_apply {d : ℕ} (s : Finset (Fin d))
    (g : Fin d → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ x ∈ s, g x) i = ∑ x ∈ s, g x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma continuous_finset_sum_euclidean {α : Type*} [TopologicalSpace α] {d : ℕ}
    (s : Finset (Fin d)) (g : Fin d → α → EuclideanSpace ℝ (Fin d))
    (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun t ↦ ∑ i ∈ s, g i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma diam_le_of_ediam_le {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (h : G.ediam ≤ k) : G.diam ≤ k := by
  rw [SimpleGraph.diam]
  rcases he : G.ediam with _ | n
  · rw [he] at h; cases h
  · rw [he] at h; exact WithTop.coe_le_coe.1 h

/-! ### Proposition 5.3: Hyperrectangles (`prop:HyperrectangleDiamBound`) -/

/-- **Proposition 5.3 (`\label{prop:HyperrectangleDiamBound}`, connectedness)**: for `d ≥ 2` and a
vector of positive side lengths `l : EuclideanSpace ℝ (Fin d)`, the induced unit-distance
subgraph of `hyperrectangle l` is connected if and only if `2 ≤ ‖l‖`. -/
theorem hyperrectangle_connected_iff {d : ℕ} (hd : 2 ≤ d) {l : EuclideanSpace ℝ (Fin d)}
    (hl : ∀ i, 0 < l i) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce (hyperrectangle l)).Connected ↔
      2 ≤ ‖l‖ := by
  rw [isClosed_convex_connected_iff (hyperrectangle_nonempty fun i ↦ (hl i).le)
    (isClosed_hyperrectangle l) (convex_hyperrectangle l),
    enclosingERadius_hyperrectangle fun i ↦ (hl i).le]
  have hnorm_pos : 0 < ‖l‖ := by
    rw [norm_pos_iff]
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, by omega⟩) h0
    simp at this
    linarith [hl ⟨0, by omega⟩]
  have hne0 : ENNReal.ofReal (‖l‖ / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hnorm_pos)).ne'
  simp only [hne0, false_or, not_collinear_hyperrectangle hd hl, ENNReal.one_le_ofReal,
    not_false_eq_true, and_true]
  constructor <;> intro h <;> linarith

/-- **Proposition 5.3 (`\label{prop:HyperrectangleDiamBound}`, critical diameter bound)**: if
`‖l‖ = 2` (`0 < l i` for all `i`) and `I : Finset (Fin d)` is a nonempty proper subset of
coordinates, then setting `l₁' = √(∑ i ∈ I, l i ^ 2)` and `l₂' = √(∑ i ∉ I, l i ^ 2)`, the graph
diameter of `(unitDistGraph _).induce (hyperrectangle l)` is bounded by
`diam((unitDistGraph _).induce (planarRectangle l₁' l₂')) + 2`. -/
theorem hyperrectangle_critical_diam_bound {d : ℕ} {l : EuclideanSpace ℝ (Fin d)}
    (hl : ∀ i, 0 < l i) (hdiag : ‖l‖ = 2) {I : Finset (Fin d)}
    (hI_ne : I.Nonempty) (hI_proper : I ≠ Finset.univ) :
    let l₁' := Real.sqrt (∑ i ∈ I, l i ^ 2)
    let l₂' := Real.sqrt (∑ i ∈ Iᶜ, l i ^ 2)
    ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce (hyperrectangle l)).diam ≤
      ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁' l₂')).diam + 2 := by
  intro l₁' l₂'
  have hIc_ne : Iᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
    exact hI_proper
  have hl₁'_pos : 0 < l₁' :=
    Real.sqrt_pos.2 (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hl i)) hI_ne)
  have hl₂'_pos : 0 < l₂' :=
    Real.sqrt_pos.2 (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hl i)) hIc_ne)
  have hl₁'_sq : l₁' ^ 2 = ∑ i ∈ I, l i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (l i))
  have hl₂'_sq : l₂' ^ 2 = ∑ i ∈ Iᶜ, l i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (l i))
  have hsum_split : l₁' ^ 2 + l₂' ^ 2 = 4 := by
    rw [hl₁'_sq, hl₂'_sq, Finset.sum_add_sum_compl]
    have hnorm_sq : ∑ i : Fin d, ‖l i‖ ^ 2 = ‖l‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs] at hnorm_sq
    nlinarith [hnorm_sq, hdiag]
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) := fun q ↦ WithLp.toLp 2 fun i ↦
    if i ∈ I then (q 0 / l₁') * l i else (q 1 / l₂') * l i
  have hφ_iso : Isometry φ := by
    rw [isometry_iff_dist_eq]
    intro p q
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Finset.sum_add_sum_compl I, Fin.sum_univ_two]
    have hI_sum : ∑ i ∈ I, ‖(φ p - φ q) i‖ ^ 2 = ‖(p - q) 0‖ ^ 2 := by
      have hterm : ∀ i ∈ I, ‖(φ p - φ q) i‖ ^ 2 = ((p 0 - q 0) / l₁') ^ 2 * l i ^ 2 := by
        intro i hi
        rw [Real.norm_eq_abs, sq_abs]
        simp only [PiLp.sub_apply, φ, hi, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hl₁'_sq, Real.norm_eq_abs, sq_abs]
      simp only [PiLp.sub_apply]
      field_simp
    have hIc_sum : ∑ i ∈ Iᶜ, ‖(φ p - φ q) i‖ ^ 2 = ‖(p - q) 1‖ ^ 2 := by
      have hterm : ∀ i ∈ Iᶜ, ‖(φ p - φ q) i‖ ^ 2 = ((p 1 - q 1) / l₂') ^ 2 * l i ^ 2 := by
        intro i hi
        rw [Finset.mem_compl] at hi
        rw [Real.norm_eq_abs, sq_abs]
        simp only [PiLp.sub_apply, φ, hi, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hl₂'_sq, Real.norm_eq_abs, sq_abs]
      simp only [PiLp.sub_apply]
      field_simp
    rw [hI_sum, hIc_sum]
  have hφ_maps : MapsTo φ (planarRectangle l₁' l₂') (hyperrectangle l) := by
    intro q hq i
    have hq0 := (mem_planarRectangle.1 hq).1
    have hq1 := (mem_planarRectangle.1 hq).2
    dsimp [φ]
    split_ifs
    · refine ⟨mul_nonneg (div_nonneg hq0.1 hl₁'_pos.le) (hl i).le, ?_⟩
      calc (q 0 / l₁') * l i ≤ 1 * l i :=
            mul_le_mul_of_nonneg_right ((div_le_one hl₁'_pos).2 hq0.2) (hl i).le
        _ = l i := one_mul _
    · refine ⟨mul_nonneg (div_nonneg hq1.1 hl₂'_pos.le) (hl i).le, ?_⟩
      calc (q 1 / l₂') * l i ≤ 1 * l i :=
            mul_le_mul_of_nonneg_right ((div_le_one hl₂'_pos).2 hq1.2) (hl i).le
        _ = l i := one_mul _
  have hφ_cont : Continuous φ := by
    have heq : φ = fun q : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin d,
          (if i ∈ I then (q 0 / l₁') * l i else (q 1 / l₂') * l i) •
            EuclideanSpace.single i 1 := by
      ext q i
      rw [finset_sum_euclidean_apply]
      simp only [φ, PiLp.smul_apply, smul_eq_mul]
      change (if i ∈ I then (q 0 / l₁') * l i else (q 1 / l₂') * l i) =
        ∑ x : Fin d, (if x ∈ I then (q 0 / l₁') * l x else (q 1 / l₂') * l x) *
          Pi.single (M := fun _ : Fin d ↦ ℝ) x 1 i
      simp [Pi.single_apply]
    rw [heq]
    refine continuous_finset_sum_euclidean _ _ fun i _ ↦ ?_
    split_ifs <;> fun_prop
  let GR := (unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁' l₂')
  let GH := (unitDistGraph (EuclideanSpace ℝ (Fin d))).induce (hyperrectangle l)
  have hGR_conn : GR.Connected := by
    have hpos2 : ∀ j : Fin 2, 0 < planarPoint l₁' l₂' j := fun j ↦ by fin_cases j <;> assumption
    dsimp only [GR]
    rw [planarRectangle_def, isClosed_convex_connected_iff
      (hyperrectangle_nonempty fun j ↦ (hpos2 j).le)
      (isClosed_hyperrectangle _) (convex_hyperrectangle _),
      enclosingERadius_hyperrectangle fun j ↦ (hpos2 j).le, norm_planarPoint, hsum_split]
    have h4 : Real.sqrt 4 = 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq zero_le_two]
    rw [h4]
    simp [not_collinear_hyperrectangle le_rfl hpos2]
  have hGR_fin : GR.ediam < ⊤ :=
    isClosed_convex_ediam_lt_top (isBounded_hyperrectangle _) (isClosed_hyperrectangle _)
      (convex_hyperrectangle _) hGR_conn
  have hbridge : ∀ x : hyperrectangle l, ∃ q : planarRectangle l₁' l₂',
      GH.Reachable ⟨φ q.1, hφ_maps q.2⟩ x ∧ GH.dist ⟨φ q.1, hφ_maps q.2⟩ x ≤ 1 := by
    intro x
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarPoint (t * l₁') (t * l₂')
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ planarRectangle l₁' l₂' := by
      intro t ht
      rw [mem_planarRectangle]
      simp only [γ, planarPoint_zero, planarPoint_one]
      exact ⟨⟨mul_nonneg ht.1 hl₁'_pos.le, by nlinarith [ht.2, hl₁'_pos]⟩,
        ⟨mul_nonneg ht.1 hl₂'_pos.le, by nlinarith [ht.2, hl₂'_pos]⟩⟩
    have hγ_cont : Continuous γ := by
      have heq : γ = fun t : ℝ ↦
          (t * l₁') • planarPoint 1 0 + (t * l₂') • planarPoint 0 1 := by
        ext t i; fin_cases i <;> simp [γ]
      rw [heq]; fun_prop
    have hφγ0 : φ (γ 0) = 0 := by
      ext i; dsimp [φ, γ]; split_ifs <;> simp
    have hφγ1 : φ (γ 1) = l := by
      ext i; dsimp [φ, γ]; split_ifs
      · simp only [one_mul, div_self hl₁'_pos.ne']
      · simp only [one_mul, div_self hl₂'_pos.ne']
    have hφγ_half : φ (γ (1 / 2)) = (1 / 2 : ℝ) • l := by
      ext i; dsimp [φ, γ]; split_ifs <;> field_simp
    have hx_norm_sq_le_inner : ‖x.1‖ ^ 2 ≤ ⟪l, x.1⟫ := by
      have h1 : ‖x.1‖ ^ 2 = ∑ i : Fin d, x.1 i ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      have h2 : ⟪l, x.1⟫ = ∑ i : Fin d, l i * x.1 i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      rw [h1, h2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hx0 := (x.2 i).1
      have hxl := (x.2 i).2
      nlinarith
    have hd_half : dist x.1 (φ (γ (1 / 2))) ≤ 1 := by
      rw [hφγ_half, dist_eq_norm]
      have hsq : ‖x.1 - (1 / 2 : ℝ) • l‖ ^ 2 ≤ 1 := by
        rw [@norm_sub_sq_real (EuclideanSpace ℝ (Fin d)), norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), inner_smul_right,
          real_inner_comm, hdiag]
        nlinarith
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq Real.sqrt_one
    rcases le_or_gt ⟪l, x.1⟫ 2 with hle2 | hgt2
    · have hd1 : 1 ≤ dist x.1 (φ (γ 1)) := by
        rw [hφγ1, dist_eq_norm]
        have hcs : ⟪l, x.1⟫ ≤ 2 * ‖x.1‖ := by
          have h := abs_real_inner_le_norm l x.1
          rw [hdiag] at h
          exact (le_abs_self _).trans h
        have hsq : 1 ≤ ‖x.1 - l‖ ^ 2 := by
          rw [@norm_sub_sq_real (EuclideanSpace ℝ (Fin d)), real_inner_comm, hdiag]
          nlinarith [sq_nonneg (‖x.1‖ - 1)]
        exact (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hsq)).trans_eq
          (Real.sqrt_sq (norm_nonneg _))
      obtain ⟨t, ht_mem, ht_dist⟩ :=
        intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (continuous_const.dist (hφ_cont.comp hγ_cont)).continuousOn ⟨hd_half, hd1⟩
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_mem.1], ht_mem.2⟩
      have hadj : GH.Adj ⟨φ (γ t), hφ_maps (hγ_mem t ht01)⟩ x := by
        change dist (φ (γ t)) x.1 = 1; rwa [_root_.dist_comm]
      exact ⟨⟨γ t, hγ_mem t ht01⟩, Adj.reachable hadj, (GH.dist_eq_one_iff_adj.2 hadj).le⟩
    · have hd0 : 1 ≤ dist x.1 (φ (γ 0)) := by
        rw [hφγ0, dist_zero_right]
        have hcs := abs_real_inner_le_norm l x.1
        rw [hdiag] at hcs
        have habs : 2 < |⟪l, x.1⟫| := lt_of_lt_of_le hgt2 (le_abs_self _)
        linarith
      obtain ⟨t, ht_mem, ht_dist⟩ :=
        intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (continuous_const.dist (hφ_cont.comp hγ_cont)).continuousOn ⟨hd_half, hd0⟩
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht_mem.1, by linarith [ht_mem.2]⟩
      have hadj : GH.Adj ⟨φ (γ t), hφ_maps (hγ_mem t ht01)⟩ x := by
        change dist (φ (γ t)) x.1 = 1; rwa [_root_.dist_comm]
      exact ⟨⟨γ t, hγ_mem t ht01⟩, Adj.reachable hadj, (GH.dist_eq_one_iff_adj.2 hadj).le⟩
  have hediam_le : GH.ediam ≤ (GR.diam + 2 : ℕ) := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    obtain ⟨qu, hru, hdu⟩ := hbridge u
    obtain ⟨qv, hrv, hdv⟩ := hbridge v
    have hreach_q := unitDistInduce_reachable_of_isometry hφ_iso hφ_maps (hGR_conn qu qv)
    have hdist_q := unitDistInduce_dist_le_of_isometry hφ_iso hφ_maps (hGR_conn qu qv)
    dsimp only [GR, GH] at *
    have hGR_dist_le :
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁' l₂')).dist qu qv ≤
          ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁' l₂')).diam := by
      have hle : (((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce
            (planarRectangle l₁' l₂')).dist qu qv : ℕ∞) ≤
          ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁' l₂')).ediam := by
        rw [(hGR_conn qu qv).coe_dist_eq_edist]
        exact le_iSup_of_le qu (le_iSup _ qv)
      rw [SimpleGraph.diam]
      rcases he :
          ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁' l₂')).ediam
          with _ | m
      · rw [he] at hGR_fin; exact (lt_irrefl _ hGR_fin).elim
      · rw [he] at hle; exact WithTop.coe_le_coe.1 hle
    have htri1 := hru.symm.dist_triangle_left v
    have htri2 := hreach_q.dist_triangle_left v
    have hcomm_u :
        ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce (hyperrectangle l)).dist u
            ⟨φ qu.1, hφ_maps qu.2⟩ =
          ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce (hyperrectangle l)).dist
            ⟨φ qu.1, hφ_maps qu.2⟩ u :=
      SimpleGraph.dist_comm
    have hreach_uv :
        ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce (hyperrectangle l)).Reachable u v :=
      (hru.symm.trans hreach_q).trans hrv
    rw [← hreach_uv.coe_dist_eq_edist]
    exact_mod_cast (by omega :
      ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce (hyperrectangle l)).dist u v ≤
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁' l₂')).diam + 2)
  exact diam_le_of_ediam_le GH (GR.diam + 2) hediam_le

/-- Corollary of Proposition 5.3 and Lemma 5.2: whenever a bipartition `I ⊔ Iᶜ` of `Fin d`
satisfies `1 ≤ ∑ i ∈ I, (2 / Real.sqrt d) ^ 2` and `1 ≤ ∑ i ∈ Iᶜ, (2 / Real.sqrt d) ^ 2` (for
example `I = {0}ᶜ` for `2 ≤ d ≤ 4`, or any half-sized subset for even `d ≥ 2`), Proposition 5.3
and Lemma 5.2 yield `diam ≤ 8 + 2 = 10` independently of Proposition 5.1. -/
theorem hypercube_critical_diam_le_ten_of_balanced_partition {d : ℕ} (hd : 2 ≤ d)
    {I : Finset (Fin d)} (hI_ne : I.Nonempty) (hI_proper : I ≠ Finset.univ)
    (hI_bal : 1 ≤ ∑ _ ∈ I, (2 / Real.sqrt d) ^ 2)
    (hIc_bal : 1 ≤ ∑ _ ∈ Iᶜ, (2 / Real.sqrt d) ^ 2) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce
      (hypercube d (2 / Real.sqrt d))).diam ≤ 10 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
  have hsqrt_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  set l : ℝ := 2 / Real.sqrt d
  have hl_pos : 0 < l := div_pos zero_lt_two hsqrt_pos
  let vecL : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ l
  have hvecL_pos : ∀ i, 0 < vecL i := fun _ ↦ hl_pos
  have hnorm_vecL : ‖vecL‖ = 2 := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq zero_le_two]
    congr 1
    simp only [vecL, Real.norm_of_nonneg hl_pos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [l]
    field_simp
    exact hsqrt_sq.symm
  have hbound := hyperrectangle_critical_diam_bound hvecL_pos hnorm_vecL hI_ne hI_proper
  dsimp only at hbound
  set l₁' := Real.sqrt (∑ i ∈ I, vecL i ^ 2)
  set l₂' := Real.sqrt (∑ i ∈ Iᶜ, vecL i ^ 2)
  have hl₁'_ge1 : 1 ≤ l₁' := Real.le_sqrt_of_sq_le (by simpa [vecL, l] using hI_bal)
  have hl₂'_ge1 : 1 ≤ l₂' := Real.le_sqrt_of_sq_le (by simpa [vecL, l] using hIc_bal)
  have hdiag' : Real.sqrt (l₁' ^ 2 + l₂' ^ 2) = 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (vecL _)),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (vecL _)),
      Finset.sum_add_sum_compl]
    have hnorm_sq : ∑ i : Fin d, ‖vecL i‖ ^ 2 = ‖vecL‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs] at hnorm_sq
    rw [hnorm_sq, hnorm_vecL]
    exact Real.sqrt_sq zero_le_two
  rcases le_total l₂' l₁' with h21 | h12
  · have hrect := planarRectangle_critical_diam_bound (zero_lt_one.trans_le hl₂'_ge1) h21 hdiag'
    simp only [hl₂'_ge1, ↓reduceIte] at hrect
    exact hbound.trans (by omega)
  · have hdiag'' : Real.sqrt (l₂' ^ 2 + l₁' ^ 2) = 2 := by rwa [add_comm]
    have hrect := planarRectangle_critical_diam_bound (zero_lt_one.trans_le hl₁'_ge1) h12 hdiag''
    simp only [hl₁'_ge1, ↓reduceIte] at hrect
    let σ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun q ↦ planarPoint (q 1) (q 0)
        invFun := fun q ↦ planarPoint (q 1) (q 0)
        left_inv := fun q ↦ by ext i; dsimp only; fin_cases i <;> rfl
        right_inv := fun q ↦ by ext i; dsimp only; fin_cases i <;> rfl
        isometry_toFun := by
          rw [isometry_iff_dist_eq]; intro p q
          have hp : p = planarPoint (p 0) (p 1) := by ext i; fin_cases i <;> rfl
          have hq : q = planarPoint (q 0) (q 1) := by ext i; fin_cases i <;> rfl
          conv_rhs => rw [hp, hq]
          rw [dist_planarPoint, dist_planarPoint]; congr 1; ring }
    have hσ_img : σ '' planarRectangle l₁' l₂' = planarRectangle l₂' l₁' := by
      ext q
      simp only [mem_image, mem_planarRectangle, σ]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hp.2, hp.1⟩
      · intro hq
        refine ⟨planarPoint (q 1) (q 0), ⟨hq.2, hq.1⟩, ?_⟩
        ext i; dsimp only; fin_cases i <;> rfl
    have hdiam_eq :
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁' l₂')).diam =
          ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₂' l₁')).diam := by
      rw [← hσ_img]
      exact (unitDistInduceIso_diam σ (planarRectangle l₁' l₂')).symm
    rw [hdiam_eq] at hbound
    exact hbound.trans (by omega)

/-- For all `d ≥ 2`, the critical hypercube `hypercube d (2 / Real.sqrt d)` has graph diameter
at most `10`. -/
theorem hypercube_critical_diam_le_ten {d : ℕ} (hd : 2 ≤ d) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce
      (hypercube d (2 / Real.sqrt d))).diam ≤ 10 :=
  (hypercube_critical_diam_le_eight hd).2.trans (by omega)

end Papers.arxiv_2102_12815
