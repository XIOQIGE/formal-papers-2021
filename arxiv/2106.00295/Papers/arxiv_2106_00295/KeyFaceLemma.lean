module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Zhu, "On the Polyhedrality of the
   Chvatal-Gomory Closure", arXiv:2106.00295v1, https://arxiv.org/abs/2106.00295. Original paper
   copyright (c) 2021 Haoran Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2106_00295.StickyFace

import Papers.arxiv_2106_00295.Kronecker

/-!
# Key Supporting-Face Neighborhood Lemma and Affine-Span Trapping

Local neighborhood validity of finitely many Chvátal–Gomory cuts around a supporting face whose
Chvátal–Gomory closure is finitely generated, together with Kronecker Diophantine trapping of
finitely many Chvátal–Gomory cuts inside constant hyperplanes and the affine span of a nonempty
Motzkin-decomposable set with rational polyhedral recession cone, formalized in Lean with standard
axioms for `arXiv:2106.00295v1`.

## Main declarations

- `exists_cg_polyhedron_valid_nhds_of_piFace`: for a Motzkin-decomposable set `K` with rational
  polyhedral recession cone and a supporting face `piFace K π` whose Chvátal–Gomory closure is
  finitely generated, there exist a finite family `F_π` of Chvátal–Gomory cuts of `K` and a
  radius `ε_π > 0` such that `supportFun (⋂ f ∈ F_π, cgHalfspace K f) π' ≤ supportFun K π'` for
  all `π'` within `ε_π` of `π`.
- `exists_cg_polyhedron_pointwise_valid_nhds_of_piFace`: pointwise and `IsValidInequality`
  corollaries on `⋂ f ∈ F_π, cgHalfspace K f` for perturbed directions `π'` near `π`.
- `exists_finset_cgHalfspace_subset_halfspace_of_inner_eq`,
  `exists_finset_cgHalfspace_subset_hyperplane_of_inner_eq`: Kronecker Diophantine trapping of
  finitely many Chvátal–Gomory cuts inside supporting half-spaces and hyperplanes on which `K` is
  constant.
- `exists_finset_cgHalfspace_subset_affineSpan`: for any nonempty Motzkin-decomposable set `K`
  with rational polyhedral recession cone, finitely many Chvátal–Gomory cuts of `K` cut out a
  polyhedron contained in `affineSpan ℝ K`.

## Source correspondence

Corresponds to `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`),
Section 4.1:
- `` (lines 772–864) — `exists_cg_polyhedron_valid_nhds_of_piFace`,
  `exists_cg_polyhedron_pointwise_valid_nhds_of_piFace`.
- Lower-dimensional affine-span reduction for ``
  (lines 869–881) — `exists_finset_cgHalfspace_subset_halfspace_of_inner_eq`,
  `exists_finset_cgHalfspace_subset_hyperplane_of_inner_eq`,
  `exists_finset_cgHalfspace_subset_affineSpan`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Affine Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2106_00295

/-! ### 1. Scaling, `EReal`, Motzkin decomposition, and Kronecker simplex helpers -/

private lemma ereal_coe_mul_le_mul_of_pos {t : ℝ} (ht : 0 < t) {a b : EReal} (hab : a ≤ b) :
    (t : EReal) * a ≤ (t : EReal) * b := by
  induction a with
  | bot => simp [EReal.coe_mul_bot_of_pos ht]
  | coe a =>
    induction b with
    | bot => exact absurd hab (EReal.bot_lt_coe a).not_ge
    | coe b =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) ht.le
    | top => simp [EReal.coe_mul_top_of_pos ht]
  | top => have hb : b = ⊤ := top_le_iff.mp hab; subst hb; rfl

private lemma ereal_coe_mul_inj_of_pos {t : ℝ} (ht : 0 < t) {a b : EReal} :
    (t : EReal) * a = (t : EReal) * b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := congrArg (((t⁻¹ : ℝ) : EReal) * ·) h
  simpa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne'] using h1

private lemma piFace_smul_of_pos {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    {t : ℝ} (ht : 0 < t) (c : EuclideanSpace ℝ (Fin n)) :
    piFace K (t • c) = piFace K c := by
  ext x
  simp only [mem_piFace_iff, real_inner_smul_left, EReal.coe_mul, supportFun_smul_of_pos K ht c,
    ereal_coe_mul_inj_of_pos ht]

private lemma exists_pos_mul_eq_intCast (π₀ : ℝ) :
    ∃ (κ : ℝ) (α₀ : ℤ), 0 < κ ∧ κ * π₀ = (α₀ : ℝ) := by
  rcases lt_trichotomy π₀ 0 with hneg | rfl | hpos
  · have hpos' : 0 < -π₀ := neg_pos.mpr hneg
    refine ⟨(-π₀)⁻¹, -1, inv_pos.mpr hpos', ?_⟩
    have hmul : (-π₀)⁻¹ * (-π₀) = 1 := inv_mul_cancel₀ hpos'.ne'
    push_cast; linarith
  · exact ⟨1, 0, zero_lt_one, by simp⟩
  · exact ⟨π₀⁻¹, 1, inv_pos.mpr hpos, by simp [inv_mul_cancel₀ hpos.ne']⟩

private lemma unpack_motzkin_int_rays {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsMotzkinDecomposable K) (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K))
    (hne : K.Nonempty) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin n))) (R : Finset (EuclideanSpace ℝ (Fin n))) (u : ℝ),
      IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧
      (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ intPointsEuc n ∧
      PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) = Set.recessionCone ℝ K ∧
      K = C + (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) ∧
      1 ≤ u ∧ ∀ y ∈ C, ‖y‖ ≤ u := by
  obtain ⟨C, D, hC_comp, hC_conv, hD_closed, hK_CD⟩ := hK
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨c₀, hc₀, _, _, _⟩ := Set.mem_add.mp (hK_CD ▸ hx₀)
  have hD_eq : (D : Set (EuclideanSpace ℝ (Fin n))) = Set.recessionCone ℝ K := by
    rw [hK_CD, recessionCone_compact_add_closedCone hC_comp ⟨c₀, hc₀⟩ hD_closed]
  obtain ⟨R, hR_int, hR_hull⟩ := isRationalPolyhedralCone_iff_int_generators.mp hrec
  have hK_eq : K = C + (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hK_CD, hD_eq, congrArg SetLike.coe hR_hull.symm]
  have hbdd : BddAbove (norm '' C) := (hC_comp.image continuous_norm).bddAbove
  refine ⟨C, R, max 1 (sSup (norm '' C)), hC_comp, hC_conv, ⟨c₀, hc₀⟩, hR_int, hR_hull, hK_eq,
    le_max_left _ _, fun y hy ↦ (le_csSup hbdd ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩

private lemma inner_eq_zero_of_mem_ratAnnihilator_of_hull {n : ℕ}
    {R₀ : Finset (EuclideanSpace ℝ (Fin n))} {α : EuclideanSpace ℝ (Fin n)}
    (hR₀_rat : (R₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ratPointsEuc n)
    (hα_orth : ∀ r ∈ R₀, ⟪α, r⟫_ℝ = 0) {v d : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ ratAnnihilatorSubspace α)
    (hd : d ∈ PointedCone.hull ℝ (R₀ : Set (EuclideanSpace ℝ (Fin n)))) :
    ⟪v, d⟫_ℝ = 0 := by
  have hrat_fn : ∀ r ∈ (R₀ : Set (EuclideanSpace ℝ (Fin n))),
      ∃ q : Fin n → ℚ, r = WithLp.toLp 2 (fun j ↦ (q j : ℝ)) := fun r hr ↦ by
    obtain ⟨q, rfl⟩ := hR₀_rat hr; exact ⟨q, rfl⟩
  have hL_rat : IsRationalSubspace (Submodule.span ℝ (R₀ : Set (EuclideanSpace ℝ (Fin n))))ᗮ :=
    isRationalSubspace_span_orthogonal_of_rat R₀.finite_toSet hrat_fn
  have hα_mem : α ∈ (Submodule.span ℝ (R₀ : Set (EuclideanSpace ℝ (Fin n))))ᗮ := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem r hr => rw [real_inner_comm]; exact hα_orth r hr
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hv_orth := ratAnnihilatorSubspace_le_of_isRationalSubspace hL_rat hα_mem hv
  induction hd using Submodule.span_induction with
  | mem r hr => rw [real_inner_comm]; exact hv_orth r (Submodule.subset_span hr)
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [← Nonneg.coe_smul, real_inner_smul_right, hx, mul_zero]

private lemma kronecker_comb_sum_props {n k : ℕ} {α : EuclideanSpace ℝ (Fin n)}
    {c : Fin (k + 1) → Fin n → ℤ} {m : Fin (k + 1) → ℕ} {w : Fin (k + 1) → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hm_pos : ∀ i, 0 < m i)
    (hcomb : ∑ i, w i • (intVec (c i) - (m i : ℝ) • α) = 0) :
    1 ≤ ∑ i, w i * (m i : ℝ) ∧ ∑ i, w i • intVec (c i) = (∑ i, w i * (m i : ℝ)) • α := by
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = ∑ i, w i * 1 := by simp [hw_sum]
      _ ≤ ∑ i, w i * (m i : ℝ) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by exact_mod_cast hm_pos i) (hw_nn i)
  · have hsplit : ∑ i, w i • intVec (c i) - (∑ i, w i * (m i : ℝ)) • α =
        ∑ i, w i • (intVec (c i) - (m i : ℝ) • α) := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub, smul_smul]
    exact sub_eq_zero.mp (hsplit.trans hcomb)

/-! ### 2. Auxiliary steps for the supporting-face Chvátal–Gomory neighborhood lemma -/

private lemma exists_augmented_face_cg_generators {n : ℕ}
    {K F C : Set (EuclideanSpace ℝ (Fin n))} {R₀ : Finset (EuclideanSpace ℝ (Fin n))} {u : ℝ}
    (hF_ne : F.Nonempty)
    (hF_decomp : F = (F ∩ C) +
      (PointedCone.hull ℝ (R₀ : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))))
    (hR₀_int : (R₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ intPointsEuc n)
    (hR₀_rec : (PointedCone.hull ℝ (R₀ : Set (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.recessionCone ℝ K)
    (hC_norm : ∀ y ∈ C, ‖y‖ ≤ u) (hF_fg : IsCGFinitelyGenerated F) :
    ∃ (G : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℝ),
      (0 : Fin n → ℤ) ∈ G ∧ b 0 = 0 ∧
      (∀ g ∈ G, supportFun F (intVec g) = (b g : EReal)) ∧
      cgClosure F = ⋂ g ∈ G, {x | ⟪intVec g, x⟫_ℝ ≤ (⌊b g⌋ : ℝ)} ∧
      ∀ r : EuclideanSpace ℝ (Fin n),
        (∀ g ∈ G, ⟪intVec g, r⟫_ℝ ≤ 0) → r ∈ Set.recessionCone ℝ K := by
  classical
  have hR₀_cone : IsRationalPolyhedralCone (PointedCone.hull ℝ (R₀ : Set _)) :=
    ⟨R₀, hR₀_int.trans (intPointsEuc_subset_ratPointsEuc n), rfl⟩
  obtain ⟨s, H, hH_eq⟩ := isRationalPolyhedralCone_iff_exists_int_halfspaces.mp hR₀_cone
  obtain ⟨G₀, hG₀_eq⟩ := hF_fg
  let G₁ : Finset (Fin n → ℤ) := G₀.filter fun g ↦ supportFun F (intVec g) ≠ ⊤
  let G : Finset (Fin n → ℤ) := insert 0 (G₁ ∪ Finset.univ.image H)
  have hnot_bot : ∀ g : Fin n → ℤ, supportFun F (intVec g) ≠ ⊥ := fun g ↦ by
    obtain ⟨x₀, hx₀⟩ := hF_ne
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_supportFun hx₀)
  have hH_not_top : ∀ j : Fin s, supportFun F (intVec (H j)) ≠ ⊤ := fun j ↦ by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (‖intVec (H j)‖ * u)) (supportFun_le_iff.mpr ?_)
    intro x hx
    obtain ⟨y, ⟨_, hyC⟩, d, hd, rfl⟩ := Set.mem_add.mp (hF_decomp ▸ hx)
    have hd_le : ⟪intVec (H j), d⟫_ℝ ≤ 0 :=
      (hH_eq ▸ hd : d ∈ {r : EuclideanSpace ℝ (Fin n) | ∀ i : Fin s, ⟪intVec (H i), r⟫_ℝ ≤ 0}) j
    have hy_le : ⟪intVec (H j), y⟫_ℝ ≤ ‖intVec (H j)‖ * u :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC_norm y hyC) (norm_nonneg _))
    exact EReal.coe_le_coe_iff.mpr (by rw [inner_add_right]; linarith)
  have hG_not_top : ∀ g ∈ G, supportFun F (intVec g) ≠ ⊤ := fun g hg ↦ by
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · rw [intVec_zero, supportFun_zero_of_nonempty hF_ne]; exact EReal.coe_ne_top 0
    · rcases Finset.mem_union.mp hg' with hg₁ | hH
      · exact (Finset.mem_filter.mp hg₁).2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hH; exact hH_not_top j
  let b : (Fin n → ℤ) → ℝ := fun g ↦ (supportFun F (intVec g)).toReal
  have hb_eq : ∀ g ∈ G, supportFun F (intVec g) = (b g : EReal) := fun g hg ↦
    (EReal.coe_toReal (hG_not_top g hg) (hnot_bot g)).symm
  have hcg_G : cgClosure F = ⋂ g ∈ G, cgHalfspace F g := le_antisymm
    (fun x hx ↦ Set.mem_iInter₂.mpr fun g _ ↦ Set.mem_iInter.mp hx.2 g) fun x hx ↦ by
      rw [hG₀_eq, Set.mem_iInter₂]; intro g hg₀
      by_cases htop : supportFun F (intVec g) = ⊤
      · simp [cgHalfspace_def, htop]
      · exact Set.mem_iInter₂.mp hx g (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg₀, htop⟩)))
  have hhalf_eq : ∀ g ∈ G, cgHalfspace F g = {x | ⟪intVec g, x⟫_ℝ ≤ (⌊b g⌋ : ℝ)} := fun g hg ↦ by
    ext x; simp [cgHalfspace_def, hb_eq g hg, erealFloor_coe]
  refine ⟨G, b, Finset.mem_insert_self 0 _, by simp [b, supportFun_zero_of_nonempty hF_ne],
    hb_eq, ?_, ?_⟩
  · rw [hcg_G]; ext x; simp only [Set.mem_iInter]
    exact forall₂_congr fun g hg ↦ by rw [hhalf_eq g hg]
  · intro r hr
    have hr_H : r ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin s, ⟪intVec (H j), x⟫_ℝ ≤ 0} :=
      fun j ↦ hr (H j) (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem H (Finset.mem_univ j))))
    exact hR₀_rec (hH_eq.symm ▸ hr_H)

private lemma exists_nat_threshold_scaled_shift_near {n : ℕ}
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) {r₀ M_G ε₀ : ℝ}
    (hr₀ : 0 < r₀) (hMG : 0 < M_G) (hε₀ : 0 < ε₀)
    {G : Finset (Fin n → ℤ)} (hG_norm : ∀ g ∈ G, ‖intVec g‖ ≤ M_G) :
    ∃ N₀ : ℕ, ∀ (m : ℕ) (c_vec : EuclideanSpace ℝ (Fin n)) (g : Fin n → ℤ),
      N₀ < m → ‖c_vec - (m : ℝ) • α‖ ≤ r₀ → g ∈ G →
        c_vec + intVec g ≠ 0 ∧
          ‖(‖α‖ / ‖c_vec + intVec g‖) • (c_vec + intVec g) - α‖ < ε₀ := by
  have hnorm_α : 0 < ‖α‖ := norm_pos_iff.mpr hα
  let B : ℝ := r₀ + M_G
  have hB_pos : 0 < B := add_pos hr₀ hMG
  let T : ℝ := (B + 2 * ‖α‖ * B / ε₀) / ‖α‖
  let N₀ : ℕ := ⌊T⌋₊ + 1
  refine ⟨N₀, fun m c_vec g hm hc hg ↦ ?_⟩
  have hm_gt_T : T < (m : ℝ) := by
    have h1 : T < (N₀ : ℝ) := by exact_mod_cast Nat.lt_floor_add_one T
    have h2 : (N₀ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hm
    exact h1.trans h2
  have hmα_gt : B + 2 * ‖α‖ * B / ε₀ < (m : ℝ) * ‖α‖ := (div_lt_iff₀ hnorm_α).mp hm_gt_T
  let w : EuclideanSpace ℝ (Fin n) := c_vec + intVec g
  let e : EuclideanSpace ℝ (Fin n) := w - (m : ℝ) • α
  have he_eq : e = (c_vec - (m : ℝ) • α) + intVec g := by dsimp only [e, w]; abel
  have he_norm : ‖e‖ ≤ B := by
    rw [he_eq]
    exact (norm_add_le _ _).trans (add_le_add hc (hG_norm g hg))
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmα_norm : ‖(m : ℝ) • α‖ = (m : ℝ) * ‖α‖ := by
    rw [norm_smul, Real.norm_of_nonneg hm_nn]
  have hw_lower : 2 * ‖α‖ * B / ε₀ < ‖w‖ := by
    have htri : ‖(m : ℝ) • α‖ ≤ ‖w‖ + ‖e‖ := by
      have hdiff : (m : ℝ) • α = w - e := by dsimp only [e]; abel
      rw [hdiff]
      exact norm_sub_le w e
    rw [hmα_norm] at htri
    linarith
  have hw_pos : 0 < ‖w‖ := lt_trans (by positivity) hw_lower
  refine ⟨norm_pos_iff.mp hw_pos, ?_⟩
  have hid : (‖α‖ / ‖w‖) • w - α =
      ‖w‖⁻¹ • (((m : ℝ) * ‖α‖ - ‖w‖) • α + ‖α‖ • e) := by
    have hinner : ((m : ℝ) * ‖α‖ - ‖w‖) • α + ‖α‖ • e = ‖α‖ • w - ‖w‖ • α := by
      dsimp only [e]
      rw [sub_smul, smul_sub, smul_smul, mul_comm ‖α‖ (m : ℝ)]
      abel
    rw [hinner, smul_sub, inv_smul_smul₀ hw_pos.ne', div_eq_inv_mul, smul_smul]
  have habs_diff : |(m : ℝ) * ‖α‖ - ‖w‖| ≤ ‖e‖ := by
    rw [← hmα_norm, norm_sub_rev w ((m : ℝ) • α)]
    exact abs_norm_sub_norm_le ((m : ℝ) • α) w
  have hnum_le : ‖((m : ℝ) * ‖α‖ - ‖w‖) • α + ‖α‖ • e‖ ≤ 2 * ‖α‖ * B := by
    calc ‖((m : ℝ) * ‖α‖ - ‖w‖) • α + ‖α‖ • e‖
        ≤ ‖((m : ℝ) * ‖α‖ - ‖w‖) • α‖ + ‖‖α‖ • e‖ := norm_add_le _ _
      _ = |(m : ℝ) * ‖α‖ - ‖w‖| * ‖α‖ + ‖α‖ * ‖e‖ := by
          rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hnorm_α.le]
      _ ≤ ‖e‖ * ‖α‖ + ‖α‖ * ‖e‖ :=
          add_le_add (mul_le_mul_of_nonneg_right habs_diff hnorm_α.le) le_rfl
      _ = 2 * ‖α‖ * ‖e‖ := by ring
      _ ≤ 2 * ‖α‖ * B := mul_le_mul_of_nonneg_left he_norm (by positivity)
  rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
  have hlt_prod : 2 * ‖α‖ * B < ε₀ * ‖w‖ := by
    have h := (div_lt_iff₀ hε₀).mp hw_lower
    linarith
  calc ‖w‖⁻¹ * ‖((m : ℝ) * ‖α‖ - ‖w‖) • α + ‖α‖ • e‖
      ≤ ‖w‖⁻¹ * (2 * ‖α‖ * B) := mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hw_pos.le)
    _ = (2 * ‖α‖ * B) / ‖w‖ := inv_mul_eq_div _ _
    _ < ε₀ := (div_lt_iff₀ hw_pos).mpr hlt_prod

private lemma isConvexPolyhedron_piFace_of_coe {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : TauCeti.IsConvexPolyhedron P)
    {α : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hsup : supportFun P α = (σ : EReal)) :
    TauCeti.IsConvexPolyhedron (piFace P α) := by
  obtain ⟨k, a, b, hP_eq⟩ := isConvexPolyhedron_euc_iff.mp hP
  have hmem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ P ↔ ∀ i : Fin k, ⟪a i, x⟫_ℝ ≤ b i :=
    fun x ↦ by rw [hP_eq]; rfl
  refine isConvexPolyhedron_euc_iff.mpr ⟨k + 1, Fin.cases (-α) a, Fin.cases (-σ) b, ?_⟩
  ext x
  simp only [mem_piFace_iff, hsup, EReal.coe_eq_coe_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ,
    Fin.cases_zero, Fin.cases_succ, inner_neg_left]
  constructor
  · rintro ⟨hxP, hx_eq⟩
    exact ⟨by linarith, (hmem x).mp hxP⟩
  · rintro ⟨hx_ge, hxP⟩
    have hxP' : x ∈ P := (hmem x).mpr hxP
    have hx_le : ⟪α, x⟫_ℝ ≤ σ := EReal.coe_le_coe_iff.mp (hsup ▸ le_supportFun hxP')
    exact ⟨hxP', by linarith⟩

private lemma supportFun_eq_top_of_mem_recessionCone_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {x₀ r c : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ K) (hr : r ∈ Set.recessionCone ℝ K) (hpos : 0 < ⟪c, r⟫_ℝ) :
    supportFun K c = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun z hz ↦ ?_
  induction z with
  | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe ⟪c, x₀⟫_ℝ) (le_supportFun hx₀)
  | coe μ =>
    let t : ℝ := max 0 ((μ - ⟪c, x₀⟫_ℝ + 1) / ⟪c, r⟫_ℝ)
    have hgt : μ < ⟪c, x₀ + t • r⟫_ℝ := by
      have hmul : μ - ⟪c, x₀⟫_ℝ + 1 ≤ t * ⟪c, r⟫_ℝ := (div_le_iff₀ hpos).mp (le_max_right _ _)
      rw [inner_add_right, real_inner_smul_right]; linarith
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hgt)
      (le_supportFun (Set.mem_recessionCone.mp hr x₀ hx₀ t (le_max_left _ _)))
  | top => exact False.elim (lt_irrefl ⊤ hz)

private lemma inner_nonpos_of_mem_pointedCone_hull {n : ℕ}
    {R : Set (EuclideanSpace ℝ (Fin n))} {c d : EuclideanSpace ℝ (Fin n)}
    (hR : ∀ r ∈ R, ⟪c, r⟫_ℝ ≤ 0) (hd : d ∈ PointedCone.hull ℝ R) : ⟪c, d⟫_ℝ ≤ 0 := by
  induction hd using Submodule.span_induction with
  | mem r hr => exact hR r hr
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right]; linarith
  | smul t x _ hx =>
    rw [← Nonneg.coe_smul, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos t.2 hx

private lemma exists_nhds_valid_of_polyhedron_claim2 {n k : ℕ}
    {K F P_π : Set (EuclideanSpace ℝ (Fin n))} {α x_star : EuclideanSpace ℝ (Fin n)} {α₀ : ℤ}
    {G : Finset (Fin n → ℤ)} {b : (Fin n → ℤ) → ℝ}
    {c : Fin (k + 1) → Fin n → ℤ} {m : Fin (k + 1) → ℕ} {w : Fin (k + 1) → ℝ}
    (hP_poly : IsRationalPolyhedron P_π)
    (hFK : F ⊆ K) (hx_star : x_star ∈ F) (hx_star_α : ⟪α, x_star⟫_ℝ = (α₀ : ℝ))
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hv_comb : ∑ i, w i • (intVec (c i) - (m i : ℝ) • α) = 0)
    (hG_rec : ∀ r : EuclideanSpace ℝ (Fin n),
      (∀ g ∈ G, ⟪intVec g, r⟫_ℝ ≤ 0) → r ∈ Set.recessionCone ℝ K)
    (hP_ineq : ∀ x ∈ P_π, ∀ i : Fin (k + 1), ∀ g ∈ G,
      ⟪intVec (c i + g), x⟫_ℝ ≤ (⌊b g⌋ : ℝ) + (m i : ℝ) * (α₀ : ℝ))
    (hP_le_α₀ : ∀ x ∈ P_π, ⟪α, x⟫_ℝ ≤ (α₀ : ℝ))
    (hP_eq_sub : {x ∈ P_π | ⟪α, x⟫_ℝ = (α₀ : ℝ)} ⊆ F) :
    ∃ ε_α : ℝ, 0 < ε_α ∧ ∀ α' : EuclideanSpace ℝ (Fin n), ‖α' - α‖ < ε_α →
      supportFun P_π α' ≤ supportFun K α' := by
  rcases P_π.eq_empty_or_nonempty with rfl | hP_ne
  · exact ⟨1, zero_lt_one, fun α' _ ↦ by simp⟩
  have hsup_le : supportFun P_π α ≤ ((α₀ : ℝ) : EReal) :=
    supportFun_le_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hP_le_α₀ x hx)
  have hsup_lt_top : supportFun P_π α < ⊤ := lt_of_le_of_lt hsup_le (EReal.coe_lt_top _)
  have hsup_ne_bot : supportFun P_π α ≠ ⊥ := by
    obtain ⟨x₀, hx₀⟩ := hP_ne
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_supportFun hx₀)
  let σ : ℝ := (supportFun P_π α).toReal
  have hsup_σ : supportFun P_π α = (σ : EReal) :=
    (EReal.coe_toReal hsup_lt_top.ne hsup_ne_bot).symm
  have hσ_le : σ ≤ (α₀ : ℝ) := EReal.coe_le_coe_iff.mp (hsup_σ ▸ hsup_le)
  obtain ⟨hFα_ne, ε₁, hε₁_pos, hsticky_P⟩ :=
    sticky_face_supportFun hP_poly.isConvexPolyhedron hP_ne hsup_lt_top
  let F_α : Set (EuclideanSpace ℝ (Fin n)) := piFace P_π α
  rcases hσ_le.eq_or_lt with hσ_eq | hσ_lt
  · have hFα_sub_K : F_α ⊆ K := by
      intro x hx
      have hx_eq : ⟪α, x⟫_ℝ = (α₀ : ℝ) := by
        have h1 := hx.2
        rw [hsup_σ, hσ_eq, EReal.coe_eq_coe_iff] at h1
        exact h1
      exact hFK (hP_eq_sub ⟨hx.1, hx_eq⟩)
    exact ⟨ε₁, hε₁_pos, fun α' hα' ↦
      (hsticky_P α' hα').trans_le (supportFun_mono hFα_sub_K α')⟩
  · have hFα_poly : TauCeti.IsConvexPolyhedron F_α :=
      isConvexPolyhedron_piFace_of_coe hP_poly.isConvexPolyhedron hsup_σ
    obtain ⟨V_π, R_π, hVπ_ne, hFα_eq, hFα_rec⟩ :=
      exists_finset_conv_add_cone_of_isConvexPolyhedron_euc hFα_poly hFα_ne
    have hRπ_rec : ∀ r ∈ R_π, r ∈ Set.recessionCone ℝ K := fun r hr ↦ by
      have hr_Fα : r ∈ Set.recessionCone ℝ F_α := hFα_rec ▸ PointedCone.subset_hull hr
      obtain ⟨v₀, hv₀⟩ := hFα_ne
      have hv₀_ray : ∀ t : ℝ, 0 ≤ t → v₀ + t • r ∈ F_α :=
        fun t ht ↦ Set.mem_recessionCone.mp hr_Fα v₀ hv₀ t ht
      have hα_r : ⟪α, r⟫_ℝ = 0 := by
        have h0 : ⟪α, v₀⟫_ℝ = σ := EReal.coe_eq_coe_iff.mp (hsup_σ ▸ hv₀.2)
        have h1 : ⟪α, v₀ + (1 : ℝ) • r⟫_ℝ = σ :=
          EReal.coe_eq_coe_iff.mp (hsup_σ ▸ (hv₀_ray 1 zero_le_one).2)
        rw [one_smul, inner_add_right, h0] at h1; linarith
      have hcg_r : ∀ i : Fin (k + 1), ∀ g ∈ G, ⟪intVec (c i + g), r⟫_ℝ ≤ 0 := fun i g hg ↦ by
        by_contra hpos; push Not at hpos
        let rhs : ℝ := (⌊b g⌋ : ℝ) + (m i : ℝ) * (α₀ : ℝ)
        have hv₀_le : ⟪intVec (c i + g), v₀⟫_ℝ ≤ rhs := hP_ineq v₀ hv₀.1 i g hg
        let t : ℝ := (rhs - ⟪intVec (c i + g), v₀⟫_ℝ + 1) / ⟪intVec (c i + g), r⟫_ℝ
        have hle := hP_ineq (v₀ + t • r) (hv₀_ray t (div_nonneg (by linarith) hpos.le)).1 i g hg
        rw [inner_add_right, real_inner_smul_right] at hle
        dsimp only [t] at hle; rw [div_mul_cancel₀ _ hpos.ne'] at hle; linarith
      have hsum_zero : ∑ i, w i * ⟪intVec (c i), r⟫_ℝ = 0 := by
        simpa only [sum_inner, real_inner_smul_left, inner_sub_left, hα_r, mul_zero, sub_zero,
          inner_zero_left] using congrArg (⟪·, r⟫_ℝ) hv_comb
      have hex_nonneg : ∃ i' : Fin (k + 1), 0 ≤ ⟪intVec (c i'), r⟫_ℝ := by
        by_contra hneg_all; push Not at hneg_all
        have hex_w_pos : ∃ i₀ : Fin (k + 1), 0 < w i₀ := by
          by_contra hw_le; push Not at hw_le
          have hsum0 : ∑ i : Fin (k + 1), w i = 0 :=
            Finset.sum_eq_zero fun i _ ↦ le_antisymm (hw_le i) (hw_nn i)
          linarith
        obtain ⟨i₀, hi₀_pos⟩ := hex_w_pos
        have hsum_neg : ∑ i, w i * ⟪intVec (c i), r⟫_ℝ < 0 :=
          (Finset.sum_lt_sum (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nn i) (hneg_all i).le)
            ⟨i₀, Finset.mem_univ i₀, mul_neg_of_pos_of_neg hi₀_pos (hneg_all i₀)⟩).trans_eq
            Finset.sum_const_zero
        linarith
      obtain ⟨i', hi'⟩ := hex_nonneg
      refine hG_rec r fun g hg ↦ ?_
      have h1 := hcg_r i' g hg; rw [intVec_add, inner_add_left] at h1; linarith
    let M_V : ℝ := 1 + V_π.sup' hVπ_ne fun v ↦ ‖v‖
    have hMV_pos : 0 < M_V := by
      obtain ⟨v₀, hv₀⟩ := hVπ_ne; have hle := V_π.le_sup' (fun v ↦ ‖v‖) hv₀
      dsimp only [M_V]; linarith [norm_nonneg v₀]
    let ε₂ : ℝ := ((α₀ : ℝ) - σ) / (2 * M_V)
    have hε₂_pos : 0 < ε₂ := div_pos (sub_pos.mpr hσ_lt) (mul_pos zero_lt_two hMV_pos)
    let ε₃ : ℝ := ((α₀ : ℝ) - σ) / (2 * (‖x_star‖ + 1))
    have hε₃_pos : 0 < ε₃ := div_pos (sub_pos.mpr hσ_lt) (by positivity)
    refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos), fun α' hα' ↦ ?_⟩
    have hα'_1 : ‖α' - α‖ < ε₁ := lt_of_lt_of_le hα' (min_le_left _ _)
    have hα'_2 : ‖α' - α‖ < ε₂ := lt_of_lt_of_le hα' ((min_le_right _ _).trans (min_le_left _ _))
    have hα'_3 : ‖α' - α‖ < ε₃ := lt_of_lt_of_le hα' ((min_le_right _ _).trans (min_le_right _ _))
    rw [hsticky_P α' hα'_1]
    by_cases hpos_ray : ∃ r ∈ R_π, 0 < ⟪α', r⟫_ℝ
    · obtain ⟨r, hr, hpos⟩ := hpos_ray
      rw [supportFun_eq_top_of_mem_recessionCone_pos (hFK hx_star) (hRπ_rec r hr) hpos]
      exact le_top
    · push Not at hpos_ray
      let mid : ℝ := (σ + (α₀ : ℝ)) / 2
      have hV_le_mid : ∀ v ∈ (V_π : Set (EuclideanSpace ℝ (Fin n))), ⟪α', v⟫_ℝ ≤ mid := by
        intro v hv
        have hv_Fα : v ∈ F_α := hFα_eq ▸
          Set.mem_add.mpr ⟨v, subset_convexHull ℝ _ hv, 0, Submodule.zero_mem _, add_zero _⟩
        have hv_α : ⟪α, v⟫_ℝ = σ := EReal.coe_eq_coe_iff.mp (hsup_σ ▸ hv_Fα.2)
        have hv_norm : ‖v‖ ≤ M_V := by
          have hle := V_π.le_sup' (fun u ↦ ‖u‖) (Finset.mem_coe.mp hv)
          dsimp only [M_V]; linarith
        have hdiff : ⟪α' - α, v⟫_ℝ ≤ ((α₀ : ℝ) - σ) / 2 := calc
          ⟪α' - α, v⟫_ℝ ≤ ‖α' - α‖ * ‖v‖ := real_inner_le_norm _ _
          _ ≤ ‖α' - α‖ * M_V := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
          _ ≤ ε₂ * M_V := mul_le_mul_of_nonneg_right hα'_2.le hMV_pos.le
          _ = ((α₀ : ℝ) - σ) / 2 := by dsimp only [ε₂]; field_simp [hMV_pos.ne']
        have hid : ⟪α', v⟫_ℝ = ⟪α, v⟫_ℝ + ⟪α' - α, v⟫_ℝ := by rw [inner_sub_left]; ring
        dsimp only [mid]; linarith
      have hFα_le_mid : supportFun F_α α' ≤ (mid : EReal) := supportFun_le_iff.mpr fun z hz ↦ by
        obtain ⟨y, hy, d, hd, rfl⟩ := Set.mem_add.mp (hFα_eq ▸ hz)
        have hy_le : ⟪α', y⟫_ℝ ≤ mid :=
          convexHull_min (fun v hv ↦ hV_le_mid v hv)
            (convex_halfSpace_le (innerSL ℝ α').toLinearMap.isLinear mid) hy
        have hd_le : ⟪α', d⟫_ℝ ≤ 0 := inner_nonpos_of_mem_pointedCone_hull hpos_ray hd
        exact EReal.coe_le_coe_iff.mpr (by rw [inner_add_right]; linarith)
      have hx_star_gt : mid < ⟪α', x_star⟫_ℝ := by
        have hx1_pos : 0 < ‖x_star‖ + 1 := by positivity
        have hdiff : ⟪α - α', x_star⟫_ℝ < ((α₀ : ℝ) - σ) / 2 := calc
          ⟪α - α', x_star⟫_ℝ ≤ ‖α - α'‖ * ‖x_star‖ := real_inner_le_norm _ _
          _ = ‖α' - α‖ * ‖x_star‖ := by rw [norm_sub_rev]
          _ ≤ ‖α' - α‖ * (‖x_star‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ < ε₃ * (‖x_star‖ + 1) := mul_lt_mul_of_pos_right hα'_3 hx1_pos
          _ = ((α₀ : ℝ) - σ) / 2 := by dsimp only [ε₃]; field_simp [hx1_pos.ne']
        have hid : ⟪α', x_star⟫_ℝ = ⟪α, x_star⟫_ℝ - ⟪α - α', x_star⟫_ℝ := by
          rw [inner_sub_left]; ring
        dsimp only [mid]; linarith
      exact hFα_le_mid.trans
        ((EReal.coe_le_coe_iff.mpr hx_star_gt.le).trans (le_supportFun (hFK hx_star)))

/-! ### 3. Key supporting-face Chvátal–Gomory neighborhood theorem and corollaries -/

/-- **Key supporting-face Chvátal–Gomory neighborhood lemma**: let `K` be a Motzkin-decomposable
set in `EuclideanSpace ℝ (Fin n)` with rational polyhedral recession cone, and let `piFace K π`
be a supporting face of `K` whose Chvátal–Gomory closure `cgClosure (piFace K π)` is finitely
generated. Then there exist a finite family `F_π` of integer cut directions and a radius `ε_π > 0`
such that `⋂ f ∈ F_π, cgHalfspace K f` is a rational polyhedron and its support function is
dominated by `supportFun K` at every direction `π'` within `ε_π` of `π`. -/
theorem exists_cg_polyhedron_valid_nhds_of_piFace {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K))
    {π : EuclideanSpace ℝ (Fin n)} (hface : IsSupportingFace K π)
    (hF_fg : IsCGFinitelyGenerated (piFace K π)) :
    ∃ (F_π : Finset (Fin n → ℤ)) (ε_π : ℝ),
      0 < ε_π ∧
      IsRationalPolyhedron (⋂ f ∈ F_π, cgHalfspace K f) ∧
      ∀ π' : EuclideanSpace ℝ (Fin n), ‖π' - π‖ < ε_π →
        supportFun (⋂ f ∈ F_π, cgHalfspace K f) π' ≤ supportFun K π' := by
  classical
  obtain ⟨hπ_ne, _, hF_ne⟩ := hface
  let F : Set (EuclideanSpace ℝ (Fin n)) := piFace K π
  have ⟨x_star, hx_star_F⟩ := hF_ne
  have hx_star_K : x_star ∈ K := hx_star_F.1
  let π₀ : ℝ := ⟪π, x_star⟫_ℝ
  have hsup_π : supportFun K π = (π₀ : EReal) := hx_star_F.2.symm
  obtain ⟨C, R, u, _, _, _, hR_int, hR_hull, hK_eq, hu_ge_one, hC_norm⟩ :=
    unpack_motzkin_int_rays hK hrec ⟨x_star, hx_star_K⟩
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge_one
  obtain ⟨κ, α₀, hκ_pos, hκ_mul⟩ := exists_pos_mul_eq_intCast π₀
  let α : EuclideanSpace ℝ (Fin n) := κ • π
  have hα_ne : α ≠ 0 := smul_ne_zero hκ_pos.ne' hπ_ne
  have hsup_α : supportFun K α = ((α₀ : ℝ) : EReal) := by
    rw [supportFun_smul_of_pos K hκ_pos π, hsup_π, ← EReal.coe_mul, hκ_mul]
  have hF_eq_α : piFace K α = F := piFace_smul_of_pos K hκ_pos π
  have hFα_ne_face : (piFace K α).Nonempty := by rwa [hF_eq_α]
  have hface_α : IsSupportingFace K α :=
    ⟨hα_ne, by rw [hsup_α]; exact EReal.coe_lt_top _, hFα_ne_face⟩
  have hx_star_α : ⟪α, x_star⟫_ℝ = (α₀ : ℝ) := by
    rw [real_inner_smul_left]; exact hκ_mul
  let R₀ : Finset (EuclideanSpace ℝ (Fin n)) := R.filter fun r ↦ ⟪α, r⟫_ℝ = 0
  have hF_decomp : F = (F ∩ C) +
      (PointedCone.hull ℝ (R₀ : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
    have hm := piFace_motzkin_eq hK_eq hFα_ne_face
    simpa only [hF_eq_α, R₀, Finset.coe_filter, Finset.mem_coe] using hm
  have hR₀_int : (R₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ intPointsEuc n :=
    (Finset.coe_subset.mpr (Finset.filter_subset _ R)).trans hR_int
  have hR₀_rec : (PointedCone.hull ℝ (R₀ : Set (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.recessionCone ℝ K := by
    rw [← hR_hull]
    exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.filter_subset _ R))
  obtain ⟨G, b, h0G, hb0, hb_eq, hcg_F_eq, hG_rec⟩ :=
    exists_augmented_face_cg_generators hF_ne hF_decomp hR₀_int hR₀_rec hC_norm hF_fg
  have hG_ne : G.Nonempty := ⟨0, h0G⟩
  let M_G : ℝ := max 1 (G.sup' hG_ne fun g ↦ ‖intVec g‖)
  have hMG_pos : 0 < M_G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_norm : ∀ g ∈ G, ‖intVec g‖ ≤ M_G := fun g hg ↦
    (G.le_sup' (fun h ↦ ‖intVec h‖) hg).trans (le_max_right _ _)
  let gap : (Fin n → ℤ) → ℝ := fun g ↦ (1 + (⌊b g⌋ : ℝ) - b g) / 2
  have hgap_pos : ∀ g ∈ G, 0 < gap g := fun g _ ↦ by
    have hlt : b g < (⌊b g⌋ : ℝ) + 1 := Int.lt_floor_add_one (b g)
    dsimp only [gap]; linarith
  let δ : ℝ := (G.inf' hG_ne gap) / 2
  have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff hG_ne).mpr hgap_pos)
  have hδ_lt : ∀ g ∈ G, 2 * δ < 1 + (⌊b g⌋ : ℝ) - b g := fun g hg ↦ by
    have hle : G.inf' hG_ne gap ≤ gap g := G.inf'_le gap hg
    have hpos : 0 < G.inf' hG_ne gap := (Finset.lt_inf'_iff hG_ne).mpr hgap_pos
    dsimp only [δ, gap] at hle ⊢; linarith
  let η : ℝ := δ / M_G
  have hη_pos : 0 < η := div_pos hδ_pos hMG_pos
  let F_bar : Set (EuclideanSpace ℝ (Fin n)) := faceNeighborhood K F η
  obtain ⟨ε₀, hε₀_pos, hsticky_α⟩ :=
    sticky_face_motzkin_generalization hK hrec.isPolyhedralCone hface_α hη_pos
  have hsticky_Fbar : ∀ α' : EuclideanSpace ℝ (Fin n), ‖α' - α‖ < ε₀ →
      supportFun K α' = supportFun F_bar α' := by
    simpa only [hF_eq_α, F_bar] using hsticky_α
  let r₀ : ℝ := δ / (u + η)
  have hr₀_pos : 0 < r₀ := div_pos hδ_pos (add_pos hu_pos hη_pos)
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_threshold_scaled_shift_near hα_ne hr₀_pos hMG_pos hε₀_pos hG_norm
  obtain ⟨k, c, m, w, hw_nn, hw_sum, hm_gt, hv_mem, hv_norm, hv_comb⟩ :=
    exists_convex_comb_zero_ratAnnihilatorSubspace N₀ α hr₀_pos
  have hclaim1 : ∀ x ∈ F_bar, ∀ v ∈ ratAnnihilatorSubspace α, ⟪v, x⟫_ℝ ≤ ‖v‖ * (u + η) := by
    intro x hx v hv
    obtain ⟨_, x', hx'F, hx_dist⟩ := mem_faceNeighborhood_iff.mp hx
    obtain ⟨y', ⟨_, hy'C⟩, d', hd', rfl⟩ := Set.mem_add.mp (hF_decomp ▸ hx'F)
    have hvd' : ⟪v, d'⟫_ℝ = 0 := inner_eq_zero_of_mem_ratAnnihilator_of_hull
      (hR₀_int.trans (intPointsEuc_subset_ratPointsEuc n))
      (fun r hr ↦ (Finset.mem_filter.mp hr).2) hv hd'
    have hid : ⟪v, x⟫_ℝ = ⟪v, y'⟫_ℝ + ⟪v, d'⟫_ℝ + ⟪v, x - (y' + d')⟫_ℝ := by
      rw [← inner_add_right, ← inner_add_right]; congr 1; abel
    have hy'_le : ⟪v, y'⟫_ℝ ≤ ‖v‖ * u :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC_norm y' hy'C) (norm_nonneg _))
    have hdist_le : ⟪v, x - (y' + d')⟫_ℝ ≤ ‖v‖ * η :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx_dist (norm_nonneg _))
    rw [hid, hvd', add_zero]; linarith
  have hcg_bound : ∀ (i : Fin (k + 1)) (g : Fin n → ℤ), g ∈ G →
      erealFloor (supportFun K (intVec (c i + g))) ≤
        (((⌊b g⌋ + (m i : ℤ) * α₀ : ℤ) : ℝ) : EReal) := by
    intro i g hg
    have hFbar_le : supportFun F_bar (intVec (c i + g)) ≤
        ((b g + (m i : ℝ) * (α₀ : ℝ) + 2 * δ : ℝ) : EReal) := by
      rw [supportFun_le_iff]
      intro x hx
      obtain ⟨hxK, x', hx'F, hx_dist⟩ := mem_faceNeighborhood_iff.mp hx
      have hgx' : ⟪intVec g, x'⟫_ℝ ≤ b g :=
        EReal.coe_le_coe_iff.mp (hb_eq g hg ▸ le_supportFun hx'F)
      have hgx_diff : ⟪intVec g, x - x'⟫_ℝ ≤ δ := calc
        ⟪intVec g, x - x'⟫_ℝ ≤ ‖intVec g‖ * ‖x - x'‖ := real_inner_le_norm _ _
        _ ≤ M_G * η := mul_le_mul (hG_norm g hg) hx_dist (norm_nonneg _) hMG_pos.le
        _ = δ := mul_div_cancel₀ δ hMG_pos.ne'
      have hgx : ⟪intVec g, x⟫_ℝ ≤ b g + δ := by
        have hid : ⟪intVec g, x⟫_ℝ = ⟪intVec g, x'⟫_ℝ + ⟪intVec g, x - x'⟫_ℝ := by
          rw [← inner_add_right]; congr 1; abel
        linarith
      have hαx : ⟪α, x⟫_ℝ ≤ (α₀ : ℝ) := EReal.coe_le_coe_iff.mp (hsup_α ▸ le_supportFun hxK)
      have hmαx : (m i : ℝ) * ⟪α, x⟫_ℝ ≤ (m i : ℝ) * (α₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hαx (Nat.cast_nonneg (m i))
      have hvx : ⟪intVec (c i) - (m i : ℝ) • α, x⟫_ℝ ≤ δ := calc
        ⟪intVec (c i) - (m i : ℝ) • α, x⟫_ℝ
            ≤ ‖intVec (c i) - (m i : ℝ) • α‖ * (u + η) := hclaim1 x hx _ (hv_mem i)
        _ ≤ r₀ * (u + η) :=
            mul_le_mul_of_nonneg_right (hv_norm i) (add_pos hu_pos hη_pos).le
        _ = δ := div_mul_cancel₀ δ (add_pos hu_pos hη_pos).ne'
      have hsub_v : ⟪intVec (c i) - (m i : ℝ) • α, x⟫_ℝ =
          ⟪intVec (c i), x⟫_ℝ - (m i : ℝ) * ⟪α, x⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left]
      have hadd_cg : ⟪intVec (c i + g), x⟫_ℝ = ⟪intVec (c i), x⟫_ℝ + ⟪intVec g, x⟫_ℝ := by
        rw [intVec_add, inner_add_left]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    obtain ⟨hw_ne, hw_near⟩ := hN₀ (m i) (intVec (c i)) g (hm_gt i) (hv_norm i) hg
    let s : ℝ := ‖α‖ / ‖intVec (c i) + intVec g‖
    have hs_pos : 0 < s := div_pos (norm_pos_iff.mpr hα_ne) (norm_pos_iff.mpr hw_ne)
    have hsup_eq : supportFun K (intVec (c i + g)) = supportFun F_bar (intVec (c i + g)) := by
      have h1 := hsticky_Fbar (s • (intVec (c i) + intVec g)) hw_near
      have h2 := congrArg (((s⁻¹ : ℝ) : EReal) * ·) h1
      rw [← supportFun_smul_of_pos K (inv_pos.mpr hs_pos),
        ← supportFun_smul_of_pos F_bar (inv_pos.mpr hs_pos),
        inv_smul_smul₀ hs_pos.ne', ← intVec_add] at h2
      exact h2
    have hfloor_eq : ⌊b g + (m i : ℝ) * (α₀ : ℝ) + 2 * δ⌋ = ⌊b g⌋ + (m i : ℤ) * α₀ := by
      rw [Int.floor_eq_iff]; push_cast
      exact ⟨by linarith [Int.floor_le (b g)], by linarith [hδ_lt g hg]⟩
    calc erealFloor (supportFun K (intVec (c i + g)))
        = erealFloor (supportFun F_bar (intVec (c i + g))) := by rw [hsup_eq]
      _ ≤ erealFloor ((b g + (m i : ℝ) * (α₀ : ℝ) + 2 * δ : ℝ) : EReal) :=
          erealFloor_mono hFbar_le
      _ = (((⌊b g⌋ + (m i : ℤ) * α₀ : ℤ) : ℝ) : EReal) := by rw [erealFloor_coe, hfloor_eq]
  let F_π : Finset (Fin n → ℤ) := Finset.univ.biUnion fun i : Fin (k + 1) ↦ G.image fun g ↦ c i + g
  let P_π : Set (EuclideanSpace ℝ (Fin n)) := ⋂ f ∈ F_π, cgHalfspace K f
  have hP_poly : IsRationalPolyhedron P_π :=
    IsRationalPolyhedron.biInter F_π fun f _ ↦ isRationalPolyhedron_cgHalfspace K f
  have hP_ineq : ∀ x ∈ P_π, ∀ i : Fin (k + 1), ∀ g ∈ G,
      ⟪intVec (c i + g), x⟫_ℝ ≤ (⌊b g⌋ : ℝ) + (m i : ℝ) * (α₀ : ℝ) := by
    intro x hx i g hg
    have hf_mem : c i + g ∈ F_π :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hg⟩
    have hxcg : x ∈ cgHalfspace K (c i + g) := Set.mem_iInter₂.mp hx (c i + g) hf_mem
    have hle := (Set.mem_ofPred_eq.mp (cgHalfspace_def K (c i + g) ▸ hxcg)).trans
      (hcg_bound i g hg)
    exact_mod_cast EReal.coe_le_coe_iff.mp hle
  have hm_pos : ∀ i : Fin (k + 1), 0 < m i := fun i ↦ lt_of_le_of_lt (Nat.zero_le N₀) (hm_gt i)
  obtain ⟨hγ_ge_one, hsum_c_eq⟩ := kronecker_comb_sum_props hw_nn hw_sum hm_pos hv_comb
  let γ : ℝ := ∑ i : Fin (k + 1), w i * (m i : ℝ)
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ_ge_one
  have hcomb_g : ∀ x ∈ P_π, ∀ g ∈ G,
      γ * ⟪α, x⟫_ℝ + ⟪intVec g, x⟫_ℝ ≤ (⌊b g⌋ : ℝ) + γ * (α₀ : ℝ) := by
    intro x hx g hg
    have hsum_ineq : ∑ i : Fin (k + 1), w i * ⟪intVec (c i + g), x⟫_ℝ ≤
        ∑ i : Fin (k + 1), w i * ((⌊b g⌋ : ℝ) + (m i : ℝ) * (α₀ : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hP_ineq x hx i g hg) (hw_nn i)
    have hlhs : ∑ i : Fin (k + 1), w i * ⟪intVec (c i + g), x⟫_ℝ =
        γ * ⟪α, x⟫_ℝ + ⟪intVec g, x⟫_ℝ := by
      calc ∑ i : Fin (k + 1), w i * ⟪intVec (c i + g), x⟫_ℝ
          = ∑ i : Fin (k + 1), ⟪w i • intVec (c i), x⟫_ℝ +
              (∑ i : Fin (k + 1), w i) * ⟪intVec g, x⟫_ℝ := by
            simp only [intVec_add, inner_add_left, mul_add, Finset.sum_add_distrib,
              real_inner_smul_left, Finset.sum_mul]
        _ = ⟪∑ i : Fin (k + 1), w i • intVec (c i), x⟫_ℝ + ⟪intVec g, x⟫_ℝ := by
            rw [← sum_inner, hw_sum, one_mul]
        _ = γ * ⟪α, x⟫_ℝ + ⟪intVec g, x⟫_ℝ := by rw [hsum_c_eq, real_inner_smul_left]
    have hrhs : ∑ i : Fin (k + 1), w i * ((⌊b g⌋ : ℝ) + (m i : ℝ) * (α₀ : ℝ)) =
        (⌊b g⌋ : ℝ) + γ * (α₀ : ℝ) := by
      calc ∑ i : Fin (k + 1), w i * ((⌊b g⌋ : ℝ) + (m i : ℝ) * (α₀ : ℝ))
          = (∑ i : Fin (k + 1), w i) * (⌊b g⌋ : ℝ) +
              (∑ i : Fin (k + 1), w i * (m i : ℝ)) * (α₀ : ℝ) := by
            simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
        _ = (⌊b g⌋ : ℝ) + γ * (α₀ : ℝ) := by rw [hw_sum, one_mul]
    linarith
  have hP_le_α₀ : ∀ x ∈ P_π, ⟪α, x⟫_ℝ ≤ (α₀ : ℝ) := fun x hx ↦ by
    have h0 := hcomb_g x hx 0 h0G
    rw [intVec_zero, inner_zero_left, add_zero, hb0, Int.floor_zero, Int.cast_zero, zero_add] at h0
    exact le_of_mul_le_mul_left h0 hγ_pos
  have hP_eq_sub : {x ∈ P_π | ⟪α, x⟫_ℝ = (α₀ : ℝ)} ⊆ F := fun x ⟨hxP, hx_eq⟩ ↦
    cgClosure_subset F <| by
      rw [hcg_F_eq, Set.mem_iInter₂]; intro g hg
      have h := hcomb_g x hxP g hg; rw [hx_eq] at h
      exact Set.mem_ofPred_eq.mpr (by linarith)
  obtain ⟨ε_α, hε_α_pos, hvalid_α⟩ := exists_nhds_valid_of_polyhedron_claim2
    hP_poly (piFace_subset K π) hx_star_F hx_star_α hw_nn hw_sum hv_comb hG_rec
    hP_ineq hP_le_α₀ hP_eq_sub
  refine ⟨F_π, ε_α / κ, div_pos hε_α_pos hκ_pos, hP_poly, fun π' hπ' ↦ ?_⟩
  have hnorm_scaled : ‖κ • π' - α‖ < ε_α := by
    dsimp only [α]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hκ_pos.le]
    exact (lt_div_iff₀' hκ_pos).mp hπ'
  have hle_scaled := ereal_coe_mul_le_mul_of_pos (inv_pos.mpr hκ_pos)
    (hvalid_α (κ • π') hnorm_scaled)
  rwa [← supportFun_smul_of_pos P_π (inv_pos.mpr hκ_pos),
    ← supportFun_smul_of_pos K (inv_pos.mpr hκ_pos), inv_smul_smul₀ hκ_pos.ne'] at hle_scaled

/-- Pointwise and `IsValidInequality` corollaries of `exists_cg_polyhedron_valid_nhds_of_piFace`:
for all `π'` within `ε_π` of `π`, every `x ∈ ⋂ f ∈ F_π, cgHalfspace K f` satisfies
`(⟪π', x⟫_ℝ : EReal) ≤ supportFun K π'`, and whenever `supportFun K π' = (β : EReal)` for a real
number `β`, `IsValidInequality (⋂ f ∈ F_π, cgHalfspace K f) π' β` holds. -/
theorem exists_cg_polyhedron_pointwise_valid_nhds_of_piFace {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K))
    {π : EuclideanSpace ℝ (Fin n)} (hface : IsSupportingFace K π)
    (hF_fg : IsCGFinitelyGenerated (piFace K π)) :
    ∃ (F_π : Finset (Fin n → ℤ)) (ε_π : ℝ),
      0 < ε_π ∧
      IsRationalPolyhedron (⋂ f ∈ F_π, cgHalfspace K f) ∧
      (∀ π' : EuclideanSpace ℝ (Fin n), ‖π' - π‖ < ε_π →
        ∀ x ∈ ⋂ f ∈ F_π, cgHalfspace K f, (⟪π', x⟫_ℝ : EReal) ≤ supportFun K π') ∧
      (∀ (π' : EuclideanSpace ℝ (Fin n)) (β : ℝ), ‖π' - π‖ < ε_π →
        supportFun K π' = (β : EReal) →
        IsValidInequality (⋂ f ∈ F_π, cgHalfspace K f) π' β) := by
  obtain ⟨F_π, ε_π, hε_π, hpoly, hsup⟩ :=
    exists_cg_polyhedron_valid_nhds_of_piFace hK hrec hface hF_fg
  refine ⟨F_π, ε_π, hε_π, hpoly, fun π' hπ' _ hx ↦ (le_supportFun hx).trans (hsup π' hπ'),
    fun π' β hπ' hβ ↦ isValidInequality_iff_supportFun_le.mpr (hβ ▸ hsup π' hπ')⟩

/-! ### 4. Constant-direction and affine-span Kronecker trapping -/

/-- **Constant-direction half-space Kronecker trapping**: if `K` is a nonempty
Motzkin-decomposable set with rational polyhedral recession cone on which `⟪π, ·⟫_ℝ` is
identically equal to `π₀`, then finitely many Chvátal–Gomory half-spaces of `K` trap points inside
`{x | ⟪π, x⟫_ℝ ≤ π₀}`. -/
theorem exists_finset_cgHalfspace_subset_halfspace_of_inner_eq {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K)) (hne : K.Nonempty)
    (π : EuclideanSpace ℝ (Fin n)) (π₀ : ℝ) (hconst : ∀ x ∈ K, ⟪π, x⟫_ℝ = π₀) :
    ∃ F_pos : Finset (Fin n → ℤ),
      (⋂ f ∈ F_pos, cgHalfspace K f) ⊆ {x | ⟪π, x⟫_ℝ ≤ π₀} := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨C, R, u, _, _, _, hR_int, _, hK_eq, hu_ge_one, hC_norm⟩ :=
    unpack_motzkin_int_rays hK hrec ⟨x₀, hx₀⟩
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge_one
  obtain ⟨κ, α₀, hκ_pos, hκ_mul⟩ := exists_pos_mul_eq_intCast π₀
  let α : EuclideanSpace ℝ (Fin n) := κ • π
  have hconst_α : ∀ x ∈ K, ⟪α, x⟫_ℝ = (α₀ : ℝ) := fun x hx ↦ by
    rw [real_inner_smul_left, hconst x hx, hκ_mul]
  have hα_orth : ∀ r ∈ R, ⟪α, r⟫_ℝ = 0 := fun r hr ↦ by
    obtain ⟨y₀, hy₀, d₀, hd₀, rfl⟩ := Set.mem_add.mp (hK_eq ▸ hx₀)
    have hd_sum : d₀ + r ∈ (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) :=
      (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n)))).add_mem hd₀
        (PointedCone.subset_hull hr)
    have h0 := hconst_α (y₀ + d₀) hx₀
    have h1 := hconst_α (y₀ + (d₀ + r)) (hK_eq ▸ Set.mem_add.mpr ⟨y₀, hy₀, d₀ + r, hd_sum, rfl⟩)
    rw [← add_assoc, inner_add_right] at h1; linarith
  have hr_pos : 0 < 1 / (4 * u) := by positivity
  obtain ⟨k, c, m, w, hw_nn, hw_sum, hm_pos, hv_mem, hv_norm, hv_comb⟩ :=
    exists_convex_comb_zero_ratAnnihilatorSubspace 0 α hr_pos
  have hcg_ci : ∀ i : Fin (k + 1),
      cgHalfspace K (c i) ⊆ {x | ⟪intVec (c i), x⟫_ℝ ≤ (m i : ℝ) * (α₀ : ℝ)} := fun i x hx ↦ by
    let b_i : ℝ := (((m i : ℤ) * α₀ : ℤ) : ℝ) + 1 / 4
    have hsup_le : supportFun K (intVec (c i)) ≤ (b_i : EReal) :=
      supportFun_le_iff.mpr fun z hz ↦ by
      obtain ⟨y, hy, d, hd, rfl⟩ := Set.mem_add.mp (hK_eq ▸ hz)
      have hvd : ⟪intVec (c i) - (m i : ℝ) • α, d⟫_ℝ = 0 :=
        inner_eq_zero_of_mem_ratAnnihilator_of_hull
          (hR_int.trans (intPointsEuc_subset_ratPointsEuc n)) hα_orth (hv_mem i) hd
      have hvy : ⟪intVec (c i) - (m i : ℝ) • α, y⟫_ℝ ≤ 1 / 4 := calc
        ⟪intVec (c i) - (m i : ℝ) • α, y⟫_ℝ
            ≤ ‖intVec (c i) - (m i : ℝ) • α‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ (1 / (4 * u)) * u := mul_le_mul (hv_norm i) (hC_norm y hy) (norm_nonneg _) hr_pos.le
        _ = 1 / 4 := by field_simp [hu_pos.ne']
      have hv_sub : ⟪intVec (c i) - (m i : ℝ) • α, y + d⟫_ℝ =
          ⟪intVec (c i), y + d⟫_ℝ - (m i : ℝ) * (α₀ : ℝ) := by
        rw [inner_sub_left, real_inner_smul_left, hconst_α (y + d) hz]
      have hv_add := inner_add_right (𝕜 := ℝ) (intVec (c i) - (m i : ℝ) • α) y d
      rw [EReal.coe_le_coe_iff]; dsimp only [b_i]; push_cast; linarith
    have hfloor_eq : ⌊b_i⌋ = (m i : ℤ) * α₀ := by
      dsimp only [b_i]; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hle := (Set.mem_ofPred_eq.mp (cgHalfspace_def K (c i) ▸ hx)).trans
      (erealFloor_mono hsup_le)
    rw [erealFloor_coe, hfloor_eq, EReal.coe_le_coe_iff] at hle
    exact Set.mem_ofPred_eq.mpr (by exact_mod_cast hle)
  obtain ⟨hγ_ge_one, hsum_c_eq⟩ := kronecker_comb_sum_props hw_nn hw_sum hm_pos hv_comb
  let γ : ℝ := ∑ i : Fin (k + 1), w i * (m i : ℝ)
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ_ge_one
  refine ⟨Finset.univ.image c, fun x hx ↦ ?_⟩
  have hxi : ∀ i : Fin (k + 1), ⟪intVec (c i), x⟫_ℝ ≤ (m i : ℝ) * (α₀ : ℝ) := fun i ↦
    hcg_ci i (Set.mem_iInter₂.mp hx (c i) (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have hsum_le : ∑ i : Fin (k + 1), w i * ⟪intVec (c i), x⟫_ℝ ≤
      ∑ i : Fin (k + 1), w i * ((m i : ℝ) * (α₀ : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxi i) (hw_nn i)
  have hlhs : ∑ i : Fin (k + 1), w i * ⟪intVec (c i), x⟫_ℝ = γ * (κ * ⟪π, x⟫_ℝ) := by
    calc ∑ i : Fin (k + 1), w i * ⟪intVec (c i), x⟫_ℝ
        = ⟪∑ i : Fin (k + 1), w i • intVec (c i), x⟫_ℝ := by
          simp only [sum_inner, real_inner_smul_left]
      _ = γ * (κ * ⟪π, x⟫_ℝ) := by rw [hsum_c_eq, real_inner_smul_left, real_inner_smul_left]
  have hrhs : ∑ i : Fin (k + 1), w i * ((m i : ℝ) * (α₀ : ℝ)) = γ * (κ * π₀) := by
    simp only [← mul_assoc, ← Finset.sum_mul, ← hκ_mul]; rfl
  rw [hlhs, hrhs] at hsum_le
  exact Set.mem_ofPred_eq.mpr (le_of_mul_le_mul_left (le_of_mul_le_mul_left hsum_le hγ_pos) hκ_pos)

/-- **Constant-direction hyperplane Kronecker trapping**: if `K` is a nonempty
Motzkin-decomposable set with rational polyhedral recession cone on which `⟪π, ·⟫_ℝ` is
identically equal to `π₀`, then finitely many Chvátal–Gomory half-spaces of `K` trap points inside
the hyperplane `{x | ⟪π, x⟫_ℝ = π₀}`. -/
theorem exists_finset_cgHalfspace_subset_hyperplane_of_inner_eq {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K)) (hne : K.Nonempty)
    (π : EuclideanSpace ℝ (Fin n)) (π₀ : ℝ) (hconst : ∀ x ∈ K, ⟪π, x⟫_ℝ = π₀) :
    ∃ F_eq : Finset (Fin n → ℤ),
      (⋂ f ∈ F_eq, cgHalfspace K f) ⊆ {x | ⟪π, x⟫_ℝ = π₀} := by
  classical
  obtain ⟨F_pos, hF_pos⟩ :=
    exists_finset_cgHalfspace_subset_halfspace_of_inner_eq hK hrec hne π π₀ hconst
  obtain ⟨F_neg, hF_neg⟩ :=
    exists_finset_cgHalfspace_subset_halfspace_of_inner_eq hK hrec hne (-π) (-π₀) fun x hx ↦ by
      rw [inner_neg_left, hconst x hx]
  refine ⟨F_pos ∪ F_neg, fun x hx ↦ ?_⟩
  have hle : ⟪π, x⟫_ℝ ≤ π₀ := hF_pos <| Set.mem_iInter₂.mpr fun f hf ↦
    Set.mem_iInter₂.mp hx f (Finset.mem_union_left _ hf)
  have hge_neg : ⟪-π, x⟫_ℝ ≤ -π₀ := hF_neg <| Set.mem_iInter₂.mpr fun f hf ↦
    Set.mem_iInter₂.mp hx f (Finset.mem_union_right _ hf)
  rw [inner_neg_left] at hge_neg
  exact Set.mem_ofPred_eq.mpr (by linarith)

/-- **Affine-span Kronecker trapping**: for any nonempty Motzkin-decomposable set `K` in
`EuclideanSpace ℝ (Fin n)` with rational polyhedral recession cone, there exists a finite set
`F_aff ⊆ Fin n → ℤ` such that the intersection `⋂ f ∈ F_aff, cgHalfspace K f` of Chvátal–Gomory
half-spaces is contained in `affineSpan ℝ K`. -/
theorem exists_finset_cgHalfspace_subset_affineSpan {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsMotzkinDecomposable K)
    (hrec : IsRationalPolyhedralCone (Set.recessionCone ℝ K)) (hne : K.Nonempty) :
    ∃ F_aff : Finset (Fin n → ℤ),
      (⋂ f ∈ F_aff, cgHalfspace K f) ⊆ (affineSpan ℝ K : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_aff : x₀ ∈ affineSpan ℝ K := mem_affineSpan ℝ hx₀
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (affineSpan ℝ K).direction
  obtain ⟨G_orth, hG_span⟩ := IsNoetherian.noetherian Wᗮ
  have hconst_orth : ∀ π : G_orth, ∀ x ∈ K, ⟪π.1, x⟫_ℝ = ⟪π.1, x₀⟫_ℝ := fun π x hx ↦ by
    have hπ_W : π.1 ∈ Wᗮ := hG_span ▸ Submodule.subset_span π.2
    have hsub_W : x - x₀ ∈ W := by
      simpa only [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx) hx₀_aff
    have h0 : ⟪x - x₀, π.1⟫_ℝ = 0 := hπ_W (x - x₀) hsub_W
    rw [real_inner_comm, inner_sub_right] at h0; linarith
  choose F_π hF_π using fun π : G_orth ↦
    exists_finset_cgHalfspace_subset_hyperplane_of_inner_eq hK hrec ⟨x₀, hx₀⟩
      π.1 ⟪π.1, x₀⟫_ℝ (hconst_orth π)
  refine ⟨G_orth.attach.biUnion F_π, fun x hx ↦ ?_⟩
  have hx_orth_gen : ∀ π ∈ G_orth, ⟪π, x - x₀⟫_ℝ = 0 := fun π hπ ↦ by
    have hx_sub : x ∈ ⋂ f ∈ F_π ⟨π, hπ⟩, cgHalfspace K f := Set.mem_iInter₂.mpr fun f hf ↦
      Set.mem_iInter₂.mp hx f (Finset.mem_biUnion.mpr ⟨⟨π, hπ⟩, Finset.mem_attach _ _, hf⟩)
    rw [inner_sub_right, hF_π ⟨π, hπ⟩ hx_sub, sub_self]
  have hx_mem_Worth2 : x - x₀ ∈ Wᗮᗮ := fun u hu ↦ by
    rw [← hG_span] at hu
    induction hu using Submodule.span_induction with
    | mem π hπ => exact hx_orth_gen π hπ
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [inner_add_left, hy₁, hy₂, add_zero]
    | smul c y _ hy => rw [real_inner_smul_left, hy, mul_zero]
  have hx_mem_W : x - x₀ ∈ W := by simpa only [Submodule.orthogonal_orthogonal] using hx_mem_Worth2
  have hvadd := AffineSubspace.vadd_mem_of_mem_direction hx_mem_W hx₀_aff
  rw [vadd_eq_add, sub_add_cancel] at hvadd; exact hvadd

end Papers.arxiv_2106_00295
