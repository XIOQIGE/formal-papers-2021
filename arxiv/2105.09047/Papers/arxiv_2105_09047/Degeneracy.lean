module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pantea Haghighatkhah, Wouter Meulemans,
   Bettina Speckman, Jérôme Urhausen, Kevin Verbeek, "Obstructing Classification via
   Projection", arXiv:2105.09047, https://arxiv.org/abs/2105.09047. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09047.Kirchberger
public import Papers.arxiv_2105_09047.LinearSep

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Appendix A: Eliminating Degeneracy (`arXiv:2105.09047`)

This module formalizes Appendix A (`app:compdeg`) of *Obstructing Classification via Projection*
(`arXiv:2105.09047`):

## Main results

- `lem_projfix`: **Lemma 5** (`lem:projfix`), under the paper's proof assumption `d + 1 ≤ n + m`
  (`d ≥ 2`), if `P ∪ Q` is in general position in `ℝ^d` and `CH(π_w(P)) ∩ CH(π_w(Q)) ≠ ∅`, then
  for every `ε > 0` there is a unit vector `w''` within `ε` of `w` such that `π_{w''}(P)` and
  `π_{w''}(Q)` are not (even non-strictly) linearly separable in `(ℝ ∙ w'')ᗮ` and the projected
  points `π_{w''}(P ∪ Q)` are in general position in `(ℝ ∙ w'')ᗮ` (every `≤ d` projected points
  are affinely independent).
- `lem_projfix_counterexample`: without the cardinality assumption `d + 1 ≤ n + m`, the conclusion
  fails (`d = 2, n = m = 1`, where two singletons in `ℝ^1` are always linearly separable after any
  projection).
-/

public section

namespace Papers.arxiv_2105_09047

open Set Finset

section Helpers

/-- The complement of any proper linear subspace in `ℝ^d` is open and dense. -/
private lemma isOpen_dense_compl_proper_submodule {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : V ≠ ⊤) :
    IsOpen (V : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∧
      Dense (V : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
  have hcl : IsClosed (V : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.isClosed_of_finiteDimensional V
  refine ⟨hcl.isOpen_compl, ?_⟩
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hxV : x ∈ V
  · have hex : ∃ v : EuclideanSpace ℝ (Fin d), v ∉ V := by
      by_contra hall
      push Not at hall
      apply hV
      ext v; simp [hall v]
    obtain ⟨v, hv⟩ := hex
    have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ Submodule.zero_mem V)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let t : ℝ := r / (2 * ‖v‖)
    have ht_pos : 0 < t := by positivity
    refine ⟨x + t • v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      have : t * ‖v‖ = r / 2 := by dsimp [t]; field_simp
      linarith
    · intro hmem
      have hsmul : t • v ∈ V := by
        have := Submodule.sub_mem V hmem hxV
        simpa using this
      exact hv (by simpa [ht_pos.ne'] using Submodule.smul_mem V t⁻¹ hsmul)
  · exact ⟨x, Metric.mem_ball_self hr, hxV⟩

/-- For finite `P, Q ⊆ ℝ^d`, the set of unit vectors `w ∈ S^{d-1}` for which `projAlong w '' P`
and `projAlong w '' Q` are linearly separable in `(ℝ ∙ w)ᗮ` is closed in `ℝ^d`. -/
private lemma isClosed_unit_linearlySeparable {d : ℕ}
    (P Q : Finset (EuclideanSpace ℝ (Fin d))) :
    IsClosed {w : EuclideanSpace ℝ (Fin d) |
      ‖w‖ = 1 ∧ LinearlySeparableIn (ℝ ∙ w)ᗮ
        (projAlong w '' (P : Set _)) (projAlong w '' (Q : Set _))} := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let K : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := S ×ˢ S
  have hK_comp : IsCompact K := hS_comp.prod hS_comp
  let C : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p ∈ K | inner ℝ p.2 p.1 = 0 ∧ ∀ x ∈ P, ∀ y ∈ Q, inner ℝ p.2 x ≤ inner ℝ p.2 y}
  have hC_cl : IsClosed C := by
    have hC_eq : C = K ∩ ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        inner ℝ p.2 p.1 = 0} ∩
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ∀ x ∈ P, ∀ y ∈ Q, inner ℝ p.2 x ≤ inner ℝ p.2 y}) := by
      ext p
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hC_eq]
    refine hK_comp.isClosed.inter (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (Continuous.inner continuous_snd continuous_fst) continuous_const
    · have heq : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ∀ x ∈ P, ∀ y ∈ Q, inner ℝ p.2 x ≤ inner ℝ p.2 y} =
          ⋂ x ∈ P, ⋂ y ∈ Q, {p | inner ℝ p.2 x ≤ inner ℝ p.2 y} := by
        ext p; simp
      rw [heq]
      refine isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦ ?_
      exact isClosed_le (Continuous.inner continuous_snd continuous_const)
        (Continuous.inner continuous_snd continuous_const)
  have hC_comp : IsCompact C := hK_comp.of_isClosed_subset hC_cl (fun _ h ↦ h.1)
  have hEq : {w : EuclideanSpace ℝ (Fin d) |
      ‖w‖ = 1 ∧ LinearlySeparableIn (ℝ ∙ w)ᗮ
        (projAlong w '' (P : Set _)) (projAlong w '' (Q : Set _))} = Prod.fst '' C := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, C,
      K, S, Set.mem_prod, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨hw1, hsep⟩
      rw [linearlySeparableIn_iff] at hsep
      obtain ⟨v, c, hv_orth, hv1, hP, hQ⟩ := hsep
      have hvw : inner ℝ v w = 0 := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at hv_orth
        exact hv_orth
      refine ⟨v, ⟨hw1, hv1⟩, hvw, fun x hx y hy ↦ ?_⟩
      have hx' := hP (projAlong w x) ⟨x, hx, rfl⟩
      have hy' := hQ (projAlong w y) ⟨y, hy, rfl⟩
      rw [inner_projAlong_of_inner_eq_zero hvw] at hx' hy'
      linarith
    · rintro ⟨v, ⟨hw1, hv1⟩, hvw, hle⟩
      refine ⟨hw1, ?_⟩
      rw [linearlySeparableIn_iff]
      have hv_orth : v ∈ (ℝ ∙ w)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact hvw
      by_cases hPne : P.Nonempty
      · let c : ℝ := P.sup' hPne (fun x ↦ inner ℝ v x)
        refine ⟨v, c, hv_orth, hv1, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          rw [inner_projAlong_of_inner_eq_zero hvw]
          exact Finset.le_sup' (fun x ↦ inner ℝ v x) hx
        · rintro _ ⟨y, hy, rfl⟩
          rw [inner_projAlong_of_inner_eq_zero hvw]
          exact Finset.sup'_le hPne _ fun x hx ↦ hle x hx y hy
      · rw [Finset.not_nonempty_iff_eq_empty] at hPne
        subst hPne
        by_cases hQne : Q.Nonempty
        · let c : ℝ := Q.inf' hQne (fun y ↦ inner ℝ v y)
          refine ⟨v, c, hv_orth, hv1, ?_, ?_⟩
          · rintro _ ⟨x, hx, rfl⟩; simp at hx
          · rintro _ ⟨y, hy, rfl⟩
            rw [inner_projAlong_of_inner_eq_zero hvw]
            exact Finset.inf'_le (fun y ↦ inner ℝ v y) hy
        · rw [Finset.not_nonempty_iff_eq_empty] at hQne
          subst hQne
          exact ⟨v, 0, hv_orth, hv1, by simp, by simp⟩
  rw [hEq]
  exact (hC_comp.image continuous_fst).isClosed

/-- Upper bound `finrank (vectorSpan S) ≤ |S| - 1` for nonempty finite `S`. -/
private lemma finrank_vectorSpan_le_sub_one {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ≤ S.card - 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  have hle : vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ≤
      Submodule.span ℝ ((fun x ↦ x - x₀) '' ((S.erase x₀ : Finset _) : Set _)) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hmem : ∀ z ∈ S, z - x₀ ∈
        Submodule.span ℝ ((fun t ↦ t - x₀) '' ((S.erase x₀ : Finset _) : Set _)) := by
      intro z hz
      by_cases hzx : z = x₀
      · subst hzx; simp
      · exact Submodule.subset_span ⟨z, by simp [hz, hzx], rfl⟩
    have heq : x -ᵥ y = (x - x₀) - (y - x₀) := by simp [vsub_eq_sub]
    change x -ᵥ y ∈ _
    rw [heq]
    exact Submodule.sub_mem _ (hmem x hx) (hmem y hy)
  let T : Finset (EuclideanSpace ℝ (Fin d)) := (S.erase x₀).image (fun x ↦ x - x₀)
  have hcoe : (fun x ↦ x - x₀) '' ((S.erase x₀ : Finset _) : Set _) = (T : Set _) := by
    simp [T]
  have hfin_T :
      Module.finrank ℝ (Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) ≤ T.card := by
    have hrange : LinearMap.range (Fintype.linearCombination ℝ (fun x : T ↦ x.1)) =
        Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [Fintype.range_linearCombination]
      congr 1
      exact Subtype.range_coe
    rw [← hrange]
    calc Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ (fun x : T ↦ x.1)))
        ≤ Module.finrank ℝ (T → ℝ) := LinearMap.finrank_range_le _
      _ = T.card := by simp
  calc Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
      ≤ Module.finrank ℝ
          (Submodule.span ℝ ((fun x ↦ x - x₀) '' ((S.erase x₀ : Finset _) : Set _))) :=
        Submodule.finrank_mono hle
    _ ≤ T.card := by rw [hcoe]; exact hfin_T
    _ ≤ (S.erase x₀).card := Finset.card_image_le
    _ = S.card - 1 := Finset.card_erase_of_mem hx₀

/-- Normalization distance bound: if `‖w‖ = 1` and `‖z - w‖ < 1 / 2`, then
`‖‖z‖⁻¹ • z - w‖ ≤ 2 * ‖z - w‖`. -/
private lemma norm_normalize_sub_le {d : ℕ} {w z : EuclideanSpace ℝ (Fin d)}
    (hw1 : ‖w‖ = 1) (hz : ‖z - w‖ < 1 / 2) :
    ‖‖z‖⁻¹ • z - w‖ ≤ 2 * ‖z - w‖ := by
  have hz_ge : 1 / 2 < ‖z‖ := by
    have h := norm_sub_norm_le w z
    rw [hw1, norm_sub_rev] at h
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have heq2 : ‖z‖⁻¹ • z - w = (1 - ‖z‖) • (‖z‖⁻¹ • z) + (z - w) := by
    rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
    abel
  rw [heq2]
  have hnorm_unit : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_pos.ne']
  calc ‖(1 - ‖z‖) • (‖z‖⁻¹ • z) + (z - w)‖
      ≤ ‖(1 - ‖z‖) • (‖z‖⁻¹ • z)‖ + ‖z - w‖ := norm_add_le _ _
    _ = |1 - ‖z‖| + ‖z - w‖ := by rw [norm_smul, Real.norm_eq_abs, hnorm_unit, mul_one]
    _ = |‖w‖ - ‖z‖| + ‖z - w‖ := by rw [hw1]
    _ ≤ ‖w - z‖ + ‖z - w‖ := by linarith [abs_norm_sub_norm_le w z]
    _ = 2 * ‖z - w‖ := by rw [norm_sub_rev]; ring

end Helpers

/-- **Lemma 5** (`lem:projfix`, Appendix A): given `n + m ≥ d + 1` points `P ∪ Q` in general
position in `ℝ^d` (`d ≥ 2`) and a unit vector `w` with `CH(π_w(P)) ∩ CH(π_w(Q)) ≠ ∅`, for every
`ε > 0` there exists a unit vector `w''` within `ε` of `w` such that `π_{w''}(P)` and `π_{w''}(Q)`
are not (even non-strictly) linearly separable in `(ℝ ∙ w'')ᗮ` and the projected points are in
general position in `(ℝ ∙ w'')ᗮ` (every `≤ d` projected points are affinely independent). -/
theorem lem_projfix {d n m : ℕ} (hd : 2 ≤ d) (hnm : d + 1 ≤ n + m)
    (pts : Fin n ⊕ Fin m → EuclideanSpace ℝ (Fin d))
    (hgp : EuclideanSpace.InGeneralPosition pts)
    {w : EuclideanSpace ℝ (Fin d)} (hw1 : ‖w‖ = 1)
    (hinter : (convexHull ℝ (projAlong w '' range (pts ∘ Sum.inl)) ∩
      convexHull ℝ (projAlong w '' range (pts ∘ Sum.inr))).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w'' : EuclideanSpace ℝ (Fin d),
      ‖w''‖ = 1 ∧ dist w'' w < ε ∧
      ¬ LinearlySeparableIn (ℝ ∙ w'')ᗮ
        (projAlong w'' '' range (pts ∘ Sum.inl))
        (projAlong w'' '' range (pts ∘ Sum.inr)) ∧
      ∀ S : Finset (Fin n ⊕ Fin m), S.card ≤ d →
        AffineIndependent ℝ (fun s : S ↦ projAlong w'' (pts s.1)) := by
  classical
  let p : Fin n → EuclideanSpace ℝ (Fin d) := pts ∘ Sum.inl
  let q : Fin m → EuclideanSpace ℝ (Fin d) := pts ∘ Sum.inr
  -- Step 1: Apply Kirchberger in (ℝ ∙ w)ᗮ (dimension d - 1) to find ≤ d + 1 indices
  have hdim_orth : Module.finrank ℝ (ℝ ∙ w)ᗮ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; norm_num at hw1
    have hspan : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hw_ne
    rw [hspan, finrank_euclideanSpace_fin] at hsum
    omega
  let eW : (ℝ ∙ w)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ w)ᗮ).reindex (finCongr hdim_orth)).repr
  let projE : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    eW.toLinearEquiv.toLinearMap.comp
      ((projAlongLM w).codRestrict (ℝ ∙ w)ᗮ fun x ↦ by
        simpa [projAlongLM_apply] using projAlong_mem_orth hw1 x)
  have hprojE_inj : ∀ x y : EuclideanSpace ℝ (Fin d),
      projE x = projE y ↔ projAlong w x = projAlong w y := by
    intro x y
    constructor
    · intro h
      have h1 := eW.injective h
      simpa [projAlongLM_apply] using congr_arg Subtype.val h1
    · intro h
      dsimp only [projE, LinearMap.comp_apply]
      congr 1
      exact Subtype.ext (by simpa [projAlongLM_apply] using h)
  let P_E : Finset (EuclideanSpace ℝ (Fin (d - 1))) := Finset.univ.image (projE ∘ p)
  let Q_E : Finset (EuclideanSpace ℝ (Fin (d - 1))) := Finset.univ.image (projE ∘ q)
  have hPE_inter : (convexHull ℝ (P_E : Set (EuclideanSpace ℝ (Fin (d - 1)))) ∩
      convexHull ℝ (Q_E : Set (EuclideanSpace ℝ (Fin (d - 1))))).Nonempty := by
    obtain ⟨x, hxP, hxQ⟩ := hinter
    have hPE_eq : (P_E : Set _) = projE '' range p := by
      ext y; simp [P_E]
    have hQE_eq : (Q_E : Set _) = projE '' range q := by
      ext y; simp [Q_E]
    have hx_orth : x ∈ (ℝ ∙ w)ᗮ := by
      have hsub : convexHull ℝ (projAlong w '' range p) ⊆ ((ℝ ∙ w)ᗮ : Set _) :=
        convexHull_min (by rintro _ ⟨a, _, rfl⟩; exact projAlong_mem_orth hw1 a)
          (ℝ ∙ w)ᗮ.convex
      exact hsub hxP
    have hproj_x : projAlong w x = x := by
      have hwx : inner ℝ w x = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx_orth
      rw [projAlong_eq, hwx, zero_smul, sub_zero]
    have hxP' : projAlong w x ∈ projAlong w '' convexHull ℝ (range p) := by
      rw [projAlong_image_convexHull, hproj_x]; exact hxP
    have hxQ' : projAlong w x ∈ projAlong w '' convexHull ℝ (range q) := by
      rw [projAlong_image_convexHull, hproj_x]; exact hxQ
    obtain ⟨a, ha, hax⟩ := hxP'
    obtain ⟨b, hb, hbx⟩ := hxQ'
    have hab : projE a = projE b := (hprojE_inj a b).mpr (hax.trans hbx.symm)
    refine ⟨projE a, ?_, ?_⟩
    · rw [hPE_eq, ← projE.image_convexHull]; exact ⟨a, ha, rfl⟩
    · rw [hab, hQE_eq, ← projE.image_convexHull]; exact ⟨b, hb, rfl⟩
  obtain ⟨P0, Q0, hP0, hQ0, hPQ0_not, hcard0⟩ := thm_kirchberger P_E Q_E hPE_inter
  have hliftP : ∀ y ∈ P0, ∃ i : Fin n, projE (p i) = y := by
    intro y hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hP0 hy)
    exact ⟨i, hi⟩
  have hliftQ : ∀ y ∈ Q0, ∃ j : Fin m, projE (q j) = y := by
    intro y hy
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hQ0 hy)
    exact ⟨j, hj⟩
  let I0 : Finset (Fin n) := P0.attach.image (fun y ↦ (hliftP y.1 y.2).choose)
  let J0 : Finset (Fin m) := Q0.attach.image (fun y ↦ (hliftQ y.1 y.2).choose)
  have hI0_img : (P0 : Set _) = projE '' (p '' (I0 : Set (Fin n))) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, I0]
    constructor
    · intro hy
      exact ⟨p (hliftP y hy).choose, ⟨(hliftP y hy).choose, ⟨y, hy, rfl⟩, rfl⟩,
        (hliftP y hy).choose_spec⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      rwa [(hliftP z hz).choose_spec]
  have hJ0_img : (Q0 : Set _) = projE '' (q '' (J0 : Set (Fin m))) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, J0]
    constructor
    · intro hy
      exact ⟨q (hliftQ y hy).choose, ⟨(hliftQ y hy).choose, ⟨y, hy, rfl⟩, rfl⟩,
        (hliftQ y hy).choose_spec⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      rwa [(hliftQ z hz).choose_spec]
  -- Pad S0 = inl '' I0 ∪ inr '' J0 to a set S of exact cardinality d + 1
  let S0 : Finset (Fin n ⊕ Fin m) :=
    I0.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J0.map ⟨Sum.inr, Sum.inr_injective⟩
  have hS0_card : S0.card ≤ d + 1 := by
    have h1 : I0.card ≤ P0.card := Finset.card_image_le.trans (by simp)
    have h2 : J0.card ≤ Q0.card := Finset.card_image_le.trans (by simp)
    have h3 : S0.card ≤ I0.card + J0.card :=
      (Finset.card_union_le _ _).trans (by rw [Finset.card_map, Finset.card_map])
    omega
  have huniv_card : d + 1 ≤ Fintype.card (Fin n ⊕ Fin m) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hnm
  obtain ⟨S, hS0_sub, hS_card⟩ :=
    Finset.exists_superset_card_eq hS0_card huniv_card
  let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ Sum.inl i ∈ S)
  let J : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ S)
  have hIJ_card : I.card + J.card = d + 1 := by
    have hS_eq : S = I.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext s
      cases s with
      | inl i => simp [I]
      | inr j => simp [J]
    have hdisj : Disjoint (I.map ⟨Sum.inl, Sum.inl_injective⟩)
        (J.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨j, _, h⟩ := Finset.mem_map.mp h2
      simp at h
    rw [← hS_card, hS_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hI0_sub : I0 ⊆ I := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0_sub (Finset.mem_union_left _ (by simpa using hi))⟩
  have hJ0_sub : J0 ⊆ J := fun j hj ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hS0_sub (Finset.mem_union_right _ (by simpa using hj))⟩
  -- Step 2: Obtain convex combination in CH(projE(p '' I)) ∩ CH(projE(q '' J)), then blend with
  -- strictly positive uniform weights to build w' within ε/2 of w
  obtain ⟨z0, hzP0, hzQ0⟩ := hPQ0_not
  rw [hI0_img, ← projE.image_convexHull] at hzP0
  rw [hJ0_img, ← projE.image_convexHull] at hzQ0
  obtain ⟨xP, hxP_hull, hxP_eq⟩ := hzP0
  obtain ⟨xQ, hxQ_hull, hxQ_eq⟩ := hzQ0
  have hxP_I : xP ∈ convexHull ℝ ((I.image p : Finset _) : Set _) := by
    rw [Finset.coe_image]
    exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hI0_sub)) hxP_hull
  have hxQ_J : xQ ∈ convexHull ℝ ((J.image q : Finset _) : Set _) := by
    rw [Finset.coe_image]
    exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hJ0_sub)) hxQ_hull
  have hp_inj : Function.Injective p := (hgp.injective (by omega)).comp Sum.inl_injective
  have hq_inj : Function.Injective q := (hgp.injective (by omega)).comp Sum.inr_injective
  rw [Finset.convexHull_eq] at hxP_I hxQ_J
  obtain ⟨wP, hwP_nn, hwP_sum, hwP_eq⟩ := hxP_I
  obtain ⟨wQ, hwQ_nn, hwQ_sum, hwQ_eq⟩ := hxQ_J
  rw [Finset.centerMass_eq_of_sum_1 _ _ hwP_sum] at hwP_eq
  rw [Finset.centerMass_eq_of_sum_1 _ _ hwQ_sum] at hwQ_eq
  simp only [id_eq] at hwP_eq hwQ_eq
  let lam : Fin n → ℝ := fun i ↦ wP (p i)
  let mu : Fin m → ℝ := fun j ↦ wQ (q j)
  have hlam_nn : ∀ i ∈ I, 0 ≤ lam i := fun i hi ↦ hwP_nn (p i) (Finset.mem_image_of_mem _ hi)
  have hmu_nn : ∀ j ∈ J, 0 ≤ mu j := fun j hj ↦ hwQ_nn (q j) (Finset.mem_image_of_mem _ hj)
  have hlam_sum : ∑ i ∈ I, lam i = 1 := by
    rw [← Finset.sum_image (fun a _ b _ h ↦ hp_inj h)]; exact hwP_sum
  have hmu_sum : ∑ j ∈ J, mu j = 1 := by
    rw [← Finset.sum_image (fun a _ b _ h ↦ hq_inj h)]; exact hwQ_sum
  have hxP_sum : ∑ i ∈ I, lam i • p i = xP := by
    simpa [lam, Finset.sum_image (fun a _ b _ h ↦ hp_inj h)] using hwP_eq
  have hxQ_sum : ∑ j ∈ J, mu j • q j = xQ := by
    simpa [mu, Finset.sum_image (fun a _ b _ h ↦ hq_inj h)] using hwQ_eq
  have hI_ne : I.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hlam_sum; norm_num at hlam_sum
  have hJ_ne : J.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hmu_sum; norm_num at hmu_sum
  have hI_pos : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr hI_ne
  have hJ_pos : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJ_ne
  -- Key affine-independence consequence on S: any (∑_I a_i = 1, ∑_J b_j = 1) has
  -- ∑_I a_i p_i ≠ ∑_J b_j q_j
  have hS_ind : AffineIndependent ℝ (fun s : S ↦ pts s.1) := hgp.affineIndependent (by omega)
  have hdiff_ne : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ),
      ∑ i ∈ I, a i = 1 → ∑ j ∈ J, b j = 1 →
      ∑ i ∈ I, a i • p i - ∑ j ∈ J, b j • q j ≠ 0 := by
    intro a b ha hb h0
    let c : S → ℝ := fun s ↦ match s.1 with
      | Sum.inl i => a i
      | Sum.inr j => -b j
    have hc_sum : ∑ s : S, c s = 0 := by
      have hS_eq : S = I.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          J.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext s; cases s with | inl i => simp [I] | inr j => simp [J]
      have hdisj : Disjoint (I.map ⟨Sum.inl, Sum.inl_injective⟩)
          (J.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨j, _, h⟩ := Finset.mem_map.mp h2; simp at h
      let cFull : Fin n ⊕ Fin m → ℝ := Sum.elim a (fun j ↦ -b j)
      have h1 : ∑ s : S, c s = ∑ s ∈ S, cFull s := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        cases hs : s.1 <;> simp [c, cFull, hs]
      rw [h1, hS_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      simp [cFull, Finset.sum_neg_distrib, ha, hb]
    have hc_vec : ∑ s : S, c s • pts s.1 = 0 := by
      let cFull : Fin n ⊕ Fin m → ℝ := Sum.elim a (fun j ↦ -b j)
      have h1 : ∑ s : S, c s • pts s.1 = ∑ s ∈ S, cFull s • pts s := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        cases hs : s.1 <;> simp [c, cFull, hs]
      have hS_eq : S = I.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          J.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext s; cases s with | inl i => simp [I] | inr j => simp [J]
      have hdisj : Disjoint (I.map ⟨Sum.inl, Sum.inl_injective⟩)
          (J.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨j, _, h⟩ := Finset.mem_map.mp h2; simp at h
      rw [h1, hS_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, cFull, Sum.elim_inl, Sum.elim_inr, neg_smul,
        Finset.sum_neg_distrib]
      simpa [p, q, sub_eq_add_neg] using h0
    have hall0 := (affineIndependent_iff.mp hS_ind) Finset.univ c hc_sum hc_vec
    have ha0 : ∀ i ∈ I, a i = 0 := by
      intro i hi
      have hmem : Sum.inl i ∈ S := (Finset.mem_filter.mp hi).2
      simpa [c] using hall0 ⟨Sum.inl i, hmem⟩ (Finset.mem_univ _)
    have hsum0 : ∑ i ∈ I, a i = 0 := Finset.sum_eq_zero ha0
    linarith
  let u₀ : EuclideanSpace ℝ (Fin d) := xP - xQ
  have hu₀_ne : u₀ ≠ 0 := by
    dsimp only [u₀]
    rw [← hxP_sum, ← hxQ_sum]
    exact hdiff_ne lam mu hlam_sum hmu_sum
  have hproj_u₀ : projAlong w u₀ = 0 := by
    have h1 : projAlong w xP = projAlong w xQ := (hprojE_inj xP xQ).mp (hxP_eq.trans hxQ_eq.symm)
    have h2 : projAlong w u₀ = projAlong w xP - projAlong w xQ := by
      simpa [u₀, projAlongLM_apply] using (projAlongLM w).map_sub xP xQ
    rw [h2, h1, sub_self]
  let α : ℝ := inner ℝ w u₀
  have hu₀_eq : u₀ = α • w := by
    have h1 := projAlong_eq w u₀
    rw [hproj_u₀] at h1
    exact sub_eq_zero.mp h1.symm
  have hα_ne : α ≠ 0 := fun h0 ↦ hu₀_ne (by rw [hu₀_eq, h0, zero_smul])
  have habsα_pos : 0 < |α| := abs_pos.mpr hα_ne
  let sgn : ℝ := if 0 < α then 1 else -1
  have hsgn_mul : sgn * α = |α| := by
    dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · push Not at h; rw [neg_one_mul, abs_of_nonpos h]
  let c₀ : EuclideanSpace ℝ (Fin d) :=
    ∑ i ∈ I, (I.card : ℝ)⁻¹ • p i - ∑ j ∈ J, (J.card : ℝ)⁻¹ • q j
  let M : ℝ := ‖c₀ - u₀‖ + 1
  have hM_pos : 0 < M := by positivity
  let t : ℝ := min (1 / 2) (|α| * min ε 1 / (8 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let lam' : Fin n → ℝ := fun i ↦ (1 - t) * lam i + t * (I.card : ℝ)⁻¹
  let mu' : Fin m → ℝ := fun j ↦ (1 - t) * mu j + t * (J.card : ℝ)⁻¹
  have hlam'_pos : ∀ i ∈ I, 0 < lam' i := fun i hi ↦ by
    dsimp [lam']
    have h1 : 0 ≤ (1 - t) * lam i := mul_nonneg (by linarith) (hlam_nn i hi)
    have h2 : 0 < t * (I.card : ℝ)⁻¹ := by positivity
    linarith
  have hmu'_pos : ∀ j ∈ J, 0 < mu' j := fun j hj ↦ by
    dsimp [mu']
    have h1 : 0 ≤ (1 - t) * mu j := mul_nonneg (by linarith) (hmu_nn j hj)
    have h2 : 0 < t * (J.card : ℝ)⁻¹ := by positivity
    linarith
  have hlam'_sum : ∑ i ∈ I, lam' i = 1 := by
    simp only [lam', Finset.sum_add_distrib, ← Finset.mul_sum, hlam_sum, mul_one,
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm (I.card : ℝ), inv_mul_cancel₀ hI_pos.ne', mul_one]
    ring
  have hmu'_sum : ∑ j ∈ J, mu' j = 1 := by
    simp only [mu', Finset.sum_add_distrib, ← Finset.mul_sum, hmu_sum, mul_one,
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm (J.card : ℝ), inv_mul_cancel₀ hJ_pos.ne', mul_one]
    ring
  let ut : EuclideanSpace ℝ (Fin d) := ∑ i ∈ I, lam' i • p i - ∑ j ∈ J, mu' j • q j
  have hut_ne : ut ≠ 0 := hdiff_ne lam' mu' hlam'_sum hmu'_sum
  have hut_eq : ut = u₀ + t • (c₀ - u₀) := by
    have hP : ∑ i ∈ I, lam' i • p i = (1 - t) • xP + t • ∑ i ∈ I, (I.card : ℝ)⁻¹ • p i := by
      simp only [lam', add_smul, Finset.sum_add_distrib, ← hxP_sum, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
    have hQ : ∑ j ∈ J, mu' j • q j = (1 - t) • xQ + t • ∑ j ∈ J, (J.card : ℝ)⁻¹ • q j := by
      simp only [mu', add_smul, Finset.sum_add_distrib, ← hxQ_sum, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
    dsimp [ut, c₀, u₀]
    rw [hP, hQ]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  let z' : EuclideanSpace ℝ (Fin d) := |α|⁻¹ • (sgn • ut)
  have hz'_dist : ‖z' - w‖ < min ε 1 / 4 := by
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hdiff_eq : z' - w = (|α|⁻¹ * sgn * t) • (c₀ - u₀) := by
      have h1 : |α|⁻¹ • (sgn • u₀) = w := by
        rw [hu₀_eq, smul_smul, smul_smul, mul_assoc, hsgn_mul,
          inv_mul_cancel₀ habsα_pos.ne', one_smul]
      dsimp [z']
      rw [hut_eq, smul_add, smul_add, h1, add_sub_cancel_left]
      simp only [smul_smul]
      ring_nf
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos habsα_pos,
      hsgn_abs, mul_one, abs_of_pos ht_pos]
    have ht_le : t ≤ |α| * min ε 1 / (8 * M) := min_le_right _ _
    have hnorm_lt : ‖c₀ - u₀‖ < M := by dsimp [M]; linarith
    have hmul : |α|⁻¹ * t * ‖c₀ - u₀‖ < |α|⁻¹ * (|α| * min ε 1 / (8 * M)) * M := by
      calc |α|⁻¹ * t * ‖c₀ - u₀‖
          ≤ |α|⁻¹ * (|α| * min ε 1 / (8 * M)) * ‖c₀ - u₀‖ := by
            gcongr
        _ < |α|⁻¹ * (|α| * min ε 1 / (8 * M)) * M := by
            refine mul_lt_mul_of_pos_left hnorm_lt (by positivity)
    have hsimp : |α|⁻¹ * (|α| * min ε 1 / (8 * M)) * M = min ε 1 / 8 := by
      field_simp [habsα_pos.ne', hM_pos.ne']
    have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
    linarith
  have hz'_lt_half : ‖z' - w‖ < 1 / 2 := by
    have : min ε 1 ≤ 1 := min_le_right _ _
    linarith
  let w' : EuclideanSpace ℝ (Fin d) := ‖z'‖⁻¹ • z'
  have hz'_ne : z' ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, hw1] at hz'_lt_half
    linarith
  have hw'1 : ‖w'‖ = 1 := by
    simp only [w', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hz'_ne).ne']
  have hw'_dist : dist w' w < ε / 2 := by
    rw [dist_eq_norm]
    have h1 := norm_normalize_sub_le hw1 hz'_lt_half
    have h2 : min ε 1 ≤ ε := min_le_left _ _
    linarith
  -- w' eliminates even non-strict linear separability of P and Q in (ℝ ∙ w')ᗮ!
  have hw'_not_sep : ¬ LinearlySeparableIn (ℝ ∙ w')ᗮ
      (projAlong w' '' range p) (projAlong w' '' range q) := by
    intro hsep
    rw [linearlySeparableIn_iff] at hsep
    obtain ⟨v, c, hv_orth, hv1, hP_le, hQ_ge⟩ := hsep
    have hvw' : inner ℝ v w' = 0 := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at hv_orth
      exact hv_orth
    have hv_ut : inner ℝ v ut = 0 := by
      have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
      have hcoef_ne : ‖z'‖⁻¹ * |α|⁻¹ * sgn ≠ 0 :=
        mul_ne_zero (mul_ne_zero (inv_ne_zero (norm_pos_iff.mpr hz'_ne).ne')
          (inv_ne_zero habsα_pos.ne')) hsgn_ne
      have hw'_ut : w' = (‖z'‖⁻¹ * |α|⁻¹ * sgn) • ut := by
        dsimp [w', z']; simp only [smul_smul]; ring_nf
      rw [hw'_ut, real_inner_smul_right] at hvw'
      exact (mul_eq_zero.mp hvw').resolve_left hcoef_ne
    have hp_le : ∀ i ∈ I, inner ℝ v (p i) ≤ c := by
      intro i _
      have := hP_le (projAlong w' (p i)) ⟨p i, ⟨i, rfl⟩, rfl⟩
      rwa [inner_projAlong_of_inner_eq_zero hvw'] at this
    have hq_ge : ∀ j ∈ J, c ≤ inner ℝ v (q j) := by
      intro j _
      have := hQ_ge (projAlong w' (q j)) ⟨q j, ⟨j, rfl⟩, rfl⟩
      rwa [inner_projAlong_of_inner_eq_zero hvw'] at this
    have hsum_zero : ∑ i ∈ I, lam' i * (c - inner ℝ v (p i)) +
        ∑ j ∈ J, mu' j * (inner ℝ v (q j) - c) = 0 := by
      have h1 : ∑ i ∈ I, lam' i * (c - inner ℝ v (p i)) =
          c - inner ℝ v (∑ i ∈ I, lam' i • p i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam'_sum, one_mul,
          inner_sum, real_inner_smul_right]
      have h2 : ∑ j ∈ J, mu' j * (inner ℝ v (q j) - c) =
          inner ℝ v (∑ j ∈ J, mu' j • q j) - c := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmu'_sum, one_mul,
          inner_sum, real_inner_smul_right]
      rw [h1, h2]
      have hsub : inner ℝ v (∑ i ∈ I, lam' i • p i) - inner ℝ v (∑ j ∈ J, mu' j • q j) = 0 := by
        rw [← inner_sub_right]; exact hv_ut
      linarith
    have h1_nn : 0 ≤ ∑ i ∈ I, lam' i * (c - inner ℝ v (p i)) :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hlam'_pos i hi).le (sub_nonneg.mpr (hp_le i hi))
    have h2_nn : 0 ≤ ∑ j ∈ J, mu' j * (inner ℝ v (q j) - c) :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (hmu'_pos j hj).le (sub_nonneg.mpr (hq_ge j hj))
    have h1_zero : ∑ i ∈ I, lam' i * (c - inner ℝ v (p i)) = 0 := by linarith
    have h2_zero : ∑ j ∈ J, mu' j * (inner ℝ v (q j) - c) = 0 := by linarith
    have hall_eq : ∀ s ∈ S, inner ℝ v (pts s) = c := by
      intro s hs
      cases s with
      | inl i =>
        have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
          mul_nonneg (hlam'_pos k hk).le (sub_nonneg.mpr (hp_le k hk))).mp h1_zero i hi
        have h0 := (mul_eq_zero.mp hterm).resolve_left (hlam'_pos i hi).ne'
        change inner ℝ v (p i) = c
        linarith
      | inr j =>
        have hj : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
          mul_nonneg (hmu'_pos k hk).le (sub_nonneg.mpr (hq_ge k hk))).mp h2_zero j hj
        have h0 := (mul_eq_zero.mp hterm).resolve_left (hmu'_pos j hj).ne'
        change inner ℝ v (q j) = c
        linarith
    -- Every difference of points in S lies in (ℝ ∙ v)ᗮ (dimension d - 1), contradicting |S| = d + 1
    have hVS_le : vectorSpan ℝ (range (fun s : S ↦ pts s.1)) ≤ (ℝ ∙ v)ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      change pts a.1 -ᵥ pts b.1 ∈ (ℝ ∙ v)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, inner_sub_right,
        hall_eq a.1 a.2, hall_eq b.1 b.2, sub_self]
    have hdim_VS : Module.finrank ℝ (vectorSpan ℝ (range (fun s : S ↦ pts s.1))) = d := by
      have hcardS : Fintype.card S = d + 1 := by simpa using hS_card
      have h1 := hS_ind.finrank_vectorSpan hcardS
      exact h1
    have hdim_v : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv1; norm_num at hv1
      rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hsum
      omega
    have hle := Submodule.finrank_mono hVS_le
    omega
  -- Step 3: Non-separability is open on the unit sphere around w'
  let P_fin : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image p
  let Q_fin : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image q
  have hP_coe : (P_fin : Set _) = range p := by ext x; simp [P_fin]
  have hQ_coe : (Q_fin : Set _) = range q := by ext x; simp [Q_fin]
  have hopen_nonsep : IsOpen {u : EuclideanSpace ℝ (Fin d) |
      ‖u‖ = 1 ∧ LinearlySeparableIn (ℝ ∙ u)ᗮ
        (projAlong u '' (P_fin : Set _)) (projAlong u '' (Q_fin : Set _))}ᶜ :=
    (isClosed_unit_linearlySeparable P_fin Q_fin).isOpen_compl
  have hw'_mem : w' ∈ {u : EuclideanSpace ℝ (Fin d) |
      ‖u‖ = 1 ∧ LinearlySeparableIn (ℝ ∙ u)ᗮ
        (projAlong u '' (P_fin : Set _)) (projAlong u '' (Q_fin : Set _))}ᶜ := by
    rintro ⟨_, hsep⟩
    rw [hP_coe, hQ_coe] at hsep
    exact hw'_not_sep hsep
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen_nonsep w' hw'_mem
  -- Step 4: Avoid finitely many ≤ (d - 1)-dimensional subspaces vectorSpan (pts '' T) for |T| ≤ d
  let subSets : Finset (Finset (Fin n ⊕ Fin m)) :=
    Finset.univ.filter (fun T : Finset (Fin n ⊕ Fin m) ↦ T.card ≤ d)
  let vecSet : Finset (Fin n ⊕ Fin m) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun T ↦ (vectorSpan ℝ (pts '' (T : Set _)) : Set _)
  have hG_dense : ∀ F : Finset (Finset (Fin n ⊕ Fin m)), F ⊆ subSets →
      IsOpen (⋂ T ∈ F, (vecSet T)ᶜ) ∧ Dense (⋂ T ∈ F, (vecSet T)ᶜ) := by
    intro F
    induction F using Finset.induction with
    | empty => intro _; simp [isOpen_univ, dense_univ]
    | @insert T F hTF ih =>
      intro hsub
      have hF := ih (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx))
      have hT_card : T.card ≤ d := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self T F))).2
      have hne_top : vectorSpan ℝ (pts '' (T : Set _)) ≠ ⊤ := by
        intro htop
        have hfin : Module.finrank ℝ (vectorSpan ℝ (pts '' (T : Set _))) = d := by
          rw [htop, finrank_top, finrank_euclideanSpace_fin]
        by_cases hTe : T.Nonempty
        · have hle := finrank_vectorSpan_le_sub_one (T.image pts) (hTe.image pts)
          rw [Finset.coe_image] at hle
          have hcard_le : (T.image pts).card ≤ d := Finset.card_image_le.trans hT_card
          have hpos : 0 < (T.image pts).card := Finset.card_pos.mpr (hTe.image pts)
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hTe
          subst hTe
          rw [Finset.coe_empty, Set.image_empty, vectorSpan_empty, finrank_bot] at hfin
          omega
      have hT := isOpen_dense_compl_proper_submodule _ hne_top
      have heq : (⋂ A ∈ insert T F, (vecSet A)ᶜ) = (vecSet T)ᶜ ∩ (⋂ A ∈ F, (vecSet A)ᶜ) := by
        ext y; simp
      rw [heq]
      refine ⟨hT.1.inter hF.1, ?_⟩
      rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨x, ⟨hxU, hxT⟩, hxF⟩ :=
        hF.2.inter_open_nonempty (U ∩ (vecSet T)ᶜ) (hU.inter hT.1)
          (hT.2.inter_open_nonempty U hU hUne)
      exact ⟨x, hxU, hxT, hxF⟩
  have hG := hG_dense subSets (Finset.Subset.refl _)
  let η : ℝ := min (min (δ / 3) (ε / 6)) (1 / 3)
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  obtain ⟨z, hz_ball, hz_G⟩ := hG.2.inter_open_nonempty (Metric.ball w' η) Metric.isOpen_ball
    ⟨w', Metric.mem_ball_self hη_pos⟩
  have hz_norm_lt : ‖z - w'‖ < 1 / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have : η ≤ 1 / 3 := min_le_right _ _
    linarith
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, hw'1] at hz_norm_lt; linarith
  let w'' : EuclideanSpace ℝ (Fin d) := ‖z‖⁻¹ • z
  have hw''1 : ‖w''‖ = 1 := by
    simp only [w'', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hz_ne).ne']
  have hw''_w' : dist w'' w' < min δ (ε / 2) := by
    rw [dist_eq_norm]
    have h1 := norm_normalize_sub_le hw'1 hz_norm_lt
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have h2 : η ≤ δ / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
    have h3 : η ≤ ε / 6 := le_trans (min_le_left _ _) (min_le_right _ _)
    exact lt_min (by linarith) (by linarith)
  refine ⟨w'', hw''1, ?_, ?_, ?_⟩
  · calc dist w'' w ≤ dist w'' w' + dist w' w := dist_triangle w'' w' w
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_lt_of_le hw''_w' (min_le_right _ _)) hw'_dist
      _ = ε := by ring
  · intro hsep
    have hmem : w'' ∈ Metric.ball w' δ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hw''_w' (min_le_left _ _))
    have hnot := hδ_ball hmem
    apply hnot
    refine ⟨hw''1, ?_⟩
    rwa [hP_coe, hQ_coe]
  · intro T hT_card
    have hT_mem : T ∈ subSets := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_card⟩
    have hz_not : z ∉ vectorSpan ℝ (pts '' (T : Set _)) := by
      have := Set.mem_iInter.mp hz_G T
      exact Set.mem_iInter.mp this hT_mem
    have hw''_not : w'' ∉ vectorSpan ℝ (pts '' (T : Set _)) := by
      intro hmem
      have hz_mem : z ∈ vectorSpan ℝ (pts '' (T : Set _)) := by
        have := Submodule.smul_mem _ ‖z‖ hmem
        simpa [w'', smul_smul, (norm_pos_iff.mpr hz_ne).ne'] using this
      exact hz_not hz_mem
    have hT_ind : AffineIndependent ℝ (fun s : T ↦ pts s.1) := hgp.affineIndependent (by omega)
    rw [affineIndependent_iff]
    intro F c hc_sum hc_vec
    let u : EuclideanSpace ℝ (Fin d) := ∑ s ∈ F, c s • pts s.1
    have hproj_u : projAlong w'' u = 0 := by
      have hlin : projAlong w'' u = ∑ s ∈ F, c s • projAlong w'' (pts s.1) := by
        simp only [u, ← projAlongLM_apply, map_sum, map_smul]
      exact hlin.trans hc_vec
    have hu_eq : u = inner ℝ w'' u • w'' := by
      have h1 := projAlong_eq w'' u
      rw [hproj_u] at h1
      exact sub_eq_zero.mp h1.symm
    have hu_mem : u ∈ vectorSpan ℝ (pts '' (T : Set _)) := by
      by_cases hFe : F.Nonempty
      · obtain ⟨s₀, hs₀⟩ := hFe
        have hsum_sub : u = ∑ s ∈ F, c s • (pts s.1 - pts s₀.1) := by
          simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum, zero_smul,
            sub_zero]
        rw [hsum_sub]
        refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
        have hmem1 : pts s.1 ∈ pts '' (T : Set _) := ⟨s.1, s.2, rfl⟩
        have hmem0 : pts s₀.1 ∈ pts '' (T : Set _) := ⟨s₀.1, s₀.2, rfl⟩
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hmem1 hmem0
      · rw [Finset.not_nonempty_iff_eq_empty] at hFe
        simp [u, hFe]
    have hinner0 : inner ℝ w'' u = 0 := by
      by_contra hne
      apply hw''_not
      have hsmul : (inner ℝ w'' u)⁻¹ • (inner ℝ w'' u • w'') ∈ vectorSpan ℝ (pts '' (T : Set _)) :=
        hu_eq ▸ Submodule.smul_mem _ (inner ℝ w'' u)⁻¹ hu_mem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
    have hu0 : u = 0 := by rw [hu_eq, hinner0, zero_smul]
    exact affineIndependent_iff.mp hT_ind F c hc_sum hu0

/-- **Counterexample to unguarded Lemma 5 (`lem:projfix`) when `n + m ≤ d`**:
for `d = 2` and `n = m = 1` (`P = {(0, 0)}, Q = {(0, 1)}`, in general position), projecting along
`w = (0, 1)` makes `CH(P') ∩ CH(Q') ≠ ∅`, yet for *every* unit vector `w''`, the two projected
singletons in the `1`-dimensional line `(ℝ ∙ w'')ᗮ` remain linearly separable. -/
theorem lem_projfix_counterexample :
    ∃ (pts : Fin 1 ⊕ Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.InGeneralPosition pts ∧ ‖w‖ = 1 ∧
      (convexHull ℝ (projAlong w '' range (pts ∘ Sum.inl)) ∩
        convexHull ℝ (projAlong w '' range (pts ∘ Sum.inr))).Nonempty ∧
      ∀ w'' : EuclideanSpace ℝ (Fin 2), ‖w''‖ = 1 →
        LinearlySeparableIn (ℝ ∙ w'')ᗮ
          (projAlong w'' '' range (pts ∘ Sum.inl))
          (projAlong w'' '' range (pts ∘ Sum.inr)) := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let q0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let pts : Fin 1 ⊕ Fin 1 → EuclideanSpace ℝ (Fin 2) := Sum.elim (fun _ ↦ p0) (fun _ ↦ q0)
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hw1 : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, w]
    nlinarith [norm_nonneg w]
  have hgp : EuclideanSpace.InGeneralPosition pts := by
    have hpq : p0 ≠ q0 := by
      intro h; have := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) h
      norm_num [p0, q0] at this
    rw [EuclideanSpace.inGeneralPosition_iff]
    intro S _
    rw [affineIndependent_iff]
    intro F c hc_sum hc_vec s hs
    have h1 : ∀ a b : Fin 1 ⊕ Fin 1, a ≠ b → pts a ≠ pts b := by
      intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl j => exact absurd (congr_arg Sum.inl (Subsingleton.elim i j)) hab
        | inr j => exact hpq
      | inr i =>
        cases b with
        | inl j => exact hpq.symm
        | inr j => exact absurd (congr_arg Sum.inr (Subsingleton.elim i j)) hab
    have h2 : F.card ≤ 2 := by
      calc F.card ≤ Fintype.card S := Finset.card_le_univ F
        _ = S.card := Fintype.card_coe S
        _ ≤ Fintype.card (Fin 1 ⊕ Fin 1) := Finset.card_le_univ S
        _ = 2 := by decide
    by_cases hcard1 : F.card ≤ 1
    · have hFeq : F = {s} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hs, fun x hx ↦ Finset.card_le_one.mp hcard1 x hx s hs⟩
      rw [hFeq, Finset.sum_singleton] at hc_sum; exact hc_sum
    · have hcard2 : F.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard2
      rw [Finset.sum_pair hab] at hc_sum hc_vec
      have hcb : c b = -c a := by linarith
      rw [hcb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hc_vec
      have hsub_ne : pts a.1 - pts b.1 ≠ 0 :=
        sub_ne_zero.mpr (h1 a.1 b.1 (fun h ↦ hab (Subtype.ext h)))
      have hca : c a = 0 := (smul_eq_zero.mp hc_vec).resolve_right hsub_ne
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hca
      · rcases Finset.mem_singleton.mp hs' with rfl; linarith
  refine ⟨pts, w, hgp, hw1, ?_, ?_⟩
  · refine ⟨0, ?_, ?_⟩
    · apply subset_convexHull ℝ
      refine ⟨p0, ⟨0, rfl⟩, ?_⟩
      have hp0_zero : p0 = 0 := by ext i; fin_cases i <;> simp [p0]
      rw [projAlong_eq, hp0_zero, inner_zero_right, zero_smul, sub_zero]
    · apply subset_convexHull ℝ
      refine ⟨q0, ⟨0, rfl⟩, ?_⟩
      rw [projAlong_eq]
      have hinner : inner ℝ w q0 = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [w, q0]
      rw [hinner, one_smul]
      ext i; fin_cases i <;> simp [q0, w]
  · intro w'' hw''1
    rw [linearlySeparableIn_iff]
    let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-w''.ofLp 1, w''.ofLp 0]
    have hv0_orth : v0 ∈ (ℝ ∙ w'')ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [v0]; ring
    have hv0_norm : ‖v0‖ = 1 := by
      have hsq : ‖v0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hwsq := EuclideanSpace.norm_sq_eq w''
        rw [hw''1, one_pow, Fin.sum_univ_two] at hwsq
        simp only [v0, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hwsq ⊢
        linarith
      nlinarith [norm_nonneg v0]
    by_cases hle : inner ℝ v0 (projAlong w'' p0) ≤ inner ℝ v0 (projAlong w'' q0)
    · refine ⟨v0, inner ℝ v0 (projAlong w'' p0), hv0_orth, hv0_norm, ?_, ?_⟩
      · rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩; exact le_rfl
      · rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩; exact hle
    · refine ⟨-v0, inner ℝ (-v0) (projAlong w'' p0), Submodule.neg_mem _ hv0_orth,
        by simpa using hv0_norm, ?_, ?_⟩
      · rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩; exact le_rfl
      · rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩
        simp only [pts, Function.comp_apply, Sum.elim_inr, inner_neg_left]
        linarith

end Papers.arxiv_2105_09047

end
