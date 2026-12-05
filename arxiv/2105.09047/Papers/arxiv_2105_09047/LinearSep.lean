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

public import Papers.arxiv_2105_09047.Defs
public import Mathlib.Analysis.Convex.Intrinsic
public import PaperLib.Topology.Dimension.GeneralPosition

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 2: Linear Separability and Theorem 2 (`arXiv:2105.09047`)

This module formalizes Observation 1, Fact 1, Lemma 1, and Theorem 2 of *Obstructing Classification
via Projection* (`arXiv:2105.09047`). Theorem 1 (Kirchberger's theorem) is in
`Papers.arxiv_2105_09047.Kirchberger` and Lemma 2 is in
`Papers.arxiv_2105_09047.NotAllLabels`.

## Main results

- `obs_projectcoeff_sum`, `obs_projectcoeff_convexHull`, `projAlong_image_convexHull`:
  Observation 1 (`obs:projectcoeff`).
- `fac_convexlinsep_strict`, `fac_convexlinsep_counterexample`,
  `fac_convexlinsep_nonempty_interior`, `fac_convexlinsep_general`: Fact 1 (`fac:convexlinsep`),
  with a general-position counterexample and two sharp repairs for the non-strict part.
- `lem_sepafterproj_strict`, `lem_sepafterproj_nonstrict`: Lemma 1 (`lem:sepafterproj`).
- `linearIndependent_normals_of_usesAllLabels`, `card_le_dim_of_usesAllLabels`, `thm_linsep`:
  Theorem 2 (`thm:linsep`) and the Section 2 remark that all `2^k` labels force `k ≤ d`.
-/

public section

namespace Papers.arxiv_2105_09047

open Set Finset

section Helpers

variable {d : ℕ}

private lemma convex_inner_lt (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | inner ℝ v x < c} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have h1 : a * inner ℝ v x < a * c := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * inner ℝ v y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private lemma convex_inner_gt (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | c < inner ℝ v x} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have h1 : a * c < a * inner ℝ v x := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * c ≤ b * inner ℝ v y := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private lemma convex_inner_le (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | inner ℝ v x ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
  have h1 : a * inner ℝ v x ≤ a * c := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * inner ℝ v y ≤ b * c := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

private lemma convex_inner_ge (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | c ≤ inner ℝ v x} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
  have h1 : a * c ≤ a * inner ℝ v x := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * c ≤ b * inner ℝ v y := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

private lemma exists_unit_mem_submodule {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hU : 0 < Module.finrank ℝ U) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ∈ U ∧ ‖v‖ = 1 := by
  have hne : U ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hU
    exact lt_irrefl 0 hU
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖u‖⁻¹ • u, U.smul_mem _ huU, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]

end Helpers

section Observation1

variable {d : ℕ}

/-- **Observation 1** (`obs:projectcoeff`, linear combinations): projecting along `w` preserves
finite linear combinations. -/
theorem obs_projectcoeff_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (p : ι → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    projAlong w (∑ i ∈ s, c i • p i) = ∑ i ∈ s, c i • projAlong w (p i) := by
  simp only [← projAlongLM_apply, map_sum, map_smul]

/-- Projecting along `w` commutes with taking the convex hull. -/
theorem projAlong_image_convexHull (w : EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    projAlong w '' convexHull ℝ P = convexHull ℝ (projAlong w '' P) := by
  have hfun : projAlong w = fun x ↦ projAlongLM w x :=
    funext fun x ↦ (projAlongLM_apply w x).symm
  rw [hfun]
  exact (projAlongLM w).image_convexHull P

/-- **Observation 1** (`obs:projectcoeff`, convex hull): if `x ∈ CH(P)`, then
`projAlong w x ∈ CH(projAlong w '' P)`. -/
theorem obs_projectcoeff_convexHull (w : EuclideanSpace ℝ (Fin d))
    {P : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ P) :
    projAlong w x ∈ convexHull ℝ (projAlong w '' P) := by
  rw [← projAlong_image_convexHull]
  exact mem_image_of_mem (projAlong w) hx

end Observation1

section Fact1

variable {d : ℕ}

/-- If `P` and `Q` are strictly linearly separable in `U`, then their convex hulls are disjoint. -/
theorem disjoint_convexHull_of_strictlyLinearlySeparableIn
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (h : StrictlyLinearlySeparableIn U P Q) :
    Disjoint (convexHull ℝ P) (convexHull ℝ Q) := by
  obtain ⟨v, c, -, -, hP, hQ⟩ := strictlyLinearlySeparableIn_iff.mp h
  have hSubP : convexHull ℝ P ⊆ {x | inner ℝ v x < c} := convexHull_min hP (convex_inner_lt v c)
  have hSubQ : convexHull ℝ Q ⊆ {x | c < inner ℝ v x} := convexHull_min hQ (convex_inner_gt v c)
  rw [Set.disjoint_left]
  intro x hxP hxQ
  have h1 : inner ℝ v x < c := hSubP hxP
  have h2 : c < inner ℝ v x := hSubQ hxQ
  linarith

/-- Inside any positive-dimensional linear subspace `U` of `ℝ^d`, two finite subsets `P, Q ⊆ U`
are strictly linearly separable in `U` iff their convex hulls are disjoint. -/
theorem strictlyLinearlySeparableIn_iff_disjoint_convexHull
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hU : 0 < Module.finrank ℝ U)
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (hPfin : P.Finite) (hQfin : Q.Finite)
    (hPU : P ⊆ (U : Set (EuclideanSpace ℝ (Fin d))))
    (hQU : Q ⊆ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    StrictlyLinearlySeparableIn U P Q ↔ Disjoint (convexHull ℝ P) (convexHull ℝ Q) := by
  refine ⟨disjoint_convexHull_of_strictlyLinearlySeparableIn, fun hdisj ↦ ?_⟩
  rw [strictlyLinearlySeparableIn_iff]
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · obtain ⟨v, hvU, hv1⟩ := exists_unit_mem_submodule hU
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact ⟨v, 0, hvU, hv1, by simp, by simp⟩
    · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v x) :=
        continuous_const.inner continuous_id
      obtain ⟨q₀, hq₀, hmin⟩ := hQfin.isCompact.exists_isMinOn hQne hcont.continuousOn
      refine ⟨v, inner ℝ v q₀ - 1, hvU, hv1, by simp, fun q hq ↦ ?_⟩
      have hle : inner ℝ v q₀ ≤ inner ℝ v q := hmin hq
      linarith
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · obtain ⟨v, hvU, hv1⟩ := exists_unit_mem_submodule hU
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v x) :=
      continuous_const.inner continuous_id
    obtain ⟨p₀, hp₀, hmax⟩ := hPfin.isCompact.exists_isMaxOn hPne hcont.continuousOn
    refine ⟨v, inner ℝ v p₀ + 1, hvU, hv1, fun p hp ↦ ?_, by simp⟩
    have hle : inner ℝ v p ≤ inner ℝ v p₀ := hmax hp
    linarith
  have hK : IsCompact (convexHull ℝ P) := hPfin.isCompact_convexHull ℝ
  have hC : IsClosed (convexHull ℝ Q) := (hQfin.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u₁, u₂, hfP, hu12, hfQ⟩ :=
    geometric_hahn_banach_compact_closed (convex_convexHull ℝ P) hK
      (convex_convexHull ℝ Q) hC hdisj
  let z : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
  have hz : ∀ x, inner ℝ z x = f x := fun x ↦ InnerProductSpace.toDual_symm_apply
  let zU : EuclideanSpace ℝ (Fin d) := U.starProjection z
  have hzU_mem : zU ∈ U := Submodule.starProjection_apply_mem U z
  have hzU_inner : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))), inner ℝ zU x = f x := by
    intro x hx
    rw [← hz x]
    have hmem : z - zU ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal z
    rw [Submodule.mem_orthogonal] at hmem
    have h1 : inner ℝ (z - zU) x = 0 := by
      rw [real_inner_comm]
      exact hmem x hx
    rw [inner_sub_left, sub_eq_zero] at h1
    exact h1.symm
  obtain ⟨p₀, hp₀⟩ := hPne
  obtain ⟨q₀, hq₀⟩ := hQne
  have hfp : f p₀ < u₁ := hfP p₀ (subset_convexHull ℝ P hp₀)
  have hfq : u₂ < f q₀ := hfQ q₀ (subset_convexHull ℝ Q hq₀)
  have hzU_ne : zU ≠ 0 := by
    intro h0
    have hp0 : f p₀ = 0 := by rw [← hzU_inner p₀ (hPU hp₀), h0, inner_zero_left]
    have hq0 : f q₀ = 0 := by rw [← hzU_inner q₀ (hQU hq₀), h0, inner_zero_left]
    linarith
  have hnorm_pos : 0 < ‖zU‖ := norm_pos_iff.mpr hzU_ne
  refine ⟨‖zU‖⁻¹ • zU, ((u₁ + u₂) / 2) / ‖zU‖, U.smul_mem _ hzU_mem, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
  · intro p hp
    rw [real_inner_smul_left, hzU_inner p (hPU hp), inv_mul_eq_div]
    exact div_lt_div_of_pos_right (lt_trans (hfP p (subset_convexHull ℝ P hp)) (by linarith))
      hnorm_pos
  · intro q hq
    rw [real_inner_smul_left, hzU_inner q (hQU hq), inv_mul_eq_div]
    exact div_lt_div_of_pos_right (lt_trans (by linarith) (hfQ q (subset_convexHull ℝ Q hq)))
      hnorm_pos

/-- **Fact 1** (`fac:convexlinsep`, strict part): two finite point sets `P, Q ⊆ ℝ^d` (`d ≥ 1`) are
strictly linearly separable iff `CH(P) ∩ CH(Q) = ∅`. -/
theorem fac_convexlinsep_strict (hd : 0 < d) {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (hPfin : P.Finite) (hQfin : Q.Finite) :
    StrictlyLinearlySeparable P Q ↔ Disjoint (convexHull ℝ P) (convexHull ℝ Q) := by
  have htop : StrictlyLinearlySeparable P Q ↔ StrictlyLinearlySeparableIn ⊤ P Q := by
    rw [strictlyLinearlySeparable_iff, strictlyLinearlySeparableIn_iff]
    exact ⟨fun ⟨v, c, hv, hP, hQ⟩ ↦ ⟨v, c, Submodule.mem_top, hv, hP, hQ⟩,
      fun ⟨v, c, _, hv, hP, hQ⟩ ↦ ⟨v, c, hv, hP, hQ⟩⟩
  rw [htop]
  exact strictlyLinearlySeparableIn_iff_disjoint_convexHull
    (by rw [finrank_top, finrank_euclideanSpace_fin]; exact hd)
    hPfin hQfin (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top)

/-- Helper: `finrank ℝ (ℝ ∙ w)ᗮ = d - 1` when `‖w‖ = 1`. -/
theorem finrank_orth_singleton {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    Module.finrank ℝ (ℝ ∙ w)ᗮ = d - 1 := by
  have hne : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    norm_num at hw
  have h1 : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hne
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
  rw [h1, finrank_euclideanSpace_fin] at hsum
  omega

/-- Strict linear separability in `(ℝ ∙ w)ᗮ` of projected finite sets (`d ≥ 2`, `‖w‖ = 1`) is
equivalent to disjointness of their projected convex hulls. -/
theorem strictlyLinearlySeparableIn_orth_iff (hd : 2 ≤ d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (hPfin : P.Finite) (hQfin : Q.Finite) :
    StrictlyLinearlySeparableIn (ℝ ∙ w)ᗮ (projAlong w '' P) (projAlong w '' Q) ↔
      Disjoint (convexHull ℝ (projAlong w '' P)) (convexHull ℝ (projAlong w '' Q)) :=
  strictlyLinearlySeparableIn_iff_disjoint_convexHull
    (by rw [finrank_orth_singleton hw]; omega)
    (hPfin.image _) (hQfin.image _)
    (by rintro _ ⟨p, _, rfl⟩; exact projAlong_mem_orth hw p)
    (by rintro _ ⟨q, _, rfl⟩; exact projAlong_mem_orth hw q)

/-- Weak linear separability implies `interior (CH P)` is disjoint from `CH Q` and `CH P` is
disjoint from `interior (CH Q)`. -/
theorem disjoint_interior_convexHull_of_linearlySeparable
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (h : LinearlySeparable P Q) :
    Disjoint (interior (convexHull ℝ P)) (convexHull ℝ Q) ∧
      Disjoint (convexHull ℝ P) (interior (convexHull ℝ Q)) := by
  obtain ⟨v, c, hv1, hP, hQ⟩ := linearlySeparable_iff.mp h
  have hSubP : convexHull ℝ P ⊆ {x | inner ℝ v x ≤ c} := convexHull_min hP (convex_inner_le v c)
  have hSubQ : convexHull ℝ Q ⊆ {x | c ≤ inner ℝ v x} := convexHull_min hQ (convex_inner_ge v c)
  constructor
  · rw [Set.disjoint_left]
    intro x hxInt hxQ
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxInt)
    have hmem : x + (r / 2) • v ∈ convexHull ℝ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), hv1, mul_one]
      linarith
    have hle : inner ℝ v (x + (r / 2) • v) ≤ c := hSubP hmem
    have hge : c ≤ inner ℝ v x := hSubQ hxQ
    simp only [inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv1, one_pow, mul_one] at hle
    linarith
  · rw [Set.disjoint_left]
    intro x hxP hxInt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxInt)
    have hmem : x - (r / 2) • v ∈ convexHull ℝ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (half_pos hr), hv1, mul_one]
      linarith
    have hle : inner ℝ v x ≤ c := hSubP hxP
    have hge : c ≤ inner ℝ v (x - (r / 2) • v) := hSubQ hmem
    simp only [inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv1, one_pow, mul_one] at hge
    linarith

/-- **Fact 1** (`fac:convexlinsep`, repaired non-strict part for full-dimensional convex hulls):
when both `CH(P)` and `CH(Q)` have nonempty interior in `ℝ^d`, `P` and `Q` are weakly linearly
separable iff `interior (CH P)` and `interior (CH Q)` are disjoint. -/
theorem fac_convexlinsep_nonempty_interior {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (hPint : (interior (convexHull ℝ P)).Nonempty)
    (hQint : (interior (convexHull ℝ Q)).Nonempty) :
    LinearlySeparable P Q ↔
      Disjoint (interior (convexHull ℝ P)) (interior (convexHull ℝ Q)) := by
  constructor
  · intro h
    exact (disjoint_interior_convexHull_of_linearlySeparable h).1.mono_right interior_subset
  · intro hdisj
    rw [linearlySeparable_iff]
    obtain ⟨f, u, hfP, hfQ⟩ :=
      geometric_hahn_banach_open_open (convex_convexHull ℝ P).interior isOpen_interior
        (convex_convexHull ℝ Q).interior isOpen_interior hdisj
    let z : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
    have hz : ∀ x, inner ℝ z x = f x := fun x ↦ InnerProductSpace.toDual_symm_apply
    have ⟨a₀, ha₀⟩ := hPint
    have ⟨b₀, hb₀⟩ := hQint
    have hz_ne : z ≠ 0 := by
      intro h0
      have h1 : f a₀ = 0 := by rw [← hz, h0, inner_zero_left]
      have h2 : f b₀ = 0 := by rw [← hz, h0, inner_zero_left]
      linarith [hfP a₀ ha₀, hfQ b₀ hb₀]
    have hPcl : ∀ x ∈ convexHull ℝ P, f x ≤ u := by
      intro x hx
      have hmem : x ∈ closure (interior (convexHull ℝ P)) := by
        rw [(convex_convexHull ℝ P).closure_interior_eq_closure_of_nonempty_interior hPint]
        exact subset_closure hx
      exact closure_minimal (fun y hy ↦ (hfP y hy).le) (isClosed_Iic.preimage f.continuous) hmem
    have hQcl : ∀ x ∈ convexHull ℝ Q, u ≤ f x := by
      intro x hx
      have hmem : x ∈ closure (interior (convexHull ℝ Q)) := by
        rw [(convex_convexHull ℝ Q).closure_interior_eq_closure_of_nonempty_interior hQint]
        exact subset_closure hx
      exact closure_minimal (fun y hy ↦ (hfQ y hy).le) (isClosed_Ici.preimage f.continuous) hmem
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    refine ⟨‖z‖⁻¹ • z, u / ‖z‖, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
    · intro p hp
      rw [real_inner_smul_left, hz, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hPcl p (subset_convexHull ℝ P hp)) hnorm_pos.le
    · intro q hq
      rw [real_inner_smul_left, hz, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hQcl q (subset_convexHull ℝ Q hq)) hnorm_pos.le

/-- **Counterexample to literal Fact 1 (`fac:convexlinsep`)**: in `ℝ^2`, the four general-position
points `P = {(-1, 0), (1, 0)}` and `Q = {(0, -1), (0, 1)}` have disjoint (in fact empty) convex
hull interiors, yet `P` and `Q` are not linearly separable. -/
theorem fac_convexlinsep_counterexample :
    ∃ (pts : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.InGeneralPosition pts ∧
      let P : Set (EuclideanSpace ℝ (Fin 2)) := {pts 0, pts 1}
      let Q : Set (EuclideanSpace ℝ (Fin 2)) := {pts 2, pts 3}
      Disjoint (interior (convexHull ℝ P)) (interior (convexHull ℝ Q)) ∧
      ¬ LinearlySeparable P Q := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let q1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![p0, p1, q0, q1]
  refine ⟨pts, ?_, ?_, ?_⟩
  · intro s hs
    rw [affineIndependent_iff]
    intro t w hw hsum i hi
    have hcard : t.card ≤ 3 := le_trans (Finset.card_le_univ t) (by simpa using hs)
    have hcoords :
        (∑ j ∈ t, w j * (pts j.1).ofLp 0 = 0) ∧
        (∑ j ∈ t, w j * (pts j.1).ofLp 1 = 0) := by
      have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hsum
      have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hsum
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at h0 h1
      exact ⟨h0, h1⟩
    classical
    let f : Fin 4 → ℝ := fun k ↦ if hk : ∃ j ∈ t, j.1 = k then w hk.choose else 0
    have hf_val : ∀ j ∈ t, f j.1 = w j := by
      intro j hj
      have hex : ∃ j' ∈ t, j'.1 = j.1 := ⟨j, hj, rfl⟩
      simp only [f, hex, ↓reduceDIte]
      have hEq : hex.choose = j := Subtype.ext hex.choose_spec.2
      rw [hEq]
    have hsum_f : ∀ g : Fin 4 → ℝ, ∑ k : Fin 4, f k * g k = ∑ j ∈ t, w j * g j.1 := by
      intro g
      rw [← Finset.sum_filter_ne_zero]
      have hsub : (Finset.univ.filter fun k : Fin 4 ↦ f k * g k ≠ 0) ⊆
          t.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_contra hnot
        have hfk : f k = 0 := by
          simp only [f]
          split_ifs with hex
          · exfalso
            exact hnot (Finset.mem_map.mpr ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩)
          · rfl
        exact hk (by simp [hfk])
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [hf_val j hj]
      · intro k _ hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        exact hk
    have hsum1 : f 0 + f 1 + f 2 + f 3 = 0 := by
      have := hsum_f (fun _ ↦ 1)
      simp only [mul_one, Fin.sum_univ_four] at this
      linarith [hw]
    have hsumx : -f 0 + f 1 = 0 := by
      have := hsum_f (fun k ↦ (pts k).ofLp 0)
      simp only [Fin.sum_univ_four, pts, p0, p1, q0, q1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at this
      linarith [hcoords.1]
    have hsumy : -f 2 + f 3 = 0 := by
      have := hsum_f (fun k ↦ (pts k).ofLp 1)
      simp only [Fin.sum_univ_four, pts, p0, p1, q0, q1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at this
      linarith [hcoords.2]
    have hmiss : ∃ k : Fin 4, f k = 0 := by
      by_contra hall
      push Not at hall
      have h4 : (Finset.univ : Finset (Fin 4)) ⊆ t.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro k _
        have hfk := hall k
        simp only [f] at hfk
        split_ifs at hfk with hex
        · exact Finset.mem_map.mpr ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩
        · exact absurd rfl hfk
      have := Finset.card_le_card h4
      rw [Finset.card_fin, Finset.card_map] at this
      omega
    obtain ⟨k, hk⟩ := hmiss
    have hall0 : ∀ m : Fin 4, f m = 0 := by
      fin_cases k <;> intro m <;> fin_cases m <;>
        dsimp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> linarith
    rw [← hf_val i hi]
    exact hall0 i.1
  · have hsub : convexHull ℝ ({pts 0, pts 1} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {x | x.ofLp 1 = 0} := by
      refine convexHull_min ?_ ?_
      · intro x hx
        rcases hx with rfl | rfl <;> simp [pts, p0, p1]
      · intro x hx y hy a b _ _ _
        simp only [mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hx hy ⊢
        rw [hx, hy]
        ring
    have hint : interior (convexHull ℝ ({pts 0, pts 1} : Set (EuclideanSpace ℝ (Fin 2)))) = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      have hq1_norm : ‖q1‖ = 1 := by
        have hsq : ‖q1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [q1]
        nlinarith [norm_nonneg q1]
      have hmem : x + (r / 2) • q1 ∈ convexHull ℝ ({pts 0, pts 1} : Set _) := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hr), hq1_norm, mul_one]
        linarith
      have h0 : x.ofLp 1 = 0 := hsub (interior_subset hx)
      have h1 : (x + (r / 2) • q1).ofLp 1 = 0 := hsub hmem
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        q1, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      linarith
    rw [hint]
    exact Set.empty_disjoint _
  · intro hsep
    obtain ⟨v, c, hv1, hP, hQ⟩ := linearlySeparable_iff.mp hsep
    have hp0 : -v.ofLp 0 ≤ c := by
      have := hP (pts 0) (by simp)
      change inner ℝ v p0 ≤ c at this
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, p0, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    have hp1 : v.ofLp 0 ≤ c := by
      have := hP (pts 1) (by simp)
      change inner ℝ v p1 ≤ c at this
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, p1, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    have hq0 : c ≤ -v.ofLp 1 := by
      have := hQ (pts 2) (by simp)
      change c ≤ inner ℝ v q0 at this
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, q0, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    have hq1 : c ≤ v.ofLp 1 := by
      have := hQ (pts 3) (by simp)
      change c ≤ inner ℝ v q1 at this
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, q1, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    have hv0 : v.ofLp 0 = 0 := by linarith
    have hv1' : v.ofLp 1 = 0 := by linarith
    have hnorm0 : ‖v‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hv0, hv1']
    rw [hv1] at hnorm0
    norm_num at hnorm0

/-- Helper: if `x ∈ intrinsicInterior ℝ s` and `y ∈ s` where `s` is convex, then for `t ∈ (0, 1]`
the convex combination `(1 - t) • y + t • x` belongs to `intrinsicInterior ℝ s`. -/
private lemma convex_combo_mem_intrinsicInterior {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : Convex ℝ s) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ intrinsicInterior ℝ s) (hy : y ∈ s) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • y + t • x ∈ intrinsicInterior ℝ s := by
  rw [mem_intrinsicInterior] at hx ⊢
  obtain ⟨⟨x', hx'_aff⟩, hx'_int, rfl⟩ := hx
  have hy_aff : y ∈ affineSpan ℝ s := subset_affineSpan ℝ s hy
  have hz_aff : (1 - t) • y + t • x' ∈ affineSpan ℝ s :=
    (affineSpan ℝ s).convex hy_aff hx'_aff (sub_nonneg.mpr ht1) ht0.le (by ring)
  refine ⟨⟨(1 - t) • y + t • x', hz_aff⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds] at hx'_int ⊢
  rw [Metric.mem_nhds_iff] at hx'_int ⊢
  obtain ⟨r, hr, hball⟩ := hx'_int
  refine ⟨t * r, mul_pos ht0 hr, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hz
  let u : EuclideanSpace ℝ (Fin d) := x' + t⁻¹ • ((z : EuclideanSpace ℝ (Fin d)) -
    ((1 - t) • y + t • x'))
  have hu_aff : u ∈ affineSpan ℝ s := by
    have hdir : (z : EuclideanSpace ℝ (Fin d)) - ((1 - t) • y + t • x') ∈
        (affineSpan ℝ s).direction :=
      AffineSubspace.vsub_mem_direction z.2 hz_aff
    have hmem := AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ s).direction.smul_mem t⁻¹ hdir) hx'_aff
    simpa [u, vadd_eq_add, add_comm] using hmem
  have hu_ball : (⟨u, hu_aff⟩ : affineSpan ℝ s) ∈ Metric.ball ⟨x', hx'_aff⟩ r := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hsub : u - x' = t⁻¹ • ((z : EuclideanSpace ℝ (Fin d)) - ((1 - t) • y + t • x')) := by
      simp [u]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), inv_mul_lt_iff₀ ht0]
    exact hz
  have hu_mem : u ∈ s := hball hu_ball
  have hz_eq : (z : EuclideanSpace ℝ (Fin d)) = (1 - t) • y + t • u := by
    simp only [u, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  change (z : EuclideanSpace ℝ (Fin d)) ∈ s
  rw [hz_eq]
  exact hs hy hu_mem (sub_nonneg.mpr ht1) ht0.le (by ring)

/-- Helper: if a linear functional `f` is `≤ c` on a convex set `s` and equals `c` at
`x ∈ intrinsicInterior ℝ s`, then `f = c` on all of `s`. -/
private lemma inner_eq_const_of_mem_intrinsicInterior {s : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hs : ∀ y ∈ s, inner ℝ v y ≤ c)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ intrinsicInterior ℝ s) (hxc : inner ℝ v x = c) :
    ∀ y ∈ s, inner ℝ v y = c := by
  rw [mem_intrinsicInterior] at hx
  obtain ⟨⟨x', hx'_aff⟩, hx'_int, rfl⟩ := hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx'_int)
  intro y hy
  by_contra hne
  have hlt : inner ℝ v y < c := lt_of_le_of_ne (hs y hy) hne
  have hyx_ne : y - x' ≠ 0 := by
    intro h0
    have hyx : y = x' := sub_eq_zero.mp h0
    rw [hyx] at hlt
    linarith
  let t : ℝ := r / (2 * ‖y - x'‖)
  have ht : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hyx_ne))
  let z : EuclideanSpace ℝ (Fin d) := x' - t • (y - x')
  have hz_aff : z ∈ affineSpan ℝ s := by
    have hdir : y - x' ∈ (affineSpan ℝ s).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hy) hx'_aff
    have hmem := AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ s).direction.smul_mem (-t) hdir) hx'_aff
    simpa [z, vadd_eq_add, sub_eq_add_neg, add_comm] using hmem
  have hz_mem : z ∈ s := by
    apply hball (a := ⟨z, hz_aff⟩)
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hsub : z - x' = -(t • (y - x')) := by simp [z]
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hmul : t * ‖y - x'‖ = r / 2 := by
      simp only [t]
      have hne' : ‖y - x'‖ ≠ 0 := norm_ne_zero_iff.mpr hyx_ne
      field_simp
    rw [hmul]
    linarith
  have hle := hs z hz_mem
  have hz_inner : inner ℝ v z = c + t * (c - inner ℝ v y) := by
    simp only [z, inner_sub_right, real_inner_smul_right, hxc]
    ring
  rw [hz_inner] at hle
  nlinarith

/-- **Fact 1** (`fac:convexlinsep`, general sharp Rockafellar characterization): for any finite
point sets `P, Q ⊆ ℝ^d` (`d ≥ 1`), `P` and `Q` are weakly linearly separable iff either `P ∪ Q`
lies in a proper affine subspace (`affineSpan ℝ (P ∪ Q) ≠ ⊤`) or the relative (intrinsic) interiors
of `CH(P)` and `CH(Q)` are disjoint. -/
theorem fac_convexlinsep_general (hd : 0 < d) {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (hPfin : P.Finite) (hQfin : Q.Finite) :
    LinearlySeparable P Q ↔
      affineSpan ℝ (P ∪ Q) ≠ ⊤ ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ P))
          (intrinsicInterior ℝ (convexHull ℝ Q)) := by
  constructor
  · intro hsep
    by_cases htop : affineSpan ℝ (P ∪ Q) = ⊤
    · right
      rw [Set.disjoint_left]
      intro x hxP hxQ
      obtain ⟨v, c, hv1, hP, hQ⟩ := linearlySeparable_iff.mp hsep
      have hCP_sub : convexHull ℝ P ⊆ {y | inner ℝ v y ≤ c} :=
        convexHull_min hP (convex_inner_le v c)
      have hCQ_sub : convexHull ℝ Q ⊆ {y | c ≤ inner ℝ v y} :=
        convexHull_min hQ (convex_inner_ge v c)
      have hCP : ∀ y ∈ convexHull ℝ P, inner ℝ v y ≤ c := fun y hy ↦ hCP_sub hy
      have hCQ : ∀ y ∈ convexHull ℝ Q, c ≤ inner ℝ v y := fun y hy ↦ hCQ_sub hy
      have hxc : inner ℝ v x = c :=
        le_antisymm (hCP x (intrinsicInterior_subset hxP)) (hCQ x (intrinsicInterior_subset hxQ))
      have hPeq : ∀ y ∈ convexHull ℝ P, inner ℝ v y = c :=
        inner_eq_const_of_mem_intrinsicInterior hCP hxP hxc
      have hQeq : ∀ y ∈ convexHull ℝ Q, inner ℝ v y = c := by
        have hCQ' : ∀ y ∈ convexHull ℝ Q, inner ℝ (-v) y ≤ -c := fun y hy ↦ by
          rw [inner_neg_left]; linarith [hCQ y hy]
        have hxc' : inner ℝ (-v) x = -c := by rw [inner_neg_left, hxc]
        intro y hy
        have := inner_eq_const_of_mem_intrinsicInterior hCQ' hxQ hxc' y hy
        rw [inner_neg_left] at this
        linarith
      let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
        { carrier := {y | inner ℝ v y = c}
          smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
            simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_right,
              real_inner_smul_right, inner_sub_right] at hp₁ hp₂ hp₃ ⊢
            rw [hp₁, hp₂, hp₃]
            ring }
      have hsub : affineSpan ℝ (P ∪ Q) ≤ H := by
        rw [affineSpan_le]
        rintro y (hyP | hyQ)
        · exact hPeq y (subset_convexHull ℝ P hyP)
        · exact hQeq y (subset_convexHull ℝ Q hyQ)
      rw [htop] at hsub
      have hmem : (c + 1) • v ∈ H := hsub (AffineSubspace.mem_top ℝ _ _)
      change inner ℝ v ((c + 1) • v) = c at hmem
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one] at hmem
      linarith
    · exact Or.inl htop
  · rintro (hne_top | hdisj)
    · rw [linearlySeparable_iff]
      rcases (P ∪ Q).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
      · have hP0 : P = ∅ := Set.eq_empty_of_subset subset_union_left hemp
        have hQ0 : Q = ∅ := Set.eq_empty_of_subset subset_union_right hemp
        obtain ⟨v, -, hv1⟩ := exists_unit_mem_submodule (U := (⊤ : Submodule ℝ _))
          (by rw [finrank_top, finrank_euclideanSpace_fin]; exact hd)
        exact ⟨v, 0, hv1, by simp [hP0], by simp [hQ0]⟩
      · have hdir_ne : (affineSpan ℝ (P ∪ Q)).direction ≠ ⊤ := by
          intro hdir
          apply hne_top
          ext y
          simp only [AffineSubspace.mem_top, iff_true]
          have hv : y - p₀ ∈ (affineSpan ℝ (P ∪ Q)).direction := by
            rw [hdir]; exact Submodule.mem_top
          have hmem := AffineSubspace.vadd_mem_of_mem_direction hv
            (subset_affineSpan ℝ (P ∪ Q) hp₀)
          simpa [vadd_eq_add] using hmem
        have horth_ne : (affineSpan ℝ (P ∪ Q)).directionᗮ ≠ ⊥ := by
          intro hbot
          have hsum := Submodule.finrank_add_finrank_orthogonal (affineSpan ℝ (P ∪ Q)).direction
          rw [hbot, finrank_bot, add_zero] at hsum
          exact hdir_ne (Submodule.eq_top_of_finrank_eq hsum)
        obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
        let v := ‖u‖⁻¹ • u
        have hv1 : ‖v‖ = 1 := by
          simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
        have hv_orth : v ∈ (affineSpan ℝ (P ∪ Q)).directionᗮ := Submodule.smul_mem _ _ hu
        rw [Submodule.mem_orthogonal] at hv_orth
        refine ⟨v, inner ℝ v p₀, hv1, ?_, ?_⟩
        · intro p hp
          have hdiff : p - p₀ ∈ (affineSpan ℝ (P ∪ Q)).direction :=
            AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (Or.inl hp))
              (subset_affineSpan ℝ _ hp₀)
          have h0 : inner ℝ v (p - p₀) = 0 := by
            rw [real_inner_comm]
            exact hv_orth (p - p₀) hdiff
          rw [inner_sub_right, sub_eq_zero] at h0
          exact h0.le
        · intro q hq
          have hdiff : q - p₀ ∈ (affineSpan ℝ (P ∪ Q)).direction :=
            AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (Or.inr hq))
              (subset_affineSpan ℝ _ hp₀)
          have h0 : inner ℝ v (q - p₀) = 0 := by
            rw [real_inner_comm]
            exact hv_orth (q - p₀) hdiff
          rw [inner_sub_right, sub_eq_zero] at h0
          exact h0.symm.le
    · rcases P.eq_empty_or_nonempty with rfl | hPne
      · exact ((fac_convexlinsep_strict hd finite_empty hQfin).mpr (by simp)).linearlySeparable
      rcases Q.eq_empty_or_nonempty with rfl | hQne
      · exact ((fac_convexlinsep_strict hd hPfin finite_empty).mpr (by simp)).linearlySeparable
      rw [linearlySeparable_iff]
      let A := convexHull ℝ P
      let B := convexHull ℝ Q
      let C : Set (EuclideanSpace ℝ (Fin d)) := {z | ∃ a ∈ A, ∃ b ∈ B, z = a - b}
      have hC_conv : Convex ℝ C := by
        rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ s t hs ht hst
        refine ⟨s • a₁ + t • a₂, convex_convexHull ℝ P ha₁ ha₂ hs ht hst,
          s • b₁ + t • b₂, convex_convexHull ℝ Q hb₁ hb₂ hs ht hst, ?_⟩
        simp only [smul_sub]
        abel
      have hC_ne : C.Nonempty := by
        obtain ⟨p, hp⟩ := hPne
        obtain ⟨q, hq⟩ := hQne
        exact ⟨p - q, p, subset_convexHull ℝ P hp, q, subset_convexHull ℝ Q hq, rfl⟩
      have h0_not_int : (0 : EuclideanSpace ℝ (Fin d)) ∉ intrinsicInterior ℝ C := by
        intro h0
        obtain ⟨a₀, ha₀⟩ := (hPne.convexHull (𝕜 := ℝ)).intrinsicInterior (convex_convexHull ℝ P)
        obtain ⟨b₀, hb₀⟩ := (hQne.convexHull (𝕜 := ℝ)).intrinsicInterior (convex_convexHull ℝ Q)
        have hab_mem : a₀ - b₀ ∈ C :=
          ⟨a₀, intrinsicInterior_subset ha₀, b₀, intrinsicInterior_subset hb₀, rfl⟩
        rw [mem_intrinsicInterior] at h0
        obtain ⟨⟨z0, hz0_aff⟩, hz0_int, hz0_eq⟩ := h0
        have hz0 : z0 = 0 := hz0_eq
        subst hz0
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz0_int)
        by_cases hab0 : a₀ - b₀ = 0
        · have heq : a₀ = b₀ := sub_eq_zero.mp hab0
          exact Set.disjoint_left.mp hdisj ha₀ (heq ▸ hb₀)
        · let ε : ℝ := r / (2 * ‖a₀ - b₀‖)
          have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hab0))
          let w : EuclideanSpace ℝ (Fin d) := -(ε • (a₀ - b₀))
          have hw_aff : w ∈ affineSpan ℝ C := by
            have hdir : a₀ - b₀ ∈ (affineSpan ℝ C).direction := by
              have h := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hab_mem) hz0_aff
              simpa using h
            have hmem := AffineSubspace.vadd_mem_of_mem_direction
              ((affineSpan ℝ C).direction.smul_mem (-ε) hdir) hz0_aff
            simpa [w, vadd_eq_add] using hmem
          have hw_mem : w ∈ C := by
            apply hball (a := ⟨w, hw_aff⟩)
            rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, sub_zero]
            simp only [w, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
            have hmul : ε * ‖a₀ - b₀‖ = r / 2 := by
              simp only [ε]
              have hne' : ‖a₀ - b₀‖ ≠ 0 := norm_ne_zero_iff.mpr hab0
              field_simp
            rw [hmul]
            linarith
          obtain ⟨a₁, ha₁, b₁, hb₁, hw_eq⟩ := hw_mem
          let t : ℝ := ε / (1 + ε)
          have ht0 : 0 < t := div_pos hε (by linarith)
          have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have h1mt : 1 - t = 1 / (1 + ε) := by
            simp only [t]
            have hpos : (1 : ℝ) + ε ≠ 0 := by linarith
            field_simp
            ring
          have hza : (1 - t) • a₁ + t • a₀ ∈ intrinsicInterior ℝ A :=
            convex_combo_mem_intrinsicInterior (convex_convexHull ℝ P) ha₀ ha₁ ht0 ht1
          have hzb : (1 - t) • b₁ + t • b₀ ∈ intrinsicInterior ℝ B :=
            convex_combo_mem_intrinsicInterior (convex_convexHull ℝ Q) hb₀ hb₁ ht0 ht1
          have hEq : (1 - t) • a₁ + t • a₀ = (1 - t) • b₁ + t • b₀ := by
            have hrel : a₁ - b₁ + ε • (a₀ - b₀) = 0 := by
              have : a₁ - b₁ = -(ε • (a₀ - b₀)) := hw_eq.symm
              rw [this, neg_add_cancel]
            have h1 : (1 + ε)⁻¹ • (a₁ - b₁ + ε • (a₀ - b₀)) = 0 := by rw [hrel, smul_zero]
            simp only [smul_add, smul_sub, smul_smul] at h1
            have hdiv1 : (1 + ε)⁻¹ = 1 - t := by rw [h1mt, one_div]
            have hdiv2 : (1 + ε)⁻¹ * ε = t := by simp only [t, div_eq_inv_mul, mul_comm]
            rw [hdiv2, hdiv1] at h1
            exact sub_eq_zero.mp (by rw [← h1]; abel)
          exact Set.disjoint_left.mp hdisj hza (hEq ▸ hzb)
      by_cases h0aff : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ C
      · let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ C).direction
        have hV_eq : ∀ x, x ∈ affineSpan ℝ C ↔ x ∈ V := fun x ↦ by
          constructor
          · intro hx
            simpa using AffineSubspace.vsub_mem_direction hx h0aff
          · intro hx
            simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hx h0aff
        let CV : Set V := {u : V | (u : EuclideanSpace ℝ (Fin d)) ∈ C}
        have hCV_conv : Convex ℝ CV := by
          intro u₁ hu₁ u₂ hu₂ s t hs ht hst
          exact hC_conv hu₁ hu₂ hs ht hst
        have hCV_int_ne : (interior CV).Nonempty := by
          obtain ⟨y, hy⟩ := hC_ne.intrinsicInterior hC_conv
          rw [mem_intrinsicInterior] at hy
          obtain ⟨⟨y', hy'_aff⟩, hy'_int, rfl⟩ := hy
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy'_int)
          refine ⟨⟨y', (hV_eq y').mp hy'_aff⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
          rw [Metric.mem_nhds_iff]
          refine ⟨r, hr, fun u hu ↦ ?_⟩
          have hu' : (⟨(u : EuclideanSpace ℝ (Fin d)), (hV_eq u).mpr u.2⟩ : affineSpan ℝ C) ∈
              Metric.ball ⟨y', hy'_aff⟩ r := hu
          exact hball hu'
        have h0_not_intV : (0 : V) ∉ interior CV := by
          intro h0V
          apply h0_not_int
          rw [mem_intrinsicInterior]
          refine ⟨⟨0, h0aff⟩, ?_, rfl⟩
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0V ⊢
          obtain ⟨r, hr, hball⟩ := h0V
          refine ⟨r, hr, fun u hu ↦ ?_⟩
          have hu' : (⟨(u : EuclideanSpace ℝ (Fin d)), (hV_eq u).mp u.2⟩ : V) ∈
              Metric.ball (0 : V) r := hu
          exact hball hu'
        obtain ⟨f, hf_ne, hf_le⟩ :=
          geometric_hahn_banach_of_nonempty_interior_point hCV_conv h0_not_intV hCV_int_ne
        let zV : V := (InnerProductSpace.toDual ℝ V).symm f
        have hzV_ne : (zV : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
          intro h0
          apply hf_ne
          have hz0 : zV = 0 := Subtype.ext h0
          rw [← (InnerProductSpace.toDual ℝ V).apply_symm_apply f,
            show (InnerProductSpace.toDual ℝ V).symm f = zV from rfl, hz0, map_zero]
        have hzV_le : ∀ a ∈ A, ∀ b ∈ B,
            inner ℝ (zV : EuclideanSpace ℝ (Fin d)) (a - b) ≤ 0 := by
          intro a ha b hb
          have hab_mem : a - b ∈ C := ⟨a, ha, b, hb, rfl⟩
          have hab_V : a - b ∈ V := (hV_eq _).mp (subset_affineSpan ℝ C hab_mem)
          have h1 := hf_le ⟨a - b, hab_V⟩ hab_mem
          rw [map_zero] at h1
          have h2 : inner ℝ zV ⟨a - b, hab_V⟩ = f ⟨a - b, hab_V⟩ :=
            InnerProductSpace.toDual_symm_apply
          exact h2.symm ▸ h1
        let v : EuclideanSpace ℝ (Fin d) := ‖(zV : EuclideanSpace ℝ (Fin d))‖⁻¹ • (zV : _)
        have hnorm_pos : 0 < ‖(zV : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr hzV_ne
        have hv1 : ‖v‖ = 1 := by
          simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
        have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v x) :=
          continuous_const.inner continuous_id
        obtain ⟨p₀, hp₀, hmax⟩ := hPfin.isCompact.exists_isMaxOn hPne hcont.continuousOn
        refine ⟨v, inner ℝ v p₀, hv1, fun p hp ↦ hmax hp, fun q hq ↦ ?_⟩
        have hsub := hzV_le p₀ (subset_convexHull ℝ P hp₀) q (subset_convexHull ℝ Q hq)
        rw [inner_sub_right, sub_nonpos] at hsub
        simp only [v, real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hnorm_pos.le)
      · have hC_cl : IsClosed (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin d))) :=
          (affineSpan ℝ C).isClosed_of_finiteDimensional
        obtain ⟨f, u, h0u, hCu⟩ :=
          geometric_hahn_banach_point_closed (affineSpan ℝ C).convex hC_cl h0aff
        rw [map_zero] at h0u
        let z : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
        have hz : ∀ x, inner ℝ z x = f x := fun x ↦ InnerProductSpace.toDual_symm_apply
        obtain ⟨c₀, hc₀⟩ := hC_ne
        have hz_ne : z ≠ 0 := by
          intro h0
          have hc0 : f c₀ = 0 := by rw [← hz, h0, inner_zero_left]
          linarith [hCu c₀ (subset_affineSpan ℝ C hc₀)]
        have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        let v : EuclideanSpace ℝ (Fin d) := ‖z‖⁻¹ • (-z)
        have hv1 : ‖v‖ = 1 := by
          simp only [v, norm_smul, norm_neg, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v x) :=
          continuous_const.inner continuous_id
        obtain ⟨p₀, hp₀, hmax⟩ := hPfin.isCompact.exists_isMaxOn hPne hcont.continuousOn
        refine ⟨v, inner ℝ v p₀, hv1, fun p hp ↦ hmax hp, fun q hq ↦ ?_⟩
        have hmem : p₀ - q ∈ affineSpan ℝ C :=
          subset_affineSpan ℝ C ⟨p₀, subset_convexHull ℝ P hp₀, q, subset_convexHull ℝ Q hq, rfl⟩
        have hpos : 0 < inner ℝ z (p₀ - q) := by
          rw [hz]; exact lt_trans h0u (hCu _ hmem)
        rw [inner_sub_right] at hpos
        simp only [v, real_inner_smul_left, inner_neg_left]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hnorm_pos.le)

end Fact1

section Lemma1

variable {d : ℕ}

/-- **Lemma 1** (`lem:sepafterproj`, strict part): for `d ≥ 2`, finite `P, Q ⊆ ℝ^d`, and unit
vector `w`, the projected sets `P', Q'` are not strictly linearly separable in `(ℝ ∙ w)ᗮ` iff there
exists a line parallel to `w` intersecting both `CH(P)` and `CH(Q)`. -/
theorem lem_sepafterproj_strict (hd : 2 ≤ d) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (hPfin : P.Finite) (hQfin : Q.Finite) :
    ¬ StrictlyLinearlySeparableIn (ℝ ∙ w)ᗮ (projAlong w '' P) (projAlong w '' Q) ↔
      ∃ x₀ : EuclideanSpace ℝ (Fin d),
        (∃ t₁ : ℝ, x₀ + t₁ • w ∈ convexHull ℝ P) ∧
        (∃ t₂ : ℝ, x₀ + t₂ • w ∈ convexHull ℝ Q) := by
  rw [strictlyLinearlySeparableIn_orth_iff hd hw hPfin hQfin, Set.not_disjoint_iff]
  simp only [← projAlong_image_convexHull]
  constructor
  · rintro ⟨x', ⟨xP, hxP, rfl⟩, ⟨xQ, hxQ, hEq⟩⟩
    obtain ⟨t, ht⟩ := (projAlong_eq_iff hw xQ xP).mp hEq
    refine ⟨xP, ⟨0, by simpa using hxP⟩, ⟨t, ?_⟩⟩
    have hxq : xP + t • w = xQ := by rw [← ht]; abel
    rwa [hxq]
  · rintro ⟨x₀, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    refine ⟨projAlong w (x₀ + t₁ • w), ⟨x₀ + t₁ • w, ht₁, rfl⟩, ⟨x₀ + t₂ • w, ht₂, ?_⟩⟩
    rw [projAlong_eq_iff hw]
    refine ⟨t₂ - t₁, ?_⟩
    rw [sub_smul]
    abel

/-- **Lemma 1** (`lem:sepafterproj`, non-strict part): if a line parallel to `w` intersects
`interior (CH P)` and `CH Q` (or `CH P` and `interior (CH Q)`), then the projections `P'` and `Q'`
are not weakly linearly separable in `(ℝ ∙ w)ᗮ`. -/
theorem lem_sepafterproj_nonstrict {w : EuclideanSpace ℝ (Fin d)}
    {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∃ x₀ : EuclideanSpace ℝ (Fin d),
      ((∃ t₁ : ℝ, x₀ + t₁ • w ∈ interior (convexHull ℝ P)) ∧
        (∃ t₂ : ℝ, x₀ + t₂ • w ∈ convexHull ℝ Q)) ∨
      ((∃ t₁ : ℝ, x₀ + t₁ • w ∈ convexHull ℝ P) ∧
        (∃ t₂ : ℝ, x₀ + t₂ • w ∈ interior (convexHull ℝ Q)))) :
    ¬ LinearlySeparableIn (ℝ ∙ w)ᗮ (projAlong w '' P) (projAlong w '' Q) := by
  intro hsep
  obtain ⟨v, c, hv_orth, hv1, hP, hQ⟩ := linearlySeparableIn_iff.mp hsep
  have hvw : inner ℝ v w = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_orth
  have hP' : ∀ p ∈ P, inner ℝ v p ≤ c := fun p hp ↦ by
    have := hP (projAlong w p) (mem_image_of_mem _ hp)
    rwa [inner_projAlong_of_inner_eq_zero hvw] at this
  have hQ' : ∀ q ∈ Q, c ≤ inner ℝ v q := fun q hq ↦ by
    have := hQ (projAlong w q) (mem_image_of_mem _ hq)
    rwa [inner_projAlong_of_inner_eq_zero hvw] at this
  have hSubP : convexHull ℝ P ⊆ {x | inner ℝ v x ≤ c} := convexHull_min hP' (convex_inner_le v c)
  have hSubQ : convexHull ℝ Q ⊆ {x | c ≤ inner ℝ v x} := convexHull_min hQ' (convex_inner_ge v c)
  obtain ⟨x₀, ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ | ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩⟩ := h
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht₁)
    have hmem : x₀ + t₁ • w + (r / 2) • v ∈ convexHull ℝ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), hv1, mul_one]
      linarith
    have hle : inner ℝ v (x₀ + t₁ • w + (r / 2) • v) ≤ c := hSubP hmem
    have hge : c ≤ inner ℝ v (x₀ + t₂ • w) := hSubQ ht₂
    simp only [inner_add_right, real_inner_smul_right, hvw, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, hv1, one_pow, mul_one] at hle hge
    linarith
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht₂)
    have hmem : x₀ + t₂ • w - (r / 2) • v ∈ convexHull ℝ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (half_pos hr), hv1, mul_one]
      linarith
    have hle : inner ℝ v (x₀ + t₁ • w) ≤ c := hSubP ht₁
    have hge : c ≤ inner ℝ v (x₀ + t₂ • w - (r / 2) • v) := hSubQ hmem
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hvw,
      mul_zero, add_zero, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one] at hle hge
    linarith

end Lemma1

section Theorem2

variable {d : ℕ}

/-- A finite point set in `ℝ^m` containing a point in every open orthant has `0` in its convex
hull (step 2 of the proof of Theorem 2). -/
private lemma zero_mem_convexHull_of_meets_all_orthants {m : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin m))} (hQfin : Q.Finite)
    (horth : ∀ σ : Fin m → Bool, ∃ q ∈ Q, ∀ j : Fin m,
      if σ j then 0 < q.ofLp j else q.ofLp j < 0) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ Q := by
  by_contra h0
  have hcl : IsClosed (convexHull ℝ Q) := (hQfin.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, h0u, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ Q) hcl h0
  rw [map_zero] at h0u
  let z : EuclideanSpace ℝ (Fin m) := (InnerProductSpace.toDual ℝ _).symm f
  have hz : ∀ x, inner ℝ z x = f x := fun x ↦ InnerProductSpace.toDual_symm_apply
  let σ : Fin m → Bool := fun j ↦ decide (z.ofLp j < 0)
  obtain ⟨q, hqQ, hq_sign⟩ := horth σ
  have hpos : 0 < inner ℝ z q := by
    rw [hz]; exact lt_trans h0u (hfu q (subset_convexHull ℝ Q hqQ))
  have hnonpos : inner ℝ z q ≤ 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hj := hq_sign j
    simp only [star_trivial]
    by_cases hzj : z.ofLp j < 0
    · have hσ : σ j = true := by simp [σ, hzj]
      simp only [hσ, ↓reduceIte] at hj
      nlinarith
    · have hσ : σ j = false := by simp [σ, hzj]
      simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hj
      push Not at hzj
      nlinarith
  linarith

/-- Remark in Section 2 (line 192): if a point set `P ⊆ ℝ^d` has `k` strictly linearly separable
properties using all `2^k` labels, then the separating normals are linearly independent and hence
`k ≤ d`. -/
theorem linearIndependent_normals_of_usesAllLabels {k : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} {a : Fin k → EuclideanSpace ℝ (Fin d) → Bool}
    {H : Fin k → Hyperplane d}
    (hH : ∀ i : Fin k, (H i).StrictlySeparates (negSet P (a i)) (posSet P (a i)))
    (hall : UsesAllLabels P a) :
    LinearIndependent ℝ (fun i : Fin k ↦ (H i).normal) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let C : ℝ := ∑ i : Fin k, c i * (H i).offset
  obtain ⟨g, hg_vec, hg_C, hg_ne⟩ :
      ∃ g : Fin k → ℝ, (∑ i, g i • (H i).normal = 0) ∧
        (0 ≤ ∑ i, g i * (H i).offset) ∧ (∃ i, g i ≠ 0) := by
    by_cases hC : 0 ≤ C
    · exact ⟨c, hc, hC, hne⟩
    · refine ⟨fun i ↦ -c i, ?_, ?_, ?_⟩
      · simp [neg_smul, Finset.sum_neg_distrib, hc]
      · simp only [neg_mul, Finset.sum_neg_distrib]
        linarith
      · obtain ⟨i, hi⟩ := hne
        exact ⟨i, neg_ne_zero.mpr hi⟩
  let σ : Fin k → Bool := fun i ↦ decide (0 < g i)
  obtain ⟨p, hpP, hp_lbl⟩ := (usesAllLabels_iff.mp hall) σ
  have hsum_pos : 0 < ∑ i : Fin k, g i * (inner ℝ (H i).normal p - (H i).offset) := by
    have hterm_nn : ∀ i : Fin k, 0 ≤ g i * (inner ℝ (H i).normal p - (H i).offset) := by
      intro i
      have hHi := Hyperplane.strictlySeparates_iff.mp (hH i)
      by_cases hgi : 0 < g i
      · have hap : a i p = true := by
          have := congr_fun hp_lbl i
          rw [labelOf_apply] at this
          simpa [σ, hgi] using this
        have hlt := hHi.2 p (mem_posSet.mpr ⟨hpP, hap⟩)
        nlinarith
      · push Not at hgi
        have hap : a i p = false := by
          have := congr_fun hp_lbl i
          rw [labelOf_apply] at this
          simpa [σ, not_lt.mpr hgi] using this
        have hlt := hHi.1 p (mem_negSet.mpr ⟨hpP, hap⟩)
        nlinarith
    obtain ⟨i₀, hi₀⟩ := hg_ne
    have hHi0 := Hyperplane.strictlySeparates_iff.mp (hH i₀)
    have hterm_pos : 0 < g i₀ * (inner ℝ (H i₀).normal p - (H i₀).offset) := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · have hap : a i₀ p = false := by
          have := congr_fun hp_lbl i₀
          rw [labelOf_apply] at this
          simpa [σ, not_lt.mpr hlt.le] using this
        have hsep := hHi0.1 p (mem_negSet.mpr ⟨hpP, hap⟩)
        nlinarith
      · have hap : a i₀ p = true := by
          have := congr_fun hp_lbl i₀
          rw [labelOf_apply] at this
          simpa [σ, hgt] using this
        have hsep := hHi0.2 p (mem_posSet.mpr ⟨hpP, hap⟩)
        nlinarith
    exact Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  have hsum_eq :
      ∑ i : Fin k, g i * (inner ℝ (H i).normal p - (H i).offset) =
        -(∑ i : Fin k, g i * (H i).offset) := by
    have h0 : inner ℝ (∑ i : Fin k, g i • (H i).normal) p = 0 := by
      rw [hg_vec, inner_zero_left]
    rw [sum_inner] at h0
    have h0' : ∑ i : Fin k, g i * inner ℝ (H i).normal p = 0 := by
      simpa only [real_inner_smul_left] using h0
    have h1 : ∑ i : Fin k, g i * (inner ℝ (H i).normal p - (H i).offset) =
        (∑ i : Fin k, g i * inner ℝ (H i).normal p) - ∑ i : Fin k, g i * (H i).offset := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
    rw [h1, h0', zero_sub]
  linarith

/-- Corollary of `linearIndependent_normals_of_usesAllLabels` (Section 2, line 192): using all
`2^k` labels with `k` strictly linearly separable properties implies `k ≤ d`. -/
theorem card_le_dim_of_usesAllLabels {k : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} {a : Fin k → EuclideanSpace ℝ (Fin d) → Bool}
    {H : Fin k → Hyperplane d}
    (hH : ∀ i : Fin k, (H i).StrictlySeparates (negSet P (a i)) (posSet P (a i)))
    (hall : UsesAllLabels P a) :
    k ≤ d := by
  have hli := linearIndependent_normals_of_usesAllLabels hH hall
  have hle := hli.fintype_card_le_finrank
  simpa [finrank_euclideanSpace_fin] using hle

/-- **Theorem 2** (`thm:linsep`): if `P ⊆ ℝ^d` is a finite point set with `1 ≤ k` strictly
linearly separable properties `a_1, ..., a_k` using all `2^k` labels, then for any fixed strictly
separating hyperplanes `H` for `a_1, ..., a_k`, there exists a separation-preserving unit vector
`w` that eliminates the strict linear separability of `a_1` (both in `(ℝ ∙ w)ᗮ` and in `ℝ^d`).
Note that this holds even without assuming general position. -/
theorem thm_linsep {k : ℕ} (hk : 0 < k)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hPfin : P.Finite)
    {a : Fin k → EuclideanSpace ℝ (Fin d) → Bool}
    {H : Fin k → Hyperplane d}
    (hH : ∀ i : Fin k, (H i).StrictlySeparates (negSet P (a i)) (posSet P (a i)))
    (hall : UsesAllLabels P a) :
    ∃ w : EuclideanSpace ℝ (Fin d),
      IsSeparationPreserving H w ∧
      ¬ StrictlyLinearlySeparableIn (ℝ ∙ w)ᗮ
        (projAlong w '' negSet P (a ⟨0, hk⟩)) (projAlong w '' posSet P (a ⟨0, hk⟩)) ∧
      ¬ StrictlyLinearlySeparable
        (projAlong w '' negSet P (a ⟨0, hk⟩)) (projAlong w '' posSet P (a ⟨0, hk⟩)) := by
  let m : ℕ := k - 1
  let idx : Fin m → Fin k := fun j ↦ ⟨j.1 + 1, by omega⟩
  let Tlin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun p ↦ WithLp.toLp 2 (fun j : Fin m ↦ inner ℝ (H (idx j)).normal p)
      map_add' := fun x y ↦ by ext j; simp [inner_add_right]
      map_smul' := fun c x ↦ by ext j; simp [real_inner_smul_right] }
  let T : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun p ↦ WithLp.toLp 2 (fun j : Fin m ↦
        inner ℝ (H (idx j)).normal p - (H (idx j)).offset)
      linear := Tlin
      map_vadd' := fun p v ↦ by
        ext j
        simp only [vadd_eq_add, Tlin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_add,
          Pi.add_apply, inner_add_right]
        ring }
  have horth_neg : ∀ σ : Fin m → Bool, ∃ q ∈ T '' negSet P (a ⟨0, hk⟩), ∀ j : Fin m,
      if σ j then 0 < q.ofLp j else q.ofLp j < 0 := by
    intro σ
    let τ : Fin k → Bool := fun i ↦ if hi : i.1 = 0 then false else σ ⟨i.1 - 1, by omega⟩
    obtain ⟨p, hpP, hp_lbl⟩ := (usesAllLabels_iff.mp hall) τ
    have hp_neg : p ∈ negSet P (a ⟨0, hk⟩) := by
      rw [mem_negSet]
      refine ⟨hpP, ?_⟩
      have := congr_fun hp_lbl ⟨0, hk⟩
      rw [labelOf_apply] at this
      simpa [τ] using this
    refine ⟨T p, mem_image_of_mem T hp_neg, fun j ↦ ?_⟩
    have hj_lbl : a (idx j) p = σ j := by
      have := congr_fun hp_lbl (idx j)
      rw [labelOf_apply] at this
      simpa [τ, idx] using this
    have hHj := Hyperplane.strictlySeparates_iff.mp (hH (idx j))
    change if σ j then 0 < inner ℝ (H (idx j)).normal p - (H (idx j)).offset
      else inner ℝ (H (idx j)).normal p - (H (idx j)).offset < 0
    cases hσ : σ j
    · rw [hσ] at hj_lbl
      simpa using sub_neg.mpr (hHj.1 p (mem_negSet.mpr ⟨hpP, hj_lbl⟩))
    · rw [hσ] at hj_lbl
      simpa using sub_pos.mpr (hHj.2 p (mem_posSet.mpr ⟨hpP, hj_lbl⟩))
  have horth_pos : ∀ σ : Fin m → Bool, ∃ q ∈ T '' posSet P (a ⟨0, hk⟩), ∀ j : Fin m,
      if σ j then 0 < q.ofLp j else q.ofLp j < 0 := by
    intro σ
    let τ : Fin k → Bool := fun i ↦ if hi : i.1 = 0 then true else σ ⟨i.1 - 1, by omega⟩
    obtain ⟨p, hpP, hp_lbl⟩ := (usesAllLabels_iff.mp hall) τ
    have hp_pos : p ∈ posSet P (a ⟨0, hk⟩) := by
      rw [mem_posSet]
      refine ⟨hpP, ?_⟩
      have := congr_fun hp_lbl ⟨0, hk⟩
      rw [labelOf_apply] at this
      simpa [τ] using this
    refine ⟨T p, mem_image_of_mem T hp_pos, fun j ↦ ?_⟩
    have hj_lbl : a (idx j) p = σ j := by
      have := congr_fun hp_lbl (idx j)
      rw [labelOf_apply] at this
      simpa [τ, idx] using this
    have hHj := Hyperplane.strictlySeparates_iff.mp (hH (idx j))
    change if σ j then 0 < inner ℝ (H (idx j)).normal p - (H (idx j)).offset
      else inner ℝ (H (idx j)).normal p - (H (idx j)).offset < 0
    cases hσ : σ j
    · rw [hσ] at hj_lbl
      simpa using sub_neg.mpr (hHj.1 p (mem_negSet.mpr ⟨hpP, hj_lbl⟩))
    · rw [hσ] at hj_lbl
      simpa using sub_pos.mpr (hHj.2 p (mem_posSet.mpr ⟨hpP, hj_lbl⟩))
  have h0_neg : (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (T '' negSet P (a ⟨0, hk⟩)) :=
    zero_mem_convexHull_of_meets_all_orthants
      ((hPfin.subset fun _ h ↦ (mem_negSet.mp h).1).image T) horth_neg
  have h0_pos : (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (T '' posSet P (a ⟨0, hk⟩)) :=
    zero_mem_convexHull_of_meets_all_orthants
      ((hPfin.subset fun _ h ↦ (mem_posSet.mp h).1).image T) horth_pos
  rw [← T.image_convexHull] at h0_neg h0_pos
  obtain ⟨xNeg, hxNeg, hTxNeg⟩ := h0_neg
  obtain ⟨xPos, hxPos, hTxPos⟩ := h0_pos
  let u : EuclideanSpace ℝ (Fin d) := xPos - xNeg
  have hu_ne : u ≠ 0 := by
    intro h0
    have heq : xPos = xNeg := sub_eq_zero.mp h0
    have hH0 := Hyperplane.strictlySeparates_iff.mp (hH ⟨0, hk⟩)
    have hdisj : Disjoint (convexHull ℝ (negSet P (a ⟨0, hk⟩)))
        (convexHull ℝ (posSet P (a ⟨0, hk⟩))) :=
      disjoint_convexHull_of_strictlyLinearlySeparableIn
        (strictlyLinearlySeparableIn_iff.mpr
          ⟨(H ⟨0, hk⟩).normal, (H ⟨0, hk⟩).offset, Submodule.mem_top, (H ⟨0, hk⟩).norm_eq_one,
            hH0.1, hH0.2⟩)
    exact Set.disjoint_left.mp hdisj hxNeg (heq ▸ hxPos)
  let w : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
  have hw1 : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have hw_orth : ∀ i : Fin k, i.1 ≠ 0 → inner ℝ (H i).normal w = 0 := by
    intro i hi
    let j : Fin m := ⟨i.1 - 1, by omega⟩
    have hij : idx j = i := Fin.ext (by simp [idx, j]; omega)
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp j) hTxNeg
    have h2 := congr_arg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp j) hTxPos
    change inner ℝ (H (idx j)).normal xNeg - (H (idx j)).offset = 0 at h1
    change inner ℝ (H (idx j)).normal xPos - (H (idx j)).offset = 0 at h2
    rw [hij] at h1 h2
    simp only [w, u, real_inner_smul_right, inner_sub_right]
    have hsub : inner ℝ (H i).normal xPos - inner ℝ (H i).normal xNeg = 0 := by linarith
    rw [hsub, mul_zero]
  have hproj_eq : projAlong w xPos = projAlong w xNeg := by
    rw [projAlong_eq_iff hw1]
    refine ⟨‖u‖, ?_⟩
    simp only [w, u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne), one_smul]
  have hinter :
      ¬ Disjoint (convexHull ℝ (projAlong w '' negSet P (a ⟨0, hk⟩)))
        (convexHull ℝ (projAlong w '' posSet P (a ⟨0, hk⟩))) := by
    rw [Set.not_disjoint_iff]
    refine ⟨projAlong w xNeg, obs_projectcoeff_convexHull w hxNeg, ?_⟩
    rw [← hproj_eq]
    exact obs_projectcoeff_convexHull w hxPos
  refine ⟨w, isSeparationPreserving_iff.mpr ⟨hw1, hw_orth⟩,
    fun hsep ↦ hinter (disjoint_convexHull_of_strictlyLinearlySeparableIn hsep),
    fun hsep ↦ hinter ?_⟩
  obtain ⟨v, c, hv1, hN, hP'⟩ := strictlyLinearlySeparable_iff.mp hsep
  exact disjoint_convexHull_of_strictlyLinearlySeparableIn
    (strictlyLinearlySeparableIn_iff.mpr ⟨v, c, Submodule.mem_top, hv1, hN, hP'⟩)

end Theorem2

end Papers.arxiv_2105_09047

end
