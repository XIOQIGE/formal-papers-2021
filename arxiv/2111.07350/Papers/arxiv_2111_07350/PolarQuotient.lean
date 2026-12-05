module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2111_07350.EllipticQuadric

/-!
# Quotient Polar Space $P_0^\perp / P_0$ and Line Geometry $\mathsf{L}(P_0)$

This module develops the quotient polar space induced at an isotropic point
`P₀ ∈ projectiveQuadric Q` on top of `Papers.arxiv_2111_07350.EllipticQuadric`:

1. **Quotient space and induced quadratic form**:
   `Papers.arxiv_2111_07350.TangentQuotient`,
   `Papers.arxiv_2111_07350.quotientQuadricForm`, evaluation and polar formulas
   `quotientQuadricForm_mk` / `polar_quotientQuadricForm_mk`, and rank reduction
   `Papers.arxiv_2111_07350.isEllipticQuadricForm_quotientQuadricForm`.
2. **Lines through $P_0$**:
   `Papers.arxiv_2111_07350.quadricLinesThrough` ($\mathsf{L}(P_0)$), the incidence-preserving
   equivalence `Papers.arxiv_2111_07350.tangentQuotientLineEquiv` between lines in $P_0^\perp$
   through $P_0$ and points of `ℙ K (TangentQuotient Q P₀)`, its restriction
   `Papers.arxiv_2111_07350.quadricLinesThroughEquiv`, and the generator correspondence
   `Papers.arxiv_2111_07350.quotientGeneratorEquiv`.

## Main declarations

- `Papers.arxiv_2111_07350.TangentQuotient`,
  `Papers.arxiv_2111_07350.quotientQuadricForm`,
  `Papers.arxiv_2111_07350.quotientQuadricForm_def`,
  `Papers.arxiv_2111_07350.quotientQuadricForm_mk`,
  `Papers.arxiv_2111_07350.polar_quotientQuadricForm_mk`,
  `Papers.arxiv_2111_07350.isEllipticQuadricForm_quotientQuadricForm`.
- `Papers.arxiv_2111_07350.quadricLinesThrough`,
  `Papers.arxiv_2111_07350.quadricLinesThrough_def`,
  `Papers.arxiv_2111_07350.mem_quadricLinesThrough_iff`,
  `Papers.arxiv_2111_07350.quadricLinesThrough_le_pointPolarHyperplane`,
  `Papers.arxiv_2111_07350.tangentQuotientLineEquiv`,
  `Papers.arxiv_2111_07350.submodule_tangentQuotientLineEquiv_apply`,
  `Papers.arxiv_2111_07350.tangentQuotientLineEquiv_mem_projectiveQuadric_iff`,
  `Papers.arxiv_2111_07350.tangentQuotientLineEquiv_arePolarOrthogonal_iff`,
  `Papers.arxiv_2111_07350.quadricLinesThroughEquiv`,
  `Papers.arxiv_2111_07350.submodule_quadricLinesThroughEquiv_apply`,
  `Papers.arxiv_2111_07350.quotientGeneratorEquiv`,
  `Papers.arxiv_2111_07350.submodule_quotientGeneratorEquiv_apply`,
  `Papers.arxiv_2111_07350.submodule_quotientGeneratorEquiv_symm_apply`.

## Source correspondence

- `text12.tex` (`\label{sect:prelim}`, line 112):
  quotient polar space $P_0^\perp / P_0$ and line space $\mathsf{L}(P_0)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_07350

open Projectivization
open scoped LinearAlgebra.Projectivization

section QuotientPolarSpace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The quotient vector space $P_0^\perp / P_0$ of a projective point `P₀ : ℙ K V` with respect
to `Q`. -/
abbrev TangentQuotient (Q : QuadraticForm K V) (P₀ : ℙ K V) : Type _ :=
  polarSubmodule Q P₀.submodule ⧸ (P₀.submodule.comap (polarSubmodule Q P₀.submodule).subtype)

/-- Helper lemma: when `P₀ ∈ projectiveQuadric Q`,
`P₀.submodule ≤ polarSubmodule Q P₀.submodule`. -/
theorem submodule_le_polarSubmodule_of_mem_quadric {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) :
    P₀.submodule ≤ polarSubmodule Q P₀.submodule := by
  rw [← submodule_pointPolarHyperplane]
  exact submodule_le_of_mem (mem_pointPolarHyperplane_iff.mpr
    (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₀))

/-- When `P₀ ∈ projectiveQuadric Q`, the pullback of `P₀.submodule` to
`polarSubmodule Q P₀.submodule` lies inside the radical of the restricted form. -/
theorem comap_le_radical_restrict_polarSubmodule {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) :
    P₀.submodule.comap (polarSubmodule Q P₀.submodule).subtype ≤
      (Q.restrict (polarSubmodule Q P₀.submodule)).radical := by
  intro x hx
  rw [QuadraticMap.mem_radical_iff']
  refine ⟨mem_projectiveQuadric_iff.mp hP₀ x.1 hx, fun y ↦ ?_⟩
  have hxy : QuadraticMap.polar Q x.1 y.1 = 0 := (mem_polarSubmodule_iff.mp y.2) x.1 hx
  change Q (x.1 + y.1) = Q y.1
  rw [QuadraticMap.map_add Q, mem_projectiveQuadric_iff.mp hP₀ x.1 hx, hxy]
  simp

/-- The quadratic form induced by `Q` on `TangentQuotient Q P₀` when
`P₀ ∈ projectiveQuadric Q`. -/
noncomputable def quotientQuadricForm (Q : QuadraticForm K V) (P₀ : ℙ K V)
    (hP₀ : P₀ ∈ projectiveQuadric Q) : QuadraticForm K (TangentQuotient Q P₀) :=
  (Q.restrict (polarSubmodule Q P₀.submodule)).lift
    (P₀.submodule.comap (polarSubmodule Q P₀.submodule).subtype)
    (comap_le_radical_restrict_polarSubmodule hP₀)

/-- Definitional unfolding of `Papers.arxiv_2111_07350.quotientQuadricForm`. -/
theorem quotientQuadricForm_def (Q : QuadraticForm K V) (P₀ : ℙ K V)
    (hP₀ : P₀ ∈ projectiveQuadric Q) :
    quotientQuadricForm Q P₀ hP₀ =
      (Q.restrict (polarSubmodule Q P₀.submodule)).lift
        (P₀.submodule.comap (polarSubmodule Q P₀.submodule).subtype)
        (comap_le_radical_restrict_polarSubmodule hP₀) := rfl

/-- Evaluating `quotientQuadricForm Q P₀ hP₀` on a quotient class `[x]` yields `Q (x : V)`. -/
@[simp, grind =]
theorem quotientQuadricForm_mk (Q : QuadraticForm K V) (P₀ : ℙ K V)
    (hP₀ : P₀ ∈ projectiveQuadric Q) (x : polarSubmodule Q P₀.submodule) :
    quotientQuadricForm Q P₀ hP₀ (Submodule.Quotient.mk x) = Q (x : V) := rfl

/-- Evaluating the polar form of `quotientQuadricForm Q P₀ hP₀` on quotient classes `[x], [y]`
yields `QuadraticMap.polar Q (x : V) (y : V)`. -/
theorem polar_quotientQuadricForm_mk (Q : QuadraticForm K V) (P₀ : ℙ K V)
    (hP₀ : P₀ ∈ projectiveQuadric Q) (x y : polarSubmodule Q P₀.submodule) :
    QuadraticMap.polar (quotientQuadricForm Q P₀ hP₀)
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      QuadraticMap.polar Q (x : V) (y : V) := by
  simp only [QuadraticMap.polar, ← Submodule.Quotient.mk_add, quotientQuadricForm_mk,
    Submodule.coe_add]

/-- When `IsEllipticQuadricForm r Q`, `1 ≤ r`, and `P₀ ∈ projectiveQuadric Q`, the induced
form `quotientQuadricForm Q P₀ hP₀` on $P_0^\perp / P_0$ is an elliptic quadric form of rank
`r - 1`. -/
theorem isEllipticQuadricForm_quotientQuadricForm {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r) {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) :
    IsEllipticQuadricForm (r - 1) (quotientQuadricForm Q P₀ hP₀) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  let v : V := P₀.rep
  have hv0 : v ≠ 0 := P₀.rep_ne_zero
  have hvQ : Q v = 0 := mem_projectiveQuadric_iff_rep.mp hP₀
  obtain ⟨w, hwQ, hvw⟩ :=
    exists_isotropic_polar_eq_one_of_ker_eq_bot hQ.ker_polarBilin_eq_bot hv0 hvQ
  let Q₀ := polarSubmodule Q P₀.submodule
  let N₀ := P₀.submodule.comap Q₀.subtype
  let U := polarSubmodule Q (Submodule.span K {v, w})
  have hUQ₀ : U ≤ Q₀ := polarSubmodule_antitone Q
    (by
      rw [P₀.submodule_eq, Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_span_pair.mpr ⟨1, 0, by simp [v]⟩)
  have hN₀Q₀ : P₀.submodule ≤ Q₀ := submodule_le_polarSubmodule_of_mem_quadric hP₀
  have hcompl : IsCompl N₀ (U.comap Q₀.subtype) := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxN hxU ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · have hxw : QuadraticMap.polar Q w x.1 = 0 :=
        (mem_polarSubmodule_iff.mp hxU) w (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
      have hx_mem : (x : V) ∈ P₀.submodule := hxN
      rw [P₀.submodule_eq] at hx_mem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_mem
      have hc0 : c = 0 := by
        simpa [← hc, QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q w v, hvw, v] using
          hxw
      exact Subtype.ext (by rw [← hc, hc0, zero_smul]; rfl)
    · intro x _
      let a : K := QuadraticMap.polar Q w x.1
      have hxv : QuadraticMap.polar Q v x.1 = 0 :=
        (mem_polarSubmodule_iff.mp x.2) v (P₀.submodule_eq ▸ Submodule.mem_span_singleton_self v)
      have hav : a • v ∈ Q₀ := hN₀Q₀ (P₀.submodule_eq ▸ Submodule.smul_mem _ a
        (Submodule.mem_span_singleton_self v))
      have hav_mem : (⟨a • v, hav⟩ : Q₀) ∈ N₀ := by
        change a • v ∈ P₀.submodule
        rw [P₀.submodule_eq]
        exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v)
      have hsub : x.1 - a • v ∈ U := mem_polarSubmodule_iff.mpr fun z hz ↦ by
        obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hz
        simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
          hvQ, hxv, QuadraticMap.polar_comm Q w v, hvw, a, smul_eq_mul, mul_zero,
          mul_one, zero_add]
        ring
      rw [← add_sub_cancel (⟨a • v, hav⟩ : Q₀) x]
      exact Submodule.add_mem_sup hav_mem hsub
  let eUQ : (Q.restrict U).IsometryEquiv (quotientQuadricForm Q P₀ hP₀) :=
    { toLinearEquiv := (Submodule.comapSubtypeEquivOfLe hUQ₀).symm.trans
        (N₀.quotientEquivOfIsCompl (U.comap Q₀.subtype) hcompl).symm
      map_app' u := by
        change quotientQuadricForm Q P₀ hP₀ (Submodule.Quotient.mk ⟨u.1, hUQ₀ u.2⟩) = Q u.1
        rw [quotientQuadricForm_mk] }
  rw [← isEllipticQuadricForm_iff_of_isometryEquiv eUQ]
  exact isEllipticQuadricForm_restrict_polarSubmodule_span_pair hQ hvQ hwQ hvw

/-- The set $\mathsf{L}(P_0)$ of projective lines contained in `projectiveQuadric Q` passing
through `P₀`. -/
def quadricLinesThrough (Q : QuadraticForm K V) (P₀ : ℙ K V) :
    Set (Projectivization.Subspace K V) :=
  {ℓ : Projectivization.Subspace K V | Module.finrank K ℓ.submodule = 2 ∧ P₀ ∈ ℓ ∧
    (ℓ : Set (ℙ K V)) ⊆ projectiveQuadric Q}

/-- Definitional unfolding of `Papers.arxiv_2111_07350.quadricLinesThrough`. -/
theorem quadricLinesThrough_def (Q : QuadraticForm K V) (P₀ : ℙ K V) :
    quadricLinesThrough Q P₀ =
      {ℓ : Projectivization.Subspace K V | Module.finrank K ℓ.submodule = 2 ∧ P₀ ∈ ℓ ∧
        (ℓ : Set (ℙ K V)) ⊆ projectiveQuadric Q} := rfl

/-- Characterization of membership in `Papers.arxiv_2111_07350.quadricLinesThrough`. -/
@[simp, grind =]
theorem mem_quadricLinesThrough_iff {Q : QuadraticForm K V} {P₀ : ℙ K V}
    {ℓ : Projectivization.Subspace K V} :
    ℓ ∈ quadricLinesThrough Q P₀ ↔
      Module.finrank K ℓ.submodule = 2 ∧ P₀ ∈ ℓ ∧
        (ℓ : Set (ℙ K V)) ⊆ projectiveQuadric Q := Iff.rfl

/-- Every line in `quadricLinesThrough Q P₀` is contained in `pointPolarHyperplane Q P₀` when
`P₀ ∈ projectiveQuadric Q`. -/
theorem quadricLinesThrough_le_pointPolarHyperplane {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) {ℓ : Projectivization.Subspace K V}
    (hℓ : ℓ ∈ quadricLinesThrough Q P₀) :
    ℓ ≤ pointPolarHyperplane Q P₀ := fun R hR ↦ by
  refine mem_pointPolarHyperplane_iff.mpr ?_
  exact (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀ (hℓ.2.2 hR)).mp
    (SetLike.coe_subset_coe.mpr (joinLine_le_iff.mpr ⟨hℓ.2.1, hR⟩) |>.trans hℓ.2.2)

/-- Explicit bijection between projective lines in `pointPolarHyperplane Q P₀` passing through
`P₀` and projective points of `ℙ K (TangentQuotient Q P₀)`. -/
noncomputable def tangentQuotientLineEquiv {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) :
    {ℓ : Projectivization.Subspace K V // Module.finrank K ℓ.submodule = 2 ∧ P₀ ∈ ℓ ∧
      ℓ ≤ pointPolarHyperplane Q P₀} ≃ ℙ K (TangentQuotient Q P₀) :=
  let Q₀ := polarSubmodule Q P₀.submodule
  let N₀ := P₀.submodule.comap Q₀.subtype
  have hP₀Q₀ : P₀.submodule ≤ Q₀ := submodule_le_polarSubmodule_of_mem_quadric hP₀
  have hN₀_dim : Module.finrank K N₀ = 1 := by
    rw [← Submodule.finrank_map_subtype_eq Q₀ N₀, Submodule.map_comap_subtype,
      inf_eq_right.mpr hP₀Q₀, P₀.finrank_submodule]
  have hN₀_fin : Module.Finite K N₀ := Module.finite_of_finrank_pos (by omega)
  { toFun := fun ℓ ↦ by
      have hℓQ₀ : ℓ.1.submodule ≤ Q₀ :=
        (Subspace.submodule.monotone ℓ.2.2.2).trans_eq (submodule_pointPolarHyperplane Q P₀)
      have hP₀ℓ : P₀.submodule ≤ ℓ.1.submodule := submodule_le_of_mem ℓ.2.2.1
      have hℓ_fin : Module.Finite K ℓ.1.submodule := Module.finite_of_finrank_pos (by omega)
      have hℓc_eq : Submodule.comap Q₀.subtype ℓ.1.submodule ≃ₗ[K] ℓ.1.submodule :=
        Submodule.comapSubtypeEquivOfLe hℓQ₀
      have hℓc_fin : Module.Finite K (ℓ.1.submodule.comap Q₀.subtype) :=
        Module.Finite.equiv hℓc_eq.symm
      have hℓc_dim : Module.finrank K (ℓ.1.submodule.comap Q₀.subtype) = 2 := by
        rw [LinearEquiv.finrank_eq hℓc_eq, ℓ.2.1]
      let f : (ℓ.1.submodule.comap Q₀.subtype) →ₗ[K] TangentQuotient Q P₀ :=
        N₀.mkQ.comp (ℓ.1.submodule.comap Q₀.subtype).subtype
      have hker : (LinearMap.ker f).map (ℓ.1.submodule.comap Q₀.subtype).subtype = N₀ := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, f]
        refine ⟨?_, fun hxN ↦ ⟨⟨x, hP₀ℓ hxN⟩, hxN, rfl⟩⟩
        rintro ⟨_, hxN, rfl⟩; exact hxN
      have hker_dim : Module.finrank K (LinearMap.ker f) = 1 := by
        rw [← Submodule.finrank_map_subtype_eq _ (LinearMap.ker f), hker, hN₀_dim]
      have hrg_dim : Module.finrank K (LinearMap.range f) = 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        omega
      exact (equivSubmodule K (TangentQuotient Q P₀)).symm ⟨LinearMap.range f, hrg_dim⟩
    invFun := fun x ↦ by
      let M : Submodule K Q₀ := x.submodule.comap N₀.mkQ
      have hN₀M : N₀ ≤ M := fun u hu ↦ by
        simp only [M, Submodule.mem_comap, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero N₀).mpr hu, Submodule.zero_mem]
      have hM_fin : Module.Finite K M := by
        have hx_fin : Module.Finite K x.submodule :=
          Module.finite_of_finrank_pos (by rw [x.finrank_submodule]; omega)
        obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (p := x.submodule)
          (fun hb ↦ by have := x.finrank_submodule; rw [hb, finrank_bot] at this; omega)
        obtain ⟨w, hw⟩ := Submodule.mkQ_surjective N₀ u
        have hwM : w ∈ M := by simp only [M, Submodule.mem_comap, hw, hu]
        have hM_eq : M = (K ∙ w) ⊔ N₀ := by
          refine le_antisymm (fun m hm ↦ ?_)
            (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hwM) hN₀M)
          have hm_sub : N₀.mkQ m ∈ x.submodule := hm
          have hsp_x : x.submodule = K ∙ u := by
            refine (Submodule.eq_of_le_of_finrank_eq
              ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) ?_).symm
            rw [finrank_span_singleton hu0, x.finrank_submodule]
          rw [hsp_x, Submodule.mem_span_singleton] at hm_sub
          obtain ⟨c, hc⟩ := hm_sub
          have hdiff : m - c • w ∈ N₀ := by
            rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul,
              hw, hc, sub_self]
          rw [← add_sub_cancel (c • w) m]
          exact Submodule.add_mem_sup
            (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self w)) hdiff
        rw [hM_eq, Module.Finite.iff_fg]
        exact Submodule.FG.sup (Submodule.fg_span_singleton w) (Module.Finite.iff_fg.mp hN₀_fin)
      let g : M →ₗ[K] TangentQuotient Q P₀ := N₀.mkQ.comp M.subtype
      have hrg : LinearMap.range g = x.submodule := by
        ext z; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mkQ_apply, g, M]
        refine ⟨?_, fun hz ↦ ?_⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact hv
        · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective N₀ z; exact ⟨⟨v, hz⟩, rfl⟩
      have hker : (LinearMap.ker g).map M.subtype = N₀ := by
        ext z
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, g]
        refine ⟨?_, fun hzN ↦ ⟨⟨z, hN₀M hzN⟩, hzN, rfl⟩⟩
        rintro ⟨_, hzN, rfl⟩; exact hzN
      have hM_dim : Module.finrank K M = 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker g
        rw [hrg, x.finrank_submodule, ← Submodule.finrank_map_subtype_eq M (LinearMap.ker g),
          hker, hN₀_dim] at hrn
        omega
      let L : Submodule K V := M.map Q₀.subtype
      refine ⟨L.projectivization, ?_, ?_, ?_⟩
      · rw [Subspace.submodule.apply_symm_apply, Submodule.finrank_map_subtype_eq, hM_dim]
      · rw [← P₀.mk_rep, ← Subspace.mem_submodule_iff L.projectivization P₀.rep_ne_zero,
          Subspace.submodule.apply_symm_apply]
        have hp : P₀.rep ∈ Q₀ :=
          hP₀Q₀ (P₀.submodule_eq ▸ Submodule.mem_span_singleton_self P₀.rep)
        have hpN : (⟨P₀.rep, hp⟩ : Q₀) ∈ N₀ := by
          change P₀.rep ∈ P₀.submodule
          rw [P₀.submodule_eq]
          exact Submodule.mem_span_singleton_self P₀.rep
        exact ⟨⟨P₀.rep, hp⟩, hN₀M hpN, rfl⟩
      · rw [← Subspace.submodule.map_rel_iff, Subspace.submodule.apply_symm_apply,
          submodule_pointPolarHyperplane]
        rintro _ ⟨z, _, rfl⟩; exact z.2
    left_inv := fun ℓ ↦ Subtype.ext <| Subspace.submodule.injective <| by
      have hℓQ₀ : ℓ.1.submodule ≤ Q₀ :=
        (Subspace.submodule.monotone ℓ.2.2.2).trans_eq (submodule_pointPolarHyperplane Q P₀)
      have hP₀ℓ : P₀.submodule ≤ ℓ.1.submodule := submodule_le_of_mem ℓ.2.2.1
      have hN₀ℓ : N₀ ≤ ℓ.1.submodule.comap Q₀.subtype := fun u hu ↦ hP₀ℓ hu
      have hfwd_sub : ∀ h : Module.finrank K
            (LinearMap.range (N₀.mkQ.comp (ℓ.1.submodule.comap Q₀.subtype).subtype)) = 1,
          ((equivSubmodule K (TangentQuotient Q P₀)).symm ⟨LinearMap.range
            (N₀.mkQ.comp (ℓ.1.submodule.comap Q₀.subtype).subtype), h⟩).submodule =
            (ℓ.1.submodule.comap Q₀.subtype).map N₀.mkQ := fun h ↦ by
        change ((equivSubmodule K (TangentQuotient Q P₀)) _).1 = _
        rw [(equivSubmodule K (TangentQuotient Q P₀)).apply_symm_apply]
        ext z
        simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mem_map]
        exact ⟨fun ⟨⟨v, hv⟩, h'⟩ ↦ ⟨v, hv, h'⟩, fun ⟨v, hv, h'⟩ ↦ ⟨⟨v, hv⟩, h'⟩⟩
      dsimp only
      rw [Subspace.submodule.apply_symm_apply, hfwd_sub _, Submodule.comap_map_eq,
        Submodule.ker_mkQ, sup_eq_left.mpr hN₀ℓ, Submodule.map_comap_subtype,
        inf_eq_right.mpr hℓQ₀]
    right_inv := fun x ↦ submodule_injective <| by
      dsimp only
      change ((equivSubmodule K (TangentQuotient Q P₀))
        ((equivSubmodule K (TangentQuotient Q P₀)).symm _)).1 =
        (equivSubmodule K (TangentQuotient Q P₀) x).1
      rw [(equivSubmodule K (TangentQuotient Q P₀)).apply_symm_apply]
      ext z
      simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, coe_equivSubmodule]
      constructor
      · rintro ⟨⟨w, hw⟩, rfl⟩
        rwa [Subspace.submodule.apply_symm_apply,
          Submodule.comap_map_eq_of_injective Q₀.subtype_injective] at hw
      · intro hz
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective N₀ z
        refine ⟨⟨v, ?_⟩, rfl⟩
        rw [Subspace.submodule.apply_symm_apply,
          Submodule.comap_map_eq_of_injective Q₀.subtype_injective]
        exact hz }

/-- The underlying `1`-dimensional submodule of `tangentQuotientLineEquiv hP₀ ℓ` is the image
under `mkQ` of `ℓ.1.submodule.comap (polarSubmodule Q P₀.submodule).subtype`. -/
theorem submodule_tangentQuotientLineEquiv_apply {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q)
    (ℓ : {ℓ : Projectivization.Subspace K V // Module.finrank K ℓ.submodule = 2 ∧ P₀ ∈ ℓ ∧
      ℓ ≤ pointPolarHyperplane Q P₀}) :
    (tangentQuotientLineEquiv hP₀ ℓ).submodule =
      (ℓ.1.submodule.comap (polarSubmodule Q P₀.submodule).subtype).map
        (P₀.submodule.comap (polarSubmodule Q P₀.submodule).subtype).mkQ := by
  dsimp only [tangentQuotientLineEquiv]
  change (equivSubmodule K (TangentQuotient Q P₀)
    ((equivSubmodule K (TangentQuotient Q P₀)).symm _)).1 = _
  rw [(equivSubmodule K (TangentQuotient Q P₀)).apply_symm_apply]
  ext z
  simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mem_map]
  exact ⟨fun ⟨⟨v, hv⟩, h⟩ ↦ ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv⟩, h⟩⟩

/-- Under `tangentQuotientLineEquiv hP₀`, a line lies in `quadricLinesThrough Q P₀` if and only
if its corresponding point lies on `projectiveQuadric (quotientQuadricForm Q P₀ hP₀)`. -/
theorem tangentQuotientLineEquiv_mem_projectiveQuadric_iff {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q)
    (ℓ : {ℓ : Projectivization.Subspace K V // Module.finrank K ℓ.submodule = 2 ∧ P₀ ∈ ℓ ∧
      ℓ ≤ pointPolarHyperplane Q P₀}) :
    tangentQuotientLineEquiv hP₀ ℓ ∈ projectiveQuadric (quotientQuadricForm Q P₀ hP₀) ↔
      ℓ.1 ∈ quadricLinesThrough Q P₀ := by
  let Q₀ := polarSubmodule Q P₀.submodule
  have hℓQ₀ : ℓ.1.submodule ≤ Q₀ :=
    (Subspace.submodule.monotone ℓ.2.2.2).trans_eq (submodule_pointPolarHyperplane Q P₀)
  rw [mem_projectiveQuadric_iff, submodule_tangentQuotientLineEquiv_apply hP₀,
    mem_quadricLinesThrough_iff, subset_projectiveQuadric_iff_isTotallyIsotropic,
    QuadraticMap.isTotallyIsotropic_iff]
  refine ⟨fun h ↦ ⟨ℓ.2.1, ℓ.2.2.1, fun v hv ↦ ?_⟩, fun ⟨_, _, h⟩ z hz ↦ ?_⟩
  · have hmem : Submodule.Quotient.mk ⟨v, hℓQ₀ hv⟩ ∈
        (ℓ.1.submodule.comap Q₀.subtype).map (P₀.submodule.comap Q₀.subtype).mkQ :=
      Submodule.mem_map_of_mem hv
    have h0 := h _ hmem
    rwa [quotientQuadricForm_mk] at h0
  · rw [Submodule.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    rw [Submodule.mkQ_apply, quotientQuadricForm_mk]
    exact h x.1 hx

/-- `tangentQuotientLineEquiv hP₀` preserves and reflects polar orthogonality as subspace
containment `ℓ₁.1 ≤ polarSubspace Q ℓ₂.1`. -/
theorem tangentQuotientLineEquiv_arePolarOrthogonal_iff {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q)
    (ℓ₁ ℓ₂ : {ℓ : Projectivization.Subspace K V // Module.finrank K ℓ.submodule = 2 ∧ P₀ ∈ ℓ ∧
      ℓ ≤ pointPolarHyperplane Q P₀}) :
    ArePolarOrthogonal (quotientQuadricForm Q P₀ hP₀)
        (tangentQuotientLineEquiv hP₀ ℓ₁) (tangentQuotientLineEquiv hP₀ ℓ₂) ↔
      ℓ₁.1 ≤ polarSubspace Q ℓ₂.1 := by
  let Q₀ := polarSubmodule Q P₀.submodule
  have hℓ₁Q₀ : ℓ₁.1.submodule ≤ Q₀ :=
    (Subspace.submodule.monotone ℓ₁.2.2.2).trans_eq (submodule_pointPolarHyperplane Q P₀)
  have hℓ₂Q₀ : ℓ₂.1.submodule ≤ Q₀ :=
    (Subspace.submodule.monotone ℓ₂.2.2.2).trans_eq (submodule_pointPolarHyperplane Q P₀)
  rw [arePolarOrthogonal_iff, submodule_tangentQuotientLineEquiv_apply hP₀ ℓ₁,
    submodule_tangentQuotientLineEquiv_apply hP₀ ℓ₂, ← Subspace.submodule.map_rel_iff,
    submodule_polarSubspace]
  refine ⟨fun h v hv ↦ mem_polarSubmodule_iff.mpr fun w hw ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · have h1 : Submodule.Quotient.mk ⟨v, hℓ₁Q₀ hv⟩ ∈
        (ℓ₁.1.submodule.comap Q₀.subtype).map (P₀.submodule.comap Q₀.subtype).mkQ :=
      Submodule.mem_map_of_mem hv
    have h2 : Submodule.Quotient.mk ⟨w, hℓ₂Q₀ hw⟩ ∈
        (ℓ₂.1.submodule.comap Q₀.subtype).map (P₀.submodule.comap Q₀.subtype).mkQ :=
      Submodule.mem_map_of_mem hw
    have hpol := h _ h1 _ h2
    rw [polar_quotientQuadricForm_mk, QuadraticMap.polar_comm] at hpol
    exact hpol
  · rw [Submodule.mem_map] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    change QuadraticMap.polar (quotientQuadricForm Q P₀ hP₀)
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = 0
    rw [polar_quotientQuadricForm_mk, QuadraticMap.polar_comm]
    exact (mem_polarSubmodule_iff.mp (h hx)) y.1 hy

/-- Equivalence identifying `quadricLinesThrough Q P₀` ($\mathsf{L}(P_0)$) with the projective
quadric `projectiveQuadric (quotientQuadricForm Q P₀ hP₀)`. -/
noncomputable def quadricLinesThroughEquiv {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) :
    quadricLinesThrough Q P₀ ≃ projectiveQuadric (quotientQuadricForm Q P₀ hP₀) where
  toFun ℓ :=
    ⟨tangentQuotientLineEquiv hP₀ ⟨ℓ.1, ℓ.2.1, ℓ.2.2.1,
        quadricLinesThrough_le_pointPolarHyperplane hP₀ ℓ.2⟩,
      (tangentQuotientLineEquiv_mem_projectiveQuadric_iff hP₀ _).mpr ℓ.2⟩
  invFun x :=
    ⟨((tangentQuotientLineEquiv hP₀).symm x.1).1,
      (tangentQuotientLineEquiv_mem_projectiveQuadric_iff hP₀ _).mp (by simp [x.2])⟩
  left_inv ℓ := Subtype.ext <| by
    simp [(tangentQuotientLineEquiv hP₀).symm_apply_apply]
  right_inv x := Subtype.ext <| (tangentQuotientLineEquiv hP₀).apply_symm_apply x.1

/-- Evaluating `quadricLinesThroughEquiv hP₀` applies `tangentQuotientLineEquiv hP₀`. -/
@[simp, grind =]
theorem coe_quadricLinesThroughEquiv_apply {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) (ℓ : quadricLinesThrough Q P₀) :
    (quadricLinesThroughEquiv hP₀ ℓ : ℙ K (TangentQuotient Q P₀)) =
      tangentQuotientLineEquiv hP₀ ⟨ℓ.1, ℓ.2.1, ℓ.2.2.1,
        quadricLinesThrough_le_pointPolarHyperplane hP₀ ℓ.2⟩ := rfl

/-- The underlying `1`-dimensional submodule of `quadricLinesThroughEquiv hP₀ ℓ`. -/
theorem submodule_quadricLinesThroughEquiv_apply {Q : QuadraticForm K V} {P₀ : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) (ℓ : quadricLinesThrough Q P₀) :
    (quadricLinesThroughEquiv hP₀ ℓ : ℙ K (TangentQuotient Q P₀)).submodule =
      (ℓ.1.submodule.comap (polarSubmodule Q P₀.submodule).subtype).map
        (P₀.submodule.comap (polarSubmodule Q P₀.submodule).subtype).mkQ := by
  rw [coe_quadricLinesThroughEquiv_apply, submodule_tangentQuotientLineEquiv_apply]

/-- Equivalence between generators of `Q` containing `P₀` and generators of
`quotientQuadricForm Q P₀ hP₀` when `IsEllipticQuadricForm (r + 1) Q`. -/
noncomputable def quotientGeneratorEquiv {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm (r + 1) Q) {P₀ : ℙ K V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    {G : Projectivization.Subspace K V // IsQuadricGenerator Q G ∧ P₀ ∈ G} ≃
      {G' : Projectivization.Subspace K (TangentQuotient Q P₀) //
        IsQuadricGenerator (quotientQuadricForm Q P₀ hP₀) G'} :=
  let Q₀ := polarSubmodule Q P₀.submodule
  let N₀ := P₀.submodule.comap Q₀.subtype
  have hV_fin : FiniteDimensional K V := hQ.finiteDimensional
  have hQ' : IsEllipticQuadricForm r (quotientQuadricForm Q P₀ hP₀) := by
    simpa using isEllipticQuadricForm_quotientQuadricForm hQ (Nat.succ_pos r) hP₀
  have hP₀Q₀ : P₀.submodule ≤ Q₀ := submodule_le_polarSubmodule_of_mem_quadric hP₀
  have hN₀_dim : Module.finrank K N₀ = 1 := by
    rw [← Submodule.finrank_map_subtype_eq Q₀ N₀, Submodule.map_comap_subtype,
      inf_eq_right.mpr hP₀Q₀, P₀.finrank_submodule]
  { toFun := fun ⟨G, hG, hP₀G⟩ ↦ by
      have hGti : Q.IsTotallyIsotropic G.submodule :=
        subset_projectiveQuadric_iff_isTotallyIsotropic.mp
          ((isQuadricGenerator_iff_subset_and_finrank hQ).mp hG).1
      have hGQ₀ : G.submodule ≤ Q₀ := fun v hv ↦ mem_polarSubmodule_iff.mpr fun w hw ↦
        hGti.polar_eq_zero (submodule_le_of_mem hP₀G hw) hv
      have hP₀_le : P₀.submodule ≤ G.submodule := submodule_le_of_mem hP₀G
      let M : Submodule K Q₀ := G.submodule.comap Q₀.subtype
      have hM_fin : Module.Finite K M := inferInstance
      have hM_dim : Module.finrank K M = r + 1 := by
        rw [← Submodule.finrank_map_subtype_eq Q₀ M, Submodule.map_comap_subtype,
          inf_eq_right.mpr hGQ₀]
        exact ((isQuadricGenerator_iff_subset_and_finrank hQ).mp hG).2
      let f : M →ₗ[K] TangentQuotient Q P₀ := N₀.mkQ.comp M.subtype
      have hker : (LinearMap.ker f).map M.subtype = N₀ := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, f]
        refine ⟨?_, fun hx ↦ ⟨⟨x, hP₀_le hx⟩, hx, rfl⟩⟩
        rintro ⟨_, hx, rfl⟩; exact hx
      have hker_dim : Module.finrank K (LinearMap.ker f) = 1 := by
        rw [← Submodule.finrank_map_subtype_eq M _, hker, hN₀_dim]
      have hrg_dim : Module.finrank K (LinearMap.range f) = r := by
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        omega
      let G' : Projectivization.Subspace K (TangentQuotient Q P₀) :=
        (M.map N₀.mkQ).projectivization
      have hG'_sub : G'.submodule = M.map N₀.mkQ := Subspace.submodule.apply_symm_apply _
      have hG'_rg : G'.submodule = LinearMap.range f := by
        rw [hG'_sub]; ext u
        simp only [Submodule.mem_map, LinearMap.mem_range]
        exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv⟩, h⟩, fun ⟨⟨v, hv⟩, h⟩ ↦ ⟨v, hv, h⟩⟩
      refine ⟨G', (isQuadricGenerator_iff_subset_and_finrank hQ').mpr ⟨?_, ?_⟩⟩
      · rw [subset_projectiveQuadric_iff_isTotallyIsotropic, QuadraticMap.isTotallyIsotropic_iff,
          hG'_sub]
        rintro _ ⟨v, hv, rfl⟩
        rw [Submodule.mkQ_apply, quotientQuadricForm_mk]
        exact hGti.apply_eq_zero hv
      · rw [hG'_rg, hrg_dim]
    invFun := fun ⟨G', hG'⟩ ↦ by
      have hG'ti : (quotientQuadricForm Q P₀ hP₀).IsTotallyIsotropic G'.submodule :=
        subset_projectiveQuadric_iff_isTotallyIsotropic.mp
          ((isQuadricGenerator_iff_subset_and_finrank hQ').mp hG').1
      let M : Submodule K Q₀ := G'.submodule.comap N₀.mkQ
      have hM_fin : Module.Finite K M := inferInstance
      have hN₀M : N₀ ≤ M := fun u hu ↦ by
        simp only [M, Submodule.mem_comap, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero N₀).mpr hu, Submodule.zero_mem]
      let g : M →ₗ[K] TangentQuotient Q P₀ := N₀.mkQ.comp M.subtype
      have hrg : LinearMap.range g = G'.submodule := by
        ext u; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mkQ_apply, g, M]
        refine ⟨?_, fun hu ↦ ?_⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact hv
        · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective N₀ u; exact ⟨⟨v, hu⟩, rfl⟩
      have hker : (LinearMap.ker g).map M.subtype = N₀ := by
        ext u
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, g]
        refine ⟨?_, fun hu ↦ ⟨⟨u, hN₀M hu⟩, hu, rfl⟩⟩
        rintro ⟨_, hu, rfl⟩; exact hu
      have hG'_dim : Module.finrank K G'.submodule = r :=
        ((isQuadricGenerator_iff_subset_and_finrank hQ').mp hG').2
      have hM_dim : Module.finrank K M = r + 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker g
        rw [hrg, hG'_dim, ← Submodule.finrank_map_subtype_eq M _, hker, hN₀_dim] at hrn
        omega
      let G : Projectivization.Subspace K V := (M.map Q₀.subtype).projectivization
      have hG_sub : G.submodule = M.map Q₀.subtype := Subspace.submodule.apply_symm_apply _
      refine ⟨G, (isQuadricGenerator_iff_subset_and_finrank hQ).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [subset_projectiveQuadric_iff_isTotallyIsotropic, QuadraticMap.isTotallyIsotropic_iff,
          hG_sub]
        rintro _ ⟨v, hv, rfl⟩
        have hvQ : (quotientQuadricForm Q P₀ hP₀) (N₀.mkQ v) = 0 := hG'ti.apply_eq_zero hv
        rw [Submodule.mkQ_apply, quotientQuadricForm_mk] at hvQ
        exact hvQ
      · rw [hG_sub, Submodule.finrank_map_subtype_eq, hM_dim]
      · rw [← P₀.mk_rep, ← Subspace.mem_submodule_iff G P₀.rep_ne_zero, hG_sub]
        have hp : P₀.rep ∈ Q₀ :=
          hP₀Q₀ (P₀.submodule_eq ▸ Submodule.mem_span_singleton_self P₀.rep)
        have hpN : (⟨P₀.rep, hp⟩ : Q₀) ∈ N₀ := by
          change P₀.rep ∈ P₀.submodule
          rw [P₀.submodule_eq]
          exact Submodule.mem_span_singleton_self P₀.rep
        exact ⟨⟨P₀.rep, hp⟩, hN₀M hpN, rfl⟩
    left_inv := fun ⟨G, hG, hP₀G⟩ ↦ Subtype.ext <| Subspace.submodule.injective <| by
      have hGti : Q.IsTotallyIsotropic G.submodule :=
        subset_projectiveQuadric_iff_isTotallyIsotropic.mp
          ((isQuadricGenerator_iff_subset_and_finrank hQ).mp hG).1
      have hGQ₀ : G.submodule ≤ Q₀ := fun v hv ↦ mem_polarSubmodule_iff.mpr fun w hw ↦
        hGti.polar_eq_zero (submodule_le_of_mem hP₀G hw) hv
      have hN₀G : N₀ ≤ G.submodule.comap Q₀.subtype := fun u hu ↦
        submodule_le_of_mem hP₀G hu
      simp only [Subspace.submodule.apply_symm_apply, Submodule.comap_map_eq, Submodule.ker_mkQ,
        sup_eq_left.mpr hN₀G, Submodule.map_comap_subtype, inf_eq_right.mpr hGQ₀]
    right_inv := fun ⟨G', hG'⟩ ↦ Subtype.ext <| Subspace.submodule.injective <| by
      simp only [Subspace.submodule.apply_symm_apply,
        Submodule.comap_map_eq_of_injective Q₀.subtype_injective,
        Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective N₀)] }

/-- The underlying submodule of `(quotientGeneratorEquiv hQ hP₀ G).1`. -/
theorem submodule_quotientGeneratorEquiv_apply {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm (r + 1) Q) {P₀ : ℙ K V} (hP₀ : P₀ ∈ projectiveQuadric Q)
    (G : {G : Projectivization.Subspace K V // IsQuadricGenerator Q G ∧ P₀ ∈ G}) :
    (quotientGeneratorEquiv hQ hP₀ G).1.submodule =
      (G.1.submodule.comap (polarSubmodule Q P₀.submodule).subtype).map
        (P₀.submodule.comap (polarSubmodule Q P₀.submodule).subtype).mkQ := by
  change Subspace.submodule (Submodule.projectivization _) = _
  exact Subspace.submodule.apply_symm_apply _

/-- The underlying submodule of `((quotientGeneratorEquiv hQ hP₀).symm G').1`. -/
theorem submodule_quotientGeneratorEquiv_symm_apply {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm (r + 1) Q) {P₀ : ℙ K V} (hP₀ : P₀ ∈ projectiveQuadric Q)
    (G' : {G' : Projectivization.Subspace K (TangentQuotient Q P₀) //
      IsQuadricGenerator (quotientQuadricForm Q P₀ hP₀) G'}) :
    ((quotientGeneratorEquiv hQ hP₀).symm G').1.submodule =
      (G'.1.submodule.comap
        (P₀.submodule.comap (polarSubmodule Q P₀.submodule).subtype).mkQ).map
        (polarSubmodule Q P₀.submodule).subtype := by
  change Subspace.submodule (Submodule.projectivization _) = _
  exact Subspace.submodule.apply_symm_apply _

end QuotientPolarSpace

end Papers.arxiv_2111_07350
