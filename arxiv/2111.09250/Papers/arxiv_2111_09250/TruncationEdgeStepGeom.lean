module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.TruncationEdgeStepAux

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-`j` Edge-Truncation Pattern Budget & Composite Geometry (`psdness.tex` §6.7)

Establishes the pattern budget and composite active-linearization geometry for bounding
`sparseAugTEdgeStepL` and `sparseAugTEdgeStepR`:

1. **Parameterized Pattern Budget**: `patDenomCF`, `patDenomCF_pos`,
   `sum_chainFactorOrbits_inv_cProdCF_le`, and `sum_inv_patDenomCF_le_one`.
2. **Composite Shape Properties & Active-Linearization Transport**: `stepComp_props` and
   `stepComp_activeLin_transport` (`τ_tot.v ≤ 3 * D_V`, `E_tot = τ_tot.vertexExcess + k_i`,
   `τ_tot.E.card ≤ 21 * E_tot`, `TouchesTwoChainFactors`, and `τ_tot.v + |I_tot| ≤ E_tot + 2 * d`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Section 1: Parameterized Pattern Budget `patDenomCF` -/

/-- Per-pattern budget denominator evaluated at an arbitrary `cFunction` threshold `C_cf ≥ 4`
independent of the chain edge-cap `C_chain`. -/
@[expose]
noncomputable def patDenomCF (C_cf : ℕ) {n d D_V C_chain j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C_chain j})
    (orb : {orb // orb ∈ chainPermOrbits O}) : ℝ :=
  let α := chainFactorShape O
  let P := chainPermOrbitPattern orb
  let E_sum := ∑ i : Fin (2 * j + 1), (α i).vertexExcess
  (3 * (d : ℝ)) ^ (2 * j + 1) *
    (∏ i : Fin (2 * j + 1), cFunction d D_V C_cf 10 (α i)) *
    (2 : ℝ) ^ (P.numIntersections + 1) *
    (4 * (d : ℝ)) ^ E_sum *
    (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections

/-- Formula for `patDenomCF`. -/
theorem patDenomCF_eq (C_cf : ℕ) {n d D_V C_chain j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C_chain j})
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    patDenomCF C_cf O orb =
      (3 * (d : ℝ)) ^ (2 * j + 1) *
        (∏ i : Fin (2 * j + 1), cFunction d D_V C_cf 10 (chainFactorShape O i)) *
        (2 : ℝ) ^ ((chainPermOrbitPattern orb).numIntersections + 1) *
        (4 * (d : ℝ)) ^ (∑ i : Fin (2 * j + 1), (chainFactorShape O i).vertexExcess) *
        (((3 * D_V : ℕ) : ℝ)) ^ (chainPermOrbitPattern orb).numIntersections := rfl

/-- `patDenomCF C_cf O orb > 0` whenever `1 ≤ d`, `1 ≤ D_V`, `1 ≤ C_cf`. -/
theorem patDenomCF_pos {n d D_V C_chain C_cf j : ℕ} (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 1 ≤ C_cf)
    (O : {O // O ∈ chainFactorOrbits n d D_V C_chain j})
    (orb : {orb // orb ∈ chainPermOrbits O}) : 0 < patDenomCF C_cf O orb := by
  unfold patDenomCF
  have hprod : 0 < ∏ i : Fin (2 * j + 1), cFunction d D_V C_cf 10 (chainFactorShape O i) :=
    Finset.prod_pos fun i _ ↦ cFunction_pos hd hDV hC _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hDV_pos : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
  positivity

/-- Helper: two permissible augmented shapes sharing a ribbon in `ribbons n` have equal
`cFunction`. -/
theorem cFunction_eq_of_ribbons_eq {n d D_V C_cf C' : ℕ} {α β : AugShape}
    (hα : α.IsPermissibleShape d) (hβ : β.IsPermissibleShape d)
    (hne : (α.ribbons n).Nonempty) (heq : α.ribbons n = β.ribbons n) :
    cFunction d D_V C_cf C' α = cFunction d D_V C_cf C' β := by
  classical
  obtain ⟨R, hRα⟩ := hne
  have hRβ : R ∈ β.ribbons n := heq ▸ hRα
  obtain ⟨φ₁, _, hφ₁⟩ := Finset.mem_image.mp hRα
  obtain ⟨φ₂, _, hφ₂⟩ := Finset.mem_image.mp hRβ
  have hcard : ∀ (γ : AugShape) (φ : Fin γ.v ↪ Fin n), γ.embed φ = R →
      γ.v = R.V.card ∧ γ.U.card = R.A.card ∧ γ.V.card = R.B.card ∧
      γ.nonABVerts.card = R.nonABVerts.card ∧ γ.edgeSupport.card = R.toRibbon.edgeSupport.card ∧
      γ.nonABEdges.card = R.nonABEdges.card := by
    intro γ φ hφ
    have hV : R.V = Finset.univ.map φ := by rw [← hφ]; rfl
    have hA : R.A = γ.U.map φ := by rw [← hφ]; rfl
    have hB : R.B = γ.V.map φ := by rw [← hφ]; rfl
    have hE : R.E = γ.E.map (mapNonDiagEdge φ) := by rw [← hφ]; rfl
    have hnabV : R.nonABVerts = γ.nonABVerts.map φ := by
      simp only [AugRibbon.nonABVerts_eq, AugShape.nonABVerts_eq, hV, hA, hB, ← Finset.map_inter,
        ← Finset.map_sdiff]
    have hsupp : R.toRibbon.edgeSupport = γ.edgeSupport.map (mapNonDiagEdgeEmb φ) := by
      ext e; simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
        AugShape.edgeSupport_eq, hE,
        Finset.mem_map, Multiset.mem_toFinset, Multiset.mem_map]; rfl
    have hnabE : R.nonABEdges = γ.nonABEdges.map (mapNonDiagEdgeEmb φ) := by
      ext e
      simp only [AugRibbon.nonABEdges_eq, AugShape.nonABEdges_eq, hsupp, hnabV, Finset.mem_inter,
        Finset.mem_map, mem_edgesInside]
      constructor
      · rintro ⟨⟨e₀, he₀, rfl⟩, hed⟩
        refine ⟨e₀, ⟨he₀, fun x hx ↦ ?_⟩, rfl⟩
        obtain ⟨y, hy, hEq⟩ := hed (φ x) ((mem_mapNonDiagEdge_iff φ e₀ (φ x)).mpr ⟨x, hx, rfl⟩)
        exact φ.injective hEq ▸ hy
      · rintro ⟨e₀, ⟨he₀, hed⟩, rfl⟩
        refine ⟨⟨e₀, he₀, rfl⟩, fun y hy ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := (mem_mapNonDiagEdge_iff φ e₀ y).mp hy
        exact ⟨x, hed x hx, rfl⟩
    refine ⟨by rw [hV, Finset.card_map, Finset.card_univ, Fintype.card_fin],
      by rw [hA, Finset.card_map], by rw [hB, Finset.card_map],
      by rw [hnabV, Finset.card_map], by rw [hsupp, Finset.card_map],
      by rw [hnabE, Finset.card_map]⟩
  obtain ⟨hv1, hU1, hV1, hnabV1, hsupp1, hnabE1⟩ := hcard α φ₁ hφ₁
  obtain ⟨hv2, hU2, hV2, hnabV2, hsupp2, hnabE2⟩ := hcard β φ₂ hφ₂
  have hdisc1 : α.disconnComps.card = α.edgeSupport.card - α.nonABEdges.card := by
    rw [← hα.card_inc_edges_eq]
    exact Finset.card_sdiff_of_subset (by simp [AugShape.nonABEdges_eq])
  have hdisc2 : β.disconnComps.card = β.edgeSupport.card - β.nonABEdges.card := by
    rw [← hβ.card_inc_edges_eq]
    exact Finset.card_sdiff_of_subset (by simp [AugShape.nonABEdges_eq])
  have hdisc : α.disconnComps.card = β.disconnComps.card := by omega
  have hw : α.vertexExcess = β.vertexExcess := by
    have hv : α.v = β.v := hv1.trans hv2.symm
    have hU : α.U.card = β.U.card := hU1.trans hU2.symm
    have hV : α.V.card = β.V.card := hV1.trans hV2.symm
    simp only [AugShape.vertexExcess_eq]
    rw [hU, hV]
    congr 1
    exact_mod_cast hv
  simp only [cFunction_eq]
  rw [hnabV1.trans hnabV2.symm, hnabE1.trans hnabE2.symm, hdisc, hw]

/-- Helper: isomorphic augmented shapes have identical `ribbons n`. -/
theorem ribbons_eq_of_isIso {n : ℕ} {α β : AugShape} (h : α.IsIso β) :
    α.ribbons n = β.ribbons n := by
  classical
  obtain ⟨e⟩ := h
  have hcomp : ∀ φ : Fin β.v ↪ Fin n, α.embed (e.toEquiv.toEmbedding.trans φ) = β.embed φ := by
    intro φ
    apply AugRibbon.ext
    · change Finset.univ.map (e.toEquiv.toEmbedding.trans φ) = Finset.univ.map φ
      rw [← Finset.map_map]; congr 1; ext y; simp
    · change α.U.map (e.toEquiv.toEmbedding.trans φ) = β.U.map φ
      rw [← Finset.map_map, e.map_U]
    · change α.V.map (e.toEquiv.toEmbedding.trans φ) = β.V.map φ
      rw [← Finset.map_map, e.map_V]
    · change α.E.map (mapNonDiagEdge (e.toEquiv.toEmbedding.trans φ)) = β.E.map (mapNonDiagEdge φ)
      have hfn : mapNonDiagEdge (e.toEquiv.toEmbedding.trans φ) =
          mapNonDiagEdge φ ∘ mapNonDiagEdge e.toEquiv.toEmbedding := by
        funext ed; exact mapNonDiagEdge_trans _ _ ed
      rw [hfn, ← Multiset.map_map, e.map_E]
    · change α.F_miss.map (mapNonDiagEdgeEmb (e.toEquiv.toEmbedding.trans φ)) =
          β.F_miss.map (mapNonDiagEdgeEmb φ)
      rw [← mapNonDiagEdgeEmb_trans, ← Finset.map_map, e.map_F]
    · change α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb (e.toEquiv.toEmbedding.trans φ))) =
          β.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb φ))
      have hfn : (fun S : Finset (NonDiagEdge α.v) ↦
            S.map (mapNonDiagEdgeEmb (e.toEquiv.toEmbedding.trans φ))) =
          (fun S : Finset (NonDiagEdge β.v) ↦ S.map (mapNonDiagEdgeEmb φ)) ∘
          (fun S : Finset (NonDiagEdge α.v) ↦ S.map (mapNonDiagEdgeEmb e.toEquiv.toEmbedding)) := by
        funext S; simp [← mapNonDiagEdgeEmb_trans, Finset.map_map]
      rw [hfn, ← Multiset.map_map, e.map_Q]
  ext R
  simp only [AugShape.ribbons_eq, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨e.toEquiv.symm.toEmbedding.trans φ, (hcomp _).symm.trans ?_⟩
    congr 1; ext x; simp
  · rintro ⟨φ, rfl⟩
    exact ⟨e.toEquiv.toEmbedding.trans φ, hcomp φ⟩

/-- Sum of `∏_i (cFunction d D_V C_cf 10 (α_O i))⁻¹` over nonempty-orbit tuples `O` is
`≤ (3 * d)^{2j + 1}` for any `C_cf ≥ 4`. -/
theorem sum_chainFactorOrbits_inv_cProdCF_le {n d D_V C_chain C_cf j : ℕ}
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C_cf) :
    ∑ O ∈ (chainFactorOrbits n d D_V C_chain j).attach.filter
        (fun O ↦ (chainPermOrbits O).Nonempty),
      ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (chainFactorShape O i))⁻¹ ≤
      (3 * (d : ℝ)) ^ (2 * j + 1) := by
  classical
  let One := (chainFactorOrbits n d D_V C_chain j).attach.filter
    fun O ↦ (chainPermOrbits O).Nonempty
  let coordOrbs : Fin (2 * j + 1) → Finset (Finset (AugRibbon n)) := fun i ↦
    One.image fun O ↦ O.1 i
  let coordShape : Fin (2 * j + 1) → Finset (AugRibbon n) → AugShape := fun i S ↦
    if h : S ∈ coordOrbs i then chainFactorShape (Classical.choose (Finset.mem_image.mp h)) i
    else ⟨0, 0, ∅, ∅, ∅, 0⟩
  have hcs_props : ∀ (i : Fin (2 * j + 1)) (S : Finset (AugRibbon n)) (hS : S ∈ coordOrbs i),
      (coordShape i S).ribbons n = S ∧
      (coordShape i S).IsPermissibleShape d ∧
      (coordShape i S).nonABVerts.card ≤ D_V := fun i S hS ↦ by
    set O₀ := Classical.choose (Finset.mem_image.mp hS)
    have hO₀ := Classical.choose_spec (Finset.mem_image.mp hS)
    have hcs : coordShape i S = chainFactorShape O₀ i := by
      dsimp only [coordShape]; exact dite_eq_left hS
    rw [hcs]
    obtain ⟨orb, horb⟩ := (Finset.mem_filter.mp hO₀.1).2
    have hp := (chainFactorShape_props O₀ ⟨orb, horb⟩).1 i
    exact ⟨(chainFactorShape_ribbons O₀ i).trans hO₀.2, hp.1, hp.2.2.2⟩
  have hcf_eq : ∀ O ∈ One, ∀ i : Fin (2 * j + 1),
      cFunction d D_V C_cf 10 (chainFactorShape O i) =
        cFunction d D_V C_cf 10 (coordShape i (O.1 i)) := fun O hO i ↦ by
    have hS : O.1 i ∈ coordOrbs i := Finset.mem_image_of_mem _ hO
    obtain ⟨hrib, hperm2, _⟩ := hcs_props i (O.1 i) hS
    obtain ⟨orb, horb⟩ := (Finset.mem_filter.mp hO).2
    have hperm1 := ((chainFactorShape_props O ⟨orb, horb⟩).1 i).1
    have hne : ((chainFactorShape O i).ribbons n).Nonempty := by
      rw [chainFactorShape_ribbons O i]; exact chainFactorOrbits_coord_nonempty O.2 i
    exact cFunction_eq_of_ribbons_eq hperm1 hperm2 hne
      ((chainFactorShape_ribbons O i).trans hrib.symm)
  have hcoord_sum : ∀ i : Fin (2 * j + 1),
      ∑ S ∈ coordOrbs i, (cFunction d D_V C_cf 10 (coordShape i S))⁻¹ ≤ 3 * (d : ℝ) := by
    intro i
    have hinj : Set.InjOn (coordShape i) (coordOrbs i : Set (Finset (AugRibbon n))) :=
      fun S₁ h₁ S₂ h₂ hEq ↦ by
        rw [← (hcs_props i S₁ h₁).1, ← (hcs_props i S₂ h₂).1, hEq]
    rw [← Finset.sum_image (f := fun α ↦ (cFunction d D_V C_cf 10 α)⁻¹) hinj]
    refine sum_inv_cFunction_with_trivial_le hd hDV (by omega) ((coordOrbs i).image (coordShape i))
      ?_ ?_ ?_
    · intro α hα
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
      exact (hcs_props i S hS).2.1
    · intro α hα β hβ hiso
      obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hβ
      have hEq : S₁ = S₂ := by
        rw [← (hcs_props i S₁ hS₁).1, ← (hcs_props i S₂ hS₂).1]
        exact ribbons_eq_of_isIso hiso
      rw [hEq]
    · intro α hα
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
      exact (hcs_props i S hS).2.2
  have hsub : One.image Subtype.val ⊆ Fintype.piFinset coordOrbs := fun O hO ↦ by
    obtain ⟨O', hO', rfl⟩ := Finset.mem_image.mp hO
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_image_of_mem _ hO'
  have hinj_val : Set.InjOn Subtype.val (One : Set {O // O ∈ chainFactorOrbits n d D_V C_chain j})
    :=
    fun _ _ _ _ h ↦ Subtype.ext h
  calc ∑ O ∈ One, ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (chainFactorShape O i))⁻¹
      = ∑ O ∈ One, ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (coordShape i (O.1 i)))⁻¹ :=
        Finset.sum_congr rfl fun O hO ↦
          Finset.prod_congr rfl fun i _ ↦ by rw [hcf_eq O hO i]
    _ = ∑ O ∈ One.image Subtype.val,
          ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (coordShape i (O i)))⁻¹ :=
        (Finset.sum_image (f := fun O : Fin (2 * j + 1) → Finset (AugRibbon n) ↦
          ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (coordShape i (O i)))⁻¹) hinj_val).symm
    _ ≤ ∑ O ∈ Fintype.piFinset coordOrbs,
          ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (coordShape i (O i)))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr
            (cFunction_pos hd hDV (by omega) _).le
    _ = ∏ i : Fin (2 * j + 1),
          ∑ S ∈ coordOrbs i, (cFunction d D_V C_cf 10 (coordShape i S))⁻¹ :=
        (Finset.prod_univ_sum coordOrbs
          fun i S ↦ (cFunction d D_V C_cf 10 (coordShape i S))⁻¹).symm
    _ ≤ ∏ _i : Fin (2 * j + 1), (3 * (d : ℝ)) := by
        gcongr with i
        · intro i _
          exact Finset.sum_nonneg fun _ _ ↦
            inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le
        · exact hcoord_sum i
    _ = (3 * (d : ℝ)) ^ (2 * j + 1) := by simp

/-- Sum of `(patDenomCF C_cf O orb)⁻¹` over all `(O, orb)` at depth `j` is at most `1`. -/
theorem sum_inv_patDenomCF_le_one {n d D_V C_chain C_cf j : ℕ}
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C_cf) :
    ∑ O ∈ (chainFactorOrbits n d D_V C_chain j).attach,
      ∑ orb ∈ (chainPermOrbits O).attach, (patDenomCF C_cf O orb)⁻¹ ≤ 1 := by
  classical
  have hsum2 : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
    intro m
    have h1 : ∀ t : ℕ, ∑ k ∈ Finset.range t, ((2 : ℝ) ^ (k + 1))⁻¹ = 1 - ((2 : ℝ) ^ t)⁻¹ := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hne : (2 : ℝ) ^ t ≠ 0 := by positivity
        field_simp [hne]; ring
    rw [h1 m]
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
    linarith
  have hO_bound : ∀ O : {O // O ∈ chainFactorOrbits n d D_V C_chain j},
      ∑ orb ∈ (chainPermOrbits O).attach, (patDenomCF C_cf O orb)⁻¹ ≤
        ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ *
          ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (chainFactorShape O i))⁻¹ := by
    intro O
    set α := chainFactorShape O
    set C_prod := ∏ i : Fin (2 * j + 1), cFunction d D_V C_cf 10 (α i)
    set E_sum := ∑ i : Fin (2 * j + 1), (α i).vertexExcess
    have hC_pos : 0 < C_prod := Finset.prod_pos fun i _ ↦ cFunction_pos hd hDV (by omega) _
    have hmaps : ∀ orb ∈ (chainPermOrbits O).attach,
        (chainPermOrbitPattern orb).numIntersections ∈ Finset.range (3 * D_V + 1) := fun orb _ ↦ by
      have hgl : Fintype.card (AugIntersectionPattern.GluedVerts α) ≤ 3 * D_V :=
        (chainFactorShape_props O orb).2.2.2.1
      have hle : (chainPermOrbitPattern orb).numIntersections ≤
          Fintype.card (AugIntersectionPattern.GluedVerts α) := Nat.sub_le ..
      exact Finset.mem_range.mpr (by omega)
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (chainPermOrbits O).attach) (t := Finset.range (3 * D_V + 1))
      (g := fun orb ↦ (chainPermOrbitPattern orb).numIntersections) hmaps
      (fun orb ↦ (patDenomCF C_cf O orb)⁻¹)
    rw [← hfib]
    have hk_bound : ∀ k ∈ Finset.range (3 * D_V + 1),
        ∑ orb ∈ (chainPermOrbits O).attach.filter
            (fun orb ↦ (chainPermOrbitPattern orb).numIntersections = k),
            (patDenomCF C_cf O orb)⁻¹ ≤
          ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ := by
      intro k _
      let S_k := (chainPermOrbits O).attach.filter
        fun orb ↦ (chainPermOrbitPattern orb).numIntersections = k
      by_cases hne : S_k.Nonempty
      · obtain ⟨orb₀, horb₀⟩ := hne
        have hprops := chainFactorShape_props O orb₀
        let Pset := S_k.image chainPermOrbitPattern
        have hinj : Set.InjOn chainPermOrbitPattern (S_k : Set {orb // orb ∈ chainPermOrbits O}) :=
          fun _ _ _ _ hEq ↦ chainPermOrbits_patterns_nonequiv
            (by rw [hEq]; exact AugIntersectionPattern.patternEquiv_refl _)
        have hPcard : S_k.card = Pset.card := (Finset.card_image_of_injOn hinj).symm
        have hcnt := AugIntersectionPattern.count_nonequivalent_intersection_patterns
          (D_SoS := d) (D_V := D_V) (k := k) hd hprops.2.2.1
          (fun i ↦ (hprops.1 i).2.2.1) (fun i ↦ (hprops.1 i).1.2.1)
          (fun i ↦ (hprops.1 i).1.2.2.1) hprops.2.2.2.1 Pset
          (fun P hP ↦ by
            obtain ⟨orb, horb, rfl⟩ := Finset.mem_image.mp hP
            exact (Finset.mem_filter.mp horb).2)
          (fun P₁ h₁ P₂ h₂ heq ↦ by
            obtain ⟨o₁, _, rfl⟩ := Finset.mem_image.mp h₁
            obtain ⟨o₂, _, rfl⟩ := Finset.mem_image.mp h₂
            rw [chainPermOrbits_patterns_nonequiv heq])
        have hSk_le : (S_k.card : ℝ) ≤ (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k := by
          rw [hPcard]; simpa only [E_sum, AugShape.vertexExcess_eq] using hcnt
        have hconst : ∀ orb ∈ S_k, (patDenomCF C_cf O orb)⁻¹ =
            (((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) *
              ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k)⁻¹ := fun orb horb ↦ by
          have hk_eq : (chainPermOrbitPattern orb).numIntersections = k :=
            (Finset.mem_filter.mp horb).2
          unfold patDenomCF; dsimp only; rw [hk_eq]
          simp only [_root_.mul_inv_rev]; ring
        have hpos_d : (0 : ℝ) < (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k := by
          have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          have : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
          positivity
        change ∑ orb ∈ S_k, (patDenomCF C_cf O orb)⁻¹ ≤ _
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        calc (S_k.card : ℝ) *
              ((((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) *
                ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k)⁻¹)
            ≤ ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k) *
              ((((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) *
                ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k)⁻¹) :=
              mul_le_mul_of_nonneg_right hSk_le (by positivity)
          _ = ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ := by
              field_simp [hpos_d.ne']
      · change ∑ orb ∈ S_k, (patDenomCF C_cf O orb)⁻¹ ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    calc ∑ k ∈ Finset.range (3 * D_V + 1),
          ∑ orb ∈ (chainPermOrbits O).attach.filter
            (fun orb ↦ (chainPermOrbitPattern orb).numIntersections = k),
            (patDenomCF C_cf O orb)⁻¹
        ≤ ∑ k ∈ Finset.range (3 * D_V + 1),
            ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ :=
          Finset.sum_le_sum hk_bound
      _ = ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ *
            ∑ k ∈ Finset.range (3 * D_V + 1), ((2 : ℝ) ^ (k + 1))⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hsum2 (3 * D_V + 1)) (by positivity)
      _ = ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ *
            ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (α i))⁻¹ := by
          rw [mul_one, Finset.prod_inv_distrib]
  have h3d_pos : (0 : ℝ) < (3 * (d : ℝ)) ^ (2 * j + 1) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  let One := (chainFactorOrbits n d D_V C_chain j).attach.filter
    fun O ↦ (chainPermOrbits O).Nonempty
  have hsplit : ∑ O ∈ (chainFactorOrbits n d D_V C_chain j).attach,
        ∑ orb ∈ (chainPermOrbits O).attach, (patDenomCF C_cf O orb)⁻¹ =
      ∑ O ∈ One, ∑ orb ∈ (chainPermOrbits O).attach, (patDenomCF C_cf O orb)⁻¹ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun O _ hnot ↦ ?_
    have hemp : chainPermOrbits O = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hne⟩)
    have hcard0 : (chainPermOrbits O).attach.card = 0 := by
      rw [Finset.card_attach, hemp, Finset.card_empty]
    rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty]
  rw [hsplit]
  calc ∑ O ∈ One, ∑ orb ∈ (chainPermOrbits O).attach, (patDenomCF C_cf O orb)⁻¹
      ≤ ∑ O ∈ One, ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ *
            ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (chainFactorShape O i))⁻¹ :=
        Finset.sum_le_sum fun O _ ↦ hO_bound O
    _ = ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ *
          ∑ O ∈ One, ∏ i : Fin (2 * j + 1), (cFunction d D_V C_cf 10 (chainFactorShape O i))⁻¹ :=
        (Finset.mul_sum ..).symm
    _ ≤ ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * (3 * (d : ℝ)) ^ (2 * j + 1) :=
        mul_le_mul_of_nonneg_left (sum_chainFactorOrbits_inv_cProdCF_le hd hDV hC) (by positivity)
    _ = 1 := inv_mul_cancel₀ h3d_pos.ne'

/-! ### Section 2: Composite Shape Properties & Active-Linearization Transport -/

/-- Helper: vertex count of `augChainOfSk ps U` is bounded by
`T₀.V.card + properVertsList (ps.map Prod.fst) + properVertsList (ps.map Prod.snd)`. -/
private lemma augChainOfSk_V_card_le {n d D_V C_c : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n} {U : AugRibbon n},
      IsValidMidIntChainSk n d D_V C_c j ps T₀ → U ∈ permMiddleOfMidSet T₀ →
      (augChainOfSk ps U).V.card ≤
        T₀.V.card + properVertsList (ps.map Prod.fst) + properVertsList (ps.map Prod.snd)
  | 0, _, T₀, U, ⟨rfl, hT₀v, _⟩, hU => by
      classical
      have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₀v).2.2 hU).2.1
      have hUV : U.V = T₀.V := congrArg Ribbon.V hsk
      simp [augChainOfSk_eq, hUV]
  | j + 1, _, T₀, U, ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid, _, _, _, _⟩, hU => by
      have ih := augChainOfSk_V_card_le hrest hU
      have hT₀sk := (isValidMidIntChainSk_pieces hrest).1
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
      have hvab := augChainOfSk_vab rest (congrArg Ribbon.V hsk) (congrArg Ribbon.A hsk)
        (congrArg Ribbon.B hsk)
      have hGB : G₀.B ⊆ (augChainOfSk rest U).V :=
        (hmid.2.2.1.trans hvab.2.1.symm) ▸ (augChainOfSk rest U).hA
      have hG'B : G'₀.B ⊆ (augChainOfSk rest U).V :=
        (hmid.2.2.2.1.symm.trans hvab.2.2.symm) ▸ (augChainOfSk rest U).hB
      have hVsub : (augChainOfSk ((G₀, G'₀) :: rest) U).V ⊆
          (G₀.V \ G₀.B) ∪ (augChainOfSk rest U).V ∪ (G'₀.V \ G'₀.B) := by
        intro v hv
        change v ∈ G₀.V ∪ (augChainOfSk rest U).V ∪ G'₀.V at hv
        rcases Finset.mem_union.mp hv with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · by_cases hvB : v ∈ G₀.B
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hGB hvB))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1,
              hvB⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · by_cases hvB : v ∈ G'₀.B
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hG'B hvB))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h3, hvB⟩)
      have hcard : (augChainOfSk ((G₀, G'₀) :: rest) U).V.card ≤
          (G₀.V.card - G₀.B.card) + (augChainOfSk rest U).V.card + (G'₀.V.card - G'₀.B.card) := by
        have h1 := (Finset.card_le_card hVsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le (G₀.V \ G₀.B) (augChainOfSk rest U).V
        rw [Finset.card_sdiff_of_subset G'₀.hB] at h1
        rw [Finset.card_sdiff_of_subset G₀.hB] at h2
        omega
      have hp_step : ∀ (G : Ribbon n) (gs : List (Ribbon n)),
          (G.V.card - G.B.card) + properVertsList gs ≤ properVertsList (G :: gs) := fun G gs ↦ by
        cases gs with
        | nil => simp
        | cons g gs' => simp
      have hp1 := hp_step G₀ (rest.map Prod.fst)
      have hp2 := hp_step G'₀ (rest.map Prod.snd)
      simp only [List.map_cons]
      omega

/-- Helper: `T₀.V.card + chainPairVertSum ps - (chainPairBdSum ps + T₀.A.card) ≤
chainVertexExcessSum ps T₀`. -/
private lemma chain_delta_le_excess {n d D_V C_c : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C_c j ps T₀ →
      ((T₀.V.card + chainPairVertSum ps : ℕ) : ℝ) - ((chainPairBdSum ps + T₀.A.card : ℕ) : ℝ) ≤
        chainVertexExcessSum ps T₀
  | 0, _, T₀, hval => by
      have hEq := (validMidIntChainSk_bd_mono hval).1
      rcases hval with ⟨rfl, _, _⟩
      simp only [chainPairVertSum_nil, chainPairBdSum_nil,
        chainVertexExcessSum_nil, add_zero,
        zero_add]
      rw [← hEq]; push_cast; ring_nf; linarith
  | j + 1, _, T₀, ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid, _, _, _, _⟩ => by
      have ih := chain_delta_le_excess hrest
      have hGA : G₀.B.card ≤ G₀.A.card := by
        have hmvs := (hmid.1.2.1 G₀.B G₀.hB).mpr rfl
        rw [hmvs.2]; exact mvsCard_le_left _ _ _
      have hG'A : G'₀.B.card ≤ G'₀.A.card := by
        have hmvs := (hmid.2.1.2.1 G'₀.B G'₀.hB).mpr rfl
        rw [hmvs.2]; exact mvsCard_le_left _ _ _
      have hGA_R : (G₀.B.card : ℝ) ≤ (G₀.A.card : ℝ) := by exact_mod_cast hGA
      have hG'A_R : (G'₀.B.card : ℝ) ≤ (G'₀.A.card : ℝ) := by exact_mod_cast hG'A
      simp only [chainPairVertSum_cons,
        chainPairBdSum_cons, chainVertexExcessSum_cons]
      push_cast at ih ⊢
      linarith

/-- Helper: every boundary edge of `augChainOfSk ((G₀, G'₀) :: rest) U` inside `A` or `B` lies in
`(augChainOfSk ((G₀, G'₀) :: rest) U).F_miss`. -/
private lemma augChainOfSk_bd_edges_in_F {n : ℕ} (G₀ G'₀ : Ribbon n)
    (rest : List (Ribbon n × Ribbon n)) (U : AugRibbon n) :
    edgesInside (augChainOfSk ((G₀, G'₀) :: rest) U).A ⊆
      (augChainOfSk ((G₀, G'₀) :: rest) U).F_miss ∧
    edgesInside (augChainOfSk ((G₀, G'₀) :: rest) U).B ⊆
      (augChainOfSk ((G₀, G'₀) :: rest) U).F_miss := by
  constructor
  · intro e he
    simp only [augChainOfSk_eq] at he ⊢
    simp only [List.map_cons, augChainRibbon_cons_A,
      augChainRibbon_cons_F_miss,
      augLeftOfMid_A,
      augLeftOfMid_F_miss, Ribbon.bdEdges_eq,
      Finset.mem_union] at he ⊢
    tauto
  · intro e he
    simp only [augChainOfSk_eq] at he ⊢
    simp only [List.map_cons,
      augChainRibbon_cons_B, augChainRibbon_cons_F_miss,
      augLeftOfMid_A,
      augLeftOfMid_F_miss, Ribbon.bdEdges_eq,
      Finset.mem_union] at he ⊢
    tauto

/-- Helper: in a left ribbon `L`, every vertex `v ∈ L.B \ L.A` has an incident edge in `L.E`. -/
private lemma left_B_sdiff_A_has_edge {n : ℕ} {L : Ribbon n} (hL : L.IsLeft)
    {v : Fin n} (hvB : v ∈ L.B) (hvnotA : v ∉ L.A) : ∃ e ∈ L.E, v ∈ e.1 := by
  by_contra hno
  push Not at hno
  have hsep : IsVertexSep L.simpleGraph L.A L.B (L.B.erase v) := by
    intro a ha b hb w
    by_cases hbv : b = v
    · subst b
      cases hrev : w.reverse with
      | nil => exact (hvnotA ha).elim
      | @cons _ u _ hbu _ =>
        have he := (Ribbon.simpleGraph_adj.mp hbu).2
        exact (hno ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hbu.ne⟩ he (Sym2.mem_mk_left v u)).elim
    · exact ⟨b, SimpleGraph.Walk.end_mem_support w, Finset.mem_erase.mpr ⟨hbv, hb⟩⟩
  have hmvs : IsMinVertexSep L.simpleGraph L.A L.B L.B := (hL.2.1 L.B L.hB).mpr rfl
  have hle : L.B.card ≤ (L.B.erase v).card := hmvs.2.symm ▸ mvsCard_le_card hsep
  have hlt : (L.B.erase v).card < L.B.card := Finset.card_erase_lt_of_mem hvB
  omega

/-- **Structural properties of the composite shape `τ_tot = AugShape.ofRibbon (stepComp y)`** for
any `y ∈ validStepItemsL n d D_V C j` and its inner pattern `(O_in, orb_in)`. -/
theorem stepComp_props {n d D_V C j : ℕ} {y : StepItem n}
    (hy : y ∈ validStepItemsL n d D_V C j)
    (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
    (orb_in : {orb // orb ∈ chainPermOrbits O_in})
    (hy_orb : y.2 ∈ orb_in.1) :
    let R_in := augChainOfSk y.2.1.1 y.2.2
    let R_tot := stepComp y
    let τ_tot := AugShape.ofRibbon R_tot
    let αL := AugShape.ofRibbon y.1.1
    let αL' := AugShape.ofRibbon y.1.2
    let P_in := chainPermOrbitPattern orb_in
    let E_in := ∑ i : Fin (2 * (j + 1) + 1), (chainFactorShape O_in i).vertexExcess
    let E_tot := αL.vertexExcess + E_in + αL'.vertexExcess
    τ_tot.v ≤ 3 * D_V ∧ τ_tot.U.card ≤ d ∧ τ_tot.V.card ≤ d ∧
    E_tot = τ_tot.vertexExcess + (P_in.numIntersections : ℝ) ∧
    τ_tot.E.card = y.1.1.E.card + R_in.E.card + y.1.2.E.card ∧
    (τ_tot.E.card : ℝ) ≤ 21 * E_tot ∧
    τ_tot.v + y.1.1.B.card + y.1.2.B.card = y.1.1.V.card + R_in.V.card + y.1.2.V.card ∧
    E_in = chainVertexExcessSum y.2.1.1 y.2.1.2 ∧
    0 ≤ τ_tot.vertexExcess := by
  classical
  intro R_in R_tot τ_tot αL αL' P_in E_in E_tot
  obtain ⟨hL, hLsp, hL', hL'sp, hch, ⟨G₀, G'₀, rest₀, hps, _⟩, hpc, hpv1, hpv2⟩ :=
    validStepItemsL_props hy
  obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hL
  obtain ⟨L'₀, hL'₀, hL'eq⟩ := Finset.mem_image.mp hL'
  obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hch
  have hpc_comp := (properlyComposable_triple_iff y.1.1.toRibbon R_in.toRibbon y.1.2.toRibbon
    hpc.1 hpc.2.1).mpr hpc.2.2
  have hV_LR : y.1.1.V ∩ R_in.V = y.1.1.B := hpc_comp.1.2
  have hV_L' : (y.1.1.V ∪ R_in.V) ∩ y.1.2.V = y.1.2.B := by
    have h := hpc_comp.2.2
    simpa using h.trans hpc.2.1
  have hv_eq : τ_tot.v = R_tot.V.card := (ofRibbon_map_fields R_tot).1
  have hcard12 : (y.1.1.V ∪ R_in.V).card + y.1.1.B.card = y.1.1.V.card + R_in.V.card := by
    rw [← hV_LR]; exact Finset.card_union_add_card_inter y.1.1.V R_in.V
  have hcard123 : (y.1.1.V ∪ R_in.V ∪ y.1.2.V).card + y.1.2.B.card =
      (y.1.1.V ∪ R_in.V).card + y.1.2.V.card := by
    rw [← hV_L']; exact Finset.card_union_add_card_inter (y.1.1.V ∪ R_in.V) y.1.2.V
  have hv_sum : τ_tot.v + y.1.1.B.card + y.1.2.B.card =
      y.1.1.V.card + R_in.V.card + y.1.2.V.card := by
    rw [hv_eq]; change (y.1.1.V ∪ R_in.V ∪ y.1.2.V).card + _ + _ = _; omega
  -- `τ_tot.v ≤ 3 * D_V`!
  have hR_in_V : R_in.V.card ≤ y.2.1.2.V.card + properVertsList (y.2.1.1.map Prod.fst) +
      properVertsList (y.2.1.1.map Prod.snd) := augChainOfSk_V_card_le hval hU
  have hT₀_V : y.2.1.2.V.card ≤ D_V := by
    have hT₀m : y.2.1.2 ∈ validMiddleMidSkeletons n d D_V := by
      have hrec : ∀ {m : ℕ} {ps' : List (Ribbon n × Ribbon n)} {T' : Ribbon n},
          IsValidMidIntChainSk n d D_V (D_V ^ 2) m ps' T' →
          T' ∈ validMiddleMidSkeletons n d D_V := by
        intro m; induction m with
        | zero => intro _ _ ⟨_, h, _⟩; exact h
        | succ m ih => intro _ _ ⟨_, _, _, _, h, _⟩; exact ih h
      exact hrec hval
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀m).1).2.2.2
  have hpv1_split : (y.1.1.V.card - y.1.1.B.card) + properVertsList (y.2.1.1.map Prod.fst) ≤
    D_V := by
    rw [hps] at hpv1 ⊢
    simpa only [List.map_cons, properVertsWith_nil, properVertsWith_cons, properVertsList_nil,
      properVertsList_cons, AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A,
      AugRibbon.toRibbon_B] using hpv1
  have hpv2_split : (y.1.2.V.card - y.1.2.B.card) + properVertsList (y.2.1.1.map Prod.snd) ≤
    D_V := by
    rw [hps] at hpv2 ⊢
    simpa only [List.map_cons, properVertsWith_nil, properVertsWith_cons, properVertsList_nil,
      properVertsList_cons, AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A,
      AugRibbon.toRibbon_B] using hpv2
  have hLB_le : y.1.1.B.card ≤ y.1.1.V.card := Finset.card_le_card y.1.1.hB
  have hL'B_le : y.1.2.B.card ≤ y.1.2.V.card := Finset.card_le_card y.1.2.hB
  have hτ_vle : τ_tot.v ≤ 3 * D_V := by omega
  have hU_le : τ_tot.U.card ≤ d := by
    rw [ofRibbon_U_card R_tot]; change y.1.1.A.card ≤ d; rw [← hLeq]
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.1
  have hV_le : τ_tot.V.card ≤ d := by
    rw [ofRibbon_V_card R_tot]; change y.1.2.A.card ≤ d; rw [← hL'eq]
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL'₀).1).1).2.1
  -- Connect `y.2` to `x₀ := chainPermOrbitRep orb_in` via `σ`:
  obtain ⟨σ, hσ⟩ := ((chainPermOrbitRep_props orb_in).2.2.2 y.2).mp hy_orb
  set x₀ := chainPermOrbitRep orb_in
  have hR_in_map : (augChainOfSk x₀.1.1 x₀.2).mapPerm σ = R_in := by
    rw [← augChainOfSk_mapPerm σ x₀.1.1 x₀.2]
    exact congrArg (fun x : ChainItem n ↦ augChainOfSk x.1.1 x.2) hσ
  have hP_emb := chainPermOrbitEmbed_spec orb_in
  have hP_cards : P_in.toAugShape.v = R_in.V.card ∧ P_in.toAugShape.U.card = R_in.A.card ∧
      P_in.toAugShape.V.card = R_in.B.card ∧ P_in.toAugShape.E.card = R_in.E.card := by
    have hV : (augChainOfSk x₀.1.1 x₀.2).V = Finset.univ.map (chainPermOrbitEmbed orb_in) := by
      rw [← hP_emb]; rfl
    have hA : (augChainOfSk x₀.1.1 x₀.2).A =
      P_in.toAugShape.U.map (chainPermOrbitEmbed orb_in) := by
      rw [← hP_emb]; rfl
    have hB : (augChainOfSk x₀.1.1 x₀.2).B =
      P_in.toAugShape.V.map (chainPermOrbitEmbed orb_in) := by
      rw [← hP_emb]; rfl
    have hE : (augChainOfSk x₀.1.1 x₀.2).E =
        P_in.toAugShape.E.map (mapNonDiagEdge (chainPermOrbitEmbed orb_in)) := by
      rw [← hP_emb]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hR_in_map]
      change P_in.toAugShape.v = ((augChainOfSk x₀.1.1 x₀.2).V.map σ.toEmbedding).card
      rw [Finset.card_map, hV, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · rw [← hR_in_map]
      change P_in.toAugShape.U.card = ((augChainOfSk x₀.1.1 x₀.2).A.map σ.toEmbedding).card
      rw [Finset.card_map, hA, Finset.card_map]
    · rw [← hR_in_map]
      change P_in.toAugShape.V.card = ((augChainOfSk x₀.1.1 x₀.2).B.map σ.toEmbedding).card
      rw [Finset.card_map, hB, Finset.card_map]
    · rw [← hR_in_map]
      change P_in.toAugShape.E.card = ((augChainOfSk x₀.1.1 x₀.2).E.map (permEdgeEmb σ)).card
      rw [Multiset.card_map, hE, Multiset.card_map]
  have hE_in_pat : E_in = P_in.toAugShape.vertexExcess + (P_in.numIntersections : ℝ) :=
    AugIntersectionPattern.sum_excess_eq_toAugShape_add_intersections
      (chainFactorShape_props O_in orb_in).2.2.1 P_in
  have hE_in_chain : E_in = chainVertexExcessSum y.2.1.1 y.2.1.2 := by
    have h1 := (chainFactorShape_props O_in orb_in).2.2.2.2
    have h2 : chainVertexExcessSum x₀.1.1 x₀.1.2 = chainVertexExcessSum y.2.1.1 y.2.1.2 := by
      rw [← hσ]
      have haux : ∀ (ps' : List (Ribbon n × Ribbon n)) (T' : Ribbon n),
          chainVertexExcessSum (ps'.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (T'.mapPerm σ) =
            chainVertexExcessSum ps' T' := by
        intro ps' T'; induction ps' with
        | nil => simp
        | cons q r ih =>
          rcases q with ⟨G₁, G'₁⟩
          simp only [List.map_cons, chainVertexExcessSum_cons]
          rw [ih]; simp
      exact (haux x₀.1.1 x₀.1.2).symm
    exact h1.trans h2
  have hτ_w : τ_tot.vertexExcess =
      αL.vertexExcess + P_in.toAugShape.vertexExcess + αL'.vertexExcess := by
    have hP_w : P_in.toAugShape.vertexExcess =
        (R_in.V.card : ℝ) - ((R_in.A.card + R_in.B.card : ℕ) : ℝ) / 2 := by
      simp only [AugShape.vertexExcess_eq]
      rw [hP_cards.2.1, hP_cards.2.2.1]
      congr 1
      exact_mod_cast hP_cards.1
    rw [ofRibbon_vertexExcess R_tot, ofRibbon_vertexExcess y.1.1, ofRibbon_vertexExcess y.1.2,
      hP_w]
    have hcast : (R_tot.V.card : ℝ) + (y.1.1.B.card : ℝ) + (y.1.2.B.card : ℝ) =
        (y.1.1.V.card : ℝ) + (R_in.V.card : ℝ) + (y.1.2.V.card : ℝ) := by
      exact_mod_cast (hv_eq ▸ hv_sum)
    have hB1 : (y.1.1.B.card : ℝ) = (R_in.A.card : ℝ) := by
      exact_mod_cast congrArg Finset.card hpc.1
    have hB2 : (y.1.2.B.card : ℝ) = (R_in.B.card : ℝ) := by
      exact_mod_cast (congrArg Finset.card hpc.2.1).symm
    change (R_tot.V.card : ℝ) - ((y.1.1.A.card + y.1.2.A.card : ℕ) : ℝ) / 2 = _
    push_cast; linarith
  have hE_tot_eq : E_tot = τ_tot.vertexExcess + (P_in.numIntersections : ℝ) := by
    dsimp only [E_tot]; linarith
  have hE_card : τ_tot.E.card = y.1.1.E.card + R_in.E.card + y.1.2.E.card := by
    rw [ofRibbon_E_card R_tot]
    change (y.1.1.E + R_in.E + y.1.2.E).card = _
    simp [Multiset.card_add]
  have hE_21 : (τ_tot.E.card : ℝ) ≤ 21 * E_tot := by
    have hleft21 : ∀ (U : AugRibbon n), U ∈ augLeftSet n d D_V → U.IsSparse 9 →
        (U.E.card : ℝ) ≤ 21 * (AugShape.ofRibbon U).vertexExcess := fun U hUm hUsp ↦ by
      obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hUm
      set β := AugShape.ofRibbon (augLeftOfMid L₁)
      have hperm := ofRibbon_isPermissibleShape_of_left hL₁
      have hsp10 : β.IsSparse 10 := by
        have h9 := (ofRibbon_isSparse (s := 9) (augLeftOfMid L₁)).mpr hUsp
        simp only [AugShape.isSparse_iff] at h9 ⊢
        exact h9.trans (Nat.mul_le_mul_right _ (by omega))
      have hinc : (β.edgeSupport \ β.nonABEdges).card ≤ (Finset.univ \ (β.U ∪ β.V)).card := by
        rw [hperm.card_inc_edges_eq]
        calc β.disconnComps.card ≤ β.disconnVerts.card := by
              rw [AugShape.disconnComps_eq]; exact @Finset.card_image_le _ _ _ _ (Classical.decEq _)
          _ ≤ (Finset.univ \ (β.U ∪ β.V)).card := by
              refine Finset.card_le_card fun v hv ↦ ?_
              have hnab := (Finset.mem_sdiff.mp hv).1
              have hnotc := (Finset.mem_sdiff.mp hv).2
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun huv ↦ hnotc ?_⟩
              refine Finset.mem_filter.mpr ⟨hnab, v, ?_, SimpleGraph.Reachable.rfl⟩
              exact Finset.mem_sdiff.mpr ⟨huv, (Finset.mem_sdiff.mp hnab).2⟩
      have heb := AugShape.edge_bound_single hperm.1 hsp10 hinc
      rw [ofRibbon_E_card (augLeftOfMid L₁)] at heb
      simp only [AugShape.vertexExcess_eq]; push_cast
      simpa [show ((2 * 10 + 1 : ℕ) : ℝ) = 21 by norm_num] using heb
    have h1 := hleft21 y.1.1 hL hLsp
    have h2 := hleft21 y.1.2 hL' hL'sp
    have h3 : (R_in.E.card : ℝ) ≤ 21 * E_in := by
      rw [← hP_cards.2.2.2]; exact pattern_E_card_le O_in orb_in
    rw [hE_card]; push_cast; dsimp only [E_tot]; linarith
  have hw_nn : 0 ≤ τ_tot.vertexExcess :=
    le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) τ_tot.vertexExcess_ge.2
  exact ⟨hτ_vle, hU_le, hV_le, hE_tot_eq, hE_card, hE_21, hv_sum, hE_in_chain, hw_nn⟩

/-- **Active-linearization transport from `τ_tot = AugShape.ofRibbon (stepComp y)` to `R_in`**:
every active linearization `S ∈ τ_tot.activeLinSet` retains all edges of `y.1.1` and `y.1.2`, drops
only cross-factor edges inside `R_in`, has isolated vertices contained in
`isolatedVertsOfEdgeSet R_in E_lin_in`, and satisfies the Menger tradeoff
`τ_tot.v + |I_tot| ≤ E_tot + 2 * d`. -/
theorem stepComp_activeLin_transport {n d D_V C j : ℕ} {y : StepItem n}
    (hy : y ∈ validStepItemsL n d D_V C j)
    {S : Finset (NonDiagEdge (AugShape.ofRibbon (stepComp y)).v)}
    (hS : S ∈ (AugShape.ofRibbon (stepComp y)).activeLinSet) :
    let R_in := augChainOfSk y.2.1.1 y.2.2
    let R_tot := stepComp y
    let τ_tot := AugShape.ofRibbon R_tot
    let ψ := AugShape.canonEmbed R_tot
    let E_tot_lin := S.map (mapNonDiagEdgeEmb ψ)
    let E_lin_in := E_tot_lin ∩ R_in.toRibbon.edgeSupport
    E_lin_in ⊆ R_in.toRibbon.edgeSupport ∧
    S.card = y.1.1.E.card + E_lin_in.card + y.1.2.E.card ∧
    (τ_tot.edgeSupport \ S).card = (R_in.toRibbon.edgeSupport \ E_lin_in).card ∧
    (∀ e ∈ R_in.toRibbon.edgeSupport \ E_lin_in, TouchesTwoChainFactors y.2.1.1 y.2.2 e) ∧
    (τ_tot.withSimpleEdges S).isolatedVerts.card ≤
      (isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in).card ∧
    ((τ_tot.v + (τ_tot.withSimpleEdges S).isolatedVerts.card : ℕ) : ℝ) ≤
      (AugShape.ofRibbon y.1.1).vertexExcess + chainVertexExcessSum y.2.1.1 y.2.1.2 +
        (AugShape.ofRibbon y.1.2).vertexExcess + 2 * (d : ℝ) := by
  classical
  intro R_in R_tot τ_tot ψ E_tot_lin E_lin_in
  obtain ⟨hL, _, hL', _, hch, ⟨G₀, G'₀, rest₀, hps, _⟩, hpc, _, _⟩ := validStepItemsL_props hy
  obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hL
  obtain ⟨L'₀, hL'₀, hL'eq⟩ := Finset.mem_image.mp hL'
  obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hch
  have hL₀L : L₀.IsLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
  have hL₀sk : L₀.IsMidSkeleton := (Finset.mem_filter.mp hL₀).2
  have hL'₀L : L'₀.IsLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hL'₀).1).2
  have hL'₀sk : L'₀.IsMidSkeleton := (Finset.mem_filter.mp hL'₀).2
  have hL_left : y.1.1.toRibbon.IsLeft := by rw [← hLeq]; exact hL₀L
  have hL'_left : y.1.2.toRibbon.IsLeft := by rw [← hL'eq]; exact hL'₀L
  have hLperm : y.1.1.IsPermissible := hLeq ▸ augLeftOfMid_isPermissible hL₀L hL₀sk
  have hL'perm : y.1.2.IsPermissible := hL'eq ▸ augLeftOfMid_isPermissible hL'₀L hL'₀sk
  have hL_Q : y.1.1.Q_quasi = 0 := by rw [← hLeq]; rfl
  have hL'_Q : y.1.2.Q_quasi = 0 := by rw [← hL'eq]; rfl
  have hpc1 : y.1.1.B = R_in.A := hpc.1
  have hpc2 : R_in.B = y.1.2.B := hpc.2.1
  have hpc_comp := (properlyComposable_triple_iff y.1.1.toRibbon R_in.toRibbon y.1.2.toRibbon
    hpc.1 hpc.2.1).mpr hpc.2.2
  have hV_LR : y.1.1.V ∩ R_in.V = y.1.1.B := hpc_comp.1.2
  have hV_L' : (y.1.1.V ∪ R_in.V) ∩ y.1.2.V = y.1.2.B := by
    have h := hpc_comp.2.2
    simpa using h.trans hpc.2.1
  -- Endpoints of `y.1.1.E` and `y.1.2.E` lie outside the other factors:
  have hL_end : ∀ e ∈ y.1.1.E, ∃ v ∈ e.1, v ∈ y.1.1.V ∧ v ∉ R_in.V ∧ v ∉ y.1.2.V := by
    intro e he
    have hnotB : ¬ ∀ v ∈ e.1, v ∈ y.1.1.B := by rw [← hLeq] at he ⊢; exact hL₀L.2.2.1 e he
    push Not at hnotB
    obtain ⟨v, hve, hvnotB⟩ := hnotB
    have hvV : v ∈ y.1.1.V := y.1.1.hE e he v hve
    refine ⟨v, hve, hvV, fun hvR ↦ hvnotB (hV_LR ▸ Finset.mem_inter.mpr ⟨hvV, hvR⟩), fun hvL' ↦ ?_⟩
    have hvL'B : v ∈ y.1.2.B := hV_L' ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvV, hvL'⟩
    have hvR : v ∈ R_in.V := R_in.hB (hpc2.symm ▸ hvL'B)
    exact hvnotB (hV_LR ▸ Finset.mem_inter.mpr ⟨hvV, hvR⟩)
  have hL'_end : ∀ e ∈ y.1.2.E, ∃ v ∈ e.1, v ∈ y.1.2.V ∧ v ∉ y.1.1.V ∧ v ∉ R_in.V := by
    intro e he
    have hnotB : ¬ ∀ v ∈ e.1, v ∈ y.1.2.B := by rw [← hL'eq] at he ⊢; exact hL'₀L.2.2.1 e he
    push Not at hnotB
    obtain ⟨v, hve, hvnotB⟩ := hnotB
    have hvV : v ∈ y.1.2.V := y.1.2.hE e he v hve
    refine ⟨v, hve, hvV,
      fun hvL ↦ hvnotB (hV_L' ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvL, hvV⟩),
      fun hvR ↦ hvnotB (hV_L' ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hvR, hvV⟩)⟩
  have hdisj_LR : Disjoint y.1.1.toRibbon.edgeSupport R_in.toRibbon.edgeSupport :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      obtain ⟨v, hve, _, hvnotR, _⟩ := hL_end e (Multiset.mem_toFinset.mp h1)
      exact hvnotR (R_in.hE e (Multiset.mem_toFinset.mp h2) v hve)
  have hdisj_LL' : Disjoint y.1.1.toRibbon.edgeSupport y.1.2.toRibbon.edgeSupport :=
    Finset.disjoint_left.mpr fun e h1 h3 ↦ by
      obtain ⟨v, hve, _, _, hvnotL'⟩ := hL_end e (Multiset.mem_toFinset.mp h1)
      exact hvnotL' (y.1.2.hE e (Multiset.mem_toFinset.mp h3) v hve)
  have hdisj_RL' : Disjoint R_in.toRibbon.edgeSupport y.1.2.toRibbon.edgeSupport :=
    Finset.disjoint_left.mpr fun e h2 h3 ↦ by
      obtain ⟨v, hve, _, _, hvnotR⟩ := hL'_end e (Multiset.mem_toFinset.mp h3)
      exact hvnotR (R_in.hE e (Multiset.mem_toFinset.mp h2) v hve)
  have hR_emb : τ_tot.embed ψ = R_tot := AugShape.ofRibbon_embed R_tot
  have hV_eq : R_tot.V = Finset.univ.map ψ := congrArg AugRibbon.V hR_emb.symm
  have hA_eq : R_tot.A = τ_tot.U.map ψ := congrArg AugRibbon.A hR_emb.symm
  have hB_eq : R_tot.B = τ_tot.V.map ψ := congrArg AugRibbon.B hR_emb.symm
  have hE_eq : R_tot.E = τ_tot.E.map (mapNonDiagEdge ψ) := congrArg AugRibbon.E hR_emb.symm
  have hF_eq : R_tot.F_miss = τ_tot.F_miss.map (mapNonDiagEdgeEmb ψ) :=
    congrArg AugRibbon.F_miss hR_emb.symm
  have hQ_eq : R_tot.Q_quasi = τ_tot.Q_quasi.map (fun Q ↦ Q.map (mapNonDiagEdgeEmb ψ)) :=
    congrArg AugRibbon.Q_quasi hR_emb.symm
  have hsupp_eq : R_tot.toRibbon.edgeSupport = τ_tot.edgeSupport.map (mapNonDiagEdgeEmb ψ) := by
    ext e
    constructor
    · intro h
      have h1 : e ∈ τ_tot.E.map (mapNonDiagEdge ψ) := by
        have h' : e ∈ R_tot.E := Multiset.mem_toFinset.mp h
        rwa [hE_eq] at h'
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp h1
      exact Finset.mem_map.mpr ⟨e₀, Multiset.mem_toFinset.mpr he₀, rfl⟩
    · intro h
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp h
      have h1 : mapNonDiagEdge ψ e₀ ∈ τ_tot.E.map (mapNonDiagEdge ψ) :=
        Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mp he₀)
      exact Multiset.mem_toFinset.mpr (by rwa [← hE_eq] at h1)
  have hsupp_union : R_tot.toRibbon.edgeSupport =
      y.1.1.toRibbon.edgeSupport ∪ R_in.toRibbon.edgeSupport ∪ y.1.2.toRibbon.edgeSupport := by
    ext e; change e ∈ (y.1.1.E + R_in.E + y.1.2.E).toFinset ↔ _
    simp [Ribbon.edgeSupport_eq, Finset.mem_union]
  have hS_sub : S ⊆ τ_tot.edgeSupport := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hS_drop := (Finset.mem_filter.mp hS).2
  have hEtot_sub : E_tot_lin ⊆ R_tot.toRibbon.edgeSupport := by
    rw [hsupp_eq]; exact Finset.map_subset_map.mpr hS_sub
  have hsdiff_tot : R_tot.toRibbon.edgeSupport \ E_tot_lin =
      (τ_tot.edgeSupport \ S).map (mapNonDiagEdgeEmb ψ) := by
    rw [hsupp_eq]; exact (Finset.map_sdiff _ _).symm
  have hdrop_Rtot : ∀ e ∈ R_tot.toRibbon.edgeSupport \ E_tot_lin,
      2 ≤ R_tot.E.count e ∨ e ∈ R_tot.F_miss ∨ ∃ Q ∈ R_tot.Q_quasi, e ∈ Q := by
    intro e he
    rw [hsdiff_tot] at he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    rcases hS_drop e₀ he₀ with h2 | hF | ⟨Q₀, hQ₀, heQ₀⟩
    · refine Or.inl ?_
      have hcnt : R_tot.E.count (mapNonDiagEdge ψ e₀) = τ_tot.E.count e₀ := by
        rw [hE_eq]; exact Multiset.count_map_eq_count' _ _ (mapNonDiagEdge_injective ψ) _
      change 2 ≤ R_tot.E.count (mapNonDiagEdge ψ e₀); rw [hcnt]; exact h2
    · exact Or.inr (Or.inl (hF_eq ▸ Finset.mem_map_of_mem _ hF))
    · exact Or.inr (Or.inr ⟨Q₀.map (mapNonDiagEdgeEmb ψ), hQ_eq ▸ Multiset.mem_map_of_mem _ hQ₀,
        Finset.mem_map_of_mem _ heQ₀⟩)
  -- Every edge of `y.1.1` and `y.1.2` MUST stay in `E_tot_lin`!
  have hL_in_Elin : y.1.1.toRibbon.edgeSupport ⊆ E_tot_lin := by
    intro e he
    by_contra hnot
    have he_sdiff : e ∈ R_tot.toRibbon.edgeSupport \ E_tot_lin :=
      Finset.mem_sdiff.mpr ⟨hsupp_union ▸ Finset.mem_union_left _ (Finset.mem_union_left _ he),
        hnot⟩
    obtain ⟨v, hve, _, hvnotR, hvnotL'⟩ := hL_end e (Multiset.mem_toFinset.mp he)
    rcases hdrop_Rtot e he_sdiff with h2 | hF | ⟨Q, hQ, heQ⟩
    · have hc1 : y.1.1.E.count e ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp (Ribbon.isProper_iff.mp (augLeftSet_valid hL).1) e
      have hc2 : R_in.E.count e = 0 := Multiset.count_eq_zero.mpr fun h ↦ hvnotR (R_in.hE e h v hve)
      have hc3 : y.1.2.E.count e = 0 :=
        Multiset.count_eq_zero.mpr fun h ↦ hvnotL' (y.1.2.hE e h v hve)
      change 2 ≤ (y.1.1.E + R_in.E + y.1.2.E).count e at h2
      simp only [Multiset.count_add, hc2, hc3] at h2; omega
    · change e ∈ y.1.1.F_miss ∪ R_in.F_miss ∪ y.1.2.F_miss at hF
      rcases Finset.mem_union.mp hF with hF12 | hF3
      · rcases Finset.mem_union.mp hF12 with hF1 | hF2
        · exact hLperm.2.2.2.1 e hF1 (Multiset.mem_toFinset.mp he)
        · exact hvnotR (R_in.hF e hF2 v hve)
      · exact hvnotL' (y.1.2.hF e hF3 v hve)
    · change Q ∈ y.1.1.Q_quasi + R_in.Q_quasi + y.1.2.Q_quasi at hQ
      simp only [hL_Q, hL'_Q, zero_add, add_zero] at hQ
      exact hvnotR (R_in.hQ Q hQ e heQ v hve)
  have hL'_in_Elin : y.1.2.toRibbon.edgeSupport ⊆ E_tot_lin := by
    intro e he
    by_contra hnot
    have he_sdiff : e ∈ R_tot.toRibbon.edgeSupport \ E_tot_lin :=
      Finset.mem_sdiff.mpr ⟨hsupp_union ▸ Finset.mem_union_right _ he, hnot⟩
    obtain ⟨v, hve, _, hvnotL, hvnotR⟩ := hL'_end e (Multiset.mem_toFinset.mp he)
    rcases hdrop_Rtot e he_sdiff with h2 | hF | ⟨Q, hQ, heQ⟩
    · have hc1 : y.1.1.E.count e = 0 :=
        Multiset.count_eq_zero.mpr fun h ↦ hvnotL (y.1.1.hE e h v hve)
      have hc2 : R_in.E.count e = 0 := Multiset.count_eq_zero.mpr fun h ↦ hvnotR (R_in.hE e h v hve)
      have hc3 : y.1.2.E.count e ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp (Ribbon.isProper_iff.mp (augLeftSet_valid hL').1) e
      change 2 ≤ (y.1.1.E + R_in.E + y.1.2.E).count e at h2
      simp only [Multiset.count_add, hc1, hc2] at h2; omega
    · change e ∈ y.1.1.F_miss ∪ R_in.F_miss ∪ y.1.2.F_miss at hF
      rcases Finset.mem_union.mp hF with hF12 | hF3
      · rcases Finset.mem_union.mp hF12 with hF1 | hF2
        · exact hvnotL (y.1.1.hF e hF1 v hve)
        · exact hvnotR (R_in.hF e hF2 v hve)
      · exact hL'perm.2.2.2.1 e hF3 (Multiset.mem_toFinset.mp he)
    · change Q ∈ y.1.1.Q_quasi + R_in.Q_quasi + y.1.2.Q_quasi at hQ
      simp only [hL_Q, hL'_Q, zero_add, add_zero] at hQ
      exact hvnotR (R_in.hQ Q hQ e heQ v hve)
  -- Decompose `E_tot_lin` and `R_tot.edgeSupport \ E_tot_lin`:
  have hEtot_eq : E_tot_lin =
      y.1.1.toRibbon.edgeSupport ∪ E_lin_in ∪ y.1.2.toRibbon.edgeSupport := by
    ext e; simp only [E_lin_in, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro he
      have hmem := hsupp_union ▸ hEtot_sub he
      rcases Finset.mem_union.mp hmem with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ⟨he, h2⟩)
      · exact Or.inr h3
    · rintro ((h1 | ⟨h2, _⟩) | h3)
      · exact hL_in_Elin h1
      · exact h2
      · exact hL'_in_Elin h3
  have hScard : S.card = y.1.1.E.card + E_lin_in.card + y.1.2.E.card := by
    have h1 : E_tot_lin.card = S.card := Finset.card_map _
    have hd1 : Disjoint y.1.1.toRibbon.edgeSupport E_lin_in :=
      hdisj_LR.mono_right Finset.inter_subset_right
    have hd2 : Disjoint (y.1.1.toRibbon.edgeSupport ∪ E_lin_in) y.1.2.toRibbon.edgeSupport :=
      Finset.disjoint_union_left.mpr ⟨hdisj_LL', hdisj_RL'.mono_left Finset.inter_subset_right⟩
    have hcL : y.1.1.toRibbon.edgeSupport.card = y.1.1.E.card :=
      Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp (augLeftSet_valid hL).1)
    have hcL' : y.1.2.toRibbon.edgeSupport.card = y.1.2.E.card :=
      Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp (augLeftSet_valid hL').1)
    rw [← h1, hEtot_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hcL, hcL']
  have hsdiff_eq : R_tot.toRibbon.edgeSupport \ E_tot_lin =
      R_in.toRibbon.edgeSupport \ E_lin_in := by
    ext e; simp only [E_lin_in, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hmem, hnot⟩
      have hmem' := hsupp_union ▸ hmem
      rcases Finset.mem_union.mp hmem' with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (hnot (hL_in_Elin h1)).elim
        · exact ⟨h2, fun ⟨he, _⟩ ↦ hnot he⟩
      · exact (hnot (hL'_in_Elin h3)).elim
    · rintro ⟨h2, hnot⟩
      exact ⟨hsupp_union ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h2),
        fun he ↦ hnot ⟨he, h2⟩⟩
  have hsdiff_card : (τ_tot.edgeSupport \ S).card =
    (R_in.toRibbon.edgeSupport \ E_lin_in).card := by
    rw [← hsdiff_eq, hsdiff_tot]; exact (Finset.card_map _).symm
  -- Every dropped edge in `R_in.edgeSupport \ E_lin_in` touches two chain factors!
  have hdrop_in : ∀ e ∈ R_in.toRibbon.edgeSupport \ E_lin_in,
      TouchesTwoChainFactors y.2.1.1 y.2.2 e := by
    intro e he
    have he_in : e ∈ R_in.toRibbon.edgeSupport := (Finset.mem_sdiff.mp he).1
    have he_tot : e ∈ R_tot.toRibbon.edgeSupport \ E_tot_lin := hsdiff_eq.symm ▸ he
    have hbdF : edgesInside R_in.A ⊆ R_in.F_miss ∧ edgesInside R_in.B ⊆ R_in.F_miss := by
      dsimp only [R_in]; rw [hps]; exact augChainOfSk_bd_edges_in_F G₀ G'₀ rest₀ y.2.2
    have hcond : 2 ≤ R_in.E.count e ∨ e ∈ R_in.F_miss ∨ ∃ Q ∈ R_in.Q_quasi, e ∈ Q := by
      rcases hdrop_Rtot e he_tot with h2 | hF | ⟨Q, hQ, heQ⟩
      · have hc1 : y.1.1.E.count e = 0 := Multiset.count_eq_zero.mpr fun h ↦
          Finset.disjoint_left.mp hdisj_LR (Multiset.mem_toFinset.mpr h) he_in
        have hc3 : y.1.2.E.count e = 0 := Multiset.count_eq_zero.mpr fun h ↦
          Finset.disjoint_left.mp hdisj_RL' he_in (Multiset.mem_toFinset.mpr h)
        change 2 ≤ (y.1.1.E + R_in.E + y.1.2.E).count e at h2
        simp only [Multiset.count_add, hc1, hc3] at h2
        exact Or.inl (by omega)
      · change e ∈ y.1.1.F_miss ∪ R_in.F_miss ∪ y.1.2.F_miss at hF
        rcases Finset.mem_union.mp hF with hF12 | hF3
        · rcases Finset.mem_union.mp hF12 with hF1 | hF2
          · refine Or.inr (Or.inl (hbdF.1 (mem_edgesInside.mpr fun v hv ↦ ?_)))
            rw [← hpc1, ← hV_LR]
            exact Finset.mem_inter.mpr ⟨y.1.1.hF e hF1 v hv,
              R_in.hE e (Multiset.mem_toFinset.mp he_in) v hv⟩
          · exact Or.inr (Or.inl hF2)
        · refine Or.inr (Or.inl (hbdF.2 (mem_edgesInside.mpr fun v hv ↦ ?_)))
          rw [hpc2, ← hV_L']
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _
            (R_in.hE e (Multiset.mem_toFinset.mp he_in) v hv), y.1.2.hF e hF3 v hv⟩
      · change Q ∈ y.1.1.Q_quasi + R_in.Q_quasi + y.1.2.Q_quasi at hQ
        simp only [hL_Q, hL'_Q, zero_add, add_zero] at hQ
        exact Or.inr (Or.inr ⟨Q, hQ, heQ⟩)
    exact activeLin_drop_touchesTwo hval hU e he_in hcond
  -- Isolated vertices of `τ_tot.withSimpleEdges S` map injectively into
  -- `isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in`:
  have hiso_map : (τ_tot.withSimpleEdges S).isolatedVerts.map ψ ⊆
      isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
    have haux_iso : ∀ {α : AugShape} {S' : Finset (NonDiagEdge α.v)} {x : Fin α.v},
        x ∈ (α.withSimpleEdges S').isolatedVerts →
          x ∉ α.U ∧ x ∉ α.V ∧ ∀ e ∈ S', x ∉ e.1 := by
      intro α S' x hx
      have hx' := (@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp
        (AugShape.isolatedVerts_eq (α.withSimpleEdges S') ▸ hx)
      exact ⟨hx'.2.1, hx'.2.2.1, fun e he ↦ hx'.2.2.2 e (Finset.mem_val.mpr he)⟩
    have hi' : i ∉ τ_tot.U ∧ i ∉ τ_tot.V ∧ ∀ e ∈ S, i ∉ e.1 := haux_iso hi
    have hvV : ψ i ∈ R_tot.V := by
      have hmem : ψ i ∈ Finset.univ.map ψ := Finset.mem_map_of_mem ψ (Finset.mem_univ i)
      rwa [← hV_eq] at hmem
    have hvnotA : ψ i ∉ y.1.1.A := fun h ↦ by
      have h1 : ψ i ∈ τ_tot.U.map ψ := hA_eq ▸ h
      obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp h1
      exact hi'.1 (ψ.injective hEq ▸ hj)
    have hvnotL'A : ψ i ∉ y.1.2.A := fun h ↦ by
      have h1 : ψ i ∈ τ_tot.V.map ψ := hB_eq ▸ h
      obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp h1
      exact hi'.2.1 (ψ.injective hEq ▸ hj)
    have hno_Etot : ∀ e ∈ E_tot_lin, ψ i ∉ e.1 := fun e he hve ↦ by
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨j, hj, hEq⟩ := (mem_mapNonDiagEdge_iff ψ e₀ (ψ i)).mp hve
      exact hi'.2.2 e₀ he₀ (ψ.injective hEq ▸ hj)
    have hnotL : ψ i ∉ y.1.1.V := fun hvL ↦ by
      by_cases hvLB : ψ i ∈ y.1.1.B
      · obtain ⟨e, he, hve⟩ := left_B_sdiff_A_has_edge hL_left hvLB hvnotA
        exact hno_Etot e (hL_in_Elin (Multiset.mem_toFinset.mpr he)) hve
      · obtain ⟨a, haA, w, _⟩ := mem_reachableAvoiding.mp (hL_left.2.2.2 (ψ i) hvL hvLB)
        cases hrev : w.reverse with
        | nil => exact hvnotA haA
        | @cons _ u _ hadj _ =>
          exact hno_Etot _ (hL_in_Elin (Multiset.mem_toFinset.mpr
            (Ribbon.simpleGraph_adj.mp hadj).2)) (Sym2.mem_mk_left _ _)
    have hnotL' : ψ i ∉ y.1.2.V := fun hvL' ↦ by
      by_cases hvLB : ψ i ∈ y.1.2.B
      · obtain ⟨e, he, hve⟩ := left_B_sdiff_A_has_edge hL'_left hvLB hvnotL'A
        exact hno_Etot e (hL'_in_Elin (Multiset.mem_toFinset.mpr he)) hve
      · obtain ⟨a, haA, w, _⟩ := mem_reachableAvoiding.mp (hL'_left.2.2.2 (ψ i) hvL' hvLB)
        cases hrev : w.reverse with
        | nil => exact hvnotL'A haA
        | @cons _ u _ hadj _ =>
          exact hno_Etot _ (hL'_in_Elin (Multiset.mem_toFinset.mpr
            (Ribbon.simpleGraph_adj.mp hadj).2)) (Sym2.mem_mk_left _ _)
    have hvR : ψ i ∈ R_in.V := by
      change ψ i ∈ y.1.1.V ∪ R_in.V ∪ y.1.2.V at hvV
      rcases Finset.mem_union.mp hvV with h12 | h3
      · exact (Finset.mem_union.mp h12).resolve_left hnotL
      · exact (hnotL' h3).elim
    refine mem_isolatedVertsOfEdgeSet.mpr ⟨hvR, fun hA ↦ hnotL (y.1.1.hB (hpc1.symm ▸ hA)),
      fun hB ↦ hnotL' (y.1.2.hB (hpc2 ▸ hB)), fun u hu ↦ ?_⟩
    exact hno_Etot ⟨s(ψ i, u), Sym2.mk_isDiag_iff.not.mpr hu.1⟩
      (Finset.mem_inter.mp hu.2).1 (Sym2.mem_mk_left _ _)
  have hiso_le : (τ_tot.withSimpleEdges S).isolatedVerts.card ≤
      (isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in).card :=
    (Finset.card_map ψ).symm.trans_le (Finset.card_le_card hiso_map)
  -- Menger tradeoff `τ_tot.v + |I_tot| ≤ E_tot + 2 * d`:
  have htrade_in := aug_chain_tradeoff_lin_nat hval hU Finset.inter_subset_right hdrop_in
  have hmvs_le : mvsCard (graphOfEdgeSet E_lin_in) R_in.A R_in.B ≤ d := by
    have h1 : mvsCard (graphOfEdgeSet E_lin_in) R_in.A R_in.B ≤ R_in.A.card :=
      mvsCard_le_left _ _ _
    have h2 : y.1.1.B.card ≤ d := by
      rw [← hLeq]
      exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.1
    exact h1.trans (hpc1 ▸ h2)
  have hdelta := chain_delta_le_excess hval
  have hcard12 : (y.1.1.V ∪ R_in.V).card + y.1.1.B.card = y.1.1.V.card + R_in.V.card := by
    rw [← hV_LR]; exact Finset.card_union_add_card_inter y.1.1.V R_in.V
  have hcard123 : (y.1.1.V ∪ R_in.V ∪ y.1.2.V).card + y.1.2.B.card =
      (y.1.1.V ∪ R_in.V).card + y.1.2.V.card := by
    rw [← hV_L']; exact Finset.card_union_add_card_inter (y.1.1.V ∪ R_in.V) y.1.2.V
  have hv_sum : τ_tot.v + y.1.1.B.card + y.1.2.B.card =
      y.1.1.V.card + R_in.V.card + y.1.2.V.card := by
    rw [(ofRibbon_map_fields R_tot).1]
    change (y.1.1.V ∪ R_in.V ∪ y.1.2.V).card + _ + _ = _; omega
  have hLA : y.1.1.A.card ≤ d := by
    rw [← hLeq]
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.1
  have hL'A : y.1.2.A.card ≤ d := by
    rw [← hL'eq]
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL'₀).1).1).2.1
  have htrade_tot : ((τ_tot.v + (τ_tot.withSimpleEdges S).isolatedVerts.card : ℕ) : ℝ) ≤
      (AugShape.ofRibbon y.1.1).vertexExcess + chainVertexExcessSum y.2.1.1 y.2.1.2 +
        (AugShape.ofRibbon y.1.2).vertexExcess + 2 * (d : ℝ) := by
    rw [ofRibbon_vertexExcess y.1.1, ofRibbon_vertexExcess y.1.2]
    have h1 : (τ_tot.v : ℝ) + ((τ_tot.withSimpleEdges S).isolatedVerts.card : ℝ) ≤
        ((y.1.1.V.card : ℝ) - (y.1.1.B.card : ℝ)) + ((y.1.2.V.card : ℝ) - (y.1.2.B.card : ℝ)) +
          ((R_in.V.card : ℝ) + ((isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in).card : ℝ)) := by
      have hvR : (τ_tot.v : ℝ) + (y.1.1.B.card : ℝ) + (y.1.2.B.card : ℝ) =
          (y.1.1.V.card : ℝ) + (R_in.V.card : ℝ) + (y.1.2.V.card : ℝ) := by exact_mod_cast hv_sum
      have hiR : ((τ_tot.withSimpleEdges S).isolatedVerts.card : ℝ) ≤
          ((isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in).card : ℝ) := by exact_mod_cast hiso_le
      linarith
    have h2 : (R_in.V.card : ℝ) + ((isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in).card : ℝ) ≤
        chainVertexExcessSum y.2.1.1 y.2.1.2 + (d : ℝ) := by
      have htR : ((R_in.V.card + (isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in).card +
            chainPairBdSum y.2.1.1 + y.2.1.2.A.card : ℕ) : ℝ) ≤
          ((y.2.1.2.V.card + chainPairVertSum y.2.1.1 +
            mvsCard (graphOfEdgeSet E_lin_in) R_in.A R_in.B : ℕ) : ℝ) := by
        exact_mod_cast htrade_in
      have hmR : (mvsCard (graphOfEdgeSet E_lin_in) R_in.A R_in.B : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast hmvs_le
      push_cast at htR hdelta ⊢; linarith
    have hLA_R : (y.1.1.A.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hLA
    have hL'A_R : (y.1.2.A.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hL'A
    push_cast; linarith
  exact ⟨Finset.inter_subset_right, hScard, hsdiff_card, hdrop_in, hiso_le, htrade_tot⟩

end Papers.arxiv_2111_09250
