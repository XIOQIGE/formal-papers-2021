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

public import Papers.arxiv_2111_09250.DenseLogDChain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditioned Dense-Regime Vertex-Truncation Step Bound (`thm:informal-logd`)

Frobenius bounds for unconditioned left slices (`leftSlice n d D_V r`) and unconditioned
middle-intersection chain slices (`chainSlice n d D_V C j r_C r'_C`), together with the
simultaneous Markov high-probability operator-norm bound for
`∑ j ∈ Finset.range (2 * d + 1), (-1)^(j+1) • augTVert n d D_V C j k p ω`
in the dense/almost-dense regime (no sparsity conditioning or `p ≪ 1/D_V^2` required).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Unconditioned `r = 0` Left Slice & Left-Slice Frobenius Bound -/

private lemma dense_left_sub_B_eq_zero_iff {n d D_V : ℕ} {L₀ : Ribbon n}
    (hL₀ : L₀ ∈ validLeftMidSkeletons n d D_V) :
    L₀.V.card - L₀.B.card = 0 ↔ L₀.IsTrivial := by
  classical
  obtain ⟨hL₀v, hL₀sk⟩ := Finset.mem_filter.mp hL₀
  have hL₀L := (Finset.mem_filter.mp hL₀v).2
  constructor
  · intro h0
    have hVle : L₀.V.card ≤ L₀.B.card := by omega
    have hVB : L₀.V = L₀.B := (Finset.eq_of_subset_of_card_le L₀.hB hVle).symm
    have hBmvs : IsMinVertexSep L₀.simpleGraph L₀.A L₀.B L₀.B := (hL₀L.2.1 L₀.B L₀.hB).mpr rfl
    have hBA : L₀.B.card ≤ L₀.A.card := by
      rw [hBmvs.2]; exact mvsCard_le_left L₀.simpleGraph L₀.A L₀.B
    have hVA : L₀.V = L₀.A := (Finset.eq_of_subset_of_card_le L₀.hA (hVB.symm ▸ hBA)).symm
    have hE0 : L₀.E = 0 := Multiset.eq_zero_of_forall_notMem fun e he ↦ by
      have he_mid : e ∈ L₀.midEdges := hL₀sk.2 ▸ Multiset.mem_toFinset.mpr he
      exact (Finset.mem_filter.mp he_mid).2.1 fun x hx ↦ hVA ▸ L₀.hE e he x hx
    exact ⟨hVA, hVB, hE0⟩
  · rintro ⟨_, hVB, _⟩; rw [hVB, Nat.sub_self]

/-- The unconditioned `r = 0` left slice equals `indepProjMatrix n d ω` whenever `d ≤ D_V`. -/
theorem leftSlice_zero_eq_indepProj {n d D_V : ℕ} (hd : d ≤ D_V) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    leftSlice n d D_V 0 k p ω = indepProjMatrix n d ω := by
  classical
  simp only [leftSlice_eq]
  have hfilt : (validLeftMidSkeletons n d D_V).filter (fun L₀ ↦ L₀.V.card - L₀.B.card = 0) =
      (Finset.univ : Finset (SubsetsLe n d)).image fun S ↦ trivialRibbon S.1 := by
    ext L₀
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hL₀, h0⟩
      obtain ⟨hVA, hVB, hE0⟩ := (dense_left_sub_B_eq_zero_iff hL₀).mp h0
      have hBd : L₀.B.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.1
      exact ⟨⟨L₀.B, hBd⟩, Ribbon.ext hVB.symm hE0.symm (hVB.symm.trans hVA) rfl⟩
    · rintro ⟨S, rfl⟩
      exact ⟨trivialRibbon_mem_validLeftMidSkeletons hd S, Nat.sub_self _⟩
  have hinj : Set.InjOn (fun S : SubsetsLe n d ↦ trivialRibbon S.1)
      (Finset.univ : Finset (SubsetsLe n d)) := fun S₁ _ S₂ _ h ↦ Subtype.ext (congrArg Ribbon.A h)
  rw [hfilt, Finset.sum_image hinj]
  have hwt1 : ∀ S : SubsetsLe n d,
      AugRibbon.mFactor p (trivialRibbon S.1) * ribbonCoeff k p (trivialRibbon S.1) = 1 :=
    fun S ↦ by
      simp only [AugRibbon.mFactor_eq, ribbonCoeff_eq]
      simp only [trivialRibbon_V, trivialRibbon_E, trivialRibbon_A, trivialRibbon_B,
        Finset.inter_self, Finset.union_self, Finset.sdiff_self,
        Finset.card_empty, zero_mul, Nat.cast_zero, add_zero, Multiset.card_zero, pow_zero,
        mul_one]
      have h1 : (S.1.card.choose 2 : ℝ) / 2 + (S.1.card.choose 2 : ℝ) / 2 -
          (S.1.card.choose 2 : ℝ) = 0 := by ring
      have h2 : (S.1.card : ℝ) - ((S.1.card + S.1.card : ℕ) : ℝ) / 2 = 0 := by push_cast; ring
      rw [h1, h2, Real.rpow_zero, Real.rpow_zero, mul_one]
  simp_rw [hwt1, one_smul]
  ext I K
  simp only [Matrix.sum_apply, AugRibbon.subMatrix_apply,
    indepProjMatrix_eq_diagonal,
    Matrix.diagonal_apply, augLeftOfMid_A, augLeftOfMid_B, augLeftOfMid_E,
      augLeftOfMid_F_miss, augLeftOfMid_Q_quasi, trivialRibbon_E,
      trivialRibbon_A, trivialRibbon_B, pBiasedCharMultiset_zero,
    Multiset.map_zero, Multiset.prod_zero, one_mul, mul_one]
  by_cases hIK : I = K
  · subst hIK; rw [ite_eq_left rfl, Finset.sum_eq_single I]
    · rw [ite_eq_left ⟨rfl, rfl⟩]; congr 1; ext e
      simp [Ribbon.bdEdges_eq, Ribbon.abEdges_eq, mem_edgesInside, crossEdges_eq]
    · intro S _ hSI
      rw [ite_eq_right (fun h : I.1 = S.1 ∧ I.1 = S.1 ↦ hSI (Subtype.ext h.1.symm))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hIK]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [ite_eq_right (fun h : I.1 = S.1 ∧ K.1 = S.1 ↦ hIK (Subtype.ext (h.1.trans h.2.symm)))]

/-- Unconditioned dense-regime Frobenius bound for `leftSlice n d D_V r` (`1 ≤ r`). -/
theorem dense_leftSlice_frob_bound {n d D_V r : ℕ} {k p M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hr : 1 ≤ r)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hBv_ge1 : 1 ≤ B_v)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hdecay : B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace (leftSlice n d D_V r k p ω * (leftSlice n d D_V r k p ω)ᵀ)) ≤
      B_v ^ (-(r : ℝ)) *
        (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ d := by
  classical
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBv_pos : 0 < B_v := by linarith
  let 𝒮_r : Finset (AugRibbon n) := (augLeftSet n d D_V).filter fun U ↦ U.V.card - U.B.card = r
  have hL_eq : ∀ ω : NonDiagEdge n → Bool,
      leftSlice n d D_V r k p ω = ∑ R ∈ 𝒮_r, stdWeight k p R • R.subMatrix d p ω := fun ω ↦ by
    simp only [leftSlice_eq]
    have hset : 𝒮_r = ((validLeftMidSkeletons n d D_V).filter
        (fun L₀ ↦ L₀.V.card - L₀.B.card = r)).image augLeftOfMid := by
      ext R; simp only [𝒮_r, augLeftSet_eq, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨L₀, hL₀, rfl⟩, hrEq⟩; exact ⟨L₀, ⟨hL₀, hrEq⟩, rfl⟩
      · rintro ⟨L₀, ⟨hL₀, hrEq⟩, rfl⟩; exact ⟨⟨L₀, hL₀, rfl⟩, hrEq⟩
    have hinj : Set.InjOn augLeftOfMid (((validLeftMidSkeletons n d D_V).filter
        fun L₀ ↦ L₀.V.card - L₀.B.card = r) : Set (Ribbon n)) := fun L₁ _ L₂ _ h ↦
      Ribbon.ext (congrArg AugRibbon.V h) (congrArg AugRibbon.E h)
        (congrArg AugRibbon.A h) (congrArg AugRibbon.B h)
    rw [hset, Finset.sum_image hinj]; rfl
  have h𝒮_inv : ∀ (σ : Equiv.Perm (Fin n)) (R : AugRibbon n), R.mapPerm σ ∈ 𝒮_r ↔ R ∈ 𝒮_r := by
    intro σ R
    have hcard : (R.mapPerm σ).V.card - (R.mapPerm σ).B.card = R.V.card - R.B.card := by
      simp
    simp only [𝒮_r, Finset.mem_filter, mem_augLeftSet_mapPerm σ, hcard]
  let orbits := 𝒮_r.image fun R ↦ (AugShape.ofRibbon R).ribbons n
  have horb_ne : ∀ O : {x // x ∈ orbits}, O.1.Nonempty := fun O ↦ by
    obtain ⟨R, _, hEq⟩ := Finset.mem_image.mp O.2
    exact ⟨R, hEq ▸ AugShape.mem_ofRibbon_ribbons R⟩
  let rep : {x // x ∈ orbits} → AugRibbon n := fun O ↦ AugShape.orbitRep O.1 (horb_ne O)
  let shp : {x // x ∈ orbits} → AugShape := fun O ↦ AugShape.ofRibbon (rep O)
  let wt : {x // x ∈ orbits} → ℝ := fun O ↦
    stdWeight k p (rep O) / (Fintype.card (shp O).autGroup : ℝ)
  have hrep_mem : ∀ O : {x // x ∈ orbits}, rep O ∈ 𝒮_r := fun O ↦ by
    obtain ⟨R₁, hR₁, hEq⟩ := Finset.mem_image.mp O.2
    have hmem : rep O ∈ (AugShape.ofRibbon R₁).ribbons n := hEq ▸ AugShape.orbitRep_mem (horb_ne O)
    rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁),
      AugShape.ofRibbon_embed R₁] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact hσ ▸ (h𝒮_inv σ R₁).mpr hR₁
  have horb_eq : ∀ O : {x // x ∈ orbits}, (shp O).ribbons n = O.1 := fun O ↦ by
    obtain ⟨R₁, _, hEq⟩ := Finset.mem_image.mp O.2
    have hmem : rep O ∈ (AugShape.ofRibbon R₁).ribbons n := hEq ▸ AugShape.orbitRep_mem (horb_ne O)
    rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁),
      AugShape.ofRibbon_embed R₁] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ (rep O)).mpr ⟨σ, hσ⟩).symm.trans hEq
  have hshp_noniso : ∀ O₁ O₂ : {x // x ∈ orbits}, (shp O₁).IsIso (shp O₂) → O₁ = O₂ := by
    intro O₁ O₂ hiso; by_contra hne
    have hneVal : (shp O₁).ribbons n ≠ (shp O₂).ribbons n := by
      rw [horb_eq O₁, horb_eq O₂]; exact fun h ↦ hne (Subtype.ext h)
    exact ofRibbon_noniso_of_orbit_ne hneVal hiso
  have hshp_inj : Function.Injective shp := fun O₁ O₂ hEq ↦
    hshp_noniso O₁ O₂ (hEq ▸ ⟨AugShape.Iso.refl _⟩)
  have hcollapse : ∀ ω : NonDiagEdge n → Bool,
      leftSlice n d D_V r k p ω = ∑ O ∈ orbits.attach, wt O • (shp O).subGraphMatrix n d p ω :=
    fun ω ↦ by
      rw [hL_eq ω]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := 𝒮_r) (t := orbits)
        (g := fun R ↦ (AugShape.ofRibbon R).ribbons n) (fun R hR ↦ Finset.mem_image_of_mem _ hR)
        (fun R ↦ stdWeight k p R • R.subMatrix d p ω)
      rw [← hfib, ← Finset.sum_attach orbits]
      refine Finset.sum_congr rfl fun O _ ↦ ?_
      have hfilt : 𝒮_r.filter (fun R ↦ (AugShape.ofRibbon R).ribbons n = O.1) = O.1 := by
        ext R; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, hEq⟩; exact hEq ▸ AugShape.mem_ofRibbon_ribbons R
        · intro hR
          rw [← horb_eq O, AugShape.ribbons_eq_perm_orbit (shp O) (AugShape.canonEmbed (rep O)),
            AugShape.ofRibbon_embed] at hR
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
          exact ⟨(h𝒮_inv σ (rep O)).mpr (hrep_mem O),
            ((AugShape.ofRibbon_ribbons_eq_iff (rep O) _).mpr ⟨σ, rfl⟩).symm.trans (horb_eq O)⟩
      rw [hfilt]
      have hwt_const : ∀ R ∈ O.1, stdWeight k p R = stdWeight k p (rep O) := fun R hR ↦ by
        rw [← horb_eq O, AugShape.ribbons_eq_perm_orbit (shp O) (AugShape.canonEmbed (rep O)),
          AugShape.ofRibbon_embed] at hR
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
        exact stdWeight_mapPerm σ k p (rep O)
      have hsum : ∑ R ∈ O.1, stdWeight k p R • R.subMatrix d p ω =
          stdWeight k p (rep O) • ∑ R ∈ (shp O).ribbons n, R.subMatrix d p ω := by
        rw [horb_eq O, Finset.smul_sum]
        exact Finset.sum_congr rfl fun R hR ↦ by rw [hwt_const R hR]
      rw [hsum, (shp O).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul]
      have haut : (0 : ℝ) < (Fintype.card (shp O).autGroup : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
      dsimp only [wt]; congr 1; exact (div_mul_cancel₀ _ haut.ne').symm
  have hshp_props : ∀ O : {x // x ∈ orbits},
      (shp O).IsPermissibleShape d ∧ (shp O).v ≤ D_V ∧ 1 ≤ (shp O).nonABVerts.card := fun O ↦ by
    obtain ⟨hRm, hrEq⟩ := Finset.mem_filter.mp (hrep_mem O)
    obtain ⟨L₀, hL₀, hEq⟩ := Finset.mem_image.mp hRm
    have hVle : (rep O).V.card ≤ D_V := by
      have : (rep O).V = L₀.V := by rw [← hEq]; rfl
      rw [this]
      exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.2
    refine ⟨by dsimp only [shp]; rw [← hEq]; exact ofRibbon_isPermissibleShape_of_left hL₀,
      (ofRibbon_map_fields (rep O)).1.symm ▸ hVle, ?_⟩
    rw [ofRibbon_nonABVerts_card]
    have hne : ((rep O).V \ (rep O).B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h0
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0); omega
    obtain ⟨x, hx⟩ := hne
    exact Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hx).1, fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).2⟩⟩
  have hsum_inv : ∑ O ∈ orbits.attach, (cDense D_V (shp O))⁻¹ ≤ 1 := by
    calc ∑ O ∈ orbits.attach, (cDense D_V (shp O))⁻¹
        = ∑ α ∈ orbits.attach.image shp, (cDense D_V α)⁻¹ :=
          (Finset.sum_image (f := fun α ↦ (cDense D_V α)⁻¹) fun a _ b _ h ↦ hshp_inj h).symm
      _ ≤ 1 / 2 := sum_inv_cDense_le_half (d := d) (D_V := D_V) (orbits.attach.image shp)
          (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact (hshp_props O).1)
          (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact (hshp_props O).2.1)
          (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact (hshp_props O).2.2)
          (fun α hα β hβ hiso ↦ by
            obtain ⟨O₁, _, rfl⟩ := Finset.mem_image.mp hα
            obtain ⟨O₂, _, rfl⟩ := Finset.mem_image.mp hβ
            exact congrArg shp (hshp_noniso O₁ O₂ hiso))
      _ ≤ 1 := by norm_num
  -- Apply `frobenius_trick_second_part` + single-orbit bound:
  have hsingle : ∀ O ∈ orbits.attach,
      |wt O| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((shp O).subGraphMatrix n d p ω * ((shp O).subGraphMatrix n d p ω)ᵀ)) ≤
      (cDense D_V (shp O))⁻¹ * (B_v ^ (-(r : ℝ)) *
        (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ d) := fun O _ ↦ by
    set R := rep O
    set α := shp O
    obtain ⟨hRm, hrEq⟩ := Finset.mem_filter.mp (hrep_mem O)
    obtain ⟨L₀, hL₀, hEq⟩ := Finset.mem_image.mp hRm
    have hRperm : R.IsPermissible := by
      change (rep O).IsPermissible; rw [← hEq]
      exact augLeftOfMid_isPermissible (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
        (Finset.mem_filter.mp hL₀).2
    obtain ⟨hα_perm, hα_v_le, _⟩ := hshp_props O
    change α.IsPermissibleShape d at hα_perm
    change α.v ≤ D_V at hα_v_le
    have hα_disj := ofRibbon_disj_F_Q hRperm
    have hα_iso : α.isolatedVerts = ∅ := ofRibbon_isolatedVerts_empty hRperm
    set E := α.vertexExcess
    have hE_nn : 0 ≤ E :=
      le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) α.vertexExcess_ge.2
    have hv_le : (α.v : ℝ) ≤ E + (d : ℝ) := by
      unfold E; simp only [AugShape.vertexExcess_eq]
      have : ((α.U.card + α.V.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
        have h1 := hα_perm.2.1; have h2 := hα_perm.2.2.1
        exact_mod_cast (show α.U.card + α.V.card ≤ 2 * d by omega)
      linarith
    have hE_lb : (r : ℝ) - (d : ℝ) ≤ E := by
      have hrv : α.v - α.V.card = r := by
        change (AugShape.ofRibbon R).v - (AugShape.ofRibbon R).V.card = r
        rw [ofRibbon_V_card R, (ofRibbon_map_fields R).1]; exact hrEq
      have hBV : α.V.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ α.V
      have hU_le : (α.U.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hα_perm.2.1
      have hV_le : (α.V.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hα_perm.2.2.1
      have hrR : (r : ℝ) = (α.v : ℝ) - (α.V.card : ℝ) := by rw [← hrv, Nat.cast_sub hBV]
      unfold E; simp only [AugShape.vertexExcess_eq]; push_cast; linarith
    have hedge_lb : α.v + 0 ≤ α.E.card + 6 * d := by
      have h1 : R.V.card ≤ R.E.card + 2 * d := augLeftSet_V_le_E_add_2d hRm
      change (AugShape.ofRibbon R).v + 0 ≤ (AugShape.ofRibbon R).E.card + 6 * d
      rw [ofRibbon_E_card R, (ofRibbon_map_fields R).1]; omega
    have hfrob := proper_composite_frob_sqrt_le (n := n) (d := d) (D_V := D_V) (E_sum := E)
      hn hDV hp0 hp12 hE_nn hα_perm.1 hα_disj.1 hα_disj.2 hα_iso (by omega) hα_perm.2.1 hv_le
    have hpn := init_pn_bound (n := n) (d := d) (e_tot := α.E.card) (v_card := α.v) (r_tot := 0)
      (E_sum := E) hn hp0 hp12 hnp_ge1 (Nat.zero_le _) hedge_lb hv_le
    rw [pow_zero, mul_one] at hpn
    have hstd_le : |wt O| ≤
        M_m ^ (2 * E) * (k / (n : ℝ)) ^ E * (Real.sqrt (p / (1 - p))) ^ α.E.card := by
      have hstd_nn : 0 ≤ stdWeight k p R := stdWeight_nonneg hp0 hp1 hk R
      have haut_ge1 : (1 : ℝ) ≤ (Fintype.card α.autGroup : ℝ) :=
        Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
      have h1 : |wt O| ≤ stdWeight k p R := by
        dsimp only [wt]; rw [abs_div, abs_of_nonneg hstd_nn, abs_of_nonneg (by linarith)]
        exact div_le_self hstd_nn haut_ge1
      have hm_le : AugRibbon.mFactor p R.toRibbon ≤ M_m ^ (2 * E) := by
        have hm1 := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1 R.toRibbon
          (by change R.A.card ≤ d; rw [← ofRibbon_U_card R]; exact hα_perm.2.1)
          (by change R.B.card ≤ d; rw [← ofRibbon_V_card R]; exact hα_perm.2.2.1)
        have hnab : ((R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card : ℝ) ≤ 2 * E := by
          have h2 : (R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card = α.nonABVerts.card := by
            rw [ofRibbon_nonABVerts_card]; rfl
          rw [h2]; linarith only [α.vertexExcess_ge.2]
        exact hm1.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
          (Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab))
      have hrc : ribbonCoeff k p R.toRibbon =
          (k / (n : ℝ)) ^ E * (Real.sqrt (p / (1 - p))) ^ α.E.card := by
        change (k / (n : ℝ)) ^ ((R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2) *
            (Real.sqrt (p / (1 - p))) ^ R.E.card =
          (k / (n : ℝ)) ^ (AugShape.ofRibbon R).vertexExcess *
            (Real.sqrt (p / (1 - p))) ^ (AugShape.ofRibbon R).E.card
        rw [ofRibbon_vertexExcess R, ofRibbon_E_card R]
      calc |wt O| ≤ stdWeight k p R := h1
        _ = AugRibbon.mFactor p R.toRibbon * ((k / (n : ℝ)) ^ E *
              (Real.sqrt (p / (1 - p))) ^ α.E.card) := by simp only [stdWeight_eq]; rw [hrc]
        _ ≤ M_m ^ (2 * E) * ((k / (n : ℝ)) ^ E * (Real.sqrt (p / (1 - p))) ^ α.E.card) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = _ := by ring
    have hc_pos : 0 < cDense D_V α := cDense_pos D_V α
    have hc_le := cDense_le_rpow D_V α
    have hM2 : M_m ^ (2 * E) = (M_m ^ 2) ^ E := by
      rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
    have hdecE : B_v ^ E * ((M_m ^ 2) ^ E * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E * (3 * (D_V : ℝ)) ^ E *
        ((k / (n : ℝ)) ^ E * (Real.sqrt (2 * (n : ℝ) * p)) ^ E)) ≤ 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_one (by positivity) ?_ hE_nn
      calc B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
              (k / (n : ℝ) * Real.sqrt (2 * (n : ℝ) * p)))
          = B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by ring
        _ ≤ 1 := hdecay
    have hBv_split : B_v ^ (-E) ≤ B_v ^ (-(r : ℝ)) * B_v ^ d := by
      rw [← Real.rpow_natCast B_v d, ← Real.rpow_add hBv_pos]
      exact Real.rpow_le_rpow_of_exponent_le hBv_ge1 (by linarith only [hE_lb])
    have hpref : 2 * ((D_V + 1 : ℕ) : ℝ) * Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d *
          (2 * (n : ℝ)) ^ (4 * d) * B_v ^ d ≤
        (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ d := by
      have hfac_le : Real.sqrt (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by
        have h1 : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
        have hge1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
        exact (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩).trans h1
      have h2D1 : 2 * ((D_V + 1 : ℕ) : ℝ) ≤ (2 * ((D_V + 1 : ℕ) : ℝ)) ^ d :=
        le_self_pow₀ (by have : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
                         linarith) (by omega)
      have h3D : (3 * (D_V : ℝ)) ^ d ≤ (3 * ((D_V + 1 : ℕ) : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d
      have h2n4 : (2 * (n : ℝ)) ^ (4 * d) = (16 * (n : ℝ) ^ 4) ^ d := by
        rw [pow_mul, mul_pow]; norm_num
      have h96 : (96 : ℝ) ≤ 2 ^ 10 := by norm_num
      calc 2 * ((D_V + 1 : ℕ) : ℝ) * Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d *
              (2 * (n : ℝ)) ^ (4 * d) * B_v ^ d
          ≤ (2 * ((D_V + 1 : ℕ) : ℝ)) ^ d * (d : ℝ) ^ d * (3 * ((D_V + 1 : ℕ) : ℝ)) ^ d *
              (16 * (n : ℝ) ^ 4) ^ d * B_v ^ d := by
            rw [h2n4]
            have ha := mul_le_mul h2D1 hfac_le (Real.sqrt_nonneg _) (by positivity)
            have hb := mul_le_mul ha h3D (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
        _ = (96 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ d := by
            rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
        _ ≤ (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ d := by
            refine pow_le_pow_left₀ (by positivity) ?_ d
            have hnn : 0 ≤ B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4 := by positivity
            calc 96 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4
                = 96 * (B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) := by ring
              _ ≤ 2 ^ 10 * (B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_right h96 hnn
              _ = _ := by ring
    have hBvE_pos : 0 < B_v ^ E := Real.rpow_pos_of_pos hBv_pos E
    have hmain : B_v ^ E * cDense D_V α * (|wt O| * Real.sqrt (Cslib.BitString.bernoulliAverage p
          fun ω ↦ Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) ≤
        2 * ((D_V + 1 : ℕ) : ℝ) * Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d *
          (2 * (n : ℝ)) ^ (4 * d) := by
      have ha := mul_le_mul hstd_le hfrob (Real.sqrt_nonneg _) (by positivity)
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left hc_le hBvE_pos.le) ha
        (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      have hre1 : B_v ^ E * (2 * ((D_V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E) *
            ((M_m ^ (2 * E) * (k / (n : ℝ)) ^ E * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
              (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E * (3 * (D_V : ℝ)) ^ d) *
                (Real.sqrt (n : ℝ)) ^ α.v)) =
          (2 * ((D_V + 1 : ℕ) : ℝ) * Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d) *
            (B_v ^ E * ((M_m ^ 2) ^ E * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E * (3 * (D_V : ℝ)) ^ E *
              (k / (n : ℝ)) ^ E)) *
            ((Real.sqrt (p / (1 - p))) ^ α.E.card * (Real.sqrt (n : ℝ)) ^ α.v) := by
        rw [hM2]; ring
      have hc := hb.trans (hre1.le.trans (mul_le_mul_of_nonneg_left hpn (by positivity)))
      have hre2 : (2 * ((D_V + 1 : ℕ) : ℝ) * Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d) *
            (B_v ^ E * ((M_m ^ 2) ^ E * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E * (3 * (D_V : ℝ)) ^ E *
              (k / (n : ℝ)) ^ E)) *
            ((Real.sqrt (2 * (n : ℝ) * p)) ^ E * (2 * (n : ℝ)) ^ (4 * d)) =
          (2 * ((D_V + 1 : ℕ) : ℝ) * Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d *
            (2 * (n : ℝ)) ^ (4 * d)) *
            (B_v ^ E * ((M_m ^ 2) ^ E * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E * (3 * (D_V : ℝ)) ^ E *
              ((k / (n : ℝ)) ^ E * (Real.sqrt (2 * (n : ℝ) * p)) ^ E))) := by ring
      exact hc.trans (hre2.le.trans
        ((mul_le_mul_of_nonneg_left hdecE (by positivity)).trans_eq (mul_one _)))
    calc |wt O| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))
        = (cDense D_V α)⁻¹ * B_v ^ (-E) * (B_v ^ E * cDense D_V α *
            (|wt O| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
              Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)))) := by
          rw [Real.rpow_neg hBv_pos.le]; field_simp [hc_pos.ne', hBvE_pos.ne']
      _ ≤ (cDense D_V α)⁻¹ * (B_v ^ (-(r : ℝ)) * B_v ^ d) *
            (2 * ((D_V + 1 : ℕ) : ℝ) * Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d *
              (2 * (n : ℝ)) ^ (4 * d)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBv_split (inv_nonneg.mpr hc_pos.le))
            hmain (by positivity) (by positivity)
      _ = (cDense D_V α)⁻¹ * (B_v ^ (-(r : ℝ)) *
            (2 * ((D_V + 1 : ℕ) : ℝ) * Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d *
              (2 * (n : ℝ)) ^ (4 * d) * B_v ^ d)) := by ring
      _ ≤ (cDense D_V α)⁻¹ * (B_v ^ (-(r : ℝ)) *
            (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpref (by positivity))
            (inv_nonneg.mpr hc_pos.le)
  have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    orbits.attach (fun O ω ↦ wt O • (shp O).subGraphMatrix n d p ω)
  have htr_eq : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (leftSlice n d D_V r k p ω * (leftSlice n d D_V r k p ω)ᵀ)) =
      ∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
        Matrix.trace ((∑ O ∈ orbits.attach, wt O • (shp O).subGraphMatrix n d p ω) *
          (∑ O ∈ orbits.attach, wt O • (shp O).subGraphMatrix n d p ω)ᵀ) := by
    unfold Cslib.BitString.bernoulliAverage
    refine Finset.sum_congr rfl fun ω _ ↦ by dsimp only; rw [hcollapse ω]
  rw [htr_eq]
  refine (Real.sqrt_le_sqrt hfrob2).trans ?_
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
  calc ∑ O ∈ orbits.attach, Real.sqrt (∑ ω : NonDiagEdge n → Bool,
          Cslib.BitString.bernoulliWeight p ω *
            Matrix.trace ((wt O • (shp O).subGraphMatrix n d p ω) *
              (wt O • (shp O).subGraphMatrix n d p ω)ᵀ))
      = ∑ O ∈ orbits.attach, |wt O| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace ((shp O).subGraphMatrix n d p ω * ((shp O).subGraphMatrix n d p ω)ᵀ)) := by
        refine Finset.sum_congr rfl fun O _ ↦ ?_
        have havg : ∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
              Matrix.trace ((wt O • (shp O).subGraphMatrix n d p ω) *
                (wt O • (shp O).subGraphMatrix n d p ω)ᵀ) =
            (wt O) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
              Matrix.trace ((shp O).subGraphMatrix n d p ω *
                ((shp O).subGraphMatrix n d p ω)ᵀ)) := by
          unfold Cslib.BitString.bernoulliAverage
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.trace_smul, smul_eq_mul, sq]; ring
        rw [havg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    _ ≤ ∑ O ∈ orbits.attach, (cDense D_V (shp O))⁻¹ * (B_v ^ (-(r : ℝ)) *
          (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ d) :=
        Finset.sum_le_sum hsingle
    _ = (∑ O ∈ orbits.attach, (cDense D_V (shp O))⁻¹) * (B_v ^ (-(r : ℝ)) *
          (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ d) :=
        (Finset.sum_mul ..).symm
    _ ≤ 1 * (B_v ^ (-(r : ℝ)) *
          (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ d) :=
        mul_le_mul_of_nonneg_right hsum_inv (by positivity)
    _ = _ := one_mul _

/-! ### Unconditioned Chain-Slice Frobenius Bound -/

private lemma dense_zpow_eq_sqrt_sq {x : ℝ} (hx : 0 ≤ x) (z : ℤ) :
    x ^ z = ((Real.sqrt x) ^ z) ^ 2 := by
  rw [← zpow_natCast _ 2, ← _root_.zpow_mul, mul_comm z ((2 : ℕ) : ℤ), _root_.zpow_mul,
    zpow_natCast, Real.sq_sqrt hx]

private lemma dense_any_pn_bound {n d e_tot s_card drop_card vI : ℕ} {p E_sum : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hedge_lb : vI ≤ s_card + 2 * drop_card + d)
    (hvI_le : (vI : ℝ) ≤ E_sum + (d : ℝ)) :
    (Real.sqrt (p / (1 - p))) ^ e_tot *
        ((Real.sqrt ((1 - p) / p)) ^ ((e_tot : ℤ) - (s_card : ℤ) - 2 * (drop_card : ℤ)) *
          (Real.sqrt (n : ℝ)) ^ vI) ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ))) ^ d := by
  have h1p : 0 < 1 - p := by linarith
  have hsqrt_pos : 0 < Real.sqrt (p / (1 - p)) := Real.sqrt_pos.mpr (div_pos hp0 h1p)
  have hsqrt_inv : Real.sqrt ((1 - p) / p) = (Real.sqrt (p / (1 - p)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have hsqrt_le_1 : Real.sqrt (p / (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one h1p]; linarith
  have hsqrt_le_2p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2np_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p) := Real.one_le_sqrt.mpr (by linarith)
  have h1 : (Real.sqrt (p / (1 - p))) ^ e_tot *
        ((Real.sqrt ((1 - p) / p)) ^ ((e_tot : ℤ) - (s_card : ℤ) - 2 * (drop_card : ℤ))) =
      (Real.sqrt (p / (1 - p))) ^ (s_card + 2 * drop_card) := by
    rw [hsqrt_inv, _root_.inv_zpow', ← zpow_natCast, ← zpow_add₀ hsqrt_pos.ne',
      show ((e_tot : ℤ) + -((e_tot : ℤ) - (s_card : ℤ) - 2 * (drop_card : ℤ))) =
        ((s_card + 2 * drop_card : ℕ) : ℤ) by omega, zpow_natCast]
  have h2 : (Real.sqrt (p / (1 - p))) ^ (s_card + 2 * drop_card) ≤
      (Real.sqrt (2 * p)) ^ vI * (Real.sqrt ((1 - p) / p)) ^ d := by
    have hle' : (Real.sqrt (p / (1 - p))) ^ (s_card + 2 * drop_card + d) ≤
        (Real.sqrt (2 * p)) ^ vI :=
      (pow_le_pow_of_le_one hsqrt_pos.le hsqrt_le_1 hedge_lb).trans
        (pow_le_pow_left₀ hsqrt_pos.le hsqrt_le_2p _)
    rw [hsqrt_inv, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hsqrt_pos d), ← pow_add]
    exact hle'
  have h3 : (Real.sqrt (2 * p)) ^ vI * (Real.sqrt (n : ℝ)) ^ vI ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ d := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [← mul_pow, ← Real.sqrt_mul (by positivity),
      show 2 * p * (n : ℝ) = 2 * (n : ℝ) * p by ring,
      ← Real.rpow_natCast, ← Real.rpow_natCast _ d, ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le h2np_ge1 hvI_le
  have h4 : (Real.sqrt (2 * (n : ℝ) * p)) ^ d * (Real.sqrt ((1 - p) / p)) ^ d ≤
      (Real.sqrt (2 * (n : ℝ))) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hEq : 2 * (n : ℝ) * p * ((1 - p) / p) = 2 * (n : ℝ) * (1 - p) := by
      field_simp [hp0.ne']
    rw [hEq]; nlinarith
  calc (Real.sqrt (p / (1 - p))) ^ e_tot *
        ((Real.sqrt ((1 - p) / p)) ^ ((e_tot : ℤ) - (s_card : ℤ) - 2 * (drop_card : ℤ)) *
          (Real.sqrt (n : ℝ)) ^ vI)
      = ((Real.sqrt (p / (1 - p))) ^ e_tot *
          (Real.sqrt ((1 - p) / p)) ^ ((e_tot : ℤ) - (s_card : ℤ) - 2 * (drop_card : ℤ))) *
          (Real.sqrt (n : ℝ)) ^ vI := by ring
    _ = (Real.sqrt (p / (1 - p))) ^ (s_card + 2 * drop_card) * (Real.sqrt (n : ℝ)) ^ vI := by
        rw [h1]
    _ ≤ ((Real.sqrt (2 * p)) ^ vI * (Real.sqrt ((1 - p) / p)) ^ d) * (Real.sqrt (n : ℝ)) ^ vI :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ((Real.sqrt (2 * p)) ^ vI * (Real.sqrt (n : ℝ)) ^ vI) * (Real.sqrt ((1 - p) / p)) ^ d := by
        ring
    _ ≤ ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ d) *
          (Real.sqrt ((1 - p) / p)) ^ d :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum *
          ((Real.sqrt (2 * (n : ℝ) * p)) ^ d * (Real.sqrt ((1 - p) / p)) ^ d) := by ring
    _ ≤ (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ))) ^ d :=
        mul_le_mul_of_nonneg_left h4 (by positivity)

private lemma dense_chain_frob_algebra {d D_V j k_i : ℕ} {M_m B_v K_dec E_sum w_τ : ℝ}
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hj : 1 ≤ j) (hMm : 1 ≤ M_m) (hBv : 1 ≤ B_v) (hK_nn : 0 ≤ K_dec)
    (hEw : E_sum = w_τ + (k_i : ℝ)) (hw_nn : 0 ≤ w_τ) (hE_half : (j : ℝ) / 2 ≤ E_sum)
    (hdecay : B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 *
        M_m ^ 2 * (3 * (D_V : ℝ)) * K_dec) ≤ 1) :
    let P_c : ℝ := (2 : ℝ) ^ (2 * D_V + 6)
    B_v ^ E_sum *
      (((4 * ((D_V + 1 : ℕ) : ℝ)) ^ (2 * j + 1) * P_c ^ E_sum) *
        (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i) *
      (M_m ^ (2 * E_sum)) *
      (P_c ^ E_sum * ((d : ℝ) ^ (2 * E_sum)) * (((3 * D_V : ℕ) : ℝ)) ^ w_τ * K_dec ^ E_sum) ≤
      1 := by
  intro P_c
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD1_ge1 : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
  have hE_ge_half : (1 / 2 : ℝ) ≤ E_sum := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith only [hE_half, this]
  have hE_nn : 0 ≤ E_sum := by linarith only [hE_ge_half]
  have h2j1_le : ((2 * j + 1 : ℕ) : ℝ) ≤ 6 * E_sum := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast; linarith only [hE_half, this]
  have hki_le : (k_i : ℝ) ≤ E_sum := by linarith only [hEw, hw_nn]
  have hD1_pow : (4 * ((D_V + 1 : ℕ) : ℝ)) ^ (2 * j + 1) ≤
      ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 6) ^ E_sum := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (4 * ((D_V + 1 : ℕ) : ℝ)) 6,
      ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hD1_ge1])
      (by push_cast at h2j1_le ⊢; linarith only [h2j1_le])
  have h2k_pow : (2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum ≤ (8 * (d : ℝ)) ^ E_sum := by
    have h1 : (2 : ℝ) ^ k_i ≤ (2 : ℝ) ^ E_sum := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hki_le
    calc (2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum
        ≤ (2 : ℝ) ^ E_sum * (4 * (d : ℝ)) ^ E_sum :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (8 * (d : ℝ)) ^ E_sum := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have h2_pow : (2 : ℝ) ≤ (4 : ℝ) ^ E_sum := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (4 : ℝ) ^ E_sum := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_ge_half
  have h3DV_comb : (((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ =
      (3 * (D_V : ℝ)) ^ E_sum := by
    have h3pos : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_add h3pos, hEw, add_comm]; push_cast; rfl
  have hconst_le : (4 : ℝ) * ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 6) * (8 * (d : ℝ)) *
        P_c * P_c * (d : ℝ) ^ 2 ≤
      (2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 := by
    dsimp only [P_c]
    have hpow2 : (2 : ℝ) ^ (2 * D_V + 6) * (2 : ℝ) ^ (2 * D_V + 6) = (2 : ℝ) ^ (4 * D_V + 12) := by
      rw [← pow_add]; congr 1; omega
    have hpow40 : (2 : ℝ) ^ (4 * D_V + 40) = (2 : ℝ) ^ 28 * (2 : ℝ) ^ (4 * D_V + 12) := by
      rw [← pow_add]; congr 1; omega
    have hcoef : (4 : ℝ) * 4 ^ 6 * 8 ≤ (2 : ℝ) ^ 28 := by norm_num
    have hre : (4 : ℝ) * ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 6) * (8 * (d : ℝ)) *
          (2 : ℝ) ^ (2 * D_V + 6) * (2 : ℝ) ^ (2 * D_V + 6) * (d : ℝ) ^ 2 =
        ((4 : ℝ) * 4 ^ 6 * 8) *
          (((2 : ℝ) ^ (2 * D_V + 6) * (2 : ℝ) ^ (2 * D_V + 6)) *
            (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6) := by ring
    rw [hre, hpow2, hpow40]
    exact (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq (by ring)
  have hre : B_v ^ E_sum *
        (((4 * ((D_V + 1 : ℕ) : ℝ)) ^ (2 * j + 1) * P_c ^ E_sum) *
          (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i) *
        (M_m ^ (2 * E_sum)) *
        (P_c ^ E_sum * ((d : ℝ) ^ (2 * E_sum)) * (((3 * D_V : ℕ) : ℝ)) ^ w_τ * K_dec ^ E_sum) =
      (2 : ℝ) * (4 * ((D_V + 1 : ℕ) : ℝ)) ^ (2 * j + 1) *
        ((2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum) *
        ((((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ) *
        (B_v ^ E_sum * P_c ^ E_sum * P_c ^ E_sum * M_m ^ (2 * E_sum) *
          (d : ℝ) ^ (2 * E_sum) * K_dec ^ E_sum) := by
    rw [pow_succ (2 : ℝ) k_i]; ring
  rw [hre, h3DV_comb]
  have hM2 : M_m ^ (2 * E_sum) = (M_m ^ 2) ^ E_sum := by
    rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  have hd2 : (d : ℝ) ^ (2 * E_sum) = ((d : ℝ) ^ 2) ^ E_sum := by
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  rw [hM2, hd2]
  have ha := mul_le_mul h2_pow hD1_pow (by positivity) (by positivity)
  have hb := mul_le_mul ha h2k_pow (by positivity) (by positivity)
  have hc := mul_le_mul_of_nonneg_right hb (by positivity :
    0 ≤ (3 * (D_V : ℝ)) ^ E_sum)
  have hd_step := mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ B_v ^ E_sum * P_c ^ E_sum * P_c ^ E_sum * (M_m ^ 2) ^ E_sum *
      ((d : ℝ) ^ 2) ^ E_sum * K_dec ^ E_sum)
  calc _ ≤ ((4 : ℝ) ^ E_sum * (((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 6) ^ E_sum) *
            ((8 * (d : ℝ)) ^ E_sum) * (3 * (D_V : ℝ)) ^ E_sum) *
            (B_v ^ E_sum * P_c ^ E_sum * P_c ^ E_sum * (M_m ^ 2) ^ E_sum *
              ((d : ℝ) ^ 2) ^ E_sum * K_dec ^ E_sum) := hd_step
    _ = (B_v * ((4 : ℝ) * ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 6) * (8 * (d : ℝ)) *
          P_c * P_c * (d : ℝ) ^ 2) * M_m ^ 2 * (3 * (D_V : ℝ)) * K_dec) ^ E_sum := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ (B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6) *
          M_m ^ 2 * (3 * (D_V : ℝ)) * K_dec) ^ E_sum := by
        refine Real.rpow_le_rpow (by positivity) ?_ hE_nn
        have hs := mul_le_mul_of_nonneg_left hconst_le (by linarith : 0 ≤ B_v)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
            (by positivity)) hK_nn
    _ = (B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 *
          M_m ^ 2 * (3 * (D_V : ℝ)) * K_dec)) ^ E_sum := by congr 1; ring
    _ ≤ 1 := Real.rpow_le_one (by positivity) hdecay hE_nn

/-- Universal single-pattern Frobenius bound in the dense regime (unconditioned). -/
private lemma dense_chain_frob_single {n d D_V C j : ℕ} {k p M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hj : 1 ≤ j)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hBv_ge1 : 1 ≤ B_v)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hdecay : B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 *
        M_m ^ 2 * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (O : {O // O ∈ fullFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ fullPermOrbits O}) :
    let x₀ := fullPermOrbitRep orb
    let P := fullPermOrbitPattern orb
    let E_sum := chainVertexExcessSum x₀.1.1 x₀.1.2
    let w := ((fullPermOrbitMult orb : ℝ) * chainStdWeight k p x₀.1.1 x₀.2) /
      (Fintype.card P.toAugShape.autGroup : ℝ)
    |w| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace (P.toAugShape.subGraphMatrix n d p ω *
        (P.toAugShape.subGraphMatrix n d p ω)ᵀ)) ≤
      B_v ^ (-E_sum) * (Real.sqrt (2 * (n : ℝ))) ^ d * (densePatDenom O orb)⁻¹ := by
  classical
  intro x₀ P E_sum w
  let α := fullFactorShape O
  let τ := P.toAugShape
  set ψ := fullPermOrbitEmbed orb
  set R := (augChainOfSk x₀.1.1 x₀.2).toRibbon
  set P_c : ℝ := (2 : ℝ) ^ (2 * D_V + 6)
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBv_pos : 0 < B_v := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hprops := fullFactorShape_props O orb
  have hE_eq : ∑ i : Fin (2 * j + 1), (α i).vertexExcess = E_sum := hprops.2.2.2
  have hx₀v := (fullPermOrbitRep_props orb).2.1
  obtain ⟨hval, hU⟩ := mem_fullChainItems.mp hx₀v
  have hlen₀ := isValidMidIntChainSk_length hval
  have hR_eq : τ.embed ψ = augChainOfSk x₀.1.1 x₀.2 := fullPermOrbitEmbed_spec orb
  have hRv_eq : R.V.card = τ.v := by
    have : R.V = Finset.univ.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).V = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hRA_eq : R.A.card = τ.U.card := by
    have : R.A = τ.U.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).A = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map]
  have hU_τ : τ.U.card ≤ d := by
    change ((α 0).U.map (P.augFactorEmbed 0)).card ≤ d
    rw [Finset.card_map]; exact (hprops.1 0).1.2.1
  have hv_τ : τ.v ≤ 3 * D_V :=
    (AugIntersectionPattern.card_parts_le_gluedVerts P).trans hprops.2.2.1
  have hden_pos : 0 < densePatDenom O orb := densePatDenom_pos hd hDV O orb
  have haut_pos : (0 : ℝ) < (Fintype.card τ.autGroup : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hCprod_le : ∏ i : Fin (2 * j + 1), cDenseWithTriv D_V (α i) ≤
      (4 * ((D_V + 1 : ℕ) : ℝ)) ^ (2 * j + 1) * P_c ^ E_sum := by
    have hprod_nn : ∀ (s : Finset (Fin (2 * j + 1))) (f g : Fin (2 * j + 1) → ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro s f g hf hfg; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
    calc ∏ i : Fin (2 * j + 1), cDenseWithTriv D_V (α i)
        ≤ ∏ i : Fin (2 * j + 1), (4 * ((D_V + 1 : ℕ) : ℝ) * P_c ^ (α i).vertexExcess) :=
          hprod_nn Finset.univ _ _ (fun i _ ↦ (cDenseWithTriv_pos D_V _).le)
            fun i _ ↦ cDenseWithTriv_le_rpow D_V (α i)
      _ = (4 * ((D_V + 1 : ℕ) : ℝ)) ^ (2 * j + 1) * P_c ^ E_sum := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_sum_of_pos (by positivity : 0 < P_c), hE_eq]
  have hden_le : densePatDenom O orb ≤
      ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ (2 * j + 1) * P_c ^ E_sum) *
        (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
        (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections := by
    simp only [densePatDenom_eq]; rw [hE_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCprod_le (by positivity)) (by positivity)) (by positivity)
  have hfrob := improper_frobenius_trick_first_part (n := n) (d := d) hp0 hp12 τ
  dsimp only at hfrob
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_mem_eq_sup' τ.activeLinSet_nonempty fun S ↦
    (((1 - p) / p) ^ ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
      (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)
  have hfrob_S : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) ≤
      (4 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
        ((τ.U ∩ τ.V).card.factorial : ℝ) * (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card) *
        ((((1 - p) / p) ^ ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
          (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) :=
    hfrob.trans (mul_le_mul_of_nonneg_left
      (Finset.sup'_le _ _ fun S' hS' ↦
        (Finset.le_sup' (f := fun S' ↦
          (((1 - p) / p) ^ ((τ.E.card : ℤ) - (S'.card : ℤ) -
            2 * ((τ.edgeSupport \ S').card : ℤ))) *
            (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S').isolatedVerts.card))
          (show S' ∈ τ.activeLinSet from by simpa [AugShape.mem_activeLinSet] using hS')).trans_eq
          hSmax) (by positivity))
  have hsqrt_frob : Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))) ≤
      (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
        Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) *
        (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess *
        ((Real.sqrt ((1 - p) / p)) ^
          ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ)) *
          (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) := by
    have h4 : (4 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) =
        ((2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card)) ^ 2 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    have hv_pow : (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card) ≤
        ((((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess) ^ 2 := by
      have hnab_eq : τ.v - (τ.U ∩ τ.V).card = τ.nonABVerts.card := by
        simp [AugShape.nonABVerts_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have hnab_le : (τ.nonABVerts.card : ℝ) ≤ 2 * τ.vertexExcess := by
        linarith [τ.vertexExcess_ge.2]
      have h3ge1 : (1 : ℝ) ≤ ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
      calc (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card)
          ≤ (((3 * D_V : ℕ) : ℝ)) ^ τ.nonABVerts.card := by
            rw [hnab_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv_τ) _
        _ ≤ (((3 * D_V : ℕ) : ℝ)) ^ (2 * τ.vertexExcess) := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h3ge1 hnab_le
        _ = ((((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have h1p_sq := dense_zpow_eq_sqrt_sq (x := (1 - p) / p) (by positivity)
      ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))
    have hn_sq : (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card) =
        ((Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ^ 2 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt hn_pos.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hfrob_S.trans ?_⟩
    rw [h4, h1p_sq, hn_sq]
    calc _ ≤ ((2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card)) ^ 2 *
            (Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ)) ^ 2 *
            ((((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess) ^ 2 *
            (((Real.sqrt ((1 - p) / p)) ^
              ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) ^ 2 *
              ((Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ^ 2) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; gcongr
      _ = _ := by ring
  obtain ⟨hElin_sub, hsdiff_card, hdrop, hiso_card, _⟩ := full_transport_activeLin O orb hS
  set E_lin := S.map (mapNonDiagEdgeEmb ψ)
  have hconn := aug_chain_connected hval hU
  have hsdiff_τ : (R.edgeSupport \ E_lin).card = (τ.edgeSupport \ S).card := hsdiff_card
  have hiso_τ : (τ.withSimpleEdges S).isolatedVerts.card = (isolatedVertsOfEdgeSet R E_lin).card :=
    hiso_card
  have hedge_lb : τ.v + (τ.withSimpleEdges S).isolatedVerts.card ≤
      S.card + 2 * (τ.edgeSupport \ S).card + d := by
    have hex_ch := excess_charging_lin R hconn (V₀ := ∅) (E₀ := ∅)
      (Finset.empty_subset _) (fun _ h ↦ (Finset.notMem_empty _ h).elim) hElin_sub
    rw [hRv_eq, ← hiso_τ, Finset.card_map, hsdiff_τ, hRA_eq] at hex_ch
    simp only [Finset.card_empty] at hex_ch; omega
  have hvI_le : ((τ.v + (τ.withSimpleEdges S).isolatedVerts.card : ℕ) : ℝ) ≤ E_sum + (d : ℝ) := by
    have htr := aug_chain_tradeoff_lin_nat hval hU hElin_sub hdrop
    have hEx_eq := chainVertexExcessSum_eq hval
    have hbd_mono := validMidIntChainSk_bd_mono hval
    have hs_le : mvsCard (graphOfEdgeSet E_lin) R.A R.B ≤ d :=
      (mvsCard_le_left _ _ _).trans (hRA_eq.symm ▸ hU_τ)
    have htr_R : ((τ.v + (τ.withSimpleEdges S).isolatedVerts.card +
          chainPairBdSum x₀.1.1 + x₀.1.2.A.card : ℕ) : ℝ) ≤
        ((x₀.1.2.V.card + chainPairVertSum x₀.1.1 + d : ℕ) : ℝ) := by
      rw [← hRv_eq, hiso_τ]
      exact_mod_cast (htr.trans (Nat.add_le_add_left hs_le _))
    have h1 : (x₀.1.2.A.card : ℝ) ≤ ((chainRibbon x₀.1.1 x₀.1.2).A.card : ℝ) := by
      exact_mod_cast hbd_mono.2.1
    have h2 : (x₀.1.2.A.card : ℝ) ≤ ((chainRibbon x₀.1.1 x₀.1.2).B.card : ℝ) := by
      exact_mod_cast hbd_mono.2.2
    dsimp only [E_sum]; rw [hEx_eq]; push_cast at htr_R ⊢; linarith
  have hpn_bound := dense_any_pn_bound (e_tot := τ.E.card) (s_card := S.card)
    (drop_card := (τ.edgeSupport \ S).card) (vI := τ.v + (τ.withSimpleEdges S).isolatedVerts.card)
    hn hp0 hp12 hnp_ge1 hedge_lb hvI_le
  have hEw : E_sum = τ.vertexExcess + (P.numIntersections : ℝ) := by
    rw [← hE_eq]
    exact AugIntersectionPattern.sum_excess_eq_toAugShape_add_intersections hprops.2.1 P
  have hw_nn : 0 ≤ τ.vertexExcess :=
    le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) τ.vertexExcess_ge.2
  have hmult_fac : ((fullPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
        Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) ≤ (d : ℝ) ^ (2 * E_sum) := by
    have hnp := AugIntersectionPattern.bound_np (D_SoS := d) hd hprops.2.1
      (fun i ↦ (hprops.1 i).2.1) (hprops.1 0).1.2.1 P
    have hc_le : (fullPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ) ≤
        (d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) /
          (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ) := by
      rw [div_le_iff₀ haut_pos]
      exact (Nat.cast_le.mpr (fullPermOrbitMult_le_numDecomp orb)).trans hnp
    have hfac_le1 : Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) /
          (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ) ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      rw [div_le_one (by linarith)]
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hexp : 2 * (P.numIntersections : ℝ) + τ.vertexExcess ≤ 2 * E_sum := by
      linarith only [hEw, hw_nn]
    calc ((fullPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
            Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ)
        ≤ ((d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) /
            (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ)) *
            Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _)
      _ = (d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) *
            (Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) /
              (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ)) := by ring
      _ ≤ (d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) * 1 :=
          mul_le_mul_of_nonneg_left hfac_le1 (by positivity)
      _ ≤ (d : ℝ) ^ (2 * E_sum) := by
          rw [mul_one]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) hexp
  have hW_le : |chainStdWeight k p x₀.1.1 x₀.2| ≤
      M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
    rw [abs_of_nonneg (chainStdWeight_nonneg hp0 hp1 hk x₀.1.1 x₀.2),
      chainStdWeight_eq_prod k p hlen₀]
    have hφ := fullPermOrbitFactorEmbeds_spec orb
    have hE_sum_eq : ∑ i : Fin (2 * j + 1), (chainFactor x₀ hlen₀ i).E.card = τ.E.card := by
      have h2 : ∑ i : Fin (2 * j + 1), (α i).E.card = τ.E.card := by
        change _ = (∑ i : Fin (2 * j + 1), (α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).card
        have hms : ∀ (s : Finset (Fin (2 * j + 1)))
            (f : Fin (2 * j + 1) → Multiset (NonDiagEdge τ.v)),
            (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
          intro s f; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]
        symm
        trans (∑ i : Fin (2 * j + 1), ((α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).card)
        · exact hms Finset.univ _
        · exact Finset.sum_congr rfl fun i _ ↦ Multiset.card_map ..
      rw [← h2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hφ i]; exact Multiset.card_map ..
    have hfac : ∀ i : Fin (2 * j + 1), stdWeight k p (chainFactor x₀ hlen₀ i) ≤
          M_m ^ (2 * (α i).vertexExcess) * (k / (n : ℝ)) ^ (α i).vertexExcess *
            (Real.sqrt (p / (1 - p))) ^ (chainFactor x₀ hlen₀ i).E.card := fun i ↦ by
      simp only [stdWeight_eq, ribbonCoeff_eq]
      have hV_i : (chainFactor x₀ hlen₀ i).V.card = (α i).v := by
        rw [← hφ i]; change (Finset.univ.map (fullPermOrbitFactorEmbeds orb i)).card = (α i).v
        simp [Finset.card_map, Fintype.card_fin]; rfl
      have hA_i : (chainFactor x₀ hlen₀ i).A.card = (α i).U.card := by
        rw [← hφ i]; change ((α i).U.map (fullPermOrbitFactorEmbeds orb i)).card = (α i).U.card
        simp [Finset.card_map]
      have hB_i : (chainFactor x₀ hlen₀ i).B.card = (α i).V.card := by
        rw [← hφ i]; change ((α i).V.map (fullPermOrbitFactorEmbeds orb i)).card = (α i).V.card
        simp [Finset.card_map]
      have hnab_i : ((chainFactor x₀ hlen₀ i).toRibbon.V \
          ((chainFactor x₀ hlen₀ i).toRibbon.A ∩ (chainFactor x₀ hlen₀ i).toRibbon.B)).card =
          (α i).nonABVerts.card := by
        rw [← hφ i]
        change ((Finset.univ.map (fullPermOrbitFactorEmbeds orb i)) \
          ((α i).U.map (fullPermOrbitFactorEmbeds orb i) ∩
            (α i).V.map (fullPermOrbitFactorEmbeds orb i))).card = (α i).nonABVerts.card
        rw [← Finset.map_inter, ← Finset.map_sdiff, Finset.card_map]; rfl
      have hm : AugRibbon.mFactor p (chainFactor x₀ hlen₀ i).toRibbon ≤
          M_m ^ (2 * (α i).vertexExcess) := by
        have h1' := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1 (chainFactor x₀ hlen₀ i).toRibbon
          (by change (chainFactor x₀ hlen₀ i).A.card ≤ d; rw [hA_i]; exact (hprops.1 i).1.2.1)
          (by change (chainFactor x₀ hlen₀ i).B.card ≤ d; rw [hB_i]; exact (hprops.1 i).1.2.2.1)
        have h2' : (((chainFactor x₀ hlen₀ i).toRibbon.V \
            ((chainFactor x₀ hlen₀ i).toRibbon.A ∩
              (chainFactor x₀ hlen₀ i).toRibbon.B)).card : ℝ) ≤ 2 * (α i).vertexExcess := by
          rw [hnab_i]; linarith [(α i).vertexExcess_ge.2]
        exact h1'.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
          (Real.rpow_le_rpow_of_exponent_le hMm_ge1 h2'))
      have hex_i : ((chainFactor x₀ hlen₀ i).toRibbon.V.card : ℝ) -
          (((chainFactor x₀ hlen₀ i).toRibbon.A.card +
            (chainFactor x₀ hlen₀ i).toRibbon.B.card : ℕ) : ℝ) / 2 = (α i).vertexExcess := by
        change ((chainFactor x₀ hlen₀ i).V.card : ℝ) -
          (((chainFactor x₀ hlen₀ i).A.card + (chainFactor x₀ hlen₀ i).B.card : ℕ) : ℝ) / 2 = _
        rw [hV_i, hA_i, hB_i]; rfl
      rw [hex_i, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
        (by positivity)
    have hprod_nn : ∀ (s : Finset (Fin (2 * j + 1))) (f g : Fin (2 * j + 1) → ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro s f g hf hfg; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
    calc ∏ i : Fin (2 * j + 1), stdWeight k p (chainFactor x₀ hlen₀ i)
        ≤ ∏ i : Fin (2 * j + 1), (M_m ^ (2 * (α i).vertexExcess) *
            (k / (n : ℝ)) ^ (α i).vertexExcess *
            (Real.sqrt (p / (1 - p))) ^ (chainFactor x₀ hlen₀ i).E.card) :=
          hprod_nn Finset.univ _ _ (fun i _ ↦ stdWeight_nonneg hp0 hp1 hk _) fun i _ ↦ hfac i
      _ = (∏ i : Fin (2 * j + 1), M_m ^ (2 * (α i).vertexExcess)) *
          (∏ i : Fin (2 * j + 1), (k / (n : ℝ)) ^ (α i).vertexExcess) *
          (∏ i : Fin (2 * j + 1),
            (Real.sqrt (p / (1 - p))) ^ (chainFactor x₀ hlen₀ i).E.card) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
          rw [← Real.rpow_sum_of_pos (by linarith : 0 < M_m), ← Finset.mul_sum, hE_eq,
            Finset.prod_pow_eq_pow_sum, hE_sum_eq]
          congr 2
          by_cases hk0 : k = 0
          · subst hk0
            have hE_pos : 0 < E_sum := by
              have h1 := chainVertexExcessSum_ge_half_depth hval
              have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
              linarith only [h1, this]
            rw [zero_div, Real.zero_rpow hE_pos.ne']
            have hex_pos : ∃ i : Fin (2 * j + 1), 0 < (α i).vertexExcess := by
              by_contra hno; push Not at hno
              have hle0 : ∑ i : Fin (2 * j + 1), (α i).vertexExcess ≤ 0 :=
                Finset.sum_nonpos fun i _ ↦ hno i
              linarith only [hE_eq, hE_pos, hle0]
            obtain ⟨i₀, hi₀⟩ := hex_pos
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Real.zero_rpow hi₀.ne')
          · have hkn_pos : 0 < k / (n : ℝ) :=
              div_pos (lt_of_le_of_ne hk (Ne.symm hk0)) (by exact_mod_cast hn)
            rw [← Real.rpow_sum_of_pos hkn_pos, hE_eq]
  have h2E_le : (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) ≤ P_c ^ E_sum := by
    have h1 : ((τ.E.card - τ.edgeSupport.card : ℕ) : ℝ) ≤ (τ.E.card : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le ..)
    have h2 := fullPattern_E_card_le O orb; rw [hE_eq] at h2
    have hE_nn : 0 ≤ E_sum := by
      have h1' := chainVertexExcessSum_ge_half_depth hval
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith only [h1', this]
    have hPc_eq : P_c ^ E_sum = (2 : ℝ) ^ ((2 * (D_V : ℝ) + 6) * E_sum) := by
      dsimp only [P_c]; rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
      push_cast; rfl
    rw [← Real.rpow_natCast, hPc_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (h1.trans (h2.trans (by nlinarith only [hE_nn])))
  have hw_abs : |w| = ((fullPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
      |chainStdWeight k p x₀.1.1 x₀.2| := by
    dsimp only [w]
    rw [abs_div, abs_mul, abs_of_nonneg (a := (fullPermOrbitMult orb : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg haut_pos.le]
    ring
  have hkn : (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum =
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have halg := dense_chain_frob_algebra hd hDV hj hMm_ge1 hBv_ge1 (by positivity)
    hEw hw_nn (chainVertexExcessSum_ge_half_depth hval) hdecay
  rw [← hkn] at halg
  have hBvE_pos : 0 < B_v ^ E_sum := Real.rpow_pos_of_pos hBv_pos E_sum
  set pn_r : ℝ := (Real.sqrt ((1 - p) / p)) ^
    ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ)) *
    (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)
  have hpn_nn : 0 ≤ pn_r :=
    mul_nonneg (zpow_nonneg (Real.sqrt_nonneg _) _) (pow_nonneg (Real.sqrt_nonneg _) _)
  have htarget : B_v ^ E_sum * densePatDenom O orb *
      (|w| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))) ≤
      (Real.sqrt (2 * (n : ℝ))) ^ d := by
    have hs1 : B_v ^ E_sum * densePatDenom O orb *
          (|w| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))) ≤
        B_v ^ E_sum * densePatDenom O orb *
          (((fullPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
            Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ)) *
          |chainStdWeight k p x₀.1.1 x₀.2| *
          (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
          (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess * pn_r := by
      rw [hw_abs]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_frob
        (mul_nonneg (by positivity) (abs_nonneg _))) (mul_nonneg hBvE_pos.le hden_pos.le)).trans_eq
        (by ring)
    have hs2 : B_v ^ E_sum * densePatDenom O orb *
          (((fullPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
            Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ)) *
          |chainStdWeight k p x₀.1.1 x₀.2| *
          (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
          (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess * pn_r ≤
        B_v ^ E_sum * densePatDenom O orb * ((d : ℝ) ^ (2 * E_sum)) *
          (M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card) *
          P_c ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess * pn_r := by
      have ha := mul_le_mul_of_nonneg_left hmult_fac (mul_nonneg hBvE_pos.le hden_pos.le)
      have hb := mul_le_mul ha hW_le (abs_nonneg _) (by positivity)
      have hc := mul_le_mul hb h2E_le (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hpn_nn
    have hs3 : B_v ^ E_sum * densePatDenom O orb * ((d : ℝ) ^ (2 * E_sum)) *
          (M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card) *
          P_c ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess * pn_r ≤
        (B_v ^ E_sum *
          (((4 * ((D_V + 1 : ℕ) : ℝ)) ^ (2 * j + 1) * P_c ^ E_sum) *
            (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
            (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections) *
          (M_m ^ (2 * E_sum)) *
          (P_c ^ E_sum * ((d : ℝ) ^ (2 * E_sum)) * (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess *
            ((k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum))) *
          (Real.sqrt (2 * (n : ℝ))) ^ d := by
      have hreL : B_v ^ E_sum * densePatDenom O orb * ((d : ℝ) ^ (2 * E_sum)) *
            (M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card) *
            P_c ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess * pn_r =
          (B_v ^ E_sum * densePatDenom O orb * M_m ^ (2 * E_sum) *
            P_c ^ E_sum * (d : ℝ) ^ (2 * E_sum) * (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess *
            (k / (n : ℝ)) ^ E_sum) *
            ((Real.sqrt (p / (1 - p))) ^ τ.E.card * pn_r) := by ring
      rw [hreL]
      have ha : B_v ^ E_sum * densePatDenom O orb * M_m ^ (2 * E_sum) *
            P_c ^ E_sum * (d : ℝ) ^ (2 * E_sum) * (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess *
            (k / (n : ℝ)) ^ E_sum ≤
          B_v ^ E_sum * (((4 * ((D_V + 1 : ℕ) : ℝ)) ^ (2 * j + 1) * P_c ^ E_sum) *
            (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
            (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections) * M_m ^ (2 * E_sum) *
            P_c ^ E_sum * (d : ℝ) ^ (2 * E_sum) * (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess *
            (k / (n : ℝ)) ^ E_sum := by
        have h1 := mul_le_mul_of_nonneg_left hden_le hBvE_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity))
            (by positivity)) (by positivity)) (by positivity)
      exact (mul_le_mul ha hpn_bound (mul_nonneg (by positivity) hpn_nn) (by positivity)).trans_eq
        (by ring)
    exact ((hs1.trans hs2).trans hs3).trans
      ((mul_le_mul_of_nonneg_right halg (by positivity)).trans_eq (one_mul _))
  have hinv_eq : (B_v ^ E_sum)⁻¹ = B_v ^ (-E_sum) := (Real.rpow_neg hBv_pos.le E_sum).symm
  calc |w| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))
      = (B_v ^ E_sum * densePatDenom O orb)⁻¹ *
          (B_v ^ E_sum * densePatDenom O orb * (|w| * Real.sqrt (Cslib.BitString.bernoulliAverage p
            fun ω ↦ Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)))) := by
        field_simp [hBvE_pos.ne', hden_pos.ne']
    _ ≤ (B_v ^ E_sum * densePatDenom O orb)⁻¹ * (Real.sqrt (2 * (n : ℝ))) ^ d :=
        mul_le_mul_of_nonneg_left htarget (by positivity)
    _ = B_v ^ (-E_sum) * (Real.sqrt (2 * (n : ℝ))) ^ d * (densePatDenom O orb)⁻¹ := by
        rw [_root_.mul_inv_rev, hinv_eq]; ring

/-- `properVertsList` of left and right factor lists is invariant across items sharing
`fullOrbitTuple`. -/
private lemma properVertsList_eq_of_fullOrbitTuple_eq {n d D_V C j : ℕ} {x₁ x₂ : ChainItem n}
    (hx₁ : x₁ ∈ fullChainItems n d D_V C j) (hx₂ : x₂ ∈ fullChainItems n d D_V C j)
    (hO : fullOrbitTuple j x₁ = fullOrbitTuple j x₂) :
    properVertsList (x₁.1.1.map Prod.fst) = properVertsList (x₂.1.1.map Prod.fst) ∧
    properVertsList (x₁.1.1.map Prod.snd) = properVertsList (x₂.1.1.map Prod.snd) := by
  classical
  have hlen₁ := isValidMidIntChainSk_length (mem_fullChainItems.mp hx₁).1
  have hlen₂ := isValidMidIntChainSk_length (mem_fullChainItems.mp hx₂).1
  have hfac_cards : ∀ i : Fin (2 * j + 1),
      (chainFactor x₁ hlen₁ i).V.card = (chainFactor x₂ hlen₂ i).V.card ∧
      (chainFactor x₁ hlen₁ i).A.card = (chainFactor x₂ hlen₂ i).A.card ∧
      (chainFactor x₁ hlen₁ i).B.card = (chainFactor x₂ hlen₂ i).B.card := fun i ↦ by
    have hOi := congrFun hO i
    rw [fullOrbitTuple_apply_of_length hlen₁, fullOrbitTuple_apply_of_length hlen₂] at hOi
    obtain ⟨σ, hσ⟩ := (AugShape.ofRibbon_ribbons_eq_iff _ _).mp hOi
    rw [← hσ]; simp
  have hlist_aux : ∀ (xs ys : List (Ribbon n)), xs.length = ys.length →
      (∀ k (hk₁ : k < xs.length) (hk₂ : k < ys.length),
        xs[k].V.card = ys[k].V.card ∧ xs[k].B.card = ys[k].B.card) →
      properVertsList xs = properVertsList ys := by
    intro xs; induction xs with
    | nil => intro ys hlen _; cases ys with | nil => rfl | cons _ _ => simp at hlen
    | cons a xs ih =>
      intro ys hlen hcard
      cases ys with
      | nil => simp at hlen
      | cons b ys =>
        have hwith : ∀ (xs' ys' : List (Ribbon n)) (a' b' : Ribbon n),
            xs'.length = ys'.length → a'.V.card = b'.V.card → a'.B.card = b'.B.card →
            (∀ k (hk₁ : k < xs'.length) (hk₂ : k < ys'.length),
              xs'[k].V.card = ys'[k].V.card ∧ xs'[k].B.card = ys'[k].B.card) →
            properVertsWith a' xs' = properVertsWith b' ys' := by
          intro xs'; induction xs' with
          | nil =>
            intro ys' a' b' hl hV _ _; cases ys' with
            | nil => simp [hV]
            | cons _ _ => simp at hl
          | cons c xs' ih' =>
            intro ys' a' b' hl hV hB hc; cases ys' with
            | nil => simp at hl
            | cons d ys' =>
              simp only [properVertsWith_cons, hV, hB]
              congr 1
              exact ih' ys' c d (by simpa using hl) (hc 0 (by simp) (by simp)).1
                (hc 0 (by simp) (by simp)).2 fun k hk₁ hk₂ ↦
                  hc (k + 1) (by simpa using hk₁) (by simpa using hk₂)
        exact hwith xs ys a b (by simpa using hlen) (hcard 0 (by simp) (by simp)).1
          (hcard 0 (by simp) (by simp)).2 fun k hk₁ hk₂ ↦
            hcard (k + 1) (by simpa using hk₁) (by simpa using hk₂)
  have hget_L : ∀ (x : ChainItem n) (hlen : x.1.1.length = j) (k : ℕ) (hk : k < j),
      (chainFactor x hlen ⟨k, by omega⟩).V.card = (x.1.1[k]'(by omega)).1.V.card ∧
      (chainFactor x hlen ⟨k, by omega⟩).B.card = (x.1.1[k]'(by omega)).1.B.card := by
    intro x hlen k hk
    have hcf : chainFactor x hlen ⟨k, by omega⟩ =
        augLeftOfMid (x.1.1[k]'(by omega)).1 := by
      have h1 : ∀ (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) (k : ℕ)
          (hk : k < ps.length),
          (chainFactorList ps U)[k]'(by rw [chainFactorList_length]; omega) =
            augLeftOfMid (ps[k]'hk).1 := by
        intro ps; induction ps with
        | nil => intro _ _ hk; simp at hk
        | cons q rest ih =>
          rcases q with ⟨G₀, G'₀⟩
          intro U k hk; cases k with
          | zero => simp
          | succ m =>
            have hm : m < rest.length := by simpa using hk
            have hlt : m < (chainFactorList rest U).length := by
              rw [chainFactorList_length]; omega
            simp only [chainFactorList_cons, List.cons_append, List.getElem_cons_succ,
              List.getElem_append_left hlt]
            exact ih U m hm
      exact h1 x.1.1 x.2 k (by omega)
    rw [hcf]; exact ⟨rfl, rfl⟩
  have hget_R : ∀ (x : ChainItem n) (hlen : x.1.1.length = j) (k : ℕ) (hk : k < j),
      (chainFactor x hlen ⟨2 * j - k, by omega⟩).V.card = (x.1.1[k]'(by omega)).2.V.card ∧
      (chainFactor x hlen ⟨2 * j - k, by omega⟩).A.card = (x.1.1[k]'(by omega)).2.B.card := by
    intro x hlen k hk
    have hcf : chainFactor x hlen ⟨2 * j - k, by omega⟩ =
        (augLeftOfMid (x.1.1[k]'(by omega)).2).transpose := by
      have h1 : ∀ (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) (k : ℕ)
          (hk : k < ps.length),
          (chainFactorList ps U)[2 * ps.length - k]'(by rw [chainFactorList_length]; omega) =
            (augLeftOfMid (ps[k]'hk).2).transpose := by
        intro ps; induction ps with
        | nil => intro _ _ hk; simp at hk
        | cons q rest ih =>
          rcases q with ⟨G₀, G'₀⟩
          intro U k hk; cases k with
          | zero =>
            have hidx0 : 2 * ((G₀, G'₀) :: rest).length - 0 = (2 * rest.length + 1) + 1 := by
              simp; omega
            have hge : (chainFactorList rest U).length ≤ 2 * rest.length + 1 := by
              rw [chainFactorList_length]
            have hsub : 2 * rest.length + 1 - (chainFactorList rest U).length = 0 := by
              rw [chainFactorList_length]; omega
            simp only [hidx0, chainFactorList_cons, List.cons_append, List.getElem_cons_succ,
              List.getElem_append_right hge, hsub, List.getElem_cons_zero]
          | succ m =>
            have hm : m < rest.length := by simpa using hk
            have hidx : 2 * ((G₀, G'₀) :: rest).length - (m + 1) = (2 * rest.length - m) + 1 := by
              simp; omega
            have hlt : 2 * rest.length - m < (chainFactorList rest U).length := by
              rw [chainFactorList_length]; omega
            simp only [hidx, chainFactorList_cons, List.cons_append, List.getElem_cons_succ,
              List.getElem_append_left hlt]
            exact ih U m hm
      have h2 := h1 x.1.1 x.2 k (by omega)
      have hcongr : ∀ {a b : ℕ} (h : a = b) (ha : a < (chainFactorList x.1.1 x.2).length),
          (chainFactorList x.1.1 x.2)[a]'ha = (chainFactorList x.1.1 x.2)[b]'(h ▸ ha) := by
        rintro _ _ rfl _; rfl
      exact (hcongr (by rw [hlen]) _).trans h2
    rw [hcf]; exact ⟨rfl, rfl⟩
  constructor
  · refine hlist_aux _ _ (by simp [hlen₁, hlen₂]) fun k hk₁ hk₂ ↦ ?_
    have hk : k < j := by simpa [hlen₁] using hk₁
    have h1 := hget_L x₁ hlen₁ k hk
    have h2 := hget_L x₂ hlen₂ k hk
    have h3 := hfac_cards ⟨k, by omega⟩
    simp only [List.getElem_map]
    exact ⟨h1.1.symm.trans (h3.1.trans h2.1), h1.2.symm.trans (h3.2.2.trans h2.2)⟩
  · refine hlist_aux _ _ (by simp [hlen₁, hlen₂]) fun k hk₁ hk₂ ↦ ?_
    have hk : k < j := by simpa [hlen₁] using hk₁
    have h1 := hget_R x₁ hlen₁ k hk
    have h2 := hget_R x₂ hlen₂ k hk
    have h3 := hfac_cards ⟨2 * j - k, by omega⟩
    simp only [List.getElem_map]
    exact ⟨h1.1.symm.trans (h3.1.trans h2.1), h1.2.symm.trans (h3.2.1.trans h2.2)⟩

/-- Unconditioned dense-regime Frobenius bound for `chainSlice n d D_V C j r_C r'_C` (`1 ≤ j`). -/
theorem dense_chainSlice_frob_bound {n d D_V C j r_C r'_C : ℕ} {k p M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hj : 1 ≤ j)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hBv_ge1 : 1 ≤ B_v)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hdecay : B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 *
        M_m ^ 2 * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace (chainSlice n d D_V C j r_C r'_C k p ω *
        (chainSlice n d D_V C j r_C r'_C k p ω)ᵀ)) ≤
      B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d := by
  classical
  have hp1 : p < 1 := by linarith
  have hBv_pos : 0 < B_v := by linarith
  let P_sk : List (Ribbon n × Ribbon n) × Ribbon n → Prop := fun c₀ ↦
    properVertsList (c₀.1.map Prod.fst) = r_C ∧ properVertsList (c₀.1.map Prod.snd) = r'_C
  have hP_inv : ∀ x₁ ∈ fullChainItems n d D_V C j, ∀ x₂ ∈ fullChainItems n d D_V C j,
      fullOrbitTuple j x₁ = fullOrbitTuple j x₂ → (P_sk x₁.1 ↔ P_sk x₂.1) := by
    intro x₁ hx₁ x₂ hx₂ hO
    obtain ⟨h1, h2⟩ := properVertsList_eq_of_fullOrbitTuple_eq hx₁ hx₂ hO
    simp only [P_sk, h1, h2]
  let subOrbs := (fullFactorOrbits n d D_V C j).attach.filter fun O ↦
    ∃ x ∈ fullChainItems n d D_V C j, fullOrbitTuple j x = O.1 ∧ P_sk x.1
  let idx := subOrbs.sigma fun O ↦ (fullPermOrbits O).attach
  let M_of : (Σ O : {O // O ∈ fullFactorOrbits n d D_V C j}, {orb // orb ∈ fullPermOrbits O}) →
      (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun s ω ↦
    (((fullPermOrbitMult s.2 : ℝ) *
        chainStdWeight k p (fullPermOrbitRep s.2).1.1 (fullPermOrbitRep s.2).2) /
      (Fintype.card (fullPermOrbitPattern s.2).toAugShape.autGroup : ℝ)) •
      (fullPermOrbitPattern s.2).toAugShape.subGraphMatrix n d p ω
  have hcollapse : ∀ ω : NonDiagEdge n → Bool,
      chainSlice n d D_V C j r_C r'_C k p ω = ∑ s ∈ idx, M_of s ω := fun ω ↦ by
    have h1 := sum_validMidIntChainsSk_filter_eq_sum_patterns (n := n) (d := d) (D_V := D_V)
      (C := C) (j := j) k p ω P_sk hP_inv
    have h2 : ∑ O ∈ subOrbs, ∑ orb ∈ (fullPermOrbits O).attach, M_of ⟨O, orb⟩ ω =
        ∑ s ∈ idx, M_of s ω :=
      (Finset.sum_sigma subOrbs (fun O ↦ (fullPermOrbits O).attach) fun s ↦ M_of s ω).symm
    refine Eq.trans ?_ (h1.trans (Eq.trans ?_ h2))
    · simp only [chainSlice_eq]
      exact Finset.sum_congr (by ext c₀; simp [P_sk]) fun _ _ ↦ rfl
    · exact Finset.sum_congr (by ext O; simp [subOrbs]) fun _ _ ↦ rfl
  have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    idx M_of
  have htr_eq : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (chainSlice n d D_V C j r_C r'_C k p ω *
          (chainSlice n d D_V C j r_C r'_C k p ω)ᵀ)) =
      ∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
        Matrix.trace ((∑ s ∈ idx, M_of s ω) * (∑ s ∈ idx, M_of s ω)ᵀ) := by
    unfold Cslib.BitString.bernoulliAverage
    refine Finset.sum_congr rfl fun ω _ ↦ by dsimp only; rw [hcollapse ω]
  rw [htr_eq]
  refine (Real.sqrt_le_sqrt hfrob2).trans ?_
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
  have hsingle : ∀ s ∈ idx,
      Real.sqrt (∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
        Matrix.trace (M_of s ω * (M_of s ω)ᵀ)) ≤
        (densePatDenom s.1 s.2)⁻¹ *
          (B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d) := by
    intro ⟨O, orb⟩ hs
    obtain ⟨hOsub, _⟩ := Finset.mem_sigma.mp hs
    obtain ⟨_, x_ref, hx_ref, hO_ref, hP_ref⟩ := Finset.mem_filter.mp hOsub
    set x₀ := fullPermOrbitRep orb
    have hx₀_mem := (fullPermOrbitRep_props orb).2.1
    have hP₀ : P_sk x₀.1 :=
      (hP_inv x₀ hx₀_mem x_ref hx_ref ((fullPermOrbitRep_props orb).2.2.1.trans hO_ref.symm)).mpr
        hP_ref
    have hval := (mem_fullChainItems.mp hx₀_mem).1
    have hEx_ge := properVertsList_le_chainVertexExcessSum hval
    have hmax_le : ((max r_C r'_C : ℕ) : ℝ) ≤ chainVertexExcessSum x₀.1.1 x₀.1.2 + (d : ℝ) := by
      have h1 : (r_C : ℝ) ≤ chainVertexExcessSum x₀.1.1 x₀.1.2 + (d : ℝ) := hP₀.1 ▸ hEx_ge.1
      have h2 : (r'_C : ℝ) ≤ chainVertexExcessSum x₀.1.1 x₀.1.2 + (d : ℝ) := hP₀.2 ▸ hEx_ge.2
      rw [Nat.cast_max]; exact max_le h1 h2
    have hBv_le : B_v ^ (-chainVertexExcessSum x₀.1.1 x₀.1.2) ≤
        B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * B_v ^ d := by
      rw [← Real.rpow_natCast B_v d, ← Real.rpow_add hBv_pos]
      exact Real.rpow_le_rpow_of_exponent_le hBv_ge1 (by linarith)
    set w := ((fullPermOrbitMult orb : ℝ) * chainStdWeight k p x₀.1.1 x₀.2) /
      (Fintype.card (fullPermOrbitPattern orb).toAugShape.autGroup : ℝ)
    have hpull : Real.sqrt (∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
          Matrix.trace (M_of ⟨O, orb⟩ ω * (M_of ⟨O, orb⟩ ω)ᵀ)) =
        |w| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace ((fullPermOrbitPattern orb).toAugShape.subGraphMatrix n d p ω *
            ((fullPermOrbitPattern orb).toAugShape.subGraphMatrix n d p ω)ᵀ)) := by
      have havg : ∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
            Matrix.trace (M_of ⟨O, orb⟩ ω * (M_of ⟨O, orb⟩ ω)ᵀ) =
          w ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace ((fullPermOrbitPattern orb).toAugShape.subGraphMatrix n d p ω *
              ((fullPermOrbitPattern orb).toAugShape.subGraphMatrix n d p ω)ᵀ)) := by
        unfold Cslib.BitString.bernoulliAverage
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
        dsimp only [M_of, w]
        simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul, sq]; ring
      rw [havg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [hpull]
    have hbound := dense_chain_frob_single hn hd hDV hj hp0 hp12 hnp_ge1 hk hBv_ge1
      hMm_ge1 hMm hdecay O orb
    calc _ ≤ B_v ^ (-chainVertexExcessSum x₀.1.1 x₀.1.2) * (Real.sqrt (2 * (n : ℝ))) ^ d *
            (densePatDenom O orb)⁻¹ := hbound
      _ ≤ (B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * B_v ^ d) * (Real.sqrt (2 * (n : ℝ))) ^ d *
            (densePatDenom O orb)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBv_le (by positivity))
            (inv_nonneg.mpr (densePatDenom_pos hd hDV O orb).le)
      _ = (densePatDenom O orb)⁻¹ *
            (B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d) := by
          rw [mul_pow]; ring
  have hsum_den : ∑ s ∈ idx, (densePatDenom s.1 s.2)⁻¹ ≤ 1 := by
    rw [Finset.sum_sigma]
    have hsub : subOrbs ⊆ (fullFactorOrbits n d D_V C j).attach := Finset.filter_subset ..
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun O _ _ ↦
      Finset.sum_nonneg fun orb _ ↦ inv_nonneg.mpr (densePatDenom_pos hd hDV O orb).le).trans
      (sum_inv_densePatDenom_le_one hd hDV)
  calc ∑ s ∈ idx, Real.sqrt (∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
          Matrix.trace (M_of s ω * (M_of s ω)ᵀ))
      ≤ ∑ s ∈ idx, (densePatDenom s.1 s.2)⁻¹ *
          (B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d) :=
        Finset.sum_le_sum hsingle
    _ = (∑ s ∈ idx, (densePatDenom s.1 s.2)⁻¹) *
          (B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d) :=
        (Finset.sum_mul ..).symm
    _ ≤ 1 * (B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d) :=
        mul_le_mul_of_nonneg_right hsum_den (by positivity)
    _ = _ := one_mul _

end Papers.arxiv_2111_09250
