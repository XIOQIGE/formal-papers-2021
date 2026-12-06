module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Rade T. Živaljević, "Bier
   spheres of extremal volume and generalized permutohedra", arXiv:2108.00618,
   https://arxiv.org/abs/2108.00618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00618.Defs
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import TauCeti.Geometry.Convex.Cone.Face.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Convex.Cone.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Extended Bier Faces and Explicit Bier Cones

Extended face poset `BierExtendedFace K` (`FaceBier₀(K)`), facet characterization, standard
circuit properties, and the explicit cone-hull, saliency, simpliciality, and face-poset
embedding theorems for `bierCone τ` in `arXiv:2108.00618v1`
(`bier_fans-3.tex`, Section 1).

## Main declarations

- `Papers.arxiv_2108_00618.BierExtendedFace.rest_nonempty`,
  `Papers.arxiv_2108_00618.transversal_of_notMem_faceIdeal`,
  `Papers.arxiv_2108_00618.bierSphereOrderIsoExtendedFace`,
  `Papers.arxiv_2108_00618.maximal_toFinset_mem_bierSphere_iff`,
  `Papers.arxiv_2108_00618.BierExtendedFace.rest_card_eq_one_iff_interval`
- `Papers.arxiv_2108_00618.sum_stdCircuit`, `Papers.arxiv_2108_00618.stdCircuit_ne_zero`,
  `Papers.arxiv_2108_00618.isCircuit_stdCircuit`,
  `Papers.arxiv_2108_00618.oppFacetBarycenter_eq_neg_smul`
- `Papers.arxiv_2108_00618.bierCone_eq_hull`,
  `Papers.arxiv_2108_00618.linearIndependent_bierCone_gens`,
  `Papers.arxiv_2108_00618.fg_bierCone`, `Papers.arxiv_2108_00618.salient_bierCone`,
  `Papers.arxiv_2108_00618.isSimplicial_bierCone`,
  `Papers.arxiv_2108_00618.isFaceOf_bierCone_iff`,
  `Papers.arxiv_2108_00618.bierCone_le_bierCone_iff`,
  `Papers.arxiv_2108_00618.bierCone_inj`

## Source correspondence

Source file: `bier_fans-3.tex` (`arXiv:2108.00618v1`).
- Section 1 (`bier_fans-3.tex:135-144`): extended Bier faces, facets, interval notation.
- Eq. (8) (`bier_fans-3.tex:232-234`): `transversal_of_notMem_faceIdeal`.
- Eq. (3), Eq. (4) (`bier_fans-3.tex:166-176`): cone-hull, saliency, simpliciality, and face
  characterization of `bierCone`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function Set Sum
open scoped Pointwise

/-! ### 1. Extended Bier faces and Alexander duality foundations -/

section ExtendedFace

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}

private lemma rest_eq_compl (τ : BierExtendedFace K) : τ.rest = (τ.fst ∪ τ.snd)ᶜ :=
  Finset.ext fun _ ↦ by simp

private lemma mem_dual_ideal_iff (hK : IsProperComplex K) (S : Finset (Fin n)) :
    (S : Set (Fin n)) ∈ K.alexanderDual.faceIdeal ↔
      ((Sᶜ : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
  obtain ⟨hn, hu⟩ := isProperComplex_iff.mp hK; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [PreAbstractSimplicialComplex.faceIdeal_alexanderDual hu, LowerSet.mem_alexanderDual_iff,
    ← Finset.coe_compl]

/-- Under `IsProperComplex K`, the complementary block `τ.rest` is nonempty. -/
theorem BierExtendedFace.rest_nonempty (hK : IsProperComplex K) (τ : BierExtendedFace K) :
    τ.rest.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have hc : τ.sndᶜ = τ.fst := Finset.ext fun i ↦ ⟨fun hi ↦ by_contra fun hf ↦
    Finset.notMem_empty i (h ▸ τ.mem_rest_iff.mpr ⟨hf, Finset.mem_compl.mp hi⟩),
    fun hf ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp τ.disjoint hf)⟩
  exact ((mem_dual_ideal_iff hK τ.snd).mp τ.snd_mem) (hc ▸ τ.fst_mem)

/-- **Eq. (8)** (`bier_fans-3.tex:232-234`): if `X ∉ K.faceIdeal` and `Y ∉ K°.faceIdeal` under
`IsProperComplex K`, then `X ∩ Y` is nonempty. -/
theorem transversal_of_notMem_faceIdeal (hK : IsProperComplex K) {X Y : Set (Fin n)}
    (hX : X ∉ K.faceIdeal) (hY : Y ∉ K.alexanderDual.faceIdeal) : (X ∩ Y).Nonempty := by
  obtain ⟨hn, hu⟩ := isProperComplex_iff.mp hK; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [PreAbstractSimplicialComplex.faceIdeal_alexanderDual hu,
    LowerSet.notMem_alexanderDual_iff] at hY
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  exact hX (K.faceIdeal.lower (Set.subset_compl_iff_disjoint_right.mpr
    (Set.disjoint_iff_inter_eq_empty.mpr h)) hY)

/-- `τ = ⊥` if and only if `τ.rest = Finset.univ`. -/
theorem BierExtendedFace.eq_bot_iff_rest_eq_univ (τ : BierExtendedFace K) :
    τ = ⊥ ↔ τ.rest = Finset.univ := by
  refine ⟨by rintro rfl; exact BierExtendedFace.bot_rest, fun h ↦ ?_⟩
  ext i <;> simp only [BierExtendedFace.bot_fst, BierExtendedFace.bot_snd, Finset.notMem_empty,
    iff_false]
  exacts [(τ.mem_rest_iff.mp (h ▸ Finset.mem_univ i)).1,
    (τ.mem_rest_iff.mp (h ▸ Finset.mem_univ i)).2]

/-- `τ.toFinset ∈ bierSphere K` if and only if `τ ≠ ⊥`. -/
theorem BierExtendedFace.toFinset_mem_bierSphere_iff (τ : BierExtendedFace K) :
    τ.toFinset ∈ bierSphere K ↔ τ ≠ ⊥ := by
  rw [BierExtendedFace.toFinset_def, bierSphere_def, disjSum_mem_deletedJoin_iff]
  refine ⟨fun h hb ↦ ?_, fun hne ↦ ⟨by_contra fun hb ↦ ?_,
    PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp τ.fst_mem,
    PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp τ.snd_mem, τ.disjoint⟩⟩
  · subst hb; rcases h.1 with h1 | h1 <;> simp at h1
  · rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hb
    exact hne (BierExtendedFace.ext hb.1 hb.2)

/-- Order isomorphism between simplices of `bierSphere K` and
`{τ : BierExtendedFace K // τ ≠ ⊥}`. -/
def bierSphereOrderIsoExtendedFace (K : PreAbstractSimplicialComplex (Fin n)) :
    {σ : Finset (Fin n ⊕ Fin n) // σ ∈ bierSphere K} ≃o
      {τ : BierExtendedFace K // τ ≠ ⊥} where
  toFun σ := let hσ := mem_bierSphere_iff.mp σ.2; ⟨⟨σ.1.toLeft, σ.1.toRight,
    PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr hσ.2.1,
    PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr hσ.2.2.1, hσ.2.2.2⟩, fun hb ↦ by
      obtain ⟨a | b, hx⟩ := hσ.1
      · exact Finset.notMem_empty a ((congrArg BierExtendedFace.fst hb).trans
          BierExtendedFace.bot_fst ▸ Finset.mem_toLeft.mpr hx)
      · exact Finset.notMem_empty b ((congrArg BierExtendedFace.snd hb).trans
          BierExtendedFace.bot_snd ▸ Finset.mem_toRight.mpr hx)⟩
  invFun τ := ⟨τ.1.toFinset, τ.1.toFinset_mem_bierSphere_iff.mpr τ.2⟩
  left_inv σ := Subtype.ext (by
    dsimp only; rw [BierExtendedFace.toFinset_def]; ext x; cases x <;> simp)
  right_inv τ := Subtype.ext (by ext i <;> simp)
  map_rel_iff' {σ₁ σ₂} := ⟨fun ⟨hL, hR⟩ x hx ↦ match x with
      | .inl _ => Finset.mem_toLeft.mp (hL (Finset.mem_toLeft.mpr hx))
      | .inr _ => Finset.mem_toRight.mp (hR (Finset.mem_toRight.mpr hx)),
    fun h ↦ ⟨toLeft_subset_toLeft h, toRight_subset_toRight h⟩⟩

/-- Left coordinate of `bierSphereOrderIsoExtendedFace`. -/
@[simp] theorem bierSphereOrderIsoExtendedFace_apply_fst
    (σ : {σ : Finset (Fin n ⊕ Fin n) // σ ∈ bierSphere K}) :
    (bierSphereOrderIsoExtendedFace K σ).1.fst = σ.1.toLeft := by rfl

/-- Right coordinate of `bierSphereOrderIsoExtendedFace`. -/
@[simp] theorem bierSphereOrderIsoExtendedFace_apply_snd
    (σ : {σ : Finset (Fin n ⊕ Fin n) // σ ∈ bierSphere K}) :
    (bierSphereOrderIsoExtendedFace K σ).1.snd = σ.1.toRight := by rfl

/-- Inverse of `bierSphereOrderIsoExtendedFace` returns `toFinset`. -/
@[simp] theorem bierSphereOrderIsoExtendedFace_symm_apply
    (τ : {τ : BierExtendedFace K // τ ≠ ⊥}) :
    ((bierSphereOrderIsoExtendedFace K).symm τ).1 = τ.1.toFinset := by rfl

/-- If `2 ≤ n` and `τ.rest.card = 1`, then `τ ≠ ⊥`. -/
theorem BierExtendedFace.ne_bot_of_rest_card_eq_one (hn : 2 ≤ n) {τ : BierExtendedFace K}
    (hcard : τ.rest.card = 1) : τ ≠ ⊥ := fun h ↦ by
  rw [τ.eq_bot_iff_rest_eq_univ.mp h, Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- For `2 ≤ n` and proper `K`, facets of `bierSphere K` correspond to `τ` with
`τ.rest.card = 1`. -/
theorem maximal_toFinset_mem_bierSphere_iff (hK : IsProperComplex K) (hn : 2 ≤ n)
    (τ : BierExtendedFace K) :
    (τ.toFinset ∈ bierSphere K ∧ Maximal (· ∈ bierSphere K) τ.toFinset) ↔
      τ.rest.card = 1 := by
  have hsub {τ₁ τ₂ : BierExtendedFace K} : τ₁.toFinset ⊆ τ₂.toFinset ↔ τ₁ ≤ τ₂ := by
    rw [BierExtendedFace.toFinset_def, BierExtendedFace.toFinset_def, BierExtendedFace.le_iff]
    exact ⟨fun h ↦ ⟨by simpa using toLeft_subset_toLeft h, by simpa using toRight_subset_toRight h⟩,
      fun ⟨h1, h2⟩ ↦ Finset.disjSum_mono h1 h2⟩
  constructor
  · rintro ⟨_, hm⟩; have hp := Finset.card_pos.mpr (τ.rest_nonempty hK); by_contra hne
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < τ.rest.card)
    have ha' := τ.mem_rest_iff.mp ha; have hb' := τ.mem_rest_iff.mp hb
    by_cases hA : insert a τ.fst ∈ K
    · let τ' : BierExtendedFace K := ⟨insert a τ.fst, τ.snd,
        PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hA), τ.snd_mem,
        Finset.disjoint_insert_left.mpr ⟨ha'.2, τ.disjoint⟩⟩
      exact ha'.1 ((hsub.mp (hm.2 (τ'.toFinset_mem_bierSphere_iff.mpr fun h ↦
        Finset.insert_ne_empty a τ.fst (congrArg BierExtendedFace.fst h))
        (hsub.mpr ⟨Finset.subset_insert a τ.fst, Finset.Subset.rfl⟩))).1
        (Finset.mem_insert_self _ _))
    · have hbd : insert b τ.snd ∈ K.alexanderDual := by
        rw [PreAbstractSimplicialComplex.mem_alexanderDual_iff]
        refine ⟨Finset.insert_nonempty b τ.snd, fun hmem ↦ hA ?_⟩
        refine (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp (K.faceIdeal.lower
          (fun i hi ↦ ?_) hmem)).resolve_left (Finset.insert_ne_empty a τ.fst)
        simp only [Finset.mem_coe, Finset.mem_insert, mem_compl_iff, not_or] at hi ⊢
        exact hi.elim (fun h ↦ h ▸ ⟨hab, ha'.2⟩)
          fun h ↦ ⟨fun hbi ↦ hb'.1 (hbi ▸ h), Finset.disjoint_left.mp τ.disjoint h⟩
      let τ' : BierExtendedFace K := ⟨τ.fst, insert b τ.snd, τ.fst_mem,
        PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hbd),
        Finset.disjoint_insert_right.mpr ⟨hb'.1, τ.disjoint⟩⟩
      exact hb'.2 ((hsub.mp (hm.2 (τ'.toFinset_mem_bierSphere_iff.mpr fun h ↦
        Finset.insert_ne_empty b τ.snd (congrArg BierExtendedFace.snd h))
        (hsub.mpr ⟨Finset.Subset.rfl, Finset.subset_insert b τ.snd⟩))).2
        (Finset.mem_insert_self _ _))
  · intro hcard
    have hm := τ.toFinset_mem_bierSphere_iff.mpr (τ.ne_bot_of_rest_card_eq_one hn hcard)
    refine ⟨hm, hm, fun σ' hσ' hle_sub ↦ ?_⟩; obtain ⟨ν, hr⟩ := Finset.card_eq_one.mp hcard
    let τ' := (bierSphereOrderIsoExtendedFace K ⟨σ', hσ'⟩).1
    have hσ'eq : σ' = τ'.toFinset := by
      rw [BierExtendedFace.toFinset_def]; ext x; cases x <;> simp [τ']
    have hle : τ ≤ τ' := hsub.mp (hσ'eq ▸ hle_sub)
    have hsub_r : τ'.rest ⊆ {ν} := fun i hi ↦ hr ▸ τ.mem_rest_iff.mpr
      ⟨fun h ↦ (τ'.mem_rest_iff.mp hi).1 (hle.1 h), fun h ↦ (τ'.mem_rest_iff.mp hi).2 (hle.2 h)⟩
    obtain ⟨ν', hν'⟩ := τ'.rest_nonempty hK
    have hr' : τ'.rest = {ν} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(Finset.mem_singleton.mp (hsub_r hν')) ▸ hν', fun i hi ↦ Finset.mem_singleton.mp (hsub_r hi)⟩
    have hu : τ'.fst ∪ τ'.snd = τ.fst ∪ τ.snd :=
      compl_inj_iff.mp (by rw [← rest_eq_compl, ← rest_eq_compl, hr, hr'])
    have hb : τ' ≤ τ := ⟨fun i hi ↦ (Finset.mem_union.mp (hu ▸ Finset.mem_union_left _ hi)).elim
        id fun h ↦ absurd (hle.2 h) (Finset.disjoint_left.mp τ'.disjoint hi),
      fun i hi ↦ (Finset.mem_union.mp (hu ▸ Finset.mem_union_right _ hi)).elim
        (fun h ↦ absurd (hle.1 h) (Finset.disjoint_right.mp τ'.disjoint hi)) id⟩
    rw [hσ'eq, le_antisymm hb hle]

/-- Interval-pair characterization of singleton-`rest` extended Bier faces (`A ⊂ C = insert ν A`
with `A ∈ K.faceIdeal` and `C ∉ K`). -/
theorem BierExtendedFace.rest_card_eq_one_iff_interval (hK : IsProperComplex K)
    (τ : BierExtendedFace K) :
    τ.rest.card = 1 ↔
      ∃ ν : Fin n, ν ∉ τ.fst ∧ τ.snd = (insert ν τ.fst)ᶜ ∧ insert ν τ.fst ∉ K := by
  constructor
  · intro hc; obtain ⟨ν, hr⟩ := Finset.card_eq_one.mp hc
    have hν := τ.mem_rest_iff.mp (hr ▸ Finset.mem_singleton_self ν)
    have hsnd : τ.snd = (insert ν τ.fst)ᶜ := Finset.ext fun i ↦ by
      simp only [Finset.mem_compl, Finset.mem_insert, not_or]
      exact ⟨fun his ↦ ⟨fun h ↦ hν.2 (h ▸ his), fun h ↦ Finset.disjoint_left.mp τ.disjoint h his⟩,
        fun ⟨hn, hnot⟩ ↦ by_contra fun hns ↦
          hn (Finset.mem_singleton.mp (hr ▸ τ.mem_rest_iff.mpr ⟨hnot, hns⟩))⟩
    refine ⟨ν, hν.1, hsnd, fun hm ↦ ?_⟩
    have hs := (mem_dual_ideal_iff hK τ.snd).mp τ.snd_mem; rw [hsnd, compl_compl] at hs
    exact hs (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hm))
  · rintro ⟨ν, hν, hsnd, _⟩
    rw [show τ.rest = {ν} from Finset.ext fun i ↦ by
      simp only [BierExtendedFace.mem_rest_iff, hsnd, Finset.mem_compl, Finset.mem_insert,
        Finset.mem_singleton, not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right h1, fun h ↦ ⟨h ▸ hν, .inl h⟩⟩, Finset.card_singleton]

end ExtendedFace

/-! ### 2. Standard circuit and explicit cone-hull formula for `bierCone` -/

section ConeHull

/-- The standard circuit vectors sum to zero: `∑ i : Fin n, stdCircuit i = 0`. -/
theorem sum_stdCircuit {n : ℕ} : ∑ i : Fin n, stdCircuit i = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  exact Subtype.ext <| PiLp.ext fun j ↦ by
    simp [stdCircuit_apply, Finset.sum_sub_distrib, Nat.cast_ne_zero.mpr hn.ne']

/-- For `2 ≤ n`, every `stdCircuit i` is nonzero. -/
theorem stdCircuit_ne_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : stdCircuit i ≠ 0 := fun h ↦ by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega :
    0 < (Finset.univ.erase i : Finset (Fin n)).card)
  have h0 := congrArg (fun x : ConvexBody.zeroSumSubspace n ↦ x.1 j) h
  simp only [stdCircuit_apply, (Finset.mem_erase.mp hj).1, ↓reduceIte, zero_sub,
    ZeroMemClass.coe_zero, PiLp.zero_apply, neg_eq_zero, inv_eq_zero] at h0
  exact (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0) h0

/-- Coordinate formula for `circuitCombination stdCircuit lam`. -/
theorem circuitCombination_stdCircuit_apply {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    (circuitCombination stdCircuit lam).1 j = lam j - (n : ℝ)⁻¹ * ∑ i : Fin n, lam i := by
  rw [circuitCombination_apply, Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, stdCircuit_apply, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- For `1 ≤ n`, `stdCircuit` is a circuit (`IsCircuit stdCircuit`). -/
theorem isCircuit_stdCircuit {n : ℕ} (hn : 1 ≤ n) : IsCircuit (stdCircuit (n := n)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isCircuit_iff]
  refine ⟨hn, fun x ↦ ⟨fun j ↦ x.1 j, Subtype.ext <| PiLp.ext fun j ↦ ?_⟩, le_antisymm ?_ ?_⟩
  · rw [circuitCombination_stdCircuit_apply, ConvexBody.mem_zeroSumSubspace.mp x.2, mul_zero,
      sub_zero]
  · intro lam hl; rw [LinearMap.mem_ker] at hl
    have hc (j : Fin n) : lam j = (n : ℝ)⁻¹ * ∑ i : Fin n, lam i := sub_eq_zero.mp <| by
      have hj := congrArg (fun x : ConvexBody.zeroSumSubspace n ↦ x.1 j) hl
      rwa [circuitCombination_stdCircuit_apply] at hj
    exact Submodule.mem_span_singleton.mpr
      ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, lam i, funext fun j ↦ by simp [hc j]⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact Subtype.ext <| PiLp.ext fun j ↦ by rw [circuitCombination_stdCircuit_apply]; simp [hn0]

/-- Opposite facet barycenter identity:
`oppFacetBarycenter i = -((n - 1 : ℝ))⁻¹ • stdCircuit i`. -/
theorem oppFacetBarycenter_eq_neg_smul {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    oppFacetBarycenter i = -((n - 1 : ℝ))⁻¹ • stdCircuit i := by
  have _ := hn; rw [oppFacetBarycenter_def]
  rw [eq_neg_of_add_eq_zero_right ((Finset.add_sum_erase Finset.univ stdCircuit
    (Finset.mem_univ i)).trans sum_stdCircuit), smul_neg, neg_smul]

private lemma sum_disj_split {n : ℕ} {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    (f : Fin n → ConvexBody.zeroSumSubspace n) (hf : ∀ k ∈ (A₁ ∪ A₂)ᶜ, f k = 0) :
    (∑ i ∈ A₁, f i) + ∑ j ∈ A₂, f j = ∑ k : Fin n, f k := by
  rw [← Finset.sum_union hdisj, ← add_zero (∑ k ∈ A₁ ∪ A₂, f k),
    ← Finset.sum_eq_zero hf, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]

/-- Express any `x ∈ ConvexBody.zeroSumSubspace n` constant on `(A₁ ∪ A₂)ᶜ` via `±stdCircuit`. -/
theorem eq_sum_sub_smul_stdCircuit {n : ℕ} {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    {b₀ : Fin n} {x : ConvexBody.zeroSumSubspace n} (hx : ∀ b ∈ (A₁ ∪ A₂)ᶜ, x.1 b = x.1 b₀) :
    x = ∑ i ∈ A₁, (x.1 b₀ - x.1 i) • (-stdCircuit i) +
      ∑ j ∈ A₂, (x.1 j - x.1 b₀) • stdCircuit j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b₀.pos.ne'
  rw [Finset.sum_congr rfl fun i _ ↦ show (x.1 b₀ - x.1 i) • (-stdCircuit i) =
    (x.1 i - x.1 b₀) • stdCircuit i by rw [smul_neg, ← neg_smul, neg_sub],
    sum_disj_split hdisj (fun k ↦ (x.1 k - x.1 b₀) • stdCircuit k) fun b hb ↦ by
      rw [hx b hb, sub_self, zero_smul], ← circuitCombination_apply]
  apply Subtype.ext; ext k; rw [circuitCombination_stdCircuit_apply]
  have hsum : ∑ i : Fin n, (x.1 i - x.1 b₀) = -(n : ℝ) * x.1 b₀ := by
    simp [Finset.sum_sub_distrib, ConvexBody.mem_zeroSumSubspace.mp x.2]
  rw [hsum, neg_mul, mul_neg, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul, sub_neg_eq_add,
    sub_add_cancel]

/-- Explicit cone-hull formula for `bierCone τ` under `IsProperComplex K`. -/
theorem bierCone_eq_hull {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) (τ : BierExtendedFace K) :
    bierCone τ = PointedCone.hull ℝ
      (((fun i ↦ -stdCircuit i) '' (τ.fst : Set (Fin n))) ∪
        ((fun j ↦ stdCircuit j) '' (τ.snd : Set (Fin n)))) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [mem_bierCone_iff] at hx; obtain ⟨b₀, hb₀⟩ := τ.rest_nonempty hK
    have hr : ∀ b ∈ (τ.fst ∪ τ.snd)ᶜ, x.1 b = x.1 b₀ := fun b hb ↦
      le_antisymm (hx b b₀ (by simp [rest_eq_compl τ ▸ hb, hb₀]))
        (hx b₀ b (by simp [rest_eq_compl τ ▸ hb, hb₀]))
    rw [eq_sum_sub_smul_stdCircuit τ.disjoint (b₀ := b₀) hr]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i hi ↦ PointedCone.smul_mem _
        (sub_nonneg.mpr (hx i b₀ (by simp [hi, hb₀])))
        (PointedCone.subset_hull (.inl ⟨i, hi, rfl⟩)))
      (Submodule.sum_mem _ fun j hj ↦ PointedCone.smul_mem _
        (sub_nonneg.mpr (hx b₀ j (by simp [hb₀, hj])))
        (PointedCone.subset_hull (.inr ⟨j, hj, rfl⟩)))
  · rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;>
        (rw [SetLike.mem_coe, mem_bierCone_iff]; intro a b hab)
    · have hbi : b ≠ i := by
        rintro rfl; rcases (bierGenRel_iff τ).mp hab with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
        exacts [(τ.mem_rest_iff.mp hb).1 hi, (τ.mem_rest_iff.mp hb).1 hi,
          Finset.disjoint_left.mp τ.disjoint hi hb]
      simp only [Submodule.coe_neg, PiLp.neg_apply, stdCircuit_apply, hbi, ↓reduceIte, zero_sub,
        neg_neg]; split_ifs <;> linarith
    · have haj : a ≠ j := by
        rintro rfl; rcases (bierGenRel_iff τ).mp hab with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
        exacts [Finset.disjoint_left.mp τ.disjoint ha hj, (τ.mem_rest_iff.mp ha).2 hj,
          (τ.mem_rest_iff.mp ha).2 hj]
      simp only [stdCircuit_apply, haj, ↓reduceIte, zero_sub]; split_ifs <;> linarith

/-- Linear independence of `{-stdCircuit i | i ∈ A₁} ∪ {stdCircuit j | j ∈ A₂}` when
`A₁, A₂` are disjoint and `(A₁ ∪ A₂)ᶜ` is nonempty. -/
theorem linearIndependent_bierCone_gens {n : ℕ} {A₁ A₂ : Finset (Fin n)}
    (hdisj : Disjoint A₁ A₂) (hrest : (A₁ ∪ A₂)ᶜ.Nonempty) :
    LinearIndependent ℝ
      (Sum.elim (fun i : A₁ ↦ -stdCircuit i.1) (fun j : A₂ ↦ stdCircuit j.1)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hrest; have hn : 1 ≤ n := Nat.succ_le_of_lt b₀.pos
  rw [Fintype.linearIndependent_iff]; intro c hc
  let lam : Fin n → ℝ := fun k ↦ if hk1 : k ∈ A₁ then -c (.inl ⟨k, hk1⟩) else
    if hk2 : k ∈ A₂ then c (.inr ⟨k, hk2⟩) else 0
  have hcomb : circuitCombination stdCircuit lam = 0 := by
    rw [circuitCombination_apply, ← hc, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ i : A₁, c (.inl i) • (-stdCircuit i.1) = ∑ k ∈ A₁, lam k • stdCircuit k := by
      rw [← Finset.sum_coe_sort A₁ (fun k ↦ lam k • stdCircuit k)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [lam, i.2, smul_neg, neg_smul]
    have h2 : ∑ j : A₂, c (.inr j) • stdCircuit j.1 = ∑ k ∈ A₂, lam k • stdCircuit k := by
      rw [← Finset.sum_coe_sort A₂ (fun k ↦ lam k • stdCircuit k)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [lam, Finset.disjoint_right.mp hdisj j.2, j.2]
    rw [h1, h2]; exact (sum_disj_split hdisj _ fun k hk ↦ by
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hk; simp [lam, hk.1, hk.2]).symm
  have hker : lam ∈ LinearMap.ker (circuitCombination stdCircuit) := hcomb
  rw [(isCircuit_iff.mp (isCircuit_stdCircuit hn)).2.2, Submodule.mem_span_singleton] at hker
  obtain ⟨α, hα⟩ := hker; have ha (k : Fin n) : lam k = α := by simpa using (congrFun hα k).symm
  have hα0 : α = 0 := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hb₀
    simpa [lam, hb₀.1, hb₀.2] using (ha b₀).symm
  rintro (i | j)
  · simpa [lam, i.2, hα0] using ha i.1
  · simpa [lam, Finset.disjoint_right.mp hdisj j.2, j.2, hα0] using ha j.1

private lemma bierCone_gens_range {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (τ : BierExtendedFace K) :
    Set.range (Sum.elim (fun i : τ.fst ↦ -stdCircuit i.1) (fun j : τ.snd ↦ stdCircuit j.1)) =
      ((fun i ↦ -stdCircuit i) '' (τ.fst : Set (Fin n))) ∪
        ((fun j ↦ stdCircuit j) '' (τ.snd : Set (Fin n))) := by ext x; simp

/-- Every `bierCone τ` is finitely generated (`FG`). -/
theorem fg_bierCone {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (τ : BierExtendedFace K) : (bierCone τ).FG := by
  classical
  rw [bierCone_eq_hull hK τ]
  exact ⟨τ.fst.image (fun i ↦ -stdCircuit i) ∪ τ.snd.image stdCircuit, by
    simp [Finset.coe_union, Finset.coe_image]⟩

/-- Every `bierCone τ` is salient. -/
theorem salient_bierCone {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) (τ : BierExtendedFace K) :
    ((bierCone τ : PointedCone ℝ (ConvexBody.zeroSumSubspace n)) :
      ConvexCone ℝ (ConvexBody.zeroSumSubspace n)).Salient := by
  rw [bierCone_eq_hull hK τ, ← bierCone_gens_range τ]
  exact PointedCone.salient_hull_range
    (linearIndependent_bierCone_gens τ.disjoint (rest_eq_compl τ ▸ τ.rest_nonempty hK))

/-- Every `bierCone τ` is simplicial. -/
theorem isSimplicial_bierCone {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) (τ : BierExtendedFace K) : (bierCone τ).IsSimplicial := by
  rw [bierCone_eq_hull hK τ, ← bierCone_gens_range τ]
  exact PointedCone.IsSimplicial.hull (Set.finite_range _)
    (linearIndependent_bierCone_gens τ.disjoint
      (rest_eq_compl τ ▸ τ.rest_nonempty hK)).linearIndepOn_id

/-- Faces of `bierCone τ` are precisely `bierCone τ'` for `τ' ≤ τ`. -/
theorem isFaceOf_bierCone_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {τ : BierExtendedFace K}
    {F : PointedCone ℝ (ConvexBody.zeroSumSubspace n)} :
    F.IsFaceOf (bierCone τ) ↔ ∃ τ' ≤ τ, F = bierCone τ' := by
  classical
  let v := Sum.elim (fun i : τ.fst ↦ -stdCircuit i.1) (fun j : τ.snd ↦ stdCircuit j.1)
  have hli := linearIndependent_bierCone_gens τ.disjoint (rest_eq_compl τ ▸ τ.rest_nonempty hK)
  have hc : bierCone τ = PointedCone.hull ℝ (Set.range v) := by
    rw [bierCone_eq_hull hK τ, bierCone_gens_range τ]
  constructor
  · intro hF
    let A₁ := τ.fst.filter (-stdCircuit · ∈ F); let A₂ := τ.snd.filter (stdCircuit · ∈ F)
    have hA₁ := Finset.filter_subset (-stdCircuit · ∈ F) τ.fst
    have hA₂ := Finset.filter_subset (stdCircuit · ∈ F) τ.snd
    let τ' : BierExtendedFace K := ⟨A₁, A₂,
      K.faceIdeal.lower (Finset.coe_subset.mpr hA₁) τ.fst_mem,
      K.alexanderDual.faceIdeal.lower (Finset.coe_subset.mpr hA₂) τ.snd_mem,
      τ.disjoint.mono hA₁ hA₂⟩
    refine ⟨τ', ⟨hA₁, hA₂⟩, ?_⟩
    have hFeq : F = PointedCone.hull ℝ (v '' {p | v p ∈ F}) :=
      PointedCone.Face.eq_hull_image ⟨F, hF⟩ hc
    rw [hFeq, bierCone_eq_hull hK τ']; congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, A₁, A₂,
      Finset.mem_filter, τ', v]
    constructor
    · rintro ⟨i | j, hp, rfl⟩
      exacts [.inl ⟨i.1, ⟨i.2, hp⟩, rfl⟩, .inr ⟨j.1, ⟨j.2, hp⟩, rfl⟩]
    · rintro (⟨i, ⟨hi, hx⟩, rfl⟩ | ⟨j, ⟨hj, hx⟩, rfl⟩)
      exacts [⟨.inl ⟨i, hi⟩, hx, rfl⟩, ⟨.inr ⟨j, hj⟩, hx, rfl⟩]
  · rintro ⟨τ', hle, rfl⟩
    let A : Set (τ.fst ⊕ τ.snd) := {p | Sum.elim (·.1 ∈ τ'.fst) (·.1 ∈ τ'.snd) p}
    have himg : bierCone τ' = PointedCone.hull ℝ (v '' A) := by
      rw [bierCone_eq_hull hK τ']; congr 1; ext x
      simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, A, Set.mem_ofPred_eq, v]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        exacts [⟨.inl ⟨i, hle.1 hi⟩, hi, rfl⟩, ⟨.inr ⟨j, hle.2 hj⟩, hj, rfl⟩]
      · rintro ⟨i | j, hp, rfl⟩
        exacts [.inl ⟨i.1, hp, rfl⟩, .inr ⟨j.1, hp, rfl⟩]
    rw [himg]; exact PointedCone.isFaceOf_hull_image hli hc A

private lemma stdCircuit_mem_bierCone_imp {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) (τ : BierExtendedFace K) (s : Bool) {k : Fin n}
    (hk : (if s then stdCircuit k else -stdCircuit k) ∈ bierCone τ) :
    (if s then k ∈ τ.snd else k ∈ τ.fst) ∨
      ((if s then τ.snd = ∅ else τ.fst = ∅) ∧ τ.rest = {k} ∧
        (if s then τ.fst = {k}ᶜ else τ.snd = {k}ᶜ)) := by
  rw [mem_bierCone_iff] at hk
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
    by_cases hif : k ∈ τ.fst; · exact .inl hif
    have hs : ∀ a b, bierGenRel τ a b → b = k → a = k := fun a b hab hbk ↦ by
      have h := hk a b hab; subst hbk; by_contra hak; simp [stdCircuit_apply, hak] at h; linarith
    have his : k ∉ τ.snd := fun his ↦ by
      obtain ⟨b₀, hb₀⟩ := τ.rest_nonempty hK
      exact (τ.mem_rest_iff.mp hb₀).2
        (hs b₀ k ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hb₀, his⟩))) rfl ▸ his)
    have hir := τ.mem_rest_iff.mpr ⟨hif, his⟩
    have hf : τ.fst = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      hif (hs a k ((bierGenRel_iff τ).mpr (.inl ⟨ha, hir⟩)) rfl ▸ ha)
    have hr : τ.rest = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hir, fun b hb ↦
      hs b k ((bierGenRel_iff τ).mpr (.inr (.inl ⟨hb, hir⟩))) rfl⟩
    exact .inr ⟨hf, hr, compl_compl τ.snd ▸ congrArg compl
      (by rw [← hr, rest_eq_compl, hf, Finset.empty_union])⟩
  · simp only [↓reduceIte] at hk ⊢
    by_cases hjs : k ∈ τ.snd; · exact .inl hjs
    have hs : ∀ a b, bierGenRel τ a b → a = k → b = k := fun a b hab hak ↦ by
      have h := hk a b hab; subst hak; by_contra hbk; simp [stdCircuit_apply, hbk] at h; linarith
    have hjf : k ∉ τ.fst := fun hjf ↦ by
      obtain ⟨b₀, hb₀⟩ := τ.rest_nonempty hK
      exact (τ.mem_rest_iff.mp hb₀).1
        (hs k b₀ ((bierGenRel_iff τ).mpr (.inl ⟨hjf, hb₀⟩)) rfl ▸ hjf)
    have hjr := τ.mem_rest_iff.mpr ⟨hjf, hjs⟩
    have hsnd : τ.snd = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦
      hjs (hs k b ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hjr, hb⟩))) rfl ▸ hb)
    have hr : τ.rest = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hjr, fun b hb ↦
      hs k b ((bierGenRel_iff τ).mpr (.inr (.inl ⟨hjr, hb⟩))) rfl⟩
    exact .inr ⟨hsnd, hr, compl_compl τ.fst ▸ congrArg compl
      (by rw [← hr, rest_eq_compl, hsnd, Finset.union_empty])⟩

/-- Cone-inclusion order isomorphism: `bierCone τ₁ ≤ bierCone τ₂ ↔ τ₁ ≤ τ₂`. -/
theorem bierCone_le_bierCone_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {τ₁ τ₂ : BierExtendedFace K} :
    bierCone τ₁ ≤ bierCone τ₂ ↔ τ₁ ≤ τ₂ := by
  refine ⟨fun hle ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun hle ↦ ?_⟩
  · have him : -stdCircuit i ∈ bierCone τ₂ :=
      hle (by rw [bierCone_eq_hull hK τ₁]; exact PointedCone.subset_hull (.inl ⟨i, hi, rfl⟩))
    rcases stdCircuit_mem_bierCone_imp hK τ₂ false him with h | ⟨_, _, hsnd⟩
    · exact h
    · have hs := (mem_dual_ideal_iff hK τ₂.snd).mp τ₂.snd_mem; rw [hsnd, compl_compl] at hs
      exact absurd (K.faceIdeal.lower (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hi))
        τ₁.fst_mem) hs
  · have hjm : stdCircuit j ∈ bierCone τ₂ :=
      hle (by rw [bierCone_eq_hull hK τ₁]; exact PointedCone.subset_hull (.inr ⟨j, hj, rfl⟩))
    rcases stdCircuit_mem_bierCone_imp hK τ₂ true hjm with h | ⟨_, _, hfst⟩
    · exact h
    · have hjs := (mem_dual_ideal_iff hK {j}).mp (K.alexanderDual.faceIdeal.lower
        (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hj)) τ₁.snd_mem)
      rw [← hfst] at hjs; exact absurd τ₂.fst_mem hjs
  · rw [bierCone_eq_hull hK τ₁, bierCone_eq_hull hK τ₂]
    exact Submodule.span_mono (Set.union_subset_union
      (Set.image_mono (Finset.coe_subset.mpr hle.1))
      (Set.image_mono (Finset.coe_subset.mpr hle.2)))

/-- Injectivity of `bierCone` under `IsProperComplex K`. -/
theorem bierCone_inj {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {τ₁ τ₂ : BierExtendedFace K} : bierCone τ₁ = bierCone τ₂ ↔ τ₁ = τ₂ := by
  simp only [le_antisymm_iff, bierCone_le_bierCone_iff hK]

end ConeHull

end Papers.arxiv_2108_00618
