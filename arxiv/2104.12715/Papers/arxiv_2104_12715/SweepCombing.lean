module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold, Christian Kondor,
   "Topological invariants of sorting networks", arXiv:2104.12715,
   https://arxiv.org/abs/2104.12715, DOI: https://doi.org/10.2140/involve.2022.15.39. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12715.SharpTheorem2

import Mathlib.Tactic.Group

/-!
# Top-Strand Sweep Decomposition & Pure Braid Combing Helpers (`arXiv:2104.12715`, Section 4.4)

This module develops the inductive infrastructure used in `GeneralTriviality.lean` to prove
Lemma 2 (`lm:path`) and Headline Theorem 3 (`thm:main`) for arbitrary strand counts `n : ℕ`:

1. `pureLastHom_eq_one_of_fixes_conj_last`: via a Magnus-style semidirect-product representation on
   `FreeGroup (Fin (m + 1))`, if `pureLastHom (m + 1) u` fixes a conjugate `v * x_last * v⁻¹` under
   `artinRep (m + 2)`, then `u = 1`.
2. `exists_sweep_commEquiv`: every sorting network `S ∈ sort(m + 2)` is commutation-equivalent
   (`IsCommutationEquiv`) to a top-strand sweep decomposition
   `P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ` with
   `P ++ Q ∈ sort(m + 1)`.
3. `diffTriples_sub_of_sweepForm`, `diffTriples_last_iff_of_sweepForm`,
   `killLastHom_artinRep_sweepForm`, and `artinRep_sweepForm_of_zero`: exact formulas relating
   `diffTriples` and the Artin free-group action on `m + 2` strands to the `m + 1`-strand
   subnetwork `P ++ Q`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section MagnusFixedConjugate

private abbrev MBase (n : ℕ) := FreeGroup (Fin n) → Multiplicative ℤ

private def mAct (n : ℕ) : FreeGroup (Fin n) →* MulAut (MBase n) where
  toFun g :=
    { toFun f h := f (g⁻¹ * h)
      invFun f h := f (g * h)
      left_inv f := by ext h; simp
      right_inv f := by ext h; simp
      map_mul' _ _ := rfl }
  map_one' := by ext f h; simp
  map_mul' g₁ g₂ := by ext f h; simp [mul_assoc]

private abbrev MWreath (n : ℕ) := MBase n ⋊[mAct n] FreeGroup (Fin n)

private def mDelta {n : ℕ} (u : FreeGroup (Fin n)) : MBase n :=
  fun h ↦ if h = u then Multiplicative.ofAdd 1 else 1

private lemma mDelta_injective {n : ℕ} : Function.Injective (mDelta (n := n)) := by
  classical
  intro u v huv
  have hu := congrFun huv u
  simp only [mDelta, ↓reduceIte] at hu
  split_ifs at hu with h
  · exact h
  · exfalso
    have h0 := congrArg Multiplicative.toAdd hu
    simp at h0

private lemma mAct_mDelta {n : ℕ} (g u : FreeGroup (Fin n)) :
    mAct n g (mDelta u) = mDelta (g * u) := by
  ext h
  simp only [mAct, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    mDelta, inv_mul_eq_iff_eq_mul]

private def mProj (n : ℕ) : FreeGroup (Fin (n + 1)) →* MWreath n :=
  FreeGroup.lift (Fin.lastCases (SemidirectProduct.inl (mDelta 1))
    fun k ↦ SemidirectProduct.inr (FreeGroup.of k))

private lemma mProj_map_castSucc {n : ℕ} (w : FreeGroup (Fin n)) :
    mProj n (FreeGroup.map Fin.castSucc w) = SemidirectProduct.inr w := by
  suffices (mProj n).comp (FreeGroup.map Fin.castSucc) = SemidirectProduct.inr from
    DFunLike.congr_fun this w
  refine FreeGroup.ext_hom _ _ fun k ↦ ?_
  simp [mProj]

private def mMapAut {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    MWreath n →* MWreath n where
  toFun x := ⟨fun h ↦ x.left (φ.symm h), φ x.right⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ (map_mul φ x.right y.right)
    funext h
    have harg : x.right⁻¹ * φ.symm h = φ.symm ((φ x.right)⁻¹ * h) := by
      rw [map_mul, map_inv, MulEquiv.symm_apply_apply]
    change x.left (φ.symm h) * y.left (x.right⁻¹ * φ.symm h) =
      x.left (φ.symm h) * y.left (φ.symm ((φ x.right)⁻¹ * h))
    rw [harg]

private lemma mMapAut_inl_delta {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (u : FreeGroup (Fin n)) :
    mMapAut φ (SemidirectProduct.inl (mDelta u)) = SemidirectProduct.inl (mDelta (φ u)) := by
  refine SemidirectProduct.ext ?_ (by simp [mMapAut])
  funext h
  simp only [mMapAut, MonoidHom.coe_mk, OneHom.coe_mk, SemidirectProduct.left_inl,
    mDelta, MulEquiv.symm_apply_eq]

private lemma mProj_artinRep_castSuccHom {n : ℕ} (b : BraidGroup n)
    (z : FreeGroup (Fin (n + 1))) :
    mProj n (artinRep (n + 1) (castSuccHom n b) z) = mMapAut (artinRep n b) (mProj n z) := by
  suffices (mProj n).comp (artinRep (n + 1) (castSuccHom n b)).toMonoidHom =
      (mMapAut (artinRep n b)).comp (mProj n) from
    DFunLike.congr_fun this z
  refine FreeGroup.ext_hom _ _ fun k ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [mProj, mMapAut_inl_delta]
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    change mProj n
      (artinRep (n + 1) (castSuccHom n b) (FreeGroup.map Fin.castSucc (FreeGroup.of j))) =
      mMapAut (artinRep n b) (mProj n (FreeGroup.map Fin.castSucc (FreeGroup.of j)))
    rw [artinRep_castSuccHom_map_castSucc, mProj_map_castSucc, mProj_map_castSucc]
    refine SemidirectProduct.ext ?_ (by simp [mMapAut])
    funext h
    simp [mMapAut]

private lemma exists_mEnd_pureLastHom (m : ℕ) (w : FreeGroup (Fin (m + 1))) :
    ∃ E : MWreath (m + 1) →* MWreath (m + 1),
      (∀ z : FreeGroup (Fin (m + 2)),
        mProj (m + 1) (artinRep (m + 2) (pureLastHom (m + 1) w) z) = E (mProj (m + 1) z)) ∧
      (∀ u : FreeGroup (Fin (m + 1)),
        E (SemidirectProduct.inl (mDelta u)) =
          SemidirectProduct.inl (mDelta (u * w⁻¹))) := by
  let y : FreeGroup (Fin (m + 1)) := FreeGroup.of (Fin.last m)
  let s_top : Fin ((m + 2) - 1) := ⟨m, Nat.lt_succ_self m⟩
  have hconj_inl : ∀ (v : MWreath (m + 1)) (f : MBase (m + 1)),
      v * SemidirectProduct.inl f * v⁻¹ =
        SemidirectProduct.inl (mAct (m + 1) v.right f) := by
    intro v f
    refine SemidirectProduct.ext ?_ (by simp)
    funext h
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.mul_right, mul_one,
      SemidirectProduct.inv_left, map_inv, MulAut.inv_def, Pi.mul_apply]
    have hcancel : mAct (m + 1) v.right ((mAct (m + 1) v.right).symm v.left) = v.left :=
      MulEquiv.apply_symm_apply _ _
    rw [hcancel, Pi.inv_apply, mul_comm (v.left h) _, mul_inv_cancel_right]
  let μPos : MBase (m + 1) →* MWreath (m + 1) :=
    SemidirectProduct.inl.comp
      { toFun := fun f h ↦ f (h * y⁻¹), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let τPos : FreeGroup (Fin (m + 1)) →* MWreath (m + 1) :=
    FreeGroup.lift fun k ↦
      if k = Fin.last m then ⟨mDelta y * (mDelta (y ^ 2))⁻¹, y⟩
      else SemidirectProduct.inr (FreeGroup.of k)
  have hτPos_right : ∀ g : FreeGroup (Fin (m + 1)), (τPos g).right = g := by
    suffices SemidirectProduct.rightHom.comp τPos = MonoidHom.id _ from
      fun g ↦ DFunLike.congr_fun this g
    refine FreeGroup.ext_hom _ _ fun k ↦ ?_
    by_cases hk : k = Fin.last m <;> simp [τPos, hk, y]
  let SPos : MWreath (m + 1) →* MWreath (m + 1) :=
    SemidirectProduct.lift μPos τPos fun g ↦ by
      refine MonoidHom.ext fun f ↦ ?_
      change μPos (mAct (m + 1) g f) = τPos g * μPos f * (τPos g)⁻¹
      dsimp only [μPos, MonoidHom.comp_apply]
      rw [hconj_inl, hτPos_right]
      congr 1; funext h; simp [mAct, mul_assoc]
  have hSPos_delta : ∀ u : FreeGroup (Fin (m + 1)),
      SPos (SemidirectProduct.inl (mDelta u)) = SemidirectProduct.inl (mDelta (u * y)) := by
    intro u
    rw [SemidirectProduct.lift_inl]
    refine SemidirectProduct.ext ?_ (by simp [μPos])
    funext h
    simp only [μPos, MonoidHom.comp_apply, SemidirectProduct.left_inl, MonoidHom.coe_mk,
      OneHom.coe_mk, mDelta, mul_inv_eq_iff_eq_mul]
  have hSPos_inter : ∀ z : FreeGroup (Fin (m + 2)),
      mProj (m + 1) (artinRep (m + 2) (sigma s_top ^ 2) z) = SPos (mProj (m + 1) z) := by
    suffices (mProj (m + 1)).comp (artinRep (m + 2) (sigma s_top ^ 2)).toMonoidHom =
        SPos.comp (mProj (m + 1)) from
      fun z ↦ DFunLike.congr_fun this z
    refine FreeGroup.ext_hom _ _ fun j ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, sq, map_mul, MulAut.mul_apply]
    have hR : Fin.last (m + 1) = strandSucc s_top := Fin.ext (by simp [s_top])
    have hL : (Fin.last m).castSucc = strand s_top := Fin.ext (by simp [s_top])
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hR, artinRep_sigma_strandSucc, ← hL, hL, artinRep_sigma_strand, ← hL, ← hR]
      simp only [mProj, FreeGroup.lift_apply_of, Fin.lastCases_last, Fin.lastCases_castSucc,
        map_mul, map_inv, hSPos_delta, one_mul, hconj_inl, SemidirectProduct.right_inr,
        mAct_mDelta, mul_one, y]
    · by_cases hi : i = Fin.last m
      · subst hi
        rw [hL, artinRep_sigma_strand]
        simp only [map_mul, map_inv, artinRep_sigma_strand, artinRep_sigma_strandSucc]
        rw [← hL, ← hR]
        simp only [mProj, FreeGroup.lift_apply_of, Fin.lastCases_last, Fin.lastCases_castSucc,
          SPos, SemidirectProduct.lift_inr, τPos, ↓reduceIte]
        refine SemidirectProduct.ext ?_ (by simp [mul_assoc, y])
        funext h; simp [mAct_mDelta, sq, mul_assoc, y]
      · have h1 : i.castSucc ≠ strand s_top := fun h ↦
          hi (Fin.ext (by have hv := congrArg Fin.val h; simpa [s_top] using hv))
        have h2 : i.castSucc ≠ strandSucc s_top := fun h ↦ by
          have hv := congrArg Fin.val h; simp [s_top] at hv; have := i.2; omega
        rw [artinRep_sigma_of_ne s_top h1 h2, artinRep_sigma_of_ne s_top h1 h2]
        simp [mProj, SPos, τPos, hi]
  let μNeg : MBase (m + 1) →* MWreath (m + 1) :=
    SemidirectProduct.inl.comp
      { toFun := fun f h ↦ f (h * y), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let τNeg : FreeGroup (Fin (m + 1)) →* MWreath (m + 1) :=
    FreeGroup.lift fun k ↦
      if k = Fin.last m then ⟨(mDelta 1)⁻¹ * mDelta y, y⟩
      else SemidirectProduct.inr (FreeGroup.of k)
  have hτNeg_right : ∀ g : FreeGroup (Fin (m + 1)), (τNeg g).right = g := by
    suffices SemidirectProduct.rightHom.comp τNeg = MonoidHom.id _ from
      fun g ↦ DFunLike.congr_fun this g
    refine FreeGroup.ext_hom _ _ fun k ↦ ?_
    by_cases hk : k = Fin.last m <;> simp [τNeg, hk, y]
  let SNeg : MWreath (m + 1) →* MWreath (m + 1) :=
    SemidirectProduct.lift μNeg τNeg fun g ↦ by
      refine MonoidHom.ext fun f ↦ ?_
      change μNeg (mAct (m + 1) g f) = τNeg g * μNeg f * (τNeg g)⁻¹
      dsimp only [μNeg, MonoidHom.comp_apply]
      rw [hconj_inl, hτNeg_right]
      congr 1; funext h; simp [mAct, mul_assoc]
  have hSNeg_delta : ∀ u : FreeGroup (Fin (m + 1)),
      SNeg (SemidirectProduct.inl (mDelta u)) = SemidirectProduct.inl (mDelta (u * y⁻¹)) := by
    intro u
    rw [SemidirectProduct.lift_inl]
    refine SemidirectProduct.ext ?_ (by simp [μNeg])
    funext h
    have hiff : h * y = u ↔ h = u * y⁻¹ :=
      ⟨fun hh ↦ by rw [← hh]; group, fun hh ↦ by rw [hh]; group⟩
    simp only [μNeg, MonoidHom.comp_apply, SemidirectProduct.left_inl, MonoidHom.coe_mk,
      OneHom.coe_mk, mDelta, hiff]
  have hSNeg_inter : ∀ z : FreeGroup (Fin (m + 2)),
      mProj (m + 1) (artinRep (m + 2) ((sigma s_top)⁻¹ ^ 2) z) = SNeg (mProj (m + 1) z) := by
    suffices (mProj (m + 1)).comp (artinRep (m + 2) ((sigma s_top)⁻¹ ^ 2)).toMonoidHom =
        SNeg.comp (mProj (m + 1)) from
      fun z ↦ DFunLike.congr_fun this z
    refine FreeGroup.ext_hom _ _ fun j ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, sq, map_mul, MulAut.mul_apply]
    have hR : Fin.last (m + 1) = strandSucc s_top := Fin.ext (by simp [s_top])
    have hL : (Fin.last m).castSucc = strand s_top := Fin.ext (by simp [s_top])
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hR, artinRep_inv_sigma_strandSucc]
      simp only [MulEquiv.map_mul, MulEquiv.map_inv]
      rw [artinRep_inv_sigma_strandSucc, artinRep_inv_sigma_strand, ← hL, ← hR]
      simp only [mProj, FreeGroup.lift_apply_of, Fin.lastCases_last, Fin.lastCases_castSucc,
        map_mul, map_inv, hSNeg_delta, one_mul, y]
      let v0 : MWreath (m + 1) := SemidirectProduct.inr (FreeGroup.of (Fin.last m))
      let d0 : MWreath (m + 1) := SemidirectProduct.inl (mDelta 1)
      change (d0⁻¹ * v0 * d0)⁻¹ * d0 * (d0⁻¹ * v0 * d0) =
        SemidirectProduct.inl (mDelta (FreeGroup.of (Fin.last m))⁻¹)
      have hgrp : (d0⁻¹ * v0 * d0)⁻¹ * d0 * (d0⁻¹ * v0 * d0) = d0⁻¹ * (v0⁻¹ * d0 * v0) * d0 := by
        group
      have hv0 : v0⁻¹ * d0 * v0 = SemidirectProduct.inl (mDelta (FreeGroup.of (Fin.last m))⁻¹) := by
        have hc := hconj_inl v0⁻¹ (mDelta 1)
        simpa only [v0, inv_inv, SemidirectProduct.inv_right, SemidirectProduct.right_inr,
          mAct_mDelta, mul_one] using hc
      rw [hgrp, hv0]
      simp only [d0, ← map_inv, ← map_mul]
      congr 1; funext h
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [mul_comm (mDelta 1 h)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    · by_cases hi : i = Fin.last m
      · subst hi
        rw [hL, artinRep_inv_sigma_strand, artinRep_inv_sigma_strandSucc, ← hL, ← hR]
        simp only [mProj, FreeGroup.lift_apply_of, Fin.lastCases_last, Fin.lastCases_castSucc,
          map_mul, map_inv, SNeg, SemidirectProduct.lift_inr, τNeg, ↓reduceIte]
        refine SemidirectProduct.ext ?_ (by simp [y])
        funext h; simp [← map_inv, mAct_mDelta, y]
      · have h1 : i.castSucc ≠ strand s_top := fun h ↦
          hi (Fin.ext (by have hv := congrArg Fin.val h; simpa [s_top] using hv))
        have h2 : i.castSucc ≠ strandSucc s_top := fun h ↦ by
          have hv := congrArg Fin.val h; simp [s_top] at hv; have := i.2; omega
        rw [artinRep_inv_sigma_of_ne s_top h1 h2, artinRep_inv_sigma_of_ne s_top h1 h2]
        simp [mProj, SNeg, τNeg, hi]
  induction w using FreeGroup.induction_on with
  | one => exact ⟨MonoidHom.id _, fun z ↦ by simp, fun u ↦ by simp⟩
  | of k =>
    obtain ⟨gk, hgk_y, hck⟩ := exists_conj_pureLastGen_succ k
    refine ⟨(mMapAut (artinRep (m + 1) gk)).comp
      (SNeg.comp (mMapAut (artinRep (m + 1) gk⁻¹))), ?_, ?_⟩
    · intro z
      rw [pureLastHom_of, hck, ← map_inv (castSuccHom (m + 1))]
      simp only [map_mul, MulAut.mul_apply, MonoidHom.comp_apply]
      rw [mProj_artinRep_castSuccHom, hSNeg_inter, mProj_artinRep_castSuccHom]
    · intro u
      simp only [MonoidHom.comp_apply, mMapAut_inl_delta, hSNeg_delta, map_mul,
        map_inv, hgk_y, y]
      congr 3
      rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
  | inv_of k _ =>
    obtain ⟨gk, hgk_y, hck⟩ := exists_conj_pureLastGen_succ k
    have hck_inv : (pureLastGen k)⁻¹ =
        castSuccHom (m + 1) gk * (sigma s_top ^ 2) * (castSuccHom (m + 1) gk)⁻¹ := by
      rw [hck, sq, sq]
      change (castSuccHom (m + 1) gk * ((sigma s_top)⁻¹ * (sigma s_top)⁻¹) *
          (castSuccHom (m + 1) gk)⁻¹)⁻¹ =
        castSuccHom (m + 1) gk * (sigma s_top * sigma s_top) * (castSuccHom (m + 1) gk)⁻¹
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    refine ⟨(mMapAut (artinRep (m + 1) gk)).comp
      (SPos.comp (mMapAut (artinRep (m + 1) gk⁻¹))), ?_, ?_⟩
    · intro z
      rw [map_inv, pureLastHom_of, hck_inv, ← map_inv (castSuccHom (m + 1))]
      simp only [map_mul, MulAut.mul_apply, MonoidHom.comp_apply]
      rw [mProj_artinRep_castSuccHom, hSPos_inter, mProj_artinRep_castSuccHom]
    · intro u
      simp only [MonoidHom.comp_apply, mMapAut_inl_delta, hSPos_delta, map_mul,
        inv_inv, hgk_y, y]
      congr 3
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  | mul w₁ w₂ ih₁ ih₂ =>
    obtain ⟨E₁, hE₁_int, hE₁_del⟩ := ih₁
    obtain ⟨E₂, hE₂_int, hE₂_del⟩ := ih₂
    refine ⟨E₁.comp E₂, ?_, ?_⟩
    · intro z
      simp only [map_mul, MulAut.mul_apply, MonoidHom.comp_apply]
      rw [hE₁_int, hE₂_int]
    · intro u
      simp only [MonoidHom.comp_apply, hE₂_del, hE₁_del, mul_inv_rev, mul_assoc]

/-- If `pureLastHom (m + 1) u` fixes `map castSucc v * of (last (m + 1)) * (map castSucc v)⁻¹`
under `artinRep (m + 2)`, then `u = 1`. -/
theorem pureLastHom_eq_one_of_fixes_conj_last {m : ℕ} (u v : FreeGroup (Fin (m + 1)))
    (hfix : artinRep (m + 2) (pureLastHom (m + 1) u)
        (FreeGroup.map Fin.castSucc v * FreeGroup.of (Fin.last (m + 1)) *
          (FreeGroup.map Fin.castSucc v)⁻¹) =
      FreeGroup.map Fin.castSucc v * FreeGroup.of (Fin.last (m + 1)) *
        (FreeGroup.map Fin.castSucc v)⁻¹) :
    u = 1 := by
  obtain ⟨E, hE_int, hE_del⟩ := exists_mEnd_pureLastHom m u
  have hproj := congrArg (mProj (m + 1)) hfix
  rw [hE_int] at hproj
  have hz : mProj (m + 1)
      (FreeGroup.map Fin.castSucc v * FreeGroup.of (Fin.last (m + 1)) *
        (FreeGroup.map Fin.castSucc v)⁻¹) =
      SemidirectProduct.inl (mDelta v) := by
    have hlast : mProj (m + 1) (FreeGroup.of (Fin.last (m + 1))) =
        SemidirectProduct.inl (mDelta 1) := by simp [mProj]
    rw [map_mul, map_mul, map_inv, mProj_map_castSucc, hlast]
    refine SemidirectProduct.ext ?_ (by simp)
    funext h
    have hl0 : (SemidirectProduct.inr v : MWreath (m + 1)).left = 1 := rfl
    have hr0 : (SemidirectProduct.inr v : MWreath (m + 1)).right = v := rfl
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.mul_right, mul_one,
      SemidirectProduct.inv_left, map_inv, MulAut.inv_def, Pi.mul_apply,
      hl0, hr0, mAct_mDelta]
    simp
  rw [hz, hE_del] at hproj
  have heq : v * u⁻¹ = v := mDelta_injective (congrArg SemidirectProduct.left hproj)
  have huinv : u⁻¹ = 1 := mul_left_cancel (heq.trans (mul_one v).symm)
  exact inv_eq_one.mp huinv

end MagnusFixedConjugate

section SweepDecompositionAndArtin

/-- Stepwise signature induced on a word `w` by a pair-indexed sign table `τ`. -/
def netSig {n : ℕ} (w : List (Fin (n - 1))) (τ : Fin n → Fin n → Sign)
    (k : Fin w.length) : Sign :=
  τ (crossingPair w k).1 (crossingPair w k).2

@[simp]
theorem netSig_apply {n : ℕ} (w : List (Fin (n - 1))) (τ : Fin n → Fin n → Sign)
    (k : Fin w.length) :
    netSig w τ k = τ (crossingPair w k).1 (crossingPair w k).2 := rfl

/-- Braid word of `w` signed according to a pair-indexed sign table `τ`. -/
def pairSignedWord {n : ℕ} (w : List (Fin (n - 1))) (τ : Fin n → Fin n → Sign) :
    BraidGroup n :=
  signedBraidWord w (netSig w τ)

theorem pairSignedWord_def {n : ℕ} (w : List (Fin (n - 1))) (τ : Fin n → Fin n → Sign) :
    pairSignedWord w τ = signedBraidWord w (netSig w τ) := rfl

/-- Predicate that `(i, j, k)` has alternating signs `(+-+)` or `(-+-)` under `τ`. -/
def IsAltTriple {n : ℕ} (τ : Fin n → Fin n → Sign) (i j k : Fin n) : Prop :=
  (τ i j = .pos ∧ τ i k = .neg ∧ τ j k = .pos) ∨
    (τ i j = .neg ∧ τ i k = .pos ∧ τ j k = .neg)

theorem IsAltTriple_iff {n : ℕ} (τ : Fin n → Fin n → Sign) (i j k : Fin n) :
    IsAltTriple τ i j k ↔
      (τ i j = .pos ∧ τ i k = .neg ∧ τ j k = .pos) ∨
        (τ i j = .neg ∧ τ i k = .pos ∧ τ j k = .neg) := Iff.rfl

@[simp]
theorem signedBraidWord_nil {n : ℕ} (σ : Fin ([] : List (Fin (n - 1))).length → Sign) :
    signedBraidWord ([] : List (Fin (n - 1))) σ = 1 := by
  simp [signedBraidWord_def]

theorem signedBraidWord_cons_eq {n : ℕ} (g : Fin (n - 1)) (rest : List (Fin (n - 1)))
    (σ : Fin (g :: rest).length → Sign) :
    signedBraidWord (g :: rest) σ =
      sigma g ^ (σ ⟨0, by simp⟩).toInt *
        signedBraidWord rest (fun k ↦ σ k.succ) := by
  have happ := signedBraidWord_append (n := n) [g] rest σ
  have h1 : signedBraidWord (n := n) [g]
      (fun k ↦ σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩) =
      sigma g ^ (σ ⟨0, by simp⟩).toInt := by
    simp [signedBraidWord_def, List.finRange_succ, List.finRange_zero]
  dsimp only [List.singleton_append] at happ
  rw [h1] at happ
  refine happ.trans (congrArg (sigma g ^ (σ ⟨0, by simp⟩).toInt * ·)
    (congrArg (signedBraidWord rest) ?_))
  ext k; congr 1; ext; simp [Nat.add_comm]

/-- Descending sweep `[⟨r - 1⟩, ⟨r - 2⟩, …, ⟨0⟩]` of the top strand across `r` strands. -/
def topDescSweep (m : ℕ) : (r : ℕ) → r ≤ m + 1 → List (Fin (m + 1))
  | 0, _ => []
  | r + 1, hr => ⟨r, by omega⟩ :: topDescSweep m r (by omega)

@[simp]
theorem length_topDescSweep (m r : ℕ) (hr : r ≤ m + 1) :
    (topDescSweep m r hr).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [topDescSweep, ih]

private lemma mem_topDescSweep_lt {m r : ℕ} {hr : r ≤ m + 1} {x : Fin (m + 1)}
    (hx : x ∈ topDescSweep m r hr) : x.1 < r := by
  induction r with
  | zero => simp [topDescSweep] at hx
  | succ r ih =>
    simp only [topDescSweep, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact Nat.lt_succ_self r
    · exact Nat.lt_succ_of_lt (ih hmem)

private lemma comm_elem_past_list {n : ℕ} (g : Fin (n - 1)) (l : List (Fin (n - 1)))
    (hfar : ∀ x ∈ l, g.1 + 2 ≤ x.1 ∨ x.1 + 2 ≤ g.1) :
    IsCommutationEquiv (n := n) (g :: l) (l ++ [g]) := by
  induction l with
  | nil => exact Relation.ReflTransGen.refl
  | cons a t ih =>
    have hga := hfar a List.mem_cons_self
    have hstep1 : IsCommutationStep (n := n) (g :: a :: t) (a :: g :: t) :=
      IsCommutationStep.swap [] t g a hga
    have hrest : IsCommutationEquiv (n := n) (a :: g :: t) (a :: (t ++ [g])) :=
      isCommutationEquiv_append_left [a] (ih fun x hx ↦ hfar x (List.mem_cons_of_mem _ hx))
    exact Relation.ReflTransGen.head hstep1 hrest

private lemma wordPerm_topDescSweep (m r : ℕ) (hr : r ≤ m + 1) (y : Fin (m + 2)) :
    wordPerm (n := m + 2) (topDescSweep m r hr) y =
      if y.1 = 0 then ⟨r, by omega⟩
      else if y.1 ≤ r then ⟨y.1 - 1, by omega⟩
      else y := by
  induction r with
  | zero =>
    simp only [topDescSweep]
    rw [wordPerm_nil (m + 2)]
    simp only [Equiv.Perm.one_apply]
    split_ifs with h0 hle
    · ext; exact h0
    · omega
    · rfl
  | succ r ih =>
    simp only [topDescSweep]
    rw [wordPerm_cons (n := m + 2), Equiv.Perm.mul_apply, ih (by omega), transposition_eq_swap]
    have hs : (strand (n := m + 2) ⟨r, by omega⟩).1 = r := val_strand _
    have hss : (strandSucc (n := m + 2) ⟨r, by omega⟩).1 = r + 1 := val_strandSucc _
    by_cases hy0 : y.1 = 0
    · simp only [hy0, ↓reduceIte]
      have heq : (⟨r, by omega⟩ : Fin (m + 2)) = strand (n := m + 2) ⟨r, by omega⟩ :=
        Fin.ext hs.symm
      rw [heq, Equiv.swap_apply_left]; ext; exact hss
    · simp only [hy0, ↓reduceIte]
      by_cases hle_r : y.1 ≤ r
      · have hle_succ : y.1 ≤ r + 1 := by omega
        simp only [hle_r, hle_succ, ↓reduceIte]
        have h1 : (⟨y.1 - 1, by omega⟩ : Fin (m + 2)) ≠ strand (n := m + 2) ⟨r, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; rw [hs] at hv; omega
        have h2 : (⟨y.1 - 1, by omega⟩ : Fin (m + 2)) ≠
            strandSucc (n := m + 2) ⟨r, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; rw [hss] at hv; omega
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      · by_cases hy_eq : y.1 = r + 1
        · have hle_succ : y.1 ≤ r + 1 := by omega
          simp only [hle_r, hle_succ, ↓reduceIte]
          have hy_ss : y = strandSucc (n := m + 2) ⟨r, by omega⟩ :=
            Fin.ext (hy_eq.trans hss.symm)
          rw [hy_ss, Equiv.swap_apply_right]; ext; dsimp only; rw [hs, hss]; omega
        · have hnot_succ : ¬ (y.1 ≤ r + 1) := by omega
          simp only [hle_r, hnot_succ, ↓reduceIte]
          have h1 : y ≠ strand (n := m + 2) ⟨r, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; rw [hs] at hv; omega
          have h2 : y ≠ strandSucc (n := m + 2) ⟨r, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; rw [hss] at hv; omega
          exact Equiv.swap_apply_of_ne_of_ne h1 h2

private lemma wordPerm_map_castSucc_apply {m : ℕ} (P : List (Fin m)) (y : Fin (m + 2)) :
    wordPerm (n := m + 2) (P.map Fin.castSucc) y =
      if hy : y.1 < m + 1 then (wordPerm (n := m + 1) P ⟨y.1, hy⟩).castSucc
      else Fin.last (m + 1) := by
  induction P generalizing y with
  | nil =>
    simp only [List.map_nil]
    rw [wordPerm_nil (m + 2), wordPerm_nil (m + 1)]
    simp only [Equiv.Perm.one_apply]
    split_ifs with hy
    · rfl
    · ext; simp; omega
  | cons g rest ih =>
    simp only [List.map_cons]
    rw [wordPerm_cons (n := m + 2), wordPerm_cons (n := m + 1), Equiv.Perm.mul_apply, ih]
    split_ifs with hy
    · rw [Equiv.Perm.mul_apply]
      set z := wordPerm (n := m + 1) rest ⟨y.1, hy⟩
      have hs1 : strand (n := m + 2) g.castSucc = (strand (n := m + 1) g).castSucc :=
        Fin.ext (by simp [val_strand])
      have hs2 : strandSucc (n := m + 2) g.castSucc = (strandSucc (n := m + 1) g).castSucc :=
        Fin.ext (by simp [val_strandSucc])
      simp only [transposition_eq_swap, hs1, hs2]
      by_cases hz1 : z = strand (n := m + 1) g
      · rw [hz1, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hz2 : z = strandSucc (n := m + 1) g
        · rw [hz2, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr hz1)
            (Fin.castSucc_inj.not.mpr hz2), Equiv.swap_apply_of_ne_of_ne hz1 hz2]
    · simp only [transposition_eq_swap]
      have h1 : Fin.last (m + 1) ≠ strand (n := m + 2) g.castSucc := by
        intro h; have hv := congrArg Fin.val h; simp [val_strand] at hv; omega
      have h2 : Fin.last (m + 1) ≠ strandSucc (n := m + 2) g.castSucc := by
        intro h; have hv := congrArg Fin.val h; simp [val_strandSucc] at hv; omega
      exact Equiv.swap_apply_of_ne_of_ne h1 h2

private lemma wordPerm_map_succ_apply {m : ℕ} (Q : List (Fin m)) (y : Fin (m + 2)) :
    wordPerm (n := m + 2) (Q.map Fin.succ) y =
      if hy0 : y.1 = 0 then 0
      else (wordPerm (n := m + 1) Q ⟨y.1 - 1, by omega⟩).succ := by
  induction Q generalizing y with
  | nil =>
    simp only [List.map_nil]
    rw [wordPerm_nil (m + 2), wordPerm_nil (m + 1)]
    simp only [Equiv.Perm.one_apply]
    split_ifs with hy0
    · ext; exact hy0
    · ext; simp; omega
  | cons g rest ih =>
    simp only [List.map_cons]
    rw [wordPerm_cons (n := m + 2), wordPerm_cons (n := m + 1), Equiv.Perm.mul_apply, ih]
    split_ifs with hy0
    · simp only [transposition_eq_swap]
      have h1 : (0 : Fin (m + 2)) ≠ strand (n := m + 2) g.succ := by
        intro h; have hv := congrArg Fin.val h; simp [val_strand] at hv
      have h2 : (0 : Fin (m + 2)) ≠ strandSucc (n := m + 2) g.succ := by
        intro h; have hv := congrArg Fin.val h; simp [val_strandSucc] at hv
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
    · rw [Equiv.Perm.mul_apply]
      set z := wordPerm (n := m + 1) rest ⟨y.1 - 1, by omega⟩
      have hs1 : strand (n := m + 2) g.succ = (strand (n := m + 1) g).succ :=
        Fin.ext (by simp [val_strand])
      have hs2 : strandSucc (n := m + 2) g.succ = (strandSucc (n := m + 1) g).succ :=
        Fin.ext (by simp [val_strandSucc])
      simp only [transposition_eq_swap, hs1, hs2]
      by_cases hz1 : z = strand (n := m + 1) g
      · rw [hz1, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hz2 : z = strandSucc (n := m + 1) g
        · rw [hz2, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.not.mpr hz1)
            (Fin.succ_inj.not.mpr hz2), Equiv.swap_apply_of_ne_of_ne hz1 hz2]

private inductive ValidTopTrace (m : ℕ) : ℕ → List (Fin (m + 1)) → Prop
  | nil : ValidTopTrace m 0 []
  | sweep {r : ℕ} {rest : List (Fin (m + 1))} (hr : r < m + 1)
      (hrest : ValidTopTrace m r rest) :
      ValidTopTrace m (r + 1) (⟨r, hr⟩ :: rest)
  | left {p : ℕ} {x : Fin m} {rest : List (Fin (m + 1))} (hx : x.1 + 1 < p)
      (hrest : ValidTopTrace m p rest) :
      ValidTopTrace m p (x.castSucc :: rest)
  | right {p : ℕ} {y : Fin m} {rest : List (Fin (m + 1))} (hy : p ≤ y.1)
      (hrest : ValidTopTrace m p rest) :
      ValidTopTrace m p (y.succ :: rest)

private lemma decompose_validTopTrace {m p : ℕ} {w : List (Fin (m + 1))} (hp : p ≤ m + 1)
    (htr : ValidTopTrace m p w) :
    ∃ P Q : List (Fin m),
      (∀ x ∈ P, x.1 + 1 < p) ∧
      IsCommutationEquiv (n := m + 2) w
        (P.map Fin.castSucc ++ topDescSweep m p hp ++ Q.map Fin.succ) := by
  induction htr with
  | nil =>
    exact ⟨[], [], by simp, Relation.ReflTransGen.refl⟩
  | @sweep r rest hr _ ih =>
    rcases ih (by omega) with ⟨P, Q, hP, hcomm⟩
    refine ⟨P, Q, fun x hx ↦ Nat.lt_succ_of_lt (hP x hx), ?_⟩
    have hc1 : IsCommutationEquiv (n := m + 2) (⟨r, hr⟩ :: rest)
        (⟨r, hr⟩ :: (P.map Fin.castSucc ++ topDescSweep m r (by omega) ++ Q.map Fin.succ)) :=
      isCommutationEquiv_append_left (n := m + 2) [⟨r, hr⟩] hcomm
    have hc2 : IsCommutationEquiv (n := m + 2) (⟨r, hr⟩ :: P.map Fin.castSucc)
        (P.map Fin.castSucc ++ [⟨r, hr⟩]) := by
      apply comm_elem_past_list (n := m + 2)
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hlt := hP x hx
      exact Or.inr (by simp; omega)
    have hc2' : IsCommutationEquiv (n := m + 2)
        (⟨r, hr⟩ :: (P.map Fin.castSucc ++ topDescSweep m r (by omega) ++ Q.map Fin.succ))
        ((P.map Fin.castSucc ++ [⟨r, hr⟩]) ++
          (topDescSweep m r (by omega) ++ Q.map Fin.succ)) := by
      simpa only [List.cons_append, List.append_assoc, List.singleton_append] using
        isCommutationEquiv_append_right (n := m + 2)
          (topDescSweep m r (by omega) ++ Q.map Fin.succ) hc2
    convert hc1.trans hc2' using 1
    simp [topDescSweep, List.append_assoc]
  | @left p' x rest hx _ ih =>
    rcases ih hp with ⟨P, Q, hP, hcomm⟩
    refine ⟨x :: P, Q, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hx
      · exact hP z hmem
    · exact isCommutationEquiv_append_left (n := m + 2) [x.castSucc] hcomm
  | @right p' y rest hy _ ih =>
    rcases ih hp with ⟨P, Q, hP, hcomm⟩
    refine ⟨P, y :: Q, hP, ?_⟩
    have hc1 : IsCommutationEquiv (n := m + 2) (y.succ :: rest)
        (y.succ :: (P.map Fin.castSucc ++ topDescSweep m p' hp ++ Q.map Fin.succ)) :=
      isCommutationEquiv_append_left (n := m + 2) [y.succ] hcomm
    have hc2 : IsCommutationEquiv (n := m + 2)
        (y.succ :: (P.map Fin.castSucc ++ topDescSweep m p' hp))
        ((P.map Fin.castSucc ++ topDescSweep m p' hp) ++ [y.succ]) := by
      apply comm_elem_past_list (n := m + 2)
      intro z hz
      rcases List.mem_append.mp hz with hzP | hzS
      · rcases List.mem_map.mp hzP with ⟨x, hxP, rfl⟩
        have hlt := hP x hxP
        exact Or.inr (by simp; omega)
      · have hlt := mem_topDescSweep_lt hzS
        exact Or.inr (by simp; omega)
    have hc2' := isCommutationEquiv_append_right (n := m + 2) (Q.map Fin.succ) hc2
    convert hc1.trans hc2' using 1
    simp [List.append_assoc]

private lemma sortingNetwork_validTopTrace {m : ℕ} {S : List (Fin (m + 1))}
    (hS : IsSortingNetwork (m + 2) S) :
    ValidTopTrace m (m + 1) S := by
  suffices ∀ (k : ℕ) (hk : k ≤ S.length),
      ValidTopTrace m (((config (n := m + 2) S k)⁻¹ (Fin.last (m + 1))).1) (S.drop k) by
    have h0 := this 0 (Nat.zero_le _)
    rw [config_zero (n := m + 2)] at h0
    simpa using h0
  intro k hk
  induction hd : S.length - k generalizing k with
  | zero =>
    have hkeq : k = S.length := by omega
    subst hkeq
    have hend : (config (n := m + 2) S S.length)⁻¹ (Fin.last (m + 1)) = 0 := by
      rw [config_def, List.take_length, hS.2]
      ext; simp [Fin.revPerm]
    simp [hend, ValidTopTrace.nil]
  | succ d ih =>
    have hk_lt : k < S.length := by omega
    have hdrop : S.drop k = S[k] :: S.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    rw [hdrop]
    set g := S[k]
    set pos_k := (config (n := m + 2) S k)⁻¹ (Fin.last (m + 1))
    have hlt_ord := config_strand_lt_config_strandSucc hS ⟨k, hk_lt⟩
    simp only [Fin.getElem_fin] at hlt_ord
    have hne_strand : pos_k ≠ strand (n := m + 2) g := by
      intro heq
      have htop : config (n := m + 2) S k (strand (n := m + 2) g) = Fin.last (m + 1) := by
        rw [← heq]; exact (config (n := m + 2) S k).apply_symm_apply _
      rw [htop] at hlt_ord
      exact absurd hlt_ord (not_lt_of_ge (Fin.le_last _))
    have hstep_pos : (config (n := m + 2) S (k + 1))⁻¹ (Fin.last (m + 1)) =
        transposition (n := m + 2) g pos_k := by
      have hcs := config_succ (n := m + 2) S ⟨k, hk_lt⟩
      dsimp only [Fin.getElem_fin] at hcs
      rw [hcs, mul_inv_rev, transposition_inv (n := m + 2), Equiv.Perm.mul_apply]
    have hih := ih (k + 1) (by omega) (by omega)
    rw [hstep_pos] at hih
    by_cases hss : pos_k = strandSucc (n := m + 2) g
    · have hval_pk : pos_k.1 = g.1 + 1 := by rw [hss, val_strandSucc]
      have htr_g : transposition (n := m + 2) g pos_k = strand (n := m + 2) g := by
        rw [hss, transposition_apply_strandSucc]
      rw [htr_g, val_strand] at hih
      rw [hval_pk]
      exact ValidTopTrace.sweep g.2 hih
    · have htr_fix : transposition (n := m + 2) g pos_k = pos_k := by
        rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hne_strand hss]
      rw [htr_fix] at hih
      have hv1 : pos_k.1 ≠ g.1 := fun h ↦
        hne_strand (Fin.ext (h.trans (val_strand (n := m + 2) g).symm))
      have hv2 : pos_k.1 ≠ g.1 + 1 := fun h ↦
        hss (Fin.ext (h.trans (val_strandSucc (n := m + 2) g).symm))
      by_cases hlt_g : g.1 + 1 < pos_k.1
      · have hg_lt : g.1 < m := by have := pos_k.2; omega
        let x : Fin m := ⟨g.1, hg_lt⟩
        have hg_eq : g = x.castSucc := Fin.ext rfl
        rw [hg_eq]
        exact ValidTopTrace.left hlt_g hih
      · let y : Fin m := ⟨g.1 - 1, by have := g.2; omega⟩
        have hg_eq : g = y.succ := Fin.ext (by dsimp [y]; omega)
        rw [hg_eq]
        exact ValidTopTrace.right (by dsimp [y]; omega) hih

/-- Every sorting network `S ∈ sort(m + 2)` is commutation-equivalent to a top-strand sweep
decomposition `P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ` with
`P ++ Q ∈ sort(m + 1)`. -/
theorem exists_sweep_commEquiv {m : ℕ} {S : List (Fin (m + 1))}
    (hS : IsSortingNetwork (m + 2) S) :
    ∃ P Q : List (Fin m),
      IsCommutationEquiv (n := m + 2) S
        (P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ) ∧
      IsSortingNetwork (m + 1) (P ++ Q) := by
  rcases decompose_validTopTrace le_rfl (sortingNetwork_validTopTrace hS) with ⟨P, Q, _, hcomm⟩
  refine ⟨P, Q, hcomm, ?_⟩
  set S' := P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ
  have hS' : IsSortingNetwork (m + 2) S' := isSortingNetwork_of_isCommutationEquiv hS hcomm
  rw [IsSortingNetwork_def]
  have hlen : (P ++ Q).length = (m + 1).choose 2 := by
    have hl := hS'.1
    simp only [S', List.length_append, List.length_map, length_topDescSweep] at hl ⊢
    have hc : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega
  refine ⟨hlen, ?_⟩
  ext i
  have hrev := (Equiv.Perm.ext_iff.mp hS'.2) i.succ
  rw [Fin.ext_iff] at hrev
  have hlhs : wordPerm (n := m + 2) S' i.succ = (wordPerm (n := m + 1) (P ++ Q) i).castSucc := by
    dsimp only [S']
    rw [wordPerm_append (n := m + 2), wordPerm_append (n := m + 2),
      wordPerm_append (n := m + 1), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, wordPerm_map_succ_apply]
    have hne0 : (i.succ : ℕ) ≠ 0 := by simp
    split_ifs with h0
    · exact absurd h0 hne0
    simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
    rw [wordPerm_topDescSweep]
    set z := wordPerm (n := m + 1) Q i
    have hz_ne0 : (z.succ : ℕ) ≠ 0 := by simp
    have hz_le : (z.succ : ℕ) ≤ m + 1 := by simp; omega
    split_ifs with h1
    · exact absurd h1 hz_ne0
    · simp only [Fin.val_succ, Nat.add_sub_cancel]
      have hz_cast : (⟨z.1, by omega⟩ : Fin (m + 2)) = z.castSucc := rfl
      rw [hz_cast, wordPerm_map_castSucc_apply]
      have hz_lt : (z.castSucc : ℕ) < m + 1 := z.2
      split_ifs with h3
      · simp only [Fin.val_castSucc, Fin.eta]
      · exact absurd hz_lt h3
  rw [hlhs, Fin.revPerm_apply] at hrev
  simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ] at hrev
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

private lemma crossingPair_sweepForm_prefix {m : ℕ} (P Q : List (Fin m)) (k : Fin P.length) :
    let S' := P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ
    crossingPair (n := m + 2) S' ⟨k.1, by simp [S']; omega⟩ =
      ((crossingPair (n := m + 1) (P ++ Q) ⟨k.1, by simp; omega⟩).1.castSucc,
        (crossingPair (n := m + 1) (P ++ Q) ⟨k.1, by simp; omega⟩).2.castSucc) := by
  intro S'
  have htake1 : S'.take k.1 = (P.take k.1).map Fin.castSucc := by
    simp only [S', List.append_assoc]
    have hle : k.1 ≤ (P.map Fin.castSucc).length := by simp [Nat.le_of_lt k.2]
    rw [List.take_append_of_le_length hle, ← List.map_take]
  have htake2 : (P ++ Q).take k.1 = P.take k.1 :=
    List.take_append_of_le_length (Nat.le_of_lt k.2)
  have hget1 : S'[k.1]'(by simp [S']; omega) = (P[k.1]'k.2).castSucc := by
    simp only [S', List.append_assoc]
    have hlt : k.1 < (P.map Fin.castSucc).length := by simp [k.2]
    rw [List.getElem_append_left hlt, List.getElem_map]
  have hget2 : (P ++ Q)[k.1]'(by simp; omega) = P[k.1]'k.2 :=
    List.getElem_append_left k.2
  simp only [crossingPair_def, config_def, Fin.getElem_fin, htake1, htake2, hget1, hget2]
  have hs1 : (strand (n := m + 2) (P[k.1]'k.2).castSucc).1 < m + 1 := by
    rw [val_strand]; exact Nat.lt_succ_of_lt (P[k.1]'k.2).2
  have hs2 : (strandSucc (n := m + 2) (P[k.1]'k.2).castSucc).1 < m + 1 := by
    rw [val_strandSucc]; exact Nat.succ_lt_succ (P[k.1]'k.2).2
  rw [wordPerm_map_castSucc_apply, wordPerm_map_castSucc_apply]
  simp only [hs1, hs2, ↓reduceDIte]
  have he1 : (⟨(strand (n := m + 2) (P[k.1]'k.2).castSucc).1, hs1⟩ : Fin (m + 1)) =
      strand (n := m + 1) (P[k.1]'k.2) := Fin.ext (by simp [val_strand])
  have he2 : (⟨(strandSucc (n := m + 2) (P[k.1]'k.2).castSucc).1, hs2⟩ : Fin (m + 1)) =
      strandSucc (n := m + 1) (P[k.1]'k.2) := Fin.ext (by simp [val_strandSucc])
  rw [he1, he2]
  set a := wordPerm (n := m + 1) (P.take k.1) (strand (n := m + 1) (P[k.1]'k.2))
  set b := wordPerm (n := m + 1) (P.take k.1) (strandSucc (n := m + 1) (P[k.1]'k.2))
  by_cases hlt : a < b
  · have hlt' : a.castSucc < b.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
    simp [hlt, hlt']
  · have hlt' : ¬ (a.castSucc < b.castSucc) := mt Fin.castSucc_lt_castSucc_iff.mp hlt
    simp [hlt, hlt']

private lemma getElem_topDescSweep (m r : ℕ) (hr : r ≤ m + 1) (j : ℕ) (hj : j < r) :
    (topDescSweep m r hr)[j]'(by simp [hj]) = ⟨r - 1 - j, by omega⟩ := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero => simp [topDescSweep]
    | succ j =>
      simp only [topDescSweep, List.getElem_cons_succ, ih (by omega) j (by omega)]
      ext; dsimp only; omega

private lemma take_topDescSweep_wordPerm_strand (m : ℕ) (j : ℕ) (hj : j < m + 1) :
    wordPerm (n := m + 2) ((topDescSweep m (m + 1) le_rfl).take j)
        (strand (n := m + 2) ⟨m - j, by omega⟩) =
      ⟨m - j, by omega⟩ ∧
    wordPerm (n := m + 2) ((topDescSweep m (m + 1) le_rfl).take j)
        (strandSucc (n := m + 2) ⟨m - j, by omega⟩) =
      Fin.last (m + 1) := by
  induction j with
  | zero =>
    simp only [List.take_zero, Nat.sub_zero]
    rw [wordPerm_nil (m + 2)]
    exact ⟨Fin.ext (val_strand _), Fin.ext (val_strandSucc _)⟩
  | succ j ih =>
    have hj' : j < m + 1 := by omega
    have htake : (topDescSweep m (m + 1) le_rfl).take (j + 1) =
        (topDescSweep m (m + 1) le_rfl).take j ++ [⟨m - j, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
        getElem_topDescSweep m (m + 1) le_rfl j hj']
      simp
    rw [htake, wordPerm_append (n := m + 2), wordPerm_cons (n := m + 2),
      wordPerm_nil (m + 2), mul_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have h1 : strand (n := m + 2) ⟨m - (j + 1), by omega⟩ ≠
        strand (n := m + 2) ⟨m - j, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp [val_strand] at hv; omega
    have h2 : strand (n := m + 2) ⟨m - (j + 1), by omega⟩ ≠
        strandSucc (n := m + 2) ⟨m - j, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp [val_strand, val_strandSucc] at hv; omega
    have hss_eq : strandSucc (n := m + 2) ⟨m - (j + 1), by omega⟩ =
        strand (n := m + 2) ⟨m - j, by omega⟩ := by
      ext; simp [val_strand, val_strandSucc]; omega
    refine ⟨?_, ?_⟩
    · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hfar : ∀ x ∈ (topDescSweep m (m + 1) le_rfl).take j, m - j ≤ x.1 := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        rw [List.length_take] at hi
        have hi_lt : i < j := lt_of_lt_of_le hi (Nat.min_le_left _ _)
        rw [List.getElem_take, getElem_topDescSweep m (m + 1) le_rfl i (by omega)]
        dsimp only; omega
      have hfix : ∀ (l : List (Fin (m + 1))), (∀ x ∈ l, m - j ≤ x.1) →
          wordPerm (n := m + 2) l ⟨m - (j + 1), by omega⟩ = ⟨m - (j + 1), by omega⟩ := by
        intro l hl
        induction l with
        | nil => rw [wordPerm_nil (m + 2)]; rfl
        | cons a t iht =>
          rw [wordPerm_cons (n := m + 2), Equiv.Perm.mul_apply,
            iht (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)),
            transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne]
          · intro h; have hv := congrArg Fin.val h; have ha := hl a List.mem_cons_self
            simp [val_strand] at hv; omega
          · intro h; have hv := congrArg Fin.val h; have ha := hl a List.mem_cons_self
            simp [val_strandSucc] at hv; omega
      exact (congrArg (wordPerm _) (Fin.ext (val_strand _))).trans (hfix _ hfar)
    · rw [hss_eq, transposition_apply_strand, (ih hj').2]

private lemma crossingPair_sweepForm_mid {m : ℕ} (P Q : List (Fin m)) (j : Fin (m + 1)) :
    let S' := P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ
    crossingPair (n := m + 2) S' ⟨P.length + j.1, by simp [S']; omega⟩ =
      ((wordPerm (n := m + 1) P ⟨m - j.1, by omega⟩).castSucc, Fin.last (m + 1)) := by
  intro S'
  have htake : S'.take (P.length + j.1) =
      P.map Fin.castSucc ++ (topDescSweep m (m + 1) le_rfl).take j.1 := by
    simp only [S', List.append_assoc]
    rw [List.take_append]
    have h1 : (P.map Fin.castSucc).take (P.length + j.1) = P.map Fin.castSucc :=
      List.take_of_length_le (by simp)
    have h2 : P.length + j.1 - (P.map Fin.castSucc).length = j.1 := by simp
    have h3 : j.1 ≤ (topDescSweep m (m + 1) le_rfl).length := by simp [Nat.le_of_lt j.2]
    rw [h1, h2, List.take_append_of_le_length h3]
  have hget : S'[P.length + j.1]'(by simp [S']; omega) = ⟨m - j.1, by omega⟩ := by
    simp only [S', List.append_assoc]
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
    simp only [List.length_map, Nat.add_sub_cancel_left]
    exact getElem_topDescSweep m (m + 1) le_rfl j.1 j.2
  simp only [crossingPair_def, config_def, Fin.getElem_fin, htake, hget]
  rw [wordPerm_append (n := m + 2), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rcases take_topDescSweep_wordPerm_strand m j.1 j.2 with ⟨hs1, hs2⟩
  rw [hs1, hs2, wordPerm_map_castSucc_apply, wordPerm_map_castSucc_apply]
  have hlt1 : m - j.1 < m + 1 := by omega
  have hnot2 : ¬ ((Fin.last (m + 1) : ℕ) < m + 1) := by simp
  simp only [hlt1, hnot2, ↓reduceDIte]
  have hlt_last : (wordPerm (n := m + 1) P ⟨m - j.1, hlt1⟩).castSucc < Fin.last (m + 1) :=
    Fin.castSucc_lt_last _
  simp [hlt_last]

private lemma crossingPair_sweepForm_suffix {m : ℕ} (P Q : List (Fin m)) (k : Fin Q.length) :
    let S' := P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ
    crossingPair (n := m + 2) S' ⟨P.length + (m + 1) + k.1,
      by simp only [S', List.length_append, List.length_map, length_topDescSweep]; omega⟩ =
      ((crossingPair (n := m + 1) (P ++ Q)
          ⟨P.length + k.1, by simp only [List.length_append]; omega⟩).1.castSucc,
        (crossingPair (n := m + 1) (P ++ Q)
          ⟨P.length + k.1, by simp only [List.length_append]; omega⟩).2.castSucc) := by
  intro S'
  have htake1 : S'.take (P.length + (m + 1) + k.1) =
      P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ (Q.take k.1).map Fin.succ := by
    simp only [S']
    rw [List.take_append]
    have hle : (P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl).length ≤
        P.length + (m + 1) + k.1 := by simp
    have hsub : P.length + (m + 1) + k.1 -
        (P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl).length = k.1 := by simp
    rw [List.take_of_length_le hle, hsub, ← List.map_take]
  have htake2 : (P ++ Q).take (P.length + k.1) = P ++ Q.take k.1 := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hget1 : S'[P.length + (m + 1) + k.1]'(by
      simp only [S', List.length_append, List.length_map, length_topDescSweep]; omega) =
      (Q[k.1]'k.2).succ := by
    simp only [S']
    have hge : (P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl).length ≤
        P.length + (m + 1) + k.1 := by simp
    rw [List.getElem_append_right hge, List.getElem_map]
    congr 1; simp
  have hget2 : (P ++ Q)[P.length + k.1]'(by simp only [List.length_append]; omega) =
      Q[k.1]'k.2 := by
    rw [List.getElem_append_right (by omega)]
    simp
  simp only [crossingPair_def, config_def, Fin.getElem_fin, htake1, htake2, hget1, hget2]
  have heval : ∀ z : Fin (m + 1),
      wordPerm (n := m + 2)
          (P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ (Q.take k.1).map Fin.succ)
          z.succ =
        (wordPerm (n := m + 1) (P ++ Q.take k.1) z).castSucc := by
    intro z
    rw [wordPerm_append (n := m + 2), wordPerm_append (n := m + 2),
      wordPerm_append (n := m + 1), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, wordPerm_map_succ_apply]
    have hne0 : (z.succ : ℕ) ≠ 0 := by simp
    split_ifs with h0
    · exact absurd h0 hne0
    simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
    rw [wordPerm_topDescSweep]
    set w := wordPerm (n := m + 1) (Q.take k.1) z
    have hw_ne0 : (w.succ : ℕ) ≠ 0 := by simp
    have hw_le : (w.succ : ℕ) ≤ m + 1 := by simp; omega
    split_ifs with h1
    · exact absurd h1 hw_ne0
    · simp only [Fin.val_succ, Nat.add_sub_cancel]
      have hw_cast : (⟨w.1, by omega⟩ : Fin (m + 2)) = w.castSucc := rfl
      rw [hw_cast, wordPerm_map_castSucc_apply]
      have hw_lt : (w.castSucc : ℕ) < m + 1 := w.2
      split_ifs with h3
      · simp only [Fin.val_castSucc, Fin.eta]
      · exact absurd hw_lt h3
  have hs1 : strand (n := m + 2) (Q[k.1]'k.2).succ = (strand (n := m + 1) (Q[k.1]'k.2)).succ :=
    Fin.ext (by simp [val_strand])
  have hs2 : strandSucc (n := m + 2) (Q[k.1]'k.2).succ =
      (strandSucc (n := m + 1) (Q[k.1]'k.2)).succ :=
    Fin.ext (by simp [val_strandSucc])
  rw [hs1, hs2, heval, heval]
  set a := wordPerm (n := m + 1) (P ++ Q.take k.1) (strand (n := m + 1) (Q[k.1]'k.2))
  set b := wordPerm (n := m + 1) (P ++ Q.take k.1) (strandSucc (n := m + 1) (Q[k.1]'k.2))
  by_cases hlt : a < b
  · have hlt' : a.castSucc < b.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
    simp [hlt, hlt']
  · have hlt' : ¬ (a.castSucc < b.castSucc) := mt Fin.castSucc_lt_castSucc_iff.mp hlt
    simp [hlt, hlt']

private lemma firstCrossing_sweepForm_castSucc {m : ℕ} {P Q : List (Fin m)}
    (hW : IsSortingNetwork (m + 1) (P ++ Q))
    (hS' : IsSortingNetwork (m + 2)
      (P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ))
    (a b : Fin (m + 1)) (hab : a < b) :
    (firstCrossing hS' a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab)).1 =
      if (firstCrossing hW a b hab).1 < P.length then (firstCrossing hW a b hab).1
      else (firstCrossing hW a b hab).1 + (m + 1) := by
  set idx := firstCrossing hW a b hab
  have hcp := crossingPair_firstCrossing hW a b hab
  have hab' : a.castSucc < b.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hab
  by_cases hlt : idx.1 < P.length
  · simp only [hlt, ↓reduceIte]
    have hcp' := crossingPair_sweepForm_prefix P Q ⟨idx.1, hlt⟩
    dsimp only at hcp'
    have hidx : (⟨idx.1, by simp; omega⟩ : Fin (P ++ Q).length) = idx := Fin.ext rfl
    rw [hidx, hcp] at hcp'
    dsimp only at hcp'
    exact congrArg Fin.val ((firstCrossing_eq_iff hS' a.castSucc b.castSucc hab' _).mpr hcp')
  · simp only [hlt, ↓reduceIte]
    have hge : P.length ≤ idx.1 := Nat.le_of_not_gt hlt
    have hkQ : idx.1 - P.length < Q.length := by
      have hi := idx.2; simp at hi; omega
    have hcp' := crossingPair_sweepForm_suffix P Q ⟨idx.1 - P.length, hkQ⟩
    dsimp only at hcp'
    have hidx : (⟨P.length + (idx.1 - P.length), by simp; omega⟩ : Fin (P ++ Q).length) = idx :=
      Fin.ext (by dsimp only; omega)
    rw [hidx, hcp] at hcp'
    dsimp only at hcp'
    have hres := congrArg Fin.val
      ((firstCrossing_eq_iff hS' a.castSucc b.castSucc hab' _).mpr hcp')
    dsimp only at hres
    omega

private lemma firstCrossing_sweepForm_last {m : ℕ} {P Q : List (Fin m)}
    (hS' : IsSortingNetwork (m + 2)
      (P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ))
    (a : Fin (m + 1)) :
    (firstCrossing hS' a.castSucc (Fin.last (m + 1)) (Fin.castSucc_lt_last a)).1 =
      P.length + (m - ((wordPerm (n := m + 1) P)⁻¹ a).1) := by
  set r := (wordPerm (n := m + 1) P)⁻¹ a
  have hj_lt : m - r.1 < m + 1 := by omega
  have hcp' := crossingPair_sweepForm_mid P Q ⟨m - r.1, hj_lt⟩
  dsimp only at hcp'
  have hr_eq : (⟨m - (m - r.1), by omega⟩ : Fin (m + 1)) = r :=
    Fin.ext (by have := r.2; dsimp only; omega)
  have happ : wordPerm (n := m + 1) P r = a := (wordPerm (n := m + 1) P).apply_symm_apply a
  rw [hr_eq, happ] at hcp'
  exact congrArg Fin.val
    ((firstCrossing_eq_iff hS' a.castSucc (Fin.last (m + 1)) (Fin.castSucc_lt_last a) _).mpr hcp')

theorem diffTriples_sub_of_sweepForm {m : ℕ} {P₁ Q₁ P₂ Q₂ : List (Fin m)}
    (hW₁ : IsSortingNetwork (m + 1) (P₁ ++ Q₁))
    (hW₂ : IsSortingNetwork (m + 1) (P₂ ++ Q₂))
    (hS₁ : IsSortingNetwork (m + 2)
      (P₁.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q₁.map Fin.succ))
    (hS₂ : IsSortingNetwork (m + 2)
      (P₂.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q₂.map Fin.succ))
    (t : OrderedTriple (m + 1)) (ht : t ∈ diffTriples hW₁ hW₂) :
    (⟨(t.1.1.castSucc, t.1.2.1.castSucc, t.1.2.2.castSucc),
      ⟨Fin.castSucc_lt_castSucc_iff.mpr t.2.1,
        Fin.castSucc_lt_castSucc_iff.mpr t.2.2⟩⟩ : OrderedTriple (m + 2)) ∈
      diffTriples hS₁ hS₂ := by
  have hmono : ∀ {P Q : List (Fin m)} (hW : IsSortingNetwork (m + 1) (P ++ Q))
      (hS' : IsSortingNetwork (m + 2)
        (P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ)),
      (firstCrossing hS' t.1.1.castSucc t.1.2.1.castSucc
          (Fin.castSucc_lt_castSucc_iff.mpr t.2.1) <
        firstCrossing hS' t.1.1.castSucc t.1.2.2.castSucc
          (Fin.castSucc_lt_castSucc_iff.mpr (t.2.1.trans t.2.2))) ↔
      (firstCrossing hW t.1.1 t.1.2.1 t.2.1 <
        firstCrossing hW t.1.1 t.1.2.2 (t.2.1.trans t.2.2)) := by
    intro P Q hW hS'
    change (firstCrossing hS' t.1.1.castSucc t.1.2.1.castSucc _).1 <
        (firstCrossing hS' t.1.1.castSucc t.1.2.2.castSucc _).1 ↔
      (firstCrossing hW t.1.1 t.1.2.1 t.2.1).1 <
        (firstCrossing hW t.1.1 t.1.2.2 (t.2.1.trans t.2.2)).1
    rw [firstCrossing_sweepForm_castSucc hW hS' t.1.1 t.1.2.1 t.2.1,
      firstCrossing_sweepForm_castSucc hW hS' t.1.1 t.1.2.2 (t.2.1.trans t.2.2)]
    split_ifs <;> omega
  rw [mem_diffTriples_iff] at ht ⊢
  rw [hmono hW₁ hS₁, hmono hW₂ hS₂]
  exact ht

theorem diffTriples_last_iff_of_sweepForm {m : ℕ} {P₁ Q₁ P₂ Q₂ : List (Fin m)}
    (hW₁ : IsSortingNetwork (m + 1) (P₁ ++ Q₁))
    (hW₂ : IsSortingNetwork (m + 1) (P₂ ++ Q₂))
    (hS₁ : IsSortingNetwork (m + 2)
      (P₁.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q₁.map Fin.succ))
    (hS₂ : IsSortingNetwork (m + 2)
      (P₂.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q₂.map Fin.succ))
    (a b : Fin (m + 1)) (hab : a < b) :
    (⟨(a.castSucc, b.castSucc, Fin.last (m + 1)),
      ⟨Fin.castSucc_lt_castSucc_iff.mpr hab, Fin.castSucc_lt_last b⟩⟩ : OrderedTriple (m + 2)) ∈
      diffTriples hS₁ hS₂ ↔
    (((firstCrossing hW₁ a b hab).1 < P₁.length) ↔
      ¬ ((firstCrossing hW₂ a b hab).1 < P₂.length)) := by
  have hlt_iff : ∀ {P Q : List (Fin m)} (hW : IsSortingNetwork (m + 1) (P ++ Q))
      (hS' : IsSortingNetwork (m + 2)
        (P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ)),
      (firstCrossing hS' a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab) <
        firstCrossing hS' a.castSucc (Fin.last (m + 1)) (Fin.castSucc_lt_last a)) ↔
      (firstCrossing hW a b hab).1 < P.length := by
    intro P Q hW hS'
    change (firstCrossing hS' a.castSucc b.castSucc _).1 <
        (firstCrossing hS' a.castSucc (Fin.last (m + 1)) _).1 ↔
      (firstCrossing hW a b hab).1 < P.length
    rw [firstCrossing_sweepForm_castSucc hW hS' a b hab,
      firstCrossing_sweepForm_last hS' a]
    set r := (wordPerm (n := m + 1) P)⁻¹ a
    have hr : m - r.1 < m + 1 := by omega
    split_ifs <;> omega
  rw [mem_diffTriples_iff, hlt_iff hW₁ hS₁, hlt_iff hW₂ hS₂]

private def killAt {m : ℕ} (p : Fin (m + 2)) :
    FreeGroup (Fin (m + 2)) →* FreeGroup (Fin (m + 1)) :=
  FreeGroup.lift fun j ↦
    if hj : j.1 < p.1 then FreeGroup.of ⟨j.1, by have := p.2; omega⟩
    else if j.1 = p.1 then 1
    else FreeGroup.of ⟨j.1 - 1, by have := j.2; omega⟩

private lemma killAt_last_eq_killLastHom (m : ℕ) :
    killAt (Fin.last (m + 1)) = killLastHom (m + 1) := by
  refine FreeGroup.ext_hom _ _ fun j ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [killAt]
  · have hnot : ¬ (m < i.1) := by omega
    simp [killAt, hnot]

private lemma killAt_zero_of_succ {m : ℕ} (k : Fin (m + 1)) :
    killAt 0 (FreeGroup.of k.succ) = FreeGroup.of k := by
  simp [killAt]

private lemma killAt_artinRep_sweep_step {m : ℕ} (r : ℕ) (hr : r < m + 1) (s : Sign)
    (z : FreeGroup (Fin (m + 2))) :
    killAt ⟨r + 1, by omega⟩ (artinRep (m + 2) (sigma ⟨r, hr⟩ ^ s.toInt) z) =
      killAt ⟨r, by omega⟩ z := by
  set g : Fin ((m + 2) - 1) := ⟨r, hr⟩
  suffices (killAt ⟨r + 1, by omega⟩).comp
      (artinRep (m + 2) (sigma g ^ s.toInt)).toMonoidHom = killAt ⟨r, by omega⟩ from
    DFunLike.congr_fun this z
  refine FreeGroup.ext_hom _ _ fun j ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hs : (strand g).1 = r := val_strand g
  have hss : (strandSucc g).1 = r + 1 := val_strandSucc g
  have hk_s_succ : killAt ⟨r + 1, by omega⟩ (FreeGroup.of (strand g)) = FreeGroup.of ⟨r, hr⟩ := by
    have hlt : (strand g).1 < r + 1 := by rw [hs]; omega
    simp only [killAt, FreeGroup.lift_apply_of, hlt, ↓reduceDIte]
    congr 1; ext; exact hs
  have hk_ss_succ : killAt ⟨r + 1, by omega⟩ (FreeGroup.of (strandSucc g)) = 1 := by
    simp [killAt, g]
  have hk_s_r : killAt ⟨r, by omega⟩ (FreeGroup.of (strand g)) = 1 := by
    simp [killAt, g]
  have hk_ss_r : killAt ⟨r, by omega⟩ (FreeGroup.of (strandSucc g)) = FreeGroup.of ⟨r, hr⟩ := by
    have hnot : ¬ ((strandSucc g).1 < r) := by rw [hss]; omega
    have hne : (strandSucc g).1 ≠ r := by rw [hss]; omega
    simp only [killAt, FreeGroup.lift_apply_of, hnot, hne, ↓reduceDIte, ↓reduceIte]
    congr 1; ext; dsimp only; rw [hss]; omega
  by_cases hj1 : j = strand g
  · subst hj1
    cases s
    · rw [Sign.toInt_pos, zpow_one, artinRep_sigma_strand, map_mul, map_mul, map_inv,
        hk_s_succ, hk_ss_succ, hk_s_r]; group
    · rw [Sign.toInt_neg, zpow_neg_one, artinRep_inv_sigma_strand, hk_ss_succ, hk_s_r]
  · by_cases hj2 : j = strandSucc g
    · subst hj2
      cases s
      · rw [Sign.toInt_pos, zpow_one, artinRep_sigma_strandSucc, hk_s_succ, hk_ss_r]
      · rw [Sign.toInt_neg, zpow_neg_one, artinRep_inv_sigma_strandSucc, map_mul, map_mul,
          map_inv, hk_s_succ, hk_ss_succ, hk_ss_r]; group
    · have hv1 : j.1 ≠ r := fun h ↦ hj1 (Fin.ext (h.trans hs.symm))
      have hv2 : j.1 ≠ r + 1 := fun h ↦ hj2 (Fin.ext (h.trans hss.symm))
      have hsame : killAt ⟨r + 1, by omega⟩ (FreeGroup.of j) =
          killAt ⟨r, by omega⟩ (FreeGroup.of j) := by
        simp only [killAt, FreeGroup.lift_apply_of]
        by_cases hlt : j.1 < r
        · have hlt' : j.1 < r + 1 := by omega
          simp [hlt, hlt']
        · have hnot' : ¬ (j.1 < r + 1) := by omega
          simp [hlt, hnot', hv1, hv2]
      cases s
      · rw [Sign.toInt_pos, zpow_one, artinRep_sigma_of_ne g hj1 hj2, hsame]
      · rw [Sign.toInt_neg, zpow_neg_one, artinRep_inv_sigma_of_ne g hj1 hj2, hsame]

private lemma killAt_artinRep_topDescSweep (m r : ℕ) (hr : r ≤ m + 1)
    (σsw : Fin (topDescSweep m r hr).length → Sign) (z : FreeGroup (Fin (m + 2))) :
    killAt ⟨r, Nat.lt_succ_of_le hr⟩
        (artinRep (m + 2) (signedBraidWord (n := m + 2) (topDescSweep m r hr) σsw) z) =
      killAt 0 z := by
  induction r with
  | zero =>
    dsimp only [topDescSweep] at σsw ⊢
    rw [signedBraidWord_nil (n := m + 2)]
    simp
  | succ r ih =>
    dsimp only [topDescSweep] at σsw ⊢
    rw [signedBraidWord_cons_eq (n := m + 2), map_mul, MulAut.mul_apply,
      killAt_artinRep_sweep_step, ih]

private lemma signedBraidWord_map_castSucc {m : ℕ} (P : List (Fin m))
    (σP : Fin (P.map Fin.castSucc).length → Sign) :
    signedBraidWord (n := m + 2) (P.map Fin.castSucc) σP =
      castSuccHom (m + 1) (signedBraidWord (n := m + 1) P (fun k ↦ σP ⟨k.1, by simp⟩)) := by
  induction P with
  | nil =>
    change signedBraidWord (n := m + 2) [] σP = _
    rw [signedBraidWord_nil (n := m + 2), signedBraidWord_nil (n := m + 1), map_one]
  | cons g rest ih =>
    change signedBraidWord (n := m + 2) (g.castSucc :: rest.map Fin.castSucc) σP = _
    rw [signedBraidWord_cons_eq (n := m + 2), signedBraidWord_cons_eq (n := m + 1),
      map_mul, map_zpow, castSuccHom_sigma, ih (fun k ↦ σP k.succ)]
    rfl

private lemma killAt_zero_artinRep_map_succ {m : ℕ} (Q : List (Fin m))
    (σQ : Fin (Q.map Fin.succ).length → Sign) (z : FreeGroup (Fin (m + 2))) :
    killAt 0 (artinRep (m + 2) (signedBraidWord (n := m + 2) (Q.map Fin.succ) σQ) z) =
      artinRep (m + 1) (signedBraidWord (n := m + 1) Q (fun k ↦ σQ ⟨k.1, by simp⟩))
        (killAt 0 z) := by
  induction Q generalizing z with
  | nil =>
    change killAt 0 (artinRep (m + 2) (signedBraidWord (n := m + 2) [] σQ) z) = _
    rw [signedBraidWord_nil (n := m + 2), signedBraidWord_nil (n := m + 1)]
    simp
  | cons g rest ih =>
    change killAt 0
      (artinRep (m + 2) (signedBraidWord (n := m + 2) (g.succ :: rest.map Fin.succ) σQ) z) = _
    rw [signedBraidWord_cons_eq (n := m + 2), signedBraidWord_cons_eq (n := m + 1),
      map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]
    have hsig : (fun k : Fin rest.length ↦ σQ ⟨k.succ.1, by simp⟩) =
        fun k ↦ σQ (⟨k.1, by simp⟩ : Fin (rest.map Fin.succ).length).succ := by
      ext k; rfl
    rw [hsig, ← ih (fun k ↦ σQ k.succ)]
    set z' := artinRep (m + 2)
      (signedBraidWord (n := m + 2) (rest.map Fin.succ) (fun k ↦ σQ k.succ)) z
    set s := σQ ⟨0, by simp⟩
    suffices (killAt 0).comp (artinRep (m + 2) (sigma (n := m + 2) g.succ ^ s.toInt)).toMonoidHom =
        (artinRep (m + 1) (sigma (n := m + 1) g ^ s.toInt)).toMonoidHom.comp (killAt 0) from
      DFunLike.congr_fun this z'
    refine FreeGroup.ext_hom _ _ fun j ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have h1 : (0 : Fin (m + 2)) ≠ strand (n := m + 2) g.succ := by
        intro h; have hv := congrArg Fin.val h; simp [val_strand] at hv
      have h2 : (0 : Fin (m + 2)) ≠ strandSucc (n := m + 2) g.succ := by
        intro h; have hv := congrArg Fin.val h; simp [val_strandSucc] at hv
      cases s
      · rw [Sign.toInt_pos, zpow_one, artinRep_sigma_of_ne (n := m + 2) g.succ h1 h2]
        simp [killAt]
      · rw [Sign.toInt_neg, zpow_neg_one, artinRep_inv_sigma_of_ne (n := m + 2) g.succ h1 h2]
        simp [killAt]
    · rw [killAt_zero_of_succ]
      have hs1 : strand (n := m + 2) g.succ = (strand (n := m + 1) g).succ :=
        Fin.ext (by simp [val_strand])
      have hs2 : strandSucc (n := m + 2) g.succ = (strandSucc (n := m + 1) g).succ :=
        Fin.ext (by simp [val_strandSucc])
      by_cases hi1 : i = strand (n := m + 1) g
      · subst hi1
        cases s
        · rw [Sign.toInt_pos, zpow_one, zpow_one, ← hs1, artinRep_sigma_strand (n := m + 2),
            artinRep_sigma_strand (n := m + 1), hs1, hs2]
          simp [killAt_zero_of_succ]
        · rw [Sign.toInt_neg, zpow_neg_one, zpow_neg_one, ← hs1,
            artinRep_inv_sigma_strand (n := m + 2), artinRep_inv_sigma_strand (n := m + 1), hs2,
            killAt_zero_of_succ]
      · by_cases hi2 : i = strandSucc (n := m + 1) g
        · subst hi2
          cases s
          · rw [Sign.toInt_pos, zpow_one, zpow_one, ← hs2, artinRep_sigma_strandSucc (n := m + 2),
              artinRep_sigma_strandSucc (n := m + 1), hs1, killAt_zero_of_succ]
          · rw [Sign.toInt_neg, zpow_neg_one, zpow_neg_one, ← hs2,
              artinRep_inv_sigma_strandSucc (n := m + 2),
              artinRep_inv_sigma_strandSucc (n := m + 1), hs1, hs2]
            simp [killAt_zero_of_succ]
        · have hj1 : i.succ ≠ strand (n := m + 2) g.succ := by
            rw [hs1]; exact Fin.succ_inj.not.mpr hi1
          have hj2 : i.succ ≠ strandSucc (n := m + 2) g.succ := by
            rw [hs2]; exact Fin.succ_inj.not.mpr hi2
          cases s
          · rw [Sign.toInt_pos, zpow_one, zpow_one,
              artinRep_sigma_of_ne (n := m + 2) g.succ hj1 hj2,
              artinRep_sigma_of_ne (n := m + 1) g hi1 hi2, killAt_zero_of_succ]
          · rw [Sign.toInt_neg, zpow_neg_one, zpow_neg_one,
              artinRep_inv_sigma_of_ne (n := m + 2) g.succ hj1 hj2,
              artinRep_inv_sigma_of_ne (n := m + 1) g hi1 hi2, killAt_zero_of_succ]

theorem killLastHom_artinRep_sweepForm {m : ℕ} (P Q : List (Fin m))
    (τ : Fin (m + 2) → Fin (m + 2) → Sign) (k : Fin (m + 1)) :
    let S' := P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ
    let τ_sub : Fin (m + 1) → Fin (m + 1) → Sign := fun a b ↦ τ a.castSucc b.castSucc
    killLastHom (m + 1) (artinRep (m + 2) (pairSignedWord (n := m + 2) S' τ)
        (FreeGroup.of k.succ)) =
      artinRep (m + 1) (pairSignedWord (n := m + 1) (P ++ Q) τ_sub) (FreeGroup.of k) := by
  intro S' τ_sub
  dsimp only [pairSignedWord]
  rw [signedBraidWord_append (n := m + 2), signedBraidWord_append (n := m + 2),
    map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]
  have hP_sig : (fun idx : Fin (P.map Fin.castSucc).length ↦
      netSig (n := m + 2) S' τ
        ⟨idx.1, by have h := idx.2; simp only [S', List.length_append, List.length_map,
          length_topDescSweep] at h ⊢; omega⟩) =
      fun idx ↦ netSig (n := m + 1) (P ++ Q) τ_sub
        ⟨idx.1, by have h := idx.2; simp at h ⊢; omega⟩ := by
    ext idx
    have hkP : idx.1 < P.length := by simpa using idx.2
    have hcp := crossingPair_sweepForm_prefix P Q ⟨idx.1, hkP⟩
    dsimp only [netSig, τ_sub] at hcp ⊢
    rw [hcp]
  have hQ_sig : (fun idx : Fin (Q.map Fin.succ).length ↦
      netSig (n := m + 2) S' τ
        ⟨(P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl).length + idx.1,
          by have h := idx.2; simp only [S', List.length_append, List.length_map,
            length_topDescSweep] at h ⊢; omega⟩) =
      fun idx ↦ netSig (n := m + 1) (P ++ Q) τ_sub
        ⟨P.length + idx.1, by have h := idx.2; simp at h ⊢; omega⟩ := by
    ext idx
    have hkQ : idx.1 < Q.length := by simpa using idx.2
    have hcp := crossingPair_sweepForm_suffix P Q ⟨idx.1, hkQ⟩
    dsimp only [netSig, τ_sub] at hcp ⊢
    have hidx : (⟨(P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl).length + idx.1,
        by have h := idx.2; simp only [S', List.length_append, List.length_map,
          length_topDescSweep] at h ⊢; omega⟩ : Fin S'.length) =
        ⟨P.length + (m + 1) + idx.1,
          by simp only [S', List.length_append, List.length_map, length_topDescSweep]; omega⟩ :=
      Fin.ext (by simp)
    rw [hidx, hcp]
  rw [hP_sig, hQ_sig, signedBraidWord_map_castSucc]
  have hkill_cast : ∀ (b : BraidGroup (m + 1)) (z : FreeGroup (Fin (m + 2))),
      killLastHom (m + 1) (artinRep (m + 2) (castSuccHom (m + 1) b) z) =
        artinRep (m + 1) b (killLastHom (m + 1) z) := by
    intro b z
    have hm := killLastHom_artinRep_mixedBraidHom (m + 1) ⟨1, b⟩ z
    simpa [mixedBraidHom_mk] using hm
  rw [hkill_cast, ← killAt_last_eq_killLastHom]
  have hlast_eq : (Fin.last (m + 1) : Fin (m + 2)) = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
  rw [hlast_eq, killAt_artinRep_topDescSweep m (m + 1) le_rfl, killAt_zero_artinRep_map_succ,
    killAt_zero_of_succ, ← MulAut.mul_apply, ← map_mul, ← signedBraidWord_append (n := m + 1)]

/-- Ordered free-group product `∏_{q : D (π q)} x_q` over `Fin (m + 1)`. -/
def uOrd {m : ℕ} (D : Fin (m + 1) → Bool) (π : Equiv.Perm (Fin (m + 1))) :
    FreeGroup (Fin (m + 1)) :=
  ((List.finRange (m + 1)).map fun q ↦ if D (π q) then FreeGroup.of q else 1).prod

theorem uOrd_def {m : ℕ} (D : Fin (m + 1) → Bool) (π : Equiv.Perm (Fin (m + 1))) :
    uOrd D π =
      ((List.finRange (m + 1)).map fun q ↦ if D (π q) then FreeGroup.of q else 1).prod := rfl

private def uOrdPrefix {m : ℕ} (f : Fin (m + 1) → Bool) (r : ℕ) (hr : r ≤ m + 1) :
    FreeGroup (Fin (m + 1)) :=
  ((List.finRange r).map fun q ↦
    if f ⟨q.1, Nat.lt_of_lt_of_le q.2 hr⟩ then
      FreeGroup.of ⟨q.1, Nat.lt_of_lt_of_le q.2 hr⟩
    else 1).prod

private lemma uOrdPrefix_full {m : ℕ} (D : Fin (m + 1) → Bool) (π : Equiv.Perm (Fin (m + 1))) :
    uOrdPrefix (fun q ↦ D (π q)) (m + 1) le_rfl = uOrd D π := by
  simp [uOrdPrefix, uOrd]

private lemma uOrdPrefix_succ {m : ℕ} (f : Fin (m + 1) → Bool) (r : ℕ) (hr : r + 1 ≤ m + 1) :
    uOrdPrefix f (r + 1) hr =
      uOrdPrefix f r (by omega) *
        (if f ⟨r, by omega⟩ then FreeGroup.of ⟨r, by omega⟩ else 1) := by
  have hrange : List.finRange (r + 1) = (List.finRange r).map Fin.castSucc ++ [Fin.last r] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_finRange, List.length_append, List.length_map,
        List.length_singleton] at hi1 hi2
      by_cases hi : i < r
      · rw [List.getElem_append_left (by simp [hi])]
        ext; simp
      · have hieq : i = r := by omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        ext; simp
  rw [uOrdPrefix, hrange, List.map_append, List.prod_append, List.map_map, List.map_singleton,
    List.prod_singleton]
  rfl

private lemma support_uOrdPrefix_lt {m : ℕ} (f : Fin (m + 1) → Bool) (r : ℕ) (hr : r ≤ m + 1)
    (g : Fin ((m + 2) - 1)) (hgr : r ≤ g.1) (s : Sign) :
    artinRep (m + 2) (sigma g ^ s.toInt) (FreeGroup.map Fin.castSucc (uOrdPrefix f r hr)) =
      FreeGroup.map Fin.castSucc (uOrdPrefix f r hr) := by
  induction r with
  | zero => simp [uOrdPrefix]
  | succ r ih =>
    rw [uOrdPrefix_succ, map_mul, map_mul, ih (by omega) (by omega)]
    congr 1
    split_ifs with hf
    · simp only [FreeGroup.map.of]
      have h1 : (⟨r, by omega⟩ : Fin (m + 1)).castSucc ≠ strand g := by
        intro h; have hv := congrArg Fin.val h; simp [val_strand] at hv; omega
      have h2 : (⟨r, by omega⟩ : Fin (m + 1)).castSucc ≠ strandSucc g := by
        intro h; have hv := congrArg Fin.val h; simp [val_strandSucc] at hv; omega
      cases s
      · rw [Sign.toInt_pos, zpow_one, artinRep_sigma_of_ne g h1 h2]
      · rw [Sign.toInt_neg, zpow_neg_one, artinRep_inv_sigma_of_ne g h1 h2]
    · simp

private lemma artinRep_map_succ_of_zero {m : ℕ} (Q : List (Fin m))
    (σQ : Fin (Q.map Fin.succ).length → Sign) :
    artinRep (m + 2) (signedBraidWord (n := m + 2) (Q.map Fin.succ) σQ) (FreeGroup.of 0) =
      FreeGroup.of 0 := by
  induction Q with
  | nil =>
    change artinRep (m + 2) (signedBraidWord (n := m + 2) [] σQ) (FreeGroup.of 0) = _
    rw [signedBraidWord_nil (n := m + 2)]
    simp
  | cons g rest ih =>
    change artinRep (m + 2)
      (signedBraidWord (n := m + 2) (g.succ :: rest.map Fin.succ) σQ) (FreeGroup.of 0) = _
    rw [signedBraidWord_cons_eq (n := m + 2), map_mul, MulAut.mul_apply, ih]
    have h1 : (0 : Fin (m + 2)) ≠ strand (n := m + 2) g.succ := by
      intro h; have hv := congrArg Fin.val h; simp [val_strand] at hv
    have h2 : (0 : Fin (m + 2)) ≠ strandSucc (n := m + 2) g.succ := by
      intro h; have hv := congrArg Fin.val h; simp [val_strandSucc] at hv
    cases σQ ⟨0, by simp⟩
    · rw [Sign.toInt_pos, zpow_one, artinRep_sigma_of_ne (n := m + 2) g.succ h1 h2]
    · rw [Sign.toInt_neg, zpow_neg_one, artinRep_inv_sigma_of_ne (n := m + 2) g.succ h1 h2]

private lemma artinRep_topDescSweep_of_zero {m : ℕ} (f : Fin (m + 1) → Sign)
    (r : ℕ) (hr : r ≤ m + 1) :
    let σsw : Fin (topDescSweep m r hr).length → Sign :=
      fun idx ↦ f ⟨r - 1 - idx.1, by have hi := idx.2; simp at hi; omega⟩
    let w := uOrdPrefix (fun q ↦ decide (f q = .pos)) r hr
    artinRep (m + 2) (signedBraidWord (n := m + 2) (topDescSweep m r hr) σsw) (FreeGroup.of 0) =
      FreeGroup.map Fin.castSucc w * FreeGroup.of ⟨r, Nat.lt_succ_of_le hr⟩ *
        (FreeGroup.map Fin.castSucc w)⁻¹ := by
  induction r with
  | zero =>
    dsimp only [topDescSweep]
    rw [signedBraidWord_nil (n := m + 2)]
    simp [uOrdPrefix]
  | succ r ih =>
    intro σsw w
    have hcons : signedBraidWord (n := m + 2) (topDescSweep m (r + 1) hr) σsw =
        sigma (n := m + 2) ⟨r, by omega⟩ ^ (σsw ⟨0, by simp⟩).toInt *
          signedBraidWord (n := m + 2) (topDescSweep m r (by omega))
            (fun k ↦ σsw ⟨k.1 + 1, by
              have hk := k.2; simp only [topDescSweep, List.length_cons] at hk ⊢; omega⟩) := by
      dsimp only [topDescSweep] at σsw ⊢
      exact signedBraidWord_cons_eq _ _ _
    rw [hcons, map_mul, MulAut.mul_apply]
    have hrest_sig : (fun k : Fin (topDescSweep m r (by omega)).length ↦
          σsw ⟨k.1 + 1, by
            have hk := k.2; simp only [topDescSweep, List.length_cons] at hk ⊢; omega⟩) =
        fun idx ↦ f ⟨r - 1 - idx.1, by have hi := idx.2; simp at hi; omega⟩ := by
      ext idx; dsimp only [σsw]; congr 1; ext; dsimp only; omega
    rw [hrest_sig, ih (by omega)]
    set wr := uOrdPrefix (fun q ↦ decide (f q = .pos)) r (by omega)
    set g : Fin ((m + 2) - 1) := ⟨r, by omega⟩
    have hfix := support_uOrdPrefix_lt (fun q ↦ decide (f q = .pos)) r (by omega) g le_rfl
      (σsw ⟨0, by simp⟩)
    have hs0 : σsw ⟨0, by simp⟩ = f ⟨r, by omega⟩ :=
      congrArg f (Fin.ext (by dsimp only; omega))
    have hstrand : (⟨r, Nat.lt_succ_of_le (by omega)⟩ : Fin (m + 2)) = strand g :=
      Fin.ext (val_strand g).symm
    have hss : strandSucc g = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := Fin.ext (val_strandSucc g)
    rw [map_mul, map_mul, map_inv, hfix, hs0, hstrand]
    cases hf : f ⟨r, by omega⟩
    · simp only [Sign.toInt_pos, zpow_one, artinRep_sigma_strand, hss]
      have hw : w = wr * FreeGroup.of ⟨r, by omega⟩ := by
        dsimp only [w]; rw [uOrdPrefix_succ]; simp [hf, wr]
      rw [hw, map_mul, FreeGroup.map.of]
      have hcast : (⟨r, by omega⟩ : Fin (m + 1)).castSucc = strand g :=
        Fin.ext (val_strand g).symm
      rw [hcast]
      dsimp only [wr]
      group
    · simp only [Sign.toInt_neg, zpow_neg_one, artinRep_inv_sigma_strand, hss]
      have hw : w = wr := by
        dsimp only [w]; rw [uOrdPrefix_succ]; simp [hf, wr]
      rw [hw]

theorem artinRep_sweepForm_of_zero {m : ℕ} (P Q : List (Fin m))
    (τ : Fin (m + 2) → Fin (m + 2) → Sign) :
    let S' := P.map Fin.castSucc ++ topDescSweep m (m + 1) le_rfl ++ Q.map Fin.succ
    let τ_sub : Fin (m + 1) → Fin (m + 1) → Sign := fun a b ↦ τ a.castSucc b.castSucc
    let D : Fin (m + 1) → Bool := fun a ↦ decide (τ a.castSucc (Fin.last (m + 1)) = .pos)
    let WS := artinRep (m + 1) (pairSignedWord (n := m + 1) P τ_sub)
      (uOrd D (wordPerm (n := m + 1) P))
    artinRep (m + 2) (pairSignedWord (n := m + 2) S' τ) (FreeGroup.of 0) =
      FreeGroup.map Fin.castSucc WS * FreeGroup.of (Fin.last (m + 1)) *
        (FreeGroup.map Fin.castSucc WS)⁻¹ := by
  intro S' τ_sub D WS
  dsimp only [pairSignedWord]
  rw [signedBraidWord_append (n := m + 2), signedBraidWord_append (n := m + 2),
    map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, artinRep_map_succ_of_zero]
  have hP_sig : (fun idx : Fin (P.map Fin.castSucc).length ↦
      netSig (n := m + 2) S' τ
        ⟨idx.1, by have h := idx.2; simp only [S', List.length_append, List.length_map,
          length_topDescSweep] at h ⊢; omega⟩) =
      fun idx ↦ netSig (n := m + 1) P τ_sub ⟨idx.1, by simpa using idx.2⟩ := by
    ext idx
    have hkP : idx.1 < P.length := by simpa using idx.2
    have hcp1 := crossingPair_sweepForm_prefix P Q ⟨idx.1, hkP⟩
    have hcp2 : crossingPair (n := m + 1) (P ++ Q) ⟨idx.1, by simp; omega⟩ =
        crossingPair (n := m + 1) P ⟨idx.1, hkP⟩ := by
      simp only [crossingPair_def, config_def, Fin.getElem_fin,
        List.take_append_of_le_length (Nat.le_of_lt hkP), List.getElem_append_left hkP]
      rfl
    dsimp only [netSig, τ_sub] at hcp1 ⊢
    rw [hcp1, hcp2]
  let fP : Fin (m + 1) → Sign :=
    fun q ↦ τ ((wordPerm (n := m + 1) P q).castSucc) (Fin.last (m + 1))
  have hsw_sig : (fun idx : Fin (topDescSweep m (m + 1) le_rfl).length ↦
      netSig (n := m + 2) S' τ
        ⟨(P.map Fin.castSucc).length + idx.1, by
          have h := idx.2; simp only [S', List.length_append, List.length_map,
            length_topDescSweep] at h ⊢; omega⟩) =
      fun idx ↦ fP ⟨(m + 1) - 1 - idx.1, by have hi := idx.2; simp at hi; omega⟩ := by
    ext idx
    have hj : idx.1 < m + 1 := by simpa using idx.2
    have hcp := crossingPair_sweepForm_mid P Q ⟨idx.1, hj⟩
    dsimp only [netSig, fP] at hcp ⊢
    have hidx : (⟨(P.map Fin.castSucc).length + idx.1, by
        have h := idx.2; simp only [S', List.length_append, List.length_map,
          length_topDescSweep] at h ⊢; omega⟩ : Fin S'.length) =
        ⟨P.length + idx.1, by simp [S']; omega⟩ := Fin.ext (by simp)
    rw [hidx, hcp]
    rfl
  rw [hP_sig, hsw_sig, signedBraidWord_map_castSucc]
  have hsw := artinRep_topDescSweep_of_zero fP (m + 1) le_rfl
  dsimp only [fP] at hsw ⊢
  rw [hsw, uOrdPrefix_full D (wordPerm (n := m + 1) P)]
  have hlast : (⟨m + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
  rw [hlast]
  simp only [map_mul, map_inv, artinRep_castSuccHom_map_castSucc, artinRep_castSuccHom_of_last,
    WS, pairSignedWord]

end SweepDecompositionAndArtin

end Papers.arxiv_2104_12715
