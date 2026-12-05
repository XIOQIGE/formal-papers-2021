module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Salkinder, "$n \times n \times n$
   Rubik's Cubes and God's Number", arXiv:2112.08602, https://arxiv.org/abs/2112.08602. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08602.SliceEquivariance
public import Papers.arxiv_2112_08602.TemplateSliceGenerators
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Quotient Isomorphism and Intrinsic Cubie-Reassembly Space $\mathcal{S}_{\mathrm{conf}}$

This module proves the first isomorphism theorem
$\mathbf{G}_n \cong \mathbf{M}_n / \ker(\varphi)$ from Section 2,
defines the chiral 3D cube rotation group `RubiksCube.RotFaceGroup` on `Face`, and constructs the
intrinsic cubie-reassembly subgroup `RubiksCube.ConfigGroup n` ($\mathcal{S}_{\mathrm{conf}}$)
directly on `Sticker n`, together with cubie-position classification (`SameCubie`) and
`CubeGroup n`-orbit transitivity.
-/

@[expose] public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Section 2: Move Homomorphism Quotient $\mathbf{G}_n \cong \mathbf{M}_n / \ker(\varphi)$ -/

/-- First isomorphism theorem for $\varphi : \mathbf{M}_n \to \mathbf{S}_{6n^2}$
(`main.tex:213-217`): the Rubik's Cube group $\mathbf{G}_n = \varphi(\mathbf{M}_n)$ is canonically
isomorphic to $\mathbf{M}_n / \ker(\varphi)$. -/
noncomputable def cubeGroup_mulEquiv_quotient_ker (n : ℕ) :
    CubeGroup n ≃* FreeGroup (Face × Fin (n / 2)) ⧸ (sliceTurnHom n).ker :=
  (QuotientGroup.quotientKerEquivRange (sliceTurnHom n)).symm

/-- Non-injectivity witness for $\varphi$ (`main.tex:217-218`): for $n \ge 2$, the fourth power
of an outer face generator in $\mathbf{M}_n$ is non-trivial in the free group yet lies in
$\ker(\varphi)$. -/
theorem pow_four_mem_ker_sliceTurnHom {n : ℕ} (hn : 2 ≤ n) (f : Face) :
    let g := FreeGroup.of (f, (⟨0, Nat.div_pos hn two_pos⟩ : Fin (n / 2)))
    g ^ 4 ≠ 1 ∧ g ^ 4 ∈ (sliceTurnHom n).ker := by
  intro g
  refine ⟨?_, ?_⟩
  · intro h
    let liftZ : FreeGroup (Face × Fin (n / 2)) →* Multiplicative ℤ :=
      FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
    have hnorm := congrArg liftZ h
    simp [g, liftZ] at hnorm
  · rw [MonoidHom.mem_ker, map_pow, sliceTurnHom_of]
    exact sliceTurn_pow_four n f ⟨0, by omega⟩

private lemma perm_inv_apply_self {α : Type*} (σ : Equiv.Perm α) (x : α) :
    σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

/-! ### Chiral 3D Cube Rotations on `Face` -/

/-- The 90-degree clockwise face-normal permutation induced by viewing from outside face `f`. -/
def rotFacePerm (f : Face) : Equiv.Perm Face where
  toFun := rotFace f
  invFun := rotFace f.opp
  left_inv := rotFace_opp' f
  right_inv := rotFace_opp f

@[simp, grind =]
theorem rotFacePerm_apply (f g : Face) : rotFacePerm f g = rotFace f g := rfl

@[simp]
theorem rotFacePerm_symm (f : Face) : (rotFacePerm f).symm = rotFacePerm f.opp := by
  ext g
  rfl

/-- Predicate characterizing chiral 3D rotations of the cube on `Face`: those permutations of faces
that commute equivariantly with the right-handed 90-degree rotation operator `rotFace`. -/
def IsChiralFaceRot (r : Equiv.Perm Face) : Prop :=
  ∀ f g : Face, r (rotFace f g) = rotFace (r f) (r g)

/-- Scoped typeclass instance `instDecidablePredIsChiralFaceRot`. -/
scoped instance instDecidablePredIsChiralFaceRot : DecidablePred IsChiralFaceRot := by
  intro r
  unfold IsChiralFaceRot
  infer_instance

/-- The chiral 3D rotation subgroup $SO(3)_{\mathrm{cube}} \le \mathrm{Sym}(\mathrm{Face})$ of order
24 acting on cube faces. -/
def RotFaceGroup : Subgroup (Equiv.Perm Face) where
  carrier := {r | IsChiralFaceRot r}
  one_mem' _ _ := rfl
  mul_mem' {r₁ r₂} hr₁ hr₂ f g := by
    change r₁ (r₂ (rotFace f g)) = rotFace (r₁ (r₂ f)) (r₁ (r₂ g))
    rw [hr₂ f g, hr₁ (r₂ f) (r₂ g)]
  inv_mem' {r} hr f g := by
    apply r.injective
    have h1 : r (r⁻¹ (rotFace f g)) = rotFace f g := r.apply_symm_apply _
    have h2 : r (rotFace (r⁻¹ f) (r⁻¹ g)) = rotFace (r (r⁻¹ f)) (r (r⁻¹ g)) := hr _ _
    have hf : r (r⁻¹ f) = f := r.apply_symm_apply f
    have hg : r (r⁻¹ g) = g := r.apply_symm_apply g
    rw [h1, h2, hf, hg]

theorem rotFacePerm_mem_rotFaceGroup (f : Face) : rotFacePerm f ∈ RotFaceGroup := by
  intro a b
  cases f
  all_goals cases a
  all_goals cases b
  all_goals rfl

/-- Six whole-cube rotation words sending each cube face to `.F`. -/
def faceToFWords : List (List Face) :=
  [[], [.U, .U], [.U], [.U, .U, .U], [.R, .R, .R], [.R]]

/-- Complete 24-element list of chiral whole-cube rotation words representing $SO(3)$ cube
symmetries. -/
def chiralFaceWords : List (List Face) :=
  ([[], [.F], [.F, .F], [.F, .F, .F]]).flatMap fun wF ↦
    faceToFWords.map fun w ↦ w ++ wF

private def evalRotWord (w : List Face) (g : Face) : Face :=
  w.foldl (fun acc f ↦ rotFace f acc) g

private lemma seqPerm_rotFacePerm_apply (w : List Face) (g : Face) :
    seqPerm (w.map rotFacePerm) g = evalRotWord w g := by
  rw [seqPerm_apply, evalRotWord]
  induction w generalizing g with
  | nil => rfl
  | cons f w ih =>
    simp only [List.map_cons, List.foldl_cons, rotFacePerm_apply]
    exact ih (rotFace f g)

/-- Explicit 24-element enumeration of the chiral cube rotation group `RotFaceGroup`. -/
def chiralFaceRotList : List (Equiv.Perm Face) :=
  chiralFaceWords.map fun w ↦ seqPerm (w.map rotFacePerm)

private def reconstructFaceRot (f₀ f₁ : Face) : Face → Face
  | .F => f₀
  | .U => f₁
  | .R => rotFace f₀ f₁
  | .D => rotFace f₀ (rotFace f₀ f₁)
  | .L => rotFace f₀ (rotFace f₀ (rotFace f₀ f₁))
  | .B => rotFace f₁ (rotFace f₀ (rotFace f₀ (rotFace f₀ f₁)))

private lemma eq_reconstructFaceRot_of_chiral {r : Equiv.Perm Face} (hr : IsChiralFaceRot r)
    (g : Face) : r g = reconstructFaceRot (r .F) (r .U) g := by
  have hR : r .R = rotFace (r .F) (r .U) := hr .F .U
  have hD : r .D = rotFace (r .F) (r .R) := hr .F .R
  have hL : r .L = rotFace (r .F) (r .D) := hr .F .D
  have hB : r .B = rotFace (r .U) (r .L) := hr .U .L
  cases g with
  | F => rfl
  | U => rfl
  | R => exact hR
  | D => rw [hD, hR]; rfl
  | L => rw [hL, hD, hR]; rfl
  | B => rw [hB, hL, hD, hR]; rfl

private lemma reconstructFaceRot_mem_words :
    ∀ f₀ f₁ : Face,
      (∀ a b : Face, reconstructFaceRot f₀ f₁ a = reconstructFaceRot f₀ f₁ b → a = b) →
      ∃ w ∈ chiralFaceWords, ∀ g : Face, reconstructFaceRot f₀ f₁ g = evalRotWord w g := by
  decide

theorem mem_rotFaceGroup_iff_mem_list (r : Equiv.Perm Face) :
    r ∈ RotFaceGroup ↔ r ∈ chiralFaceRotList := by
  constructor
  · intro hr
    have heq := eq_reconstructFaceRot_of_chiral hr
    have hinj : ∀ a b : Face,
        reconstructFaceRot (r .F) (r .U) a = reconstructFaceRot (r .F) (r .U) b → a = b := by
      intro a b hab
      exact r.injective ((heq a).trans (hab.trans (heq b).symm))
    obtain ⟨w, hw, hfg⟩ := reconstructFaceRot_mem_words (r .F) (r .U) hinj
    have hrw : r = seqPerm (w.map rotFacePerm) := by
      apply Equiv.Perm.ext
      intro g
      rw [heq g, hfg g, seqPerm_rotFacePerm_apply]
    rw [hrw, chiralFaceRotList]
    exact List.mem_map_of_mem hw
  · intro hr
    rw [chiralFaceRotList] at hr
    rcases List.mem_map.mp hr with ⟨w, _, rfl⟩
    have hcl : seqPerm (w.map rotFacePerm) ∈ Subgroup.closure {rotFacePerm f | f : Face} := by
      refine seqPerm_mem_closure fun g hg ↦ ?_
      rcases List.mem_map.mp hg with ⟨f, _, rfl⟩
      exact Subgroup.subset_closure ⟨f, rfl⟩
    have hle : Subgroup.closure {rotFacePerm f | f : Face} ≤ RotFaceGroup := by
      rw [Subgroup.closure_le]
      rintro _ ⟨f, rfl⟩
      exact rotFacePerm_mem_rotFaceGroup f
    exact hle hcl

theorem rotFaceGroup_eq_closure :
    RotFaceGroup = Subgroup.closure {rotFacePerm f | f : Face} := by
  apply le_antisymm
  · intro r hr
    have hmem := (mem_rotFaceGroup_iff_mem_list r).mp hr
    rw [chiralFaceRotList] at hmem
    rcases List.mem_map.mp hmem with ⟨w, _, rfl⟩
    refine seqPerm_mem_closure fun g hg ↦ ?_
    rcases List.mem_map.mp hg with ⟨f, _, rfl⟩
    exact Subgroup.subset_closure ⟨f, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨f, rfl⟩
    exact rotFacePerm_mem_rotFaceGroup f

/-! ### Finite Chiral Cubie-Orientation Lemmas -/

private lemma evalRotWord_cornerSticker_shift :
    ∀ w ∈ chiralFaceWords, ∀ c₁ c₂ : CornerPos,
      (∃ o₀ : ZMod 3, evalRotWord w (cornerStickerFace (c₁, 0)) =
        cornerStickerFace (c₂, o₀)) →
      (∃ o₁ : ZMod 3, evalRotWord w (cornerStickerFace (c₁, 1)) =
        cornerStickerFace (c₂, o₁)) →
      (∃ o₂ : ZMod 3, evalRotWord w (cornerStickerFace (c₁, 2)) =
        cornerStickerFace (c₂, o₂)) →
      ∃ x₀ : ZMod 3, ∀ o : ZMod 3,
        evalRotWord w (cornerStickerFace (c₁, o)) = cornerStickerFace (c₂, o + x₀) := by
  decide

theorem chiralRot_cornerSticker_shift :
    ∀ r ∈ chiralFaceRotList, ∀ c₁ c₂ : CornerPos,
      (∀ o : ZMod 3, ∃ o' : ZMod 3, r (cornerStickerFace (c₁, o)) = cornerStickerFace (c₂, o')) →
      ∃ x₀ : ZMod 3, ∀ o : ZMod 3,
        r (cornerStickerFace (c₁, o)) = cornerStickerFace (c₂, o + x₀) := by
  intro r hr c₁ c₂ hall
  rw [chiralFaceRotList] at hr
  rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
  have h0 : ∃ o₀ : ZMod 3, evalRotWord w (cornerStickerFace (c₁, 0)) =
      cornerStickerFace (c₂, o₀) := by
    rw [← seqPerm_rotFacePerm_apply]
    exact hall 0
  have h1 : ∃ o₁ : ZMod 3, evalRotWord w (cornerStickerFace (c₁, 1)) =
      cornerStickerFace (c₂, o₁) := by
    rw [← seqPerm_rotFacePerm_apply]
    exact hall 1
  have h2 : ∃ o₂ : ZMod 3, evalRotWord w (cornerStickerFace (c₁, 2)) =
      cornerStickerFace (c₂, o₂) := by
    rw [← seqPerm_rotFacePerm_apply]
    exact hall 2
  obtain ⟨x₀, hx₀⟩ := evalRotWord_cornerSticker_shift w hw c₁ c₂ h0 h1 h2
  refine ⟨x₀, fun o ↦ ?_⟩
  rw [seqPerm_rotFacePerm_apply]
  exact hx₀ o

private lemma exists_evalRotWord_corner_base :
    ∀ (c : CornerPos) (x₀ : ZMod 3),
      ∃ w ∈ chiralFaceWords, ∀ o : ZMod 3,
        evalRotWord w (cornerStickerFace ((true, true, true), o)) =
          cornerStickerFace (c, o + x₀) := by
  decide

private lemma exists_chiralRot_of_words {w₁ w₂ : List Face} (hw₁ : w₁ ∈ chiralFaceWords)
    (hw₂ : w₂ ∈ chiralFaceWords) :
    ∃ r ∈ chiralFaceRotList, ∀ f : Face, r (evalRotWord w₁ f) = evalRotWord w₂ f := by
  let r₁ := seqPerm (w₁.map rotFacePerm)
  let r₂ := seqPerm (w₂.map rotFacePerm)
  have hr₁ : r₁ ∈ RotFaceGroup :=
    (mem_rotFaceGroup_iff_mem_list r₁).mpr (by
      rw [chiralFaceRotList]
      exact List.mem_map_of_mem hw₁)
  have hr₂ : r₂ ∈ RotFaceGroup :=
    (mem_rotFaceGroup_iff_mem_list r₂).mpr (by
      rw [chiralFaceRotList]
      exact List.mem_map_of_mem hw₂)
  refine ⟨r₂ * r₁⁻¹,
    (mem_rotFaceGroup_iff_mem_list _).mp (RotFaceGroup.mul_mem hr₂ (RotFaceGroup.inv_mem hr₁)),
    fun f ↦ ?_⟩
  rw [← seqPerm_rotFacePerm_apply w₁ f, Equiv.Perm.mul_apply, perm_inv_apply_self,
    seqPerm_rotFacePerm_apply]

theorem exists_chiralRot_cornerSticker (c₁ c₂ : CornerPos) (x₀ : ZMod 3) :
    ∃ r ∈ chiralFaceRotList, ∀ o : ZMod 3,
      r (cornerStickerFace (c₁, o)) = cornerStickerFace (c₂, o + x₀) := by
  obtain ⟨w₁, hw₁, h₁⟩ := exists_evalRotWord_corner_base c₁ 0
  obtain ⟨w₂, hw₂, h₂⟩ := exists_evalRotWord_corner_base c₂ x₀
  obtain ⟨r, hr, hrf⟩ := exists_chiralRot_of_words hw₁ hw₂
  refine ⟨r, hr, fun o ↦ ?_⟩
  have h₁o : evalRotWord w₁ (cornerStickerFace ((true, true, true), o)) =
      cornerStickerFace (c₁, o) := (h₁ o).trans (by rw [add_zero])
  rw [← h₁o, hrf, h₂ o]

private lemma exists_evalRotWord_singleEdge_base :
    ∀ (e : SingleEdgePos) (z₀ : ZMod 2),
      ∃ w ∈ chiralFaceWords, ∀ o : ZMod 2,
        evalRotWord w (singleEdgeStickerFace ((Axis.x, true, true), o)) =
          singleEdgeStickerFace (e, o + z₀) := by
  decide

theorem exists_chiralRot_singleEdgeSticker (e₁ e₂ : SingleEdgePos) (z₀ : ZMod 2) :
    ∃ r ∈ chiralFaceRotList, ∀ o : ZMod 2,
      r (singleEdgeStickerFace (e₁, o)) = singleEdgeStickerFace (e₂, o + z₀) := by
  obtain ⟨w₁, hw₁, h₁⟩ := exists_evalRotWord_singleEdge_base e₁ 0
  obtain ⟨w₂, hw₂, h₂⟩ := exists_evalRotWord_singleEdge_base e₂ z₀
  obtain ⟨r, hr, hrf⟩ := exists_chiralRot_of_words hw₁ hw₂
  refine ⟨r, hr, fun o ↦ ?_⟩
  have h₁o : evalRotWord w₁ (singleEdgeStickerFace ((Axis.x, true, true), o)) =
      singleEdgeStickerFace (e₁, o) := (h₁ o).trans (by rw [add_zero])
  rw [← h₁o, hrf, h₂ o]

private lemma exists_evalRotWord_coupledEdge_base :
    ∀ (e : CoupledEdgePos) (y₀ : ZMod 2),
      ∃ w ∈ chiralFaceWords, ∀ o : ZMod 2,
        evalRotWord w (coupledEdgeStickerFace ((Axis.x, true, true, true), o)) =
          coupledEdgeStickerFace (e, o + y₀) := by
  decide

theorem exists_chiralRot_coupledEdgeSticker (e₁ e₂ : CoupledEdgePos) (y₀ : ZMod 2) :
    ∃ r ∈ chiralFaceRotList, ∀ o : ZMod 2,
      r (coupledEdgeStickerFace (e₁, o)) = coupledEdgeStickerFace (e₂, o + y₀) := by
  obtain ⟨w₁, hw₁, h₁⟩ := exists_evalRotWord_coupledEdge_base e₁ 0
  obtain ⟨w₂, hw₂, h₂⟩ := exists_evalRotWord_coupledEdge_base e₂ y₀
  obtain ⟨r, hr, hrf⟩ := exists_chiralRot_of_words hw₁ hw₂
  refine ⟨r, hr, fun o ↦ ?_⟩
  have h₁o : evalRotWord w₁ (coupledEdgeStickerFace ((Axis.x, true, true, true), o)) =
      coupledEdgeStickerFace (e₁, o) := (h₁ o).trans (by rw [add_zero])
  rw [← h₁o, hrf, h₂ o]

private lemma exists_evalRotWord_face_base :
    ∀ f : Face, ∃ w ∈ chiralFaceWords, evalRotWord w .F = f := by
  decide

theorem exists_chiralRot_face (f₁ f₂ : Face) :
    ∃ r ∈ chiralFaceRotList, r f₁ = f₂ := by
  obtain ⟨w₁, hw₁, h₁⟩ := exists_evalRotWord_face_base f₁
  obtain ⟨w₂, hw₂, h₂⟩ := exists_evalRotWord_face_base f₂
  obtain ⟨r, hr, hrf⟩ := exists_chiralRot_of_words hw₁ hw₂
  exact ⟨r, hr, by rw [← h₁, hrf, h₂]⟩

theorem cornerStickerFace_inj (c : CornerPos) :
    Function.Injective fun o : ZMod 3 ↦ cornerStickerFace (c, o) := by
  intro o₁ o₂ h
  revert c o₁ o₂ h
  decide

theorem singleEdgeStickerFace_inj (e : SingleEdgePos) :
    Function.Injective fun o : ZMod 2 ↦ singleEdgeStickerFace (e, o) := by
  intro o₁ o₂ h
  revert e o₁ o₂ h
  decide

theorem coupledEdgeStickerFace_inj (e : CoupledEdgePos) :
    Function.Injective fun o : ZMod 2 ↦ coupledEdgeStickerFace (e, o) := by
  intro o₁ o₂ h
  revert e o₁ o₂ h
  decide

private lemma zmod2_ne_add_one : ∀ a b : ZMod 2, b ≠ a → b = 1 + a := by
  decide

theorem zmod2_bijective_eq_add {φ : ZMod 2 → ZMod 2} (hφ : Function.Injective φ) :
    ∀ o : ZMod 2, φ o = o + φ 0 := by
  intro o
  fin_cases o
  · exact (zero_add (φ 0)).symm
  · exact zmod2_ne_add_one (φ 0) (φ 1) (hφ.ne (by decide))

/-! ### Intrinsic Geometric Definition of $\mathcal{S}_{\mathrm{conf}}$ (`ConfigGroup n`) -/

/-- A sticker permutation `g : Equiv.Perm (Sticker n)` is a valid orbit-preserving cubie
reassembly (`main.tex:219-220`) if for every sticker `s`:
1. The cubie position `(g s).pos` lies in the `CubeGroup n`-orbit of the cubie position `s.pos`.
2. There is a chiral 3D cube rotation `r ∈ RotFaceGroup` moving every sticker `t` on the same
   cubie (`t.pos = s.pos`) to the destination cubie `(g s).pos` with rotated face normal `r t.norm`.
-/
def IsCubieReassembly (n : ℕ) (g : Equiv.Perm (Sticker n)) : Prop :=
  ∀ s : Sticker n,
    (∃ m ∈ CubeGroup n, (m s).pos = (g s).pos) ∧
    (∃ r ∈ RotFaceGroup, ∀ t : Sticker n, t.pos = s.pos →
      (g t).pos = (g s).pos ∧ (g t).norm = r t.norm)

/-- Every slice rotation preserves cubie coherence (`t.pos = s.pos → (m t).pos = (m s).pos`). -/
theorem cubeGroup_pos_coherent {n : ℕ} {m : Equiv.Perm (Sticker n)} (hm : m ∈ CubeGroup n) :
    ∀ {s t : Sticker n}, t.pos = s.pos → (m t).pos = (m s).pos := by
  rw [cubeGroup_eq_closure] at hm
  induction hm using Subgroup.closure_induction with
  | mem ρ hρ =>
    obtain ⟨f, k, rfl⟩ := hρ
    intro s t hts
    by_cases hs : s.pos f.axis =
        sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
    · have ht : t.pos f.axis =
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by rw [hts, hs]
      rw [sliceTurn_apply_of_mem_pos ht, sliceTurn_apply_of_mem_pos hs, hts]
    · have ht : t.pos f.axis ≠
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by rwa [hts]
      rw [sliceTurn_apply_of_not_mem ht, sliceTurn_apply_of_not_mem hs, hts]
  | one =>
    intro s t hts
    exact hts
  | mul x y _ _ ihx ihy =>
    intro s t hts
    exact ihx (ihy hts)
  | inv x _ ihx =>
    have hpow : ∀ (j : ℕ) {s t : Sticker n},
        t.pos = s.pos → ((x ^ j) t).pos = ((x ^ j) s).pos := by
      intro j
      induction j with
      | zero => intro s t hts; exact hts
      | succ j ihj =>
        intro s t hts
        simp only [pow_succ, Equiv.Perm.mul_apply]
        exact ihj (ihx hts)
    intro s t hts
    have hd : 1 ≤ orderOf x := orderOf_pos x
    have hinv_eq : x⁻¹ = x ^ (orderOf x - 1) := by
      apply mul_left_cancel (a := x)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hd, pow_orderOf_eq_one]
    rw [hinv_eq]
    exact hpow (orderOf x - 1) hts

theorem isCubieReassembly_one (n : ℕ) : IsCubieReassembly n 1 := by
  intro s
  refine ⟨⟨1, (CubeGroup n).one_mem, rfl⟩, ⟨1, RotFaceGroup.one_mem, fun t ht ↦ ⟨ht, rfl⟩⟩⟩

theorem isCubieReassembly_mul {n : ℕ} {g₁ g₂ : Equiv.Perm (Sticker n)}
    (hg₁ : IsCubieReassembly n g₁) (hg₂ : IsCubieReassembly n g₂) :
    IsCubieReassembly n (g₁ * g₂) := by
  intro s
  obtain ⟨⟨m₂, hm₂, hpos₂⟩, ⟨r₂, hr₂, hrot₂⟩⟩ := hg₂ s
  obtain ⟨⟨m₁, hm₁, hpos₁⟩, ⟨r₁, hr₁, hrot₁⟩⟩ := hg₁ (g₂ s)
  refine ⟨⟨m₁ * m₂, (CubeGroup n).mul_mem hm₁ hm₂, ?_⟩,
    ⟨r₁ * r₂, RotFaceGroup.mul_mem hr₁ hr₂, fun t ht ↦ ?_⟩⟩
  · simp only [Equiv.Perm.mul_apply]
    rw [cubeGroup_pos_coherent hm₁ hpos₂, hpos₁]
  · obtain ⟨htp, htn⟩ := hrot₂ t ht
    obtain ⟨hgp, hgn⟩ := hrot₁ (g₂ t) htp
    exact ⟨hgp, hgn.trans (by rw [htn]; rfl)⟩

theorem isCubieReassembly_inv {n : ℕ} {g : Equiv.Perm (Sticker n)}
    (hg : IsCubieReassembly n g) : IsCubieReassembly n g⁻¹ := by
  have hd : 1 ≤ orderOf g := orderOf_pos g
  have hinv_eq : g⁻¹ = g ^ (orderOf g - 1) := by
    apply mul_left_cancel (a := g)
    rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hd, pow_orderOf_eq_one]
  rw [hinv_eq]
  have hpow : ∀ k : ℕ, IsCubieReassembly n (g ^ k) := by
    intro k
    induction k with
    | zero => simpa using isCubieReassembly_one n
    | succ k ih =>
      rw [pow_succ]
      exact isCubieReassembly_mul ih hg
  exact hpow (orderOf g - 1)

/-- The space of configurations $\mathcal{S}_{\mathrm{conf}}(n)$ (`main.tex:219-220`) as a subgroup
of `Equiv.Perm (Sticker n)`. -/
def ConfigGroup (n : ℕ) : Subgroup (Equiv.Perm (Sticker n)) where
  carrier := {g | IsCubieReassembly n g}
  one_mem' := isCubieReassembly_one n
  mul_mem' := isCubieReassembly_mul
  inv_mem' := isCubieReassembly_inv

/-- Scoped typeclass instance `instFintypeConfigGroup`. -/
noncomputable scoped instance instFintypeConfigGroup (n : ℕ) : Fintype (ConfigGroup n) :=
  Fintype.ofFinite (ConfigGroup n)

@[simp]
theorem mem_configGroup_iff {n : ℕ} {g : Equiv.Perm (Sticker n)} :
    g ∈ ConfigGroup n ↔ IsCubieReassembly n g := Iff.rfl

/-- Every slice turn is a valid cubie reassembly (`main.tex:220`). -/
theorem sliceTurn_isCubieReassembly (n : ℕ) (f : Face) (k : Fin (n / 2)) :
    IsCubieReassembly n (sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩) := by
  let m := sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
  intro s
  refine ⟨⟨m, sliceTurn_mem_cubeGroup n f k, rfl⟩, ?_⟩
  by_cases hs : s.pos f.axis =
      sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
  · refine ⟨rotFacePerm f, rotFacePerm_mem_rotFaceGroup f, fun t ht ↦ ?_⟩
    have ht' : t.pos f.axis =
        sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by rw [ht, hs]
    exact ⟨by rw [sliceTurn_apply_of_mem_pos ht', sliceTurn_apply_of_mem_pos hs, ht],
      by rw [sliceTurn_apply_of_mem_norm ht', rotFacePerm_apply]⟩
  · refine ⟨1, RotFaceGroup.one_mem, fun t ht ↦ ?_⟩
    have ht' : t.pos f.axis ≠
        sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by rwa [ht]
    rw [sliceTurn_apply_of_not_mem ht', sliceTurn_apply_of_not_mem hs, Equiv.Perm.one_apply]
    exact ⟨ht, rfl⟩

/-- $\mathbf{G}_n \le \mathcal{S}_{\mathrm{conf}}(n)$ (`main.tex:220`). -/
theorem cubeGroup_le_configGroup (n : ℕ) : CubeGroup n ≤ ConfigGroup n := by
  rw [cubeGroup_eq_closure, Subgroup.closure_le]
  rintro _ ⟨f, k, rfl⟩
  exact sliceTurn_isCubieReassembly n f k

/-! ### Cubie Identification and Orbit Transitivity on `OrbitSticker n` -/

/-- Tagged cubie-orbit identifier for `OrbitSticker n`. -/
inductive CubieOrbitTag (n : ℕ) : Type
  | corner
  | singleEdge
  | coupledEdge (i : CoupledSliceIdx n)
  | centerCorner (i : CoupledSliceIdx n)
  | centerEdge (p : CenterEdgeOrbitIdx n)
  | fixedCenter (f : Face)
  deriving DecidableEq

/-- Maps each `OrbitSticker n` slot to its cubie-orbit tag. -/
def orbitTag {n : ℕ} : OrbitSticker n → CubieOrbitTag n
  | .corner _ => .corner
  | .singleEdge _ _ => .singleEdge
  | .coupledEdge i _ => .coupledEdge i
  | .centerCorner i _ => .centerCorner i
  | .centerEdge p _ => .centerEdge p
  | .fixedCenter _ f => .fixedCenter f

/-- Equivalence relation on `OrbitSticker n` identifying stickers that belong to the same physical
cubie. -/
def SameCubie {n : ℕ} : OrbitSticker n → OrbitSticker n → Prop
  | .corner s₁, .corner s₂ => s₁.1 = s₂.1
  | .singleEdge _ s₁, .singleEdge _ s₂ => s₁.1 = s₂.1
  | .coupledEdge i₁ s₁, .coupledEdge i₂ s₂ => i₁ = i₂ ∧ s₁.1 = s₂.1
  | .centerCorner i₁ p₁, .centerCorner i₂ p₂ => i₁ = i₂ ∧ p₁ = p₂
  | .centerEdge p₁ q₁, .centerEdge p₂ q₂ => p₁ = p₂ ∧ q₁ = q₂
  | .fixedCenter _ f₁, .fixedCenter _ f₂ => f₁ = f₂
  | _, _ => False

theorem sameCubie_def {n : ℕ} (x y : OrbitSticker n) :
    SameCubie x y = match x, y with
      | .corner s₁, .corner s₂ => s₁.1 = s₂.1
      | .singleEdge _ s₁, .singleEdge _ s₂ => s₁.1 = s₂.1
      | .coupledEdge i₁ s₁, .coupledEdge i₂ s₂ => i₁ = i₂ ∧ s₁.1 = s₂.1
      | .centerCorner i₁ p₁, .centerCorner i₂ p₂ => i₁ = i₂ ∧ p₁ = p₂
      | .centerEdge p₁ q₁, .centerEdge p₂ q₂ => p₁ = p₂ ∧ q₁ = q₂
      | .fixedCenter _ f₁, .fixedCenter _ f₂ => f₁ = f₂
      | _, _ => False := by
  cases x
  all_goals cases y
  all_goals rfl

private def boundaryAxes (n : ℕ) (v : Axis → ℤ) : Finset Axis :=
  Finset.univ.filter fun a : Axis ↦ |v a| = (n : ℤ) - 1

private lemma boundaryAxes_corner {n : ℕ} (hn : 2 ≤ n) (s : CornerSticker) :
    boundaryAxes n (orbitToSticker hn (.corner s)).pos = Finset.univ := by
  have hR : 0 < (n : ℤ) - 1 := by omega
  ext a
  simp only [boundaryAxes, Finset.mem_filter, Finset.mem_univ, true_and, orbitToSticker_corner_pos,
    abs_mul, CornerPos.vec_abs, mul_one]
  exact iff_of_true (abs_of_pos hR) trivial

private lemma boundaryAxes_card_singleEdge {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (s : SingleEdgeSticker) :
    (boundaryAxes n (orbitToSticker hn (.singleEdge hodd s)).pos).card = 2 ∧
      ∃ a : Axis, (orbitToSticker hn (.singleEdge hodd s)).pos a = 0 := by
  have hR : 0 < (n : ℤ) - 1 := by omega
  have hiff : ∀ a : Axis,
      |(orbitToSticker hn (.singleEdge hodd s)).pos a| = (n : ℤ) - 1 ↔ s.1.vec a ≠ 0 := by
    intro a
    rw [orbitToSticker_singleEdge_pos]
    dsimp only
    rw [abs_mul, abs_of_pos hR]
    rcases singleEdgePos_vec_cases s.1 a with h0 | h1 | hm1
    · rw [h0, abs_zero, mul_zero]
      exact ⟨fun h ↦ by omega, fun h ↦ (h rfl).elim⟩
    · rw [h1]
      simp
    · rw [hm1]
      simp
  have hcard : (Finset.univ.filter fun a : Axis ↦ s.1.vec a ≠ 0).card = 2 := by
    rcases s.1 with ⟨a₀, b₁, b₂⟩
    cases a₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals decide
  have hex : ∃ a : Axis, s.1.vec a = 0 := by
    rcases s.1 with ⟨a₀, b₁, b₂⟩
    exact ⟨a₀, by
      cases a₀
      all_goals rfl⟩
  obtain ⟨a₀, ha₀⟩ := hex
  refine ⟨?_, a₀, by
    rw [orbitToSticker_singleEdge_pos]
    dsimp only
    rw [ha₀, mul_zero]⟩
  have hfeq : boundaryAxes n (orbitToSticker hn (.singleEdge hodd s)).pos =
      Finset.univ.filter (fun a : Axis ↦ s.1.vec a ≠ 0) := by
    ext a
    simp only [boundaryAxes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff a
  rw [hfeq, hcard]

private lemma boundaryAxes_card_coupledEdge {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (s : CoupledEdgeSticker) :
    (boundaryAxes n (orbitToSticker hn (.coupledEdge i s)).pos).card = 2 ∧
      ∀ a : Axis, (orbitToSticker hn (.coupledEdge i s)).pos a ≠ 0 := by
  have hR : 0 < (n : ℤ) - 1 := by omega
  have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
  have hd_lt : orbitDist n i.1.1 < (n : ℤ) - 1 := orbitDist_coupledSlice_lt i
  have hiff : ∀ a : Axis,
      |(orbitToSticker hn (.coupledEdge i s)).pos a| = (n : ℤ) - 1 ↔ s.1.outerVec a ≠ 0 := by
    intro a
    rw [orbitToSticker_coupledEdge_pos]
    dsimp only
    rcases coupledEdge_vec_vals s.1 a with ⟨ho, hi⟩ | ⟨ho, hi⟩
    · rw [ho, mul_zero, zero_add, abs_mul, abs_of_pos hd_pos]
      rcases hi with h1 | hm1
      · rw [h1, show |(1 : ℤ)| = 1 by decide, mul_one]
        exact ⟨fun h ↦ by omega, fun h ↦ (h rfl).elim⟩
      · rw [hm1, show |(-1 : ℤ)| = 1 by decide, mul_one]
        exact ⟨fun h ↦ by omega, fun h ↦ (h rfl).elim⟩
    · rw [hi, mul_zero, add_zero, abs_mul, abs_of_pos hR]
      rcases ho with h1 | hm1
      · rw [h1]
        simp
      · rw [hm1]
        simp
  have hfeq : boundaryAxes n (orbitToSticker hn (.coupledEdge i s)).pos =
      Finset.univ.filter (fun a : Axis ↦ s.1.outerVec a ≠ 0) := by
    ext a
    simp only [boundaryAxes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff a
  have hcard : (Finset.univ.filter fun a : Axis ↦ s.1.outerVec a ≠ 0).card = 2 := by
    rcases s.1 with ⟨a₀, b₀, b₁, b₂⟩
    cases a₀
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals decide
  refine ⟨hfeq.symm ▸ hcard, fun a ↦ ?_⟩
  rw [orbitToSticker_coupledEdge_pos]
  dsimp only
  rcases coupledEdge_vec_vals s.1 a with ⟨ho, h1 | hm1⟩ | ⟨h1 | hm1, hi⟩
  · rw [ho, h1]
    omega
  · rw [ho, hm1]
    omega
  · rw [h1, hi]
    omega
  · rw [hm1, hi]
    omega

private lemma boundaryAxes_singleton_center {n : ℕ} (hn : 2 ≤ n) :
    ∀ x : OrbitSticker n,
      (match x with
        | .centerCorner _ _ | .centerEdge _ _ | .fixedCenter _ _ => True
        | _ => False) →
      boundaryAxes n (orbitToSticker hn x).pos = {(orbitToSticker hn x).norm.axis} := by
  have hR : 0 < (n : ℤ) - 1 := by omega
  intro x hx
  cases x with
  | corner _ => cases hx
  | singleEdge _ _ => cases hx
  | coupledEdge _ _ => cases hx
  | centerCorner i p =>
    have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
    have hd_lt : orbitDist n i.1.1 < (n : ℤ) - 1 := orbitDist_coupledSlice_lt i
    ext a
    simp only [boundaryAxes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      orbitToSticker_centerCorner_pos, orbitToSticker_centerCorner_norm]
    constructor
    · intro habs
      by_contra hne
      have hout : p.outerVec a = 0 := by
        simp [CenterCornerPos.outerVec_def, Face.normalVec_def, hne]
      rcases centerCorner_vec_vals p a with ⟨_, h1 | hm1⟩ | ⟨h1 | hm1, _⟩
      · rw [hout, h1, mul_zero, zero_add, mul_one, abs_of_pos hd_pos] at habs
        omega
      · rw [hout, hm1, mul_zero, zero_add, mul_neg_one, abs_neg, abs_of_pos hd_pos] at habs
        omega
      · omega
      · omega
    · rintro rfl
      have hs := (orbitToSticker hn (.centerCorner i p)).on_face
      rw [orbitToSticker_centerCorner_pos, orbitToSticker_centerCorner_norm] at hs
      dsimp only at hs
      rw [hs, abs_mul, Face.sign_abs, one_mul, abs_of_pos hR]
  | centerEdge p q =>
    have hi_pos : 0 < orbitDist n p.1.1.1.1 := orbitDist_coupledSlice_pos p.1.1
    have hi_lt : orbitDist n p.1.1.1.1 < (n : ℤ) - 1 := orbitDist_coupledSlice_lt p.1.1
    have hj_nn : 0 ≤ orbitDist n p.1.2.1.1 := orbitDist_centerSlice_nonneg p.1.2
    have hj_lt : orbitDist n p.1.2.1.1 < (n : ℤ) - 1 := orbitDist_centerSlice_lt p.1.2
    ext a
    simp only [boundaryAxes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      orbitToSticker_centerEdge_pos, orbitToSticker_centerEdge_norm]
    constructor
    · intro habs
      by_contra hne
      have hout : q.outerVec a = 0 := by
        simp [CenterEdgePos.outerVec_def, Face.normalVec_def, hne]
      rcases centerEdge_vec_vals q a with ⟨h1 | hm1, _, _⟩ | ⟨_, h1 | hm1, h2⟩ | ⟨_, h1, h2 | hm2⟩
      · omega
      · omega
      · rw [hout, h1, h2, mul_zero, zero_add, mul_one, mul_zero, add_zero,
          abs_of_pos hi_pos] at habs
        omega
      · rw [hout, hm1, h2, mul_zero, zero_add, mul_neg_one, mul_zero, add_zero, abs_neg,
          abs_of_pos hi_pos] at habs
        omega
      · rw [hout, h1, h2, mul_zero, mul_zero, add_zero, zero_add, mul_one,
          abs_of_nonneg hj_nn] at habs
        omega
      · rw [hout, h1, hm2, mul_zero, mul_zero, add_zero, zero_add, mul_neg_one, abs_neg,
          abs_of_nonneg hj_nn] at habs
        omega
    · rintro rfl
      have hs := (orbitToSticker hn (.centerEdge p q)).on_face
      rw [orbitToSticker_centerEdge_pos, orbitToSticker_centerEdge_norm] at hs
      dsimp only at hs
      rw [hs, abs_mul, Face.sign_abs, one_mul, abs_of_pos hR]
  | fixedCenter hodd f =>
    ext a
    simp only [boundaryAxes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      orbitToSticker_fixedCenter_pos, orbitToSticker_fixedCenter_norm, Face.normalVec_def]
    by_cases ha : a = f.axis
    · subst ha
      simp only [↓reduceIte, abs_mul, Face.sign_abs, mul_one, abs_of_pos hR]
    · simp only [ha, ↓reduceIte, mul_zero, abs_zero]
      exact ⟨fun h ↦ by omega, False.elim⟩

private lemma coupledEdge_axis_eq_of_outerVec_zero :
    ∀ e₁ e₂ : CoupledEdgePos, e₂.outerVec e₁.1 = 0 → e₁.1 = e₂.1 := by
  decide

/-- Two orbit stickers map to the same 3D cubie position `(orbitToSticker hn x).pos` if and only if
they satisfy `SameCubie x y`. -/
theorem orbitToSticker_pos_eq_iff {n : ℕ} (hn : 2 ≤ n) (x y : OrbitSticker n) :
    (orbitToSticker hn x).pos = (orbitToSticker hn y).pos ↔ SameCubie x y := by
  have hR : 0 < (n : ℤ) - 1 := by omega
  have hcard_corner : ∀ s, (boundaryAxes n (orbitToSticker hn (.corner s)).pos).card = 3 := by
    intro s
    rw [boundaryAxes_corner hn s]
    decide
  have hcard_center : ∀ z : OrbitSticker n,
      (match z with
        | .centerCorner _ _ | .centerEdge _ _ | .fixedCenter _ _ => True
        | _ => False) →
      (boundaryAxes n (orbitToSticker hn z).pos).card = 1 := by
    intro z hz
    rw [boundaryAxes_singleton_center hn z hz, Finset.card_singleton]
  have hcenter_eq : ∀ z₁ z₂ : OrbitSticker n,
      (match z₁ with
        | .centerCorner _ _ | .centerEdge _ _ | .fixedCenter _ _ => True
        | _ => False) →
      (match z₂ with
        | .centerCorner _ _ | .centerEdge _ _ | .fixedCenter _ _ => True
        | _ => False) →
      (orbitToSticker hn z₁).pos = (orbitToSticker hn z₂).pos → z₁ = z₂ := by
    intro z₁ z₂ hz₁ hz₂ hp
    have hb₁ := boundaryAxes_singleton_center hn z₁ hz₁
    have hb₂ := boundaryAxes_singleton_center hn z₂ hz₂
    have hax : (orbitToSticker hn z₁).norm.axis = (orbitToSticker hn z₂).norm.axis :=
      Finset.singleton_inj.mp (hb₁.symm.trans (by rw [hp, hb₂]))
    have hf₁ := (orbitToSticker hn z₁).on_face
    have hf₂ := (orbitToSticker hn z₂).on_face
    rw [hp, hax] at hf₁
    have hsign : (orbitToSticker hn z₁).norm.sign = (orbitToSticker hn z₂).norm.sign :=
      mul_right_cancel₀ (by omega) (hf₁.symm.trans hf₂)
    have hnorm : (orbitToSticker hn z₁).norm = (orbitToSticker hn z₂).norm := by
      revert hax hsign
      cases (orbitToSticker hn z₁).norm
      all_goals cases (orbitToSticker hn z₂).norm
      all_goals decide
    exact (orbitEquiv hn).injective (by
      rw [orbitEquiv_apply, orbitEquiv_apply]
      exact Sticker.ext hp hnorm)
  constructor
  · intro hp
    have hbc : (boundaryAxes n (orbitToSticker hn x).pos).card =
        (boundaryAxes n (orbitToSticker hn y).pos).card := by rw [hp]
    cases x with
    | corner s₁ =>
      cases y with
      | corner s₂ =>
        change s₁.1 = s₂.1
        have hvec : s₁.1.vec = s₂.1.vec := by
          funext a
          have ha := congrFun hp a
          simp only [orbitToSticker_corner_pos] at ha
          exact mul_left_cancel₀ (by omega) ha
        rw [← CornerPos.ofVec_vec s₁.1, ← CornerPos.ofVec_vec s₂.1, hvec]
      | singleEdge h₂ s₂ =>
        rw [hcard_corner, (boundaryAxes_card_singleEdge hn h₂ s₂).1] at hbc; omega
      | coupledEdge i₂ s₂ =>
        rw [hcard_corner, (boundaryAxes_card_coupledEdge hn i₂ s₂).1] at hbc; omega
      | centerCorner i₂ p₂ =>
        rw [hcard_corner, hcard_center _ trivial] at hbc; omega
      | centerEdge p₂ q₂ =>
        rw [hcard_corner, hcard_center _ trivial] at hbc; omega
      | fixedCenter h₂ f₂ =>
        rw [hcard_corner, hcard_center _ trivial] at hbc; omega
    | singleEdge h₁ s₁ =>
      cases y with
      | corner s₂ =>
        rw [(boundaryAxes_card_singleEdge hn h₁ s₁).1, hcard_corner] at hbc; omega
      | singleEdge h₂ s₂ =>
        change s₁.1 = s₂.1
        have hvec : s₁.1.vec = s₂.1.vec := by
          funext a
          have ha := congrFun hp a
          simp only [orbitToSticker_singleEdge_pos] at ha
          exact mul_left_cancel₀ (by omega) ha
        rw [← SingleEdgePos.ofVec_vec s₁.1, ← SingleEdgePos.ofVec_vec s₂.1, hvec]
      | coupledEdge i₂ s₂ =>
        obtain ⟨a, ha0⟩ := (boundaryAxes_card_singleEdge hn h₁ s₁).2
        rw [hp] at ha0
        exact ((boundaryAxes_card_coupledEdge hn i₂ s₂).2 a ha0).elim
      | centerCorner i₂ p₂ =>
        rw [(boundaryAxes_card_singleEdge hn h₁ s₁).1, hcard_center _ trivial] at hbc; omega
      | centerEdge p₂ q₂ =>
        rw [(boundaryAxes_card_singleEdge hn h₁ s₁).1, hcard_center _ trivial] at hbc; omega
      | fixedCenter h₂ f₂ =>
        rw [(boundaryAxes_card_singleEdge hn h₁ s₁).1, hcard_center _ trivial] at hbc; omega
    | coupledEdge i₁ s₁ =>
      cases y with
      | corner s₂ =>
        rw [(boundaryAxes_card_coupledEdge hn i₁ s₁).1, hcard_corner] at hbc; omega
      | singleEdge h₂ s₂ =>
        obtain ⟨a, ha0⟩ := (boundaryAxes_card_singleEdge hn h₂ s₂).2
        rw [← hp] at ha0
        exact ((boundaryAxes_card_coupledEdge hn i₁ s₁).2 a ha0).elim
      | coupledEdge i₂ s₂ =>
        change i₁ = i₂ ∧ s₁.1 = s₂.1
        have hd₁ := orbitDist_coupledSlice_pos i₁
        have hd₁_lt := orbitDist_coupledSlice_lt i₁
        have hd₂ := orbitDist_coupledSlice_pos i₂
        have ha₀ : s₂.1.outerVec s₁.1.1 = 0 := by
          by_contra hne
          have habs : |(orbitToSticker hn (.coupledEdge i₂ s₂)).pos s₁.1.1| = (n : ℤ) - 1 := by
            rw [orbitToSticker_coupledEdge_pos]
            dsimp only
            rcases coupledEdge_vec_vals s₂.1 s₁.1.1 with ⟨ho, _⟩ | ⟨h1 | hm1, hi⟩
            · exact absurd ho hne
            · rw [h1, hi, mul_one, mul_zero, add_zero, abs_of_pos hR]
            · rw [hm1, hi, mul_neg_one, mul_zero, add_zero, abs_neg, abs_of_pos hR]
          rw [← hp, orbitToSticker_coupledEdge_pos] at habs
          dsimp only at habs
          have ho₁ : s₁.1.outerVec s₁.1.1 = 0 := by
            rcases s₁.1 with ⟨a, b₀, b₁, b₂⟩
            cases a
            all_goals rfl
          have hi₁ : |s₁.1.innerVec s₁.1.1| = 1 := by
            rcases s₁.1 with ⟨a, b₀, b₁, b₂⟩
            cases a
            all_goals simp [CoupledEdgePos.innerVec_def]
          rw [ho₁, mul_zero, zero_add, abs_mul, abs_of_pos hd₁, hi₁, mul_one] at habs
          omega
        have ha_eq : s₁.1.1 = s₂.1.1 := coupledEdge_axis_eq_of_outerVec_zero s₁.1 s₂.1 ha₀
        have hi_coord := congrFun hp s₁.1.1
        simp only [orbitToSticker_coupledEdge_pos] at hi_coord
        have ho₁ : s₁.1.outerVec s₁.1.1 = 0 := by
          rcases s₁.1 with ⟨a, b₀, b₁, b₂⟩
          cases a
          all_goals rfl
        have ho₂ : s₂.1.outerVec s₁.1.1 = 0 := ha₀
        rw [ho₁, ho₂, mul_zero, zero_add, zero_add] at hi_coord
        have habs_dist : orbitDist n i₁.1.1 = orbitDist n i₂.1.1 := by
          have h1 := congrArg abs hi_coord
          have hi₁ : |s₁.1.innerVec s₁.1.1| = 1 := by
            rcases s₁.1 with ⟨a, b₀, b₁, b₂⟩
            cases a
            all_goals simp [CoupledEdgePos.innerVec_def]
          have hi₂ : |s₂.1.innerVec s₁.1.1| = 1 := by
            rw [ha_eq]
            rcases s₂.1 with ⟨a, b₀, b₁, b₂⟩
            cases a
            all_goals simp [CoupledEdgePos.innerVec_def]
          rw [abs_mul, abs_mul, abs_of_pos hd₁, abs_of_pos hd₂, hi₁, hi₂, mul_one, mul_one] at h1
          exact h1
        have hi_eq : i₁ = i₂ := Subtype.ext (Fin.ext (orbitDist_inj habs_dist))
        subst hi_eq
        refine ⟨rfl, ?_⟩
        have hin_eq : s₁.1.innerVec = s₂.1.innerVec := by
          funext a
          by_cases ha : a = s₁.1.1
          · subst ha; exact mul_left_cancel₀ (by omega) hi_coord
          · have h1 : s₁.1.innerVec a = 0 := by simp [CoupledEdgePos.innerVec_def, ha]
            have h2 : s₂.1.innerVec a = 0 := by simp [CoupledEdgePos.innerVec_def, ← ha_eq, ha]
            rw [h1, h2]
        have hout_eq : s₁.1.outerVec = s₂.1.outerVec := by
          funext a
          have ha := congrFun hp a
          simp only [orbitToSticker_coupledEdge_pos, hin_eq] at ha
          exact mul_left_cancel₀ (by omega) (add_right_cancel ha)
        rw [← CoupledEdgePos.ofVecs_vecs s₁.1, ← CoupledEdgePos.ofVecs_vecs s₂.1, hout_eq, hin_eq]
      | centerCorner i₂ p₂ =>
        rw [(boundaryAxes_card_coupledEdge hn i₁ s₁).1, hcard_center _ trivial] at hbc; omega
      | centerEdge p₂ q₂ =>
        rw [(boundaryAxes_card_coupledEdge hn i₁ s₁).1, hcard_center _ trivial] at hbc; omega
      | fixedCenter h₂ f₂ =>
        rw [(boundaryAxes_card_coupledEdge hn i₁ s₁).1, hcard_center _ trivial] at hbc; omega
    | centerCorner i₁ p₁ =>
      cases y with
      | corner s₂ => rw [hcard_center _ trivial, hcard_corner] at hbc; omega
      | singleEdge h₂ s₂ =>
        rw [hcard_center _ trivial, (boundaryAxes_card_singleEdge hn h₂ s₂).1] at hbc; omega
      | coupledEdge i₂ s₂ =>
        rw [hcard_center _ trivial, (boundaryAxes_card_coupledEdge hn i₂ s₂).1] at hbc; omega
      | centerCorner i₂ p₂ =>
        have h := hcenter_eq _ _ trivial trivial hp
        injection h with h1 h2
        exact ⟨h1, h2⟩
      | centerEdge p₂ q₂ =>
        exact absurd (hcenter_eq _ _ trivial trivial hp) (by intro h; cases h)
      | fixedCenter h₂ f₂ =>
        exact absurd (hcenter_eq _ _ trivial trivial hp) (by intro h; cases h)
    | centerEdge p₁ q₁ =>
      cases y with
      | corner s₂ => rw [hcard_center _ trivial, hcard_corner] at hbc; omega
      | singleEdge h₂ s₂ =>
        rw [hcard_center _ trivial, (boundaryAxes_card_singleEdge hn h₂ s₂).1] at hbc; omega
      | coupledEdge i₂ s₂ =>
        rw [hcard_center _ trivial, (boundaryAxes_card_coupledEdge hn i₂ s₂).1] at hbc; omega
      | centerCorner i₂ p₂ =>
        exact absurd (hcenter_eq _ _ trivial trivial hp) (by intro h; cases h)
      | centerEdge p₂ q₂ =>
        have h := hcenter_eq _ _ trivial trivial hp
        injection h with h1 h2
        exact ⟨h1, h2⟩
      | fixedCenter h₂ f₂ =>
        exact absurd (hcenter_eq _ _ trivial trivial hp) (by intro h; cases h)
    | fixedCenter h₁ f₁ =>
      cases y with
      | corner s₂ => rw [hcard_center _ trivial, hcard_corner] at hbc; omega
      | singleEdge h₂ s₂ =>
        rw [hcard_center _ trivial, (boundaryAxes_card_singleEdge hn h₂ s₂).1] at hbc; omega
      | coupledEdge i₂ s₂ =>
        rw [hcard_center _ trivial, (boundaryAxes_card_coupledEdge hn i₂ s₂).1] at hbc; omega
      | centerCorner i₂ p₂ =>
        exact absurd (hcenter_eq _ _ trivial trivial hp) (by intro h; cases h)
      | centerEdge p₂ q₂ =>
        exact absurd (hcenter_eq _ _ trivial trivial hp) (by intro h; cases h)
      | fixedCenter h₂ f₂ =>
        exact OrbitSticker.fixedCenter.inj (hcenter_eq _ _ trivial trivial hp)
  · intro hs
    match x, y, hs with
    | .corner s₁, .corner s₂, hs =>
      change s₁.1 = s₂.1 at hs
      rw [orbitToSticker_corner_pos, orbitToSticker_corner_pos, hs]
    | .singleEdge h₁ s₁, .singleEdge h₂ s₂, hs =>
      change s₁.1 = s₂.1 at hs
      rw [orbitToSticker_singleEdge_pos, orbitToSticker_singleEdge_pos, hs]
    | .coupledEdge i₁ s₁, .coupledEdge _ s₂, ⟨rfl, hc⟩ =>
      rw [orbitToSticker_coupledEdge_pos, orbitToSticker_coupledEdge_pos, hc]
    | .centerCorner _ _, .centerCorner _ _, ⟨rfl, rfl⟩ => rfl
    | .centerEdge _ _, .centerEdge _ _, ⟨rfl, rfl⟩ => rfl
    | .fixedCenter _ _, .fixedCenter _ _, rfl => rfl

theorem sameCubie_orbitTag {n : ℕ} {x y : OrbitSticker n} (h : SameCubie x y) :
    orbitTag x = orbitTag y := by
  match x, y, h with
  | .corner _, .corner _, _ => rfl
  | .singleEdge _ _, .singleEdge _ _, _ => rfl
  | .coupledEdge _ _, .coupledEdge _ _, ⟨rfl, _⟩ => rfl
  | .centerCorner _ _, .centerCorner _ _, ⟨rfl, _⟩ => rfl
  | .centerEdge _ _, .centerEdge _ _, ⟨rfl, _⟩ => rfl
  | .fixedCenter _ _, .fixedCenter _ _, rfl => rfl

theorem apply_orbitToSticker_eq {n : ℕ} (hn : 2 ≤ n) (m : Equiv.Perm (Sticker n))
    (x : OrbitSticker n) :
    m (orbitToSticker hn x) = orbitToSticker hn ((orbitPermEquiv hn).symm m x) := by
  have h := congrArg (orbitToSticker hn) (orbitPermEquiv_symm_apply hn m x)
  rw [orbitToSticker_stickerToOrbit] at h
  exact h.symm

theorem cubeGroup_preserves_orbitTag {n : ℕ} (hn : 2 ≤ n) {m : Equiv.Perm (Sticker n)}
    (hm : m ∈ CubeGroup n) (x : OrbitSticker n) :
    orbitTag ((orbitPermEquiv hn).symm m x) = orbitTag x := by
  rw [cubeGroup_eq_closure] at hm
  induction hm using Subgroup.closure_induction generalizing x with
  | mem ρ hρ =>
    obtain ⟨f, k, rfl⟩ := hρ
    rw [sliceOrbitPerm_eq_conj hn f k]
    by_cases hk : k.1 = 0
    · cases x
      all_goals simp [hk, orbitTag]
    · cases x with
      | corner s => simp [hk, orbitTag]
      | singleEdge hodd s => simp [hk, orbitTag]
      | coupledEdge i s =>
        simp only [sliceOrbitPerm_pos_coupledEdge _ _ _ hk]
        split_ifs
        all_goals rfl
      | centerCorner i p =>
        simp only [sliceOrbitPerm_pos_centerCorner _ _ _ hk]
        split_ifs
        all_goals rfl
      | centerEdge p q =>
        simp only [sliceOrbitPerm_pos_centerEdge _ _ _ hk]
        split_ifs
        all_goals rfl
      | fixedCenter hodd g => simp [hk, orbitTag]
  | one => simp
  | mul u v _ _ ihu ihv =>
    rw [map_mul, Equiv.Perm.mul_apply, ihu, ihv]
  | inv u _ ihu =>
    have h := ihu (((orbitPermEquiv hn).symm u)⁻¹ x)
    rw [← map_inv] at h
    have happ : (orbitPermEquiv hn).symm u ((orbitPermEquiv hn).symm u⁻¹ x) = x := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    rw [happ] at h
    exact h.symm

/-! ### Transitivity of `CubeGroup n` on Each Cubie Orbit -/

private def evalWordStep {ι α : Type*} (step : ι → α → α) (w : List ι) (x : α) : α :=
  w.foldl (fun acc i ↦ step i acc) x

private lemma seqPerm_map_apply_eq_evalWordStep {ι α : Type*} (f : ι → Equiv.Perm α)
    (w : List ι) (x : α) :
    seqPerm (w.map f) x = evalWordStep (fun i y ↦ f i y) w x := by
  rw [seqPerm_apply, evalWordStep]
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (f a x)

private def cornerTransWords : List (List Face) :=
  [[], [.R], [.U], [.F], [.R, .R], [.R, .B], [.U, .L], [.R, .R, .D]]

private lemma cornerPos_trans_base :
    ∀ c : CornerPos, ∃ w ∈ cornerTransWords,
      evalWordStep (fun f ↦ cornerPosStep f f) w (true, true, true) = c := by
  decide

private def singleEdgeTransWords : List (List Face) :=
  [[], [.U], [.F], [.U, .L], [.U, .U], [.F, .R], [.F, .F], [.U, .L, .L],
   [.U, .U, .B], [.F, .R, .R], [.F, .F, .D], [.U, .U, .B, .B]]

private lemma singleEdgePos_trans_base :
    ∀ e : SingleEdgePos, ∃ w ∈ singleEdgeTransWords,
      evalWordStep (fun f ↦ singleEdgeFacePosStep f f) w (Axis.x, true, true) = e := by
  decide

private def coupledEdgeTransWords : List (List Face) :=
  [[], [.U], [.F], [.U, .L], [.U, .U], [.F, .R], [.F, .F], [.U, .L, .L],
   [.U, .L, .F], [.U, .U, .U], [.U, .U, .B], [.F, .R, .R], [.F, .F, .D],
   [.F, .F, .F], [.U, .L, .L, .L], [.U, .L, .F, .U], [.U, .L, .F, .F],
   [.U, .U, .U, .R], [.U, .U, .B, .B], [.F, .R, .R, .R], [.F, .F, .F, .L],
   [.U, .L, .L, .L, .B], [.U, .L, .F, .U, .U], [.U, .L, .F, .F, .F]]

private lemma coupledEdgePos_trans_base :
    ∀ e : CoupledEdgePos, ∃ w ∈ coupledEdgeTransWords,
      evalWordStep (fun f ↦ coupledEdgeOuterPosStep f f) w (Axis.x, true, true, true) = e := by
  decide

private def centerCornerStepFun : Bool × Face → CenterCornerPos → CenterCornerPos
  | (false, f) => centerCornerOuterStep f f
  | (true, f) => centerCornerSliceStep f f

private def centerCornerStepPerm : Bool × Face → Equiv.Perm CenterCornerPos
  | (false, f) => centerCornerOuterTurn f
  | (true, f) => centerCornerSliceTurn f

private def centerCornerTransWords : List (List (Bool × Face)) :=
  [ [], [(false, .F)], [(true, .R)], [(true, .U)],
    [(false, .F), (false, .F)], [(false, .F), (true, .R)], [(false, .F), (true, .D)],
    [(true, .R), (true, .R)], [(true, .R), (true, .B)], [(true, .U), (false, .L)],
    [(true, .U), (true, .U)], [(false, .F), (false, .F), (false, .F)],
    [(false, .F), (false, .F), (true, .L)], [(false, .F), (false, .F), (true, .D)],
    [(false, .F), (true, .R), (false, .U)], [(false, .F), (true, .R), (true, .R)],
    [(false, .F), (true, .D), (true, .D)], [(true, .R), (true, .R), (true, .R)],
    [(true, .R), (true, .R), (true, .D)], [(true, .U), (true, .U), (true, .U)],
    [(false, .F), (false, .F), (false, .F), (true, .L)],
    [(false, .F), (false, .F), (true, .D), (false, .R)],
    [(false, .F), (true, .R), (false, .U), (false, .U)],
    [(false, .F), (true, .R), (true, .R), (true, .R)] ]

private lemma centerCornerPos_trans_base :
    ∀ p₂ : CenterCornerPos, ∃ w ∈ centerCornerTransWords,
      evalWordStep centerCornerStepFun w (Face.F, 0) = p₂ := by
  decide

private def centerEdgeStepFun : Bool × Face → CenterEdgePos → CenterEdgePos
  | (false, f) => centerEdgeOuterStep f f
  | (true, f) => centerEdgeFirstStep f f

private def centerEdgeStepPerm : Bool × Face → Equiv.Perm CenterEdgePos
  | (false, f) => centerEdgeOuterTurn f
  | (true, f) => centerEdgeFirstTurn f

private def centerEdgeTransWords : List (List (Bool × Face)) :=
  [ [], [(false, .F)], [(true, .R)], [(false, .F), (false, .F)],
    [(false, .F), (true, .D)], [(true, .R), (false, .U)], [(true, .R), (true, .R)],
    [(false, .F), (false, .F), (false, .F)], [(false, .F), (false, .F), (true, .L)],
    [(false, .F), (true, .D), (false, .R)], [(false, .F), (true, .D), (true, .D)],
    [(true, .R), (false, .U), (false, .U)], [(true, .R), (true, .R), (false, .B)],
    [(true, .R), (true, .R), (true, .R)],
    [(false, .F), (false, .F), (false, .F), (true, .U)],
    [(false, .F), (false, .F), (true, .L), (false, .D)],
    [(false, .F), (false, .F), (true, .L), (true, .L)],
    [(false, .F), (true, .D), (false, .R), (false, .R)],
    [(false, .F), (true, .D), (true, .D), (true, .D)],
    [(true, .R), (false, .U), (false, .U), (false, .U)],
    [(true, .R), (true, .R), (true, .R), (false, .D)],
    [(false, .F), (false, .F), (false, .F), (true, .U), (false, .L)],
    [(false, .F), (true, .D), (false, .R), (false, .R), (false, .R)],
    [(false, .F), (true, .D), (true, .D), (true, .D), (false, .L)] ]

private lemma centerEdgePos_trans_base :
    ∀ q₂ : CenterEdgePos, ∃ w ∈ centerEdgeTransWords,
      evalWordStep centerEdgeStepFun w (Face.F, 0) = q₂ := by
  decide

theorem exists_cubeGroup_pos_eq {n : ℕ} (hn : 2 ≤ n) :
    ∀ x y : OrbitSticker n, orbitTag x = orbitTag y →
      ∃ m ∈ CubeGroup n, (m (orbitToSticker hn x)).pos = (orbitToSticker hn y).pos := by
  have hk0 : 0 < n / 2 := Nat.div_pos hn two_pos
  let outerMove : Face → Equiv.Perm (Sticker n) := fun f ↦ sliceTurn n f ⟨0, by omega⟩
  have houter_mem : ∀ f : Face, outerMove f ∈ CubeGroup n :=
    fun f ↦ sliceTurn_mem_cubeGroup n f ⟨0, hk0⟩
  have houter_word_mem : ∀ w : List Face, seqPerm (w.map outerMove) ∈ CubeGroup n := by
    intro w
    rw [cubeGroup_eq_closure]
    refine seqPerm_mem_closure fun g hg ↦ ?_
    rcases List.mem_map.mp hg with ⟨f, _, rfl⟩
    exact (cubeGroup_eq_closure n) ▸ houter_mem f
  intro x y htag
  cases x
  all_goals cases y
  all_goals try contradiction
  · rename_i s₁ s₂
    have hfst : ∀ l : List Face, ∀ s : CornerSticker,
        ∃ o' : ZMod 3,
          (orbitPermEquiv hn).symm (seqPerm (l.map outerMove)) (.corner s) =
            .corner (seqPerm (l.map cornerPosTurn) s.1, o') := by
      intro l
      induction l with
      | nil => intro s; exact ⟨s.2, by simp⟩
      | cons f l ih =>
        intro s
        simp only [List.map_cons, seqPerm_cons, map_mul, Equiv.Perm.mul_apply]
        have hstep : (orbitPermEquiv hn).symm (outerMove f) (.corner s) =
            .corner (cornerFaceTurn f s) := by
          dsimp only [outerMove]
          rw [sliceOrbitPerm_eq_conj hn f ⟨0, hk0⟩, sliceOrbitPerm_zero_corner _ _ _ rfl]
        rw [hstep]
        obtain ⟨o', ho'⟩ := ih (cornerFaceTurn f s)
        rw [ho', cornerFaceTurn_fst]
        exact ⟨o', rfl⟩
    obtain ⟨w₁, _, hw₁⟩ := cornerPos_trans_base s₁.1
    obtain ⟨w₂, _, hw₂⟩ := cornerPos_trans_base s₂.1
    let m₁ := seqPerm (w₁.map outerMove)
    let m₂ := seqPerm (w₂.map outerMove)
    obtain ⟨o₁, ho₁⟩ := hfst w₁ ((true, true, true), 0)
    obtain ⟨o₂, ho₂⟩ := hfst w₂ ((true, true, true), 0)
    have ha₁ : m₁ (orbitToSticker hn (.corner ((true, true, true), 0))) =
        orbitToSticker hn (.corner (s₁.1, o₁)) := by
      rw [apply_orbitToSticker_eq hn m₁, ho₁, seqPerm_map_apply_eq_evalWordStep]
      exact congrArg (fun c ↦ orbitToSticker hn (.corner (c, o₁))) hw₁
    have ha₂ : m₂ (orbitToSticker hn (.corner ((true, true, true), 0))) =
        orbitToSticker hn (.corner (s₂.1, o₂)) := by
      rw [apply_orbitToSticker_eq hn m₂, ho₂, seqPerm_map_apply_eq_evalWordStep]
      exact congrArg (fun c ↦ orbitToSticker hn (.corner (c, o₂))) hw₂
    have hm_mem : m₂ * m₁⁻¹ ∈ CubeGroup n :=
      (CubeGroup n).mul_mem (houter_word_mem w₂) ((CubeGroup n).inv_mem (houter_word_mem w₁))
    refine ⟨m₂ * m₁⁻¹, hm_mem, ?_⟩
    have hcoh : ((m₂ * m₁⁻¹) (orbitToSticker hn (.corner s₁))).pos =
        ((m₂ * m₁⁻¹) (orbitToSticker hn (.corner (s₁.1, o₁)))).pos :=
      cubeGroup_pos_coherent hm_mem ((orbitToSticker_pos_eq_iff hn _ _).mpr rfl)
    rw [hcoh, Equiv.Perm.mul_apply, ← ha₁, perm_inv_apply_self, ha₂,
      orbitToSticker_pos_eq_iff hn]
    rfl
  · rename_i h₁ s₁ h₂ s₂
    have hfst : ∀ l : List Face, ∀ s : SingleEdgeSticker,
        ∃ o' : ZMod 2,
          (orbitPermEquiv hn).symm (seqPerm (l.map outerMove)) (.singleEdge h₁ s) =
            .singleEdge h₁ (seqPerm (l.map singleEdgeFacePosTurn) s.1, o') := by
      intro l
      induction l with
      | nil => intro s; exact ⟨s.2, by simp⟩
      | cons f l ih =>
        intro s
        simp only [List.map_cons, seqPerm_cons, map_mul, Equiv.Perm.mul_apply]
        have hstep : (orbitPermEquiv hn).symm (outerMove f) (.singleEdge h₁ s) =
            .singleEdge h₁ (singleEdgeFaceTurn f s) := by
          dsimp only [outerMove]
          rw [sliceOrbitPerm_eq_conj hn f ⟨0, hk0⟩, sliceOrbitPerm_zero_singleEdge _ _ _ rfl]
        rw [hstep]
        obtain ⟨o', ho'⟩ := ih (singleEdgeFaceTurn f s)
        rw [ho', singleEdgeFaceTurn_fst]
        exact ⟨o', rfl⟩
    obtain ⟨w₁, _, hw₁⟩ := singleEdgePos_trans_base s₁.1
    obtain ⟨w₂, _, hw₂⟩ := singleEdgePos_trans_base s₂.1
    let m₁ := seqPerm (w₁.map outerMove)
    let m₂ := seqPerm (w₂.map outerMove)
    obtain ⟨o₁, ho₁⟩ := hfst w₁ ((Axis.x, true, true), 0)
    obtain ⟨o₂, ho₂⟩ := hfst w₂ ((Axis.x, true, true), 0)
    have ha₁ : m₁ (orbitToSticker hn (.singleEdge h₁ ((Axis.x, true, true), 0))) =
        orbitToSticker hn (.singleEdge h₁ (s₁.1, o₁)) := by
      rw [apply_orbitToSticker_eq hn m₁, ho₁, seqPerm_map_apply_eq_evalWordStep]
      exact congrArg (fun e ↦ orbitToSticker hn (.singleEdge h₁ (e, o₁))) hw₁
    have ha₂ : m₂ (orbitToSticker hn (.singleEdge h₁ ((Axis.x, true, true), 0))) =
        orbitToSticker hn (.singleEdge h₁ (s₂.1, o₂)) := by
      rw [apply_orbitToSticker_eq hn m₂, ho₂, seqPerm_map_apply_eq_evalWordStep]
      exact congrArg (fun e ↦ orbitToSticker hn (.singleEdge h₁ (e, o₂))) hw₂
    have hm_mem : m₂ * m₁⁻¹ ∈ CubeGroup n :=
      (CubeGroup n).mul_mem (houter_word_mem w₂) ((CubeGroup n).inv_mem (houter_word_mem w₁))
    refine ⟨m₂ * m₁⁻¹, hm_mem, ?_⟩
    have hcoh : ((m₂ * m₁⁻¹) (orbitToSticker hn (.singleEdge h₁ s₁))).pos =
        ((m₂ * m₁⁻¹) (orbitToSticker hn (.singleEdge h₁ (s₁.1, o₁)))).pos :=
      cubeGroup_pos_coherent hm_mem ((orbitToSticker_pos_eq_iff hn _ _).mpr rfl)
    rw [hcoh, Equiv.Perm.mul_apply, ← ha₁, perm_inv_apply_self, ha₂,
      orbitToSticker_pos_eq_iff hn]
    rfl
  · rename_i i₁ s₁ i₂ s₂
    injection htag with hi
    subst hi
    have hfst : ∀ l : List Face, ∀ s : CoupledEdgeSticker,
        ∃ o' : ZMod 2,
          (orbitPermEquiv hn).symm (seqPerm (l.map outerMove)) (.coupledEdge i₁ s) =
            .coupledEdge i₁ (seqPerm (l.map coupledEdgeOuterPosTurn) s.1, o') := by
      intro l
      induction l with
      | nil => intro s; exact ⟨s.2, by simp⟩
      | cons f l ih =>
        intro s
        simp only [List.map_cons, seqPerm_cons, map_mul, Equiv.Perm.mul_apply]
        have hstep : (orbitPermEquiv hn).symm (outerMove f) (.coupledEdge i₁ s) =
            .coupledEdge i₁ (coupledEdgeOuterTurn f s) := by
          dsimp only [outerMove]
          rw [sliceOrbitPerm_eq_conj hn f ⟨0, hk0⟩, sliceOrbitPerm_zero_coupledEdge _ _ _ rfl]
        rw [hstep]
        obtain ⟨o', ho'⟩ := ih (coupledEdgeOuterTurn f s)
        rw [ho', coupledEdgeOuterTurn_fst]
        exact ⟨o', rfl⟩
    obtain ⟨w₁, _, hw₁⟩ := coupledEdgePos_trans_base s₁.1
    obtain ⟨w₂, _, hw₂⟩ := coupledEdgePos_trans_base s₂.1
    let m₁ := seqPerm (w₁.map outerMove)
    let m₂ := seqPerm (w₂.map outerMove)
    obtain ⟨o₁, ho₁⟩ := hfst w₁ ((Axis.x, true, true, true), 0)
    obtain ⟨o₂, ho₂⟩ := hfst w₂ ((Axis.x, true, true, true), 0)
    have ha₁ : m₁ (orbitToSticker hn (.coupledEdge i₁ ((Axis.x, true, true, true), 0))) =
        orbitToSticker hn (.coupledEdge i₁ (s₁.1, o₁)) := by
      rw [apply_orbitToSticker_eq hn m₁, ho₁, seqPerm_map_apply_eq_evalWordStep]
      exact congrArg (fun e ↦ orbitToSticker hn (.coupledEdge i₁ (e, o₁))) hw₁
    have ha₂ : m₂ (orbitToSticker hn (.coupledEdge i₁ ((Axis.x, true, true, true), 0))) =
        orbitToSticker hn (.coupledEdge i₁ (s₂.1, o₂)) := by
      rw [apply_orbitToSticker_eq hn m₂, ho₂, seqPerm_map_apply_eq_evalWordStep]
      exact congrArg (fun e ↦ orbitToSticker hn (.coupledEdge i₁ (e, o₂))) hw₂
    have hm_mem : m₂ * m₁⁻¹ ∈ CubeGroup n :=
      (CubeGroup n).mul_mem (houter_word_mem w₂) ((CubeGroup n).inv_mem (houter_word_mem w₁))
    refine ⟨m₂ * m₁⁻¹, hm_mem, ?_⟩
    have hcoh : ((m₂ * m₁⁻¹) (orbitToSticker hn (.coupledEdge i₁ s₁))).pos =
        ((m₂ * m₁⁻¹) (orbitToSticker hn (.coupledEdge i₁ (s₁.1, o₁)))).pos :=
      cubeGroup_pos_coherent hm_mem ((orbitToSticker_pos_eq_iff hn _ _).mpr ⟨rfl, rfl⟩)
    rw [hcoh, Equiv.Perm.mul_apply, ← ha₁, perm_inv_apply_self, ha₂,
      orbitToSticker_pos_eq_iff hn]
    exact ⟨rfl, rfl⟩
  · rename_i i₁ p₁ i₂ p₂
    injection htag with hi
    subst hi
    let stepMove : Bool × Face → Equiv.Perm (Sticker n)
      | (false, f) => outerMove f
      | (true, f) => sliceTurn n f ⟨i₁.1.1, Nat.lt_of_lt_of_le i₁.1.2 (Nat.div_le_self n 2)⟩
    have hstep_mem : ∀ bf : Bool × Face, stepMove bf ∈ CubeGroup n := fun bf ↦ match bf with
      | (false, f) => houter_mem f
      | (true, f) => sliceTurn_mem_cubeGroup n f i₁.1
    have heval : ∀ l : List (Bool × Face), ∀ p : CenterCornerPos,
        (orbitPermEquiv hn).symm (seqPerm (l.map stepMove)) (.centerCorner i₁ p) =
          .centerCorner i₁ (seqPerm (l.map centerCornerStepPerm) p) := by
      intro l
      induction l with
      | nil => intro p; simp
      | cons bf l ih =>
        intro p
        simp only [List.map_cons, seqPerm_cons, map_mul, Equiv.Perm.mul_apply]
        have hs : (orbitPermEquiv hn).symm (stepMove bf) (.centerCorner i₁ p) =
            .centerCorner i₁ (centerCornerStepPerm bf p) := by
          rcases bf with ⟨b, f⟩
          cases b
          · dsimp only [stepMove, outerMove, centerCornerStepPerm]
            rw [sliceOrbitPerm_eq_conj hn f ⟨0, hk0⟩, sliceOrbitPerm_zero_centerCorner _ _ _ rfl]
          · dsimp only [stepMove, centerCornerStepPerm]
            have hi0 : i₁.1.1 ≠ 0 := by have := i₁.2; omega
            rw [sliceOrbitPerm_eq_conj hn f i₁.1,
              sliceOrbitPerm_pos_centerCorner _ _ _ hi0, ite_eq_left rfl]
        rw [hs, ih]
    have hstep_eq : (fun bf y ↦ centerCornerStepPerm bf y) = centerCornerStepFun := by
      funext ⟨b, f⟩ y
      cases b
      all_goals rfl
    obtain ⟨w₁, _, hw₁⟩ := centerCornerPos_trans_base p₁
    obtain ⟨w₂, _, hw₂⟩ := centerCornerPos_trans_base p₂
    let m₁ := seqPerm (w₁.map stepMove)
    let m₂ := seqPerm (w₂.map stepMove)
    have hm₁ : m₁ ∈ CubeGroup n := by
      rw [cubeGroup_eq_closure]
      refine seqPerm_mem_closure fun g hg ↦ ?_
      rcases List.mem_map.mp hg with ⟨bf, _, rfl⟩
      exact (cubeGroup_eq_closure n) ▸ hstep_mem bf
    have hm₂ : m₂ ∈ CubeGroup n := by
      rw [cubeGroup_eq_closure]
      refine seqPerm_mem_closure fun g hg ↦ ?_
      rcases List.mem_map.mp hg with ⟨bf, _, rfl⟩
      exact (cubeGroup_eq_closure n) ▸ hstep_mem bf
    refine ⟨m₂ * m₁⁻¹, (CubeGroup n).mul_mem hm₂ ((CubeGroup n).inv_mem hm₁), ?_⟩
    have ha₁ : m₁ (orbitToSticker hn (.centerCorner i₁ (Face.F, 0))) =
        orbitToSticker hn (.centerCorner i₁ p₁) := by
      rw [apply_orbitToSticker_eq hn m₁, heval w₁, seqPerm_map_apply_eq_evalWordStep,
        hstep_eq, hw₁]
    have ha₂ : m₂ (orbitToSticker hn (.centerCorner i₁ (Face.F, 0))) =
        orbitToSticker hn (.centerCorner i₁ p₂) := by
      rw [apply_orbitToSticker_eq hn m₂, heval w₂, seqPerm_map_apply_eq_evalWordStep,
        hstep_eq, hw₂]
    rw [Equiv.Perm.mul_apply, ← ha₁, perm_inv_apply_self, ha₂]
  · rename_i p₁ q₁ p₂ q₂
    injection htag with hp
    subst hp
    let stepMove : Bool × Face → Equiv.Perm (Sticker n)
      | (false, f) => outerMove f
      | (true, f) =>
        sliceTurn n f ⟨p₁.1.1.1.1, Nat.lt_of_lt_of_le p₁.1.1.1.2 (Nat.div_le_self n 2)⟩
    have hstep_mem : ∀ bf : Bool × Face, stepMove bf ∈ CubeGroup n := fun bf ↦ match bf with
      | (false, f) => houter_mem f
      | (true, f) => sliceTurn_mem_cubeGroup n f p₁.1.1.1
    have heval : ∀ l : List (Bool × Face), ∀ q : CenterEdgePos,
        (orbitPermEquiv hn).symm (seqPerm (l.map stepMove)) (.centerEdge p₁ q) =
          .centerEdge p₁ (seqPerm (l.map centerEdgeStepPerm) q) := by
      intro l
      induction l with
      | nil => intro q; simp
      | cons bf l ih =>
        intro q
        simp only [List.map_cons, seqPerm_cons, map_mul, Equiv.Perm.mul_apply]
        have hs : (orbitPermEquiv hn).symm (stepMove bf) (.centerEdge p₁ q) =
            .centerEdge p₁ (centerEdgeStepPerm bf q) := by
          rcases bf with ⟨b, f⟩
          cases b
          · dsimp only [stepMove, outerMove, centerEdgeStepPerm]
            rw [sliceOrbitPerm_eq_conj hn f ⟨0, hk0⟩, sliceOrbitPerm_zero_centerEdge _ _ _ rfl]
          · dsimp only [stepMove, centerEdgeStepPerm]
            have hi0 : p₁.1.1.1.1 ≠ 0 := by have := p₁.1.1.2; omega
            rw [sliceOrbitPerm_eq_conj hn f p₁.1.1.1,
              sliceOrbitPerm_pos_centerEdge _ _ _ hi0, ite_eq_left rfl]
        rw [hs, ih]
    have hstep_eq : (fun bf y ↦ centerEdgeStepPerm bf y) = centerEdgeStepFun := by
      funext ⟨b, f⟩ y
      cases b
      all_goals rfl
    obtain ⟨w₁, _, hw₁⟩ := centerEdgePos_trans_base q₁
    obtain ⟨w₂, _, hw₂⟩ := centerEdgePos_trans_base q₂
    let m₁ := seqPerm (w₁.map stepMove)
    let m₂ := seqPerm (w₂.map stepMove)
    have hm₁ : m₁ ∈ CubeGroup n := by
      rw [cubeGroup_eq_closure]
      refine seqPerm_mem_closure fun g hg ↦ ?_
      rcases List.mem_map.mp hg with ⟨bf, _, rfl⟩
      exact (cubeGroup_eq_closure n) ▸ hstep_mem bf
    have hm₂ : m₂ ∈ CubeGroup n := by
      rw [cubeGroup_eq_closure]
      refine seqPerm_mem_closure fun g hg ↦ ?_
      rcases List.mem_map.mp hg with ⟨bf, _, rfl⟩
      exact (cubeGroup_eq_closure n) ▸ hstep_mem bf
    refine ⟨m₂ * m₁⁻¹, (CubeGroup n).mul_mem hm₂ ((CubeGroup n).inv_mem hm₁), ?_⟩
    have ha₁ : m₁ (orbitToSticker hn (.centerEdge p₁ (Face.F, 0))) =
        orbitToSticker hn (.centerEdge p₁ q₁) := by
      rw [apply_orbitToSticker_eq hn m₁, heval w₁, seqPerm_map_apply_eq_evalWordStep,
        hstep_eq, hw₁]
    have ha₂ : m₂ (orbitToSticker hn (.centerEdge p₁ (Face.F, 0))) =
        orbitToSticker hn (.centerEdge p₁ q₂) := by
      rw [apply_orbitToSticker_eq hn m₂, heval w₂, seqPerm_map_apply_eq_evalWordStep,
        hstep_eq, hw₂]
    rw [Equiv.Perm.mul_apply, ← ha₁, perm_inv_apply_self, ha₂]
  · rename_i h₁ f₁ h₂ f₂
    injection htag with hf
    subst hf
    exact ⟨1, (CubeGroup n).one_mem, rfl⟩

end RubiksCube

end Papers.arxiv_2112_08602
