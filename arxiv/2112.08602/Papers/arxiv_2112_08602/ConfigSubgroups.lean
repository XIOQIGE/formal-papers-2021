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

public import Papers.arxiv_2112_08602.ConfigSpace
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Wreath-Product Subgroups and Direct-Product Structure of $\mathcal{S}_{\mathrm{conf}}$

This module characterizes `RubiksCube.ConfigGroup n` via wreath-product and symmetric-group orbit
factors, formalizing **Theorems 1–7** ( through
), **Corollaries 1–2** (), and the worked examples $n = 2, 3, 5$ in Section 3.1 of
`arXiv:2112.08602`.
-/

@[expose] public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Wreath-Product Representations and Orbit Subgroups of $\mathcal{S}_{\mathrm{conf}}$ -/

/-- Imprimitive permutation representation of `TauCeti.WreathProduct (Multiplicative (ZMod m)) ι`
on `ι × ZMod m` sending `(i, o)` to `(w.right i, o + toAdd (w.left (w.right i)))`. -/
def wreathToStickerPerm (m : ℕ) (ι : Type*) :
    TauCeti.WreathProduct (Multiplicative (ZMod m)) ι →* Equiv.Perm (ι × ZMod m) where
  toFun w :=
    { toFun := fun s ↦ (w.right s.1, s.2 + Multiplicative.toAdd (w.left (w.right s.1)))
      invFun := fun s ↦ (w.right⁻¹ s.1, s.2 - Multiplicative.toAdd (w.left s.1))
      left_inv := fun s ↦ by
        ext
        · exact w.right.symm_apply_apply s.1
        · dsimp only
          exact add_sub_cancel_right s.2 _
      right_inv := fun s ↦ by
        ext
        · exact w.right.apply_symm_apply s.1
        · dsimp only
          have h : w.right (w.right⁻¹ s.1) = s.1 := w.right.apply_symm_apply s.1
          rw [h]
          exact sub_add_cancel s.2 _ }
  map_one' := by
    apply Equiv.Perm.ext
    intro s
    ext
    · rfl
    · simp
  map_mul' w₁ w₂ := by
    apply Equiv.Perm.ext
    intro s
    ext
    · rfl
    · change s.2 + Multiplicative.toAdd ((w₁ * w₂).left (w₁.right (w₂.right s.1))) =
        (s.2 + Multiplicative.toAdd (w₂.left (w₂.right s.1))) +
          Multiplicative.toAdd (w₁.left (w₁.right (w₂.right s.1)))
      rw [TauCeti.PermutationWreathProduct.mul_left]
      have h : w₁.right⁻¹ • (w₁.right (w₂.right s.1)) = w₂.right s.1 :=
        w₁.right.symm_apply_apply (w₂.right s.1)
      rw [h, toAdd_mul]
      ring

@[simp, grind =]
theorem wreathToStickerPerm_apply (m : ℕ) {ι : Type*}
    (w : TauCeti.WreathProduct (Multiplicative (ZMod m)) ι) (s : ι × ZMod m) :
    wreathToStickerPerm m ι w s =
      (w.right s.1, s.2 + Multiplicative.toAdd (w.left (w.right s.1))) := rfl

theorem wreathToStickerPerm_injective (m : ℕ) (ι : Type*) :
    Function.Injective (wreathToStickerPerm m ι) := by
  intro w₁ w₂ h
  have hright : w₁.right = w₂.right := by
    ext i
    exact congrArg Prod.fst (Equiv.Perm.congr_fun h (i, 0))
  apply SemidirectProduct.ext
  · funext i
    have h2 := congrArg Prod.snd (Equiv.Perm.congr_fun h (w₁.right⁻¹ i, 0))
    dsimp only [wreathToStickerPerm_apply] at h2
    have hw₁ : w₁.right (w₁.right⁻¹ i) = i := w₁.right.apply_symm_apply i
    have hw₂ : w₂.right (w₁.right⁻¹ i) = i := by rw [← hright]; exact hw₁
    rw [hw₁, hw₂, zero_add, zero_add] at h2
    exact Multiplicative.toAdd.injective h2
  · exact hright

/-- Standard model wreath product $\mathbb{Z}_3 \wr \mathbf{S}_8$ for corners. -/
abbrev CornerWreathModel := TauCeti.WreathProduct (Multiplicative (ZMod 3)) (Fin 8)

/-- Standard model wreath product $\mathbb{Z}_2 \wr \mathbf{S}_{12}$ for single edges. -/
abbrev SingleEdgeWreathModel := TauCeti.WreathProduct (Multiplicative (ZMod 2)) (Fin 12)

/-- Standard model wreath product $\mathbb{Z}_2 \wr \mathbf{S}_{24}$ for a coupled-edge orbit. -/
abbrev CoupledEdgeWreathModel := TauCeti.WreathProduct (Multiplicative (ZMod 2)) (Fin 24)

/-- Carrier wreath product on `CornerPos` (`\mathbb{Z}_3 \wr \mathrm{Sym}(\mathrm{CornerPos})`). -/
abbrev CornerWreath := TauCeti.WreathProduct (Multiplicative (ZMod 3)) CornerPos

/-- Carrier wreath product on `SingleEdgePos`. -/
abbrev SingleEdgeWreath := TauCeti.WreathProduct (Multiplicative (ZMod 2)) SingleEdgePos

/-- Carrier wreath product on `CoupledEdgePos`. -/
abbrev CoupledEdgeWreath := TauCeti.WreathProduct (Multiplicative (ZMod 2)) CoupledEdgePos

/-- Full orbit-tuple product group parameterizing `ConfigGroup n` uniformly for `2 ≤ n` (with the
single-edge factor indexed by `{ _u : Fin 1 // Odd n }`, trivial when `Even n`). -/
abbrev OrbitConfigTuple (n : ℕ) : Type :=
  CornerWreath ×
    ({ _u : Fin 1 // Odd n } → SingleEdgeWreath) ×
    (CoupledSliceIdx n → CoupledEdgeWreath) ×
    (CoupledSliceIdx n → Equiv.Perm CenterCornerPos) ×
    (CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos)

/-- Monoid homomorphism embedding `OrbitConfigTuple n` into `Equiv.Perm (OrbitSticker n)`. -/
def orbitTupleToOrbitPerm (n : ℕ) : OrbitConfigTuple n →* Equiv.Perm (OrbitSticker n) where
  toFun t :=
    { toFun := fun x ↦ match x with
        | .corner s => .corner (wreathToStickerPerm 3 CornerPos t.1 s)
        | .singleEdge h s =>
          .singleEdge h (wreathToStickerPerm 2 SingleEdgePos (t.2.1 ⟨0, h⟩) s)
        | .coupledEdge i s =>
          .coupledEdge i (wreathToStickerPerm 2 CoupledEdgePos (t.2.2.1 i) s)
        | .centerCorner i p => .centerCorner i (t.2.2.2.1 i p)
        | .centerEdge p q => .centerEdge p (t.2.2.2.2 p q)
        | .fixedCenter h f => .fixedCenter h f
      invFun := fun x ↦ match x with
        | .corner s => .corner ((wreathToStickerPerm 3 CornerPos t.1)⁻¹ s)
        | .singleEdge h s =>
          .singleEdge h ((wreathToStickerPerm 2 SingleEdgePos (t.2.1 ⟨0, h⟩))⁻¹ s)
        | .coupledEdge i s =>
          .coupledEdge i ((wreathToStickerPerm 2 CoupledEdgePos (t.2.2.1 i))⁻¹ s)
        | .centerCorner i p => .centerCorner i ((t.2.2.2.1 i)⁻¹ p)
        | .centerEdge p q => .centerEdge p ((t.2.2.2.2 p)⁻¹ q)
        | .fixedCenter h f => .fixedCenter h f
      left_inv := fun x ↦ by
        cases x with
        | corner s =>
          exact congrArg OrbitSticker.corner
            ((wreathToStickerPerm 3 CornerPos t.1).symm_apply_apply s)
        | singleEdge h s =>
          exact congrArg (OrbitSticker.singleEdge h)
            ((wreathToStickerPerm 2 SingleEdgePos (t.2.1 ⟨0, h⟩)).symm_apply_apply s)
        | coupledEdge i s =>
          exact congrArg (OrbitSticker.coupledEdge i)
            ((wreathToStickerPerm 2 CoupledEdgePos (t.2.2.1 i)).symm_apply_apply s)
        | centerCorner i p =>
          exact congrArg (OrbitSticker.centerCorner i) ((t.2.2.2.1 i).symm_apply_apply p)
        | centerEdge p q =>
          exact congrArg (OrbitSticker.centerEdge p) ((t.2.2.2.2 p).symm_apply_apply q)
        | fixedCenter _ _ => rfl
      right_inv := fun x ↦ by
        cases x with
        | corner s =>
          exact congrArg OrbitSticker.corner
            ((wreathToStickerPerm 3 CornerPos t.1).apply_symm_apply s)
        | singleEdge h s =>
          exact congrArg (OrbitSticker.singleEdge h)
            ((wreathToStickerPerm 2 SingleEdgePos (t.2.1 ⟨0, h⟩)).apply_symm_apply s)
        | coupledEdge i s =>
          exact congrArg (OrbitSticker.coupledEdge i)
            ((wreathToStickerPerm 2 CoupledEdgePos (t.2.2.1 i)).apply_symm_apply s)
        | centerCorner i p =>
          exact congrArg (OrbitSticker.centerCorner i) ((t.2.2.2.1 i).apply_symm_apply p)
        | centerEdge p q =>
          exact congrArg (OrbitSticker.centerEdge p) ((t.2.2.2.2 p).apply_symm_apply q)
        | fixedCenter _ _ => rfl }
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals simp [map_one]
  map_mul' t₁ t₂ := by
    apply Equiv.Perm.ext
    intro x
    cases x
    all_goals simp [map_mul]

@[simp] theorem orbitTupleToOrbitPerm_corner (n : ℕ) (t : OrbitConfigTuple n)
    (s : CornerSticker) :
    orbitTupleToOrbitPerm n t (.corner s) =
      .corner (wreathToStickerPerm 3 CornerPos t.1 s) := rfl

@[simp] theorem orbitTupleToOrbitPerm_singleEdge (n : ℕ) (t : OrbitConfigTuple n)
    (h : Odd n) (s : SingleEdgeSticker) :
    orbitTupleToOrbitPerm n t (.singleEdge h s) =
      .singleEdge h (wreathToStickerPerm 2 SingleEdgePos (t.2.1 ⟨0, h⟩) s) := rfl

@[simp] theorem orbitTupleToOrbitPerm_coupledEdge (n : ℕ) (t : OrbitConfigTuple n)
    (i : CoupledSliceIdx n) (s : CoupledEdgeSticker) :
    orbitTupleToOrbitPerm n t (.coupledEdge i s) =
      .coupledEdge i (wreathToStickerPerm 2 CoupledEdgePos (t.2.2.1 i) s) := rfl

@[simp] theorem orbitTupleToOrbitPerm_centerCorner (n : ℕ) (t : OrbitConfigTuple n)
    (i : CoupledSliceIdx n) (p : CenterCornerPos) :
    orbitTupleToOrbitPerm n t (.centerCorner i p) = .centerCorner i (t.2.2.2.1 i p) := rfl

@[simp] theorem orbitTupleToOrbitPerm_centerEdge (n : ℕ) (t : OrbitConfigTuple n)
    (p : CenterEdgeOrbitIdx n) (q : CenterEdgePos) :
    orbitTupleToOrbitPerm n t (.centerEdge p q) = .centerEdge p (t.2.2.2.2 p q) := rfl

@[simp] theorem orbitTupleToOrbitPerm_fixedCenter (n : ℕ) (t : OrbitConfigTuple n)
    (h : Odd n) (f : Face) :
    orbitTupleToOrbitPerm n t (.fixedCenter h f) = .fixedCenter h f := rfl

/-- Monoid homomorphism embedding `OrbitConfigTuple n` into `Equiv.Perm (Sticker n)` (`2 ≤ n`). -/
noncomputable def orbitTupleToStickerPerm {n : ℕ} (hn : 2 ≤ n) :
    OrbitConfigTuple n →* Equiv.Perm (Sticker n) :=
  (orbitPermEquiv hn).toMonoidHom.comp (orbitTupleToOrbitPerm n)

theorem orbitTupleToStickerPerm_def {n : ℕ} (hn : 2 ≤ n) :
    orbitTupleToStickerPerm hn =
      (orbitPermEquiv hn).toMonoidHom.comp (orbitTupleToOrbitPerm n) := rfl

theorem orbitTupleToStickerPerm_apply {n : ℕ} (hn : 2 ≤ n) (t : OrbitConfigTuple n) :
    orbitTupleToStickerPerm hn t = orbitPermEquiv hn (orbitTupleToOrbitPerm n t) := rfl

theorem orbitTupleToStickerPerm_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (orbitTupleToStickerPerm hn) := by
  refine (orbitPermEquiv hn).injective.comp ?_
  intro t₁ t₂ h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · apply wreathToStickerPerm_injective 3 CornerPos
    apply Equiv.Perm.ext
    intro s
    exact OrbitSticker.corner.inj (Equiv.Perm.congr_fun h (.corner s))
  · funext ⟨u, hodd⟩
    fin_cases u
    apply wreathToStickerPerm_injective 2 SingleEdgePos
    apply Equiv.Perm.ext
    intro s
    exact OrbitSticker.singleEdge.inj (Equiv.Perm.congr_fun h (.singleEdge hodd s))
  · funext i
    apply wreathToStickerPerm_injective 2 CoupledEdgePos
    apply Equiv.Perm.ext
    intro s
    exact (OrbitSticker.coupledEdge.inj (Equiv.Perm.congr_fun h (.coupledEdge i s))).2
  · funext i
    apply Equiv.Perm.ext
    intro p
    exact (OrbitSticker.centerCorner.inj (Equiv.Perm.congr_fun h (.centerCorner i p))).2
  · funext p
    apply Equiv.Perm.ext
    intro q
    exact (OrbitSticker.centerEdge.inj (Equiv.Perm.congr_fun h (.centerEdge p q))).2

/-- Exact equivalence between the geometric cubie-reassembly subgroup `ConfigGroup n` and the
range of `orbitTupleToStickerPerm hn` (`2 ≤ n`). -/
theorem range_orbitTupleToStickerPerm_eq_configGroup {n : ℕ} (hn : 2 ≤ n) :
    (orbitTupleToStickerPerm hn).range = ConfigGroup n := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩ s
    let x := stickerToOrbit hn s
    have hsx : orbitToSticker hn x = s := orbitToSticker_stickerToOrbit hn s
    let π := orbitTupleToOrbitPerm n t
    have hg_apply : ∀ z : OrbitSticker n,
        orbitTupleToStickerPerm hn t (orbitToSticker hn z) = orbitToSticker hn (π z) := by
      intro z
      dsimp only [orbitTupleToStickerPerm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [orbitPermEquiv_apply, stickerToOrbit_orbitToSticker]
    rw [← hsx]
    have htag : orbitTag (π x) = orbitTag x := by
      cases x
      all_goals rfl
    refine ⟨?_, ?_⟩
    · obtain ⟨m, hm, hmp⟩ := exists_cubeGroup_pos_eq hn x (π x) htag.symm
      rw [hg_apply x]
      exact ⟨m, hm, hmp⟩
    · cases x with
      | corner sc =>
        obtain ⟨r, hr, hrf⟩ := exists_chiralRot_cornerSticker sc.1 (t.1.right sc.1)
          (Multiplicative.toAdd (t.1.left (t.1.right sc.1)))
        refine ⟨r, (mem_rotFaceGroup_iff_mem_list r).mpr hr, fun s' hs' ↦ ?_⟩
        rw [← orbitToSticker_stickerToOrbit hn s'] at hs' ⊢
        have hsame := (orbitToSticker_pos_eq_iff hn _ _).mp hs'
        cases hy : stickerToOrbit hn s'
        all_goals rw [hy] at hsame
        all_goals simp only [sameCubie_def] at hsame
        rename_i sc'
        rw [hg_apply, hg_apply]
        refine ⟨(orbitToSticker_pos_eq_iff hn _ _).mpr ?_, ?_⟩
        · dsimp only [π]
          rw [orbitTupleToOrbitPerm_corner, orbitTupleToOrbitPerm_corner, wreathToStickerPerm_apply,
            wreathToStickerPerm_apply]
          change t.1.right sc'.1 = t.1.right sc.1
          rw [hsame]
        · dsimp only [π]
          rw [orbitTupleToOrbitPerm_corner, wreathToStickerPerm_apply, orbitToSticker_corner_norm,
            orbitToSticker_corner_norm, ← Prod.eta sc', hsame]
          exact (hrf sc'.2).symm
      | singleEdge hodd se =>
        let w := t.2.1 ⟨0, hodd⟩
        obtain ⟨r, hr, hrf⟩ := exists_chiralRot_singleEdgeSticker se.1 (w.right se.1)
          (Multiplicative.toAdd (w.left (w.right se.1)))
        refine ⟨r, (mem_rotFaceGroup_iff_mem_list r).mpr hr, fun s' hs' ↦ ?_⟩
        rw [← orbitToSticker_stickerToOrbit hn s'] at hs' ⊢
        have hsame := (orbitToSticker_pos_eq_iff hn _ _).mp hs'
        cases hy : stickerToOrbit hn s'
        all_goals rw [hy] at hsame
        all_goals simp only [sameCubie_def] at hsame
        rename_i hodd' se'
        rw [hg_apply, hg_apply]
        refine ⟨(orbitToSticker_pos_eq_iff hn _ _).mpr ?_, ?_⟩
        · dsimp only [π]
          rw [orbitTupleToOrbitPerm_singleEdge, orbitTupleToOrbitPerm_singleEdge,
            wreathToStickerPerm_apply, wreathToStickerPerm_apply]
          change w.right se'.1 = w.right se.1
          rw [hsame]
        · dsimp only [π]
          rw [orbitTupleToOrbitPerm_singleEdge, wreathToStickerPerm_apply,
            orbitToSticker_singleEdge_norm, orbitToSticker_singleEdge_norm, ← Prod.eta se', hsame]
          exact (hrf se'.2).symm
      | coupledEdge i se =>
        let w := t.2.2.1 i
        obtain ⟨r, hr, hrf⟩ := exists_chiralRot_coupledEdgeSticker se.1 (w.right se.1)
          (Multiplicative.toAdd (w.left (w.right se.1)))
        refine ⟨r, (mem_rotFaceGroup_iff_mem_list r).mpr hr, fun s' hs' ↦ ?_⟩
        rw [← orbitToSticker_stickerToOrbit hn s'] at hs' ⊢
        have hsame := (orbitToSticker_pos_eq_iff hn _ _).mp hs'
        cases hy : stickerToOrbit hn s'
        all_goals rw [hy] at hsame
        all_goals simp only [sameCubie_def] at hsame
        rename_i i' se'
        rcases hsame with ⟨rfl, hsame⟩
        rw [hg_apply, hg_apply]
        refine ⟨(orbitToSticker_pos_eq_iff hn _ _).mpr ?_, ?_⟩
        · dsimp only [π]
          rw [orbitTupleToOrbitPerm_coupledEdge, orbitTupleToOrbitPerm_coupledEdge,
            wreathToStickerPerm_apply, wreathToStickerPerm_apply]
          exact ⟨rfl, congrArg w.right hsame⟩
        · dsimp only [π]
          rw [orbitTupleToOrbitPerm_coupledEdge, wreathToStickerPerm_apply,
            orbitToSticker_coupledEdge_norm, orbitToSticker_coupledEdge_norm,
            ← Prod.eta se', hsame]
          exact (hrf se'.2).symm
      | centerCorner i p =>
        obtain ⟨r, hr, hrf⟩ := exists_chiralRot_face p.1 (t.2.2.2.1 i p).1
        refine ⟨r, (mem_rotFaceGroup_iff_mem_list r).mpr hr, fun s' hs' ↦ ?_⟩
        rw [← orbitToSticker_stickerToOrbit hn s'] at hs' ⊢
        have hsame := (orbitToSticker_pos_eq_iff hn _ _).mp hs'
        cases hy : stickerToOrbit hn s'
        all_goals rw [hy] at hsame
        all_goals simp only [sameCubie_def] at hsame
        rcases hsame with ⟨rfl, rfl⟩
        rw [hg_apply]
        refine ⟨rfl, ?_⟩
        dsimp only [π]
        rw [orbitTupleToOrbitPerm_centerCorner, orbitToSticker_centerCorner_norm,
          orbitToSticker_centerCorner_norm]
        exact hrf.symm
      | centerEdge p q =>
        obtain ⟨r, hr, hrf⟩ := exists_chiralRot_face q.1 (t.2.2.2.2 p q).1
        refine ⟨r, (mem_rotFaceGroup_iff_mem_list r).mpr hr, fun s' hs' ↦ ?_⟩
        rw [← orbitToSticker_stickerToOrbit hn s'] at hs' ⊢
        have hsame := (orbitToSticker_pos_eq_iff hn _ _).mp hs'
        cases hy : stickerToOrbit hn s'
        all_goals rw [hy] at hsame
        all_goals simp only [sameCubie_def] at hsame
        rcases hsame with ⟨rfl, rfl⟩
        rw [hg_apply]
        refine ⟨rfl, ?_⟩
        dsimp only [π]
        rw [orbitTupleToOrbitPerm_centerEdge, orbitToSticker_centerEdge_norm,
          orbitToSticker_centerEdge_norm]
        exact hrf.symm
      | fixedCenter hodd f =>
        refine ⟨1, RotFaceGroup.one_mem, fun s' hs' ↦ ?_⟩
        rw [← orbitToSticker_stickerToOrbit hn s'] at hs' ⊢
        have hsame := (orbitToSticker_pos_eq_iff hn _ _).mp hs'
        cases hy : stickerToOrbit hn s'
        all_goals rw [hy] at hsame
        all_goals simp only [sameCubie_def] at hsame
        subst hsame
        rw [hg_apply]
        refine ⟨rfl, ?_⟩
        dsimp only [π]
        rw [orbitTupleToOrbitPerm_fixedCenter, orbitToSticker_fixedCenter_norm]
        rfl
  · intro g hg
    let π := (orbitPermEquiv hn).symm g
    let π_inv := (orbitPermEquiv hn).symm g⁻¹
    have hπ_inv_eq : π_inv = π⁻¹ := map_inv (orbitPermEquiv hn).symm g
    have hπ_apply : ∀ x : OrbitSticker n,
        g (orbitToSticker hn x) = orbitToSticker hn (π x) :=
      fun x ↦ apply_orbitToSticker_eq hn g x
    have hg_inv : IsCubieReassembly n g⁻¹ := (ConfigGroup n).inv_mem hg
    have htag_pres : ∀ (h : Equiv.Perm (Sticker n)), IsCubieReassembly n h →
        ∀ x : OrbitSticker n, orbitTag ((orbitPermEquiv hn).symm h x) = orbitTag x := by
      intro h hh x
      obtain ⟨⟨m, hm, hmp⟩, _⟩ := hh (orbitToSticker hn x)
      have hm_eq : m (orbitToSticker hn x) =
          orbitToSticker hn ((orbitPermEquiv hn).symm m x) :=
        apply_orbitToSticker_eq hn m x
      have hh_eq : h (orbitToSticker hn x) =
          orbitToSticker hn ((orbitPermEquiv hn).symm h x) :=
        apply_orbitToSticker_eq hn h x
      rw [hm_eq, hh_eq, orbitToSticker_pos_eq_iff hn] at hmp
      exact (sameCubie_orbitTag hmp).symm.trans (cubeGroup_preserves_orbitTag hn hm x)
    have hsame_pres : ∀ (h : Equiv.Perm (Sticker n)), IsCubieReassembly n h →
        ∀ x y : OrbitSticker n, SameCubie x y →
          SameCubie ((orbitPermEquiv hn).symm h x) ((orbitPermEquiv hn).symm h y) := by
      intro h hh x y hxy
      obtain ⟨_, ⟨r, _, hrot⟩⟩ := hh (orbitToSticker hn y)
      have hpos := (hrot (orbitToSticker hn x) ((orbitToSticker_pos_eq_iff hn x y).mpr hxy)).1
      have hx_eq : h (orbitToSticker hn x) =
          orbitToSticker hn ((orbitPermEquiv hn).symm h x) :=
        apply_orbitToSticker_eq hn h x
      have hy_eq : h (orbitToSticker hn y) =
          orbitToSticker hn ((orbitPermEquiv hn).symm h y) :=
        apply_orbitToSticker_eq hn h y
      rw [hx_eq, hy_eq, orbitToSticker_pos_eq_iff hn] at hpos
      exact hpos
    -- Extract corner permutation and orientation shift
    have hcorner_dest : ∀ (ρ : Equiv.Perm (OrbitSticker n)),
        (∀ x, orbitTag (ρ x) = orbitTag x) →
        ∀ s : CornerSticker, ∃ s' : CornerSticker, ρ (.corner s) = .corner s' := by
      intro ρ hρ s
      have ht := hρ (.corner s)
      cases h : ρ (.corner s)
      all_goals rw [h] at ht
      all_goals try contradiction
      exact ⟨_, rfl⟩
    let σ_to : CornerPos → CornerPos := fun c ↦ (Classical.choose (hcorner_dest π
      (htag_pres g hg) (c, 0))).1
    let σ_inv : CornerPos → CornerPos := fun c ↦ (Classical.choose (hcorner_dest π_inv
      (htag_pres g⁻¹ hg_inv) (c, 0))).1
    have hcorner_fst : ∀ c o, ∃ o', π (.corner (c, o)) = .corner (σ_to c, o') := by
      intro c o
      obtain ⟨s', hs'⟩ := hcorner_dest π (htag_pres g hg) (c, o)
      have hs0 := Classical.choose_spec (hcorner_dest π (htag_pres g hg) (c, 0))
      have hsc := hsame_pres g hg (.corner (c, o)) (.corner (c, 0)) rfl
      rw [hs', hs0] at hsc
      exact ⟨s'.2, hs'.trans (congrArg OrbitSticker.corner (Prod.ext hsc rfl))⟩
    have hcorner_inv_fst : ∀ c o, ∃ o', π_inv (.corner (c, o)) = .corner (σ_inv c, o') := by
      intro c o
      obtain ⟨s', hs'⟩ := hcorner_dest π_inv (htag_pres g⁻¹ hg_inv) (c, o)
      have hs0 := Classical.choose_spec (hcorner_dest π_inv (htag_pres g⁻¹ hg_inv) (c, 0))
      have hsc := hsame_pres g⁻¹ hg_inv (.corner (c, o)) (.corner (c, 0)) rfl
      rw [hs', hs0] at hsc
      exact ⟨s'.2, hs'.trans (congrArg OrbitSticker.corner (Prod.ext hsc rfl))⟩
    let σ_c : Equiv.Perm CornerPos :=
      { toFun := σ_to
        invFun := σ_inv
        left_inv := fun c ↦ by
          obtain ⟨o₁, ho₁⟩ := hcorner_fst c 0
          obtain ⟨o₂, ho₂⟩ := hcorner_inv_fst (σ_to c) o₁
          have h := π.symm_apply_apply (.corner (c, 0))
          change π⁻¹ (π (.corner (c, 0))) = .corner (c, 0) at h
          rw [← hπ_inv_eq] at h
          rw [ho₁, ho₂] at h
          exact (Prod.mk.inj (OrbitSticker.corner.inj h)).1
        right_inv := fun c ↦ by
          obtain ⟨o₁, ho₁⟩ := hcorner_inv_fst c 0
          obtain ⟨o₂, ho₂⟩ := hcorner_fst (σ_inv c) o₁
          have h := π.apply_symm_apply (.corner (c, 0))
          change π (π⁻¹ (.corner (c, 0))) = .corner (c, 0) at h
          rw [← hπ_inv_eq] at h
          rw [ho₁, ho₂] at h
          exact (Prod.mk.inj (OrbitSticker.corner.inj h)).1 }
    have hcorner_shift : ∀ c : CornerPos, ∃ x₀ : ZMod 3, ∀ o : ZMod 3,
        π (.corner (c, o)) = .corner (σ_c c, o + x₀) := by
      intro c
      obtain ⟨_, ⟨r, hr, hrot⟩⟩ := hg (orbitToSticker hn (.corner (c, 0)))
      have hr_list := (mem_rotFaceGroup_iff_mem_list r).mp hr
      have hex : ∀ o : ZMod 3, ∃ o' : ZMod 3,
          r (cornerStickerFace (c, o)) = cornerStickerFace (σ_c c, o') := by
        intro o
        obtain ⟨o', ho'⟩ := hcorner_fst c o
        have hnorm := (hrot (orbitToSticker hn (.corner (c, o)))
          ((orbitToSticker_pos_eq_iff hn _ _).mpr rfl)).2
        rw [hπ_apply, ho', orbitToSticker_corner_norm, orbitToSticker_corner_norm] at hnorm
        exact ⟨o', hnorm.symm⟩
      obtain ⟨x₀, hx₀⟩ := chiralRot_cornerSticker_shift r hr_list c (σ_c c) hex
      refine ⟨x₀, fun o ↦ ?_⟩
      obtain ⟨o', ho'⟩ := hcorner_fst c o
      have hnorm := (hrot (orbitToSticker hn (.corner (c, o)))
        ((orbitToSticker_pos_eq_iff hn _ _).mpr rfl)).2
      rw [hπ_apply, ho', orbitToSticker_corner_norm, orbitToSticker_corner_norm, hx₀ o] at hnorm
      have ho_eq : o' = o + x₀ := cornerStickerFace_inj (σ_c c) hnorm
      rw [ho', ho_eq]
      rfl
    let w_c : CornerWreath :=
      ⟨fun c ↦ Multiplicative.ofAdd (Classical.choose (hcorner_shift (σ_c⁻¹ c))), σ_c⟩
    -- Extract single-edge wreath element (when Odd n)
    have hse_dest : ∀ (hodd : Odd n) (ρ : Equiv.Perm (OrbitSticker n)),
        (∀ x, orbitTag (ρ x) = orbitTag x) →
        ∀ s : SingleEdgeSticker, ∃ s' : SingleEdgeSticker,
          ρ (.singleEdge hodd s) = .singleEdge hodd s' := by
      intro hodd ρ hρ s
      have ht := hρ (.singleEdge hodd s)
      cases h : ρ (.singleEdge hodd s)
      all_goals rw [h] at ht
      all_goals try contradiction
      exact ⟨_, rfl⟩
    let w_se : { _u : Fin 1 // Odd n } → SingleEdgeWreath := fun ⟨_, hodd⟩ ↦
      let τ_to : SingleEdgePos → SingleEdgePos := fun e ↦
        (Classical.choose (hse_dest hodd π (htag_pres g hg) (e, 0))).1
      let τ_inv : SingleEdgePos → SingleEdgePos := fun e ↦
        (Classical.choose (hse_dest hodd π_inv (htag_pres g⁻¹ hg_inv) (e, 0))).1
      have hfst : ∀ e o, ∃ o', π (.singleEdge hodd (e, o)) = .singleEdge hodd (τ_to e, o') := by
        intro e o
        obtain ⟨s', hs'⟩ := hse_dest hodd π (htag_pres g hg) (e, o)
        have hs0 := Classical.choose_spec (hse_dest hodd π (htag_pres g hg) (e, 0))
        have hsc := hsame_pres g hg (.singleEdge hodd (e, o)) (.singleEdge hodd (e, 0)) rfl
        rw [hs', hs0] at hsc
        exact ⟨s'.2, hs'.trans (congrArg (OrbitSticker.singleEdge hodd) (Prod.ext hsc rfl))⟩
      have hinv_fst : ∀ e o, ∃ o',
          π_inv (.singleEdge hodd (e, o)) = .singleEdge hodd (τ_inv e, o') := by
        intro e o
        obtain ⟨s', hs'⟩ := hse_dest hodd π_inv (htag_pres g⁻¹ hg_inv) (e, o)
        have hs0 := Classical.choose_spec (hse_dest hodd π_inv (htag_pres g⁻¹ hg_inv) (e, 0))
        have hsc := hsame_pres g⁻¹ hg_inv (.singleEdge hodd (e, o)) (.singleEdge hodd (e, 0)) rfl
        rw [hs', hs0] at hsc
        exact ⟨s'.2, hs'.trans (congrArg (OrbitSticker.singleEdge hodd) (Prod.ext hsc rfl))⟩
      let τ_s : Equiv.Perm SingleEdgePos :=
        { toFun := τ_to
          invFun := τ_inv
          left_inv := fun e ↦ by
            obtain ⟨o₁, ho₁⟩ := hfst e 0
            obtain ⟨o₂, ho₂⟩ := hinv_fst (τ_to e) o₁
            have h := π.symm_apply_apply (.singleEdge hodd (e, 0))
            change π⁻¹ (π (.singleEdge hodd (e, 0))) = .singleEdge hodd (e, 0) at h
            rw [← hπ_inv_eq] at h
            rw [ho₁, ho₂] at h
            exact (Prod.mk.inj (OrbitSticker.singleEdge.inj h)).1
          right_inv := fun e ↦ by
            obtain ⟨o₁, ho₁⟩ := hinv_fst e 0
            obtain ⟨o₂, ho₂⟩ := hfst (τ_inv e) o₁
            have h := π.apply_symm_apply (.singleEdge hodd (e, 0))
            change π (π⁻¹ (.singleEdge hodd (e, 0))) = .singleEdge hodd (e, 0) at h
            rw [← hπ_inv_eq] at h
            rw [ho₁, ho₂] at h
            exact (Prod.mk.inj (OrbitSticker.singleEdge.inj h)).1 }
      ⟨fun e ↦ Multiplicative.ofAdd
        (Classical.choose (hfst (τ_s⁻¹ e) 0)), τ_s⟩
    -- Extract coupled-edge wreath elements
    have hce_dest : ∀ (i : CoupledSliceIdx n) (ρ : Equiv.Perm (OrbitSticker n)),
        (∀ x, orbitTag (ρ x) = orbitTag x) →
        ∀ s : CoupledEdgeSticker, ∃ s' : CoupledEdgeSticker,
          ρ (.coupledEdge i s) = .coupledEdge i s' := by
      intro i ρ hρ s
      have ht := hρ (.coupledEdge i s)
      cases h : ρ (.coupledEdge i s)
      all_goals rw [h] at ht
      all_goals try contradiction
      injection ht with hi
      subst hi
      exact ⟨_, rfl⟩
    let w_ce : CoupledSliceIdx n → CoupledEdgeWreath := fun i ↦
      let τ_to : CoupledEdgePos → CoupledEdgePos := fun e ↦
        (Classical.choose (hce_dest i π (htag_pres g hg) (e, 0))).1
      let τ_inv : CoupledEdgePos → CoupledEdgePos := fun e ↦
        (Classical.choose (hce_dest i π_inv (htag_pres g⁻¹ hg_inv) (e, 0))).1
      have hfst : ∀ e o, ∃ o', π (.coupledEdge i (e, o)) = .coupledEdge i (τ_to e, o') := by
        intro e o
        obtain ⟨s', hs'⟩ := hce_dest i π (htag_pres g hg) (e, o)
        have hs0 := Classical.choose_spec (hce_dest i π (htag_pres g hg) (e, 0))
        have hsc := hsame_pres g hg (.coupledEdge i (e, o)) (.coupledEdge i (e, 0)) ⟨rfl, rfl⟩
        rw [hs', hs0] at hsc
        exact ⟨s'.2, hs'.trans (congrArg (OrbitSticker.coupledEdge i) (Prod.ext hsc.2 rfl))⟩
      have hinv_fst : ∀ e o, ∃ o',
          π_inv (.coupledEdge i (e, o)) = .coupledEdge i (τ_inv e, o') := by
        intro e o
        obtain ⟨s', hs'⟩ := hce_dest i π_inv (htag_pres g⁻¹ hg_inv) (e, o)
        have hs0 := Classical.choose_spec (hce_dest i π_inv (htag_pres g⁻¹ hg_inv) (e, 0))
        have hsc := hsame_pres g⁻¹ hg_inv (.coupledEdge i (e, o)) (.coupledEdge i (e, 0))
          ⟨rfl, rfl⟩
        rw [hs', hs0] at hsc
        exact ⟨s'.2, hs'.trans (congrArg (OrbitSticker.coupledEdge i) (Prod.ext hsc.2 rfl))⟩
      let τ_c : Equiv.Perm CoupledEdgePos :=
        { toFun := τ_to
          invFun := τ_inv
          left_inv := fun e ↦ by
            obtain ⟨o₁, ho₁⟩ := hfst e 0
            obtain ⟨o₂, ho₂⟩ := hinv_fst (τ_to e) o₁
            have h := π.symm_apply_apply (.coupledEdge i (e, 0))
            change π⁻¹ (π (.coupledEdge i (e, 0))) = .coupledEdge i (e, 0) at h
            rw [← hπ_inv_eq] at h
            rw [ho₁, ho₂] at h
            exact (Prod.mk.inj (OrbitSticker.coupledEdge.inj h).2).1
          right_inv := fun e ↦ by
            obtain ⟨o₁, ho₁⟩ := hinv_fst e 0
            obtain ⟨o₂, ho₂⟩ := hfst (τ_inv e) o₁
            have h := π.apply_symm_apply (.coupledEdge i (e, 0))
            change π (π⁻¹ (.coupledEdge i (e, 0))) = .coupledEdge i (e, 0) at h
            rw [← hπ_inv_eq] at h
            rw [ho₁, ho₂] at h
            exact (Prod.mk.inj (OrbitSticker.coupledEdge.inj h).2).1 }
      ⟨fun e ↦ Multiplicative.ofAdd (Classical.choose (hfst (τ_c⁻¹ e) 0)), τ_c⟩
    -- Extract center-corner permutations
    have hcc_dest : ∀ (i : CoupledSliceIdx n) (ρ : Equiv.Perm (OrbitSticker n)),
        (∀ x, orbitTag (ρ x) = orbitTag x) →
        ∀ p : CenterCornerPos, ∃ p' : CenterCornerPos,
          ρ (.centerCorner i p) = .centerCorner i p' := by
      intro i ρ hρ p
      have ht := hρ (.centerCorner i p)
      cases h : ρ (.centerCorner i p)
      all_goals rw [h] at ht
      all_goals try contradiction
      injection ht with hi
      subst hi
      exact ⟨_, rfl⟩
    let ρ_cc : CoupledSliceIdx n → Equiv.Perm CenterCornerPos := fun i ↦
      { toFun := fun p ↦ Classical.choose (hcc_dest i π (htag_pres g hg) p)
        invFun := fun p ↦ Classical.choose (hcc_dest i π_inv (htag_pres g⁻¹ hg_inv) p)
        left_inv := fun p ↦ by
          have h1 := Classical.choose_spec (hcc_dest i π (htag_pres g hg) p)
          have h2 := Classical.choose_spec (hcc_dest i π_inv (htag_pres g⁻¹ hg_inv)
            (Classical.choose (hcc_dest i π (htag_pres g hg) p)))
          have h := π.symm_apply_apply (.centerCorner i p)
          change π⁻¹ (π (.centerCorner i p)) = .centerCorner i p at h
          rw [← hπ_inv_eq] at h
          rw [h1, h2] at h
          exact (OrbitSticker.centerCorner.inj h).2
        right_inv := fun p ↦ by
          have h1 := Classical.choose_spec (hcc_dest i π_inv (htag_pres g⁻¹ hg_inv) p)
          have h2 := Classical.choose_spec (hcc_dest i π (htag_pres g hg)
            (Classical.choose (hcc_dest i π_inv (htag_pres g⁻¹ hg_inv) p)))
          have h := π.apply_symm_apply (.centerCorner i p)
          change π (π⁻¹ (.centerCorner i p)) = .centerCorner i p at h
          rw [← hπ_inv_eq] at h
          rw [h1, h2] at h
          exact (OrbitSticker.centerCorner.inj h).2 }
    -- Extract center-edge permutations
    have hced_dest : ∀ (p : CenterEdgeOrbitIdx n) (ρ : Equiv.Perm (OrbitSticker n)),
        (∀ x, orbitTag (ρ x) = orbitTag x) →
        ∀ q : CenterEdgePos, ∃ q' : CenterEdgePos,
          ρ (.centerEdge p q) = .centerEdge p q' := by
      intro p ρ hρ q
      have ht := hρ (.centerEdge p q)
      cases h : ρ (.centerEdge p q)
      all_goals rw [h] at ht
      all_goals try contradiction
      injection ht with hp
      subst hp
      exact ⟨_, rfl⟩
    let ρ_ce : CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos := fun p ↦
      { toFun := fun q ↦ Classical.choose (hced_dest p π (htag_pres g hg) q)
        invFun := fun q ↦ Classical.choose (hced_dest p π_inv (htag_pres g⁻¹ hg_inv) q)
        left_inv := fun q ↦ by
          have h1 := Classical.choose_spec (hced_dest p π (htag_pres g hg) q)
          have h2 := Classical.choose_spec (hced_dest p π_inv (htag_pres g⁻¹ hg_inv)
            (Classical.choose (hced_dest p π (htag_pres g hg) q)))
          have h := π.symm_apply_apply (.centerEdge p q)
          change π⁻¹ (π (.centerEdge p q)) = .centerEdge p q at h
          rw [← hπ_inv_eq] at h
          rw [h1, h2] at h
          exact (OrbitSticker.centerEdge.inj h).2
        right_inv := fun q ↦ by
          have h1 := Classical.choose_spec (hced_dest p π_inv (htag_pres g⁻¹ hg_inv) q)
          have h2 := Classical.choose_spec (hced_dest p π (htag_pres g hg)
            (Classical.choose (hced_dest p π_inv (htag_pres g⁻¹ hg_inv) q)))
          have h := π.apply_symm_apply (.centerEdge p q)
          change π (π⁻¹ (.centerEdge p q)) = .centerEdge p q at h
          rw [← hπ_inv_eq] at h
          rw [h1, h2] at h
          exact (OrbitSticker.centerEdge.inj h).2 }
    refine ⟨(w_c, w_se, w_ce, ρ_cc, ρ_ce), ?_⟩
    apply (orbitPermEquiv hn).symm.injective
    dsimp only [orbitTupleToStickerPerm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [MulEquiv.symm_apply_apply]
    apply Equiv.Perm.ext
    intro x
    cases x with
    | corner s =>
      rcases s with ⟨c, o⟩
      have hc := Classical.choose_spec (hcorner_shift c) o
      rw [orbitTupleToOrbitPerm_corner, wreathToStickerPerm_apply]
      dsimp only [w_c]
      have hinv : σ_c⁻¹ (σ_c c) = c := σ_c.symm_apply_apply c
      rw [hinv, toAdd_ofAdd]
      exact hc.symm
    | singleEdge hodd s =>
      rcases s with ⟨e, o⟩
      rw [orbitTupleToOrbitPerm_singleEdge, wreathToStickerPerm_apply]
      let τ_to : SingleEdgePos → SingleEdgePos := fun e' ↦
        (Classical.choose (hse_dest hodd π (htag_pres g hg) (e', 0))).1
      have hfst : ∀ e' o', ∃ o'',
          π (.singleEdge hodd (e', o')) = .singleEdge hodd (τ_to e', o'') := by
        intro e' o'
        obtain ⟨s', hs'⟩ := hse_dest hodd π (htag_pres g hg) (e', o')
        have hs0 := Classical.choose_spec (hse_dest hodd π (htag_pres g hg) (e', 0))
        have hsc := hsame_pres g hg (.singleEdge hodd (e', o')) (.singleEdge hodd (e', 0)) rfl
        rw [hs', hs0] at hsc
        exact ⟨s'.2, hs'.trans (congrArg (OrbitSticker.singleEdge hodd) (Prod.ext hsc rfl))⟩
      let φ : ZMod 2 → ZMod 2 := fun o' ↦ Classical.choose (hfst e o')
      have hφ_spec : ∀ o', π (.singleEdge hodd (e, o')) = .singleEdge hodd (τ_to e, φ o') :=
        fun o' ↦ Classical.choose_spec (hfst e o')
      have hφ_inj : Function.Injective φ := by
        intro o₁ o₂ ho
        have h1 := hφ_spec o₁
        rw [ho, ← hφ_spec o₂] at h1
        exact (Prod.mk.inj (OrbitSticker.singleEdge.inj (π.injective h1))).2
      have hinv : (w_se ⟨0, hodd⟩).right⁻¹ ((w_se ⟨0, hodd⟩).right e) = e :=
        (w_se ⟨0, hodd⟩).right.symm_apply_apply e
      change OrbitSticker.singleEdge hodd
        ((w_se ⟨0, hodd⟩).right e,
          o + Multiplicative.toAdd ((w_se ⟨0, hodd⟩).left ((w_se ⟨0, hodd⟩).right e))) =
        π (.singleEdge hodd (e, o))
      have hl : Multiplicative.toAdd ((w_se ⟨0, hodd⟩).left ((w_se ⟨0, hodd⟩).right e)) = φ 0 := by
        dsimp only [w_se, φ]
        rw [hinv, toAdd_ofAdd]
      rw [hl, ← zmod2_bijective_eq_add hφ_inj o, hφ_spec o]
      rfl
    | coupledEdge i s =>
      rcases s with ⟨e, o⟩
      rw [orbitTupleToOrbitPerm_coupledEdge, wreathToStickerPerm_apply]
      let τ_to : CoupledEdgePos → CoupledEdgePos := fun e' ↦
        (Classical.choose (hce_dest i π (htag_pres g hg) (e', 0))).1
      have hfst : ∀ e' o', ∃ o'',
          π (.coupledEdge i (e', o')) = .coupledEdge i (τ_to e', o'') := by
        intro e' o'
        obtain ⟨s', hs'⟩ := hce_dest i π (htag_pres g hg) (e', o')
        have hs0 := Classical.choose_spec (hce_dest i π (htag_pres g hg) (e', 0))
        have hsc := hsame_pres g hg (.coupledEdge i (e', o')) (.coupledEdge i (e', 0)) ⟨rfl, rfl⟩
        rw [hs', hs0] at hsc
        exact ⟨s'.2, hs'.trans (congrArg (OrbitSticker.coupledEdge i) (Prod.ext hsc.2 rfl))⟩
      let φ : ZMod 2 → ZMod 2 := fun o' ↦ Classical.choose (hfst e o')
      have hφ_spec : ∀ o', π (.coupledEdge i (e, o')) = .coupledEdge i (τ_to e, φ o') :=
        fun o' ↦ Classical.choose_spec (hfst e o')
      have hφ_inj : Function.Injective φ := by
        intro o₁ o₂ ho
        have h1 := hφ_spec o₁
        rw [ho, ← hφ_spec o₂] at h1
        exact (Prod.mk.inj (OrbitSticker.coupledEdge.inj (π.injective h1)).2).2
      have hinv : (w_ce i).right⁻¹ ((w_ce i).right e) = e := (w_ce i).right.symm_apply_apply e
      change OrbitSticker.coupledEdge i
        ((w_ce i).right e,
          o + Multiplicative.toAdd ((w_ce i).left ((w_ce i).right e))) =
        π (.coupledEdge i (e, o))
      have hl : Multiplicative.toAdd ((w_ce i).left ((w_ce i).right e)) = φ 0 := by
        dsimp only [w_ce, φ]
        rw [hinv, toAdd_ofAdd]
      rw [hl, ← zmod2_bijective_eq_add hφ_inj o, hφ_spec o]
      rfl
    | centerCorner i p =>
      exact (Classical.choose_spec (hcc_dest i π (htag_pres g hg) p)).symm
    | centerEdge p q =>
      exact (Classical.choose_spec (hced_dest p π (htag_pres g hg) q)).symm
    | fixedCenter hodd f =>
      have ht := htag_pres g hg (.fixedCenter hodd f)
      cases h : π (.fixedCenter hodd f)
      all_goals rw [h] at ht
      all_goals try contradiction
      injection ht with hf
      subst hf
      rfl

/-- Isomorphism from a group `G` onto the range of an injective homomorphism `f : G →* H`. -/
noncomputable def mulEquivRangeOfInjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : G ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (Subtype.ext_iff.mp h), f.rangeRestrict_surjective⟩

/-- `Fintype` structure on `TauCeti.WreathProduct (Multiplicative (ZMod m)) ι`. -/
noncomputable scoped instance instFintypeWreathProduct (m : ℕ) [NeZero m] (ι : Type*) [Fintype ι]
    [DecidableEq ι] : Fintype (TauCeti.WreathProduct (Multiplicative (ZMod m)) ι) :=
  Fintype.ofEquiv (Equiv.Perm ι × (ι → ZMod m))
    { toFun := fun p ↦ ⟨fun i ↦ Multiplicative.ofAdd (p.2 i), p.1⟩
      invFun := fun w ↦ (w.right, fun i ↦ Multiplicative.toAdd (w.left i))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical group isomorphism between `OrbitConfigTuple n` and `ConfigGroup n` (`2 ≤ n`). -/
noncomputable def orbitConfigTupleMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    OrbitConfigTuple n ≃* ConfigGroup n :=
  (mulEquivRangeOfInjective (orbitTupleToStickerPerm hn)
    (orbitTupleToStickerPerm_injective hn)).trans
    (MulEquiv.subgroupCongr (range_orbitTupleToStickerPerm_eq_configGroup hn))

/-! ### Section 3.1 Theorems 1–5: Orbit Subgroups $\mathbf{C}', \mathbf{E}_S', \mathbf{E}_{C_i}',
\mathbf{Z}_{C_i}', \mathbf{Z}_{E_{i,j}}'$ -/

/-- The corner configuration subgroup $\mathbf{C}' \le \mathrm{Sym}(\mathrm{Sticker}\, n)$
permuting and orienting corner cubies while fixing all other cubie orbits (`main.tex:232`). -/
noncomputable def CornerConfigSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  ((embedCornerPerm hn).comp (wreathToStickerPerm 3 CornerPos)).range

/-- The single-edge configuration subgroup $\mathbf{E}_S' \le \mathrm{Sym}(\mathrm{Sticker}\, n)$
permuting and orienting single-edge cubies (`main.tex:232`). -/
noncomputable def SingleEdgeConfigSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  ((embedSingleEdgePerm hn).comp (wreathToStickerPerm 2 SingleEdgePos)).range

/-- The coupled-edge configuration subgroup $\mathbf{E}_{C_i}'$ of `Equiv.Perm (Sticker n)`
in internal slice `i` (`main.tex:232`). -/
noncomputable def CoupledEdgeConfigSubgroup {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  ((embedCoupledEdgePerm hn i).comp (wreathToStickerPerm 2 CoupledEdgePos)).range

/-- The center-corner configuration subgroup $\mathbf{Z}_{C_i}'$ of `Equiv.Perm (Sticker n)`
in internal slice `i` (`main.tex:232`). -/
noncomputable def CenterCornerConfigSubgroup {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  (embedCenterCornerPerm hn i).range

/-- The center-edge configuration subgroup
$\mathbf{Z}_{E_{i,j}}' \le \mathrm{Sym}(\mathrm{Sticker}\, n)$ in chiral orbit `p = (i, j)`
(`main.tex:232`). -/
noncomputable def CenterEdgeConfigSubgroup {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  (embedCenterEdgePerm hn p).range

/-- Scoped typeclass instance `instFintypeCornerConfigSubgroup`. -/
noncomputable scoped instance instFintypeCornerConfigSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Fintype (CornerConfigSubgroup hn) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeSingleEdgeConfigSubgroup`. -/
noncomputable scoped instance instFintypeSingleEdgeConfigSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Fintype (SingleEdgeConfigSubgroup hn) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeCoupledEdgeConfigSubgroup`. -/
noncomputable scoped instance instFintypeCoupledEdgeConfigSubgroup {n : ℕ} (hn : 2 ≤ n)
    (i : CoupledSliceIdx n) : Fintype (CoupledEdgeConfigSubgroup hn i) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeCenterCornerConfigSubgroup`. -/
noncomputable scoped instance instFintypeCenterCornerConfigSubgroup {n : ℕ} (hn : 2 ≤ n)
    (i : CoupledSliceIdx n) : Fintype (CenterCornerConfigSubgroup hn i) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeCenterEdgeConfigSubgroup`. -/
noncomputable scoped instance instFintypeCenterEdgeConfigSubgroup {n : ℕ} (hn : 2 ≤ n)
    (p : CenterEdgeOrbitIdx n) : Fintype (CenterEdgeConfigSubgroup hn p) := Fintype.ofFinite _

theorem cornerConfigSubgroup_le {n : ℕ} (hn : 2 ≤ n) :
    CornerConfigSubgroup hn ≤ ConfigGroup n := by
  rw [ ← range_orbitTupleToStickerPerm_eq_configGroup hn ]
  rintro _ ⟨w, rfl⟩
  refine ⟨(w, 1, 1, 1, 1), ?_⟩
  apply (orbitPermEquiv hn).symm.injective
  dsimp only [orbitTupleToStickerPerm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [embedCornerPerm_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  apply Equiv.Perm.ext
  intro x
  cases x
  all_goals simp

theorem singleEdgeConfigSubgroup_le {n : ℕ} (hn : 2 ≤ n) :
    SingleEdgeConfigSubgroup hn ≤ ConfigGroup n := by
  rw [ ← range_orbitTupleToStickerPerm_eq_configGroup hn ]
  rintro _ ⟨w, rfl⟩
  refine ⟨(1, fun _ ↦ w, 1, 1, 1), ?_⟩
  apply (orbitPermEquiv hn).symm.injective
  dsimp only [orbitTupleToStickerPerm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [embedSingleEdgePerm_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  apply Equiv.Perm.ext
  intro x
  cases x
  all_goals simp

theorem coupledEdgeConfigSubgroup_le {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    CoupledEdgeConfigSubgroup hn i ≤ ConfigGroup n := by
  rw [ ← range_orbitTupleToStickerPerm_eq_configGroup hn ]
  rintro _ ⟨w, rfl⟩
  refine ⟨(1, 1, Pi.mulSingle i w, 1, 1), ?_⟩
  apply (orbitPermEquiv hn).symm.injective
  dsimp only [orbitTupleToStickerPerm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [embedCoupledEdgePerm_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  apply Equiv.Perm.ext
  intro x
  cases x with
  | coupledEdge j s =>
    by_cases hji : j = i
    all_goals simp [hji]
  | _ => simp

theorem centerCornerConfigSubgroup_le {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    CenterCornerConfigSubgroup hn i ≤ ConfigGroup n := by
  rw [ ← range_orbitTupleToStickerPerm_eq_configGroup hn ]
  rintro _ ⟨σ, rfl⟩
  refine ⟨(1, 1, 1, Pi.mulSingle i σ, 1), ?_⟩
  apply (orbitPermEquiv hn).symm.injective
  dsimp only [orbitTupleToStickerPerm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [embedCenterCornerPerm_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  apply Equiv.Perm.ext
  intro x
  cases x with
  | centerCorner j p =>
    by_cases hji : j = i
    all_goals simp [hji]
  | _ => simp

theorem centerEdgeConfigSubgroup_le {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n) :
    CenterEdgeConfigSubgroup hn p ≤ ConfigGroup n := by
  rw [ ← range_orbitTupleToStickerPerm_eq_configGroup hn ]
  rintro _ ⟨σ, rfl⟩
  refine ⟨(1, 1, 1, 1, Pi.mulSingle p σ), ?_⟩
  apply (orbitPermEquiv hn).symm.injective
  dsimp only [orbitTupleToStickerPerm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [embedCenterEdgePerm_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  apply Equiv.Perm.ext
  intro x
  cases x with
  | centerEdge q r =>
    by_cases hqp : q = p
    all_goals simp [hqp]
  | _ => simp

/-- Underlying Cartesian-product bijection between the wreath product $\mathbb{Z}_m \wr
\mathbf{S}_k$ and $\mathbf{S}_k \times \mathbb{Z}_m^k$ (`main.tex:304, 316`). -/
def wreathProdEquiv (m k : ℕ) :
    TauCeti.WreathProduct (Multiplicative (ZMod m)) (Fin k) ≃
      Equiv.Perm (Fin k) × (Fin k → ZMod m) where
  toFun w := (w.right, fun i ↦ Multiplicative.toAdd (w.left i))
  invFun p := ⟨fun i ↦ Multiplicative.ofAdd (p.2 i), p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_wreathModel (m k : ℕ) [NeZero m] :
    Fintype.card (TauCeti.WreathProduct (Multiplicative (ZMod m)) (Fin k)) =
      Nat.factorial k * m ^ k := by
  rw [← Nat.card_eq_fintype_card, TauCeti.WreathProduct.card]
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, Fintype.card_fin,
    mul_comm]

/-- **Theorem 1** (`main.tex:234-236`): the corner
configuration subgroup $\mathbf{C}'$ is isomorphic as a group to the wreath product
$\mathbb{Z}_3 \wr \mathbf{S}_8 = \mathbb{Z}_3^8 \rtimes \mathbf{S}_8$. -/
noncomputable def cornerConfigSubgroup_mulEquiv {n : ℕ} (hn : 2 ≤ n) :
    CornerConfigSubgroup hn ≃* CornerWreathModel :=
  (mulEquivRangeOfInjective ((embedCornerPerm hn).comp (wreathToStickerPerm 3 CornerPos))
    ((embedCornerPerm_injective hn).comp (wreathToStickerPerm_injective 3 CornerPos))).symm.trans
    (TauCeti.WreathProduct.congr (Fintype.equivFinOfCardEq card_cornerPos))

/-- Underlying Cartesian-product bijection $(\sigma, x) \in \mathbf{S}_8 \times \mathbb{Z}_3^8$
constructed in the proof of **Theorem 1** (`main.tex:304`). -/
noncomputable def cornerConfigSubgroup_equiv_prod {n : ℕ} (hn : 2 ≤ n) :
    CornerConfigSubgroup hn ≃ Equiv.Perm (Fin 8) × (Fin 8 → ZMod 3) :=
  (cornerConfigSubgroup_mulEquiv hn).toEquiv.trans (wreathProdEquiv 3 8)

theorem card_cornerConfigSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (CornerConfigSubgroup hn) = Nat.factorial 8 * 3 ^ 8 := by
  rw [Fintype.card_congr (cornerConfigSubgroup_mulEquiv hn).toEquiv, card_wreathModel]

/-- **Theorem 2** (`main.tex:238-240`): on any odd
cube ($n \ge 3$), the single-edge configuration subgroup $\mathbf{E}_S'$ is isomorphic as a group
to the wreath product $\mathbb{Z}_2 \wr \mathbf{S}_{12} = \mathbb{Z}_2^{12} \rtimes
\mathbf{S}_{12}$. -/
noncomputable def singleEdgeConfigSubgroup_mulEquiv {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    SingleEdgeConfigSubgroup hn ≃* SingleEdgeWreathModel :=
  (mulEquivRangeOfInjective ((embedSingleEdgePerm hn).comp (wreathToStickerPerm 2 SingleEdgePos))
    ((embedSingleEdgePerm_injective hn hodd).comp
      (wreathToStickerPerm_injective 2 SingleEdgePos))).symm.trans
    (TauCeti.WreathProduct.congr (Fintype.equivFinOfCardEq card_singleEdgePos))

/-- Underlying Cartesian-product bijection $(\tau_s, z) \in \mathbf{S}_{12} \times
\mathbb{Z}_2^{12}$ constructed in the proof of **Theorem 2**
(`main.tex:304`). -/
noncomputable def singleEdgeConfigSubgroup_equiv_prod {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    SingleEdgeConfigSubgroup hn ≃ Equiv.Perm (Fin 12) × (Fin 12 → ZMod 2) :=
  (singleEdgeConfigSubgroup_mulEquiv hn hodd).toEquiv.trans (wreathProdEquiv 2 12)

theorem card_singleEdgeConfigSubgroup {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    Fintype.card (SingleEdgeConfigSubgroup hn) = Nat.factorial 12 * 2 ^ 12 := by
  rw [Fintype.card_congr (singleEdgeConfigSubgroup_mulEquiv hn hodd).toEquiv, card_wreathModel]

/-- **Theorem 3** (`main.tex:307-309`): for each
internal slice `i`, the coupled-edge configuration subgroup $\mathbf{E}_{C_i}'$ is isomorphic as a
group to the wreath product $\mathbb{Z}_2 \wr \mathbf{S}_{24} = \mathbb{Z}_2^{24} \rtimes
\mathbf{S}_{24}$. -/
noncomputable def coupledEdgeConfigSubgroup_mulEquiv {n : ℕ} (hn : 2 ≤ n)
    (i : CoupledSliceIdx n) : CoupledEdgeConfigSubgroup hn i ≃* CoupledEdgeWreathModel :=
  (mulEquivRangeOfInjective
    ((embedCoupledEdgePerm hn i).comp (wreathToStickerPerm 2 CoupledEdgePos))
    ((embedCoupledEdgePerm_injective hn i).comp
      (wreathToStickerPerm_injective 2 CoupledEdgePos))).symm.trans
    (TauCeti.WreathProduct.congr (Fintype.equivFinOfCardEq card_coupledEdgePos))

/-- Underlying Cartesian-product bijection $(\tau_{c_i}, y_i) \in \mathbf{S}_{24} \times
\mathbb{Z}_2^{24}$ constructed in the proof of **Theorem 3**
(`main.tex:316`). -/
noncomputable def coupledEdgeConfigSubgroup_equiv_prod {n : ℕ} (hn : 2 ≤ n)
    (i : CoupledSliceIdx n) :
    CoupledEdgeConfigSubgroup hn i ≃ Equiv.Perm (Fin 24) × (Fin 24 → ZMod 2) :=
  (coupledEdgeConfigSubgroup_mulEquiv hn i).toEquiv.trans (wreathProdEquiv 2 24)

theorem card_coupledEdgeConfigSubgroup {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Fintype.card (CoupledEdgeConfigSubgroup hn i) = Nat.factorial 24 * 2 ^ 24 := by
  rw [Fintype.card_congr (coupledEdgeConfigSubgroup_mulEquiv hn i).toEquiv, card_wreathModel]

/-- **Theorem 4** (`main.tex:346-348`): for each
internal slice `i`, the center-corner configuration subgroup $\mathbf{Z}_{C_i}'$ is isomorphic to
$\mathbf{S}_{24}$. -/
noncomputable def centerCornerConfigSubgroup_mulEquiv {n : ℕ} (hn : 2 ≤ n)
    (i : CoupledSliceIdx n) : CenterCornerConfigSubgroup hn i ≃* Equiv.Perm (Fin 24) :=
  (mulEquivRangeOfInjective (embedCenterCornerPerm hn i)
    (embedCenterCornerPerm_injective hn i)).symm.trans
    (Fintype.equivFinOfCardEq card_centerCornerPos).permCongrHom

theorem card_centerCornerConfigSubgroup {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Fintype.card (CenterCornerConfigSubgroup hn i) = Nat.factorial 24 := by
  rw [Fintype.card_congr (centerCornerConfigSubgroup_mulEquiv hn i).toEquiv, Fintype.card_perm,
    Fintype.card_fin]

/-- **Theorem 5** (`main.tex:350-352`): for each
center-edge orbit `p = (i, j)`, the center-edge configuration subgroup $\mathbf{Z}_{E_{i,j}}'$ is
isomorphic to $\mathbf{S}_{24}$. -/
noncomputable def centerEdgeConfigSubgroup_mulEquiv {n : ℕ} (hn : 2 ≤ n)
    (p : CenterEdgeOrbitIdx n) : CenterEdgeConfigSubgroup hn p ≃* Equiv.Perm (Fin 24) :=
  (mulEquivRangeOfInjective (embedCenterEdgePerm hn p)
    (embedCenterEdgePerm_injective hn p)).symm.trans
    (Fintype.equivFinOfCardEq card_centerEdgePos).permCongrHom

theorem card_centerEdgeConfigSubgroup {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n) :
    Fintype.card (CenterEdgeConfigSubgroup hn p) = Nat.factorial 24 := by
  rw [Fintype.card_congr (centerEdgeConfigSubgroup_mulEquiv hn p).toEquiv, Fintype.card_perm,
    Fintype.card_fin]

/-! ### Section 3.1 Theorems 6–7 & Corollaries 1–2: Structure of $\mathcal{S}_{\mathrm{conf}}$ -/

/-- Reindexes a finite direct power `(ι → G)` along a bijection `ι ≃ κ`. -/
def piCongrLeftMulEquiv {ι κ : Type*} (G : Type*) [Group G] (e : ι ≃ κ) :
    (ι → G) ≃* (κ → G) where
  toEquiv := Equiv.piCongrLeft' (fun _ ↦ G) e
  map_mul' _ _ := rfl

/-- Applies a group isomorphism `G ≃* H` coordinatewise across `(ι → G)`. -/
def piCongrRightMulEquiv {ι : Type*} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (ι → G) ≃* (ι → H) where
  toFun f i := e (f i)
  invFun f i := e.symm (f i)
  left_inv f := funext fun i ↦ e.symm_apply_apply (f i)
  right_inv f := funext fun i ↦ e.apply_symm_apply (f i)
  map_mul' f g := funext fun i ↦ map_mul e (f i) (g i)

/-- **Theorem 6** (`main.tex:441-443`): on an odd $n \times n \times n$
Rubik's Cube ($n \ge 3$), $\mathcal{S}_{\mathrm{conf}}$ is isomorphic as a group to
$\mathbf{C}' \times \mathbf{E}_S' \times (\mathbf{E}_C')^{(n-3)/2} \times
(\mathbf{Z}_C')^{(n-3)/2} \times (\mathbf{Z}_E')^{(n-3)^2/4}$. -/
noncomputable def configGroup_odd_mulEquiv {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ConfigGroup n ≃*
      CornerWreathModel ×
        SingleEdgeWreathModel ×
        (Fin ((n - 3) / 2) → CoupledEdgeWreathModel) ×
        (Fin ((n - 3) / 2) → Equiv.Perm (Fin 24)) ×
        (Fin ((n - 3) ^ 2 / 4) → Equiv.Perm (Fin 24)) := by
  have h2n : 2 ≤ n := by omega
  let eOdd : { _u : Fin 1 // Odd n } ≃ Fin 1 :=
    { toFun := fun x ↦ x.1
      invFun := fun u ↦ ⟨u, hodd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eSe : ({ _u : Fin 1 // Odd n } → SingleEdgeWreath) ≃* SingleEdgeWreathModel :=
    (piCongrLeftMulEquiv SingleEdgeWreath eOdd).trans
      ((MulEquiv.piUnique fun _ : Fin 1 ↦ SingleEdgeWreath).trans
        (TauCeti.WreathProduct.congr (Fintype.equivFinOfCardEq card_singleEdgePos)))
  let eIdx1 : CoupledSliceIdx n ≃ Fin ((n - 3) / 2) :=
    Fintype.equivFinOfCardEq (card_coupledSliceIdx_odd hodd hn)
  let eIdx2 : CenterEdgeOrbitIdx n ≃ Fin ((n - 3) ^ 2 / 4) :=
    Fintype.equivFinOfCardEq (card_centerEdgeOrbitIdx_odd hodd hn)
  let eCe : (CoupledSliceIdx n → CoupledEdgeWreath) ≃*
      (Fin ((n - 3) / 2) → CoupledEdgeWreathModel) :=
    (piCongrLeftMulEquiv CoupledEdgeWreath eIdx1).trans
      (piCongrRightMulEquiv
        (TauCeti.WreathProduct.congr (Fintype.equivFinOfCardEq card_coupledEdgePos)))
  let eCc : (CoupledSliceIdx n → Equiv.Perm CenterCornerPos) ≃*
      (Fin ((n - 3) / 2) → Equiv.Perm (Fin 24)) :=
    (piCongrLeftMulEquiv (Equiv.Perm CenterCornerPos) eIdx1).trans
      (piCongrRightMulEquiv (Fintype.equivFinOfCardEq card_centerCornerPos).permCongrHom)
  let eCed : (CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) ≃*
      (Fin ((n - 3) ^ 2 / 4) → Equiv.Perm (Fin 24)) :=
    (piCongrLeftMulEquiv (Equiv.Perm CenterEdgePos) eIdx2).trans
      (piCongrRightMulEquiv (Fintype.equivFinOfCardEq card_centerEdgePos).permCongrHom)
  exact (orbitConfigTupleMulEquiv h2n).symm.trans
    (MulEquiv.prodCongr
      (TauCeti.WreathProduct.congr (Fintype.equivFinOfCardEq card_cornerPos))
      (MulEquiv.prodCongr eSe (MulEquiv.prodCongr eCe (MulEquiv.prodCongr eCc eCed))))

/-- **Theorem 7** (`main.tex:449-451`): on an even $n \times n \times n$
Rubik's Cube ($n \ge 2$), $\mathcal{S}_{\mathrm{conf}}$ is isomorphic as a group to
$\mathbf{C}' \times (\mathbf{E}_C')^{(n-2)/2} \times (\mathbf{Z}_C')^{(n-2)/2} \times
(\mathbf{Z}_E')^{(n-2)(n-4)/4}$. -/
noncomputable def configGroup_even_mulEquiv {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ConfigGroup n ≃*
      CornerWreathModel ×
        (Fin ((n - 2) / 2) → CoupledEdgeWreathModel) ×
        (Fin ((n - 2) / 2) → Equiv.Perm (Fin 24)) ×
        (Fin ((n - 2) * (n - 4) / 4) → Equiv.Perm (Fin 24)) := by
  have hempty : IsEmpty { _u : Fin 1 // Odd n } :=
    ⟨fun x ↦ Nat.not_odd_iff_even.mpr heven x.2⟩
  let eDrop :
      (({ _u : Fin 1 // Odd n } → SingleEdgeWreath) ×
        (CoupledSliceIdx n → CoupledEdgeWreath) ×
        (CoupledSliceIdx n → Equiv.Perm CenterCornerPos) ×
        (CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos)) ≃*
      ((CoupledSliceIdx n → CoupledEdgeWreath) ×
        (CoupledSliceIdx n → Equiv.Perm CenterCornerPos) ×
        (CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos)) :=
    { toFun := fun p ↦ p.2
      invFun := fun q ↦ (1, q)
      left_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eIdx1 : CoupledSliceIdx n ≃ Fin ((n - 2) / 2) :=
    Fintype.equivFinOfCardEq (card_coupledSliceIdx_even heven hn)
  let eIdx2 : CenterEdgeOrbitIdx n ≃ Fin ((n - 2) * (n - 4) / 4) :=
    Fintype.equivFinOfCardEq (card_centerEdgeOrbitIdx_even heven hn)
  let eCe : (CoupledSliceIdx n → CoupledEdgeWreath) ≃*
      (Fin ((n - 2) / 2) → CoupledEdgeWreathModel) :=
    (piCongrLeftMulEquiv CoupledEdgeWreath eIdx1).trans
      (piCongrRightMulEquiv
        (TauCeti.WreathProduct.congr (Fintype.equivFinOfCardEq card_coupledEdgePos)))
  let eCc : (CoupledSliceIdx n → Equiv.Perm CenterCornerPos) ≃*
      (Fin ((n - 2) / 2) → Equiv.Perm (Fin 24)) :=
    (piCongrLeftMulEquiv (Equiv.Perm CenterCornerPos) eIdx1).trans
      (piCongrRightMulEquiv (Fintype.equivFinOfCardEq card_centerCornerPos).permCongrHom)
  let eCed : (CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) ≃*
      (Fin ((n - 2) * (n - 4) / 4) → Equiv.Perm (Fin 24)) :=
    (piCongrLeftMulEquiv (Equiv.Perm CenterEdgePos) eIdx2).trans
      (piCongrRightMulEquiv (Fintype.equivFinOfCardEq card_centerEdgePos).permCongrHom)
  exact (orbitConfigTupleMulEquiv hn).symm.trans
    (MulEquiv.prodCongr
      (TauCeti.WreathProduct.congr (Fintype.equivFinOfCardEq card_cornerPos))
      (eDrop.trans (MulEquiv.prodCongr eCe (MulEquiv.prodCongr eCc eCed))))

/-- **Corollary 1** (`main.tex:457-459`): exact cardinality of
$\mathcal{S}_{\mathrm{conf}}$ for odd $n \ge 3$:
$|\mathcal{S}_{\mathrm{conf}_{\mathrm{odd}}}| = 8! \cdot 3^8 \cdot 12! \cdot 2^{12(n-2)} \cdot
(24!)^{(n-3)(n+1)/4}$. -/
theorem card_configGroup_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Fintype.card (ConfigGroup n) =
      Nat.factorial 8 * 3 ^ 8 * Nat.factorial 12 * 2 ^ (12 * (n - 2)) *
        (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) := by
  rw [Fintype.card_congr (configGroup_odd_mulEquiv hn hodd).toEquiv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    card_wreathModel]
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : (2 * m + 1 - 3) / 2 = m - 1 := by omega
  have hm2 : (2 * m + 1 - 3) ^ 2 / 4 = (m - 1) ^ 2 := by
    have hsub : 2 * m + 1 - 3 = 2 * (m - 1) := by omega
    rw [hsub, show (2 * (m - 1)) ^ 2 = 4 * (m - 1) ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hm3 : (2 * m + 1 - 3) * (2 * m + 1 + 1) / 4 = (m - 1) + (m - 1) + (m - 1) ^ 2 := by
    have hsub : 2 * m + 1 - 3 = 2 * (m - 1) := by omega
    have hadd : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hm_ge : 1 ≤ m := by omega
    have hprod : 2 * (m - 1) * (2 * (m + 1)) =
        4 * ((m - 1) + (m - 1) + (m - 1) ^ 2) := by
      rcases Nat.exists_eq_add_of_le hm_ge with ⟨k, rfl⟩
      simp only [Nat.add_sub_cancel_left]
      ring
    rw [hsub, hadd, hprod, Nat.mul_div_cancel_left _ (by decide)]
  have hm4 : 12 * (2 * m + 1 - 2) = 12 + 24 * (m - 1) := by omega
  rw [hm1, hm2, hm3, hm4, mul_pow, ← pow_mul, pow_add, pow_add, pow_add]
  ring

/-- **Corollary 2** (`main.tex:461-463`): exact cardinality of
$\mathcal{S}_{\mathrm{conf}}$ for even $n \ge 2$:
$|\mathcal{S}_{\mathrm{conf}_{\mathrm{even}}}| = 8! \cdot 3^8 \cdot 2^{12(n-2)} \cdot
(24!)^{n(n-2)/4}$. -/
theorem card_configGroup_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Fintype.card (ConfigGroup n) =
      Nat.factorial 8 * 3 ^ 8 * 2 ^ (12 * (n - 2)) *
        (Nat.factorial 24) ^ (n * (n - 2) / 4) := by
  rw [Fintype.card_congr (configGroup_even_mulEquiv hn heven).toEquiv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    card_wreathModel]
  obtain ⟨m, rfl⟩ := heven
  have hm_ge : 1 ≤ m := by omega
  have hm1 : (m + m - 2) / 2 = m - 1 := by omega
  have hm2 : (m + m - 2) * (m + m - 4) / 4 = (m - 1) * (m - 2) := by
    have hs1 : m + m - 2 = 2 * (m - 1) := by omega
    have hs2 : m + m - 4 = 2 * (m - 2) := by omega
    rw [hs1, hs2, show 2 * (m - 1) * (2 * (m - 2)) = 4 * ((m - 1) * (m - 2)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hm3 : (m + m) * (m + m - 2) / 4 = (m - 1) + (m - 1) + (m - 1) * (m - 2) := by
    rcases eq_or_ne m 1 with rfl | hm2'
    · decide
    · have hm_ge2 : 2 ≤ m := by omega
      rcases Nat.exists_eq_add_of_le hm_ge2 with ⟨k, rfl⟩
      have h1 : (2 + k + (2 + k)) * (2 + k + (2 + k) - 2) =
          4 * ((2 + k - 1) + (2 + k - 1) + (2 + k - 1) * (2 + k - 2)) := by
        have ha : 2 + k + (2 + k) - 2 = 2 + 2 * k := by omega
        have hb : 2 + k - 1 = 1 + k := by omega
        have hc : 2 + k - 2 = k := by omega
        rw [ha, hb, hc]
        ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  have hm4 : 12 * (m + m - 2) = 24 * (m - 1) := by omega
  rw [hm1, hm2, hm3, hm4, mul_pow, ← pow_mul, pow_add, pow_add]
  ring

/-- Worked example $n = 2$ (`main.tex:465`): $|\mathcal{S}_{\mathrm{conf}}(2)| = 8! \cdot 3^8$. -/
theorem card_configGroup_two :
    Fintype.card (ConfigGroup 2) = Nat.factorial 8 * 3 ^ 8 := by
  have h := card_configGroup_even (by decide : 2 ≤ 2) (by decide : Even 2)
  have e1 : 2 ^ (12 * (2 - 2)) = 1 := rfl
  have e2 : (Nat.factorial 24) ^ (2 * (2 - 2) / 4) = 1 := rfl
  rw [e1, e2, mul_one, mul_one] at h
  exact h

/-- Worked example $n = 3$ (`main.tex:465`):
$|\mathcal{S}_{\mathrm{conf}}(3)| = 8! \cdot 3^8 \cdot 12! \cdot 2^{12}$. -/
theorem card_configGroup_three :
    Fintype.card (ConfigGroup 3) = Nat.factorial 8 * 3 ^ 8 * Nat.factorial 12 * 2 ^ 12 := by
  have h := card_configGroup_odd (by decide : 3 ≤ 3) (by decide : Odd 3)
  have e1 : 12 * (3 - 2) = 12 := rfl
  have e2 : (Nat.factorial 24) ^ ((3 - 3) * (3 + 1) / 4) = 1 := rfl
  rw [e1, e2, mul_one] at h
  exact h

/-- Worked example $n = 5$ (`main.tex:465`):
$|\mathcal{S}_{\mathrm{conf}}(5)| = 8! \cdot 3^8 \cdot 12! \cdot 2^{36} \cdot (24!)^3$. -/
theorem card_configGroup_five :
    Fintype.card (ConfigGroup 5) =
      Nat.factorial 8 * 3 ^ 8 * Nat.factorial 12 * 2 ^ 36 * (Nat.factorial 24) ^ 3 := by
  have h := card_configGroup_odd (by decide : 3 ≤ 5) (by decide : Odd 5)
  have e1 : 12 * (5 - 2) = 36 := rfl
  have e2 : (5 - 3) * (5 + 1) / 4 = 3 := rfl
  rw [e1, e2] at h
  exact h

end RubiksCube

end Papers.arxiv_2112_08602
