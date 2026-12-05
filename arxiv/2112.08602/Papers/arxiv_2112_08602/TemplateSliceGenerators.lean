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

public import Papers.arxiv_2112_08602.TemplateGenerators

/-!
# Orbit-Template Move Words for Coupled Edges, Center Corners, and Center Edges

This module proves the commutator and conjugation-closure generation theorems on the internal-slice
cubie-orbit templates `CoupledEdgeSticker`, `CenterCornerPos`, and `CenterEdgePos`, together with
the odd coupled-edge parity word used on the $4 \times 4 \times 4$ Rubik's Cube.

## Main declarations

- `RubiksCube.mecCoupled`, `RubiksCube.oddCoupledCoupled`,
  `RubiksCube.liftCoupledEdgePos_mem_conjClosure_of_alternatingGroup`: coupled-edge 3-cycle
  conjugation-closure generation and even-cube parity word sign computations.
- `RubiksCube.mzcCenterCorner`, `RubiksCube.mzNonMidCenterEdge`, `RubiksCube.mzMidCenterEdge`:
  unified 3-cycle commutators on center corners and center edges (non-central and central slices).
- `RubiksCube.alternatingGroup_le_centerCorner_conjClosure`,
  `RubiksCube.alternatingGroup_le_centerEdge_nonMid_conjClosure`,
  `RubiksCube.alternatingGroup_le_centerEdge_mid_conjClosure`: alternating group generation inside
  the respective conjugation closures.

## Source correspondence

Corresponds to Section 3.2 (Theorems
`\ref{thrm:center_corners_only_subgroup}`, `\ref{thrm:center_edges_only_subgroup}`, and
`\ref{thrm:coupled_edges_only_subgroup}`) of `arXiv:2112.08602` (v1, 2021-12-15).
-/

@[expose] public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Single Edges: Three-Cycle and Orientation-Flip Generation -/

/-- The single-edge 3-cycle `[F, [R : S]]` on `SingleEdgeSticker`. -/
def mesSingleEdge : Equiv.Perm SingleEdgeSticker :=
  mesWord singleEdgeFaceTurn (singleEdgeMidTurn .F)

theorem mesSingleEdge_def :
    mesSingleEdge = mesWord singleEdgeFaceTurn (singleEdgeMidTurn .F) := rfl

/-- The single-edge flip commutator `[F E F^2 E^2 F, U]` on `SingleEdgeSticker`. -/
def moeSingleEdge : Equiv.Perm SingleEdgeSticker :=
  moeWord singleEdgeFaceTurn (singleEdgeMidTurn .D)

theorem moeSingleEdge_def :
    moeSingleEdge = moeWord singleEdgeFaceTurn (singleEdgeMidTurn .D) := rfl

/-- Lifts a permutation `τ` on `SingleEdgePos` to `SingleEdgeSticker` fixing `.2`. -/
def liftSingleEdgePos (τ : Equiv.Perm SingleEdgePos) : Equiv.Perm SingleEdgeSticker where
  toFun s := (τ s.1, s.2)
  invFun s := (τ⁻¹ s.1, s.2)
  left_inv s := by simp
  right_inv s := by simp

theorem liftSingleEdgePos_def (τ : Equiv.Perm SingleEdgePos) (s : SingleEdgeSticker) :
    liftSingleEdgePos τ s = (τ s.1, s.2) := rfl

/-- Pure single-edge orientation flip adding `z e` in `ZMod 2` at edge `e`. -/
def flipSingleEdgePerm (z : SingleEdgePos → ZMod 2) : Equiv.Perm SingleEdgeSticker where
  toFun s := (s.1, s.2 + z s.1)
  invFun s := (s.1, s.2 - z s.1)
  left_inv s := by simp
  right_inv s := by simp

theorem flipSingleEdgePerm_def (z : SingleEdgePos → ZMod 2) (s : SingleEdgeSticker) :
    flipSingleEdgePerm z s = (s.1, s.2 + z s.1) := rfl

private lemma flipSingleEdgePerm_zero : flipSingleEdgePerm 0 = 1 := by
  apply Equiv.Perm.ext
  intro s
  simp [flipSingleEdgePerm_def]

private lemma flipSingleEdgePerm_add (y z : SingleEdgePos → ZMod 2) :
    flipSingleEdgePerm (y + z) = flipSingleEdgePerm y * flipSingleEdgePerm z := by
  apply Equiv.Perm.ext
  intro s
  simp [flipSingleEdgePerm_def]
  ring

theorem mesWord_corner : mesWord cornerFaceTurn 1 = 1 := mesWord_one _
theorem mesWord_coupledEdge : mesWord coupledEdgeOuterTurn 1 = 1 := mesWord_one _
theorem mesWord_centerCorner : mesWord centerCornerOuterTurn 1 = 1 := mesWord_one _
theorem mesWord_centerEdge_one : mesWord centerEdgeOuterTurn 1 = 1 := mesWord_one _

theorem mesWord_centerEdge_mid : mesWord centerEdgeOuterTurn (centerEdgeMidTurn .F) = 1 := by
  apply Equiv.Perm.ext
  intro s
  simp only [mesWord_def, seqComm_apply, seqConj_apply, Equiv.Perm.one_apply]
  rcases s with ⟨g, q⟩
  cases g
  all_goals fin_cases q
  all_goals rfl

theorem mesSingleEdge_fst (s : SingleEdgeSticker) :
    (mesSingleEdge s).1 =
      (Equiv.swap (Axis.x, true, true) (Axis.y, true, true) *
        Equiv.swap (Axis.y, true, true) (Axis.z, false, true)) s.1 := by
  simp only [mesSingleEdge, mesWord_def, seqComm_apply, seqConj_apply]
  revert s
  decide

theorem moeWord_corner : moeWord cornerFaceTurn 1 = 1 :=
  moeWord_one_of_pow_four _ (cornerFaceTurn_pow_four .F)

theorem moeWord_coupledEdge : moeWord coupledEdgeOuterTurn 1 = 1 := by
  refine moeWord_one_of_pow_four _ ?_
  rw [coupledEdgeOuterTurn_eq_lift, ← map_pow, coupledEdgeOuterPosTurn_pow_four .F, map_one]

theorem moeWord_centerCorner : moeWord centerCornerOuterTurn 1 = 1 :=
  moeWord_one_of_pow_four _ (centerCornerOuterTurn_pow_four .F)

theorem moeWord_centerEdge_one : moeWord centerEdgeOuterTurn 1 = 1 :=
  moeWord_one_of_pow_four _ (centerEdgeOuterTurn_pow_four .F)

theorem moeWord_centerEdge_mid : moeWord centerEdgeOuterTurn (centerEdgeMidTurn .D) = 1 := by
  rw [moeWord_def, seqComm_eq_one_iff]
  intro s
  simp only [seqPerm_apply, perm_sq_apply, List.foldl_cons, List.foldl_nil]
  rcases s with ⟨g, q⟩
  cases g
  all_goals fin_cases q
  all_goals rfl

theorem moeSingleEdge_fst (s : SingleEdgeSticker) : (moeSingleEdge s).1 = s.1 := by
  simp only [moeSingleEdge, moeWord_def, seqComm_apply, seqPerm_inv, seqPerm_apply, perm_sq_apply,
    perm_inv_sq_apply, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
  cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals rfl

private def moeVec : SingleEdgePos → ZMod 2
  | (.x, true, true) => 1
  | (.z, true, true) => 1
  | _ => 0

theorem moeSingleEdge_snd (s : SingleEdgeSticker) :
    (moeSingleEdge s).2 = s.2 +
      (if s.1 = (.x, true, true) ∨ s.1 = (.z, true, true) then 1 else 0) := by
  simp only [moeSingleEdge, moeWord_def, seqComm_apply, seqPerm_inv, seqPerm_apply, perm_sq_apply,
    perm_inv_sq_apply, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
  cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals rfl

private lemma singleEdgeFaceTurn_snd_add (f : Face) (e : SingleEdgePos) (o : ZMod 2) :
    (singleEdgeFaceTurn f (e, o)).2 = (singleEdgeFaceTurn f (e, 0)).2 + o := by
  rcases e with ⟨a, b₁, b₂⟩
  cases f
  all_goals cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals rfl

/-- Every zero-sum single-edge flip `z : SingleEdgePos → ZMod 2` lies in the face-turn conjugation
closure of `{moeSingleEdge}`. -/
theorem flipSingleEdgePerm_mem_conjClosure {z : SingleEdgePos → ZMod 2} (hz : ∑ e, z e = 0) :
    flipSingleEdgePerm z ∈
      conjClosure (Subgroup.closure {singleEdgeFaceTurn f | f : Face}) {moeSingleEdge} := by
  let G : Subgroup (Equiv.Perm SingleEdgeSticker) :=
    Subgroup.closure {singleEdgeFaceTurn f | f : Face}
  let G₀ : Subgroup (Equiv.Perm SingleEdgeSticker) := conjClosure G {moeSingleEdge}
  have hmoe_eq : moeSingleEdge = flipSingleEdgePerm moeVec := by
    apply Equiv.Perm.ext
    intro s
    refine Prod.ext (moeSingleEdge_fst s) ?_
    rw [moeSingleEdge_snd s, flipSingleEdgePerm_def]
    rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
    cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl
  have hface_conj : ∀ (f : Face) {u}, u ∈ G₀ →
      (singleEdgeFaceTurn f)⁻¹ * u * singleEdgeFaceTurn f ∈ G₀ := by
    intro f u hu
    have hf : (singleEdgeFaceTurn f)⁻¹ ∈ G := G.inv_mem (Subgroup.subset_closure ⟨f, rfl⟩)
    simpa using conj_mem_conjClosure hf hu
  have hmoe : flipSingleEdgePerm moeVec ∈ G₀ := by
    rw [← hmoe_eq]
    exact mem_conjClosure_of_mem rfl
  have hconj : ∀ (f : Face) (v : SingleEdgePos → ZMod 2),
      seqConj (singleEdgeFaceTurn f) (flipSingleEdgePerm v) =
        flipSingleEdgePerm (fun e ↦ v (singleEdgeFacePosTurn f e)) := by
    intro f v
    apply Equiv.Perm.ext
    rintro ⟨e, o⟩
    rw [seqConj_apply, flipSingleEdgePerm_def]
    have hf : singleEdgeFaceTurn f (e, o) =
        (singleEdgeFacePosTurn f e, (singleEdgeFaceTurn f (e, 0)).2 + o) :=
      Prod.ext (singleEdgeFaceTurn_fst f (e, o)) (singleEdgeFaceTurn_snd_add f e o)
    rw [hf, flipSingleEdgePerm_def]
    apply (singleEdgeFaceTurn f).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    exact Prod.ext (singleEdgeFaceTurn_fst f (e, o + v (singleEdgeFacePosTurn f e))).symm
      (by rw [singleEdgeFaceTurn_snd_add f e (o + v (singleEdgeFacePosTurn f e))]; ring)
  let ws : List (SingleEdgePos × List Face) :=
    [ ((.y, true, true), [.R]), ((.z, true, false), [.R, .R]), ((.x, true, true), []),
      ((.y, true, false), [.F]), ((.x, true, false), [.U]), ((.x, false, true), [.F, .F]),
      ((.z, false, true), [.L, .F]), ((.y, false, true), [.B, .U]),
      ((.z, false, false), [.D, .F, .F]), ((.y, false, false), [.L, .L, .F]),
      ((.x, false, false), [.B, .B, .U]) ]
  refine peel_face_list_mem singleEdgeFacePosTurn singleEdgeFaceTurn hface_conj
    flipSingleEdgePerm_zero flipSingleEdgePerm_add hconj moeVec hmoe (by decide)
    (.z, true, true) ws ?_ ?_ (fun e he ↦ by revert e he; decide) z hz
  · decide
  · decide

/-- Every even single-edge permutation lifted cleanly to `SingleEdgeSticker` lies in the face-turn
conjugation closure of `{mesSingleEdge, moeSingleEdge}`. -/
theorem liftSingleEdgePos_mem_conjClosure_of_alternatingGroup {τ : Equiv.Perm SingleEdgePos}
    (hτ : τ ∈ alternatingGroup SingleEdgePos) :
    liftSingleEdgePos τ ∈
      conjClosure (Subgroup.closure {singleEdgeFaceTurn f | f : Face})
        {mesSingleEdge, moeSingleEdge} := by
  let G : Subgroup (Equiv.Perm SingleEdgeSticker) :=
    Subgroup.closure {singleEdgeFaceTurn f | f : Face}
  let G₀ : Subgroup (Equiv.Perm SingleEdgeSticker) :=
    conjClosure G {mesSingleEdge, moeSingleEdge}
  have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  let Z : Subgroup (Equiv.Perm SingleEdgeSticker) :=
    { carrier := {u | ∃ (ρ : Equiv.Perm SingleEdgePos) (z : SingleEdgePos → ZMod 2),
        (∑ e, z e = 0) ∧ u = liftSingleEdgePos ρ * flipSingleEdgePerm z}
      one_mem' := ⟨1, 0, by simp, by
        apply Equiv.Perm.ext
        intro s
        simp [liftSingleEdgePos_def, flipSingleEdgePerm_def]⟩
      mul_mem' := by
        rintro _ _ ⟨ρ₁, z₁, hz₁, rfl⟩ ⟨ρ₂, z₂, hz₂', rfl⟩
        refine ⟨ρ₁ * ρ₂, fun e ↦ z₂ e + z₁ (ρ₂ e), ?_, ?_⟩
        · simp only [Finset.sum_add_distrib, hz₂', zero_add]
          exact (Equiv.sum_comp ρ₂ z₁).trans hz₁
        · apply Equiv.Perm.ext
          intro s
          simp [liftSingleEdgePos_def, flipSingleEdgePerm_def, add_assoc]
      inv_mem' := by
        rintro _ ⟨ρ, z, hz, rfl⟩
        refine ⟨ρ⁻¹, fun e ↦ -z (ρ⁻¹ e), ?_, ?_⟩
        · simp only [Finset.sum_neg_distrib]
          rw [Equiv.sum_comp ρ⁻¹ z, hz, neg_zero]
        · refine (eq_inv_of_mul_eq_one_left (Equiv.Perm.ext fun s ↦ ?_)).symm
          simp [liftSingleEdgePos_def, flipSingleEdgePerm_def, hneg, add_assoc, hz2] }
  have hface_Z : ∀ f : Face, singleEdgeFaceTurn f ∈ Z := fun f ↦ by
    refine ⟨singleEdgeFacePosTurn f, fun e ↦ (singleEdgeFaceTurn f (e, 0)).2, ?_, ?_⟩
    · cases f
      all_goals decide
    · apply Equiv.Perm.ext
      rintro ⟨e, o⟩
      refine Prod.ext (singleEdgeFaceTurn_fst f (e, o)) ?_
      change (singleEdgeFaceTurn f (e, o)).2 = o + (singleEdgeFaceTurn f (e, 0)).2
      rw [singleEdgeFaceTurn_snd_add f e o, add_comm]
  have hGZ : G ≤ Z := by
    rw [Subgroup.closure_le]
    rintro _ ⟨f, rfl⟩
    exact hface_Z f
  have hmes_snd : ∀ e o, (mesSingleEdge (e, o)).2 = (mesSingleEdge (e, 0)).2 + o := fun e o ↦ by
    simp only [mesSingleEdge, mesWord_def, seqComm_apply, seqConj_apply]
    rcases e with ⟨a, b₁, b₂⟩
    cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals fin_cases o
    all_goals rfl
  have hmes_eq : mesSingleEdge =
      liftSingleEdgePos (Equiv.swap (Axis.x, true, true) (Axis.y, true, true) *
          Equiv.swap (Axis.y, true, true) (Axis.z, false, true)) *
        flipSingleEdgePerm (fun e ↦ (mesSingleEdge (e, 0)).2) := by
    apply Equiv.Perm.ext
    rintro ⟨e, o⟩
    refine Prod.ext (mesSingleEdge_fst (e, o)) ?_
    change (mesSingleEdge (e, o)).2 = o + (mesSingleEdge (e, 0)).2
    rw [hmes_snd e o, add_comm]
  have hmoe_Z : moeSingleEdge ∈ Z := by
    refine ⟨1, moeVec, by decide, ?_⟩
    apply Equiv.Perm.ext
    intro s
    refine Prod.ext (moeSingleEdge_fst s) ?_
    rw [moeSingleEdge_snd s]
    simp only [Equiv.Perm.mul_apply, liftSingleEdgePos_def, Equiv.Perm.one_apply,
      flipSingleEdgePerm_def]
    rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
    cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl
  have hG₀Z : G₀ ≤ Z := by
    refine conjClosure_le hGZ ?_
    rintro b (rfl | rfl)
    · exact ⟨_, fun e ↦ (mesSingleEdge (e, 0)).2, by decide, hmes_eq⟩
    · exact hmoe_Z
  let H : Subgroup (Equiv.Perm SingleEdgePos) :=
    { carrier := {ρ | ∃ z : SingleEdgePos → ZMod 2,
        (∑ e, z e = 0) ∧ liftSingleEdgePos ρ * flipSingleEdgePerm z ∈ G₀}
      one_mem' := ⟨0, by simp, by
        have h1 : liftSingleEdgePos 1 * flipSingleEdgePerm 0 = 1 := by
          apply Equiv.Perm.ext
          intro s
          simp [liftSingleEdgePos_def, flipSingleEdgePerm_def]
        rw [h1]
        exact G₀.one_mem⟩
      mul_mem' := by
        rintro ρ₁ ρ₂ ⟨z₁, hz₁, hmem₁⟩ ⟨z₂, hz₂', hmem₂⟩
        refine ⟨fun e ↦ z₂ e + z₁ (ρ₂ e), ?_, ?_⟩
        · simp only [Finset.sum_add_distrib, hz₂', zero_add]
          exact (Equiv.sum_comp ρ₂ z₁).trans hz₁
        · have heq : liftSingleEdgePos (ρ₁ * ρ₂) *
              flipSingleEdgePerm (fun e ↦ z₂ e + z₁ (ρ₂ e)) =
              (liftSingleEdgePos ρ₁ * flipSingleEdgePerm z₁) *
                (liftSingleEdgePos ρ₂ * flipSingleEdgePerm z₂) := by
            apply Equiv.Perm.ext
            intro s
            simp [liftSingleEdgePos_def, flipSingleEdgePerm_def, add_assoc]
          rw [heq]
          exact G₀.mul_mem hmem₁ hmem₂
      inv_mem' := by
        rintro ρ ⟨z, hz, hmem⟩
        refine ⟨fun e ↦ -z (ρ⁻¹ e), ?_, ?_⟩
        · simp only [Finset.sum_neg_distrib]
          rw [Equiv.sum_comp ρ⁻¹ z, hz, neg_zero]
        · have heq : liftSingleEdgePos ρ⁻¹ * flipSingleEdgePerm (fun e ↦ -z (ρ⁻¹ e)) =
              (liftSingleEdgePos ρ * flipSingleEdgePerm z)⁻¹ := by
            refine eq_inv_of_mul_eq_one_left (Equiv.Perm.ext fun s ↦ ?_)
            simp [liftSingleEdgePos_def, flipSingleEdgePerm_def, hneg, add_assoc, hz2]
          rw [heq]
          exact G₀.inv_mem hmem }
  have hmes_H : Equiv.swap (Axis.x, true, true) (Axis.y, true, true) *
      Equiv.swap (Axis.y, true, true) (Axis.z, false, true) ∈ H := by
    refine ⟨fun e ↦ (mesSingleEdge (e, 0)).2, by decide, ?_⟩
    rw [← hmes_eq]
    exact mem_conjClosure_of_mem (Or.inl rfl)
  have hfst_hom : ∀ (g : Equiv.Perm SingleEdgeSticker) (π : Equiv.Perm SingleEdgePos),
      (∀ s, (g s).1 = π s.1) → ∀ s, (g⁻¹ s).1 = π⁻¹ s.1 := by
    intro g π hg s
    apply π.injective
    have h1 : π (π⁻¹ s.1) = s.1 := Equiv.apply_symm_apply π s.1
    have h2 : g (g⁻¹ s) = s := Equiv.apply_symm_apply g s
    rw [h1, ← hg (g⁻¹ s), h2]
  have hconj_step : ∀ (T : Equiv.Perm SingleEdgeSticker) (π : Equiv.Perm SingleEdgePos),
      T ∈ G → (∀ s, (T s).1 = π s.1) → ∀ ρ ∈ H, π * ρ * π⁻¹ ∈ H := by
    intro T π hTG hTπ ρ hρ
    rcases hρ with ⟨z, _, hu⟩
    let u := liftSingleEdgePos ρ * flipSingleEdgePerm z
    have hu' : T * u * T⁻¹ ∈ G₀ := conj_mem_conjClosure hTG hu
    obtain ⟨ρ', z', hz', heq⟩ := hG₀Z hu'
    have hρ' : ρ' = π * ρ * π⁻¹ := by
      apply Equiv.Perm.ext
      intro e
      have h1 := congrArg Prod.fst (Equiv.Perm.congr_fun heq (e, 0))
      have hTinv : (T.symm (e, 0)).1 = π.symm e := hfst_hom T π hTπ (e, 0)
      simpa [u, Equiv.Perm.mul_apply, liftSingleEdgePos_def, flipSingleEdgePerm_def,
        hTπ, hTinv] using h1.symm
    refine ⟨z', hz', ?_⟩
    rw [← hρ', ← heq]
    exact hu'
  have hface_conj : ∀ f : Face, ∀ ρ ∈ H,
      singleEdgeFacePosTurn f * ρ * (singleEdgeFacePosTurn f)⁻¹ ∈ H ∧
        (singleEdgeFacePosTurn f)⁻¹ * ρ * singleEdgeFacePosTurn f ∈ H := by
    intro f ρ hρ
    have hfG : singleEdgeFaceTurn f ∈ G := Subgroup.subset_closure ⟨f, rfl⟩
    refine ⟨hconj_step _ _ hfG (singleEdgeFaceTurn_fst f) ρ hρ, ?_⟩
    have hinv := hconj_step (singleEdgeFaceTurn f)⁻¹ (singleEdgeFacePosTurn f)⁻¹
      (G.inv_mem hfG) (hfst_hom _ _ (singleEdgeFaceTurn_fst f)) ρ hρ
    simpa only [inv_inv] using hinv
  let ws : List (List (Face × Bool)) :=
    [ [(.F, true)], [(.R, true)], [(.L, true)], [(.U, true)], [(.F, true), (.F, true)],
      [(.R, true), (.R, true)], [(.B, true), (.L, true)], [(.L, true), (.L, true)],
      [(.B, true), (.R, true), (.R, true)], [(.F, false)], [(.R, false)], [(.L, false)],
      [(.U, false)], [(.F, false), (.F, false)], [(.R, false), (.R, false)],
      [(.L, false), (.B, false)], [(.L, false), (.L, false)],
      [(.R, false), (.R, false), (.B, false)] ]
  have hτH : τ ∈ H := alternatingGroup_le_of_word_list singleEdgeFacePosTurn hface_conj
    (Axis.x, true, true) (Axis.y, true, true) (Axis.z, false, true)
    (by decide) (by decide) (by decide) hmes_H ws (fun e ↦ by revert e; decide) hτ
  obtain ⟨z, hz, hmem⟩ := hτH
  have hsum_neg : ∑ e : SingleEdgePos, (-z) e = 0 := by
    change ∑ e : SingleEdgePos, -(z e) = 0
    rw [Finset.sum_neg_distrib, hz, neg_zero]
  have hneg_mem : flipSingleEdgePerm (-z) ∈ G₀ := by
    have hsub : conjClosure G {moeSingleEdge} ≤ G₀ :=
      Subgroup.closure_mono (fun _ ⟨g, hg, b, hb, h⟩ ↦ ⟨g, hg, b, Or.inr hb, h⟩)
    exact hsub (flipSingleEdgePerm_mem_conjClosure hsum_neg)
  have heq : liftSingleEdgePos τ =
      (liftSingleEdgePos τ * flipSingleEdgePerm z) * flipSingleEdgePerm (-z) := by
    apply Equiv.Perm.ext
    intro s
    simp [liftSingleEdgePos_def, flipSingleEdgePerm_def, hneg, add_assoc, hz2]
  rw [heq]
  exact G₀.mul_mem hmem hneg_mem

/-! ### Coupled Edges: Three-Cycle and Even-Cube Odd Parity Generators -/

/-- The coupled-edge 3-cycle `[[F⁻¹, U], D_i]` on `CoupledEdgeSticker`. -/
def mecCoupled : Equiv.Perm CoupledEdgeSticker :=
  mecWord coupledEdgeOuterTurn (coupledEdgeSliceTurn .D)

theorem mecCoupled_def :
    mecCoupled = mecWord coupledEdgeOuterTurn (coupledEdgeSliceTurn .D) := rfl

/-- The even-cube odd coupled-edge parity word on `CoupledEdgeSticker`. -/
def oddCoupledCoupled : Equiv.Perm CoupledEdgeSticker :=
  oddCoupledWord coupledEdgeOuterTurn coupledEdgeSliceTurn

theorem oddCoupledCoupled_def :
    oddCoupledCoupled = oddCoupledWord coupledEdgeOuterTurn coupledEdgeSliceTurn := rfl

theorem mecWord_corner : mecWord cornerFaceTurn 1 = 1 := mecWord_one _
theorem mecWord_singleEdge : mecWord singleEdgeFaceTurn 1 = 1 := mecWord_one _
theorem mecWord_coupledEdge_other : mecWord coupledEdgeOuterTurn 1 = 1 := mecWord_one _
theorem mecWord_centerCorner_other : mecWord centerCornerOuterTurn 1 = 1 := mecWord_one _
theorem mecWord_centerEdge_other : mecWord centerEdgeOuterTurn 1 = 1 := mecWord_one _

private lemma mecWord_center_eq_one (outer : Face → Equiv.Perm (Face × Fin 4))
    (d : Equiv.Perm (Face × Fin 4))
    (h : ∀ p : Face × Fin 4,
      d ((outer .U)⁻¹ (outer .F (outer .U ((outer .F)⁻¹ p)))) =
        (outer .U)⁻¹ (outer .F (outer .U ((outer .F)⁻¹ (d p))))) :
    mecWord outer d = 1 := by
  rw [mecWord_def, seqComm_eq_one_iff]
  intro p
  simpa only [seqComm_apply, inv_inv] using h p

theorem mecWord_centerCorner_slice :
    mecWord centerCornerOuterTurn (centerCornerSliceTurn .D) = 1 :=
  mecWord_center_eq_one _ _ (by decide)

theorem mecWord_centerEdge_first : mecWord centerEdgeOuterTurn (centerEdgeFirstTurn .D) = 1 :=
  mecWord_center_eq_one _ _ (by decide)

theorem mecWord_centerEdge_second :
    mecWord centerEdgeOuterTurn (centerEdgeSecondTurn .D) = 1 :=
  mecWord_center_eq_one _ _ (by decide)

theorem mecWord_centerEdge_mid : mecWord centerEdgeOuterTurn (centerEdgeMidTurn .D) = 1 :=
  mecWord_center_eq_one _ _ (by decide)

private lemma mecCoupled_eq_lift :
    mecCoupled = liftCoupledEdgePosHom
      (mecWord coupledEdgeOuterPosTurn (coupledEdgeSlicePosTurn .D)) := by
  simp only [mecCoupled, mecWord_def, map_seqComm, map_inv, coupledEdgeOuterTurn_eq_lift,
    coupledEdgeSliceTurn_eq_lift]

theorem mecCoupled_snd (s : CoupledEdgeSticker) : (mecCoupled s).2 = s.2 := by
  rw [mecCoupled_eq_lift, liftCoupledEdgePosHom_apply]

theorem mecCoupled_fst (s : CoupledEdgeSticker) :
    (mecCoupled s).1 =
      (Equiv.swap (Axis.y, false, true, true) (Axis.y, false, true, false) *
        Equiv.swap (Axis.y, false, true, false) (Axis.z, false, true, true)) s.1 := by
  have hpos : mecWord coupledEdgeOuterPosTurn (coupledEdgeSlicePosTurn .D) =
      Equiv.swap (Axis.y, false, true, true) (Axis.y, false, true, false) *
        Equiv.swap (Axis.y, false, true, false) (Axis.z, false, true, true) := by
    apply Equiv.Perm.ext
    intro e
    simp only [mecWord_def, seqComm_apply, seqComm_inv_apply, inv_inv]
    rcases e with ⟨a, b₀, b₁, b₂⟩
    cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl
  rw [mecCoupled_eq_lift, hpos, liftCoupledEdgePosHom_apply]

/-- Every even coupled-edge permutation lifted to `CoupledEdgeSticker` lies in the outer-turn
conjugation closure of `{mecCoupled}`. -/
theorem liftCoupledEdgePos_mem_conjClosure_of_alternatingGroup {τ : Equiv.Perm CoupledEdgePos}
    (hτ : τ ∈ alternatingGroup CoupledEdgePos) :
    liftCoupledEdgePos τ ∈
      conjClosure (Subgroup.closure {coupledEdgeOuterTurn f | f : Face}) {mecCoupled} := by
  let G : Subgroup (Equiv.Perm CoupledEdgeSticker) :=
    Subgroup.closure {coupledEdgeOuterTurn f | f : Face}
  let G₀ : Subgroup (Equiv.Perm CoupledEdgeSticker) := conjClosure G {mecCoupled}
  let H : Subgroup (Equiv.Perm CoupledEdgePos) := G₀.comap liftCoupledEdgePosHom
  have hbase : Equiv.swap (Axis.y, false, true, true) (Axis.y, false, true, false) *
      Equiv.swap (Axis.y, false, true, false) (Axis.z, false, true, true) ∈ H := by
    change liftCoupledEdgePosHom _ ∈ G₀
    have heq : liftCoupledEdgePosHom
        (Equiv.swap (Axis.y, false, true, true) (Axis.y, false, true, false) *
          Equiv.swap (Axis.y, false, true, false) (Axis.z, false, true, true)) = mecCoupled := by
      apply Equiv.Perm.ext
      intro s
      exact Prod.ext (mecCoupled_fst s).symm (mecCoupled_snd s).symm
    rw [heq]
    exact mem_conjClosure_of_mem rfl
  have houter : ∀ f : Face, ∀ x ∈ H,
      coupledEdgeOuterPosTurn f * x * (coupledEdgeOuterPosTurn f)⁻¹ ∈ H ∧
        (coupledEdgeOuterPosTurn f)⁻¹ * x * coupledEdgeOuterPosTurn f ∈ H := by
    intro f x hx
    have hfG : coupledEdgeOuterTurn f ∈ G := Subgroup.subset_closure ⟨f, rfl⟩
    refine ⟨?_, ?_⟩
    · change liftCoupledEdgePosHom
        (coupledEdgeOuterPosTurn f * x * (coupledEdgeOuterPosTurn f)⁻¹) ∈ G₀
      simp only [map_mul, map_inv, ← coupledEdgeOuterTurn_eq_lift]
      exact conj_mem_conjClosure hfG hx
    · change liftCoupledEdgePosHom
        ((coupledEdgeOuterPosTurn f)⁻¹ * x * coupledEdgeOuterPosTurn f) ∈ G₀
      have hinv := conj_mem_conjClosure (G.inv_mem hfG) hx
      simpa only [map_mul, map_inv, ← coupledEdgeOuterTurn_eq_lift, inv_inv] using hinv
  let ws : List (List (Face × Bool)) :=
    [ [(.L, true)], [(.L, false)], [(.U, true)], [(.F, false)], [(.U, false)],
      [(.F, true), (.D, false)], [(.F, true)], [(.F, true), (.R, true)], [(.R, true)],
      [(.F, true), (.R, false)], [(.R, false)], [(.F, true), (.F, true)],
      [(.F, true), (.U, true)], [(.F, true), (.D, true)], [(.F, false), (.D, false)],
      [(.R, true), (.B, true)], [(.R, true), (.B, false)], [(.R, true), (.R, true)],
      [(.L, true), (.L, true)], [(.L, true), (.D, false)], [(.U, false), (.B, true)] ]
  exact alternatingGroup_le_of_word_list coupledEdgeOuterPosTurn houter
    (Axis.y, false, true, true) (Axis.y, false, true, false) (Axis.z, false, true, true)
    (by decide) (by decide) (by decide) hbase ws (fun e ↦ by revert e; decide) hτ

theorem oddCoupledWord_corner : oddCoupledWord cornerFaceTurn (fun _ ↦ 1) = 1 :=
  oddCoupledWord_slice_one cornerFaceTurn cornerFaceTurn_pow_four

theorem oddCoupledWord_singleEdge : oddCoupledWord singleEdgeFaceTurn (fun _ ↦ 1) = 1 := by
  refine oddCoupledWord_slice_one singleEdgeFaceTurn fun f ↦ ?_
  apply Equiv.Perm.ext
  intro s
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Equiv.Perm.mul_apply, perm_sq_apply, perm_sq_apply,
    Equiv.Perm.one_apply]
  rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
  cases f
  all_goals cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals rfl

theorem oddCoupledWord_coupledEdge_other : oddCoupledWord coupledEdgeOuterTurn (fun _ ↦ 1) = 1 := by
  refine oddCoupledWord_slice_one coupledEdgeOuterTurn fun f ↦ ?_
  rw [coupledEdgeOuterTurn_eq_lift, ← map_pow, coupledEdgeOuterPosTurn_pow_four f, map_one]

theorem oddCoupledWord_centerCorner_other :
    oddCoupledWord centerCornerOuterTurn (fun _ ↦ 1) = 1 :=
  oddCoupledWord_slice_one centerCornerOuterTurn centerCornerOuterTurn_pow_four

theorem oddCoupledWord_centerEdge_other : oddCoupledWord centerEdgeOuterTurn (fun _ ↦ 1) = 1 :=
  oddCoupledWord_slice_one centerEdgeOuterTurn centerEdgeOuterTurn_pow_four

private lemma oddCoupledCoupled_eq_lift :
    oddCoupledCoupled = liftCoupledEdgePosHom
      (oddCoupledWord coupledEdgeOuterPosTurn coupledEdgeSlicePosTurn) := by
  simp only [oddCoupledCoupled, oddCoupledWord_def, map_seqConj, map_seqPerm, List.map_cons,
    List.map_nil, map_pow, map_inv, coupledEdgeOuterTurn_eq_lift, coupledEdgeSliceTurn_eq_lift]

theorem oddCoupledCoupled_snd (s : CoupledEdgeSticker) : (oddCoupledCoupled s).2 = s.2 := by
  rw [oddCoupledCoupled_eq_lift, liftCoupledEdgePosHom_apply]

theorem oddCoupledCoupled_fst (s : CoupledEdgeSticker) :
    (oddCoupledCoupled s).1 =
      oddCoupledWord coupledEdgeOuterPosTurn coupledEdgeSlicePosTurn s.1 := by
  rw [oddCoupledCoupled_eq_lift, liftCoupledEdgePosHom_apply]

private def enumCoupledEdgePos : List CoupledEdgePos :=
  ([Axis.x, .y, .z]).flatMap fun a ↦ ([true, false]).flatMap fun b₀ ↦
    ([true, false]).flatMap fun b₁ ↦ ([true, false]).map fun b₂ ↦ (a, b₀, b₁, b₂)

private lemma mem_enumCoupledEdgePos (e : CoupledEdgePos) : e ∈ enumCoupledEdgePos := by
  rcases e with ⟨a, b₀, b₁, b₂⟩
  cases a
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals decide

private def enumCenterPos : List (Face × Fin 4) :=
  ([Face.F, .B, .R, .L, .U, .D]).flatMap fun f ↦
    ([0, 1, 2, 3] : List (Fin 4)).map fun q ↦ (f, q)

private lemma mem_enumCenterPos (p : Face × Fin 4) : p ∈ enumCenterPos := by
  rcases p with ⟨f, q⟩
  cases f
  all_goals fin_cases q
  all_goals decide

theorem oddCoupledPos_sign :
    Equiv.Perm.sign (oddCoupledWord coupledEdgeOuterPosTurn coupledEdgeSlicePosTurn) = -1 := by
  rw [oddCoupledWord_sign,
    sign_eq_neg_one_pow_swapPairs enumCoupledEdgePos mem_enumCoupledEdgePos]
  decide

theorem oddCoupledCenterCorner_sign :
    Equiv.Perm.sign (oddCoupledWord centerCornerOuterTurn centerCornerSliceTurn) = 1 := by
  rw [oddCoupledWord_sign, sign_eq_neg_one_pow_swapPairs enumCenterPos mem_enumCenterPos]
  decide

theorem oddCoupledCenterEdge_first_sign :
    Equiv.Perm.sign (oddCoupledWord centerEdgeOuterTurn centerEdgeFirstTurn) = -1 := by
  rw [oddCoupledWord_sign, sign_eq_neg_one_pow_swapPairs enumCenterPos mem_enumCenterPos]
  decide

theorem oddCoupledCenterEdge_second_sign :
    Equiv.Perm.sign (oddCoupledWord centerEdgeOuterTurn centerEdgeSecondTurn) = -1 := by
  rw [oddCoupledWord_sign, sign_eq_neg_one_pow_swapPairs enumCenterPos mem_enumCenterPos]
  decide

/-! ### Center Corners and Center Edges: Three-Cycle Generation -/

/-- The center-corner 3-cycle `[[R_i⁻¹, D_i], F⁻¹]` on `CenterCornerPos`. -/
def mzcCenterCorner : Equiv.Perm CenterCornerPos :=
  centerThreeCycleWord (centerCornerSliceTurn .R) (centerCornerSliceTurn .D)
    (centerCornerOuterTurn .F)

theorem mzcCenterCorner_def :
    mzcCenterCorner = centerThreeCycleWord (centerCornerSliceTurn .R)
      (centerCornerSliceTurn .D) (centerCornerOuterTurn .F) := rfl

/-- The non-central center-edge 3-cycle `[[R_j⁻¹, D_i], F⁻¹]` on `CenterEdgePos`. -/
def mzNonMidCenterEdge : Equiv.Perm CenterEdgePos :=
  centerThreeCycleWord (centerEdgeSecondTurn .R) (centerEdgeFirstTurn .D)
    (centerEdgeOuterTurn .F)

theorem mzNonMidCenterEdge_def :
    mzNonMidCenterEdge = centerThreeCycleWord (centerEdgeSecondTurn .R)
      (centerEdgeFirstTurn .D) (centerEdgeOuterTurn .F) := rfl

/-- The central-slice center-edge 3-cycle `[[M⁻¹, D_i], F⁻¹]` on `CenterEdgePos`. -/
def mzMidCenterEdge : Equiv.Perm CenterEdgePos :=
  centerThreeCycleWord (centerEdgeMidTurn .L) (centerEdgeFirstTurn .D)
    (centerEdgeOuterTurn .F)

theorem mzMidCenterEdge_def :
    mzMidCenterEdge = centerThreeCycleWord (centerEdgeMidTurn .L)
      (centerEdgeFirstTurn .D) (centerEdgeOuterTurn .F) := rfl

theorem mzcWord_corner :
    centerThreeCycleWord (1 : Equiv.Perm CornerSticker) 1 (cornerFaceTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzcWord_singleEdge :
    centerThreeCycleWord (1 : Equiv.Perm SingleEdgeSticker) 1 (singleEdgeFaceTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzcWord_coupledEdge_slice :
    centerThreeCycleWord (coupledEdgeSliceTurn .R) (coupledEdgeSliceTurn .D)
      (coupledEdgeOuterTurn .F) = 1 := by
  have hpos : centerThreeCycleWord (coupledEdgeSlicePosTurn .R) (coupledEdgeSlicePosTurn .D)
      (coupledEdgeOuterPosTurn .F) = 1 := by
    apply Equiv.Perm.ext
    intro e
    simp only [centerThreeCycleWord_def, seqComm_apply, seqComm_inv_apply, inv_inv,
      Equiv.Perm.one_apply]
    rcases e with ⟨a, b₀, b₁, b₂⟩
    cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl
  have hw : centerThreeCycleWord (coupledEdgeSliceTurn .R) (coupledEdgeSliceTurn .D)
      (coupledEdgeOuterTurn .F) = liftCoupledEdgePosHom
      (centerThreeCycleWord (coupledEdgeSlicePosTurn .R) (coupledEdgeSlicePosTurn .D)
        (coupledEdgeOuterPosTurn .F)) := by
    simp only [centerThreeCycleWord_def, map_seqComm, map_inv, coupledEdgeOuterTurn_eq_lift,
      coupledEdgeSliceTurn_eq_lift]
  rw [hw, hpos, map_one]

theorem mzcWord_coupledEdge_other :
    centerThreeCycleWord (1 : Equiv.Perm CoupledEdgeSticker) 1 (coupledEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

private lemma centerThreeCycleWord_center_eq_one (r d f : Equiv.Perm (Face × Fin 4))
    (h : ∀ p : Face × Fin 4,
      f⁻¹ (d⁻¹ (r (d (r⁻¹ p)))) = d⁻¹ (r (d (r⁻¹ (f⁻¹ p))))) :
    centerThreeCycleWord r d f = 1 := by
  rw [centerThreeCycleWord_def, seqComm_eq_one_iff]
  intro p
  simpa only [seqComm_apply, inv_inv] using h p

theorem mzcWord_centerEdge_first :
    centerThreeCycleWord (centerEdgeFirstTurn .R) (centerEdgeFirstTurn .D)
      (centerEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_center_eq_one _ _ _ (by decide)

theorem mzcWord_centerEdge_second :
    centerThreeCycleWord (centerEdgeSecondTurn .R) (centerEdgeSecondTurn .D)
      (centerEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_center_eq_one _ _ _ (by decide)

theorem mzcWord_centerEdge_other :
    centerThreeCycleWord (1 : Equiv.Perm CenterEdgePos) 1 (centerEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzNonMidWord_corner :
    centerThreeCycleWord (1 : Equiv.Perm CornerSticker) 1 (cornerFaceTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzNonMidWord_singleEdge :
    centerThreeCycleWord (1 : Equiv.Perm SingleEdgeSticker) 1 (singleEdgeFaceTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzNonMidWord_coupledEdge_sliceI :
    centerThreeCycleWord 1 (coupledEdgeSliceTurn .D) (coupledEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzNonMidWord_coupledEdge_sliceJ :
    centerThreeCycleWord (coupledEdgeSliceTurn .R) 1 (coupledEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_mid _ _

theorem mzNonMidWord_coupledEdge_other :
    centerThreeCycleWord (1 : Equiv.Perm CoupledEdgeSticker) 1 (coupledEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzNonMidWord_centerCorner_sliceI :
    centerThreeCycleWord 1 (centerCornerSliceTurn .D) (centerCornerOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzNonMidWord_centerCorner_sliceJ :
    centerThreeCycleWord (centerCornerSliceTurn .R) 1 (centerCornerOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_mid _ _

theorem mzNonMidWord_centerCorner_other :
    centerThreeCycleWord (1 : Equiv.Perm CenterCornerPos) 1 (centerCornerOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzNonMidWord_centerEdge_swap :
    centerThreeCycleWord (centerEdgeFirstTurn .R) (centerEdgeSecondTurn .D)
      (centerEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_center_eq_one _ _ _ (by decide)

theorem mzNonMidWord_centerEdge_leftOne (d : Equiv.Perm CenterEdgePos) :
    centerThreeCycleWord 1 d (centerEdgeOuterTurn .F) = 1 := centerThreeCycleWord_one_left _ _

theorem mzNonMidWord_centerEdge_midOne (r : Equiv.Perm CenterEdgePos) :
    centerThreeCycleWord r 1 (centerEdgeOuterTurn .F) = 1 := centerThreeCycleWord_one_mid _ _

theorem mzMidWord_corner :
    centerThreeCycleWord (1 : Equiv.Perm CornerSticker) 1 (cornerFaceTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzMidWord_singleEdge :
    centerThreeCycleWord (singleEdgeMidTurn .L) 1 (singleEdgeFaceTurn .F) = 1 :=
  centerThreeCycleWord_one_mid _ _

theorem mzMidWord_coupledEdge_slice :
    centerThreeCycleWord 1 (coupledEdgeSliceTurn .D) (coupledEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzMidWord_coupledEdge_other :
    centerThreeCycleWord (1 : Equiv.Perm CoupledEdgeSticker) 1 (coupledEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzMidWord_centerCorner_slice :
    centerThreeCycleWord 1 (centerCornerSliceTurn .D) (centerCornerOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzMidWord_centerCorner_other :
    centerThreeCycleWord (1 : Equiv.Perm CenterCornerPos) 1 (centerCornerOuterTurn .F) = 1 :=
  centerThreeCycleWord_one_left _ _

theorem mzMidWord_centerEdge_swap :
    centerThreeCycleWord (centerEdgeMidTurn .L) (centerEdgeSecondTurn .D)
      (centerEdgeOuterTurn .F) = 1 :=
  centerThreeCycleWord_center_eq_one _ _ _ (by decide)

theorem mzMidWord_centerEdge_leftOne (d : Equiv.Perm CenterEdgePos) :
    centerThreeCycleWord 1 d (centerEdgeOuterTurn .F) = 1 := centerThreeCycleWord_one_left _ _

theorem mzMidWord_centerEdge_midOne (r : Equiv.Perm CenterEdgePos) :
    centerThreeCycleWord r 1 (centerEdgeOuterTurn .F) = 1 := centerThreeCycleWord_one_mid _ _

theorem mzcCenterCorner_eq :
    mzcCenterCorner =
      Equiv.swap (Face.F, (1 : Fin 4)) (Face.F, 2) *
        Equiv.swap (Face.F, (2 : Fin 4)) (Face.U, 1) := by
  apply Equiv.Perm.ext
  intro s
  simp only [mzcCenterCorner, centerThreeCycleWord_def, seqComm_apply, seqComm_inv_apply, inv_inv]
  rcases s with ⟨g, q⟩
  cases g
  all_goals fin_cases q
  all_goals rfl

theorem mzNonMidCenterEdge_eq :
    mzNonMidCenterEdge =
      Equiv.swap (Face.F, (1 : Fin 4)) (Face.F, 2) *
        Equiv.swap (Face.F, (2 : Fin 4)) (Face.U, 1) := by
  apply Equiv.Perm.ext
  intro s
  simp only [mzNonMidCenterEdge, centerThreeCycleWord_def, seqComm_apply, seqComm_inv_apply,
    inv_inv]
  rcases s with ⟨g, q⟩
  cases g
  all_goals fin_cases q
  all_goals rfl

theorem mzMidCenterEdge_eq :
    mzMidCenterEdge =
      Equiv.swap (Face.F, (1 : Fin 4)) (Face.F, 2) *
        Equiv.swap (Face.F, (2 : Fin 4)) (Face.D, 1) := by
  apply Equiv.Perm.ext
  intro s
  simp only [mzMidCenterEdge, centerThreeCycleWord_def, seqComm_apply, seqComm_inv_apply, inv_inv]
  rcases s with ⟨g, q⟩
  cases g
  all_goals fin_cases q
  all_goals rfl

/-- Generating set of outer and internal-slice center-corner turns. -/
abbrev centerCornerGenSet : Set (Equiv.Perm CenterCornerPos) :=
  {centerCornerOuterTurn f | f : Face} ∪ {centerCornerSliceTurn f | f : Face}

/-- The center-corner 3-cycle and its conjugates generate `alternatingGroup CenterCornerPos`. -/
theorem alternatingGroup_le_centerCorner_conjClosure :
    alternatingGroup CenterCornerPos ≤
      conjClosure (Subgroup.closure centerCornerGenSet) {mzcCenterCorner} := by
  let G : Subgroup (Equiv.Perm CenterCornerPos) := Subgroup.closure centerCornerGenSet
  let G₀ : Subgroup (Equiv.Perm CenterCornerPos) := conjClosure G {mzcCenterCorner}
  have hmzc : Equiv.swap (Face.F, (1 : Fin 4)) (Face.F, 2) *
      Equiv.swap (Face.F, (2 : Fin 4)) (Face.U, 1) ∈ G₀ := by
    rw [← mzcCenterCorner_eq]
    exact mem_conjClosure_of_mem rfl
  let eval : Bool × Face → Equiv.Perm CenterCornerPos
    | (false, f) => centerCornerOuterTurn f
    | (true, f) => centerCornerSliceTurn f
  have heval_G : ∀ i : Bool × Face, eval i ∈ G := fun i ↦ match i with
    | (false, f) => Subgroup.subset_closure (Or.inl ⟨f, rfl⟩)
    | (true, f) => Subgroup.subset_closure (Or.inr ⟨f, rfl⟩)
  have heval : ∀ i : Bool × Face, ∀ x ∈ G₀,
      eval i * x * (eval i)⁻¹ ∈ G₀ ∧ (eval i)⁻¹ * x * eval i ∈ G₀ := fun i x hx ↦
    ⟨conj_mem_conjClosure (heval_G i) hx,
      by simpa using conj_mem_conjClosure (G.inv_mem (heval_G i)) hx⟩
  let ws : List (List ((Bool × Face) × Bool)) :=
    [ [((false, .F), true)], [((false, .F), false)], [((false, .U), true)], [((false, .U), false)],
      [((true, .F), true)], [((true, .F), false)], [((true, .R), true)], [((true, .R), false)],
      [((true, .L), true)], [((true, .D), true)], [((false, .F), true), ((true, .L), true)],
      [((false, .F), true), ((true, .L), false)], [((false, .F), true), ((true, .U), true)],
      [((false, .F), true), ((true, .U), false)], [((false, .F), true), ((true, .D), false)],
      [((true, .D), false)], [((false, .F), false), ((true, .R), false)],
      [((false, .F), false), ((true, .U), false)], [((false, .U), true), ((true, .L), false)],
      [((false, .U), false), ((true, .R), true)], [((true, .D), true), ((true, .D), true)] ]
  exact alternatingGroup_le_of_word_list (H := G₀) eval heval
    (Face.F, (1 : Fin 4)) (Face.F, 2) (Face.U, 1) (by decide) (by decide) (by decide) hmzc ws
    (fun p ↦ by revert p; decide)

/-- Generating set of outer, first-slice, and non-central second-slice center-edge turns. -/
abbrev centerEdgeNonMidGenSet : Set (Equiv.Perm CenterEdgePos) :=
  {centerEdgeOuterTurn f | f : Face} ∪ {centerEdgeFirstTurn f | f : Face} ∪
    {centerEdgeSecondTurn f | f : Face}

/-- The non-central center-edge 3-cycle and its conjugates generate
`alternatingGroup CenterEdgePos`. -/
theorem alternatingGroup_le_centerEdge_nonMid_conjClosure :
    alternatingGroup CenterEdgePos ≤
      conjClosure (Subgroup.closure centerEdgeNonMidGenSet) {mzNonMidCenterEdge} := by
  let G : Subgroup (Equiv.Perm CenterEdgePos) := Subgroup.closure centerEdgeNonMidGenSet
  let G₀ : Subgroup (Equiv.Perm CenterEdgePos) := conjClosure G {mzNonMidCenterEdge}
  have hmz : Equiv.swap (Face.F, (1 : Fin 4)) (Face.F, 2) *
      Equiv.swap (Face.F, (2 : Fin 4)) (Face.U, 1) ∈ G₀ := by
    rw [← mzNonMidCenterEdge_eq]
    exact mem_conjClosure_of_mem rfl
  let eval : Fin 3 × Face → Equiv.Perm CenterEdgePos
    | (0, f) => centerEdgeOuterTurn f
    | (1, f) => centerEdgeFirstTurn f
    | (2, f) => centerEdgeSecondTurn f
  have heval_G : ∀ i : Fin 3 × Face, eval i ∈ G := fun ⟨k, f⟩ ↦ by
    fin_cases k
    · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨f, rfl⟩))
    · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨f, rfl⟩))
    · exact Subgroup.subset_closure (Or.inr ⟨f, rfl⟩)
  have heval : ∀ i : Fin 3 × Face, ∀ x ∈ G₀,
      eval i * x * (eval i)⁻¹ ∈ G₀ ∧ (eval i)⁻¹ * x * eval i ∈ G₀ := fun i x hx ↦
    ⟨conj_mem_conjClosure (heval_G i) hx,
      by simpa using conj_mem_conjClosure (G.inv_mem (heval_G i)) hx⟩
  let ws : List (List ((Fin 3 × Face) × Bool)) :=
    [ [((0, .F), true)], [((0, .F), false)], [((0, .U), true)], [((0, .U), false)],
      [((1, .F), true)], [((1, .F), false)], [((1, .L), true)], [((1, .D), true)],
      [((1, .D), false)], [((2, .R), true)], [((2, .R), false)], [((2, .D), false)],
      [((0, .F), true), ((1, .U), true)], [((0, .F), true), ((1, .U), false)],
      [((0, .F), true), ((2, .L), true)], [((0, .F), true), ((2, .L), false)],
      [((0, .F), false), ((1, .R), false)], [((0, .F), false), ((2, .U), false)],
      [((0, .U), true), ((1, .L), false)], [((0, .U), false), ((1, .R), true)],
      [((1, .D), true), ((1, .D), true)] ]
  exact alternatingGroup_le_of_word_list (H := G₀) eval heval
    (Face.F, (1 : Fin 4)) (Face.F, 2) (Face.U, 1) (by decide) (by decide) (by decide) hmz ws
    (fun p ↦ by revert p; decide)

/-- Generating set of outer, first-slice, and central-slice center-edge turns. -/
abbrev centerEdgeMidGenSet : Set (Equiv.Perm CenterEdgePos) :=
  {centerEdgeOuterTurn f | f : Face} ∪ {centerEdgeFirstTurn f | f : Face} ∪
    {centerEdgeMidTurn f | f : Face}

/-- The central-slice center-edge 3-cycle and its conjugates generate
`alternatingGroup CenterEdgePos`. -/
theorem alternatingGroup_le_centerEdge_mid_conjClosure :
    alternatingGroup CenterEdgePos ≤
      conjClosure (Subgroup.closure centerEdgeMidGenSet) {mzMidCenterEdge} := by
  let G : Subgroup (Equiv.Perm CenterEdgePos) := Subgroup.closure centerEdgeMidGenSet
  let G₀ : Subgroup (Equiv.Perm CenterEdgePos) := conjClosure G {mzMidCenterEdge}
  have hmz : Equiv.swap (Face.F, (1 : Fin 4)) (Face.F, 2) *
      Equiv.swap (Face.F, (2 : Fin 4)) (Face.D, 1) ∈ G₀ := by
    rw [← mzMidCenterEdge_eq]
    exact mem_conjClosure_of_mem rfl
  let eval : Fin 3 × Face → Equiv.Perm CenterEdgePos
    | (0, f) => centerEdgeOuterTurn f
    | (1, f) => centerEdgeFirstTurn f
    | (2, f) => centerEdgeMidTurn f
  have heval_G : ∀ i : Fin 3 × Face, eval i ∈ G := fun ⟨k, f⟩ ↦ by
    fin_cases k
    · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨f, rfl⟩))
    · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨f, rfl⟩))
    · exact Subgroup.subset_closure (Or.inr ⟨f, rfl⟩)
  have heval : ∀ i : Fin 3 × Face, ∀ x ∈ G₀,
      eval i * x * (eval i)⁻¹ ∈ G₀ ∧ (eval i)⁻¹ * x * eval i ∈ G₀ := fun i x hx ↦
    ⟨conj_mem_conjClosure (heval_G i) hx,
      by simpa using conj_mem_conjClosure (G.inv_mem (heval_G i)) hx⟩
  let ws : List (List ((Fin 3 × Face) × Bool)) :=
    [ [((0, .F), true)], [((0, .F), false)], [((0, .D), true)], [((0, .D), false)],
      [((1, .B), true)], [((1, .B), false)], [((1, .L), false)], [((1, .D), true)],
      [((1, .D), false)], [((2, .R), true)], [((2, .R), false)], [((2, .U), false)],
      [((0, .F), true), ((1, .U), true)], [((0, .F), true), ((1, .U), false)],
      [((0, .F), true), ((2, .R), true)], [((0, .F), true), ((2, .R), false)],
      [((0, .F), false), ((1, .R), true)], [((0, .F), false), ((2, .U), true)],
      [((0, .D), true), ((1, .L), true)], [((0, .D), false), ((1, .R), false)],
      [((1, .D), true), ((1, .D), true)] ]
  exact alternatingGroup_le_of_word_list (H := G₀) eval heval
    (Face.F, (1 : Fin 4)) (Face.F, 2) (Face.D, 1) (by decide) (by decide) (by decide) hmz ws
    (fun p ↦ by revert p; decide)

end RubiksCube

end Papers.arxiv_2112_08602
