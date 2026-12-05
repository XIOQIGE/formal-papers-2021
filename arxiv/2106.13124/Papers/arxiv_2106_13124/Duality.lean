module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacques Peyrière, "Moore machines duality", arXiv:2106.13124 (v1, 2021-06-24),
https://arxiv.org/abs/2106.13124. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, examples, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Papers.arxiv_2106_13124.Actions

import Mathlib.Basic.Finite.Prod
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Right Dual, Left Dual, and Bidual of Moore Machines

Formalization of the right dual `M_⋆`, left dual `_⋆M`, and bidual `M^♮ = _⋆(M_⋆)` of a Moore
machine `M : TauCeti.DFAO Σ Q Δ` (`arXiv:2106.13124v1`, Sections 2.3–2.4):

- Construction of `rightDual M` and `leftDual M`, proofs of the duality identities
  `w · M_⋆ = M · w` and `_⋆M · w = w · M`, unconditional reachability of both duals, and the
  canonical pointed isomorphism `rightDual M ≃ leftDual M` (since single-letter left and right
  actions coincide) together with `rightDual M ≃ M.reverse.restrictReachable`.
- Construction of `bidual M := leftDual (rightDual M)`, unconditional behavioral equivalence
  `MooreEquiv (bidual M) M`, and the natural map `tauMap : Q → RightDualState M → Δ`
  satisfying `λ_⋆ · w = τ_{i · w}`.
- Surjectivity of `tauMap` onto `BidualState M` (`tauMap_surjective`), cardinality bound
  `Nat.card (BidualState M) ≤ Nat.card Q`, Myhill–Nerode injectivity criterion for `tauMap`, and
  characterization of `MooreIso M (bidual M)`.
- Under `IsRightReachable M`, injectivity of `tauDualMap : RightDualState M → BidualState M → Δ`
  and pointed isomorphisms `rightDual M ≃ bidual (rightDual M)` and
  `leftDual M ≃ bidual (leftDual M)`, together with the unconditional idempotence
  `MooreIso (bidual M) (bidual (bidual M))` and a sharpness counterexample when `M` is not
  reachable.

## Main declarations

- `Papers.arxiv_2106_13124.RightDualState`, `Papers.arxiv_2106_13124.rightDual`,
  `Papers.arxiv_2106_13124.leftOutput_rightDual`,
  `Papers.arxiv_2106_13124.LeftDualState`, `Papers.arxiv_2106_13124.leftDual`,
  `Papers.arxiv_2106_13124.rightOutput_leftDual`,
  `Papers.arxiv_2106_13124.rightDual_iso_leftDual`,
  `Papers.arxiv_2106_13124.rightDual_mooreIso_tauCetiReverse`.
- `Papers.arxiv_2106_13124.BidualState`, `Papers.arxiv_2106_13124.bidual`,
  `Papers.arxiv_2106_13124.mooreEquiv_bidual`, `Papers.arxiv_2106_13124.tauMap`,
  `Papers.arxiv_2106_13124.rightAct_bidual_start_val`,
  `Papers.arxiv_2106_13124.bidual_card_le`, `Papers.arxiv_2106_13124.tauMap_eq_iff`,
  `Papers.arxiv_2106_13124.mooreIso_bidual_iff`, `Papers.arxiv_2106_13124.bidual_card_eq_iff`,
  `Papers.arxiv_2106_13124.bidual_card_eq_iff_mooreIso`.
- `Papers.arxiv_2106_13124.tauDualMap`,
  `Papers.arxiv_2106_13124.tauDualMap_injective_of_isRightReachable`,
  `Papers.arxiv_2106_13124.rightDual_iso_bidual_of_isRightReachable`,
  `Papers.arxiv_2106_13124.leftDual_iso_bidual_of_isRightReachable`,
  `Papers.arxiv_2106_13124.bidual_iso_bidual_bidual`.

## Source correspondence

- `MooreMachines.tex` (lines 161–247, `arXiv:2106.13124v1`):
  - Right dual (`rightDual`, `leftOutput_rightDual`) and Left dual (`leftDual`,
    `rightOutput_leftDual`).
  - Bidual (`bidual`, `mooreEquiv_bidual`), `τ` (`tauMap`, `rightAct_bidual_start_val`,
    `tauMap_surjective`, `bidual_card_le`, `tauMap_eq_iff`), `τ_⋆` (`tauDualMap`,
    `tauDualMap_injective_of_isRightReachable`, `rightDual_iso_bidual_of_isRightReachable`,
    `leftDual_iso_bidual_of_isLeftReachable`, `bidual_iso_bidual_bidual`).

## Formalization Notes

- Line 184 of `MooreMachines.tex` prints `Q_⋆` instead of `_⋆Q` for the domain of `_⋆λ`; as
  subsets of `Q → Δ`, `RightDualState M` and `LeftDualState M` are identical.
- Injectivity of `τ_⋆` (line 239) uses standing reachability (`IsRightReachable M`); we state
  this hypothesis explicitly and verify sharpness with `not_injective_tauDualMap_of_not_reachable`.
-/

public section

namespace Papers.arxiv_2106_13124

open TauCeti

section Duals

variable {α Q Δ : Type*}

/-- State space `Q_⋆ = { w · λ | w ∈ Σ^* } ⊆ Q → Δ` of the right dual of `M`. -/
@[ext]
structure RightDualState (M : DFAO α Q Δ) where
  /-- Underlying state-to-output function in `Q → Δ`. -/
  val : Q → Δ
  /-- Witness word `w` such that `val = w · λ`. -/
  prop : ∃ w : FreeMonoid α, funcLeftAct M w M.output = val

/-- Two elements of `RightDualState M` are equal iff their underlying functions agree. -/
theorem rightDualState_val_injective (M : DFAO α Q Δ) :
    Function.Injective (RightDualState.val : RightDualState M → Q → Δ) :=
  fun _ _ h ↦ RightDualState.ext h

/-- Membership characterization for `RightDualState M`. -/
theorem exists_mem_rightDualState_iff (M : DFAO α Q Δ) (f : Q → Δ) :
    (∃ g : RightDualState M, g.val = f) ↔ ∃ w : FreeMonoid α, funcLeftAct M w M.output = f :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.prop, fun hw ↦ ⟨⟨f, hw⟩, rfl⟩⟩

instance instFiniteRightDualState (M : DFAO α Q Δ) [Finite Q] [Finite Δ] :
    Finite (RightDualState M) :=
  Finite.of_injective RightDualState.val (rightDualState_val_injective M)

/-- The right dual Moore machine `M_⋆ = (Q_⋆, Σ, Δ, δ_⋆, λ_⋆, i_⋆)`. -/
def rightDual (M : DFAO α Q Δ) : DFAO α (RightDualState M) Δ where
  step f j :=
    { val := funcLeftAct M (FreeMonoid.of j) f.val
      prop := let ⟨w, hw⟩ := f.prop
        ⟨FreeMonoid.of j * w, by rw [funcLeftAct_mul, hw]⟩ }
  start :=
    { val := M.output
      prop := ⟨1, funcLeftAct_one M M.output⟩ }
  output f := f.val M.start

/-- Definitional unfolding of `rightDual`. -/
theorem rightDual_def (M : DFAO α Q Δ) :
    rightDual M =
      { step := fun f j ↦
          ⟨funcLeftAct M (FreeMonoid.of j) f.val,
            let ⟨w, hw⟩ := f.prop
            ⟨FreeMonoid.of j * w, by rw [funcLeftAct_mul, hw]⟩⟩
        start := ⟨M.output, 1, funcLeftAct_one M M.output⟩
        output := fun f ↦ f.val M.start } :=
  by rfl

/-- Underlying function of the initial state of `rightDual M`. -/
@[simp, grind =]
theorem rightDual_start_val (M : DFAO α Q Δ) : (rightDual M).start.val = M.output :=
  by rfl

/-- Underlying function of one transition step of `rightDual M`. -/
@[simp, grind =]
theorem rightDual_step_val (M : DFAO α Q Δ) (f : RightDualState M) (j : α) :
    ((rightDual M).step f j).val = funcLeftAct M (FreeMonoid.of j) f.val :=
  by rfl

/-- Output map of `rightDual M` evaluates at `M.start`. -/
@[simp, grind =]
theorem rightDual_output (M : DFAO α Q Δ) (f : RightDualState M) :
    (rightDual M).output f = f.val M.start :=
  by rfl

/-- Left word action on `rightDual M` agrees with `funcLeftAct M`. -/
@[simp, grind =]
theorem leftAct_rightDual_val (M : DFAO α Q Δ) (w : FreeMonoid α) (f : RightDualState M) :
    (leftAct (rightDual M) w f).val = funcLeftAct M w f.val := by
  induction w using FreeMonoid.inductionOn generalizing f with
  | one => simp
  | of j => simp
  | mul u v ihu ihv =>
    simp [leftAct_mul, ihv, ihu, funcLeftAct_mul]

/-- Right word action on `rightDual M` agrees with `funcLeftAct M (mirror w)`. -/
@[simp, grind =]
theorem rightAct_rightDual_val (M : DFAO α Q Δ) (f : RightDualState M) (w : FreeMonoid α) :
    (rightAct (rightDual M) f w).val = funcLeftAct M (mirror w) f.val := by
  rw [rightAct_eq_leftAct_mirror, leftAct_rightDual_val]

/-- Evaluating the left action from `i_⋆` in `rightDual M` gives `w · λ`. -/
theorem leftAct_rightDual_start_val (M : DFAO α Q Δ) (w : FreeMonoid α) :
    (leftAct (rightDual M) w (rightDual M).start).val = funcLeftAct M w M.output := by
  simp

/-- Duality identity (line 175): feeding `w` on the left to `M_⋆` equals feeding `w` on the
right to `M`. -/
theorem leftOutput_rightDual (M : DFAO α Q Δ) (w : FreeMonoid α) :
    leftOutput (rightDual M) w = rightOutput M w := by
  simp [leftOutput_def, rightOutput_def]

/-- Every state of `rightDual M` is unconditionally left-reachable from `i_⋆`. -/
theorem rightDual_isLeftReachable (M : DFAO α Q Δ) : IsLeftReachable (rightDual M) := by
  rw [isLeftReachable_def]
  intro f
  obtain ⟨w, hw⟩ := f.prop
  refine ⟨w, RightDualState.ext ?_⟩
  simp [hw]

/-- Every state of `rightDual M` is unconditionally right-reachable from `i_⋆`. -/
theorem rightDual_isRightReachable (M : DFAO α Q Δ) : IsRightReachable (rightDual M) :=
  (isLeftReachable_iff_isRightReachable (rightDual M)).mp (rightDual_isLeftReachable M)

/-- State space `_⋆Q = { λ · w | w ∈ Σ^* } ⊆ Q → Δ` of the left dual of `M`. -/
@[ext]
structure LeftDualState (M : DFAO α Q Δ) where
  /-- Underlying state-to-output function in `Q → Δ`. -/
  val : Q → Δ
  /-- Witness word `w` such that `val = λ · w`. -/
  prop : ∃ w : FreeMonoid α, funcRightAct M M.output w = val

/-- Two elements of `LeftDualState M` are equal iff their underlying functions agree. -/
theorem leftDualState_val_injective (M : DFAO α Q Δ) :
    Function.Injective (LeftDualState.val : LeftDualState M → Q → Δ) :=
  fun _ _ h ↦ LeftDualState.ext h

instance instFiniteLeftDualState (M : DFAO α Q Δ) [Finite Q] [Finite Δ] :
    Finite (LeftDualState M) :=
  Finite.of_injective LeftDualState.val (leftDualState_val_injective M)

/-- The left dual Moore machine `_⋆M = (_⋆Q, Σ, Δ, _⋆δ, _⋆λ, _⋆i)`. -/
def leftDual (M : DFAO α Q Δ) : DFAO α (LeftDualState M) Δ where
  step f j :=
    { val := funcRightAct M f.val (FreeMonoid.of j)
      prop := let ⟨w, hw⟩ := f.prop
        ⟨w * FreeMonoid.of j, by rw [funcRightAct_mul, hw]⟩ }
  start :=
    { val := M.output
      prop := ⟨1, funcRightAct_one M M.output⟩ }
  output f := f.val M.start

/-- Definitional unfolding of `leftDual`. -/
theorem leftDual_def (M : DFAO α Q Δ) :
    leftDual M =
      { step := fun f j ↦
          ⟨funcRightAct M f.val (FreeMonoid.of j),
            let ⟨w, hw⟩ := f.prop
            ⟨w * FreeMonoid.of j, by rw [funcRightAct_mul, hw]⟩⟩
        start := ⟨M.output, 1, funcRightAct_one M M.output⟩
        output := fun f ↦ f.val M.start } :=
  by rfl

/-- Underlying function of the initial state of `leftDual M`. -/
@[simp, grind =]
theorem leftDual_start_val (M : DFAO α Q Δ) : (leftDual M).start.val = M.output :=
  by rfl

/-- Underlying function of one transition step of `leftDual M`. -/
@[simp, grind =]
theorem leftDual_step_val (M : DFAO α Q Δ) (f : LeftDualState M) (j : α) :
    ((leftDual M).step f j).val = funcRightAct M f.val (FreeMonoid.of j) :=
  by rfl

/-- Output map of `leftDual M` evaluates at `M.start`. -/
@[simp, grind =]
theorem leftDual_output (M : DFAO α Q Δ) (f : LeftDualState M) :
    (leftDual M).output f = f.val M.start :=
  by rfl

/-- Right word action on `leftDual M` agrees with `funcRightAct M`. -/
@[simp, grind =]
theorem rightAct_leftDual_val (M : DFAO α Q Δ) (f : LeftDualState M) (w : FreeMonoid α) :
    (rightAct (leftDual M) f w).val = funcRightAct M f.val w := by
  induction w using FreeMonoid.inductionOn generalizing f with
  | one => simp
  | of j => simp
  | mul u v ihu ihv =>
    simp [rightAct_mul, ihu, ihv, funcRightAct_mul]

/-- Left word action on `leftDual M` agrees with `funcRightAct M _ (mirror w)`. -/
@[simp, grind =]
theorem leftAct_leftDual_val (M : DFAO α Q Δ) (w : FreeMonoid α) (f : LeftDualState M) :
    (leftAct (leftDual M) w f).val = funcRightAct M f.val (mirror w) := by
  rw [leftAct_eq_rightAct_mirror, rightAct_leftDual_val]

/-- Evaluating the right action from `_⋆i` in `leftDual M` gives `λ · w`. -/
theorem rightAct_leftDual_start_val (M : DFAO α Q Δ) (w : FreeMonoid α) :
    (rightAct (leftDual M) (leftDual M).start w).val = funcRightAct M M.output w := by
  simp

/-- Duality identity (line 191): feeding `w` on the right to `_⋆M` equals feeding `w` on the
left to `M`. -/
theorem rightOutput_leftDual (M : DFAO α Q Δ) (w : FreeMonoid α) :
    rightOutput (leftDual M) w = leftOutput M w := by
  simp [rightOutput_def, leftOutput_def]

/-- Every state of `leftDual M` is unconditionally right-reachable from `_⋆i`. -/
theorem leftDual_isRightReachable (M : DFAO α Q Δ) : IsRightReachable (leftDual M) := by
  rw [isRightReachable_def]
  intro f
  obtain ⟨w, hw⟩ := f.prop
  refine ⟨w, LeftDualState.ext ?_⟩
  simp [hw]

/-- Every state of `leftDual M` is unconditionally left-reachable from `_⋆i`. -/
theorem leftDual_isLeftReachable (M : DFAO α Q Δ) : IsLeftReachable (leftDual M) :=
  (isLeftReachable_iff_isRightReachable (leftDual M)).mpr (leftDual_isRightReachable M)

/-- The subsets `RightDualState M` and `LeftDualState M` of `Q → Δ` coincide. -/
theorem mem_leftDualState_iff_mem_rightDualState (M : DFAO α Q Δ) (f : Q → Δ) :
    (∃ w : FreeMonoid α, funcRightAct M M.output w = f) ↔
      ∃ w : FreeMonoid α, funcLeftAct M w M.output = f := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨mirror w, by simpa [funcRightAct_eq_funcLeftAct_mirror] using hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨mirror w, by simpa [funcLeftAct_eq_funcRightAct_mirror] using hw⟩

/-- Canonical pointed isomorphism between `rightDual M` and `leftDual M`: their underlying state
sets coincide inside `Q → Δ`, and single-letter left and right transitions are identical. -/
def rightDual_iso_leftDual (M : DFAO α Q Δ) : MooreIso (rightDual M) (leftDual M) where
  equiv :=
    { toFun := fun f ↦
        ⟨f.val, (mem_leftDualState_iff_mem_rightDualState M f.val).mpr f.prop⟩
      invFun := fun f ↦
        ⟨f.val, (mem_leftDualState_iff_mem_rightDualState M f.val).mp f.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_step f j := by
    apply LeftDualState.ext
    ext a
    simp
  map_start := rfl
  map_output _ := rfl

/-- Canonical pointed isomorphism connecting `rightDual M` to `TauCeti`'s reachable reversal
`M.reverse.restrictReachable`. -/
noncomputable def rightDual_mooreIso_tauCetiReverse (M : DFAO α Q Δ) :
    MooreIso (rightDual M) M.reverse.restrictReachable where
  equiv :=
    { toFun := fun f ↦
        let w : FreeMonoid α := f.prop.choose
        have hw : funcLeftAct M w M.output = f.val := f.prop.choose_spec
        let g : Q → Set.range M.output := fun q ↦
          ⟨f.val q, ⟨rightAct M q w, by rw [← hw, funcLeftAct_apply]⟩⟩
        have hg : g ∈ M.reverse.reachable := by
          refine M.reverse.mem_reachable_iff.mpr ⟨w.toList.reverse, ?_⟩
          ext q
          change (M.reverse.eval w.toList.reverse q : Δ) = f.val q
          rw [DFAO.eval_eq_evalFrom, DFAO.evalFrom_reverse, DFAO.reverse_start_coe,
            List.reverse_reverse, ← rightAct_def M q w, ← funcLeftAct_apply M w M.output q, hw]
        ⟨g, hg⟩
      invFun := fun g ↦
        let l : List α := (M.reverse.mem_reachable_iff.mp g.prop).choose
        have hl : M.reverse.eval l = g.val :=
          (M.reverse.mem_reachable_iff.mp g.prop).choose_spec
        ⟨fun q ↦ (g.val q : Δ), ⟨FreeMonoid.ofList l.reverse, by
          ext q
          simp only [funcLeftAct_apply, rightAct_ofList, ← hl, DFAO.eval_eq_evalFrom,
            DFAO.evalFrom_reverse, DFAO.reverse_start_coe]⟩⟩
      left_inv := fun f ↦ by
        apply RightDualState.ext
        rfl
      right_inv := fun g ↦ by
        apply Subtype.ext
        ext q
        rfl }
  map_step f j := by
    apply Subtype.ext
    ext q
    simp
  map_start := by
    apply Subtype.ext
    ext q
    simp
  map_output f := by simp

end Duals

section Bidual

variable {α Q Δ : Type*}

/-- State type `Q^♮ = _⋆(Q_⋆)` of the bidual machine `M^♮`. -/
abbrev BidualState (M : DFAO α Q Δ) : Type _ :=
  LeftDualState (rightDual M)

/-- The bidual Moore machine `M^♮ = _⋆(M_⋆)` (Section 2.4). -/
def bidual (M : DFAO α Q Δ) : DFAO α (BidualState M) Δ :=
  leftDual (rightDual M)

/-- Definitional unfolding of `bidual`. -/
theorem bidual_def (M : DFAO α Q Δ) : bidual M = leftDual (rightDual M) :=
  by rfl

/-- Underlying function of the initial state of `bidual M`. -/
@[simp, grind =]
theorem bidual_start_val (M : DFAO α Q Δ) : (bidual M).start.val = (rightDual M).output :=
  by rfl

/-- Underlying function of one transition step of `bidual M`. -/
@[simp, grind =]
theorem bidual_step_val (M : DFAO α Q Δ) (g : BidualState M) (j : α) :
    ((bidual M).step g j).val = funcRightAct (rightDual M) g.val (FreeMonoid.of j) :=
  by rfl

/-- Output map of `bidual M` evaluates at `i_⋆`. -/
@[simp, grind =]
theorem bidual_output (M : DFAO α Q Δ) (g : BidualState M) :
    (bidual M).output g = g.val (rightDual M).start :=
  by rfl

/-- Unconditional behavioral equivalence between `bidual M` and `M` (`M^♮ · w = M · w`). -/
theorem mooreEquiv_bidual (M : DFAO α Q Δ) : MooreEquiv (bidual M) M := by
  rw [mooreEquiv_def]
  intro w
  rw [bidual_def, rightOutput_leftDual, leftOutput_rightDual]

/-- Every state of `bidual M` is unconditionally right-reachable. -/
theorem bidual_isRightReachable (M : DFAO α Q Δ) : IsRightReachable (bidual M) :=
  leftDual_isRightReachable (rightDual M)

/-- Every state of `bidual M` is unconditionally left-reachable. -/
theorem bidual_isLeftReachable (M : DFAO α Q Δ) : IsLeftReachable (bidual M) :=
  leftDual_isLeftReachable (rightDual M)

/-- The natural evaluation map `τ : Q → Q_⋆ → Δ` sending `a` to `τ_a(f) = f(a)`. -/
def tauMap (M : DFAO α Q Δ) (a : Q) (f : RightDualState M) : Δ :=
  f.val a

/-- Definitional unfolding of `tauMap`. -/
theorem tauMap_def (M : DFAO α Q Δ) (a : Q) (f : RightDualState M) :
    tauMap M a f = f.val a :=
  by rfl

/-- Pointwise evaluation of `tauMap`. -/
@[simp, grind =]
theorem tauMap_apply (M : DFAO α Q Δ) (a : Q) (f : RightDualState M) :
    tauMap M a f = f.val a :=
  by rfl

/-- Key bidual action identity (line 213): `λ_⋆ · w = τ_{i · w}` on `Q_⋆` for every `w ∈ Σ^*`. -/
theorem rightAct_bidual_start_val (M : DFAO α Q Δ) (w : FreeMonoid α) :
    (rightAct (bidual M) (bidual M).start w).val = tauMap M (rightAct M M.start w) := by
  ext f
  rw [bidual_def, rightAct_leftDual_start_val, funcRightAct_apply, rightDual_output,
    leftAct_rightDual_val, funcLeftAct_apply, tauMap_apply]

/-- Every reachable state `q ∈ M.reachable` maps via `tauMap M` to a state of `bidual M`. -/
theorem exists_BidualState_of_mem_reachable (M : DFAO α Q Δ) {a : Q} (ha : a ∈ M.reachable) :
    ∃ g : BidualState M, g.val = tauMap M a := by
  obtain ⟨l, hl⟩ := M.mem_reachable_iff.mp ha
  refine ⟨rightAct (bidual M) (bidual M).start (FreeMonoid.ofList l), ?_⟩
  rw [rightAct_bidual_start_val, rightAct_ofList, ← DFAO.eval_eq_evalFrom, hl]

/-- Range of `tauMap M` on reachable states coincides with `BidualState M` (inside
`RightDualState M → Δ`). -/
theorem range_tauMap_reachable (M : DFAO α Q Δ) :
    tauMap M '' M.reachable = Set.range (LeftDualState.val : BidualState M → _) := by
  ext h
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨g, hg⟩ := exists_BidualState_of_mem_reachable M ha
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨w, hw⟩ := (bidual_isRightReachable M).exists_rightAct g
    refine ⟨rightAct M M.start w,
      M.mem_reachable_iff.mpr ⟨w.toList, by rw [rightAct_def, DFAO.eval_eq_evalFrom]⟩, ?_⟩
    rw [← rightAct_bidual_start_val, hw]

/-- `tauMap M` surjects `Q` onto `BidualState M` (line 218). -/
theorem tauMap_surjective (M : DFAO α Q Δ) (g : BidualState M) :
    ∃ a : Q, tauMap M a = g.val := by
  obtain ⟨w, hw⟩ := (bidual_isRightReachable M).exists_rightAct g
  exact ⟨rightAct M M.start w, by rw [← rightAct_bidual_start_val, hw]⟩

/-- Cardinality of `BidualState M` is bounded by the number of reachable states of `M`. -/
theorem bidual_card_le_reachable (M : DFAO α Q Δ) [Finite M.reachable] :
    Nat.card (BidualState M) ≤ Nat.card M.reachable := by
  classical
  let f : M.reachable → BidualState M := fun a ↦
    ⟨tauMap M a.1, (exists_BidualState_of_mem_reachable M a.2).choose_spec ▸
      (exists_BidualState_of_mem_reachable M a.2).choose.prop⟩
  have hf_surj : Function.Surjective f := by
    intro g
    obtain ⟨a, ha, hga⟩ :=
      (range_tauMap_reachable M ▸ Set.mem_range_self g : g.val ∈ tauMap M '' M.reachable)
    exact ⟨⟨a, ha⟩, LeftDualState.ext hga⟩
  exact Nat.card_le_card_of_surjective f hf_surj

/-- Under standing reachability (`IsRightReachable M`), `Nat.card (BidualState M) ≤ Nat.card Q`
(line 219). -/
theorem bidual_card_le {M : DFAO α Q Δ} [Finite Q] :
    Nat.card (BidualState M) ≤ Nat.card Q :=
  (bidual_card_le_reachable M).trans (Finite.card_subtype_le _)

/-- Injectivity equivalence for `tauMap` (lines 223–228): `τ_a = τ_b` iff `a` and `b` are
indistinguishable on all right-fed words `w ∈ Σ^*`. -/
theorem tauMap_eq_iff (M : DFAO α Q Δ) (a b : Q) :
    tauMap M a = tauMap M b ↔
      ∀ w : FreeMonoid α, M.output (rightAct M a w) = M.output (rightAct M b w) := by
  constructor
  · intro h w
    have hfun := congrFun h ⟨funcLeftAct M w M.output, ⟨w, rfl⟩⟩
    simpa [tauMap_apply] using hfun
  · intro h
    ext f
    obtain ⟨w, hw⟩ := f.prop
    calc
      tauMap M a f = f.val a := by rw [tauMap_apply]
      _ = M.output (rightAct M a w) := by rw [← hw, funcLeftAct_apply]
      _ = M.output (rightAct M b w) := h w
      _ = f.val b := by rw [← hw, funcLeftAct_apply]
      _ = tauMap M b f := by rw [tauMap_apply]

/-- When `M` is reachable and `tauMap M` is injective, `tauMap M` lifts to a pointed
isomorphism `MooreIso M (bidual M)`. -/
noncomputable def tauMooreIsoBidual {M : DFAO α Q Δ} (hreach : IsRightReachable M)
    (hinj : Function.Injective (tauMap M)) : MooreIso M (bidual M) :=
  let toFun : Q → BidualState M := fun a ↦
    ⟨tauMap M a, by
      have ha : a ∈ M.reachable := (isRightReachable_iff_reachable_eq_univ M).mp hreach ▸ trivial
      exact (exists_BidualState_of_mem_reachable M ha).choose_spec ▸
        (exists_BidualState_of_mem_reachable M ha).choose.prop⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun a b h ↦ hinj (congrArg LeftDualState.val h), fun g ↦ ?_⟩
    obtain ⟨a, ha⟩ := tauMap_surjective M g
    exact ⟨a, LeftDualState.ext ha⟩
  { equiv := Equiv.ofBijective toFun hbij
    map_step := fun a j ↦ by
      apply LeftDualState.ext
      ext f
      change (toFun (M.step a j)).val f = ((bidual M).step (toFun a) j).val f
      simp [toFun, bidual_step_val, funcRightAct_apply, funcLeftAct_apply, tauMap_apply,
        leftAct_of, rightAct_of]
    map_start := by
      apply LeftDualState.ext
      ext f
      change (toFun M.start).val f = (bidual M).start.val f
      simp [toFun, tauMap_apply, bidual_start_val, rightDual_output]
    map_output := fun a ↦ by
      change (bidual M).output (toFun a) = M.output a
      simp [toFun, bidual_output, tauMap_apply, rightDual_start_val] }

/-- Characterization of when `M` is pointed-isomorphic to its bidual `bidual M`:
iff `M` is right-reachable and `tauMap M` is injective (all states are output-distinguishable). -/
theorem mooreIso_bidual_iff (M : DFAO α Q Δ) :
    Nonempty (MooreIso M (bidual M)) ↔
      IsRightReachable M ∧ Function.Injective (tauMap M) := by
  constructor
  · rintro ⟨e⟩
    have hreach : IsRightReachable M := e.isRightReachable_iff.mpr (bidual_isRightReachable M)
    refine ⟨hreach, fun a b hab ↦ e.equiv.injective ?_⟩
    obtain ⟨u, rfl⟩ := hreach.exists_rightAct a
    obtain ⟨v, rfl⟩ := hreach.exists_rightAct b
    rw [e.map_rightAct, e.map_rightAct, e.map_start]
    apply LeftDualState.ext
    rw [rightAct_bidual_start_val, rightAct_bidual_start_val]
    exact hab
  · rintro ⟨hreach, hinj⟩
    exact ⟨tauMooreIsoBidual hreach hinj⟩

/-- For a finite machine `M`, `Nat.card (BidualState M) = Nat.card Q` iff `M` is right-reachable
and `tauMap M` is injective (line 221). -/
theorem bidual_card_eq_iff {M : DFAO α Q Δ} [Finite Q] :
    Nat.card (BidualState M) = Nat.card Q ↔
      IsRightReachable M ∧ Function.Injective (tauMap M) := by
  constructor
  · intro hcard
    have hsub_bij : Function.Bijective (Subtype.val : M.reachable → Q) :=
      Subtype.val_injective.bijective_of_nat_card_le
        (le_antisymm (Finite.card_subtype_le _) (hcard ▸ bidual_card_le_reachable M)).ge
    have hreach : IsRightReachable M :=
      (isRightReachable_iff_reachable_eq_univ M).mpr <| Set.eq_univ_iff_forall.mpr fun a ↦
        let ⟨q, hq⟩ := hsub_bij.2 a
        hq ▸ q.2
    let toBidual : Q → BidualState M := fun a ↦
      have ha : a ∈ M.reachable := (isRightReachable_iff_reachable_eq_univ M).mp hreach ▸ trivial
      ⟨tauMap M a, (exists_BidualState_of_mem_reachable M ha).choose_spec ▸
        (exists_BidualState_of_mem_reachable M ha).choose.prop⟩
    have hsurj : Function.Surjective toBidual := fun g ↦
      let ⟨a, ha⟩ := tauMap_surjective M g
      ⟨a, LeftDualState.ext ha⟩
    have hfinB : Finite (BidualState M) := Finite.of_surjective toBidual hsurj
    exact ⟨hreach, fun a b hab ↦
      (hsurj.bijective_of_nat_card_le hcard.ge).1 (LeftDualState.ext hab)⟩
  · rintro ⟨hreach, hinj⟩
    exact (tauMooreIsoBidual hreach hinj).card_eq.symm

/-- Under standing reachability `IsRightReachable M`, `Nat.card (BidualState M) = Nat.card Q` iff
`tauMap M` is injective (lines 221–222). -/
theorem bidual_card_eq_iff_injective_tauMap {M : DFAO α Q Δ} [Finite Q]
    (hreach : IsRightReachable M) :
    Nat.card (BidualState M) = Nat.card Q ↔ Function.Injective (tauMap M) := by
  rw [bidual_card_eq_iff, and_iff_right hreach]

/-- A finite Moore machine `M` has the same cardinality as its bidual iff `M` is
pointed-isomorphic to `bidual M`. -/
theorem bidual_card_eq_iff_mooreIso {M : DFAO α Q Δ} [Finite Q] :
    Nat.card (BidualState M) = Nat.card Q ↔ Nonempty (MooreIso M (bidual M)) :=
  (bidual_card_eq_iff).trans (mooreIso_bidual_iff M).symm

/-- Dual natural map `τ_⋆ : Q_⋆ → Q^♮ → Δ` sending `a_⋆ ∈ Q_⋆` to `(f ↦ f(a_⋆))`. -/
def tauDualMap (M : DFAO α Q Δ) (a : RightDualState M) (f : BidualState M) : Δ :=
  f.val a

/-- Definitional unfolding of `tauDualMap`. -/
theorem tauDualMap_def (M : DFAO α Q Δ) (a : RightDualState M) (f : BidualState M) :
    tauDualMap M a f = f.val a :=
  by rfl

/-- Pointwise evaluation of `tauDualMap`. -/
@[simp, grind =]
theorem tauDualMap_apply (M : DFAO α Q Δ) (a : RightDualState M) (f : BidualState M) :
    tauDualMap M a f = f.val a :=
  by rfl

/-- Equality of `tauDualMap M` values coincides with equality of `tauMap (rightDual M)` values
via `rightDual_iso_leftDual (rightDual M)`. -/
theorem tauDualMap_eq_iff_tauMap_eq (M : DFAO α Q Δ) (a b : RightDualState M) :
    tauDualMap M a = tauDualMap M b ↔ tauMap (rightDual M) a = tauMap (rightDual M) b := by
  constructor
  · intro h
    ext g
    have hfun := congrFun h ((rightDual_iso_leftDual (rightDual M)).equiv g)
    simpa [tauDualMap_apply, tauMap_apply, rightDual_iso_leftDual] using hfun
  · intro h
    ext f
    have hfun := congrFun h ((rightDual_iso_leftDual (rightDual M)).equiv.symm f)
    simpa [tauDualMap_apply, tauMap_apply, rightDual_iso_leftDual] using hfun

/-- Injectivity of `tauDualMap M` is equivalent to injectivity of `tauMap (rightDual M)`. -/
theorem tauDualMap_injective_iff_tauMap_injective (M : DFAO α Q Δ) :
    Function.Injective (tauDualMap M) ↔ Function.Injective (tauMap (rightDual M)) :=
  ⟨fun hinj a b hab ↦ hinj ((tauDualMap_eq_iff_tauMap_eq M a b).mpr hab),
    fun hinj a b hab ↦ hinj ((tauDualMap_eq_iff_tauMap_eq M a b).mp hab)⟩

/-- Under `IsRightReachable M`, `tauDualMap M` is injective (lines 233–241). -/
theorem tauDualMap_injective_of_isRightReachable {M : DFAO α Q Δ}
    (hreach : IsRightReachable M) : Function.Injective (tauDualMap M) := by
  rw [tauDualMap_injective_iff_tauMap_injective]
  intro a b hab
  apply RightDualState.ext
  ext q
  obtain ⟨w, rfl⟩ := hreach.exists_rightAct q
  have htau : ∀ u : FreeMonoid α,
      (rightDual M).output (rightAct (rightDual M) a u) =
        (rightDual M).output (rightAct (rightDual M) b u) :=
    (tauMap_eq_iff (rightDual M) a b).mp hab
  simpa [rightDual_output, rightAct_rightDual_val, funcLeftAct_apply, mirror_mirror] using
    htau (mirror w)

/-- Under `IsRightReachable M`, `rightDual M` is pointed-isomorphic to its own bidual
`bidual (rightDual M)` (line 244). -/
noncomputable def rightDual_iso_bidual_of_isRightReachable {M : DFAO α Q Δ}
    (hreach : IsRightReachable M) : MooreIso (rightDual M) (bidual (rightDual M)) :=
  tauMooreIsoBidual (rightDual_isRightReachable M)
    ((tauDualMap_injective_iff_tauMap_injective M).mp
      (tauDualMap_injective_of_isRightReachable hreach))

/-- Under `IsLeftReachable M` (equivalently `IsRightReachable M`), `leftDual M` is
pointed-isomorphic to its own bidual `bidual (leftDual M)` (line 245). -/
noncomputable def leftDual_iso_bidual_of_isLeftReachable {M : DFAO α Q Δ}
    (hreach : IsLeftReachable M) : MooreIso (leftDual M) (bidual (leftDual M)) := by
  have hinj : Function.Injective (tauMap (leftDual M)) := by
    intro a b hab
    apply LeftDualState.ext
    ext q
    obtain ⟨w, rfl⟩ := hreach.exists_leftAct q
    have htau := (tauMap_eq_iff (leftDual M) a b).mp hab w
    simpa [leftDual_output, rightAct_leftDual_val, funcRightAct_apply] using htau
  exact tauMooreIsoBidual (leftDual_isRightReachable M) hinj

/-- Under `IsRightReachable M`, `leftDual M` is pointed-isomorphic to its bidual. -/
noncomputable def leftDual_iso_bidual_of_isRightReachable {M : DFAO α Q Δ}
    (hreach : IsRightReachable M) : MooreIso (leftDual M) (bidual (leftDual M)) :=
  leftDual_iso_bidual_of_isLeftReachable ((isLeftReachable_iff_isRightReachable M).mpr hreach)

/-- The bidual `bidual M` is unconditionally pointed-isomorphic to its own bidual
`bidual (bidual M)` (line 246), because `rightDual M` is unconditionally left-reachable. -/
noncomputable def bidual_iso_bidual_bidual (M : DFAO α Q Δ) :
    MooreIso (bidual M) (bidual (bidual M)) :=
  leftDual_iso_bidual_of_isLeftReachable (rightDual_isLeftReachable M)

/-- Sharpness of the standing reachability assumption at line 239: without `IsRightReachable M`,
`tauDualMap M` need not be injective and `rightDual M` need not be isomorphic to
`bidual (rightDual M)`. -/
theorem not_injective_tauDualMap_of_not_reachable :
    ∃ (M : DFAO Unit (Fin 3) Bool),
      ¬ IsRightReachable M ∧ ¬ Function.Injective (tauDualMap M) ∧
        IsEmpty (MooreIso (rightDual M) (bidual (rightDual M))) := by
  let M : DFAO Unit (Fin 3) Bool :=
    { step := fun q _ ↦ if q = 0 then 0 else 2
      start := 0
      output := fun q ↦ q == 2 }
  have hreach_zero : ∀ w : FreeMonoid Unit, rightAct M 0 w = 0 := by
    intro w
    induction w using FreeMonoid.inductionOn with
    | one => simp [rightAct_one]
    | of _ => simp [M]
    | mul u v ihu ihv => simp [rightAct_mul, ihu, ihv]
  have hnot_reach : ¬ IsRightReachable M := by
    intro h
    obtain ⟨w, hw⟩ := h.exists_rightAct 1
    have h0 := hreach_zero w
    change rightAct M 0 w = 1 at hw
    rw [h0] at hw
    exact Fin.zero_ne_one hw
  let f₀ : RightDualState M := (rightDual M).start
  let f₁ : RightDualState M := (rightDual M).step f₀ ()
  have hf_ne : f₀ ≠ f₁ := by
    intro heq
    have hval := congrFun (congrArg RightDualState.val heq) 1
    have h01 : f₀.val 1 = false := by simp [f₀, M]
    have h11 : f₁.val 1 = true := by simp [f₁, f₀, M]
    rw [h01, h11] at hval
    exact Bool.false_ne_true hval
  have htau_eq : tauDualMap M f₀ = tauDualMap M f₁ := by
    rw [tauDualMap_eq_iff_tauMap_eq, tauMap_eq_iff]
    intro w
    have h0w : (rightDual M).output (rightAct (rightDual M) f₀ w) = false := by
      simp [f₀, M, rightDual_output, rightAct_rightDual_val, funcLeftAct_apply, hreach_zero]
    have h1w : (rightDual M).output (rightAct (rightDual M) f₁ w) = false := by
      simp [f₁, f₀, M, rightDual_output, rightAct_rightDual_val, funcLeftAct_apply, hreach_zero]
    exact h0w.trans h1w.symm
  refine ⟨M, hnot_reach, fun hinj ↦ hf_ne (hinj htau_eq), ⟨fun e ↦ ?_⟩⟩
  have hpair := (mooreIso_bidual_iff (rightDual M)).mp ⟨e⟩
  exact hf_ne (hpair.2 ((tauDualMap_eq_iff_tauMap_eq M f₀ f₁).mp htau_eq))

end Bidual

end Papers.arxiv_2106_13124
