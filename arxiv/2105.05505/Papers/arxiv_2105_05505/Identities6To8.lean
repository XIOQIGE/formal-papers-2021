module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wieslaw A. Dudek, Robert A. R. Monzo,
   "Biquasigroups linear over a group", arXiv:2105.05505, https://arxiv.org/abs/2105.05505.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05505.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Ward Double Quasigroup Variations: Identities (6)--(8)

Formalization of Sections 2.6, 2.7, and 2.8 of Dudek--Monzo (`arXiv:2105.05505`).

## Source correspondence

`main.tex`: Sections 2.6 (`270-307`), 2.7 (`311-371`), and 2.8
(`375-410`).

## Formalization notes

- Section 2.8 (`main.tex:382`): `x ∘ y = x * (y * x)` under `∀ x, x ∘ x = u` fails on `ℤ`
  (`x ∘ y = x - y + 1`, `x * y = x - y`); `law8_idempotent_and_unipotent_repaired` proves the
  sharp repair `x ∘ y = u * (y * x)` (`main.tex:386`).
-/

public section

namespace Papers.arxiv_2105_05505

/-! ### Section 2.6: Identity (6) -/

private lemma group_comm_of_sq_one {Q : Type*} [Group Q] (hsq : ∀ x : Q, x * x = 1) :
    (∀ u : Q, u⁻¹ = u) ∧ (∀ x y : Q, x * y = y * x) :=
  let hinv : ∀ u : Q, u⁻¹ = u := fun u ↦ inv_eq_of_mul_eq_one_right (hsq u)
  ⟨hinv, fun x y ↦ (hinv (x * y)).symm.trans ((mul_inv_rev x y).trans (by rw [hinv y, hinv x]))⟩

private lemma group_law6_comm_aux {Q : Type*} [Group Q] (B : Biquasigroup Q)
    (α : Equiv.Perm Q) (hcirc : ∀ x y : Q, B.circOp x y = (α x)⁻¹ * α y)
    (hstar : ∀ x y : Q, B.starOp x y = x * y⁻¹) :
    ((∀ x y : Q, B.circOp x y = B.circOp y x) ↔ (∀ x y : Q, B.starOp x y = B.starOp y x)) ∧
    (((∀ x y : Q, B.circOp x y = B.circOp y x) ∨ (∀ x y : Q, B.starOp x y = B.starOp y x)) →
      ∃ (cgrp : CommGroup Q) (β : Equiv.Perm Q), (∀ x : Q, cgrp.mul x x = cgrp.one) ∧
        (∀ x y : Q, B.starOp x y = cgrp.mul x y) ∧
        (∀ x y : Q, B.circOp x y = cgrp.mul (β x) (β y))) := by
  have hsq_c : (∀ x y : Q, B.circOp x y = B.circOp y x) → ∀ x : Q, x * x = 1 := fun hc x ↦ by
    have h := hc (α.symm x) (α.symm 1)
    simp only [hcirc, Equiv.apply_symm_apply, inv_one, mul_one, one_mul] at h
    exact (congrArg (· * x) h.symm).trans (inv_mul_cancel x)
  have hsq_s : (∀ x y : Q, B.starOp x y = B.starOp y x) → ∀ x : Q, x * x = 1 := fun hs x ↦ by
    have h := hs x 1; simp only [hstar, inv_one, mul_one, one_mul] at h
    exact (congrArg (x * ·) h).trans (mul_inv_cancel x)
  refine ⟨⟨fun hc x y ↦ let ⟨hinv, hcm⟩ := group_comm_of_sq_one (hsq_c hc)
      by rw [hstar x y, hstar y x, hinv x, hinv y, hcm],
    fun hs x y ↦ let ⟨hinv, hcm⟩ := group_comm_of_sq_one (hsq_s hs)
      by rw [hcirc x y, hcirc y x, hinv (α x), hinv (α y), hcm]⟩, fun hcomm ↦ ?_⟩
  obtain ⟨hinv, hcm⟩ := group_comm_of_sq_one (hcomm.elim hsq_c hsq_s)
  exact ⟨{ ‹Group Q› with mul_comm := hcm }, α, hcomm.elim hsq_c hsq_s,
    fun x y ↦ by change B.starOp x y = x * y; rw [hstar x y, hinv y],
    fun x y ↦ by change B.circOp x y = α x * α y; rw [hcirc x y, hinv (α x)]⟩

private lemma ward_of_law6 {Q : Type*} (B : Biquasigroup Q) (h6 : B.Law6) :
    @Quasigroup.IsWard Q B.star.toMul := by
  rw [Biquasigroup.law6_iff] at h6; rw [@Quasigroup.isWard_iff Q B.star.toMul]; intro x y z
  let x' := B.circRdiv x z; let y' := B.circRdiv y z; let z' := B.circRdiv z z
  have hx := B.circRdiv_mul x z; have hy := B.circRdiv_mul y z; have hz := B.circRdiv_mul z z
  change B.starOp (B.starOp x z) (B.starOp y z) = B.starOp x y
  calc B.starOp (B.starOp x z) (B.starOp y z)
      = B.starOp (B.starOp (B.circOp x' z) (B.circOp z' z))
          (B.starOp (B.circOp y' z) (B.circOp z' z)) := by rw [hx, hy, hz]
    _ = B.starOp x y := by rw [h6 x' z' z, h6 y' z' z, h6 x' y' z', ← h6 x' y' z, hx, hy]

/-- Theorem 2.6 (`\label{T26}`, `main.tex:277-285`): `(Q, ∘, *)` satisfies `(6)` iff
`x ∘ y = (α x)⁻¹ · (α y)` and `x * y = x · y⁻¹` for a group and bijection `α`. -/
theorem law6_iff_exists_group_bijection {Q : Type*} [Nonempty Q] (B : Biquasigroup Q) :
    B.Law6 ↔ ∃ (grp : Group Q) (α : Equiv.Perm Q),
      (∀ x y : Q, B.circOp x y = grp.mul (grp.inv (α x)) (α y)) ∧
        (∀ x y : Q, B.starOp x y = grp.mul x (grp.inv y)) := by
  constructor
  · intro h6; have hW := ward_of_law6 B h6; rw [Biquasigroup.law6_iff] at h6
    let grp : Group Q := @Quasigroup.wardGroup Q B.star inferInstance hW
    let e : Q := @Quasigroup.wardNeutral Q B.star inferInstance hW
    have hdiag : ∀ x : Q, B.circOp x x = e := fun x ↦ (h6 x x x).symm.trans
      (@Quasigroup.mul_self_eq_wardNeutral Q B.star _ hW (B.circOp x x))
    have hswap : ∀ x y : Q, B.starOp e (B.circOp x y) = B.circOp y x :=
      fun x y ↦ by rw [← hdiag y]; exact h6 y x y
    let α : Equiv.Perm Q := @Quasigroup.leftMulPerm Q B.circ e
    have hα : ∀ x : Q, α x = B.circOp e x := fun x ↦ @Quasigroup.leftMulPerm_apply Q B.circ e x
    refine ⟨grp, α, fun x y ↦ ?_, fun x y ↦ @Quasigroup.ward_eq_mul_inv Q B.star _ hW x y⟩
    have hinv : grp.inv (α x) = B.circOp x e := (@Quasigroup.wardGroup_inv Q B.star _ hW
      (α x)).trans ((congrArg (B.starOp e) (hα x)).trans (hswap e x))
    refine (Eq.trans ?_ (@Quasigroup.wardGroup_mul Q B.star _ hW (grp.inv (α x)) (α y)).symm)
    change B.circOp x y = B.starOp (grp.inv (α x)) (B.starOp e (α y))
    rw [hinv, hα y, hswap e y, h6 x y e]
  · rintro ⟨grp, α, hcirc, hstar⟩; rw [Biquasigroup.law6_iff]; intro x y z
    rw [hstar, hcirc x z, hcirc y z, hcirc x y]
    change (grp.inv (α x) * α z) * (grp.inv (α y) * α z)⁻¹ = grp.inv (α x) * α y
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc _ (α z), mul_inv_cancel, mul_one]

/-- Corollary (`\label{C-uni}`, `main.tex:286-288`): `(6)` implies unipotence. -/
theorem law6_isUnipotent {Q : Type*} [Nonempty Q] {B : Biquasigroup Q} (h6 : B.Law6) :
    B.IsUnipotent := by
  obtain ⟨grp, α, hcirc, hstar⟩ := (law6_iff_exists_group_bijection B).mp h6
  exact (Biquasigroup.isUnipotent_iff B).mpr ⟨grp.one,
    fun x ↦ by rw [hcirc x x]; exact @inv_mul_cancel Q grp (α x),
    fun x ↦ by rw [hstar x x]; exact @mul_inv_cancel Q grp x⟩

/-- Corollary (`main.tex:290-292`, part 1): under `(6)`, `∘` is commutative iff `*` is. -/
theorem law6_circ_comm_iff_star_comm {Q : Type*} [Nonempty Q] {B : Biquasigroup Q}
    (h6 : B.Law6) :
    (∀ x y : Q, B.circOp x y = B.circOp y x) ↔ (∀ x y : Q, B.starOp x y = B.starOp y x) :=
  let ⟨grp, α, hc, hs⟩ := (law6_iff_exists_group_bijection B).mp h6
  (@group_law6_comm_aux Q grp B α hc hs).1

/-- Corollary (`main.tex:290-292`, part 2): commutative `(6)` comes from a Boolean group. -/
theorem law6_boolean_group_of_comm {Q : Type*} [Nonempty Q] {B : Biquasigroup Q} (h6 : B.Law6)
    (hcomm : (∀ x y : Q, B.circOp x y = B.circOp y x) ∨
      (∀ x y : Q, B.starOp x y = B.starOp y x)) :
    ∃ (grp : CommGroup Q) (α : Equiv.Perm Q), (∀ x : Q, grp.mul x x = grp.one) ∧
      (∀ x y : Q, B.starOp x y = grp.mul x y) ∧ (∀ x y : Q, B.circOp x y = grp.mul (α x) (α y)) :=
  let ⟨grp, α, hc, hs⟩ := (law6_iff_exists_group_bijection B).mp h6
  (@group_law6_comm_aux Q grp B α hc hs).2 hcomm

/-- Combined statement of Corollary (`main.tex:290-292`). -/
theorem law6_comm_iff_and_boolean_group {Q : Type*} [Nonempty Q] {B : Biquasigroup Q}
    (h6 : B.Law6) :
    ((∀ x y : Q, B.circOp x y = B.circOp y x) ↔ (∀ x y : Q, B.starOp x y = B.starOp y x)) ∧
      (((∀ x y : Q, B.circOp x y = B.circOp y x) ∨
        (∀ x y : Q, B.starOp x y = B.starOp y x)) →
        ∃ (grp : CommGroup Q) (α : Equiv.Perm Q), (∀ x : Q, grp.mul x x = grp.one) ∧
          (∀ x y : Q, B.starOp x y = grp.mul x y) ∧
          (∀ x y : Q, B.circOp x y = grp.mul (α x) (α y))) :=
  ⟨law6_circ_comm_iff_star_comm h6, law6_boolean_group_of_comm h6⟩

private lemma add_comm_of_aut_neg {Q : Type*} [AddGroup Q] (β : AddAut Q)
    (hβ : ∀ v : Q, β v = -v) (x y : Q) : x + y = y + x :=
  neg_inj.mp ((neg_add_rev x y).trans (by rw [← hβ y, ← hβ x, ← β.map_add, hβ]))

private lemma law6_comm_formulas_iff {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q)
    (φ ψ α β : AddAut Q) (a b : Q) (hc : ∀ x y : Q, B.circOp x y = φ x + a + ψ y)
    (hs : ∀ x y : Q, B.starOp x y = α x + b + β y) (hα : ∀ u : Q, α u = u)
    (hba : b + β a = 0) (hβ : ∀ v : Q, β v = -v) (h6 : B.Law6) :
    ∃ (φ' : AddAut Q) (a' : Q), (∀ x y : Q, B.circOp x y = φ' x - φ' y + a') ∧
      (∀ x y : Q, B.starOp x y = x - y + a') := by
  have hb : b = a := eq_of_sub_eq_zero (by rw [sub_eq_add_neg, ← hβ a]; exact hba)
  have hψ : ∀ y : Q, ψ y = -(φ y) := fun y ↦ add_right_cancel (b := a) <| by
    have hy := (Biquasigroup.law6_iff B).mp h6 0 y 0
    rw [hs, hc, hc, hc, map_zero, zero_add] at hy; simp only [hα, hβ, hb] at hy
    exact (add_comm (ψ y) a).trans (hy.symm.trans (by abel))
  exact ⟨φ, a, fun x y ↦ by rw [hc, hψ]; abel, fun x y ↦ by rw [hs, hα, hβ, hb]; abel⟩

private lemma law6_of_comm_formulas {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q)
    (φ : AddAut Q) (a : Q) (hc : ∀ x y : Q, B.circOp x y = φ x - φ y + a)
    (hs : ∀ x y : Q, B.starOp x y = x - y + a) : B.Law6 :=
  (Biquasigroup.law6_iff B).mpr fun x y z ↦ by rw [hs, hc, hc, hc]; abel

/-- Proposition (`main.tex:294-304`): linear biquasigroup satisfying `(6)` iff `(Q, +)` is
commutative, `x ∘ y = φ x - φ y + a`, and `x * y = x - y + a`. -/
theorem law6_of_linearOver_iff {Q : Type*} [g : AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) :
    B.Law6 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (φ : AddAut Q) (a : Q),
      (∀ x y : Q, B.circOp x y = φ x - φ y + a) ∧ (∀ x y : Q, B.starOp x y = x - y + a) := by
  constructor
  · intro h6; obtain ⟨φ, ψ, α, β, a, b, hlin'⟩ := (Biquasigroup.linearOver_iff B).mp hlin
    obtain ⟨hc, hs⟩ := (Biquasigroup.isLinearOver_iff B φ ψ α β a b).mp hlin'
    have heq : ∀ x y z : Q, α (φ x) + α a + α (ψ z) + b + (β (φ y) + β a + β (ψ z)) =
        φ x + a + ψ y := fun x y z ↦ by
      have h := (Biquasigroup.law6_iff B).mp h6 x y z
      rw [hs, hc, hc, hc, map_add, map_add, map_add, map_add] at h
      simpa only [add_assoc] using h
    have hconst : α a + b + β a = a := by
      simpa only [map_zero, zero_add, add_zero] using heq 0 0 0
    have hα : ∀ u : Q, α u = u := fun u ↦ let ⟨x, hx⟩ := φ.surjective u; hx ▸ by
      have h := heq x 0 0; simp only [map_zero, zero_add, add_zero] at h
      rw [add_assoc (α (φ x)) (α a) b, add_assoc (α (φ x)) _ (β a), hconst] at h
      exact add_right_cancel h
    have hba : b + β a = 0 := add_left_cancel
      (by rw [add_assoc, hα a] at hconst; simpa only [add_zero] using hconst)
    have hβ : ∀ v : Q, β v = -v := fun v ↦ by
      obtain ⟨z, rfl⟩ := ψ.surjective v
      have hz := heq 0 0 z; simp only [map_zero, zero_add, add_zero, hα] at hz
      rw [← add_assoc (a + ψ z + b) (β a) (β (ψ z)), add_assoc (a + ψ z) b (β a), hba,
        add_zero, add_assoc] at hz
      exact eq_neg_of_add_eq_zero_right (add_left_cancel (hz.trans (add_zero a).symm))
    exact ⟨add_comm_of_aut_neg β hβ, @law6_comm_formulas_iff Q
      { g with add_comm := add_comm_of_aut_neg β hβ } B φ ψ α β a b hc hs hα hba hβ h6⟩
  · rintro ⟨hcomm, φ, a, hc, hs⟩
    exact @law6_of_comm_formulas Q { g with add_comm := hcomm } B φ a hc hs

/-- Corollary (`main.tex:305-307`): every linear biquasigroup satisfying `(6)` is unipotent. -/
theorem law6_isUnipotent_of_linearOver {Q : Type*} [g : AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) (h6 : B.Law6) : B.IsUnipotent := by
  obtain ⟨_, φ, a, hc, hs⟩ := (law6_of_linearOver_iff hlin).mp h6
  exact (Biquasigroup.isUnipotent_iff B).mpr
    ⟨a, fun x ↦ by rw [hc, sub_self, zero_add], fun x ↦ by rw [hs, sub_self, zero_add]⟩

/-! ### Section 2.7: Identity (7) -/

/-- Biquasigroup `(Q, ∘, *)` on an abelian group with `x ∘ y = y - x` and `x * y = x + y`. -/
def subAddBiquasigroup (Q : Type*) [AddCommGroup Q] : Biquasigroup Q :=
  Biquasigroup.ofLinear (AddEquiv.neg Q) (AddEquiv.refl Q) (AddEquiv.refl Q) (AddEquiv.refl Q) 0 0

@[simp, grind =]
theorem subAddBiquasigroup_circOp {Q : Type*} [AddCommGroup Q] (x y : Q) :
    (subAddBiquasigroup Q).circOp x y = y - x :=
  (Biquasigroup.ofLinear_circOp (AddEquiv.neg Q) (AddEquiv.refl Q) (AddEquiv.refl Q)
    (AddEquiv.refl Q) 0 0 x y).trans (by change -x + 0 + y = y - x; abel)

@[simp, grind =]
theorem subAddBiquasigroup_starOp {Q : Type*} [AddCommGroup Q] (x y : Q) :
    (subAddBiquasigroup Q).starOp x y = x + y :=
  (Biquasigroup.ofLinear_starOp (AddEquiv.neg Q) (AddEquiv.refl Q) (AddEquiv.refl Q)
    (AddEquiv.refl Q) 0 0 x y).trans (by change x + 0 + y = x + y; abel)

/-- Example (`main.tex:317`): `x ∘ y = y - x`, `x * y = x + y` properties. -/
theorem law7_sub_add_example {Q : Type*} [AddCommGroup Q] :
    ∃ B : Biquasigroup Q, (∀ x y : Q, B.circOp x y = y - x) ∧
      (∀ x y : Q, B.starOp x y = x + y) ∧ B.Law7 ∧ B.IsMedialOver ∧
      (∀ y : Q, B.circOp 0 y = y) ∧ (∀ y : Q, B.starOp 0 y = y) ∧
      (∀ x : Q, B.circOp x x = 0) ∧
      ((∃ q : Q, ∀ x : Q, B.starOp x x = q) ↔ (∀ x : Q, x + x = 0)) := by
  refine ⟨subAddBiquasigroup Q, subAddBiquasigroup_circOp, subAddBiquasigroup_starOp,
    (Biquasigroup.law7_iff _).mpr fun x y z ↦ by simp; abel,
    (Biquasigroup.isMedialOver_of_isLinearOver_iff
      (Biquasigroup.ofLinear_isLinearOver _ _ _ _ 0 0)).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun y ↦ by simp, fun y ↦ by simp, fun x ↦ by simp,
    ⟨fun ⟨q, hq⟩ x ↦ by
      simpa only [subAddBiquasigroup_starOp, zero_add] using (hq x).trans (hq 0).symm,
      fun h2 ↦ ⟨0, fun x ↦ by simp [h2 x]⟩⟩⟩

/-- Concrete witness on `ZMod 3` for Example (`main.tex:317`). -/
theorem exists_law7_medial_leftNeutral_circUnipotent :
    ∃ B : Biquasigroup (ZMod 3), B.Law7 ∧ B.IsMedialOver ∧
      (∃ e₁ : ZMod 3, ∀ y : ZMod 3, B.circOp e₁ y = y) ∧
      (∃ e₂ : ZMod 3, ∀ y : ZMod 3, B.starOp e₂ y = y) ∧
      (∃ q : ZMod 3, ∀ x : ZMod 3, B.circOp x x = q) ∧
      ¬ (∃ q : ZMod 3, ∀ x : ZMod 3, B.starOp x x = q) := by
  obtain ⟨B, _, _, h7, hmed, hc0, hs0, hcc, hss⟩ := law7_sub_add_example (Q := ZMod 3)
  refine ⟨B, h7, hmed, ⟨0, hc0⟩, ⟨0, hs0⟩, ⟨0, hcc⟩, ?_⟩
  rw [hss]; intro h2; have h1 := h2 1; revert h1; decide

private lemma transport_affine_to_addCommGroup {Q A : Type*} [AddCommGroup A]
    (B : Biquasigroup Q) (φ₀ ψ₀ : AddAut A) (z₀ : A)
    (hcomm₀ : ∀ a : A, φ₀ (ψ₀ a) = ψ₀ (φ₀ a))
    (e : @MulEquiv Q (Quasigroup.Affine A φ₀ ψ₀ z₀) B.circ.toMul _) :
    ∃ (grp : AddCommGroup Q) (φ ψ : @AddAut Q grp.toAdd) (a : Q),
      (∀ x : Q, φ (ψ x) = ψ (φ x)) ∧
        (∀ x y : Q, B.circOp x y = grp.add (φ x) (grp.add (ψ y) a)) := by
  let eqv : Q ≃ A := (@MulEquiv.toEquiv Q (Quasigroup.Affine A φ₀ ψ₀ z₀) B.circ.toMul _ e).trans
    (Quasigroup.Affine.equiv A φ₀ ψ₀ z₀)
  let grp : AddCommGroup Q := eqv.addCommGroup
  let eadd : @AddEquiv Q A grp.toAdd _ :=
    { toEquiv := eqv, map_add' _ _ := eqv.apply_symm_apply _ }
  refine ⟨grp, (eadd.trans φ₀).trans eadd.symm, (eadd.trans ψ₀).trans eadd.symm,
    eadd.symm z₀, fun x ↦ ?_, fun x y ↦ ?_⟩
  · change eadd.symm (φ₀ (eadd (eadd.symm (ψ₀ (eadd x))))) =
      eadd.symm (ψ₀ (eadd (eadd.symm (φ₀ (eadd x)))))
    simp only [AddEquiv.apply_symm_apply, hcomm₀]
  · have hv := congrArg Quasigroup.Affine.val
      (@MulEquiv.map_mul Q (Quasigroup.Affine A φ₀ ψ₀ z₀) B.circ.toMul _ e x y)
    rw [Quasigroup.Affine.val_mul, add_assoc] at hv
    have heqv : eadd (B.circOp x y) = φ₀ (eadd x) + (ψ₀ (eadd y) + z₀) := hv
    have hres := congrArg eadd.symm heqv
    rwa [eadd.symm_apply_apply, eadd.symm.map_add, eadd.symm.map_add] at hres

private lemma law7_of_affine_circ_star_idem {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q)
    (h7 : B.Law7) (hidem : ∀ x : Q, B.starOp x x = x) (φ ψ : AddAut Q) (a : Q)
    (hcomm : ∀ x : Q, φ (ψ x) = ψ (φ x)) (hcirc : ∀ x y : Q, B.circOp x y = φ x + (ψ y + a)) :
    @Quasigroup.IsMedial Q B.star.toMul ∧
      (∀ x : Q, φ x + (φ (ψ x) + ψ x) = 0) ∧ (∀ x : Q, φ (φ x) = φ x + x) ∧
      (∀ x y : Q, B.circOp x y = φ x + ψ y) ∧ (∀ x y : Q, B.starOp x y = φ (φ x) - φ y) := by
  rw [Biquasigroup.law7_iff] at h7
  have hstar_raw : ∀ x y : Q, B.starOp x y = φ (φ x) + φ (ψ y) + ψ y + φ a + a := fun x y ↦
    (h7 x y y).symm.trans (by rw [hidem y, hcirc, hcirc, map_add, map_add]; abel)
  have h7eq : ∀ x y z : Q,
      φ (ψ z) + ψ (φ (φ y)) + ψ (φ (ψ z)) + ψ (ψ z) + ψ (φ a + a) = φ (ψ y) + ψ y :=
    fun x y z ↦ add_left_cancel (a := φ (φ x) + φ a + a) <| by
      have h := h7 x y z; rw [hcirc, hstar_raw, hcirc, hstar_raw] at h; simp only [map_add] at h ⊢
      exact (by abel : _ = _).trans (h.trans (by abel))
  have ha0 : φ a + a = 0 := ψ.injective (by simpa only [map_zero, zero_add] using h7eq 0 0 0)
  have h0 : ∀ u : Q, φ u + (φ (ψ u) + ψ u) = 0 := fun u ↦ by
    obtain ⟨z, rfl⟩ := ψ.surjective u; have hz := h7eq 0 0 z
    simp only [map_zero, ha0, add_zero] at hz; rwa [← hcomm (ψ z), add_assoc] at hz
  have hsq : ∀ u : Q, φ (φ u) = φ u + u := fun u ↦ by
    obtain ⟨y, rfl⟩ := ψ.surjective u; have hy := h7eq 0 y 0
    simp only [map_zero, zero_add, ha0, add_zero] at hy
    rw [← hcomm (φ y), ← hcomm y] at hy; exact hy
  have ha : a = 0 := by
    have h1 := congrArg φ ha0; rw [map_add, map_zero, hsq a] at h1
    have h2 : (φ a + a) + φ a = 0 := by abel_nf at h1 ⊢; exact h1
    rw [ha0, zero_add] at h2; simpa [h2] using ha0
  have hstar' : ∀ x y : Q, B.starOp x y = φ (φ x) - φ y := fun x y ↦ by
    have hsub := eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using h0 y)
    rw [hstar_raw, ha, map_zero, add_zero, add_zero, add_assoc, hsub, ← sub_eq_add_neg]
  have haff : @Quasigroup.IsAffineOp Q B.star.toMul _ (φ.trans φ) (φ.trans (AddEquiv.neg Q)) 0 :=
    fun x y ↦ by change B.starOp x y = φ (φ x) + -(φ y) + 0; rw [hstar']; abel
  exact ⟨(@Quasigroup.isAffineOp_isMedial_iff Q B.star.toMul _ _ _ 0 haff).mpr
    fun x ↦ by change φ (φ (-(φ x))) = -(φ (φ (φ x))); simp only [map_neg],
    h0, hsq, fun x y ↦ by rw [hcirc, ha, add_zero], hstar'⟩

/-- Proposition (`main.tex:323-325`): if `(Q, ∘, *)` satisfies `(7)`, `∘` is medial, and `*` is
idempotent, then `*` is medial and both operations come from commuting automorphisms `φ, ψ`. -/
theorem law7_of_circ_medial_star_idempotent {Q : Type*} [Nonempty Q] {B : Biquasigroup Q}
    (h7 : B.Law7) (hmed : @Quasigroup.IsMedial Q B.circ.toMul)
    (hidem : ∀ x : Q, B.starOp x x = x) :
    @Quasigroup.IsMedial Q B.star.toMul ∧
      ∃ (grp : AddCommGroup Q) (φ ψ : @AddAut Q grp.toAdd), (∀ x : Q, φ (ψ x) = ψ (φ x)) ∧
        (∀ x : Q, grp.add (φ x) (grp.add (φ (ψ x)) (ψ x)) = grp.zero) ∧
        (∀ x : Q, φ (φ x) = grp.add (φ x) x) ∧
        (∀ x y : Q, B.circOp x y = grp.add (φ x) (ψ y)) ∧
        (∀ x y : Q, B.starOp x y = grp.sub (φ (φ x)) (φ y)) := by
  obtain ⟨A, grpA, φ₀, ψ₀, z₀, hcomm₀, ⟨e⟩⟩ := @Quasigroup.exists_affine_of_medial Q B.circ
    ((@Quasigroup.isMedial_iff_medial Q B.circ).mp hmed) ‹Nonempty Q›
  obtain ⟨grp, φ, ψ, a, hcomm, hcirc⟩ :=
    @transport_affine_to_addCommGroup Q A grpA B φ₀ ψ₀ z₀ hcomm₀ e
  exact let r := @law7_of_affine_circ_star_idem Q grp B h7 hidem φ ψ a hcomm hcirc
    ⟨r.1, grp, φ, ψ, hcomm, r.2⟩

/-- Proposition (`\label{P71}`, `main.tex:328-332`): commuting automorphisms `φ, ψ` with
`φ + φ ∘ ψ + ψ = 0` and `φ² = φ + id` induce a medial biquasigroup satisfying `(7)`. -/
theorem law7_of_commuting_auts {Q : Type*} [AddCommGroup Q] (φ ψ : AddAut Q)
    (hcomm : ∀ x : Q, φ (ψ x) = ψ (φ x)) (h0 : ∀ x : Q, φ x + φ (ψ x) + ψ x = 0)
    (hsq : ∀ x : Q, φ (φ x) = φ x + x) :
    ∃ B : Biquasigroup Q, (∀ x y : Q, B.circOp x y = φ x + ψ y) ∧
      (∀ x y : Q, B.starOp x y = φ (φ x) - φ y) ∧ B.IsMedialOver ∧ B.Law7 := by
  let B := Biquasigroup.ofLinear φ ψ (φ.trans φ) (φ.trans (AddEquiv.neg Q)) 0 0
  have hc : ∀ x y : Q, B.circOp x y = φ x + ψ y := fun x y ↦ by
    rw [Biquasigroup.ofLinear_circOp]; abel
  have hs : ∀ x y : Q, B.starOp x y = φ (φ x) - φ y := fun x y ↦ by
    rw [Biquasigroup.ofLinear_starOp]; change φ (φ x) + 0 + -(φ y) = φ (φ x) - φ y; abel
  refine ⟨B, hc, hs, (Biquasigroup.isMedialOver_of_isLinearOver_iff
      (Biquasigroup.ofLinear_isLinearOver _ _ _ _ 0 0)).mpr ⟨hcomm, fun x ↦ by
      change φ (φ (-(φ x))) = -(φ (φ (φ x))); simp only [map_neg]⟩, ?_⟩
  rw [Biquasigroup.law7_iff]; intro x y z; rw [hc, hc, hs, hs]
  have hsub : φ (φ (ψ y)) = -φ y :=
    (hsq (ψ y)).trans (eq_neg_of_add_eq_zero_right (by simpa only [add_assoc] using h0 y))
  have hcomm2 : ψ (φ (φ y)) = φ (φ (ψ y)) := by rw [← hcomm (φ y), ← hcomm y]
  rw [map_add, map_sub, hcomm z, hcomm2, hsub]; abel

private lemma law7_of_idempotent_aut_aux {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q)
    (φ : AddAut Q) (hsq : ∀ x : Q, φ (φ x) = φ x + x)
    (hcirc : ∀ x y : Q, B.circOp x y = φ x + (y - φ y))
    (hstar : ∀ x y : Q, B.starOp x y = φ (φ x) - φ y) :
    B.IsIdempotent ∧ B.IsMedialOver ∧ B.Law7 := by
  let ψ : AddAut Q :=
    { toFun x := x - φ x, invFun y := -(φ y)
      left_inv x := by change -(φ (x - φ x)) = x; rw [map_sub, hsq]; abel
      right_inv y := by change -(φ y) - φ (-(φ y)) = y; rw [map_neg, hsq]; abel
      map_add' x y := by rw [map_add]; abel }
  have hlin : B.IsLinearOver φ ψ (φ.trans φ) (φ.trans (AddEquiv.neg Q)) 0 0 :=
    (Biquasigroup.isLinearOver_iff B _ _ _ _ _ _).mpr
      ⟨fun x y ↦ by change B.circOp x y = φ x + 0 + (y - φ y); rw [hcirc]; abel,
       fun x y ↦ by change B.starOp x y = φ (φ x) + 0 + -(φ y); rw [hstar]; abel⟩
  refine ⟨(Biquasigroup.isIdempotent_iff B).mpr
      ⟨fun x ↦ by rw [hcirc]; abel, fun x ↦ by rw [hstar, hsq]; abel⟩,
    (Biquasigroup.isMedialOver_of_isLinearOver_iff hlin).mpr
      ⟨fun x ↦ by change φ (x - φ x) = φ x - φ (φ x); rw [map_sub],
       fun x ↦ by change φ (φ (-(φ x))) = -(φ (φ (φ x))); simp only [map_neg]⟩,
    (Biquasigroup.law7_iff B).mpr fun x y z ↦ by
      rw [hcirc, hcirc, hstar, hstar, map_add, map_sub, hsq z, map_sub, hsq (φ y), hsq z]; abel⟩

private lemma idempotent_sub_extract {Q : Type*} [AddCommGroup Q] (ψ φ : AddAut Q)
    (hc : ∀ y : Q, φ y + ψ y = y) (y : Q) : ψ y = y - φ y := eq_sub_of_add_eq' (hc y)

/-- Corollary (`\label{C70}`, `main.tex:336-337`): idempotent medial `(7)` characterization. -/
theorem law7_of_idempotent_medial_iff {Q : Type*} [Nonempty Q] (B : Biquasigroup Q) :
    B.IsIdempotent ∧ B.IsMedial ∧ B.Law7 ↔
      ∃ (grp : AddCommGroup Q) (φ : @AddAut Q grp.toAdd),
        (∀ x : Q, φ (φ x) = grp.add (φ x) x) ∧
          (∀ x y : Q, B.circOp x y = grp.add (φ x) (grp.sub y (φ y))) ∧
          (∀ x y : Q, B.starOp x y = grp.sub (φ (φ x)) (φ y)) := by
  constructor
  · rintro ⟨hidem, hmed, h7⟩; rw [Biquasigroup.isIdempotent_iff] at hidem
    obtain ⟨grp₀, hm₀⟩ := (Biquasigroup.isMedial_iff B).mp hmed
    rw [Biquasigroup.isMedialOver_iff] at hm₀
    obtain ⟨_, grp, φ, ψ, _, _, hsq, hcirc, hstar⟩ :=
      law7_of_circ_medial_star_idempotent h7 hm₀.1 hidem.2
    have hψ : ∀ y : Q, ψ y = grp.sub y (φ y) :=
      @idempotent_sub_extract Q grp ψ φ (fun y ↦ (hcirc y y).symm.trans (hidem.1 y))
    exact ⟨grp, φ, hsq, fun x y ↦ by rw [hcirc x y, hψ y], hstar⟩
  · rintro ⟨grp, φ, hsq, hcirc, hstar⟩
    obtain ⟨hidem, hmedOver, h7⟩ := @law7_of_idempotent_aut_aux Q grp B φ hsq hcirc hstar
    exact ⟨hidem, (Biquasigroup.isMedial_iff B).mpr ⟨grp, hmedOver⟩, h7⟩

private lemma law7_of_medialOver_iff {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q) :
    B.IsMedialOver ∧ B.Law7 ↔
      ∃ (φ ψ : AddAut Q) (c d : Q), (∀ x : Q, φ (ψ x) = ψ (φ x)) ∧
        (∀ x : Q, φ (ψ x) + x = 0) ∧ φ c + (ψ d + c) = d ∧
        (∀ x y : Q, B.circOp x y = φ x + (ψ y + c)) ∧
        (∀ x y : Q, B.starOp x y = φ (φ x) + (-(φ y) + d)) := by
  constructor
  · rintro ⟨hmed, h7⟩
    obtain ⟨φ, ψ, α, β, c, d, hlin'⟩ :=
      (Biquasigroup.linearOver_iff B).mp ((Biquasigroup.isMedialOver_iff B).mp hmed).2.2
    have hcomm := ((Biquasigroup.isMedialOver_of_isLinearOver_iff hlin').mp hmed).1
    obtain ⟨hc, hs⟩ := (Biquasigroup.isLinearOver_iff B φ ψ α β c d).mp hlin'
    rw [Biquasigroup.law7_iff] at h7
    have hc' : ∀ x y : Q, B.circOp x y = φ x + (ψ y + c) := fun x y ↦ by rw [hc]; abel
    have hs' : ∀ x y : Q, B.starOp x y = α x + (β y + d) := fun x y ↦ by rw [hs]; abel
    have hcd : φ c + (ψ d + c) = d := by simpa only [hc', hs', map_zero, zero_add] using h7 0 0 0
    have hα : ∀ x : Q, α x = φ (φ x) := fun x ↦ add_right_cancel (b := d) <| by
      have hx := h7 x 0 0; simp only [hc', hs', map_zero, zero_add, map_add] at hx
      rw [← hx]; exact (by abel : _ = φ (φ x) + (φ c + (ψ d + c))).trans (by rw [hcd])
    have hβ : ∀ y : Q, β y = ψ (α y) := fun y ↦ add_right_cancel (b := d) <| by
      have hy := h7 0 y 0; simp only [hc', hs', map_zero, zero_add, map_add] at hy
      rw [← hy]; exact (by abel : _ = ψ (α y) + (φ c + (ψ d + c))).trans (by rw [hcd])
    have hinv : ∀ z : Q, φ (ψ z) + z = 0 := fun z ↦ by
      have hz := h7 0 0 z; simp only [hc', hs', map_zero, zero_add, map_add] at hz
      have h1 : φ (ψ z) + ψ (β z) + (φ c + (ψ d + c)) = d := (by abel : _ = _).trans hz
      rw [hcd] at h1
      have hz0 : φ (ψ z) + ψ (ψ (φ (φ z))) = 0 := by
        have := add_right_cancel (h1.trans (zero_add d).symm); rwa [hβ z, hα z] at this
      rw [show ψ (ψ (φ (φ z))) = φ (ψ (φ (ψ z))) by
        rw [← hcomm (φ z), ← hcomm z, ← hcomm (φ (ψ z))], ← map_add φ, ← map_add ψ] at hz0
      exact add_comm z (φ (ψ z)) ▸ ψ.injective
        ((φ.injective (hz0.trans (map_zero φ).symm)).trans (map_zero ψ).symm)
    have hβ' : ∀ y : Q, β y = -(φ y) := fun y ↦ by
      rw [hβ y, hα y, ← hcomm (φ y), ← hcomm y, eq_neg_of_add_eq_zero_left (hinv y), map_neg]
    exact ⟨φ, ψ, c, d, hcomm, hinv, hcd, hc', fun x y ↦ by rw [hs', hα x, hβ' y]⟩
  · rintro ⟨φ, ψ, c, d, hcomm, hinv, hcd, hc, hs⟩
    have hlin : B.IsLinearOver φ ψ (φ.trans φ) (φ.trans (AddEquiv.neg Q)) c d :=
      (Biquasigroup.isLinearOver_iff B _ _ _ _ _ _).mpr ⟨fun x y ↦ by rw [hc]; abel,
        fun x y ↦ by rw [hs]; change φ (φ x) + (-(φ y) + d) = φ (φ x) + d + -(φ y); abel⟩
    refine ⟨(Biquasigroup.isMedialOver_of_isLinearOver_iff hlin).mpr ⟨hcomm, fun x ↦ by
      change φ (φ (-(φ x))) = -(φ (φ (φ x))); simp only [map_neg]⟩,
      (Biquasigroup.law7_iff B).mpr fun x y z ↦ ?_⟩
    simp only [hc, hs, map_add, map_neg]
    rw [hcomm z, show ψ (φ (φ y)) = φ (φ (ψ y)) by rw [← hcomm (φ y), ← hcomm y],
      eq_neg_of_add_eq_zero_left (hinv y), map_neg]
    exact (by abel : _ = φ (φ x) + (-(φ y) + (φ c + (ψ d + c)))).trans (by rw [hcd])

/-- Proposition (`main.tex:348-350`): characterization of medial biquasigroups satisfying
identity `(7)`. -/
theorem law7_of_medial_iff {Q : Type*} (B : Biquasigroup Q) :
    B.IsMedial ∧ B.Law7 ↔
      ∃ (grp : AddCommGroup Q) (φ ψ : @AddAut Q grp.toAdd) (c d : Q),
        (∀ x : Q, φ (ψ x) = ψ (φ x)) ∧ (∀ x : Q, grp.add (φ (ψ x)) x = grp.zero) ∧
          grp.add (φ c) (grp.add (ψ d) c) = d ∧
          (∀ x y : Q, B.circOp x y = grp.add (φ x) (grp.add (ψ y) c)) ∧
          (∀ x y : Q, B.starOp x y = grp.add (φ (φ x)) (grp.add (grp.neg (φ y)) d)) :=
  ⟨fun ⟨hm, h7⟩ ↦ let ⟨grp, hmo⟩ := (Biquasigroup.isMedial_iff B).mp hm
    ⟨grp, (@law7_of_medialOver_iff Q grp B).mp ⟨hmo, h7⟩⟩,
   fun ⟨grp, φ, ψ, c, d, r⟩ ↦
    let ⟨hmo, h7⟩ := (@law7_of_medialOver_iff Q grp B).mpr ⟨φ, ψ, c, d, r⟩
    ⟨(Biquasigroup.isMedial_iff B).mpr ⟨grp, hmo⟩, h7⟩⟩

private lemma zmod_isUnit_of_mul_add_one {n : ℕ} {a b : ZMod n} (hab : a * b + 1 = 0) :
    IsUnit a ∧ IsUnit b :=
  ⟨IsUnit.of_mul_eq_one (-b) ((by ring : a * -b = -(a * b + 1) + 1).trans (by rw [hab]; ring)),
   IsUnit.of_mul_eq_one (-a) ((by ring : b * -a = -(a * b + 1) + 1).trans (by rw [hab]; ring))⟩

private lemma zmod_mulLeft_apply {n : ℕ} {a : ZMod n} (ha : IsUnit a) (x : ZMod n) :
    (AddAut.mulLeft ha.unit).toAdd x = a * x := by
  change (ha.unit : ZMod n) * x = a * x; rw [IsUnit.unit_spec]

/-- Proposition (`main.tex:352-354`): medial biquasigroups on `ZMod n` satisfying `(7)`. -/
theorem law7_zmod_medial_iff {n : ℕ} (B : Biquasigroup (ZMod n)) :
    B.IsMedialOver ∧ B.Law7 ↔ ∃ a b c d : ZMod n, a * b + 1 = 0 ∧
      a * c + b * d + c = d ∧ (∀ x y : ZMod n, B.circOp x y = a * x + b * y + c) ∧
      (∀ x y : ZMod n, B.starOp x y = a ^ 2 * x - a * y + d) := by
  rw [law7_of_medialOver_iff B]
  constructor
  · rintro ⟨φ, ψ, c, d, _, hinv, hcd, hc, hs⟩
    obtain ⟨u₁, hu₁⟩ := Biquasigroup.zmod_addAut_eq_mul n φ
    obtain ⟨u₂, hu₂⟩ := Biquasigroup.zmod_addAut_eq_mul n ψ
    refine ⟨(u₁ : ZMod n), (u₂ : ZMod n), c, d,
      by have h1 := hinv 1; rw [hu₁, hu₂, mul_one] at h1; exact h1,
      by rw [hu₁, hu₂] at hcd; exact (by ring : _ = _ + (_ + _)).trans hcd,
      fun x y ↦ by rw [hc, hu₁, hu₂]; ring, fun x y ↦ by simp only [hs, hu₁]; ring⟩
  · rintro ⟨a, b, c, d, hab, hcd, hc, hs⟩
    obtain ⟨ha, hb⟩ := zmod_isUnit_of_mul_add_one hab
    refine ⟨(AddAut.mulLeft ha.unit).toAdd, (AddAut.mulLeft hb.unit).toAdd, c, d,
      fun x ↦ by simp only [zmod_mulLeft_apply]; ring,
      fun x ↦ by simp only [zmod_mulLeft_apply]
                 exact (by ring : _ = (a * b + 1) * x).trans (by rw [hab, zero_mul]),
      by simp only [zmod_mulLeft_apply]; exact (by ring : _ = a * c + b * d + c).trans hcd,
      fun x y ↦ by rw [hc, zmod_mulLeft_apply, zmod_mulLeft_apply]; ring,
      fun x y ↦ by simp only [hs, zmod_mulLeft_apply]; ring⟩

/-- Corollary (`\label{C71}`, `main.tex:341`): idempotent medial biquasigroups on `ZMod n`
satisfying `(7)`. -/
theorem law7_zmod_idempotent_medial_iff {n : ℕ} (B : Biquasigroup (ZMod n)) :
    B.IsIdempotent ∧ B.IsMedialOver ∧ B.Law7 ↔ ∃ a : ZMod n, a ^ 2 - a = 1 ∧
      (∀ x y : ZMod n, B.circOp x y = a * x + (1 - a) * y) ∧
      (∀ x y : ZMod n, B.starOp x y = a ^ 2 * x + (1 - a ^ 2) * y) := by
  constructor
  · rintro ⟨hidem, hmed, h7⟩; rw [Biquasigroup.isIdempotent_iff] at hidem
    obtain ⟨a, b, c, d, hab, _, hc, hs⟩ := (law7_zmod_medial_iff B).mp ⟨hmed, h7⟩
    have hc0 : c = 0 := by simpa only [hc, mul_zero, zero_add] using hidem.1 0
    have hd0 : d = 0 := by simpa only [hs, mul_zero, sub_zero, zero_add] using hidem.2 0
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' <| by
      have h := hidem.1 1; rw [hc, hc0, add_zero, mul_one, mul_one] at h; exact h
    have hsq : a ^ 2 - a = 1 := (by ring : a ^ 2 - a = 1 - (a * (1 - a) + 1)).trans
      ((congrArg (1 - ·) (hb_eq ▸ hab)).trans (sub_zero 1))
    have h1a : 1 - a ^ 2 = -a := (congrArg (· - a ^ 2) hsq.symm).trans (by ring)
    exact ⟨a, hsq, fun x y ↦ by rw [hc, hb_eq, hc0, add_zero],
      fun x y ↦ by rw [hs, hd0, add_zero, h1a]; ring⟩
  · rintro ⟨a, hsq, hc, hs⟩
    have h1a : 1 - a ^ 2 = -a := (congrArg (· - a ^ 2) hsq.symm).trans (by ring)
    have hmed7 := (law7_zmod_medial_iff B).mpr
      ⟨a, 1 - a, 0, 0, (congrArg (a * (1 - a) + ·) hsq.symm).trans (by ring), by ring,
       fun x y ↦ by rw [hc, add_zero], fun x y ↦ by rw [hs, add_zero, h1a]; ring⟩
    exact ⟨(Biquasigroup.isIdempotent_iff B).mpr
      ⟨fun x ↦ by rw [hc]; ring, fun x ↦ by rw [hs]; ring⟩, hmed7.1, hmed7.2⟩

private lemma law7_zmod_explicit_builder {n : ℕ} (c : ZMod n) (hsq : c ^ 2 - c = 1) :
    ∃ B : Biquasigroup (ZMod n), (∀ x y : ZMod n, B.circOp x y = c * x + (1 - c) * y) ∧
      (∀ x y : ZMod n, B.starOp x y = c ^ 2 * x + (1 - c ^ 2) * y) ∧
      B.IsIdempotent ∧ B.IsMedialOver ∧ B.Law7 := by
  obtain ⟨hc, h1c⟩ := zmod_isUnit_of_mul_add_one
    ((congrArg (c * (1 - c) + ·) hsq.symm).trans (by ring))
  have h1c2 : IsUnit (1 - c ^ 2) :=
    (show 1 - c ^ 2 = -c from (congrArg (· - c ^ 2) hsq.symm).trans (by ring)) ▸ hc.neg
  let B := Biquasigroup.ofZMod c (1 - c) 0 (c ^ 2) (1 - c ^ 2) 0 hc h1c (hc.pow 2) h1c2
  have hcirc : ∀ x y, B.circOp x y = c * x + (1 - c) * y :=
    fun x y ↦ by rw [Biquasigroup.ofZMod_circOp, add_zero]
  have hstar : ∀ x y, B.starOp x y = c ^ 2 * x + (1 - c ^ 2) * y :=
    fun x y ↦ by rw [Biquasigroup.ofZMod_starOp, add_zero]
  exact ⟨B, hcirc, hstar, (law7_zmod_idempotent_medial_iff B).mpr ⟨c, hsq, hcirc, hstar⟩⟩

/-- Corollary (`\label{C72}`, `main.tex:344-345`): explicit idempotent medial families of order
`a ^ 2 - a - 1` for `a ≥ 3`. -/
theorem law7_zmod_explicit_family (a : ℕ) (ha : 3 ≤ a) :
    let n := a ^ 2 - a - 1
    have : NeZero n := ⟨by have : 3 * a ≤ a ^ 2 := (sq a).symm ▸ Nat.mul_le_mul_right a ha; omega⟩
    Fintype.card (ZMod n) = a ^ 2 - a - 1 ∧
      (∃ B₁ : Biquasigroup (ZMod n),
        (∀ x y : ZMod n, B₁.circOp x y = (a : ZMod n) * x + (1 - (a : ZMod n)) * y) ∧
        (∀ x y : ZMod n, B₁.starOp x y = ((a + 1 : ℕ) : ZMod n) * x - (a : ZMod n) * y) ∧
        B₁.IsIdempotent ∧ B₁.IsMedialOver ∧ B₁.Law7) ∧
      (∃ B₂ : Biquasigroup (ZMod n),
        (∀ x y : ZMod n, B₂.circOp x y = (1 - (a : ZMod n)) * x + (a : ZMod n) * y) ∧
        (∀ x y : ZMod n, B₂.starOp x y = ((2 : ZMod n) - a) * x + ((a : ZMod n) - 1) * y) ∧
        B₂.IsIdempotent ∧ B₂.IsMedialOver ∧ B₂.Law7) := by
  intro n instNe
  have ha2_eq : (a : ZMod n) ^ 2 - (a : ZMod n) = 1 := by
    have : 3 * a ≤ a ^ 2 := (sq a).symm ▸ Nat.mul_le_mul_right a ha
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod n)) (show a ^ 2 = n + a + 1 by omega)
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add] at hcast
    exact (congrArg (· - (a : ZMod n)) hcast).trans (by ring)
  obtain ⟨B₁, hB₁c, hB₁s, hB₁i, hB₁m, hB₁l⟩ := law7_zmod_explicit_builder (a : ZMod n) ha2_eq
  have h1a_sq : (1 - (a : ZMod n)) ^ 2 - (1 - (a : ZMod n)) = 1 :=
    (by ring : _ = (a : ZMod n) ^ 2 - a).trans ha2_eq
  obtain ⟨B₂, hB₂c, hB₂s, hB₂i, hB₂m, hB₂l⟩ :=
    law7_zmod_explicit_builder (1 - (a : ZMod n)) h1a_sq
  have ha2_1 : (a : ZMod n) ^ 2 = (a : ZMod n) + 1 :=
    (by ring : _ = ((a : ZMod n) ^ 2 - a) + a).trans (by rw [ha2_eq]; ring)
  have h1a2 : (1 - (a : ZMod n)) ^ 2 = (2 : ZMod n) - a :=
    (by ring : _ = 1 - 2 * (a : ZMod n) + a ^ 2).trans (by rw [ha2_1]; ring)
  refine ⟨ZMod.card n,
    ⟨B₁, hB₁c, fun x y ↦ by rw [hB₁s, ha2_1]; push_cast; ring, hB₁i, hB₁m, hB₁l⟩,
    ⟨B₂, fun x y ↦ by rw [hB₂c]; ring, fun x y ↦ by rw [hB₂s, h1a2]; ring, hB₂i, hB₂m, hB₂l⟩⟩

private lemma law7_of_comm_formulas {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q)
    (φ ψ : AddAut Q) (a b : Q) (h0 : ∀ x : Q, φ (ψ x) + ψ (ψ (φ (φ x))) = 0)
    (hab : φ a + a + ψ b = b) (hc : ∀ x y : Q, B.circOp x y = φ x + ψ y + a)
    (hs : ∀ x y : Q, B.starOp x y = φ (φ x) + ψ (φ (φ y)) + b) : B.Law7 :=
  (Biquasigroup.law7_iff B).mpr fun x y z ↦ by
    rw [hc, hc, hs, hs]; simp only [map_add]
    exact (by abel : _ = φ (φ x) + ψ (φ (φ y)) + (φ (ψ z) + ψ (ψ (φ (φ z)))) +
      (φ a + a + ψ b)).trans (by rw [h0 z, hab, add_zero])

/-- Theorem 2.7 (`\label{T27}`, `main.tex:357-371`): linear biquasigroups satisfying `(7)`. -/
theorem law7_of_linearOver_iff {Q : Type*} [g : AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) :
    B.Law7 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (φ ψ : AddAut Q) (a b : Q),
      (∀ x : Q, φ (ψ x) + ψ (ψ (φ (φ x))) = 0) ∧ φ a + a + ψ b = b ∧
        (∀ x y : Q, B.circOp x y = φ x + ψ y + a) ∧
        (∀ x y : Q, B.starOp x y = φ (φ x) + ψ (φ (φ y)) + b) := by
  constructor
  · intro h7; obtain ⟨φ, ψ, α, β, a, b, hlin'⟩ := (Biquasigroup.linearOver_iff B).mp hlin
    obtain ⟨hc, hs⟩ := (Biquasigroup.isLinearOver_iff B φ ψ α β a b).mp hlin'
    have heq : ∀ x y z : Q,
        φ (φ x) + φ a + φ (ψ z) + a + (ψ (α y) + ψ b + ψ (β z)) = α x + b + β y := fun x y z ↦ by
      have h := (Biquasigroup.law7_iff B).mp h7 x y z
      rw [hc, hc, hs, hs, map_add, map_add, map_add, map_add] at h
      simpa only [add_assoc] using h
    have hab : φ a + a + ψ b = b := by simpa only [map_zero, zero_add, add_zero] using heq 0 0 0
    have hα : ∀ x : Q, α x = φ (φ x) := fun x ↦ by
      have hx := heq x 0 0; simp only [map_zero, zero_add, add_zero] at hx
      rw [add_assoc (φ (φ x)) (φ a) a, add_assoc (φ (φ x)) _ (ψ b), hab] at hx
      exact (add_right_cancel hx).symm
    have hψα : ∀ y : Q, ψ (α y) + ψ b = ψ b + β y := fun y ↦ add_left_cancel (a := φ a + a) <| by
      have hy := heq 0 y 0; simp only [map_zero, zero_add, add_zero] at hy
      calc (φ a + a) + (ψ (α y) + ψ b) = b + β y := by simpa only [add_assoc] using hy
        _ = (φ a + a) + (ψ b + β y) :=
          (by rw [← add_assoc, hab] : (φ a + a) + (ψ b + β y) = b + β y).symm
    have hmid : ∀ v z : Q, φ (ψ z) + v + ψ (β z) = v := fun v z ↦ by
      let y := β.symm (-(a + ψ b) + v)
      have hv : a + ψ b + β y = v := by
        rw [β.apply_symm_apply, ← add_assoc, add_neg_cancel, zero_add]
      have hz := heq 0 y z; simp only [map_zero, zero_add] at hz
      have hz1 : φ a + (φ (ψ z) + a + (ψ (α y) + ψ b) + ψ (β z)) = φ a + (a + ψ b + β y) :=
        (by simpa only [add_assoc] using hz : _ = b + β y).trans
          (by rw [← add_assoc (φ a), ← add_assoc (φ a) a (ψ b), hab] :
            φ a + (a + ψ b + β y) = b + β y).symm
      have hz2 := add_left_cancel hz1; rw [hψα y] at hz2
      rwa [add_assoc (φ (ψ z)) a (ψ b + β y), ← add_assoc a (ψ b) (β y), hv] at hz2
    have h0 : ∀ z : Q, φ (ψ z) + ψ (β z) = 0 := fun z ↦ by simpa only [add_zero] using hmid 0 z
    have hcomm : ∀ x y : Q, x + y = y + x := fun x y ↦ by
      obtain ⟨z, rfl⟩ := φ.surjective x; obtain ⟨w, rfl⟩ := ψ.surjective z
      have hy := congrArg (· + φ (ψ w)) (hmid y w); rw [eq_neg_of_add_eq_zero_right (h0 w)] at hy
      simpa only [add_assoc, neg_add_cancel, add_zero] using hy
    have hβ : ∀ y : Q, β y = ψ (α y) := fun y ↦ by
      have hsub := congrArg (· - ψ b) (hψα y)
      rwa [add_sub_cancel_right, hcomm (ψ b) (β y), add_sub_cancel_right, eq_comm] at hsub
    exact ⟨hcomm, φ, ψ, a, b, fun x ↦ by have h := h0 x; rwa [hβ x, hα x] at h, hab,
      fun x y ↦ by rw [hc, add_assoc, hcomm a (ψ y), ← add_assoc],
      fun x y ↦ by rw [hs, hα x, hβ y, hα y, add_assoc, hcomm b _, ← add_assoc]⟩
  · rintro ⟨hcomm, φ, ψ, a, b, h0, hab, hc, hs⟩
    exact @law7_of_comm_formulas Q { g with add_comm := hcomm } B φ ψ a b h0 hab hc hs

/-- Separating witness (`T27` vs Proposition `348`) on `ZMod 7 × ZMod 7`. -/
theorem exists_linear_law7_nonMedial :
    ∃ B : Biquasigroup (ZMod 7 × ZMod 7),
      B.LinearOver ∧ B.Law7 ∧ ¬ B.IsMedialOver ∧ ¬ B.IsMedial := by
  have hmod : ∀ u v : ZMod 7, u + 7 * v = u :=
    fun u v ↦ by rw [show (7 : ZMod 7) = 0 from rfl]; ring
  let φ : AddAut (ZMod 7 × ZMod 7) :=
    { toFun p := (3 * p.1 + p.2, 2 * p.1 + 2 * p.2)
      invFun q := (4 * q.1 + 5 * q.2, 3 * q.1 + 6 * q.2)
      left_inv p := Prod.ext (by rw [← hmod p.1 (3 * p.1 + 2 * p.2)]; ring)
        (by rw [← hmod p.2 (3 * p.1 + 2 * p.2)]; ring)
      right_inv q := Prod.ext (by rw [← hmod q.1 (2 * q.1 + 3 * q.2)]; ring)
        (by rw [← hmod q.2 (2 * q.1 + 3 * q.2)]; ring)
      map_add' p q := Prod.ext (by simp; ring) (by simp; ring) }
  let ψ : AddAut (ZMod 7 × ZMod 7) :=
    { toFun p := (p.1, 2 * p.2), invFun q := (q.1, 4 * q.2)
      left_inv p := Prod.ext rfl (by rw [← hmod p.2 p.2]; ring)
      right_inv q := Prod.ext rfl (by rw [← hmod q.2 q.2]; ring)
      map_add' p q := Prod.ext rfl (by simp; ring) }
  let α := φ.trans φ; let B := Biquasigroup.ofLinear φ ψ α (α.trans ψ) (0, 0) (0, 0)
  have hlin_spec := Biquasigroup.ofLinear_isLinearOver φ ψ α (α.trans ψ) (0, 0) (0, 0)
  have hlin : B.LinearOver := (Biquasigroup.linearOver_iff B).mpr ⟨_, _, _, _, _, _, hlin_spec⟩
  have hc : ∀ x y, B.circOp x y = φ x + ψ y + (0, 0) :=
    fun x y ↦ by rw [Biquasigroup.ofLinear_circOp]; abel
  have hs : ∀ x y, B.starOp x y = φ (φ x) + ψ (φ (φ y)) + (0, 0) := fun x y ↦ by
    rw [Biquasigroup.ofLinear_starOp]; dsimp only [α, AddEquiv.trans_apply]; abel
  have h0 : ∀ p : ZMod 7 × ZMod 7, φ (ψ p) + ψ (ψ (φ (φ p))) = (0, 0) := fun ⟨x, y⟩ ↦ Prod.ext
    (by change (3 * x + 2 * y) + (3 * (3 * x + y) + (2 * x + 2 * y)) = 0
        rw [← hmod 0 (2 * x + y), zero_add]; ring)
    (by change (2 * x + 2 * (2 * y)) + 2 * (2 * (2 * (3 * x + y) + 2 * (2 * x + 2 * y))) = 0
        rw [← hmod 0 (6 * x + 4 * y), zero_add]; ring)
  have hab : φ (0, 0) + (0, 0) + ψ (0, 0) = (0, 0) :=
    by change φ 0 + 0 + ψ 0 = 0; simp only [map_zero, add_zero]
  have hnot_med : ¬ B.IsMedialOver :=
    (Biquasigroup.isMedialOver_of_isLinearOver_iff hlin_spec).not.mpr fun h ↦ by
      have h1 : (2 : ZMod 7) = 1 := congrArg Prod.fst (h.1 (0, 1)); revert h1; decide
  refine ⟨B, hlin, (law7_of_linearOver_iff hlin).mpr
      ⟨add_comm, φ, ψ, (0, 0), (0, 0), h0, hab, hc, hs⟩, hnot_med, ?_⟩
  rw [Biquasigroup.isMedial_iff]; rintro ⟨grp, hm⟩
  rw [@Biquasigroup.isMedialOver_iff _ grp B] at hm
  exact hnot_med
    ((@Biquasigroup.isMedialOver_iff _ Prod.instAddCommGroup B).mpr ⟨hm.1, hm.2.1, hlin⟩)

/-! ### Section 2.8: Identity (8) -/

/-- Counterexample (`main.tex:382`) on `ℤ` refuting the literal formula `x ∘ y = x * (y * x)`. -/
theorem law8_literal_circ_eq_counterexample :
    ∃ B : Biquasigroup ℤ, B.Law8 ∧ B.LinearOver ∧ (∀ x : ℤ, B.circOp x x = 1) ∧
      (∀ x y : ℤ, B.circOp x y = x - y + 1) ∧ (∀ x y : ℤ, B.starOp x y = x - y) ∧
      ¬ (∀ x y : ℤ, B.circOp x y = B.starOp x (B.starOp y x)) := by
  let B := Biquasigroup.ofLinear (AddEquiv.refl ℤ) (AddEquiv.neg ℤ)
    (AddEquiv.refl ℤ) (AddEquiv.neg ℤ) 1 0
  have hc : ∀ x y : ℤ, B.circOp x y = x - y + 1 := fun x y ↦ by
    rw [Biquasigroup.ofLinear_circOp]; change x + 1 + -y = x - y + 1; abel
  have hs : ∀ x y : ℤ, B.starOp x y = x - y := fun x y ↦ by
    rw [Biquasigroup.ofLinear_starOp]; change x + 0 + -y = x - y; abel
  refine ⟨B, (Biquasigroup.law8_iff B).mpr fun x y z ↦ by rw [hs, hc, hs, hc]; abel,
    (Biquasigroup.linearOver_iff B).mpr
      ⟨_, _, _, _, 1, 0, Biquasigroup.ofLinear_isLinearOver _ _ _ _ 1 0⟩,
    fun x ↦ by rw [hc]; abel, hc, hs,
    fun h ↦ by have h0 := h 0 0; rw [hc, hs, hs] at h0; revert h0; decide⟩

/-- Repaired Proposition (`main.tex:379-387`): idempotents and unipotence under `(8)`. -/
theorem law8_idempotent_and_unipotent_repaired {Q : Type*} {B : Biquasigroup Q} (h8 : B.Law8) :
    (∀ e₁ e₂ : Q, B.starOp e₁ e₁ = e₁ → B.starOp e₂ e₂ = e₂ → e₁ = e₂) ∧
      (∀ e : Q, B.starOp e e = e → ∀ z : Q, B.starOp z e = z) ∧
      (∀ u : Q, (∀ x : Q, B.circOp x x = u) → ∃ w : Q, (∀ x : Q, B.starOp x x = w) ∧
        (∀ z : Q, B.starOp z w = z) ∧ (∀ x y : Q, B.circOp x y = B.starOp u (B.starOp y x)) ∧
        B.circOp w u = w) := by
  rw [Biquasigroup.law8_iff] at h8
  have hrneut : ∀ e : Q, B.starOp e e = e → ∀ z : Q, B.starOp z e = z := fun e he z ↦ by
    have hx := B.circRdiv_mul z e
    calc B.starOp z e = B.starOp (B.circOp (B.circRdiv z e) e) (B.starOp e e) := by rw [hx, he]
      _ = z := (h8 _ e e).trans hx
  refine ⟨fun e₁ e₂ he₁ he₂ ↦ (B.star_mul_left_cancel ((hrneut e₂ he₂ e₁).trans he₁.symm)).symm,
    hrneut, fun u hu ↦ ?_⟩
  let w := B.starOp u u
  have hw : ∀ x : Q, B.starOp x x = w := fun x ↦ B.star_mul_left_cancel
    ((by rw [← hu x, h8 x x x, hu x] : B.starOp u (B.starOp x x) = u).trans
      (by rw [← hu u, h8 u u u, hu u] : B.starOp u w = u).symm)
  exact ⟨w, hw, hrneut w (hw w), fun x y ↦ by rw [← hu x, h8 x y x],
    by rw [← h8 w u w, hu w, hrneut w (hw w) u]⟩

private lemma law8_of_comm_formulas {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q)
    (φ : AddAut Q) (a b : Q) (hc : ∀ x y : Q, B.circOp x y = φ x - y + a)
    (hs : ∀ x y : Q, B.starOp x y = x - y + b) : B.Law8 :=
  (Biquasigroup.law8_iff B).mpr fun x y z ↦ by rw [hs, hc, hs, hc]; abel

/-- Theorem 2.8 (`\label{T28}`, `main.tex:400-402`): linear biquasigroups satisfying `(8)`. -/
theorem law8_of_linearOver_iff {Q : Type*} [g : AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) :
    B.Law8 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (φ : AddAut Q) (a b : Q),
      (∀ x y : Q, B.circOp x y = φ x - y + a) ∧ (∀ x y : Q, B.starOp x y = x - y + b) := by
  constructor
  · intro h8; obtain ⟨φ, ψ, α, β, a, b, hlin'⟩ := (Biquasigroup.linearOver_iff B).mp hlin
    obtain ⟨hc, hs⟩ := (Biquasigroup.isLinearOver_iff B φ ψ α β a b).mp hlin'
    have heq : ∀ x y z : Q, α (φ x) + α a + α (ψ z) + b + (β (α y) + β b + β (β z)) =
        φ x + a + ψ y := fun x y z ↦ by
      have h := (Biquasigroup.law8_iff B).mp h8 x y z
      rw [hs, hc, hs, hc, map_add, map_add, map_add, map_add] at h
      simpa only [add_assoc] using h
    have hconst : α a + b + β b = a := by
      simpa only [map_zero, zero_add, add_zero] using heq 0 0 0
    have hα : ∀ u : Q, α u = u := fun u ↦ let ⟨x, hx⟩ := φ.surjective u; hx ▸ by
      have h := heq x 0 0; simp only [map_zero, zero_add, add_zero] at h
      rw [add_assoc (α (φ x)) (α a) b, add_assoc (α (φ x)) _ (β b), hconst] at h
      exact add_right_cancel h
    have hbb0 : b + β b = 0 := add_left_cancel
      (by rw [add_assoc, hα a] at hconst; simpa only [add_zero] using hconst)
    have hβb : β b = -b := eq_neg_of_add_eq_zero_right hbb0
    have he81 : ∀ y z : Q, ψ z + b + β y + β b + β (β z) = ψ y := fun y z ↦
      add_left_cancel (by simpa only [map_zero, zero_add, hα, add_assoc] using heq 0 y z)
    have hψ_neg_β2 : ∀ z : Q, ψ z = -(β (β z)) := fun z ↦ by
      have hz := he81 0 z; simp only [map_zero, add_zero] at hz
      rw [add_assoc (ψ z) b (β b), hbb0, add_zero] at hz; exact eq_neg_of_add_eq_zero_left hz
    have hψb : ψ b = β b := by
      rw [hψ_neg_β2 b, show β (β b) = b by rw [hβb, map_neg, hβb, neg_neg], hβb]
    have hcenter_βb : ∀ v : Q, β b + v = v + β b := fun v ↦ by
      obtain ⟨z, rfl⟩ := β.surjective v; obtain ⟨w, rfl⟩ := β.surjective z
      have hwb := he81 b w; rw [hψ_neg_β2 w, hψb] at hwb
      rw [add_assoc (-(β (β w))) b (β b), hbb0, add_zero] at hwb
      simpa only [← add_assoc, add_neg_cancel, zero_add] using congrArg (β (β w) + ·) hwb
    have hψ_eq_β : ∀ y : Q, ψ y = β y := fun y ↦ by
      have hy := he81 y 0; simp only [map_zero, zero_add, add_zero] at hy
      rw [← hy, add_assoc b, ← hcenter_βb (β y), ← add_assoc, hbb0, zero_add]
    have hβ : ∀ z : Q, β z = -z := fun z ↦ by
      have h1 := hψ_neg_β2 z; rw [hψ_eq_β z] at h1
      have h2 : β z + β (β z) = 0 := (congrArg (· + β (β z)) h1).trans (neg_add_cancel _)
      exact eq_neg_of_add_eq_zero_right (β.injective (by rw [map_add, h2, map_zero]))
    have hcomm := add_comm_of_aut_neg β hβ
    exact ⟨hcomm, φ, a, b, fun x y ↦ by rw [hc, hψ_eq_β y, hβ y, add_assoc, hcomm a (-y),
        ← add_assoc, ← sub_eq_add_neg],
      fun x y ↦ by rw [hs, hα x, hβ y, add_assoc, hcomm b (-y), ← add_assoc, ← sub_eq_add_neg]⟩
  · rintro ⟨hcomm, φ, a, b, hc, hs⟩
    exact @law8_of_comm_formulas Q { g with add_comm := hcomm } B φ a b hc hs

private lemma law8_medial_of_comm_formulas {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q)
    (φ : AddAut Q) (a b : Q) (hc : ∀ x y : Q, B.circOp x y = φ x - y + a)
    (hs : ∀ x y : Q, B.starOp x y = x - y + b) : B.IsMedialOver :=
  (Biquasigroup.isMedialOver_of_isLinearOver_iff
    ((Biquasigroup.isLinearOver_iff B φ (AddEquiv.neg Q) (AddEquiv.refl Q) (AddEquiv.neg Q)
      a b).mpr ⟨fun x y ↦ by rw [hc]; change φ x - y + a = φ x + a + -y; abel,
        fun x y ↦ by rw [hs]; change x - y + b = x + b + -y; abel⟩)).mpr
    ⟨fun x ↦ by change φ (-x) = -(φ x); exact map_neg φ x, fun _ ↦ rfl⟩

/-- Corollary (`main.tex:403-405`): every linear biquasigroup satisfying `(8)` is medial. -/
theorem law8_isMedial_of_linearOver {Q : Type*} [g : AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) (h8 : B.Law8) : B.IsMedial := by
  obtain ⟨hcomm, φ, a, b, hc, hs⟩ := (law8_of_linearOver_iff hlin).mp h8
  exact (Biquasigroup.isMedial_iff B).mpr ⟨{ g with add_comm := hcomm },
    @law8_medial_of_comm_formulas Q { g with add_comm := hcomm } B φ a b hc hs⟩

/-- Corollary (`main.tex:407-410`): medial biquasigroups on `ZMod n` satisfying `(8)`. -/
theorem law8_zmod_iff {n : ℕ} (B : Biquasigroup (ZMod n)) :
    B.IsMedialOver ∧ B.Law8 ↔ ∃ a c d : ZMod n, IsUnit a ∧
      (∀ x y : ZMod n, B.circOp x y = a * x - y + c) ∧
      (∀ x y : ZMod n, B.starOp x y = x - y + d) := by
  constructor
  · rintro ⟨hmed, h8⟩; rw [Biquasigroup.isMedialOver_iff] at hmed
    obtain ⟨φ, c, d, hc, hs⟩ := ((law8_of_linearOver_iff hmed.2.2).mp h8).2
    obtain ⟨u, hu⟩ := Biquasigroup.zmod_addAut_eq_mul n φ
    exact ⟨(u : ZMod n), c, d, u.isUnit, fun x y ↦ by rw [hc, hu], hs⟩
  · rintro ⟨a, c, d, ha, hc, hs⟩
    exact ⟨law8_medial_of_comm_formulas B (AddAut.mulLeft ha.unit).toAdd c d
        (fun x y ↦ by rw [hc, zmod_mulLeft_apply]) hs,
      (Biquasigroup.law8_iff B).mpr fun x y z ↦ by rw [hs, hc, hs, hc]; ring⟩

/-- Coprime-modulus formulation of Corollary (`main.tex:407-410`) for `[NeZero n]`. -/
theorem law8_zmod_coprime_iff {n : ℕ} [NeZero n] (B : Biquasigroup (ZMod n)) :
    B.IsMedialOver ∧ B.Law8 ↔ ∃ a c d : ZMod n, Nat.Coprime a.val n ∧
      (∀ x y : ZMod n, B.circOp x y = a * x - y + c) ∧
      (∀ x y : ZMod n, B.starOp x y = x - y + d) := by
  rw [law8_zmod_iff]; refine exists_congr fun a ↦ exists_congr fun c ↦ exists_congr fun d ↦ ?_
  rw [show IsUnit a ↔ Nat.Coprime a.val n from
    by simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime a.val n]

end Papers.arxiv_2105_05505
