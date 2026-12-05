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
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Ward Double Quasigroups and Identities (3)--(5)

Formalization of Section 1 and Sections 2.2--2.5 of `arXiv:2105.05505`: Boolean group note,
Theorem 1.1, and general and linear characterizations of identities `(2)`--`(5)`.

## Source correspondence

`main.tex`:
- Section 1 (`main.tex:72-102`): `law3_iff_isWard_circ`, `boolean_iff_identities_1_to_9`,
  `wardDouble_iff_exists_group_bijections`.
- Section 2.2 (`main.tex:124-150`): `isWardDouble_of_isLinearOver_iff`,
  `isWardDouble_of_linearOver_iff`, `wardDouble_linear_properties`.
- Section 2.3 (`main.tex:153-167`): `law3_of_linear_iff`, `law3_of_linearOver_iff`,
  `subtractive_linear_properties`, `isWard_iff_exists_group_sub_add`, `not_comm_ward_witness`.
- Section 2.4 (`main.tex:170-218`): `law4_unipotent_and_op`, `law4_isUnipotent`,
  `law4_circ_eq_star_and_ward_of_rightNeutral`, `law4_star_eq_swap_of_leftNeutral`,
  `law4_comm_ward_of_neutral`, `biquasigroupOfMedialUnipotent`,
  `biquasigroup_of_medial_unipotent_law4`, `law4_of_isLinearOver_iff`, `law4_of_linearOver_iff`,
  `law4_linear_properties`.
- Section 2.5 (`main.tex:222-268`): `law5_unique_idempotent_rightNeutral_starUnipotent`,
  `groupLaw5Biquasigroup`, `law5_group_example`, `exists_law5_circ_not_unipotent`,
  `law5_subsingleton_of_idempotent`, `law5_circ_eq_star_of_isWard`,
  `law5_circ_eq_star_of_medial_unipotent`, `law5_of_isLinearOver_iff`, `law5_of_linearOver_iff`,
  `law5_linear_properties`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_05505

section Section1

/-- A biquasigroup `B` satisfies identity `(3)` if and only if `(Q, ∘)` is a Ward quasigroup. -/
theorem law3_iff_isWard_circ {Q : Type*} (B : Biquasigroup Q) :
    B.Law3 ↔ @Quasigroup.IsWard Q B.circ.toMul := by
  rw [B.law3_iff, @Quasigroup.isWard_iff Q B.circ.toMul]; rfl

/-- A biquasigroup `(Q, ∘, *)` where `(Q, *)` is a commutative group and `x ∘ y = x * y⁻¹`
satisfies all nine identities `(1)`--`(9)` if and only if `(Q, *)` is a Boolean group. -/
theorem boolean_iff_identities_1_to_9 {Q : Type*} [CommGroup Q] (B : Biquasigroup Q)
    (hstar : ∀ x y : Q, B.starOp x y = x * y) (hcirc : ∀ x y : Q, B.circOp x y = x * y⁻¹) :
    (@Quasigroup.IsWard Q B.circ.toMul ∧ B.IsWardDouble ∧ B.Law3 ∧ B.Law4 ∧ B.Law5 ∧
        B.Law6 ∧ B.Law7 ∧ B.Law8 ∧ B.Law9) ↔ (∀ x : Q, x * x = 1) := by
  constructor
  · rintro ⟨_, h2, _⟩ x; rw [B.isWardDouble_iff] at h2
    have h := h2 1 1 x⁻¹; simpa only [hstar, hcirc, one_mul, inv_inv] using h
  · intro hbool
    have hcm : ∀ x y : Q, B.circOp x y = x * y := fun x y ↦ by
      rw [hcirc, inv_eq_iff_mul_eq_one.mpr (hbool y)]
    have hstep : ∀ x y z : Q, (x * z) * (y * z) = x * y := fun x y z ↦ by
      calc (x * z) * (y * z) = x * y * (z * z) := by
            rw [mul_assoc, ← mul_assoc z y z, mul_comm z y, mul_assoc y z z, ← mul_assoc]
        _ = x * y := by rw [hbool z, mul_one]
    have h3 : B.Law3 := by rw [B.law3_iff]; intro x y z; simp only [hcm]; exact hstep x y z
    refine ⟨(law3_iff_isWard_circ B).mp h3, ?_, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [B.isWardDouble_iff, B.law4_iff, B.law5_iff, B.law6_iff, B.law7_iff,
        B.law8_iff, B.law9_iff] <;>
      intro x y z <;> simp only [hstar, hcm] <;> exact hstep x y z

@[instance_reducible]
private def addGroupOfGroup {Q : Type*} (g : Group Q) : AddGroup Q where
  add := g.mul; add_assoc := g.mul_assoc; zero := g.one; zero_add := g.one_mul
  add_zero := g.mul_one; neg := g.inv; neg_add_cancel := g.inv_mul_cancel
  sub := g.div; sub_eq_add_neg := g.div_eq_mul_inv; nsmul := g.npow
  nsmul_zero := g.npow_zero; nsmul_succ := g.npow_succ; zsmul := g.zpow
  zsmul_zero' := g.zpow_zero'; zsmul_succ' := g.zpow_succ'; zsmul_neg' := g.zpow_neg'

private lemma addGroupOfGroup_sub {Q : Type*} (g : Group Q) (x y : Q) :
    @HSub.hSub Q Q Q (@instHSub Q (addGroupOfGroup g).toSub) x y = g.mul x (g.inv y) :=
  g.div_eq_mul_inv x y

/-- Characterization of Ward double quasigroups: a nonempty biquasigroup `(Q, ∘, *)` satisfies
`(x ∘ z) * (y ∘ z) = x * y` if and only if there exist a group `(Q, +)` and bijections `α, β` on
`Q` such that `x ∘ y = x - β y` and `x * y = α (x - y)`. -/
theorem wardDouble_iff_exists_group_bijections {Q : Type*} [Nonempty Q] (B : Biquasigroup Q) :
    B.IsWardDouble ↔
      ∃ (grp : AddGroup Q) (α β : Equiv.Perm Q),
        (∀ x y : Q, B.circOp x y = @HSub.hSub Q Q Q (@instHSub Q grp.toSub) x (β y)) ∧
          (∀ x y : Q, B.starOp x y = α (@HSub.hSub Q Q Q (@instHSub Q grp.toSub) x y)) := by
  constructor
  · intro hWD; rw [B.isWardDouble_iff] at hWD
    let e : Q := Classical.arbitrary Q
    let qsub : Quasigroup Q :=
      { mul := fun x y ↦ B.starRdiv (B.starOp x y) e
        ldiv := fun x b ↦ B.starLdiv x (B.starOp b e)
        rdiv := fun b y ↦ B.starRdiv (B.starOp b e) y
        mul_ldiv_cancel := fun x b ↦ by
          change B.starRdiv (B.starOp x (B.starLdiv x (B.starOp b e))) e = b; simp
        ldiv_mul_cancel := fun x y ↦ by
          change B.starLdiv x (B.starOp (B.starRdiv (B.starOp x y) e) e) = y; simp
        rdiv_mul_cancel := fun b y ↦ by
          change B.starRdiv (B.starOp (B.starRdiv (B.starOp b e) y) y) e = b; simp
        mul_rdiv_cancel := fun x y ↦ by
          change B.starRdiv (B.starOp (B.starRdiv (B.starOp x y) e) e) y = x; simp }
    have hqsub_mul : ∀ x y : Q,
        @HMul.hMul Q Q Q (@instHMul Q qsub.toMul) x y = B.starRdiv (B.starOp x y) e :=
      fun _ _ ↦ rfl
    have hqsub_star : ∀ x y : Q,
        B.starOp (@HMul.hMul Q Q Q (@instHMul Q qsub.toMul) x y) e = B.starOp x y := fun x y ↦ by
      rw [hqsub_mul, B.starRdiv_mul]
    have hcirc_sub : ∀ u w : Q, B.circOp u (B.circLdiv w e) =
        @HMul.hMul Q Q Q (@instHMul Q qsub.toMul) u w := fun u w ↦ by
      apply B.star_mul_right_cancel (x := e); rw [hqsub_star]
      simpa [B.circOp_mul_ldiv] using hWD u w (B.circLdiv w e)
    have hW : @Quasigroup.IsWard Q qsub.toMul := by
      rw [@Quasigroup.isWard_iff Q qsub.toMul]; intro x y z
      apply B.star_mul_right_cancel (x := e)
      rw [hqsub_star, hqsub_star, ← hcirc_sub x z, ← hcirc_sub y z]
      exact hWD x y (B.circLdiv z e)
    let g : Group Q := @Quasigroup.wardGroup Q qsub ‹Nonempty Q› hW
    let grp : AddGroup Q := addGroupOfGroup g
    have hsub_eq : ∀ x y : Q, @HSub.hSub Q Q Q (@instHSub Q grp.toSub) x y =
        @HMul.hMul Q Q Q (@instHMul Q qsub.toMul) x y := fun x y ↦ by
      rw [addGroupOfGroup_sub]; exact (@Quasigroup.ward_eq_mul_inv Q qsub _ hW x y).symm
    let α : Equiv.Perm Q := ⟨fun x ↦ B.starOp x e, fun y ↦ B.starRdiv y e,
      fun x ↦ B.starMul_rdiv x e, fun y ↦ B.starRdiv_mul y e⟩
    let β : Equiv.Perm Q :=
      { toFun := fun z ↦ B.circRdiv e z, invFun := fun w ↦ B.circLdiv w e
        left_inv := fun z ↦ B.circ_mul_left_cancel (by rw [B.circOp_mul_ldiv, B.circRdiv_mul])
        right_inv := fun w ↦ B.circ_mul_right_cancel (by rw [B.circRdiv_mul, B.circOp_mul_ldiv]) }
    refine ⟨grp, α, β, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [hsub_eq]; apply B.star_mul_right_cancel (x := e); rw [hqsub_star]
      change B.starOp (B.circOp x y) e = B.starOp x (B.circRdiv e y)
      simpa [B.circRdiv_mul] using hWD x (B.circRdiv e y) y
    · rw [hsub_eq]; exact (hqsub_star x y).symm
  · rintro ⟨grp, α, β, hc, hs⟩; rw [B.isWardDouble_iff]; intro x y z
    rw [hs, hc, hc, hs]; congr 1; exact @sub_sub_sub_cancel_right Q grp x y (β z)

end Section1

section Section22

private def negAddAut (Q : Type*) [AddCommGroup Q] : AddAut Q where
  toFun x := -x; invFun x := -x; left_inv := neg_neg; right_inv := neg_neg; map_add' := neg_add

@[simp]
private lemma negAddAut_apply {Q : Type*} [AddCommGroup Q] (x : Q) : negAddAut Q x = -x := rfl

private lemma comm_wardDouble_check {Q : Type*} [AddGroup Q]
    (hcomm : ∀ x y : Q, x + y = y + x) (ψ α : AddAut Q) (a b x y z : Q) :
    α (x + a + ψ z) + b + -(α (y + a + ψ z)) = α x + b + -(α y) := by
  have h1 : α (x + a + ψ z) = α x + α (a + ψ z) := by rw [add_assoc, map_add]
  have h2 : α (y + a + ψ z) = α y + α (a + ψ z) := by rw [add_assoc, map_add]
  rw [h1, h2, neg_add_rev, add_assoc (α x) (α (a + ψ z)) b, hcomm (α (a + ψ z)) b,
    ← add_assoc (α x) b, add_assoc (α x + b) (α (a + ψ z)), ← add_assoc (α (a + ψ z)),
    add_neg_cancel, zero_add]

/-- Characterization of Ward double quasigroups among linear biquasigroups with fixed linear
parameters `(φ, ψ, α, β, a, b)`. -/
theorem isWardDouble_of_isLinearOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    {φ ψ α β : AddAut Q} {a b : Q} (hlin : B.IsLinearOver φ ψ α β a b) :
    B.IsWardDouble ↔
      (∀ x y : Q, x + y = y + x) ∧ (∀ x : Q, φ x = x) ∧ (∀ x : Q, β x = -α x) := by
  rw [B.isLinearOver_iff] at hlin; obtain ⟨hc, hs⟩ := hlin; constructor
  · intro hWD; rw [B.isWardDouble_iff] at hWD
    have h0 : α a + b + β a = b := by
      have h := hWD 0 0 0; simpa only [hc, hs, map_zero, zero_add, add_zero] using h
    have hφ : ∀ x : Q, φ x = x := fun x ↦ by
      have h := hWD x 0 0; simp only [hc, hs, map_zero, zero_add, add_zero, map_add] at h
      have h1 : α (φ x) + (α a + b + β a) = α x + b := by simpa only [add_assoc] using h
      rw [h0] at h1; exact α.injective (add_right_cancel h1)
    have hβ_comm : ∀ y : Q, β y + β a = β a + β y := fun y ↦ by
      have h := hWD 0 y 0; simp only [hc, hs, hφ, map_zero, zero_add, add_zero, map_add] at h
      have h1 : b + β y = (α a + b) + (β a + β y) := by
        conv_lhs => rw [← h0]
        rw [add_assoc]
      exact add_left_cancel (h.trans h1)
    have ha_center : ∀ w : Q, a + w = w + a := fun w ↦
      β.injective (by rw [map_add, map_add]; exact (hβ_comm w).symm)
    have hαa_center : ∀ w : Q, α a + w = w + α a := fun w ↦ by
      have h := congrArg α (ha_center (α.symm w))
      simpa only [map_add, α.apply_symm_apply] using h
    have hβa_center : ∀ w : Q, β a + w = w + β a := fun w ↦ by
      have h := congrArg β (ha_center (β.symm w))
      simpa only [map_add, β.apply_symm_apply] using h
    have hαβ_a : α a + β a = 0 := by
      have h1 : α a + β a + b = b := by rw [add_assoc, hβa_center b, ← add_assoc, h0]
      exact add_right_cancel (h1.trans (zero_add b).symm)
    have hconj : ∀ u v : Q, α v + u + β v = u := fun u v ↦ by
      have h := hWD 0 (β.symm (-b + u)) (ψ.symm v)
      simp only [hc, hs, hφ, map_zero, zero_add, ψ.apply_symm_apply, map_add,
        β.apply_symm_apply, add_neg_cancel_left, add_assoc] at h
      have h2 : α a + (α v + (u + (β a + β v))) = α v + u + β v := by
        rw [← add_assoc (α a) (α v), hαa_center (α v), add_assoc (α v) (α a),
          ← add_assoc (α a) u, hαa_center u, add_assoc u (α a),
          ← add_assoc (α a) (β a) (β v), hαβ_a, zero_add, ← add_assoc]
      rw [← h2]; exact h
    have hβ : ∀ x : Q, β x = -α x := fun x ↦ by
      have h := hconj 0 x; rw [add_zero] at h; exact eq_neg_of_add_eq_zero_right h
    have hcomm : ∀ x y : Q, x + y = y + x := fun x y ↦ by
      have h := hconj y (α.symm x); rw [α.apply_symm_apply, hβ, α.apply_symm_apply] at h
      calc x + y = (x + y + (-x)) + x := by rw [add_assoc, neg_add_cancel, add_zero]
        _ = y + x := by rw [h]
    exact ⟨hcomm, hφ, hβ⟩
  · rintro ⟨hcomm, hφ, hβ⟩; rw [B.isWardDouble_iff]; intro x y z
    rw [hs, hc, hc, hs]; simp only [hφ, hβ]
    exact comm_wardDouble_check hcomm ψ α a b x y z

/-- Theorem 2.2: A biquasigroup `B` linear over a group `(Q, +)` is a Ward double quasigroup
if and only if `(Q, +)` is commutative and there exist `ψ, α : AddAut Q` and `a, b : Q` such
that `x ∘ y = x + ψ y + a` and `x * y = α x - α y + b`. -/
theorem isWardDouble_of_linearOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) :
    B.IsWardDouble ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (ψ α : AddAut Q) (a b : Q),
      (∀ x y : Q, B.circOp x y = x + ψ y + a) ∧ (∀ x y : Q, B.starOp x y = α x - α y + b) := by
  constructor
  · intro hWD; rw [B.linearOver_iff] at hlin; obtain ⟨φ, ψ, α, β, a, b, h⟩ := hlin
    obtain ⟨hcomm, hφ, hβ⟩ := (isWardDouble_of_isLinearOver_iff h).mp hWD
    rw [B.isLinearOver_iff] at h; refine ⟨hcomm, ψ, α, a, b, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [h.1 x y, hφ x, add_assoc, hcomm a (ψ y), ← add_assoc]
    · rw [h.2 x y, hβ y, add_assoc, hcomm b (-α y), ← add_assoc, sub_eq_add_neg]
  · rintro ⟨_, ψ, α, a, b, hc, hs⟩; rw [B.isWardDouble_iff]; intro x y z
    rw [hs, hc, hc, hs, add_assoc x, add_assoc y, map_add α x, map_add α y,
      add_sub_add_right_eq_sub]

/-- Properties of a linear Ward double biquasigroup over a commutative group: `B` is medial,
`-ψ⁻¹ a` is a right neutral element of `(Q, ∘)`, `(Q, *)` is unipotent with diagonal `b`, and
`B` is paramedial if and only if `ψ² = id`. -/
theorem wardDouble_linear_properties {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    {ψ α : AddAut Q} {a b : Q} (hc : ∀ x y : Q, B.circOp x y = x + ψ y + a)
    (hs : ∀ x y : Q, B.starOp x y = α x - α y + b) :
    B.IsMedialOver ∧ (∀ x : Q, B.circOp x (-ψ.symm a) = x) ∧
      (∀ x : Q, B.starOp x x = b) ∧ (B.IsParamedialOver ↔ ∀ x : Q, ψ (ψ x) = x) := by
  have hlin : B.IsLinearOver (AddEquiv.refl Q) ψ α (α.trans (negAddAut Q)) a b := by
    rw [B.isLinearOver_iff]; refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [hc]; simp only [AddEquiv.refl_apply]; abel
    · rw [hs]; change α x - α y + b = α x + b + -(α y); abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (B.isMedialOver_of_isLinearOver_iff hlin).mpr ⟨fun _ ↦ rfl, fun _ ↦ by
      simp only [AddEquiv.trans_apply, negAddAut_apply, map_neg]⟩
  · intro x; rw [hc, map_neg, ψ.apply_symm_apply]; abel
  · intro x; rw [hs, sub_self, zero_add]
  · rw [B.isParamedialOver_of_isLinearOver_iff hlin]
    simp only [AddEquiv.refl_apply, AddEquiv.trans_apply, negAddAut_apply, map_neg, neg_neg]
    exact ⟨fun h x ↦ (h.1 x).symm, fun h ↦ ⟨fun x ↦ (h x).symm, fun _ ↦ trivial⟩⟩

end Section22

section Section23

/-- Theorem 2.3: A quasigroup `(Q, ·)` linear over a group `(Q, +)` is a Ward quasigroup if and
only if `(Q, +)` is commutative and `x · y = x - y + a` for some fixed `a : Q`. -/
theorem law3_of_linear_iff {Q : Type*} [AddGroup Q] {q : Quasigroup Q}
    (hlin : ∃ (φ ψ : AddAut Q) (a : Q),
      ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = φ x + a + ψ y) :
    @Quasigroup.IsWard Q q.toMul ↔ (∀ x y : Q, x + y = y + x) ∧
      ∃ a : Q, ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = x - y + a := by
  let B : Biquasigroup Q := ⟨q, q⟩
  have hB : B.IsWardDouble ↔ @Quasigroup.IsWard Q q.toMul := by
    rw [B.isWardDouble_iff, @Quasigroup.isWard_iff Q q.toMul]; rfl
  constructor
  · intro hW; obtain ⟨φ, ψ, a, hq⟩ := hlin
    have hBl : B.IsLinearOver φ ψ φ ψ a a := by rw [B.isLinearOver_iff]; exact ⟨hq, hq⟩
    obtain ⟨hcomm, hφ, hψ⟩ := (isWardDouble_of_isLinearOver_iff hBl).mp (hB.mpr hW)
    refine ⟨hcomm, a, fun x y ↦ ?_⟩
    rw [hq, hφ x, hψ y, hφ y, add_assoc, hcomm a (-y), ← add_assoc, sub_eq_add_neg]
  · rintro ⟨_, a, ha⟩; rw [@Quasigroup.isWard_iff Q q.toMul]; intro x y z
    simp only [ha]; rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]

/-- Biquasigroup linear form of Theorem 2.3 for identity `(3)`. -/
theorem law3_of_linearOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) :
    B.Law3 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ a : Q, ∀ x y : Q, B.circOp x y = x - y + a := by
  rw [law3_iff_isWard_circ, B.linearOver_iff] at *
  obtain ⟨φ, ψ, _, _, a, _, h⟩ := hlin; rw [B.isLinearOver_iff] at h
  exact law3_of_linear_iff (q := B.circ) ⟨φ, ψ, a, h.1⟩

/-- Every subtractive linear quasigroup `x · y = x - y + a` over an abelian group `(Q, +)` is
medial, paramedial, unipotent, and admits `a` as a right neutral element. -/
theorem subtractive_linear_properties {Q : Type*} [AddCommGroup Q] {q : Quasigroup Q} {a : Q}
    (hq : ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = x - y + a) :
    @Quasigroup.IsMedial Q q.toMul ∧ @Quasigroup.IsParamedial Q q.toMul ∧
      @Quasigroup.IsUnipotent Q q.toMul ∧
        (∀ x : Q, @HMul.hMul Q Q Q (@instHMul Q q.toMul) x a = x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [@Quasigroup.isMedial_iff Q q.toMul]; intro x y u v; simp only [hq]; abel
  · rw [@Quasigroup.isParamedial_iff Q q.toMul]; intro x y z u; simp only [hq]; abel
  · rw [@Quasigroup.isUnipotent_iff Q q.toMul]; exact ⟨a, fun x ↦ by rw [hq, sub_self, zero_add]⟩
  · intro x; rw [hq]; abel

/-- A nonempty quasigroup `(Q, *)` is a Ward quasigroup if and only if there exist a (not
necessarily commutative) group `(Q, +)` and an element `a : Q` with `x * y = x - y + a`. -/
theorem isWard_iff_exists_group_sub_add {Q : Type*} [Nonempty Q] [Quasigroup Q] :
    Quasigroup.IsWard Q ↔ ∃ (grp : AddGroup Q) (a : Q), ∀ x y : Q, x * y =
      @HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd)
        (@HSub.hSub Q Q Q (@instHSub Q grp.toSub) x y) a := by
  constructor
  · intro hW; let g := Quasigroup.wardGroup hW; let grp := addGroupOfGroup g
    refine ⟨grp, g.one, fun x y ↦ ?_⟩
    have hz : ∀ z : Q, @HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd) z g.one = z := g.mul_one
    rw [hz, addGroupOfGroup_sub]; exact Quasigroup.ward_eq_mul_inv hW x y
  · rintro ⟨grp, a, hmul⟩; rw [Quasigroup.isWard_iff]; intro x y z; simp only [hmul]; congr 1
    exact (@add_sub_add_right_eq_sub Q grp _ _ a).trans (@sub_sub_sub_cancel_right Q grp x y z)

/-- Witness showing that the group `(Q, +)` in `isWard_iff_exists_group_sub_add` need not be
commutative (with shift `a ≠ 0` on `Additive (Equiv.Perm (Fin 3))`). -/
theorem not_comm_ward_witness :
    ∃ (Q : Type) (q : Quasigroup Q) (grp : AddGroup Q) (a : Q),
      a ≠ @Zero.zero Q grp.toZero ∧ @Quasigroup.IsWard Q q.toMul ∧
        (∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y =
          @HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd)
            (@HSub.hSub Q Q Q (@instHSub Q grp.toSub) x y) a) ∧
        ¬ (∀ x y : Q, @HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd) x y =
          @HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd) y x) := by
  let Q := Additive (Equiv.Perm (Fin 3))
  let a : Q := Additive.ofMul (Equiv.swap 0 1)
  let q : Quasigroup Q :=
    { mul := fun x y ↦ x - y + a
      ldiv := fun x b ↦ -(b - a) + x
      rdiv := fun b y ↦ b - a + y
      mul_ldiv_cancel := fun x b ↦ by
        change x - (-(b - a) + x) + a = b
        rw [sub_eq_add_neg, neg_add_rev, neg_neg, ← add_assoc, add_neg_cancel, zero_add,
          sub_add_cancel]
      ldiv_mul_cancel := fun x y ↦ by
        change -(x - y + a - a) + x = y
        rw [add_sub_cancel_right, sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc,
          neg_add_cancel, add_zero]
      rdiv_mul_cancel := fun b y ↦ by
        change b - a + y - y + a = b; rw [add_sub_cancel_right, sub_add_cancel]
      mul_rdiv_cancel := fun x y ↦ by
        change x - y + a - a + y = x; rw [add_sub_cancel_right, sub_add_cancel] }
  have hmul : ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = x - y + a := fun _ _ ↦ rfl
  have hW : @Quasigroup.IsWard Q q.toMul := by
    rw [@Quasigroup.isWard_iff Q q.toMul]; intro x y z; simp only [hmul]
    congr 1; rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
  refine ⟨Q, q, inferInstance, a, ?_, hW, hmul, ?_⟩
  · intro ha; have h0 := Equiv.congr_fun (congrArg Additive.toMul ha) 0; revert h0; decide
  · intro hcomm
    have h := congrArg Additive.toMul
      (hcomm (Additive.ofMul (Equiv.swap 0 1)) (Additive.ofMul (Equiv.swap 1 2)))
    have h0 := Equiv.congr_fun h 0; revert h0; decide

end Section23

section Section24

private lemma comm_law4_check {Q : Type*} [AddGroup Q]
    (hcomm : ∀ x y : Q, x + y = y + x) (φ : AddAut Q) (a x y z : Q) :
    φ (φ x + a - φ z) + a - φ (φ y + a - φ z) = φ (φ x) + a - φ (φ y) := by
  rw [add_sub_assoc (φ x), add_sub_assoc (φ y), map_add, map_add,
    add_assoc (φ (φ x)) (φ (a - φ z)) a, hcomm (φ (a - φ z)) a, ← add_assoc (φ (φ x)) a,
    add_sub_add_right_eq_sub]

/-- Theorem 2.4: If a nonempty biquasigroup `(Q, ∘, *)` satisfies identity `(4)`, then both
`(Q, ∘)` and `(Q, *)` are unipotent with a common diagonal `q`, and
`x * y = (x ∘ y) ∘ q = q ∘ (y ∘ x)`. -/
theorem law4_unipotent_and_op {Q : Type*} [Nonempty Q] {B : Biquasigroup Q} (h4 : B.Law4) :
    ∃ q : Q, (∀ x : Q, B.circOp x x = q) ∧ (∀ x : Q, B.starOp x x = q) ∧
      (∀ x y : Q, B.starOp x y = B.circOp (B.circOp x y) q) ∧
      (∀ x y : Q, B.starOp x y = B.circOp q (B.circOp y x)) := by
  rw [B.law4_iff] at h4
  let b : Q := Classical.arbitrary Q; let q : Q := B.starOp b b
  have hcirc_diag : ∀ x : Q, B.circOp x x = q := fun x ↦ by
    have h1 := h4 b b (B.circLdiv b x); rwa [B.circOp_mul_ldiv] at h1
  have hstar_diag : ∀ x : Q, B.starOp x x = q := fun x ↦ by
    have h1 := h4 x x (B.circLdiv x x); rw [B.circOp_mul_ldiv, hcirc_diag x] at h1; exact h1.symm
  refine ⟨q, hcirc_diag, hstar_diag, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := h4 x y y; rw [hcirc_diag y] at h1; exact h1.symm
  · have h1 := h4 x y x; rw [hcirc_diag x] at h1; exact h1.symm

/-- Every nonempty biquasigroup satisfying `(4)` is unipotent. -/
theorem law4_isUnipotent {Q : Type*} [Nonempty Q] {B : Biquasigroup Q} (h4 : B.Law4) :
    B.IsUnipotent := by
  rw [B.isUnipotent_iff]; obtain ⟨q, hc, hs, _, _⟩ := law4_unipotent_and_op h4; exact ⟨q, hc, hs⟩

/-- Corollary of Theorem 2.4 (part 1): if `(Q, ∘, *)` satisfies `(4)` and `(Q, ∘)` has a right
neutral element, then `(Q, ∘) = (Q, *)` is a Ward quasigroup. -/
theorem law4_circ_eq_star_and_ward_of_rightNeutral {Q : Type*} {B : Biquasigroup Q}
    (h4 : B.Law4) (he : ∃ e : Q, ∀ x : Q, B.circOp x e = x) :
    B.circ = B.star ∧ @Quasigroup.IsWard Q B.circ.toMul := by
  obtain ⟨e, he⟩ := he; have : Nonempty Q := ⟨e⟩
  obtain ⟨q, hcirc_diag, _, hright, _⟩ := law4_unipotent_and_op h4
  have hqe : q = e := (hcirc_diag e).symm.trans (he e)
  have hcs : ∀ x y : Q, B.starOp x y = B.circOp x y := fun x y ↦ by rw [hright x y, hqe, he]
  have hB : B = ⟨B.circ, B.circ⟩ := Biquasigroup.ext_ops (fun _ _ ↦ rfl) hcs
  refine ⟨(congrArg Biquasigroup.star hB).symm, ?_⟩
  rw [@Quasigroup.isWard_iff Q B.circ.toMul]; rw [B.law4_iff] at h4
  intro x y z; exact (h4 x y z).trans (hcs x y)

/-- Corollary of Theorem 2.4 (part 2): if `(Q, ∘, *)` satisfies `(4)` and `(Q, ∘)` has a left
neutral element, then `x * y = y ∘ x`. -/
theorem law4_star_eq_swap_of_leftNeutral {Q : Type*} {B : Biquasigroup Q}
    (h4 : B.Law4) (he : ∃ e : Q, ∀ x : Q, B.circOp e x = x) :
    ∀ x y : Q, B.starOp x y = B.circOp y x := by
  obtain ⟨e, he⟩ := he; have : Nonempty Q := ⟨e⟩
  obtain ⟨q, hcirc_diag, _, _, hleft⟩ := law4_unipotent_and_op h4
  have hqe : q = e := (hcirc_diag e).symm.trans (he e)
  intro x y; rw [hleft x y, hqe, he]

/-- Corollary of Theorem 2.4 (part 3): if `(Q, ∘, *)` satisfies `(4)` and `(Q, ∘)` has a
two-sided neutral element, then `(Q, ∘) = (Q, *)` is a commutative Ward quasigroup. -/
theorem law4_comm_ward_of_neutral {Q : Type*} {B : Biquasigroup Q} (h4 : B.Law4)
    (he : ∃ e : Q, (∀ x : Q, B.circOp e x = x) ∧ (∀ x : Q, B.circOp x e = x)) :
    B.circ = B.star ∧ @Quasigroup.IsWard Q B.circ.toMul ∧
      (∀ x y : Q, B.circOp x y = B.circOp y x) := by
  obtain ⟨e, heL, heR⟩ := he
  obtain ⟨hcs, hW⟩ := law4_circ_eq_star_and_ward_of_rightNeutral h4 ⟨e, heR⟩
  have hswap := law4_star_eq_swap_of_leftNeutral h4 ⟨e, heL⟩
  refine ⟨hcs, hW, fun x y ↦ ?_⟩
  have hst : B.circOp x y = B.starOp x y := by
    change @HMul.hMul Q Q Q (@instHMul Q B.circ.toMul) x y =
      @HMul.hMul Q Q Q (@instHMul Q B.star.toMul) x y; rw [hcs]
  rw [hst, hswap]

/-- Biquasigroup extending a unipotent quasigroup `(Q, *)` with constant diagonal `q` via
`x *' y = (x * y) * q`. -/
def biquasigroupOfMedialUnipotent {Q : Type*} [Quasigroup Q] (q : Q) : Biquasigroup Q where
  circ := ‹Quasigroup Q›
  star :=
    { mul := fun x y ↦ (x * y) * q
      ldiv := fun x b ↦ Quasigroup.ldiv x (Quasigroup.rdiv b q)
      rdiv := fun b y ↦ Quasigroup.rdiv (Quasigroup.rdiv b q) y
      mul_ldiv_cancel := fun x b ↦ by
        change (x * Quasigroup.ldiv x (Quasigroup.rdiv b q)) * q = b; simp
      ldiv_mul_cancel := fun x y ↦ by
        change Quasigroup.ldiv x (Quasigroup.rdiv ((x * y) * q) q) = y; simp
      rdiv_mul_cancel := fun b y ↦ by
        change (Quasigroup.rdiv (Quasigroup.rdiv b q) y * y) * q = b; simp
      mul_rdiv_cancel := fun x y ↦ by
        change Quasigroup.rdiv (Quasigroup.rdiv ((x * y) * q) q) y = x; simp }

@[simp] theorem biquasigroupOfMedialUnipotent_circ {Q : Type*} [Quasigroup Q] (q : Q) :
    (biquasigroupOfMedialUnipotent q).circ = ‹Quasigroup Q› := by
  unfold biquasigroupOfMedialUnipotent; rfl

@[simp, grind =] theorem biquasigroupOfMedialUnipotent_circOp {Q : Type*} [Quasigroup Q]
    (q x y : Q) : (biquasigroupOfMedialUnipotent q).circOp x y = x * y := by
  unfold biquasigroupOfMedialUnipotent; rfl

@[simp, grind =] theorem biquasigroupOfMedialUnipotent_starOp {Q : Type*} [Quasigroup Q]
    (q x y : Q) : (biquasigroupOfMedialUnipotent q).starOp x y = (x * y) * q := by
  unfold biquasigroupOfMedialUnipotent; rfl

/-- Proposition: Any medial unipotent quasigroup `(Q, *)` with diagonal `q` extends via
`x *' y = (x * y) * q` to a biquasigroup satisfying `(4)`; if `q` is left neutral, then
`x *' y = y * x`. -/
theorem biquasigroup_of_medial_unipotent_law4 {Q : Type*} [Quasigroup Q]
    (hmed : Quasigroup.IsMedial Q) (q : Q) (hq : ∀ x : Q, x * x = q) :
    (biquasigroupOfMedialUnipotent q).Law4 ∧
      ((∀ x : Q, q * x = x) →
        ∀ x y : Q, (biquasigroupOfMedialUnipotent q).starOp x y = y * x) := by
  rw [Quasigroup.isMedial_iff] at hmed; constructor
  · rw [(biquasigroupOfMedialUnipotent q).law4_iff]; intro x y z
    simp only [biquasigroupOfMedialUnipotent_circOp, biquasigroupOfMedialUnipotent_starOp]
    rw [hmed x z y z, hq z]
  · intro hleft x y; simp only [biquasigroupOfMedialUnipotent_starOp]
    calc (x * y) * q = (x * y) * (x * x) := by rw [hq x]
      _ = (x * x) * (y * x) := hmed x y x x
      _ = q * (y * x) := by rw [hq x]
      _ = y * x := hleft (y * x)

/-- Characterization of identity `(4)` among linear biquasigroups with fixed linear parameters
`(φ, ψ, α, β, a, b)`. -/
theorem law4_of_isLinearOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    {φ ψ α β : AddAut Q} {a b : Q} (hlin : B.IsLinearOver φ ψ α β a b) :
    B.Law4 ↔ (∀ x y : Q, x + y = y + x) ∧ (∀ x : Q, ψ x = -φ x) ∧
      (∀ x : Q, α x = φ (φ x)) ∧ (∀ x : Q, β x = -φ (φ x)) ∧ a = b := by
  rw [B.isLinearOver_iff] at hlin; obtain ⟨hc, hs⟩ := hlin; constructor
  · intro h4; obtain ⟨q, hcd, hsd, _, hleft⟩ := law4_unipotent_and_op h4
    have haq : a = q := by have h := hcd 0; simpa only [hc, map_zero, zero_add, add_zero] using h
    have hbq : b = q := by have h := hsd 0; simpa only [hs, map_zero, zero_add, add_zero] using h
    have hab : a = b := haq.trans hbq.symm
    have hcaa : φ a + a + ψ a = a := by have h := hcd a; simpa only [hc, haq] using h
    have hα : ∀ x : Q, α x = φ (φ x) := fun x ↦ by
      rw [B.law4_iff] at h4; have h := h4 x 0 0
      simp only [hc, hs, map_zero, zero_add, add_zero, ← hab] at h; rw [map_add] at h
      have h1 : φ (φ x) + (φ a + a + ψ a) = α x + a := by simpa only [add_assoc] using h
      rw [hcaa] at h1; exact (add_right_cancel h1).symm
    have hxx : ∀ x : Q, φ x + a + ψ x = a := fun x ↦ by
      have h := hcd x; simpa only [hc, haq] using h
    have hx0 : ∀ x : Q, α x + a = a + ψ (ψ x) := fun x ↦ by
      have h := hleft x 0; simp only [hs, hc, ← hab, map_zero, zero_add, add_zero] at h
      rw [← haq, map_add, ← add_assoc, hcaa] at h; exact h
    have hβ : ∀ x : Q, β x = -ψ (ψ x) := fun x ↦ by
      have h := hsd x; rw [hs, ← haq, ← hab, hx0 x, add_assoc] at h
      exact eq_neg_of_add_eq_zero_right (add_left_cancel (h.trans (add_zero a).symm))
    have hψ : ∀ z : Q, ψ z = -φ z := fun z ↦ by
      have h1 : φ (φ z) + a = a + ψ (ψ z) := by rw [← hα z, hx0 z]
      have h2 : φ (φ z) + a = a + -ψ (φ z) := by
        rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq (hxx (φ z))
      apply ψ.injective; rw [add_left_cancel (h1.symm.trans h2), map_neg]
    have hcomm : ∀ x y : Q, x + y = y + x := fun x y ↦ by
      have hneg_add : ∀ u v : Q, -(u + v) = -u + -v := fun u v ↦ by
        have h := ψ.map_add (φ.symm u) (φ.symm v)
        simp only [hψ, φ.apply_symm_apply, ← map_add] at h; exact h
      have hneg : ∀ u v : Q, -v + -u = -u + -v := fun u v ↦
        (neg_add_rev u v).symm.trans (hneg_add u v)
      simpa only [neg_neg] using (hneg (-x) (-y)).symm
    have hβ' : ∀ x : Q, β x = -φ (φ x) := fun x ↦ by
      rw [hβ x, hψ x, map_neg, hψ (φ x), neg_neg]
    exact ⟨hcomm, hψ, hα, hβ', hab⟩
  · rintro ⟨hcomm, hψ, hα, hβ, rfl⟩; rw [B.law4_iff]; intro x y z
    rw [hc, hc, hc, hs]; simp only [hψ, hα, hβ, ← sub_eq_add_neg]
    exact comm_law4_check hcomm φ a x y z

/-- Theorem 2.4a: A biquasigroup `B` linear over a group `(Q, +)` satisfies identity `(4)` if
and only if `(Q, +)` is commutative and there exist `φ : AddAut Q` and `a : Q` such that
`x ∘ y = φ x + a - φ y` and `x * y = φ (φ x) + a - φ (φ y)`. -/
theorem law4_of_linearOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) :
    B.Law4 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (φ : AddAut Q) (a : Q),
      (∀ x y : Q, B.circOp x y = φ x + a - φ y) ∧
        (∀ x y : Q, B.starOp x y = φ (φ x) + a - φ (φ y)) := by
  constructor
  · intro h4; rw [B.linearOver_iff] at hlin; obtain ⟨φ, ψ, α, β, a, b, h⟩ := hlin
    obtain ⟨hcomm, hψ, hα, hβ, hab⟩ := (law4_of_isLinearOver_iff h).mp h4
    rw [B.isLinearOver_iff] at h; refine ⟨hcomm, φ, a, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [h.1 x y, hψ y, sub_eq_add_neg]
    · rw [h.2 x y, hα x, hβ y, ← hab, sub_eq_add_neg]
  · rintro ⟨hcomm, φ, a, hc, hs⟩; rw [B.law4_iff]; intro x y z
    rw [hc, hc, hc, hs]; exact comm_law4_check hcomm φ a x y z

/-- Properties of a linear biquasigroup satisfying `(4)` over a commutative group: `B` is
medial, paramedial, and unipotent (with diagonal `0` when `a = 0`). -/
theorem law4_linear_properties {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    {φ : AddAut Q} {a : Q} (hc : ∀ x y : Q, B.circOp x y = φ x + a - φ y)
    (hs : ∀ x y : Q, B.starOp x y = φ (φ x) + a - φ (φ y)) :
    B.IsMedialOver ∧ B.IsParamedialOver ∧ B.IsUnipotent ∧
      (a = 0 → ∀ x : Q, B.circOp x x = 0 ∧ B.starOp x x = 0) := by
  let ψ : AddAut Q := φ.trans (negAddAut Q); let φ2 : AddAut Q := φ.trans φ
  let ψ2 : AddAut Q := φ2.trans (negAddAut Q)
  have hlin : B.IsLinearOver φ ψ φ2 ψ2 a a := by
    rw [B.isLinearOver_iff]; refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [hc]; change φ x + a - φ y = φ x + a + -(φ y); rw [sub_eq_add_neg]
    · rw [hs]; change φ (φ x) + a - φ (φ y) = φ (φ x) + a + -(φ (φ y)); rw [sub_eq_add_neg]
  have hmed : B.IsMedialOver := (B.isMedialOver_of_isLinearOver_iff hlin).mpr ⟨fun x ↦ by
    change φ (-(φ x)) = -(φ (φ x)); rw [map_neg], fun x ↦ by
    change φ2 (-(φ2 x)) = -(φ2 (φ2 x)); rw [map_neg]⟩
  have hpara : B.IsParamedialOver := (B.isParamedialOver_of_isLinearOver_iff hlin).mpr
    ⟨fun x ↦ by change φ (φ x) = -(φ (-(φ x))); rw [map_neg, neg_neg],
     fun x ↦ by change φ2 (φ2 x) = -(φ2 (-(φ2 x))); rw [map_neg, neg_neg]⟩
  have huni : B.IsUnipotent := by
    rw [B.isUnipotent_iff]; exact ⟨a, fun x ↦ by rw [hc]; abel, fun x ↦ by rw [hs]; abel⟩
  refine ⟨hmed, hpara, huni, fun ha x ↦ ?_⟩; subst ha
  exact ⟨by rw [hc]; abel, by rw [hs]; abel⟩

end Section24

section Section25

private lemma comm_law5_check {Q : Type*} [AddGroup Q]
    (hcomm : ∀ x y : Q, x + y = y + x) (ψ : AddAut Q) (b x y z : Q) :
    (x + ψ z - ψ b) + ψ (y - z + b) - ψ b = x + ψ y - ψ b := by
  have h1 : x + ψ z - ψ b = x - ψ b + ψ z := by
    rw [sub_eq_add_neg, add_assoc x, hcomm (ψ z) (-ψ b), ← add_assoc, ← sub_eq_add_neg]
  have h2 : ψ (y - z + b) = ψ y + (-ψ z + ψ b) := by
    rw [sub_eq_add_neg y z, add_assoc y, map_add, map_add, map_neg]
  rw [h1, h2, add_assoc (x - ψ b) (ψ z), ← add_assoc (ψ z) (ψ y), hcomm (ψ z) (ψ y),
    add_assoc (ψ y) (ψ z), ← add_assoc (ψ z) (-ψ z), add_neg_cancel, zero_add,
    ← add_assoc (x - ψ b), add_sub_cancel_right, sub_eq_add_neg, add_assoc x,
    hcomm (-ψ b) (ψ y), ← add_assoc, ← sub_eq_add_neg]

/-- Theorem 2.5: If a nonempty biquasigroup `(Q, ∘, *)` satisfies identity `(5)`, then `(Q, ∘)`
and `(Q, *)` share a unique common idempotent `e`, which is a right neutral element of both
quasigroups, and `(Q, *)` is unipotent with diagonal `e`. -/
theorem law5_unique_idempotent_rightNeutral_starUnipotent {Q : Type*} [Nonempty Q]
    {B : Biquasigroup Q} (h5 : B.Law5) :
    ∃ e : Q, (∀ x : Q, B.circOp x e = x) ∧ (∀ x : Q, B.starOp x e = x) ∧
      (∀ a : Q, B.circOp a a = a ↔ a = e) ∧ (∀ a : Q, B.starOp a a = a ↔ a = e) ∧
      (∀ x : Q, B.starOp x x = e) := by
  rw [B.law5_iff] at h5
  let x₀ : Q := Classical.arbitrary Q; let e : Q := B.circLdiv x₀ x₀
  have hx₀e : B.circOp x₀ e = x₀ := B.circOp_mul_ldiv x₀ x₀
  have hstar_e : ∀ y : Q, B.starOp y e = y := fun y ↦ by
    apply B.circ_mul_left_cancel (x := x₀); have h := h5 x₀ y e; rwa [hx₀e] at h
  have hcirc_e : ∀ y : Q, B.circOp y e = y := fun y ↦ by
    apply B.circ_mul_right_cancel (x := y); have h := h5 y y e; rwa [hstar_e y] at h
  have hcirc_idem : ∀ a : Q, B.circOp a a = a ↔ a = e := fun a ↦ by
    refine ⟨fun ha ↦ ?_, fun ha ↦ ha ▸ hcirc_e e⟩
    apply B.star_mul_left_cancel (x := e); rw [hstar_e e]
    apply B.circ_mul_left_cancel (x := a); have h := h5 a e a; rwa [ha] at h
  have hstar_idem : ∀ a : Q, B.starOp a a = a ↔ a = e := fun a ↦ by
    refine ⟨fun ha ↦ ?_, fun ha ↦ ha ▸ hstar_e e⟩
    apply B.circ_mul_left_cancel (x := x₀); rw [hx₀e]
    apply B.circ_mul_right_cancel (x := a); have h := h5 x₀ a a; rwa [ha] at h
  have hstar_uni : ∀ x : Q, B.starOp x x = e := fun x ↦ by
    apply B.circ_mul_left_cancel (x := B.circOp x x)
    rw [hcirc_e (B.circOp x x)]; exact h5 x x x
  exact ⟨e, hcirc_e, hstar_e, hcirc_idem, hstar_idem, hstar_uni⟩

/-- Biquasigroup on a group `G` with `x ∘ y = x * y` and `x *' y = y⁻¹ * x`, satisfying
identity `(5)`. -/
def groupLaw5Biquasigroup (G : Type*) [Group G] : Biquasigroup G where
  circ := Group.toLoop.toQuasigroup
  star :=
    { mul := fun x y ↦ y⁻¹ * x, ldiv := fun x b ↦ x * b⁻¹, rdiv := fun b y ↦ y * b
      mul_ldiv_cancel := fun x b ↦ by change (x * b⁻¹)⁻¹ * x = b; group
      ldiv_mul_cancel := fun x y ↦ by change x * (y⁻¹ * x)⁻¹ = y; group
      rdiv_mul_cancel := fun b y ↦ by change y⁻¹ * (y * b) = b; group
      mul_rdiv_cancel := fun x y ↦ by change y * (y⁻¹ * x) = x; group }

@[simp, grind =] theorem groupLaw5Biquasigroup_circOp {G : Type*} [Group G] (x y : G) :
    (groupLaw5Biquasigroup G).circOp x y = x * y := by unfold groupLaw5Biquasigroup; rfl

@[simp, grind =] theorem groupLaw5Biquasigroup_starOp {G : Type*} [Group G] (x y : G) :
    (groupLaw5Biquasigroup G).starOp x y = y⁻¹ * x := by unfold groupLaw5Biquasigroup; rfl

/-- Example: On any group `G`, the biquasigroup `x ∘ y = x * y`, `x *' y = y⁻¹ * x` satisfies
`(5)` and has `(G, *')` unipotent (`x *' x = 1`), `(G, ∘)` unipotent iff `G` is Boolean, `1`
left neutral for `∘`, and a left neutral element for `*'` iff `G` is Boolean. -/
theorem law5_group_example {G : Type*} [Group G] :
    let B := groupLaw5Biquasigroup G
    B.Law5 ∧ (∀ x : G, B.starOp x x = 1) ∧
      (@Quasigroup.IsUnipotent G B.circ.toMul ↔ ∀ x : G, x * x = 1) ∧
      (∀ x : G, B.circOp 1 x = x) ∧
      ((∃ e : G, ∀ x : G, B.starOp e x = x) ↔ ∀ x : G, x * x = 1) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(groupLaw5Biquasigroup G).law5_iff]
    intro x y z; simp only [groupLaw5Biquasigroup_circOp, groupLaw5Biquasigroup_starOp]; group
  · intro x; simp only [groupLaw5Biquasigroup_starOp, inv_mul_cancel]
  · rw [@Quasigroup.isUnipotent_iff G (groupLaw5Biquasigroup G).circ.toMul]; constructor
    · rintro ⟨q, hq⟩ x; have h1 : (groupLaw5Biquasigroup G).circOp 1 1 = q := hq 1
      rw [groupLaw5Biquasigroup_circOp, mul_one] at h1; exact (hq x).trans h1.symm
    · intro h; exact ⟨1, h⟩
  · intro x; simp only [groupLaw5Biquasigroup_circOp, one_mul]
  · constructor
    · rintro ⟨e, he⟩ x; have h1 : (groupLaw5Biquasigroup G).starOp e 1 = 1 := he 1
      simp only [groupLaw5Biquasigroup_starOp, inv_one, one_mul] at h1
      have hx := he x; simp only [groupLaw5Biquasigroup_starOp, h1, mul_one] at hx
      rw [congrArg (· * x) hx.symm, inv_mul_cancel]
    · intro h; refine ⟨1, fun x ↦ ?_⟩
      simp only [groupLaw5Biquasigroup_starOp, mul_one]; exact inv_eq_iff_mul_eq_one.mpr (h x)

/-- Concrete separating witness on `Multiplicative (ZMod 3)` of a biquasigroup satisfying `(5)`
where `(Q, *)` is unipotent, `(Q, ∘)` is not unipotent, `(Q, ∘)` has a left neutral element,
and `(Q, *)` has no left neutral element. -/
theorem exists_law5_circ_not_unipotent :
    ∃ B : Biquasigroup (Multiplicative (ZMod 3)),
      B.Law5 ∧ (∃ q : Multiplicative (ZMod 3), ∀ x, B.starOp x x = q) ∧
        ¬ (∃ q : Multiplicative (ZMod 3), ∀ x, B.circOp x x = q) ∧
        (∃ e : Multiplicative (ZMod 3), ∀ x, B.circOp e x = x) ∧
        ¬ (∃ e : Multiplicative (ZMod 3), ∀ x, B.starOp e x = x) := by
  obtain ⟨h5, hs, hu, hc1, hsl⟩ := law5_group_example (G := Multiplicative (ZMod 3))
  have hnot_bool : ¬ (∀ x : Multiplicative (ZMod 3), x * x = 1) := by
    intro h; have h1 := h (Multiplicative.ofAdd 1)
    have h2 : (1 : ZMod 3) + 1 = 0 := congrArg Multiplicative.toAdd h1; revert h2; decide
  refine ⟨groupLaw5Biquasigroup (Multiplicative (ZMod 3)), h5, ⟨1, hs⟩, ?_, ⟨1, hc1⟩, ?_⟩
  · intro hc; exact hnot_bool (hu.mp hc)
  · intro hs'; exact hnot_bool (hsl.mp hs')

/-- Corollary of Theorem 2.5: If a biquasigroup `(Q, ∘, *)` satisfies `(5)` and at least one of
`(Q, ∘)` or `(Q, *)` is idempotent, then `Q` is a subsingleton. -/
theorem law5_subsingleton_of_idempotent {Q : Type*} {B : Biquasigroup Q} (h5 : B.Law5)
    (hidem : (∀ x : Q, B.circOp x x = x) ∨ (∀ x : Q, B.starOp x x = x)) : Subsingleton Q := by
  rw [subsingleton_iff]; intro x y; have : Nonempty Q := ⟨x⟩
  obtain ⟨e, _, _, hc, hs, _⟩ := law5_unique_idempotent_rightNeutral_starUnipotent h5
  rcases hidem with h | h
  · exact ((hc x).mp (h x)).trans ((hc y).mp (h y)).symm
  · exact ((hs x).mp (h x)).trans ((hs y).mp (h y)).symm

/-- Proposition: If a biquasigroup `(Q, ∘, *)` satisfies `(5)` and `(Q, ∘)` is a Ward
quasigroup, then `(Q, ∘) = (Q, *)`. -/
theorem law5_circ_eq_star_of_isWard {Q : Type*} {B : Biquasigroup Q} (h5 : B.Law5)
    (hW : @Quasigroup.IsWard Q B.circ.toMul) : B.circ = B.star := by
  refine (congrArg Biquasigroup.star (Biquasigroup.ext_ops (B₁ := B) (B₂ := ⟨B.circ, B.circ⟩)
    (fun _ _ ↦ rfl) fun x y ↦ ?_)).symm
  have hne : Nonempty Q := ⟨x⟩
  let w : Q := @Quasigroup.wardNeutral Q B.circ hne hW
  have hww : B.circOp y y = w := @Quasigroup.mul_self_eq_wardNeutral Q B.circ hne hW y
  have hswap : B.circOp w (B.circOp x y) = B.circOp y x :=
    @Quasigroup.wardNeutral_mul_mul Q B.circ hne hW x y
  rw [B.law5_iff] at h5
  have h1 : B.circOp w (B.starOp x y) = B.circOp y x := by rw [← hww]; exact h5 y x y
  exact B.circ_mul_left_cancel (h1.trans hswap.symm)

/-- Proposition: If a biquasigroup `(Q, ∘, *)` satisfies `(5)` and `(Q, ∘)` is medial and
unipotent, then `(Q, ∘) = (Q, *)`. -/
theorem law5_circ_eq_star_of_medial_unipotent {Q : Type*} {B : Biquasigroup Q} (h5 : B.Law5)
    (hmed : @Quasigroup.IsMedial Q B.circ.toMul)
    (huni : @Quasigroup.IsUnipotent Q B.circ.toMul) : B.circ = B.star := by
  refine (congrArg Biquasigroup.star (Biquasigroup.ext_ops (B₁ := B) (B₂ := ⟨B.circ, B.circ⟩)
    (fun _ _ ↦ rfl) fun x y ↦ ?_)).symm
  have : Nonempty Q := ⟨x⟩
  obtain ⟨e, he, _, _, _, _⟩ := law5_unique_idempotent_rightNeutral_starUnipotent h5
  rw [@Quasigroup.isUnipotent_iff Q B.circ.toMul] at huni; obtain ⟨q, hq⟩ := huni
  have hqe : q = e := (hq e).symm.trans (he e)
  rw [@Quasigroup.isMedial_iff Q B.circ.toMul] at hmed; rw [B.law5_iff] at h5
  let z := B.circLdiv x (B.starOp x y)
  have hz : B.circOp x z = B.starOp x y := B.circOp_mul_ldiv x (B.starOp x y)
  have h1 : B.circOp (B.circOp x x) e = B.circOp (B.circOp x x) (B.circOp y z) := by
    calc B.circOp (B.circOp x x) e = B.circOp x x := he (B.circOp x x)
      _ = B.circOp (B.circOp x y) (B.starOp x y) := (h5 x x y).symm
      _ = B.circOp (B.circOp x y) (B.circOp x z) := by rw [hz]
      _ = B.circOp (B.circOp x x) (B.circOp y z) := hmed x y x z
  have h2 : B.circOp y y = B.circOp y z := by
    change @HMul.hMul Q Q Q (@instHMul Q B.circ.toMul) y y = B.circOp y z
    rw [hq y, hqe]; exact B.circ_mul_left_cancel h1
  have hyz : y = z := B.circ_mul_left_cancel h2; rw [← hz, ← hyz]; rfl

/-- Characterization of identity `(5)` among linear biquasigroups with fixed linear parameters
`(φ, ψ, α, β, a, b)`. -/
theorem law5_of_isLinearOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    {φ ψ α β : AddAut Q} {a b : Q} (hlin : B.IsLinearOver φ ψ α β a b) :
    B.Law5 ↔ (∀ x y : Q, x + y = y + x) ∧ (∀ x : Q, φ x = x) ∧
      (∀ x : Q, α x = x) ∧ (∀ x : Q, β x = -x) ∧ a = -ψ b := by
  rw [B.isLinearOver_iff] at hlin; obtain ⟨hc, hs⟩ := hlin; constructor
  · intro h5
    obtain ⟨e, he1, he2, _, _, hstar_uni⟩ := law5_unique_idempotent_rightNeutral_starUnipotent h5
    have hbe : b = e := by
      have h := hstar_uni 0; simpa only [hs, map_zero, zero_add, add_zero] using h
    have hbβ : b + β b = 0 := by
      have h := he2 0; simpa only [hs, ← hbe, map_zero, zero_add] using h
    have hα : ∀ x : Q, α x = x := fun x ↦ by
      have h := he2 x; rw [hs, ← hbe, add_assoc, hbβ, add_zero] at h; exact h
    have haψ : a + ψ b = 0 := by
      have h := he1 0; simpa only [hc, ← hbe, map_zero, zero_add] using h
    have ha : a = -ψ b := eq_neg_of_add_eq_zero_left haψ; rw [B.law5_iff] at h5
    have hφa : φ a = a := by
      have h := h5 0 0 0
      simp only [hc, hs, map_zero, zero_add, add_zero, add_assoc, haψ] at h; exact h
    have hφ : ∀ x : Q, φ x = x := fun x ↦ by
      have h := h5 x 0 0; simp only [hc, hs, map_zero, zero_add, add_zero] at h
      rw [map_add] at h; simp only [add_assoc, haψ, hφa, add_zero] at h
      exact φ.injective (add_right_cancel h)
    have hβ : ∀ z : Q, β z = -z := fun z ↦ by
      have h := h5 0 0 z; simp only [hc, hs, hφ, map_zero, zero_add, map_add] at h
      have h1 : ψ z + (a + ψ b) + ψ (β z) = 0 := by
        have h' : a + (ψ z + (a + ψ b) + ψ (β z)) = a + 0 := by
          simpa only [add_assoc, add_zero] using h
        exact add_left_cancel h'
      rw [haψ, add_zero, ← map_add] at h1
      exact eq_neg_of_add_eq_zero_right (ψ.injective (h1.trans (map_zero ψ).symm))
    have hcomm : ∀ x y : Q, x + y = y + x := fun x y ↦ by
      have h := β.map_add (-x) (-y); simp only [hβ, neg_neg] at h
      exact (neg_add_rev (-x) (-y)).symm.trans h |>.symm |>.trans (by rw [neg_neg, neg_neg])
    exact ⟨hcomm, hφ, hα, hβ, ha⟩
  · rintro ⟨hcomm, hφ, hα, hβ, rfl⟩; rw [B.law5_iff]; intro x y z
    have hx : ∀ u v : Q, B.circOp u v = u + ψ v - ψ b := fun u v ↦ by
      rw [hc, hφ, add_assoc, hcomm (-ψ b) (ψ v), ← add_assoc, ← sub_eq_add_neg]
    have hy : ∀ u v : Q, B.starOp u v = u - v + b := fun u v ↦ by
      rw [hs, hα, hβ, add_assoc, hcomm b (-v), ← add_assoc, ← sub_eq_add_neg]
    rw [hx, hx, hx, hy]; exact comm_law5_check hcomm ψ b x y z

/-- Proposition: A biquasigroup `B` linear over a group `(Q, +)` satisfies identity `(5)` if and
only if `(Q, +)` is commutative and there exist `ψ : AddAut Q` and `b : Q` such that
`x ∘ y = x + ψ y - ψ b` and `x * y = x - y + b`. -/
theorem law5_of_linearOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) :
    B.Law5 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (ψ : AddAut Q) (b : Q),
      (∀ x y : Q, B.circOp x y = x + ψ y - ψ b) ∧ (∀ x y : Q, B.starOp x y = x - y + b) := by
  constructor
  · intro h5; rw [B.linearOver_iff] at hlin; obtain ⟨φ, ψ, α, β, a, b, h⟩ := hlin
    obtain ⟨hcomm, hφ, hα, hβ, ha⟩ := (law5_of_isLinearOver_iff h).mp h5
    rw [B.isLinearOver_iff] at h; refine ⟨hcomm, ψ, b, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [h.1 x y, hφ x, ha, add_assoc, hcomm (-ψ b) (ψ y), ← add_assoc, ← sub_eq_add_neg]
    · rw [h.2 x y, hα x, hβ y, add_assoc, hcomm b (-y), ← add_assoc, ← sub_eq_add_neg]
  · rintro ⟨hcomm, ψ, b, hc, hs⟩; rw [B.law5_iff]; intro x y z
    rw [hc, hc, hc, hs]; exact comm_law5_check hcomm ψ b x y z

/-- Properties of a linear biquasigroup satisfying `(5)` over a commutative group: `B` is
medial, `b` is a common right neutral element of `(Q, ∘)` and `(Q, *)`, and `B` is paramedial
if and only if `ψ² = id`. -/
theorem law5_linear_properties {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    {ψ : AddAut Q} {b : Q} (hc : ∀ x y : Q, B.circOp x y = x + ψ y - ψ b)
    (hs : ∀ x y : Q, B.starOp x y = x - y + b) :
    B.IsMedialOver ∧ (∀ x : Q, B.circOp x b = x) ∧ (∀ x : Q, B.starOp x b = x) ∧
      (B.IsParamedialOver ↔ ∀ x : Q, ψ (ψ x) = x) := by
  have hlin : B.IsLinearOver (AddEquiv.refl Q) ψ (AddEquiv.refl Q) (negAddAut Q) (-ψ b) b := by
    rw [B.isLinearOver_iff]; refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [hc]; simp only [AddEquiv.refl_apply]; abel
    · rw [hs]; simp only [AddEquiv.refl_apply, negAddAut_apply]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (B.isMedialOver_of_isLinearOver_iff hlin).mpr ⟨fun _ ↦ rfl, fun _ ↦ by
      simp only [AddEquiv.refl_apply]⟩
  · intro x; rw [hc, add_sub_cancel_right]
  · intro x; rw [hs, sub_add_cancel]
  · rw [B.isParamedialOver_of_isLinearOver_iff hlin]
    simp only [AddEquiv.refl_apply, negAddAut_apply, neg_neg]
    exact ⟨fun h x ↦ (h.1 x).symm, fun h ↦ ⟨fun x ↦ (h x).symm, fun _ ↦ trivial⟩⟩

end Section25

end Papers.arxiv_2105_05505
