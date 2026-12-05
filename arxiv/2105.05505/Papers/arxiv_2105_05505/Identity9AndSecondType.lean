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
# Identity (9) and Linear Biquasigroups of the Second Type

Sections 2.9--2.10 of Dudek and Monzo (`arXiv:2105.05505`): identity `(9)`, repair of
Theorem 2.9 part 2, `ZMod n` classifications, and second-type reductions under `(2)`--`(9)`.

## Source correspondence (`main.tex`)
- `419-430`: `law9_idempotent_unique_and_rightNeutral`, `law9_star_idempotent_unique`,
  `law9_circ_eq_star_and_ward_of_star_unipotent`.
- `432-463`: `law9_zmod5_ofZMod_counterexample`, `law9_literal_rightNeutral_counterexample`,
  `law9_not_literal_rightNeutral`, `law9_repaired_of_linearOver`, `law9_of_comm_repaired`,
  `law9_of_linearOver_iff*`, `law9_zmod_iff`, `law9_zmod_coprime_iff`, `law9_zmod_sq_add_one_*`.
- `465-508`: `*LinearSecondOver*`, `isWardDouble_of_linearSecondOver*`, `law3_of_linear*`,
  `law4_of_linearSecondOver*`..`law9_of_linearSecondOver*`,
  `linearSecondOver_comm_and_linearOver_of_laws`.

## Formalization notes
- Theorem 2.9 part 2 (`main.tex:433`): literal `e = -φ⁻¹ b` (`-1` on `ZMod 5` with `β x = 2x`,
  `b = 1`) fails right neutrality; sharp repair `e = -β⁻¹ b`.
- Section 2.10 (`main.tex:476`): `a + ψ b = 0` yields `ψ b = -a` (not `φ b = -a`), giving `b`
  central when `a` is central.
-/

public section

namespace Papers.arxiv_2105_05505

/-! ### Private Algebraic Helpers -/

@[instance_reducible]
private def localAddCommGroup {Q : Type*} (g : AddGroup Q)
    (hcomm : ∀ x y : Q, x + y = y + x) : AddCommGroup Q := { g with add_comm := hcomm }

private def negAddAut (Q : Type*) [AddCommGroup Q] : AddAut Q :=
  ⟨⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩, neg_add⟩

private lemma comm_of_neg_aut {Q : Type*} [AddGroup Q] (ψ : AddAut Q)
    (hneg : ∀ x : Q, ψ x = -x) : ∀ x y : Q, x + y = y + x := fun x y ↦ by
  have h := ψ.map_add (-y) (-x); rwa [hneg, hneg, hneg, neg_add_rev, neg_neg, neg_neg] at h

private lemma comm_of_conj_neg_hom {Q : Type*} [AddGroup Q] (f g : AddAut Q) (c d : Q)
    (hdc : d + c = 0) (hfg : ∀ z : Q, f z = c + -(g z) + d) :
    ∀ u v : Q, u + v = v + u := fun u v ↦ by
  obtain ⟨x, rfl⟩ := g.surjective u; obtain ⟨y, rfl⟩ := g.surjective v
  have h := hfg (y + x); rw [f.map_add, hfg y, hfg x, g.map_add, neg_add_rev] at h
  have hl : (c + -(g y) + d) + (c + -(g x) + d) = c + -(g y) + -(g x) + d := by
    simp only [add_assoc]; rw [← add_assoc d c (-(g x) + d), hdc, zero_add]
  rw [hl, show c + (-(g x) + -(g y)) + d = c + -(g x) + -(g y) + d by simp [add_assoc]] at h
  have h1 := add_right_cancel h; simp only [add_assoc] at h1
  exact neg_inj.mp (by rw [neg_add_rev (g x), neg_add_rev (g y)]; exact add_left_cancel h1)

private lemma isWardDouble_of_comm_form {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    (ψ α : AddAut Q) (a b : Q) (hc : ∀ x y : Q, B.circOp x y = x + ψ y + a)
    (hs : ∀ x y : Q, B.starOp x y = α x - α y + b) : B.IsWardDouble := by
  rw [Biquasigroup.isWardDouble_iff]; intro x y z; simp only [hs, hc, map_add]; abel
private lemma isWard_of_comm_sub_add {Q : Type*} [AddCommGroup Q] (q : Quasigroup Q) (a : Q)
    (hm : ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = x - y + a) :
    @Quasigroup.IsWard Q q.toMul := by
  rw [@Quasigroup.isWard_iff Q q.toMul]; intro x y z; simp only [hm]; abel
private lemma law4_of_comm_form {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    (φ : AddAut Q) (a : Q) (hc : ∀ x y : Q, B.circOp x y = φ x - φ y + a)
    (hs : ∀ x y : Q, B.starOp x y = φ (φ x) - φ (φ y) + a) : B.Law4 := by
  rw [Biquasigroup.law4_iff]; intro x y z; simp only [hc, hs, map_sub, map_add]; abel
private lemma law5_of_comm_form {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    (ψ : AddAut Q) (b : Q) (hc : ∀ x y : Q, B.circOp x y = x + ψ y - ψ b)
    (hs : ∀ x y : Q, B.starOp x y = x - y + b) : B.Law5 := by
  rw [Biquasigroup.law5_iff]; intro x y z; simp only [hc, hs, map_sub, map_add]; abel
private lemma law6_of_comm_form {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    (φ : AddAut Q) (a : Q) (hc : ∀ x y : Q, B.circOp x y = φ x - φ y + a)
    (hs : ∀ x y : Q, B.starOp x y = x - y + a) : B.Law6 := by
  rw [Biquasigroup.law6_iff]; intro x y z; simp only [hs, hc]; abel
private lemma law7_of_comm_form {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    (φ ψ : AddAut Q) (a b : Q) (hcond : ∀ x : Q, φ (ψ x) + ψ (ψ (φ (φ x))) = 0)
    (hconst : φ a + a + ψ b = b) (hc : ∀ x y : Q, B.circOp x y = φ x + ψ y + a)
    (hs : ∀ x y : Q, B.starOp x y = φ (φ x) + ψ (φ (φ y)) + b) : B.Law7 := by
  rw [Biquasigroup.law7_iff]; intro x y z; simp only [hc, hs, map_add]
  rw [show φ (φ x) + φ (ψ z) + φ a + (ψ (φ (φ y)) + ψ (ψ (φ (φ z))) + ψ b) + a =
      φ (φ x) + ψ (φ (φ y)) + (φ (ψ z) + ψ (ψ (φ (φ z)))) + (φ a + a + ψ b) by abel,
    hcond z, hconst, add_zero]
private lemma law8_of_comm_form {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    (φ : AddAut Q) (a b : Q) (hc : ∀ x y : Q, B.circOp x y = φ x - y + a)
    (hs : ∀ x y : Q, B.starOp x y = x - y + b) : B.Law8 := by
  rw [Biquasigroup.law8_iff]; intro x y z; simp only [hs, hc]; abel
private lemma zmod_sq_add_one_eq (a : ℕ) : (a : ZMod (a ^ 2 + 1)) ^ 2 = -1 := by
  have h : ((a ^ 2 + 1 : ℕ) : ZMod (a ^ 2 + 1)) = 0 := ZMod.natCast_self (a ^ 2 + 1)
  push_cast at h; exact eq_neg_of_add_eq_zero_left h

/-! ### Section 2.9: Identity (9) and Repaired Theorem 2.9 -/

/-- **Theorem 2.9, part 1** (`main.tex:419-423`, first `\label{T29}`): `(Q, ∘)` and `(Q, *)`
under `(9)` share at most one idempotent, which is common right neutral. -/
theorem law9_idempotent_unique_and_rightNeutral {Q : Type*} {B : Biquasigroup Q}
    (h9 : B.Law9) :
    (∀ a : Q, B.circOp a a = a ↔ B.starOp a a = a) ∧
    (∀ a b : Q, B.circOp a a = a → B.circOp b b = b → a = b) ∧
    (∀ a : Q, B.starOp a a = a →
      (∀ x : Q, B.circOp x a = x) ∧ (∀ x : Q, B.starOp x a = x)) := by
  rw [Biquasigroup.law9_iff] at h9
  have hiff : ∀ a : Q, B.circOp a a = a ↔ B.starOp a a = a := fun a ↦
    ⟨fun hca ↦ B.star_mul_left_cancel (by have h := h9 a a a; rwa [hca] at h),
     fun hsa ↦ B.star_mul_right_cancel (by have h := h9 a a a; nth_rw 1 [hsa] at h; exact h)⟩
  have hright : ∀ a : Q, B.starOp a a = a →
      (∀ x : Q, B.circOp x a = x) ∧ (∀ x : Q, B.starOp x a = x) := fun a hsa ↦ by
    have hc : ∀ x : Q, B.circOp x a = x :=
      fun x ↦ B.star_mul_right_cancel (by have h := h9 x a a; rwa [hsa] at h)
    exact ⟨hc, fun x ↦ B.star_mul_left_cancel (by have h := h9 x x a; rwa [hc x] at h)⟩
  exact ⟨hiff, fun a b hca hcb ↦
    B.circ_mul_left_cancel (hca.trans ((hright b ((hiff b).mp hcb)).1 a).symm), hright⟩

/-- Uniqueness of idempotents for `(Q, *)` under identity `(9)`. -/
theorem law9_star_idempotent_unique {Q : Type*} {B : Biquasigroup Q}
    (h9 : B.Law9) {a b : Q} (ha : B.starOp a a = a) (hb : B.starOp b b = b) : a = b :=
  let h := law9_idempotent_unique_and_rightNeutral h9
  h.2.1 a b ((h.1 a).mpr ha) ((h.1 b).mpr hb)

/-- **Corollary** (`main.tex:425-430`): if `(Q, ∘, *)` satisfies `(9)` and `(Q, *)` is
unipotent, then `(Q, ∘) = (Q, *)` and `(Q, ∘)` is a Ward quasigroup. -/
theorem law9_circ_eq_star_and_ward_of_star_unipotent {Q : Type*} {B : Biquasigroup Q}
    (h9 : B.Law9) (huni : @Quasigroup.IsUnipotent Q B.star.toMul) :
    B.circ = B.star ∧ @Quasigroup.IsWard Q B.circ.toMul := by
  rw [@Quasigroup.isUnipotent_iff Q B.star.toMul] at huni; obtain ⟨a, ha⟩ := huni
  have hsa : ∀ x : Q, B.starOp x x = a := ha
  have hright := (law9_idempotent_unique_and_rightNeutral h9).2.2 a (hsa a)
  rw [Biquasigroup.law9_iff] at h9
  have heq : ∀ x y : Q, B.circOp x y = B.starOp x y := fun x y ↦ calc
    B.circOp x y = B.starOp (B.circOp x y) a := (hright.2 (B.circOp x y)).symm
    _ = B.starOp (B.circOp x y) (B.starOp y y) := by rw [hsa y]
    _ = B.starOp x y := h9 x y y
  let B' : Biquasigroup Q := ⟨B.star, B.star⟩
  refine ⟨congrArg Biquasigroup.circ
    (Biquasigroup.ext_ops (B₁ := B) (B₂ := B') heq (fun _ _ ↦ rfl)), ?_⟩
  rw [@Quasigroup.isWard_iff Q B.circ.toMul]; intro x y z
  change B.circOp (B.circOp x z) (B.circOp y z) = B.circOp x y
  rw [heq (B.circOp x z) (B.circOp y z), heq y z, h9 x y z, ← heq x y]

private lemma law9_finish_of_comm {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    {φ ψ α β : AddAut Q} {a b : Q} (hc : ∀ x y : Q, B.circOp x y = φ x + a + ψ y)
    (hs : ∀ x y : Q, B.starOp x y = α x + b + β y) (hφ : ∀ x : Q, φ x = x)
    (h000 : α a + b + β b = b) (hconj : ∀ y : Q, β (α y) + β b = β b + β y)
    (he91 : ∀ y z : Q, α a + α (ψ z) + b + β (α y) + β b + β (β z) = b + β y) :
    (∀ x y : Q, B.circOp x y = x - β (β y) - β b) ∧
      (∀ x y : Q, B.starOp x y = x + β y + b) := by
  have hα : ∀ y : Q, α y = y := fun y ↦ by
    have h := hconj y; rw [add_comm (β b) (β y)] at h; exact β.injective (add_right_cancel h)
  have ha : a = -β b := eq_neg_of_add_eq_zero_left <| by
    rw [hα a] at h000; calc a + β b = a + b + β b - b := by abel
      _ = 0 := by rw [h000, sub_self]
  have hψ : ∀ z : Q, ψ z = -β (β z) := fun z ↦ eq_neg_of_add_eq_zero_left <| by
    have h := he91 0 z; simp only [map_zero, add_zero, hα, ha] at h
    calc ψ z + β (β z) = -β b + ψ z + b + β b + β (β z) - b := by abel
      _ = 0 := by rw [h, sub_self]
  exact ⟨fun x y ↦ by rw [hc x y, hφ x, ha, hψ y]; abel, fun x y ↦ by rw [hs x y, hα x]; abel⟩

/-- Converse of **Theorem 2.9, part 2** (`main.tex:435-436`): `(9)`, mediality, `e = -β⁻¹ b`. -/
theorem law9_of_comm_repaired {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    (β : AddAut Q) (b : Q) (hc : ∀ x y : Q, B.circOp x y = x - β (β y) - β b)
    (hs : ∀ x y : Q, B.starOp x y = x + β y + b) :
    B.IsMedialOver ∧ B.Law9 ∧
      (∀ x : Q, B.circOp x (-β.symm b) = x) ∧ (∀ x : Q, B.starOp x (-β.symm b) = x) := by
  have hlin : B.IsLinearOver 0 (negAddAut Q + (β + β)) 0 β (-β b) b := by
    rw [Biquasigroup.isLinearOver_iff]
    exact ⟨fun x y ↦ by rw [hc x y]; change x - β (β y) - β b = x + (-β b) + -(β (β y)); abel,
      fun x y ↦ by rw [hs x y]; change x + β y + b = x + b + β y; abel⟩
  have hmed := (Biquasigroup.isMedialOver_of_isLinearOver_iff hlin).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h9 : B.Law9 := by
    rw [Biquasigroup.law9_iff]; intro x y z; rw [hs, hc x z, hs y z, hs, map_add, map_add]; abel
  exact ⟨hmed, h9, fun x ↦ by rw [hc x (-β.symm b), map_neg, map_neg, β.apply_symm_apply]; abel,
    fun x ↦ by rw [hs x (-β.symm b), map_neg, β.apply_symm_apply]; abel⟩

/-- Forward **Theorem 2.9, part 2** (`main.tex:432-456`): linear `(9)` forces `(Q, +)`
commutative, `B` medial, `x ∘ y = x - β² y - β b`, `x * y = x + β y + b`, `e = -β⁻¹ b`. -/
theorem law9_repaired_of_linearOver {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) (h9 : B.Law9) :
    (∀ x y : Q, x + y = y + x) ∧ B.IsMedial ∧
      ∃ (β : AddAut Q) (b : Q), (∀ x y : Q, B.circOp x y = x - β (β y) - β b) ∧
        (∀ x y : Q, B.starOp x y = x + β y + b) ∧
        let e := -β.symm b; (∀ x : Q, B.circOp x e = x) ∧ (∀ x : Q, B.starOp x e = x) := by
  simp only [Biquasigroup.linearOver_iff, Biquasigroup.isLinearOver_iff] at hlin
  obtain ⟨φ, ψ, α, β, a, b, hc, hs⟩ := hlin; rw [Biquasigroup.law9_iff] at h9
  have h000 : α a + b + β b = b := by simpa [hc, hs] using h9 0 0 0
  have hφ : ∀ x : Q, φ x = x := fun x ↦ by
    have h := h9 x 0 0; simp only [hc, hs, map_zero, add_zero, zero_add] at h
    rw [α.map_add, add_assoc (α (φ x) + α a) b (β b), add_assoc (α (φ x)) (α a) (b + β b),
      ← add_assoc (α a) b (β b), h000] at h; exact α.injective (add_right_cancel h)
  have he91 : ∀ y z : Q, α a + α (ψ z) + b + β (α y) + β b + β (β z) = b + β y := fun y z ↦ by
    simpa [hc, hs, map_zero, zero_add, α.map_add, β.map_add, ← add_assoc] using h9 0 y z
  have hconj : ∀ y : Q, β (α y) + β b = β b + β y := fun y ↦ by
    have h := he91 y 0; simp only [map_zero, add_zero] at h
    rw [show b + β y = α a + b + β b + β y by rw [h000]] at h
    simp only [add_assoc] at h; exact add_left_cancel (add_left_cancel h)
  have he92 : ∀ v z : Q, α a + α (ψ z) + b + β b + β v + β (β z) = b + β v := fun v z ↦ by
    have h := he91 v z; rw [add_assoc (α a + α (ψ z) + b) (β (α v)) (β b), hconj v] at h
    simpa [add_assoc] using h
  have hcomm : ∀ u w : Q, u + w = w + u := fun u w ↦ by
    obtain ⟨z, rfl⟩ := β.surjective u; obtain ⟨z', rfl⟩ := β.surjective z
    obtain ⟨v, rfl⟩ := β.surjective w
    have h0 : α a + α (ψ z') + b + β b + β (β z') = b := by
      simpa [map_zero, add_zero] using he91 0 z'
    have h := (show α a + α (ψ z') + b + β b + β (β z') + β v = b + β v by rw [h0]).trans
      (he92 v z').symm; simp only [add_assoc] at h
    exact add_left_cancel (add_left_cancel (add_left_cancel (add_left_cancel h)))
  let grp := localAddCommGroup ‹AddGroup Q› hcomm
  obtain ⟨hc', hs'⟩ := @law9_finish_of_comm Q grp B φ ψ α β a b hc hs hφ h000 hconj he91
  have hrep := @law9_of_comm_repaired Q grp B β b hc' hs'
  exact ⟨hcomm, B.isMedial_iff.mpr ⟨grp, hrep.1⟩, β, b, hc', hs', hrep.2.2.1, hrep.2.2.2⟩

/-- Characterization of identity `(9)` for a linear biquasigroup (`main.tex:432-436`). -/
theorem law9_of_linearOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) :
    B.Law9 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (β : AddAut Q) (b : Q),
      (∀ x y : Q, B.circOp x y = x - β (β y) - β b) ∧
      (∀ x y : Q, B.starOp x y = x + β y + b) :=
  ⟨fun h9 ↦ let ⟨hcomm, _, β, b, hc, hs, _⟩ := law9_repaired_of_linearOver hlin h9
    ⟨hcomm, β, b, hc, hs⟩,
   fun ⟨hcomm, β, b, hc, hs⟩ ↦
    (@law9_of_comm_repaired Q (localAddCommGroup ‹AddGroup Q› hcomm) B β b hc hs).2.1⟩

/-- Repaired **Theorem 2.9, part 2** (`main.tex:432-456`) with mediality and `e = -β⁻¹ b`. -/
theorem law9_of_linearOver_iff_repaired {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (hlin : B.LinearOver) :
    B.Law9 ↔ (∀ x y : Q, x + y = y + x) ∧ B.IsMedial ∧ ∃ (β : AddAut Q) (b : Q),
      (∀ x y : Q, B.circOp x y = x - β (β y) - β b) ∧
      (∀ x y : Q, B.starOp x y = x + β y + b) ∧
      let e := -β.symm b; (∀ x : Q, B.circOp x e = x) ∧ (∀ x : Q, B.starOp x e = x) :=
  ⟨law9_repaired_of_linearOver hlin,
    fun ⟨hcomm, _, β, b, hc, hs, _⟩ ↦ (law9_of_linearOver_iff hlin).mpr ⟨hcomm, β, b, hc, hs⟩⟩

/-- Counterexample on `ZMod 5` (`main.tex:433`) via `Biquasigroup.ofZMod`:
`e_lit = -φ⁻¹ b = -1` fails right neutrality while `-β⁻¹ b` is common right neutral. -/
theorem law9_zmod5_ofZMod_counterexample
    (h1 : IsUnit (1 : ZMod 5)) (hm4 : IsUnit (-4 : ZMod 5)) (h2 : IsUnit (2 : ZMod 5)) :
    let B := Biquasigroup.ofZMod (1 : ZMod 5) (-4) (-2) 1 2 1 h1 hm4 h1 h2
    let φ : AddAut (ZMod 5) := 0; let ψ : AddAut (ZMod 5) := (AddAut.mulLeft hm4.unit).toAdd
    let β : AddAut (ZMod 5) := (AddAut.mulLeft h2.unit).toAdd
    B.IsLinearOver φ ψ φ β (-2) 1 ∧ B.Law9 ∧ B.IsMedialOver ∧
      (∀ x y : ZMod 5, B.circOp x y = x - β (β y) - β 1) ∧
      (∀ x y : ZMod 5, B.starOp x y = x + β y + 1) ∧ -φ.symm (1 : ZMod 5) = -1 ∧
      B.starOp 0 (-φ.symm 1) ≠ 0 ∧ B.circOp 0 (-φ.symm 1) ≠ 0 ∧
      (∀ x : ZMod 5, B.circOp x (-β.symm 1) = x) ∧
      (∀ x : ZMod 5, B.starOp x (-β.symm 1) = x) := by
  intro B φ ψ β
  have hφ : φ = (AddAut.mulLeft h1.unit).toAdd := by ext x; change x = _ * x; simp
  have hβ : ∀ x : ZMod 5, β x = 2 * x := fun x ↦ by change (h2.unit : ZMod 5) * x = 2 * x; simp
  have hc : ∀ x y : ZMod 5, B.circOp x y = x - β (β y) - β 1 :=
    fun x y ↦ by rw [Biquasigroup.ofZMod_circOp, hβ (β y), hβ y, hβ 1]; ring
  have hs : ∀ x y : ZMod 5, B.starOp x y = x + β y + 1 := fun x y ↦ by simp [B, hβ]
  have hrep := law9_of_comm_repaired β 1 hc hs; have helit : -φ.symm (1 : ZMod 5) = -1 := rfl
  exact ⟨by rw [hφ]; exact Biquasigroup.ofZMod_isLinearOver 1 (-4) (-2) 1 2 1 h1 hm4 h1 h2,
    hrep.2.1, hrep.1, hc, hs, helit, by rw [helit, hs, hβ (-1)]; decide,
    by rw [helit, hc, hβ (β (-1)), hβ (-1), hβ 1]; decide, hrep.2.2.1, hrep.2.2.2⟩

/-- Existential witness on `ZMod 5` refuting `e = -φ⁻¹ b` (`main.tex:433`). -/
theorem law9_literal_rightNeutral_counterexample :
    ∃ (B : Biquasigroup (ZMod 5)) (φ ψ α β : AddAut (ZMod 5)) (a b : ZMod 5),
      B.IsLinearOver φ ψ α β a b ∧ B.Law9 ∧ B.IsMedialOver ∧
      (∀ x : ZMod 5, φ x = x) ∧ (∀ x : ZMod 5, α x = x) ∧
      (∀ x y : ZMod 5, B.circOp x y = x - β (β y) - β b) ∧
      (∀ x y : ZMod 5, B.starOp x y = x + β y + b) ∧
      -φ.symm b = -1 ∧ B.starOp 0 (-φ.symm b) ≠ 0 ∧ B.circOp 0 (-φ.symm b) ≠ 0 := by
  have hm4 : IsUnit (-4 : ZMod 5) := ⟨⟨-4, -4, by decide, by decide⟩, rfl⟩
  have h2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  have h := law9_zmod5_ofZMod_counterexample isUnit_one hm4 h2
  exact ⟨_, 0, _, 0, _, -2, 1, h.1, h.2.1, h.2.2.1, (fun _ ↦ rfl), (fun _ ↦ rfl),
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Negated universal refutation of `e = -φ⁻¹ b` in Theorem 2.9 part 2 (`main.tex:433`). -/
theorem law9_not_literal_rightNeutral :
    ¬ (∀ (Q : Type) [AddCommGroup Q] (B : Biquasigroup Q) (φ ψ α β : AddAut Q) (a b : Q),
        B.IsLinearOver φ ψ α β a b → B.Law9 → (∀ x : Q, φ x = x) → (∀ x : Q, α x = x) →
        (∀ x y : Q, B.circOp x y = x - β (β y) - β b) →
        (∀ x y : Q, B.starOp x y = x + β y + b) →
        ∀ x : Q, B.circOp x (-φ.symm b) = x ∧ B.starOp x (-φ.symm b) = x) := fun hall ↦ by
  obtain ⟨B, φ, ψ, α, β, a, b, hlin, h9, _, hφ, hα, hc, hs, _, hsne, _⟩ :=
    law9_literal_rightNeutral_counterexample
  exact hsne (hall (ZMod 5) B φ ψ α β a b hlin h9 hφ hα hc hs 0).2

/-- **Proposition** (`main.tex:457-459`): `ZMod n` medial `(9)` classification. -/
theorem law9_zmod_iff {n : ℕ} (B : Biquasigroup (ZMod n)) :
    B.IsMedialOver ∧ B.Law9 ↔ ∃ a b : ZMod n, IsUnit a ∧
      (∀ x y : ZMod n, B.circOp x y = x - a ^ 2 * y - a * b) ∧
      (∀ x y : ZMod n, B.starOp x y = x + a * y + b) := by
  constructor
  · rintro ⟨hm, h9⟩; rw [Biquasigroup.isMedialOver_iff] at hm
    obtain ⟨_, β, b, hc, hs⟩ := (law9_of_linearOver_iff hm.2.2).mp h9
    obtain ⟨u, hu⟩ := Biquasigroup.zmod_addAut_eq_mul n β
    exact ⟨(u : ZMod n), b, u.isUnit,
      fun x y ↦ by rw [hc x y, hu (β y), hu y, hu b]; ring, fun x y ↦ by rw [hs x y, hu y]⟩
  · rintro ⟨a, b, ha, hc, hs⟩; let β : AddAut (ZMod n) := (AddAut.mulLeft ha.unit).toAdd
    have hβ : ∀ x : ZMod n, β x = a * x := fun x ↦ by change (ha.unit : ZMod n) * x = a * x; simp
    have hrep := law9_of_comm_repaired β b
      (fun x y ↦ by rw [hc x y, hβ (β y), hβ y, hβ b]; ring) (fun x y ↦ by rw [hs x y, hβ y])
    exact ⟨hrep.1, hrep.2.1⟩

/-- Coprimality form of the `ZMod n` classification (`main.tex:457-459`) for `n ≠ 0`. -/
theorem law9_zmod_coprime_iff {n : ℕ} [NeZero n] (B : Biquasigroup (ZMod n)) :
    B.IsMedialOver ∧ B.Law9 ↔ ∃ a b : ZMod n, Nat.Coprime a.val n ∧
      (∀ x y : ZMod n, B.circOp x y = x - a ^ 2 * y - a * b) ∧
      (∀ x y : ZMod n, B.starOp x y = x + a * y + b) := by
  rw [law9_zmod_iff]; constructor <;> rintro ⟨a, b, ha, hc, hs⟩ <;> refine ⟨a, b, ?_, hc, hs⟩
  · rwa [← ZMod.isUnit_iff_coprime a.val n, ZMod.natCast_zmod_val]
  · rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]; exact ha

/-- **Example** (`main.tex:461-463`) via `Biquasigroup.ofZMod`: `n = a² + 1 > 4` family. -/
theorem law9_zmod_sq_add_one_ofZMod {a : ℕ} (ha : 2 ≤ a)
    (h1 : IsUnit (1 : ZMod (a ^ 2 + 1))) (ha_unit : IsUnit (a : ZMod (a ^ 2 + 1))) :
    let n := a ^ 2 + 1
    let B := Biquasigroup.ofZMod (1 : ZMod n) 1 0 1 (a : ZMod n) 0 h1 h1 h1 ha_unit
    4 < n ∧ (∀ x y : ZMod n, B.circOp x y = x + y) ∧
      (∀ x y : ZMod n, B.starOp x y = x + (a : ZMod n) * y) ∧ B.IsMedialOver ∧ B.Law9 := by
  intro n B
  have hn : 4 < n := Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 2 + 1)
    (Nat.add_le_add_right (Nat.pow_le_pow_left ha 2) 1)
  have hc : ∀ x y : ZMod n, B.circOp x y = x + y := fun x y ↦ by simp [B]
  have hs : ∀ x y : ZMod n, B.starOp x y = x + (a : ZMod n) * y := fun x y ↦ by simp [B]
  have hlaw := (law9_zmod_iff B).mpr ⟨(a : ZMod n), 0, ha_unit,
    fun x y ↦ by rw [hc x y, zmod_sq_add_one_eq a]; ring, fun x y ↦ by rw [hs x y]; ring⟩
  exact ⟨hn, hc, hs, hlaw.1, hlaw.2⟩

/-- Existential statement of the `n = a² + 1 > 4` family (`main.tex:461-463`). -/
theorem law9_zmod_sq_add_one_example {a : ℕ} (ha : 2 ≤ a) :
    let n := a ^ 2 + 1
    ∃ B : Biquasigroup (ZMod n), 4 < n ∧ (∀ x y : ZMod n, B.circOp x y = x + y) ∧
      (∀ x y : ZMod n, B.starOp x y = x + (a : ZMod n) * y) ∧ B.IsMedialOver ∧ B.Law9 := by
  intro n
  have ha_unit : IsUnit (a : ZMod n) := ⟨⟨(a : ZMod n), -(a : ZMod n),
    by rw [mul_neg, ← sq, zmod_sq_add_one_eq a, neg_neg],
    by rw [neg_mul, ← sq, zmod_sq_add_one_eq a, neg_neg]⟩, rfl⟩
  have h := law9_zmod_sq_add_one_ofZMod ha isUnit_one ha_unit
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Section 2.10: Linear Quasigroups of the Second Type -/

/-- Over a commutative group `(Q, +)`, `IsLinearSecondOver` and `IsLinearOver` coincide. -/
theorem isLinearSecondOver_iff_isLinearOver_of_comm {Q : Type*} [AddGroup Q]
    {B : Biquasigroup Q} {φ ψ α β : AddAut Q} {a b : Q} (hcomm : ∀ x y : Q, x + y = y + x) :
    B.IsLinearSecondOver φ ψ α β a b ↔ B.IsLinearOver φ ψ α β a b := by
  rw [Biquasigroup.isLinearSecondOver_iff, Biquasigroup.isLinearOver_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x y ↦ by rw [h1 x y, add_assoc (φ x), hcomm (ψ y) a, ← add_assoc],
      fun x y ↦ by rw [h2 x y, add_assoc (α x), hcomm (β y) b, ← add_assoc]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun x y ↦ by rw [h1 x y, add_assoc (φ x), hcomm a (ψ y), ← add_assoc],
      fun x y ↦ by rw [h2 x y, add_assoc (α x), hcomm b (β y), ← add_assoc]⟩⟩

/-- When `(Q, +)` is commutative, `B.IsLinearSecondOver` implies `B.IsLinearOver`. -/
theorem isLinearOver_of_isLinearSecondOver_of_comm {Q : Type*} [AddGroup Q]
    {B : Biquasigroup Q} {φ ψ α β : AddAut Q} {a b : Q} (hcomm : ∀ x y : Q, x + y = y + x)
    (h2 : B.IsLinearSecondOver φ ψ α β a b) : B.IsLinearOver φ ψ α β a b :=
  (isLinearSecondOver_iff_isLinearOver_of_comm hcomm).mp h2

/-- Over a commutative group `(Q, +)`, `B.LinearSecondOver` and `B.LinearOver` coincide. -/
theorem linearSecondOver_iff_linearOver_of_comm {Q : Type*} [AddGroup Q]
    {B : Biquasigroup Q} (hcomm : ∀ x y : Q, x + y = y + x) :
    B.LinearSecondOver ↔ B.LinearOver := by
  simp only [Biquasigroup.linearSecondOver_iff, Biquasigroup.linearOver_iff,
    isLinearSecondOver_iff_isLinearOver_of_comm hcomm]

/-- Over a commutative group `(Q, +)`, `B.LinearSecondOver` implies `B.LinearOver`. -/
theorem linearOver_of_linearSecondOver_of_comm {Q : Type*} [AddGroup Q]
    {B : Biquasigroup Q} (hcomm : ∀ x y : Q, x + y = y + x) (h2 : B.LinearSecondOver) :
    B.LinearOver :=
  (linearSecondOver_iff_linearOver_of_comm hcomm).mp h2

/-- Full second-type characterization of identity `(2)` (`main.tex:468-470`, cf. Theorem 2.2). -/
theorem isWardDouble_of_linearSecondOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) :
    B.IsWardDouble ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (ψ α : AddAut Q) (a b : Q),
      (∀ x y : Q, B.circOp x y = x + ψ y + a) ∧ (∀ x y : Q, B.starOp x y = α x - α y + b) := by
  constructor
  · intro hw
    simp only [Biquasigroup.linearSecondOver_iff, Biquasigroup.isLinearSecondOver_iff] at h2
    obtain ⟨φ, ψ, α, β, a, b, hc, hs⟩ := h2
    rw [Biquasigroup.isWardDouble_iff] at hw; simp only [hs, hc] at hw
    have h000 : α a + β a = 0 := by simpa using hw 0 0 0
    have hφ : ∀ x : Q, φ x = x := fun x ↦ by
      have h := hw x 0 0; simp only [map_zero, zero_add, add_zero, α.map_add, add_assoc] at h
      rw [← add_assoc (α a) (β a) b, h000, zero_add] at h; exact α.injective (add_right_cancel h)
    have hrel : ∀ v : Q, α v = -β a + -(β v) + -α a := fun v ↦ by
      obtain ⟨z, rfl⟩ := ψ.surjective v; have h := hw 0 0 z
      simp only [map_zero, zero_add, hφ, α.map_add, β.map_add] at h
      have h1 := add_eq_right.mp h; rw [add_assoc (α (ψ z)) (α a) (β (ψ z) + β a)] at h1
      have h2 := eq_neg_of_add_eq_zero_left h1; rwa [neg_add_rev, neg_add_rev] at h2
    have hcomm := comm_of_conj_neg_hom α β (-β a) (-α a)
      (by rw [← eq_neg_of_add_eq_zero_right h000, add_neg_cancel]) hrel
    have hβ : ∀ y : Q, β y = -α y := fun y ↦ by
      obtain ⟨z, rfl⟩ := ψ.surjective y; have h := hw 0 0 z
      simp only [map_zero, zero_add, hφ, map_add] at h; have h1 := add_eq_right.mp h
      rw [add_assoc (α (ψ z)) (α a), ← add_assoc (α a) (β (ψ z)), hcomm (α a) (β (ψ z)),
        add_assoc (β (ψ z)) (α a) (β a), ← add_assoc (α (ψ z)) (β (ψ z)), add_assoc, h000,
        add_zero] at h1; exact eq_neg_of_add_eq_zero_right h1
    exact ⟨hcomm, ψ, α, a, b, fun x y ↦ by rw [hc x y, hφ x],
      fun x y ↦ by rw [hs x y, hβ y, sub_eq_add_neg]⟩
  · rintro ⟨hcomm, ψ, α, a, b, hc, hs⟩
    exact @isWardDouble_of_comm_form Q (localAddCommGroup ‹AddGroup Q› hcomm) B ψ α a b hc hs

/-- Reduction of `(2)` (`main.tex:468-470`): `LinearSecondOver` + `IsWardDouble`. -/
theorem isWardDouble_of_linearSecondOver {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) (hw : B.IsWardDouble) :
    (∀ x y : Q, x + y = y + x) ∧ B.LinearOver :=
  let h := ((isWardDouble_of_linearSecondOver_iff h2).mp hw).1
  ⟨h, linearOver_of_linearSecondOver_of_comm h h2⟩

/-- Reduction of `(3)` (`main.tex:472`) for a second-type linear quasigroup. -/
theorem law3_of_linearSecond {Q : Type*} [AddGroup Q] (q : Quasigroup Q)
    (hlin : ∃ (φ ψ : AddAut Q) (a : Q), ∀ x y : Q,
      @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = φ x + ψ y + a)
    (hw : @Quasigroup.IsWard Q q.toMul) :
    (∀ x y : Q, x + y = y + x) ∧ ∃ a : Q, ∀ x y : Q,
      @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = x - y + a := by
  obtain ⟨φ, ψ, a, hm⟩ := hlin; rw [@Quasigroup.isWard_iff Q q.toMul] at hw; simp only [hm] at hw
  have h000 : φ a + ψ a = 0 := by simpa using hw 0 0 0
  have hφ : ∀ x : Q, φ x = x := fun x ↦ by
    have h := hw x 0 0; simp only [map_zero, zero_add, add_zero, φ.map_add, add_assoc] at h
    rw [← add_assoc (φ a) (ψ a) a, h000, zero_add] at h; exact φ.injective (add_right_cancel h)
  have ha0 : a + ψ a = 0 := by simpa [hφ a] using h000
  have hψ : ∀ u : Q, ψ u = -u := fun u ↦ by
    obtain ⟨z, rfl⟩ := ψ.surjective u
    have h := hw 0 a z; simp only [zero_add, hφ, ψ.map_add] at h
    have h2 : (ψ z + ψ (ψ z)) + ψ a = ψ a := by
      calc (ψ z + ψ (ψ z)) + ψ a = ψ z + (a + ψ a) + ψ (ψ z) + ψ a := by rw [ha0, add_zero]
        _ = ψ a := by simpa [add_assoc] using add_right_cancel h
    exact eq_neg_of_add_eq_zero_right (add_eq_right.mp h2)
  exact ⟨comm_of_neg_aut ψ hψ, a, fun x y ↦ by rw [hm x y, hφ x, hψ y, sub_eq_add_neg]⟩

/-- First-type comparison (`main.tex:472`): `x * y = φ x + a + ψ y` with `IsWard`. -/
theorem law3_of_linearFirst {Q : Type*} [AddGroup Q] (q : Quasigroup Q)
    (hlin : ∃ (φ ψ : AddAut Q) (a : Q), ∀ x y : Q,
      @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = φ x + a + ψ y)
    (hw : @Quasigroup.IsWard Q q.toMul) :
    (∀ x y : Q, x + y = y + x) ∧ ∃ a : Q, ∀ x y : Q,
      @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = x - y + a := by
  obtain ⟨φ, ψ, a, hm⟩ := hlin
  have hw' := (@Quasigroup.isWard_iff Q q.toMul).mp hw; simp only [hm] at hw'
  have h000 : φ a + a + ψ a = a := by simpa [map_zero, add_zero, zero_add] using hw' 0 0 0
  have hφ : ∀ x : Q, φ x = x := fun x ↦ by
    have h := hw' x 0 0; simp only [map_zero, add_zero, zero_add, φ.map_add, add_assoc] at h
    rw [← add_assoc (φ a) a (ψ a), h000] at h; exact φ.injective (add_right_cancel h)
  have hψa : ψ a = -a := eq_neg_of_add_eq_zero_right <| by
    have h := h000; rw [hφ a, add_assoc] at h; exact add_eq_left.mp h
  have hacent : ∀ u : Q, a + u = u + a := fun u ↦ by
    obtain ⟨y, rfl⟩ := ψ.surjective u; have h := hw' 0 y 0
    simp only [map_zero, zero_add, add_zero, hφ, ψ.map_add, hψa, add_assoc] at h
    simpa only [add_assoc, neg_add_cancel, add_zero] using congrArg (· + a) (add_left_cancel h)
  exact law3_of_linearSecond q
    ⟨φ, ψ, a, fun x y ↦ by rw [hm x y, add_assoc, hacent, ← add_assoc]⟩ hw

/-- Full second-type characterization of `(3)` for a single quasigroup (`main.tex:472`). -/
theorem law3_of_linearSecond_iff {Q : Type*} [AddGroup Q] (q : Quasigroup Q)
    (hlin : ∃ (φ ψ : AddAut Q) (a : Q), ∀ x y : Q,
      @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = φ x + ψ y + a) :
    @Quasigroup.IsWard Q q.toMul ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ a : Q, ∀ x y : Q,
      @HMul.hMul Q Q Q (@instHMul Q q.toMul) x y = x - y + a :=
  ⟨law3_of_linearSecond q hlin, fun ⟨hcomm, a, hm⟩ ↦
    @isWard_of_comm_sub_add Q (localAddCommGroup ‹AddGroup Q› hcomm) q a hm⟩

/-- Full second-type biquasigroup characterization of identity `(3)` (`main.tex:472`). -/
theorem law3_of_linearSecondOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) :
    B.Law3 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ a : Q, ∀ x y : Q, B.circOp x y = x - y + a := by
  obtain ⟨φ, ψ, _, _, a, _, hlin⟩ := B.linearSecondOver_iff.mp h2
  rw [Biquasigroup.isLinearSecondOver_iff] at hlin
  exact (B.law3_iff.trans (@Quasigroup.isWard_iff Q B.circ.toMul).symm).trans
    (law3_of_linearSecond_iff B.circ ⟨φ, ψ, a, hlin.1⟩)

/-- Biquasigroup reduction of `(3)` (`main.tex:472`): `LinearSecondOver` + `Law3`. -/
theorem law3_of_linearSecondOver {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) (hlaw : B.Law3) : (∀ x y : Q, x + y = y + x) ∧ B.LinearOver :=
  let h := ((law3_of_linearSecondOver_iff h2).mp hlaw).1
  ⟨h, linearOver_of_linearSecondOver_of_comm h h2⟩

/-- Full second-type characterization of identity `(4)` (`main.tex:474`, cf. Theorem 2.4a). -/
theorem law4_of_linearSecondOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) :
    B.Law4 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (φ : AddAut Q) (a : Q),
      (∀ x y : Q, B.circOp x y = φ x - φ y + a) ∧
      (∀ x y : Q, B.starOp x y = φ (φ x) - φ (φ y) + a) := by
  constructor
  · intro hlaw
    simp only [Biquasigroup.linearSecondOver_iff, Biquasigroup.isLinearSecondOver_iff] at h2
    obtain ⟨φ, ψ, α, β, a, b, hc, hs⟩ := h2; rw [Biquasigroup.law4_iff] at hlaw
    have hcirc_c : ∀ x : Q, B.circOp x x = B.starOp 0 0 := fun x ↦ by
      have h := hlaw 0 0 (B.circLdiv 0 x); rwa [B.circOp_mul_ldiv] at h
    have hstar_c : ∀ x : Q, B.starOp x x = B.starOp 0 0 := fun x ↦ by
      have h := (hlaw x x (B.circLdiv x x)).symm; rwa [B.circOp_mul_ldiv, hcirc_c x] at h
    have hab : a = b := by simpa only [hc, hs, map_zero, zero_add] using hcirc_c 0
    have hψ : ∀ x : Q, ψ x = -(φ x) := fun x ↦ by
      have h := hcirc_c x; rw [hc x x, hs 0 0, ← hab] at h; simp only [map_zero, zero_add] at h
      exact eq_neg_of_add_eq_zero_right (add_eq_right.mp h)
    have hα : ∀ x : Q, α x = φ (φ x) := fun x ↦ by
      have h := hlaw x 0 0; rw [hc, hc x 0, hc 0 0, hs x 0, ← hab] at h
      simp only [map_zero, add_zero, zero_add, φ.map_add, add_assoc] at h
      rw [← add_assoc (φ a) (ψ a) a, hψ a, add_neg_cancel, zero_add] at h
      exact (add_right_cancel h).symm
    have hβ : ∀ x : Q, β x = -(φ (φ x)) := fun x ↦ by
      have h := hstar_c x; rw [hs x x, hs 0 0, ← hab, hα x] at h
      simp only [map_zero, zero_add] at h; exact eq_neg_of_add_eq_zero_right (add_eq_right.mp h)
    have hcent : ∀ x : Q, x + a = a + x := fun x ↦ by
      obtain ⟨y, rfl⟩ := φ.surjective x; have h := hcirc_c (B.circOp y 0)
      rw [hc, hc y 0, hs 0 0, ← hab] at h
      simp only [map_zero, zero_add, add_zero, φ.map_add, ψ.map_add, hψ, neg_zero] at h
      rw [← neg_add_rev (φ a) (φ (φ y)), ← sub_eq_add_neg] at h
      exact φ.injective (by rw [φ.map_add, φ.map_add]; exact sub_eq_zero.mp (add_eq_right.mp h))
    have hcomm : ∀ u v : Q, u + v = v + u := fun u v ↦ by
      let f := φ.trans φ
      have hfa : ∀ w : Q, w + φ a = φ a + w := fun w ↦ by
        obtain ⟨t, rfl⟩ := φ.surjective w; rw [← φ.map_add t a, hcent t, φ.map_add]
      have h0yz : ∀ y z : Q, -(f z) + -(f y) + f z = -(f y) := fun y z ↦ by
        have h := hlaw 0 y z; rw [hc, hc 0 z, hc y z, hs 0 y, ← hab] at h
        simp only [map_zero, zero_add, hα, hβ, φ.map_add, ψ.map_add, hψ, map_neg, neg_neg] at h
        have h2 : -f z + φ a + (-f y + f z + -φ a) = -(f y) :=
          add_right_cancel (by simpa [f, add_assoc] using h)
        rwa [add_assoc (-f z) (φ a), ← add_assoc (φ a) _ (-φ a), ← hfa (-f y + f z),
          add_assoc (-f y + f z) (φ a) (-φ a), add_neg_cancel, add_zero, ← add_assoc] at h2
      obtain ⟨y, hy⟩ := f.surjective (-u); obtain ⟨z, hz⟩ := f.surjective v
      have h' := congrArg (f z + ·) (h0yz y z)
      rwa [← add_assoc (f z) _ (f z), ← add_assoc (f z) (-f z), add_neg_cancel, zero_add,
        hy, neg_neg, hz] at h'
    exact ⟨hcomm, φ, a, fun x y ↦ by rw [hc x y, hψ y, sub_eq_add_neg],
      fun x y ↦ by rw [hs x y, hα x, hβ y, ← hab, sub_eq_add_neg]⟩
  · rintro ⟨hcomm, φ, a, hc, hs⟩
    exact @law4_of_comm_form Q (localAddCommGroup ‹AddGroup Q› hcomm) B φ a hc hs

/-- Reduction of `(4)` (`main.tex:474`): `LinearSecondOver` + `Law4`. -/
theorem law4_of_linearSecondOver {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) (hlaw : B.Law4) : (∀ x y : Q, x + y = y + x) ∧ B.LinearOver :=
  let h := ((law4_of_linearSecondOver_iff h2).mp hlaw).1
  ⟨h, linearOver_of_linearSecondOver_of_comm h h2⟩

/-- Second-type `(5)` (`main.tex:476-480`, §2.5; derives `ψ b = -a`, not `φ b = -a`). -/
theorem law5_of_linearSecondOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) :
    B.Law5 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (ψ : AddAut Q) (b : Q),
      (∀ x y : Q, B.circOp x y = x + ψ y - ψ b) ∧ (∀ x y : Q, B.starOp x y = x - y + b) := by
  constructor
  · intro hlaw
    simp only [Biquasigroup.linearSecondOver_iff, Biquasigroup.isLinearSecondOver_iff] at h2
    obtain ⟨φ, ψ, α, β, a, b, hc, hs⟩ := h2; rw [Biquasigroup.law5_iff] at hlaw
    have hstar_rn : ∀ y : Q, B.starOp y (B.circLdiv 0 0) = y := fun y ↦
      B.circ_mul_left_cancel (by simpa [B.circOp_mul_ldiv] using hlaw 0 y (B.circLdiv 0 0))
    have hα : ∀ x : Q, α x = x := fun x ↦ by
      have he0 : β (B.circLdiv 0 0) + b = 0 := by
        have h := hstar_rn 0; rwa [hs 0 (B.circLdiv 0 0), map_zero, zero_add] at h
      have hx := hstar_rn x; rwa [hs x (B.circLdiv 0 0), add_assoc (α x), he0, add_zero] at hx
    have h000 : φ a + ψ b = 0 := by simpa [hc, hs] using hlaw 0 0 0
    have hφ : ∀ x : Q, φ x = x := fun x ↦ by
      have h := hlaw x 0 0
      simp only [hc, hs, map_zero, zero_add, add_zero, φ.map_add, add_assoc] at h
      rw [← add_assoc (φ a) (ψ b) a, h000, zero_add] at h; exact φ.injective (add_right_cancel h)
    have hψb : ψ b = -a := eq_neg_of_add_eq_zero_right (by rwa [hφ a] at h000)
    have hred : ∀ y z : Q, ψ z + a + ψ y + ψ (β z) = ψ y + a := fun y z ↦ by
      have h := hlaw 0 y z; simp only [hc, hs, zero_add, hφ, hα, ψ.map_add] at h
      simpa [add_assoc, show ψ b + a = 0 by rw [hψb, neg_add_cancel], add_zero] using h
    have hacent : ∀ u : Q, a + u = u + a := fun u ↦ by
      obtain ⟨y, rfl⟩ := ψ.surjective u; simpa [map_zero, zero_add, add_zero] using hred y 0
    have hβ : ∀ z : Q, β z = -z := fun z ↦ eq_neg_of_add_eq_zero_right <| ψ.injective <| by
      have h := hred 0 z; simp only [map_zero, add_zero, zero_add] at h
      rw [add_assoc (ψ z) a, hacent (ψ (β z)), ← add_assoc (ψ z) (ψ (β z)) a] at h
      rw [ψ.map_add, add_eq_right.mp h, ψ.map_zero]
    exact ⟨comm_of_neg_aut β hβ, ψ, b,
      fun x y ↦ by rw [hc x y, hφ x, (by rw [hψb, neg_neg] : a = -ψ b), sub_eq_add_neg],
      fun x y ↦ by rw [hs x y, hα x, hβ y, sub_eq_add_neg]⟩
  · rintro ⟨hcomm, ψ, b, hc, hs⟩
    exact @law5_of_comm_form Q (localAddCommGroup ‹AddGroup Q› hcomm) B ψ b hc hs

/-- Reduction of `(5)` (`main.tex:476-480`): `LinearSecondOver` + `Law5`. -/
theorem law5_of_linearSecondOver {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) (hlaw : B.Law5) : (∀ x y : Q, x + y = y + x) ∧ B.LinearOver :=
  let h := ((law5_of_linearSecondOver_iff h2).mp hlaw).1
  ⟨h, linearOver_of_linearSecondOver_of_comm h h2⟩

/-- Full second-type characterization of identity `(6)` (`main.tex:482-483`, cf. §2.6). -/
theorem law6_of_linearSecondOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) :
    B.Law6 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (φ : AddAut Q) (a : Q),
      (∀ x y : Q, B.circOp x y = φ x - φ y + a) ∧ (∀ x y : Q, B.starOp x y = x - y + a) := by
  constructor
  · intro hlaw
    simp only [Biquasigroup.linearSecondOver_iff, Biquasigroup.isLinearSecondOver_iff] at h2
    obtain ⟨φ, ψ, α, β, a, b, hc, hs⟩ := h2; rw [Biquasigroup.law6_iff] at hlaw
    have hstar_ward : ∀ x y z : Q, B.starOp (B.starOp x z) (B.starOp y z) = B.starOp x y :=
      fun x y z ↦ by
        have h := hlaw (B.circRdiv x 0) (B.circRdiv y 0) (B.circRdiv z 0)
        rw [← hlaw (B.circRdiv x 0) (B.circRdiv z 0) 0,
          ← hlaw (B.circRdiv y 0) (B.circRdiv z 0) 0,
          ← hlaw (B.circRdiv x 0) (B.circRdiv y 0) 0] at h; simpa only [B.circRdiv_mul] using h
    have hstar_uni : ∀ x : Q, B.starOp x x = B.starOp 0 0 := fun x ↦ calc
      B.starOp x x = B.starOp (B.starOp x (B.starLdiv x 0)) (B.starOp x (B.starLdiv x 0)) :=
        (hstar_ward x x (B.starLdiv x 0)).symm
      _ = B.starOp 0 0 := by rw [B.starOp_mul_ldiv]
    have hβ : ∀ x : Q, β x = -(α x) := fun x ↦ by
      have h := hstar_uni x; rw [hs x x, hs 0 0] at h; simp only [map_zero, zero_add] at h
      exact eq_neg_of_add_eq_zero_right (add_eq_right.mp h)
    have hab : a = b := by
      have h := hlaw 0 0 0; rw [hstar_uni (B.circOp 0 0), hc, hs] at h; simpa using h.symm
    have hα : ∀ u : Q, α u = u := fun u ↦ by
      obtain ⟨x, rfl⟩ := φ.surjective u; have h := hlaw x 0 0
      simp only [hs, hc, map_zero, add_zero, zero_add, α.map_add, hβ a,
        add_assoc (α (φ x)) (α a) (-α a), add_neg_cancel, ← hab] at h; exact add_right_cancel h
    have hβ_neg : ∀ x : Q, β x = -x := fun x ↦ by rw [hβ x, hα x]
    have hψ : ∀ y : Q, ψ y = -(φ y) := fun y ↦ by
      have h := hlaw 0 y 0; simp only [hs, hc, map_zero, zero_add, add_zero, hα, hβ_neg, ← hab,
        neg_add_rev, add_neg_cancel_left] at h; exact (add_right_cancel h).symm
    exact ⟨comm_of_neg_aut β hβ_neg, φ, a, fun x y ↦ by rw [hc x y, hψ y, sub_eq_add_neg],
      fun x y ↦ by rw [hs x y, hα x, hβ_neg y, ← hab, sub_eq_add_neg]⟩
  · rintro ⟨hcomm, φ, a, hc, hs⟩
    exact @law6_of_comm_form Q (localAddCommGroup ‹AddGroup Q› hcomm) B φ a hc hs

/-- Reduction of `(6)` (`main.tex:482-483`): `LinearSecondOver` + `Law6`. -/
theorem law6_of_linearSecondOver {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) (hlaw : B.Law6) : (∀ x y : Q, x + y = y + x) ∧ B.LinearOver :=
  let h := ((law6_of_linearSecondOver_iff h2).mp hlaw).1
  ⟨h, linearOver_of_linearSecondOver_of_comm h h2⟩

private lemma law7_comm_part {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    {φ ψ α β : AddAut Q} {a b : Q} (hc : ∀ x y : Q, B.circOp x y = φ x + ψ y + a)
    (hs : ∀ x y : Q, B.starOp x y = α x + β y + b) (h000 : φ a + ψ b + a = b)
    (hlaw : ∀ x y z : Q, B.circOp (B.circOp x z) (B.starOp y z) = B.starOp x y) :
    ∃ (φ' ψ' : AddAut Q) (a' b' : Q),
      (∀ x : Q, φ' (ψ' x) + ψ' (ψ' (φ' (φ' x))) = 0) ∧ φ' a' + a' + ψ' b' = b' ∧
      (∀ x y : Q, B.circOp x y = φ' x + ψ' y + a') ∧
      (∀ x y : Q, B.starOp x y = φ' (φ' x) + ψ' (φ' (φ' y)) + b') := by
  have hα : ∀ x : Q, α x = φ (φ x) := fun x ↦ (add_right_cancel <| by
    have h := hlaw x 0 0; simp only [hc, hs, map_zero, add_zero, zero_add, map_add] at h
    rw [show φ (φ x) + φ a + ψ b + a = φ (φ x) + (φ a + ψ b + a) by abel, h000] at h
    exact h).symm
  have hβ : ∀ y : Q, β y = ψ (φ (φ y)) := fun y ↦ (add_right_cancel <| by
    have h := hlaw 0 y 0; simp only [hc, hs, map_zero, add_zero, zero_add, map_add, hα] at h
    rw [show φ a + (ψ (φ (φ y)) + ψ b) + a = ψ (φ (φ y)) + (φ a + ψ b + a) by abel, h000] at h
    exact h).symm
  have hcond : ∀ z : Q, φ (ψ z) + ψ (ψ (φ (φ z))) = 0 := fun z ↦ add_eq_right.mp <| by
    have h := hlaw 0 0 z; simp only [hc, hs, map_zero, zero_add, map_add, hβ] at h
    rwa [show φ (ψ z) + φ a + (ψ (ψ (φ (φ z))) + ψ b) + a =
      φ (ψ z) + ψ (ψ (φ (φ z))) + (φ a + ψ b + a) by abel, h000] at h
  exact ⟨φ, ψ, a, b, hcond, (by abel : φ a + a + ψ b = φ a + ψ b + a).trans h000,
    hc, fun x y ↦ by rw [hs x y, hα x, hβ y]⟩

/-- Full second-type characterization of identity `(7)` (`main.tex:485-503`, cf. Theorem 2.7). -/
theorem law7_of_linearSecondOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) :
    B.Law7 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (φ ψ : AddAut Q) (a b : Q),
      (∀ x : Q, φ (ψ x) + ψ (ψ (φ (φ x))) = 0) ∧ φ a + a + ψ b = b ∧
      (∀ x y : Q, B.circOp x y = φ x + ψ y + a) ∧
      (∀ x y : Q, B.starOp x y = φ (φ x) + ψ (φ (φ y)) + b) := by
  constructor
  · intro hlaw
    simp only [Biquasigroup.linearSecondOver_iff, Biquasigroup.isLinearSecondOver_iff] at h2
    obtain ⟨φ, ψ, α, β, a, b, hc, hs⟩ := h2; rw [Biquasigroup.law7_iff] at hlaw
    have h000 : φ a + ψ b + a = b := by simpa [hc, hs, map_zero, zero_add] using hlaw 0 0 0
    have hrel : ∀ z : Q, (ψ.trans φ) z = φ a + -((β.trans ψ) z) + -(φ a) := fun z ↦ by
      have h := hlaw 0 0 z; simp only [hc, hs, map_zero, zero_add] at h
      have h1 : φ (ψ z) + φ a + ψ (β z) + (ψ b + a) = φ a + (ψ b + a) := by
        rw [← add_assoc (φ a) (ψ b) a, h000]; simpa [φ.map_add, ψ.map_add, add_assoc] using h
      have h2 := congrArg (· + -(ψ (β z)) + -(φ a)) (add_right_cancel h1)
      simp only [add_neg_cancel_right] at h2; exact h2
    have hcomm :=
      comm_of_conj_neg_hom (ψ.trans φ) (β.trans ψ) (φ a) (-(φ a)) (neg_add_cancel (φ a)) hrel
    exact ⟨hcomm, @law7_comm_part Q (localAddCommGroup ‹AddGroup Q› hcomm)
      B φ ψ α β a b hc hs h000 hlaw⟩
  · rintro ⟨hcomm, φ, ψ, a, b, hcond, hconst, hc, hs⟩
    exact @law7_of_comm_form Q (localAddCommGroup ‹AddGroup Q› hcomm) B φ ψ a b hcond hconst hc hs

/-- Reduction of `(7)` (`main.tex:485-503`): `LinearSecondOver` + `Law7`. -/
theorem law7_of_linearSecondOver {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) (hlaw : B.Law7) : (∀ x y : Q, x + y = y + x) ∧ B.LinearOver :=
  let h := ((law7_of_linearSecondOver_iff h2).mp hlaw).1
  ⟨h, linearOver_of_linearSecondOver_of_comm h h2⟩

private lemma law8_comm_part {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    {φ ψ α β : AddAut Q} {a b : Q} (hc : ∀ x y : Q, B.circOp x y = φ x + ψ y + a)
    (hs : ∀ x y : Q, B.starOp x y = α x + β y + b) (hα : ∀ u : Q, α u = u) (hβb : β b + b = 0)
    (hlaw : ∀ x y z : Q, B.starOp (B.circOp x z) (B.starOp y z) = B.circOp x y) :
    ∃ (φ' : AddAut Q) (a' b' : Q),
      (∀ x y : Q, B.circOp x y = φ' x - y + a') ∧ (∀ x y : Q, B.starOp x y = x - y + b') := by
  have hψβ : ∀ z : Q, ψ z = -(β (β z)) := fun z ↦ by
    have h := hlaw 0 0 z; simp only [hs, hc, map_zero, zero_add, hα, map_add] at h
    exact eq_neg_of_add_eq_zero_left <| add_eq_right.mp <| calc
      ψ z + β (β z) + a = ψ z + a + (β (β z) + β b) + b - (β b + b) := by abel
      _ = a := by rw [h, hβb, sub_zero]
  have hβ_eq_ψ : ∀ y : Q, β y = ψ y := fun y ↦ by
    have h := hlaw 0 y 0; simp only [hs, hc, map_zero, zero_add, add_zero, hα, map_add] at h
    exact add_right_cancel <| calc β y + a = a + (β y + β b) + b - (β b + b) := by abel
      _ = ψ y + a := by rw [h, hβb, sub_zero]
  have hβ : ∀ y : Q, β y = -y := fun y ↦ by
    have h1 : β (y + β y) = 0 := by
      rw [β.map_add]; exact add_eq_zero_iff_eq_neg.mpr ((hβ_eq_ψ y).trans (hψβ y))
    exact eq_neg_of_add_eq_zero_right (β.injective (h1.trans β.map_zero.symm))
  exact ⟨φ, a, b, fun x y ↦ by rw [hc x y, ← hβ_eq_ψ y, hβ y, sub_eq_add_neg],
    fun x y ↦ by rw [hs x y, hα x, hβ y, sub_eq_add_neg]⟩

/-- Full second-type characterization of identity `(8)` (`main.tex:505`, cf. Theorem 2.8). -/
theorem law8_of_linearSecondOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) :
    B.Law8 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (φ : AddAut Q) (a b : Q),
      (∀ x y : Q, B.circOp x y = φ x - y + a) ∧ (∀ x y : Q, B.starOp x y = x - y + b) := by
  constructor
  · intro hlaw
    simp only [Biquasigroup.linearSecondOver_iff, Biquasigroup.isLinearSecondOver_iff] at h2
    obtain ⟨φ, ψ, α, β, a, b, hc, hs⟩ := h2; rw [Biquasigroup.law8_iff] at hlaw
    have h000 : α a + β b + b = a := by simpa [hs, hc, map_zero, zero_add] using hlaw 0 0 0
    have hα : ∀ u : Q, α u = u := fun u ↦ by
      obtain ⟨x, rfl⟩ := φ.surjective u; have h := hlaw x 0 0
      simp only [hs, hc, map_zero, add_zero, zero_add, α.map_add] at h
      rw [add_assoc (α (φ x)) (α a) (β b), add_assoc (α (φ x)) (α a + β b) b, h000] at h
      exact add_right_cancel h
    have hβb : β b + b = 0 := by simpa [hα a, add_assoc] using h000
    have hrel : ∀ z : Q, (β.trans β) z = -a + -(ψ z) + a := fun z ↦ by
      have h := hlaw 0 0 z; simp only [hs, hc, map_zero, zero_add, hα, β.map_add] at h
      have h1 : (ψ z + a) + β (β z) = a := by simpa [add_assoc, hβb] using h
      have h2' := congrArg (-(ψ z + a) + ·) h1
      rw [← add_assoc, neg_add_cancel, zero_add, neg_add_rev] at h2'; exact h2'
    have hcomm := comm_of_conj_neg_hom (β.trans β) ψ (-a) a (add_neg_cancel a) hrel
    exact ⟨hcomm, @law8_comm_part Q (localAddCommGroup ‹AddGroup Q› hcomm)
      B φ ψ α β a b hc hs hα hβb hlaw⟩
  · rintro ⟨hcomm, φ, a, b, hc, hs⟩
    exact @law8_of_comm_form Q (localAddCommGroup ‹AddGroup Q› hcomm) B φ a b hc hs

/-- Reduction of `(8)` (`main.tex:505`): `LinearSecondOver` + `Law8`. -/
theorem law8_of_linearSecondOver {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) (hlaw : B.Law8) : (∀ x y : Q, x + y = y + x) ∧ B.LinearOver :=
  let h := ((law8_of_linearSecondOver_iff h2).mp hlaw).1
  ⟨h, linearOver_of_linearSecondOver_of_comm h h2⟩

/-- Reduction of `(9)` (`main.tex:507`): `LinearSecondOver` + `Law9`. -/
theorem law9_of_linearSecondOver {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) (hlaw : B.Law9) :
    (∀ x y : Q, x + y = y + x) ∧ B.LinearOver := by
  have h2' := h2
  simp only [Biquasigroup.linearSecondOver_iff, Biquasigroup.isLinearSecondOver_iff] at h2'
  obtain ⟨φ, ψ, α, β, a, b, hc, hs⟩ := h2'; rw [Biquasigroup.law9_iff] at hlaw
  have h000 : α a + β b = 0 := by simpa [hs, hc] using hlaw 0 0 0
  have hrel : ∀ z : Q, (β.trans β) z = -α a + -((ψ.trans α) z) + -β b := fun z ↦ by
    have h := hlaw 0 0 z; simp only [hs, hc, map_zero, zero_add, α.map_add, β.map_add] at h
    have h1 := add_eq_right.mp h; rw [← add_assoc (α (ψ z) + α a) (β (β z)) (β b)] at h1
    have h3 := congrArg (-(α (ψ z) + α a) + ·) (eq_neg_of_add_eq_zero_left h1)
    rw [← add_assoc, neg_add_cancel, zero_add, neg_add_rev] at h3; exact h3
  have hdc : -β b + -α a = 0 := by rw [← neg_add_rev (α a) (β b), h000, neg_zero]
  have hcomm := comm_of_conj_neg_hom (β.trans β) (ψ.trans α) (-α a) (-β b) hdc hrel
  exact ⟨hcomm, linearOver_of_linearSecondOver_of_comm hcomm h2⟩

/-- Full second-type characterization of identity `(9)` (`main.tex:507`, cf. Theorem 2.9). -/
theorem law9_of_linearSecondOver_iff {Q : Type*} [AddGroup Q] {B : Biquasigroup Q}
    (h2 : B.LinearSecondOver) :
    B.Law9 ↔ (∀ x y : Q, x + y = y + x) ∧ ∃ (β : AddAut Q) (b : Q),
      (∀ x y : Q, B.circOp x y = x - β (β y) - β b) ∧
      (∀ x y : Q, B.starOp x y = x + β y + b) :=
  ⟨fun hlaw ↦ (law9_of_linearOver_iff (law9_of_linearSecondOver h2 hlaw).2).mp hlaw,
   fun ⟨hcomm, β, b, hc, hs⟩ ↦
    (law9_of_linearOver_iff (linearOver_of_linearSecondOver_of_comm hcomm h2)).mpr
      ⟨hcomm, β, b, hc, hs⟩⟩

/-- Combined Section 2.10 summary (`main.tex:465-508`): `(2)`--`(9)` force `LinearOver`. -/
theorem linearSecondOver_comm_and_linearOver_of_laws {Q : Type*} [AddGroup Q]
    {B : Biquasigroup Q} (h2 : B.LinearSecondOver)
    (hlaw : B.IsWardDouble ∨ B.Law3 ∨ B.Law4 ∨ B.Law5 ∨ B.Law6 ∨ B.Law7 ∨ B.Law8 ∨ B.Law9) :
    (∀ x y : Q, x + y = y + x) ∧ B.LinearOver := by
  rcases hlaw with h | h | h | h | h | h | h | h <;>
    first
    | exact isWardDouble_of_linearSecondOver h2 h | exact law3_of_linearSecondOver h2 h
    | exact law4_of_linearSecondOver h2 h | exact law5_of_linearSecondOver h2 h
    | exact law6_of_linearSecondOver h2 h | exact law7_of_linearSecondOver h2 h
    | exact law8_of_linearSecondOver h2 h | exact law9_of_linearSecondOver h2 h

end Papers.arxiv_2105_05505
