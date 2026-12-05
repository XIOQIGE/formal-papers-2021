module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Group.Prod
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2103_00278.Defs
public import Papers.arxiv_2103_00278.RightCancellable

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# Right-Cancellable Protomodular Algebras as Sets with Principal Group Actions

Section 4 of `arXiv:2103.00278v1`: Lemmas 4.1–4.3, Remark 4.4, `IsPrincipalAction` & Lemma 4.5,
Example 4.6 (`Ex34Alg`), and Proposition 4.7 (`RCVnCat.{u} n ≌ PrincipalActionQuadCat.{u} n`).
-/

public section
namespace Papers.arxiv_2103_00278
open CategoryTheory
attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha
attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
universe u

/-! ### 1. Translations, Kernel Equivalence, and Lemmas 4.1–4.3 -/
namespace ProtomodularAlgebra
section Translations
variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

/-- The translation `b ↦ theta a b` associated with an `n`-tuple `a : Fin n → A`. -/
def thetaTranslation (a : Fin n → A) : A → A := fun b ↦ theta a b
/-- Definitional equality for `thetaTranslation`. -/
theorem thetaTranslation_def : thetaTranslation (n := n) (A := A) = fun a b ↦ theta a b := by rfl
/-- Evaluation of `thetaTranslation a` at `b` as `theta a b`. -/
@[grind =] theorem thetaTranslation_apply (a : Fin n → A) (b : A) :
    thetaTranslation a b = theta a b := by rfl
/-- The translation associated with `const` is the identity map. -/
@[simp, grind =] theorem thetaTranslation_const :
    thetaTranslation (n := n) (A := A) const = id := funext theta_const

/-- **Lemma 4.1**: `theta · b` and `theta · b'` induce the same kernel equivalence. -/
theorem thetaAt_kernel_eq_of_isRightCancellable (h : IsRightCancellable n A) (b b' : A)
    (a c : Fin n → A) : theta a b = theta c b ↔ theta a b' = theta c b' :=
  have s (x y : A) (hxy : theta a x = theta c x) : theta a y = theta c y :=
    eq_of_forall_alpha_eq_const (n := n) fun i ↦
      ((isRightCancellable_iff n A).mp h i a c y x).trans (by rw [hxy, alpha_self])
  ⟨s b b', s b' b⟩
/-- **Lemma 4.2**: Translations of a right-cancellable algebra agreeing at `x` agree
everywhere. -/
theorem eq_of_theta_eq_at (h : IsRightCancellable n A) {a a' : Fin n → A} {x : A}
    (hx : theta a x = theta a' x) (y : A) : theta a y = theta a' y :=
  (thetaAt_kernel_eq_of_isRightCancellable h x y a a').mp hx
/-- Function-equality form of Lemma 4.2 for `thetaTranslation`. -/
theorem thetaTranslation_eq_of_eq_at (h : IsRightCancellable n A) {a a' : Fin n → A} {x : A}
    (hx : thetaTranslation a x = thetaTranslation a' x) :
    thetaTranslation a = thetaTranslation a' := funext fun y ↦ eq_of_theta_eq_at h hx y

section Conds
variable (n A)
/-- Condition (ii) of Lemma 4.3: every translation factors as `c ∘ b`. -/
def HasTranslationComp : Prop := ∀ a b : Fin n → A,
  ∃ c : Fin n → A, thetaTranslation c ∘ thetaTranslation b = thetaTranslation a
/-- Definitional equality for `HasTranslationComp`. -/
theorem hasTranslationComp_def : HasTranslationComp n A = (∀ a b : Fin n → A,
    ∃ c : Fin n → A, thetaTranslation c ∘ thetaTranslation b = thetaTranslation a) := by rfl
/-- Unfolded characterization of `HasTranslationComp n A`. -/
@[grind =] theorem hasTranslationComp_iff : HasTranslationComp n A ↔ ∀ a b : Fin n → A,
    ∃ c : Fin n → A, thetaTranslation c ∘ thetaTranslation b = thetaTranslation a := Iff.rfl
/-- Condition (iii) of Lemma 4.3: translations are bijective and closed under inverses. -/
def HasTranslationInv : Prop := (∀ a : Fin n → A, Function.Bijective (thetaTranslation a)) ∧
  ∀ b : Fin n → A, ∃ c : Fin n → A, thetaTranslation c ∘ thetaTranslation b = id ∧
    thetaTranslation b ∘ thetaTranslation c = id
/-- Definitional equality for `HasTranslationInv`. -/
theorem hasTranslationInv_def : HasTranslationInv n A = ((∀ a : Fin n → A,
    Function.Bijective (thetaTranslation a)) ∧ ∀ b : Fin n → A, ∃ c : Fin n → A,
      thetaTranslation c ∘ thetaTranslation b = id ∧
      thetaTranslation b ∘ thetaTranslation c = id) := by rfl
/-- Unfolded characterization of `HasTranslationInv n A`. -/
@[grind =] theorem hasTranslationInv_iff : HasTranslationInv n A ↔
    (∀ a : Fin n → A, Function.Bijective (thetaTranslation a)) ∧ ∀ b : Fin n → A,
      ∃ c : Fin n → A, thetaTranslation c ∘ thetaTranslation b = id ∧
        thetaTranslation b ∘ thetaTranslation c = id := by rw [hasTranslationInv_def]
end Conds

/-- **Lemma 4.3 ((i) → (ii))**: Right-cancellability implies `HasTranslationComp`. -/
theorem IsRightCancellable.comp_thetaTranslation (h : IsRightCancellable n A) :
    HasTranslationComp n A := (hasTranslationComp_iff n A).mpr fun a b ↦ by
  rcases isEmpty_or_nonempty A with he | ⟨⟨x⟩⟩
  · exact ⟨a, funext fun y ↦ (he.false y).elim⟩
  · refine ⟨fun i ↦ alpha i (theta a x) (theta b x), funext fun y ↦ ?_⟩
    simp only [Function.comp_apply, thetaTranslation_apply]
    rw [show (fun i ↦ alpha i (theta a x) (theta b x)) = fun i ↦ alpha i (theta a y) (theta b y)
      from funext fun i ↦ (isRightCancellable_iff n A).mp h i a b x y, theta_alpha]
/-- **Lemma 4.3 ((ii) → (iii))**: `HasTranslationComp` implies `HasTranslationInv`. -/
theorem bijective_and_inv_thetaTranslation_of_comp (hcomp : HasTranslationComp n A) :
    HasTranslationInv n A := by
  rw [hasTranslationComp_iff] at hcomp; rw [hasTranslationInv_iff]
  have hinj (b : Fin n → A) : Function.Injective (thetaTranslation b) := fun x y hxy ↦ by
    obtain ⟨c, hc⟩ := hcomp const b; rw [thetaTranslation_const] at hc
    exact (congrFun hc x).symm.trans ((congrArg _ hxy).trans (congrFun hc y))
  have hinv (b : Fin n → A) : ∃ c : Fin n → A, thetaTranslation c ∘ thetaTranslation b = id ∧
      thetaTranslation b ∘ thetaTranslation c = id := by
    obtain ⟨c, hc⟩ := hcomp const b; rw [thetaTranslation_const] at hc
    exact ⟨c, hc, funext fun y ↦ hinj c (congrFun hc (thetaTranslation c y))⟩
  exact ⟨fun b ↦ ⟨hinj b, fun y ↦ let ⟨c, _, hbc⟩ := hinv b; ⟨_, congrFun hbc y⟩⟩, hinv⟩
/-- **Lemma 4.3 (strict)**: Under `IsStrict`, `(ii) → (i)` and uniqueness of `c`. -/
theorem isRightCancellable_and_unique_of_comp_of_isStrict (hs : IsStrict n A) :
    (HasTranslationComp n A → IsRightCancellable n A) ∧
      ∀ a b c c' : Fin n → A, thetaTranslation c ∘ thetaTranslation b = thetaTranslation a →
        thetaTranslation c' ∘ thetaTranslation b = thetaTranslation a → c = c' :=
  ⟨fun hcomp ↦ (isRightCancellable_iff n A).mpr fun i a a' b b' ↦ by
    obtain ⟨c, hc⟩ := (hasTranslationComp_iff n A).mp hcomp a a'
    have h1 := congrFun hc b; have h2 := congrFun hc b'
    simp only [Function.comp_apply, thetaTranslation_apply] at h1 h2
    rw [← h1, (isStrict_iff n A).mp hs i c _, ← h2, (isStrict_iff n A).mp hs i c _],
  fun a b c c' hc hc' ↦ funext fun i ↦ by
    simpa only [Function.comp_apply, thetaTranslation_apply, (isStrict_iff n A).mp hs] using
      congrArg (fun f ↦ alpha i (f (a i)) (theta b (a i))) (hc.trans hc'.symm)⟩
/-- **Lemma 4.3**: `(i) → (ii) → (iii)`, and under `IsStrict`, `(i) ↔ (ii)` with uniqueness. -/
theorem lemma4_3 : (IsRightCancellable n A → HasTranslationComp n A) ∧
    (HasTranslationComp n A → HasTranslationInv n A) ∧
    (IsStrict n A → (IsRightCancellable n A ↔ HasTranslationComp n A) ∧
      ∀ a b c c' : Fin n → A, thetaTranslation c ∘ thetaTranslation b = thetaTranslation a →
        thetaTranslation c' ∘ thetaTranslation b = thetaTranslation a → c = c') :=
  ⟨IsRightCancellable.comp_thetaTranslation, bijective_and_inv_thetaTranslation_of_comp, fun hs ↦
    let u := isRightCancellable_and_unique_of_comp_of_isStrict hs
    ⟨⟨IsRightCancellable.comp_thetaTranslation, u.1⟩, u.2⟩⟩
end Translations
end ProtomodularAlgebra

section Remark44
open ProtomodularAlgebra hiding ext
/-- Every loop with the left inverse property satisfies `HasTranslationInv`. -/
theorem Loop.HasLeftInverseProperty.hasTranslationInv_ofLoop {Q : Type*} [Loop Q]
    (hL : Loop.HasLeftInverseProperty Q) : @HasTranslationInv 1 Q (ofLoop Q) := by
  let _ : ProtomodularAlgebra 1 Q := ofLoop Q; rw [hasTranslationInv_iff]
  have hinv (b : Fin 1 → Q) : ∃ c : Fin 1 → Q, thetaTranslation c ∘ thetaTranslation b = id ∧
      thetaTranslation b ∘ thetaTranslation c = id :=
    ⟨fun _ ↦ Loop.leftInv (b 0), funext fun x ↦ hL (b 0) x,
      funext fun y ↦ Quasigroup.mul_left_cancel (hL (b 0) (Loop.leftInv (b 0) * y))⟩
  exact ⟨fun a ↦ ⟨fun _ _ hxy ↦ Quasigroup.mul_left_cancel hxy,
    fun y ↦ let ⟨c, _, hac⟩ := hinv a; ⟨_, congrFun hac y⟩⟩, hinv⟩
/-- **Remark 4.4**: `(iii)` plus `IsStrict` does not imply right-cancellability. -/
theorem exists_isStrict_hasTranslationInv_not_isRightCancellable :
    ∃ (A : Type) (inst : ProtomodularAlgebra 1 A),
      @IsStrict 1 A inst ∧ @HasTranslationInv 1 A inst ∧ ¬ @IsRightCancellable 1 A inst :=
  ⟨Loop.OctonionUnitLoop, ofLoop Loop.OctonionUnitLoop, isStrict_ofLoop Loop.OctonionUnitLoop,
    Loop.HasLeftInverseProperty.hasTranslationInv_ofLoop
      Loop.OctonionUnitLoop.hasInverseProperty.1,
    not_isRightCancellable_octonionUnitLoop⟩
end Remark44

/-! ### 2. Principal Actions and Lemma 4.5 -/

/-- A group action of `G` on `A` is *principal* (pretransitive and `IsCancelSMul`). -/
def IsPrincipalAction (G A : Type*) [Group G] [MulAction G A] : Prop :=
  MulAction.IsPretransitive G A ∧ IsCancelSMul G A

section PrincipalAction
variable {G A : Type*} [Group G] [MulAction G A]
/-- Definitional equality for `IsPrincipalAction`. -/
theorem isPrincipalAction_def : IsPrincipalAction G A =
    (MulAction.IsPretransitive G A ∧ IsCancelSMul G A) := by rfl
/-- A group action is principal iff it is pretransitive and cancellative. -/
@[grind =] theorem isPrincipalAction_iff : IsPrincipalAction G A ↔
    MulAction.IsPretransitive G A ∧ IsCancelSMul G A := by rw [isPrincipalAction_def]
/-- A principal group action is pretransitive. -/
theorem IsPrincipalAction.isPretransitive (h : IsPrincipalAction G A) :
    MulAction.IsPretransitive G A := (isPrincipalAction_iff.mp h).1
/-- A principal group action has cancellative scalar multiplication. -/
theorem IsPrincipalAction.isCancelSMul (h : IsPrincipalAction G A) : IsCancelSMul G A :=
  (isPrincipalAction_iff.mp h).2
/-- A group action is principal iff `∃! g : G, g • x = y` for all `x, y : A`. -/
theorem isPrincipalAction_iff_existsUnique :
    IsPrincipalAction G A ↔ ∀ x y : A, ∃! g : G, g • x = y := isPrincipalAction_iff.trans
  ⟨fun ⟨ht, _⟩ x y ↦ let ⟨g, hg⟩ := ht.exists_smul_eq x y
      ⟨g, hg, fun _ hg' ↦ IsCancelSMul.right_cancel _ g x (hg'.trans hg.symm)⟩,
    fun h ↦ ⟨⟨fun x y ↦ (h x y).exists⟩, ⟨fun _ _ x hx ↦ (h x _).unique hx rfl⟩⟩⟩
/-- A group action is principal iff it is pretransitive and every point stabilizer is trivial. -/
theorem isPrincipalAction_iff_stabilizer_eq_bot : IsPrincipalAction G A ↔
    MulAction.IsPretransitive G A ∧ ∀ x : A, MulAction.stabilizer G x = ⊥ := by
  rw [isPrincipalAction_iff, isCancelSMul_iff_stabilizer_eq_bot]
/-- A pretransitive action with trivial stabilizer at one point `u : A` is principal. -/
theorem isPrincipalAction_of_stabilizer_eq_bot [MulAction.IsPretransitive G A] {u : A}
    (hu : MulAction.stabilizer G u = ⊥) : IsPrincipalAction G A := by
  rw [isPrincipalAction_iff_stabilizer_eq_bot]; refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G u x
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, hu, Subgroup.map_bot]
/-- Canonical bijection `G ≃ A`, `g ↦ g • u`, induced by a principal action and basepoint `u`. -/
noncomputable def IsPrincipalAction.equivOfBasepoint (h : IsPrincipalAction G A) (u : A) :
    G ≃ A where
  toFun g := g • u; invFun a := Classical.choose (h.isPretransitive.exists_smul_eq u a)
  left_inv g := h.isCancelSMul.right_cancel _ g u
    (Classical.choose_spec (h.isPretransitive.exists_smul_eq u (g • u)))
  right_inv a := Classical.choose_spec (h.isPretransitive.exists_smul_eq u a)
/-- Forward map of `equivOfBasepoint` sends `g` to `g • u`. -/
@[simp, grind =] theorem IsPrincipalAction.equivOfBasepoint_apply (h : IsPrincipalAction G A)
    (u : A) (g : G) : h.equivOfBasepoint u g = g • u := by rfl
/-- Acting on the basepoint `u` by `(h.equivOfBasepoint u).symm a` recovers `a`. -/
@[simp] theorem IsPrincipalAction.equivOfBasepoint_symm_smul (h : IsPrincipalAction G A)
    (u a : A) : (h.equivOfBasepoint u).symm a • u = a := (h.equivOfBasepoint u).apply_symm_apply a
/-- Characterization of `(h.equivOfBasepoint u).symm a = g` as `g • u = a`. -/
theorem IsPrincipalAction.equivOfBasepoint_symm_eq_iff (h : IsPrincipalAction G A)
    (u a : A) (g : G) : (h.equivOfBasepoint u).symm a = g ↔ g • u = a :=
  (h.equivOfBasepoint u).symm_apply_eq.trans eq_comm
end PrincipalAction

namespace ProtomodularAlgebra
section
variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A] (h : IsRightCancellable n A)
/-- The translation `thetaTranslation a` viewed as an element of `Equiv.Perm A`. -/
noncomputable def thetaPerm (a : Fin n → A) : Equiv.Perm A :=
  Equiv.ofBijective (thetaTranslation a) (((hasTranslationInv_iff n A).mp
    (bijective_and_inv_thetaTranslation_of_comp h.comp_thetaTranslation)).1 a)
/-- Definitional equality for `thetaPerm`. -/
theorem thetaPerm_def : thetaPerm h = fun a ↦ Equiv.ofBijective (thetaTranslation a)
    (((hasTranslationInv_iff n A).mp
      (bijective_and_inv_thetaTranslation_of_comp h.comp_thetaTranslation)).1 a) := by rfl
/-- Application of the permutation `thetaPerm h a` to `b` equals `theta a b`. -/
@[simp, grind =] theorem thetaPerm_apply (a : Fin n → A) (b : A) :
    thetaPerm h a b = theta a b := by rfl
/-- The permutation `thetaPerm h const` is the identity permutation `1`. -/
@[simp] theorem thetaPerm_const : thetaPerm h const = 1 := Equiv.Perm.ext fun _ ↦ theta_const _
end

/-- **Lemma 4.5 (subgroup part)**: `Set.range (thetaPerm h)` is a subgroup of `Equiv.Perm A`. -/
noncomputable def translationSubgroup (n : ℕ) (A : Type*) [ProtomodularAlgebra n A]
    (h : IsRightCancellable n A) : Subgroup (Equiv.Perm A) where
  carrier := Set.range (thetaPerm h); one_mem' := ⟨const, thetaPerm_const h⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩; obtain ⟨b, hba, _⟩ := ((hasTranslationInv_iff n A).mp
      (bijective_and_inv_thetaTranslation_of_comp h.comp_thetaTranslation)).2 a
    exact ⟨b, eq_inv_iff_mul_eq_one.mpr (Equiv.Perm.ext (congrFun hba))⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; obtain ⟨d, hdb, _⟩ := ((hasTranslationInv_iff n A).mp
      (bijective_and_inv_thetaTranslation_of_comp h.comp_thetaTranslation)).2 b
    obtain ⟨c, hcd⟩ := (hasTranslationComp_iff n A).mp h.comp_thetaTranslation a d
    exact ⟨c, Equiv.Perm.ext fun x ↦
      ((congrFun hcd (theta b x)).symm.trans (congrArg (theta c) (congrFun hdb x))).symm⟩

section TranslationSubgroup
variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A] (h : IsRightCancellable n A)
/-- Membership criterion for `translationSubgroup n A h`. -/
@[simp] theorem mem_translationSubgroup_iff (σ : Equiv.Perm A) :
    σ ∈ translationSubgroup n A h ↔ ∃ a : Fin n → A, thetaPerm h a = σ := by rfl
/-- The canonical surjection `thetaBarHom h : (Fin n → A) → translationSubgroup n A h`. -/
noncomputable def thetaBarHom (a : Fin n → A) : translationSubgroup n A h :=
  ⟨thetaPerm h a, (mem_translationSubgroup_iff h _).mpr ⟨a, rfl⟩⟩
/-- Definitional equality for `thetaBarHom`. -/
theorem thetaBarHom_def : thetaBarHom h =
    fun a ↦ ⟨thetaPerm h a, (mem_translationSubgroup_iff h _).mpr ⟨a, rfl⟩⟩ := by rfl
/-- Coercion of `thetaBarHom h a` to `Equiv.Perm A` equals `thetaPerm h a`. -/
@[simp] theorem thetaBarHom_coe (a : Fin n → A) :
    (thetaBarHom h a : Equiv.Perm A) = thetaPerm h a := by rfl
/-- Scalar action of `thetaBarHom h a` on `b` equals `theta a b`. -/
@[simp, grind =] theorem thetaBarHom_smul (a : Fin n → A) (b : A) :
    thetaBarHom h a • b = theta a b := by rfl
/-- `thetaBarHom h const` equals the identity element `1`. -/
@[simp] theorem thetaBarHom_const : thetaBarHom h const = 1 := Subtype.ext (thetaPerm_const h)
/-- `thetaBarHom h` is surjective onto `translationSubgroup n A h`. -/
theorem thetaBarHom_surjective : Function.Surjective (thetaBarHom h) := fun ⟨σ, hσ⟩ ↦
  let ⟨a, ha⟩ := (mem_translationSubgroup_iff h σ).mp hσ; ⟨a, Subtype.ext ha⟩
/-- **Lemma 4.5 (principal action)**: The translation subgroup acts principally on `A`. -/
theorem isPrincipalAction_translationSubgroup : IsPrincipalAction (translationSubgroup n A h) A :=
  isPrincipalAction_iff_existsUnique.mpr fun x y ↦
    ⟨thetaBarHom h (fun i ↦ alpha i y x), by simp [theta_alpha], fun g hg ↦ by
      obtain ⟨a, rfl⟩ := thetaBarHom_surjective h g; rw [thetaBarHom_smul] at hg
      exact Subtype.ext (Equiv.Perm.ext fun z ↦
        eq_of_theta_eq_at h (hg.trans (theta_alpha y x).symm) z)⟩
/-- **Lemma 4.5 (b)**: Explicit formula for `(thetaPerm h a).symm` via any basepoint `u : A`. -/
theorem thetaPerm_symm_eq (a : Fin n → A) (u : A) :
    (thetaPerm h a).symm = thetaPerm h (fun i : Fin n ↦ alpha i u (theta a u)) := by
  obtain ⟨c, hca, hac⟩ := ((hasTranslationInv_iff n A).mp
    (bijective_and_inv_thetaTranslation_of_comp h.comp_thetaTranslation)).2 a
  have hbc := thetaTranslation_eq_of_eq_at h (x := theta a u)
    ((theta_alpha u (theta a u)).trans (congrFun hca u).symm)
  ext y; rw [Equiv.symm_apply_eq]
  exact (congrFun hac y).symm.trans (congrArg (theta a) (congrFun hbc y).symm)
/-- **Lemma 4.5 (b)**: Inverse formula `(thetaBarHom h a)⁻¹ = thetaBarHom h b`. -/
theorem thetaBarHom_inv (a : Fin n → A) (u : A) : (thetaBarHom h a)⁻¹ =
    thetaBarHom h (fun i : Fin n ↦ alpha i u (theta a u)) := Subtype.ext (thetaPerm_symm_eq h a u)
include h in
/-- **Lemma 4.5 (a)**: Composition formula for translations using any basepoint `u : A`. -/
theorem thetaTranslation_comp_eq (a b : Fin n → A) (u : A) :
    thetaTranslation a ∘ thetaTranslation b = thetaTranslation (fun i : Fin n ↦
      alpha i (theta a u) (theta (fun j : Fin n ↦ alpha j u (theta b u)) u)) := by
  let d : Fin n → A := fun j ↦ alpha j u (theta b u)
  obtain ⟨c', hc'⟩ := (hasTranslationComp_iff n A).mp h.comp_thetaTranslation a d
  have hdb (x : A) : theta d (theta b x) = x := by
    simpa only [thetaPerm_apply, thetaPerm_symm_eq h b u] using (thetaPerm h b).symm_apply_apply x
  exact (funext fun x ↦ (congrFun hc' (theta b x)).symm.trans (congrArg (theta c') (hdb x))).trans
    (thetaTranslation_eq_of_eq_at h (x := theta d u)
      ((congrFun hc' u).trans (theta_alpha (theta a u) (theta d u)).symm))
/-- **Lemma 4.5 (a) for `thetaBarHom`**: Product formula in `translationSubgroup n A h`. -/
theorem thetaBarHom_mul (a b : Fin n → A) (u : A) :
    thetaBarHom h a * thetaBarHom h b = thetaBarHom h
      (fun i : Fin n ↦ alpha i (theta a u) (theta (fun j : Fin n ↦ alpha j u (theta b u)) u)) :=
  Subtype.ext (Equiv.Perm.ext fun x ↦ congrFun (thetaTranslation_comp_eq h a b u) x)
end TranslationSubgroup
end ProtomodularAlgebra

/-! ### 3. Example 4.6: Klein Four-Group on `Ex34Alg` -/

section Example46
open ProtomodularAlgebra hiding ext
private def ex34ToKlein : Fin 4 → Multiplicative (ZMod 2 × ZMod 2) :=
  ![Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0),
    Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 1)]
private def ex34FromKlein (x y : ZMod 2) : Fin 3 → Ex34Alg :=
  if x = 0 then (if y = 0 then ![⟨0⟩, ⟨0⟩, ⟨0⟩] else ![⟨2⟩, ⟨0⟩, ⟨0⟩])
  else (if y = 0 then ![⟨0⟩, ⟨2⟩, ⟨0⟩] else ![⟨2⟩, ⟨2⟩, ⟨2⟩])
private theorem ex34FromKlein_rowVal (x y : ZMod 2) : ex34ToKlein
    (Ex34Alg.rowVal ((ex34FromKlein x y) 0).val ((ex34FromKlein x y) 1).val
      ((ex34FromKlein x y) 2).val) = Multiplicative.ofAdd (x, y) := by revert x y; decide
private theorem ex34_theta_zero_val (a : Fin 3 → Ex34Alg) :
    (theta a ⟨0⟩).val = Ex34Alg.rowVal (a 0).val (a 1).val (a 2).val :=
  (by decide : ∀ s : Fin 4, Ex34Alg.thetaRowVal s 0 = s) _

/-- **Example 4.6**: Translation subgroup of `Ex34Alg` is `Multiplicative (ZMod 2 × ZMod 2)`. -/
noncomputable def ex34TranslationSubgroupEquivKleinFour :
    translationSubgroup 3 Ex34Alg Ex34Alg.isRightCancellable ≃*
      Multiplicative (ZMod 2 × ZMod 2) where
  toFun g := ex34ToKlein (g.1 ⟨0⟩).val
  invFun p := thetaBarHom _ (ex34FromKlein (Multiplicative.toAdd p).1 (Multiplicative.toAdd p).2)
  left_inv g := by
    obtain ⟨a, rfl⟩ := thetaBarHom_surjective _ g; refine Subtype.ext (Equiv.Perm.ext fun x ↦ ?_)
    simp only [thetaBarHom_coe, thetaPerm_apply]
    refine eq_of_theta_eq_at Ex34Alg.isRightCancellable (x := ⟨0⟩) (Ex34Alg.ext ?_) x
    rw [ex34_theta_zero_val, ex34_theta_zero_val]
    exact (by decide : ∀ u v : Fin 4, ex34ToKlein u = ex34ToKlein v → u = v) _ _
      (ex34FromKlein_rowVal _ _)
  right_inv p := (congrArg ex34ToKlein (ex34_theta_zero_val _)).trans (ex34FromKlein_rowVal _ _)
  map_mul' g₁ g₂ := by
    rcases thetaBarHom_surjective _ g₁, thetaBarHom_surjective _ g₂ with ⟨⟨a₁, rfl⟩, ⟨a₂, rfl⟩⟩
    change ex34ToKlein (Ex34Alg.thetaRowVal (Ex34Alg.rowVal (a₁ 0).val (a₁ 1).val (a₁ 2).val)
      (theta a₂ ⟨0⟩).val) = ex34ToKlein (theta a₁ ⟨0⟩).val * ex34ToKlein (theta a₂ ⟨0⟩).val
    rw [ex34_theta_zero_val a₁, ex34_theta_zero_val a₂]; exact (by decide : ∀ r s : Fin 4,
      ex34ToKlein (Ex34Alg.thetaRowVal r s) = ex34ToKlein r * ex34ToKlein s) _ _
/-- **Example 4.6 (cardinality)**: The translation subgroup of `Ex34Alg` has `4` elements. -/
theorem ex34TranslationSubgroup_card :
    Nat.card (translationSubgroup 3 Ex34Alg Ex34Alg.isRightCancellable) = 4 := by
  rw [Nat.card_congr (ex34TranslationSubgroupEquivKleinFour.toEquiv.trans Multiplicative.toAdd),
    Nat.card_prod, Nat.card_zmod]
private theorem orderOf_ofAdd_zmod2_eq_two (p : ZMod 2 × ZMod 2) (h1 : p ≠ 0) (h2 : p + p = 0) :
    orderOf (Multiplicative.ofAdd p) = 2 :=
  (orderOf_eq_iff (by decide)).mpr ⟨by rw [sq, ← ofAdd_add, h2]; rfl, fun m hm _ ↦ by
    obtain rfl : m = 1 := by omega
    rw [pow_one]; exact fun h ↦ h1 (Multiplicative.ofAdd.injective (h.trans ofAdd_zero))⟩
/-- **Example 4.6 (witness 1)**: `thetaBarHom _ ![⟨1⟩, ⟨2⟩, ⟨1⟩]` has order `2`. -/
theorem ex34_orderOf_witness_one :
    orderOf (thetaBarHom Ex34Alg.isRightCancellable ![⟨1⟩, ⟨2⟩, ⟨1⟩]) = 2 :=
  (MulEquiv.orderOf_eq ex34TranslationSubgroupEquivKleinFour _).symm.trans
    (orderOf_ofAdd_zmod2_eq_two (1, 0) (by decide) (by decide))
/-- **Example 4.6 (witness 2)**: `thetaBarHom _ ![⟨3⟩, ⟨0⟩, ⟨2⟩]` has order `2`. -/
theorem ex34_orderOf_witness_two :
    orderOf (thetaBarHom Ex34Alg.isRightCancellable ![⟨3⟩, ⟨0⟩, ⟨2⟩]) = 2 :=
  (MulEquiv.orderOf_eq ex34TranslationSubgroupEquivKleinFour _).symm.trans
    (orderOf_ofAdd_zmod2_eq_two (0, 1) (by decide) (by decide))
/-- **Example 4.6**: Distinct nontrivial translation witnesses in `Ex34Alg`. -/
theorem ex34_witnesses_distinct_ne_one :
    thetaBarHom Ex34Alg.isRightCancellable ![⟨1⟩, ⟨2⟩, ⟨1⟩] ≠
      thetaBarHom Ex34Alg.isRightCancellable ![⟨3⟩, ⟨0⟩, ⟨2⟩] ∧
    thetaBarHom Ex34Alg.isRightCancellable ![⟨1⟩, ⟨2⟩, ⟨1⟩] ≠ 1 ∧
    thetaBarHom Ex34Alg.isRightCancellable ![⟨3⟩, ⟨0⟩, ⟨2⟩] ≠ 1 :=
  let e := ex34TranslationSubgroupEquivKleinFour
  ⟨fun h ↦ absurd (congrArg e h) (by decide),
   fun h ↦ absurd ((congrArg e h).trans e.map_one) (by decide),
   fun h ↦ absurd ((congrArg e h).trans e.map_one) (by decide)⟩
end Example46

/-! ### 4. Proposition 4.7: Equivalence of Categories `RCVnCat` and `PrincipalActionQuadCat` -/

section Prop47
open ProtomodularAlgebra hiding ext
variable {n : ℕ}

/-- Object of the category `RCVnCat.{u} n` of right-cancellable `n`-protomodular algebras. -/
structure RCVnObj (n : ℕ) : Type (u + 1) where
  /-- Carrier type. -/ A : Type u
  /-- Protomodular algebra structure. -/ inst : ProtomodularAlgebra n A
  /-- Right-cancellability witness. -/ isRightCancellable : IsRightCancellable n A
attribute [local instance] RCVnObj.inst
/-- Coercion from `RCVnObj n` to its underlying carrier type `A`. -/
instance instCoeSortRCVnObj (n : ℕ) : CoeSort (RCVnObj.{u} n) (Type u) := ⟨RCVnObj.A⟩
/-- Category of right-cancellable `n`-protomodular algebras in universe `u`. -/
abbrev RCVnCat (n : ℕ) : Type (u + 1) := RCVnObj.{u} n
/-- Category instance on `RCVnCat.{u} n` with `ProtomodularHom` morphisms. -/
instance instCategoryRCVnCat (n : ℕ) : Category.{u, u + 1} (RCVnCat.{u} n) where
  Hom X Y := ProtomodularHom n X.A Y.A; id X := ProtomodularHom.id n X.A
  comp f g := g.comp f; id_comp _ := ProtomodularHom.comp_id _
  comp_id _ := ProtomodularHom.id_comp _; assoc _ _ _ := ProtomodularHom.comp_assoc _ _ _

/-- Object of the category `PrincipalActionQuadCat.{u} n` of quadruples `(A, G, ε, μ)`. -/
structure PrincipalActionQuadObj (n : ℕ) : Type (u + 1) where
  /-- Underlying set `A`. -/ A : Type u
  /-- Acting group `G`. -/ G : Type u
  /-- Group instance on `G`. -/ group : Group G
  /-- Left action of `G` on `A`. -/ mulAction : MulAction G A
  /-- Principal-action witness. -/ isPrincipal : IsPrincipalAction G A
  /-- Map `ε : (Fin n → A) → G`. -/ eps : (Fin n → A) → G
  /-- Right-inverse map `μ : G → (Fin n → A)`. -/ mu : G → (Fin n → A)
  /-- Section identity `ε (μ g) = g`. -/ eps_mu : ∀ g : G, eps (mu g) = g
attribute [local instance] PrincipalActionQuadObj.group PrincipalActionQuadObj.mulAction
/-- Morphism `(φ, ψ)` in `PrincipalActionQuadCat.{u} n` commuting with `•`, `μ`, and `ε`. -/
@[ext] structure PrincipalActionQuadHom (X Y : PrincipalActionQuadObj.{u} n) : Type u where
  /-- Map `φ : X.A → Y.A`. -/ toFun : X.A → Y.A
  /-- Group hom `ψ : X.G →* Y.G`. -/ mapGroup : X.G →* Y.G
  /-- Equivariance `φ (g • a) = ψ g • φ a`. -/
  map_smul' : ∀ (g : X.G) (a : X.A), toFun (g • a) = mapGroup g • toFun a
  /-- Commutation `φ ∘ X.mu g = Y.mu (ψ g)`. -/
  map_mu' : ∀ g : X.G, toFun ∘ X.mu g = Y.mu (mapGroup g)
  /-- Commutation `ψ (X.eps a) = Y.eps (φ ∘ a)`. -/
  map_eps' : ∀ a : Fin n → X.A, mapGroup (X.eps a) = Y.eps (toFun ∘ a)
/-- Category of principal-action quadruples `(A, G, ε, μ)` in universe `u`. -/
abbrev PrincipalActionQuadCat (n : ℕ) : Type (u + 1) := PrincipalActionQuadObj.{u} n
/-- Category instance on `PrincipalActionQuadCat.{u} n`. -/
instance instCategoryPrincipalActionQuadCat (n : ℕ) :
    Category.{u, u + 1} (PrincipalActionQuadCat.{u} n) where
  Hom X Y := PrincipalActionQuadHom X Y
  id X := ⟨_root_.id, MonoidHom.id X.G, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.mapGroup.comp f.mapGroup,
    fun h a ↦ by dsimp; rw [f.map_smul', g.map_smul'],
    fun h ↦ funext fun i ↦ by dsimp; rw [← g.map_mu' _, Function.comp_apply, ← f.map_mu' h]; rfl,
    fun a ↦ by dsimp; rw [f.map_eps', g.map_eps']; rfl⟩
  id_comp _ := PrincipalActionQuadHom.ext rfl rfl
  comp_id _ := PrincipalActionQuadHom.ext rfl rfl
  assoc _ _ _ := PrincipalActionQuadHom.ext rfl rfl

private noncomputable abbrev rSub (X : RCVnCat.{u} n) :=
  translationSubgroup n X.A X.isRightCancellable
/-- Canonical right-inverse map `μ` on `translationSubgroup n X.A X.isRightCancellable`. -/
noncomputable def rcvnMu (X : RCVnCat.{u} n)
    (g : translationSubgroup n X.A X.isRightCancellable) (i : Fin n) : X.A :=
  alpha i (g • const ⟨0, Fin.pos i⟩) (const ⟨0, Fin.pos i⟩)
/-- `rcvnMu X g i = alpha i (g • v) v` holds for any basepoint `v : X.A`. -/
theorem rcvnMu_eq (X : RCVnCat.{u} n) (g : translationSubgroup n X.A X.isRightCancellable)
    (i : Fin n) (v : X.A) : rcvnMu X g i = alpha i (g • v) v := by
  obtain ⟨a, rfl⟩ := thetaBarHom_surjective X.isRightCancellable g
  let u : X.A := const (n := n) ⟨0, Fin.pos i⟩
  change alpha i (theta a u) u = alpha i (theta a v) v
  simpa only [theta_const] using
    (isRightCancellable_iff n X.A).mp X.isRightCancellable i a const u v
private theorem rcvnSubgroup_eq_of_exists_smul_eq (X : RCVnCat.{u} n) {g₁ g₂ : rSub X}
    (h : 0 < n → ∃ u : X.A, g₁ • u = g₂ • u) : g₁ = g₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 (g : rSub X) : g = 1 := by
      obtain ⟨a, rfl⟩ := thetaBarHom_surjective _ g
      exact (congrArg (thetaBarHom _) (funext fun i ↦ Fin.elim0 i)).trans (thetaBarHom_const _)
    exact (h1 g₁).trans (h1 g₂).symm
  · obtain ⟨u, hu⟩ := h hn
    exact (isPrincipalAction_translationSubgroup _).isCancelSMul.right_cancel g₁ g₂ u hu
/-- Object map of the functor `F : RCVnCat.{u} n ⥤ PrincipalActionQuadCat.{u} n`. -/
@[expose] noncomputable def rcvnToQuadObj (X : RCVnCat.{u} n) : PrincipalActionQuadCat.{u} n where
  A := X.A; G := translationSubgroup n X.A X.isRightCancellable; group := inferInstance
  mulAction := inferInstance; isPrincipal := isPrincipalAction_translationSubgroup _
  eps := thetaBarHom X.isRightCancellable; mu := rcvnMu X
  eps_mu g := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨a, rfl⟩ := thetaBarHom_surjective _ g
      exact congrArg (thetaBarHom _) (funext fun i ↦ Fin.elim0 i)
    · let u : X.A := const ⟨0, hn⟩
      refine (isPrincipalAction_translationSubgroup _).isCancelSMul.right_cancel _ _ u ?_
      rw [thetaBarHom_smul, show rcvnMu X g = fun i ↦ alpha i (g • u) u from
        funext fun i ↦ rcvnMu_eq X g i u, theta_alpha]
private theorem rcvnMap_thetaBarHom_mu_smul {X Y : RCVnCat.{u} n} (φ : ProtomodularHom n X.A Y.A)
    (g : rSub X) (x : X.A) :
    thetaBarHom Y.isRightCancellable (⇑φ ∘ rcvnMu X g) • φ x = φ (g • x) := by
  obtain ⟨a, rfl⟩ := thetaBarHom_surjective _ g
  rw [thetaBarHom_smul, thetaBarHom_smul, show (⇑φ ∘ rcvnMu X (thetaBarHom _ a)) = fun i ↦
    alpha i (φ (theta a x)) (φ x) from funext fun i ↦ by
      rw [Function.comp_apply, rcvnMu_eq X _ i x, thetaBarHom_smul, φ.map_alpha], theta_alpha]
private noncomputable def rcvnToQuadMapGroup {X Y : RCVnCat.{u} n}
    (φ : ProtomodularHom n X.A Y.A) : rSub X →* rSub Y where
  toFun g := thetaBarHom Y.isRightCancellable (⇑φ ∘ rcvnMu X g)
  map_one' := rcvnSubgroup_eq_of_exists_smul_eq Y fun hn ↦
    ⟨φ (const ⟨0, hn⟩), by simpa using rcvnMap_thetaBarHom_mu_smul φ 1 (const ⟨0, hn⟩)⟩
  map_mul' g₁ g₂ := rcvnSubgroup_eq_of_exists_smul_eq Y fun hn ↦ let u : X.A := const ⟨0, hn⟩
    ⟨φ u, by rw [rcvnMap_thetaBarHom_mu_smul, mul_smul, mul_smul,
      rcvnMap_thetaBarHom_mu_smul, rcvnMap_thetaBarHom_mu_smul]⟩
/-- Functor `F : RCVnCat.{u} n ⥤ PrincipalActionQuadCat.{u} n`. -/
noncomputable def rcvnToQuadFunctor (n : ℕ) : RCVnCat.{u} n ⥤ PrincipalActionQuadCat.{u} n where
  obj := rcvnToQuadObj
  map {X Y} (φ : ProtomodularHom n X.A Y.A) :=
    { toFun := φ, mapGroup := rcvnToQuadMapGroup φ
      map_smul' := fun g a ↦ (rcvnMap_thetaBarHom_mu_smul φ g a).symm
      map_mu' := fun g ↦ funext fun i ↦ by
        let x : X.A := const ⟨0, Fin.pos i⟩
        change φ (rcvnMu X g i) = rcvnMu Y (rcvnToQuadMapGroup φ g) i
        rw [rcvnMu_eq X g i x, rcvnMu_eq Y _ i (φ x), φ.map_alpha]
        exact congrArg (fun z ↦ alpha i z (φ x)) (rcvnMap_thetaBarHom_mu_smul φ g x).symm
      map_eps' := fun (a : Fin n → X.A) ↦ rcvnSubgroup_eq_of_exists_smul_eq Y fun hn ↦
        ⟨φ (const ⟨0, hn⟩), by
          change thetaBarHom _ (⇑φ ∘ rcvnMu X (thetaBarHom _ a)) • φ _ =
            thetaBarHom _ (⇑φ ∘ a) • φ _
          rw [rcvnMap_thetaBarHom_mu_smul, thetaBarHom_smul, thetaBarHom_smul, φ.map_theta]⟩ }
  map_id X := PrincipalActionQuadHom.ext rfl <| MonoidHom.ext fun g ↦
    rcvnSubgroup_eq_of_exists_smul_eq X fun hn ↦
      ⟨const ⟨0, hn⟩, rcvnMap_thetaBarHom_mu_smul (ProtomodularHom.id n X.A) g _⟩
  map_comp {X Y Z} (f : ProtomodularHom n X.A Y.A) (g : ProtomodularHom n Y.A Z.A) :=
    PrincipalActionQuadHom.ext rfl <| MonoidHom.ext fun a ↦
      rcvnSubgroup_eq_of_exists_smul_eq _ fun hn ↦ ⟨g (f (const ⟨0, hn⟩)), by
        change thetaBarHom _ (⇑(g.comp f) ∘ rcvnMu _ a) • (g.comp f) _ =
          thetaBarHom _ (⇑g ∘ rcvnMu _ (rcvnToQuadMapGroup f a)) • g (f _)
        rw [rcvnMap_thetaBarHom_mu_smul (g.comp f) a _, ProtomodularHom.comp_apply,
          rcvnMap_thetaBarHom_mu_smul g (rcvnToQuadMapGroup f a) _]
        exact congrArg g (rcvnMap_thetaBarHom_mu_smul f a _).symm⟩

/-- Protomodular algebra structure on `Y.A` induced by a principal-action quadruple `Y`. -/
@[instance_reducible] noncomputable def quadToRCVnProtomodularAlgebra
    (Y : PrincipalActionQuadObj.{u} n) : ProtomodularAlgebra n Y.A where
  theta a b := Y.eps a • b; alpha i a b := Y.mu ((Y.isPrincipal.equivOfBasepoint b).symm a) i
  const i := Y.mu 1 i
  alpha_self i a := by
    rw [(Y.isPrincipal.equivOfBasepoint_symm_eq_iff a a 1).mpr (one_smul Y.G a)]
  theta_alpha a b := by
    change Y.eps (Y.mu ((Y.isPrincipal.equivOfBasepoint b).symm a)) • b = a
    rw [Y.eps_mu, IsPrincipalAction.equivOfBasepoint_symm_smul]
/-- The `theta` operation of `quadToRCVnProtomodularAlgebra Y`. -/
@[simp] theorem quadToRCVnProtomodularAlgebra_theta (Y : PrincipalActionQuadObj.{u} n)
    (a : Fin n → Y.A) (b : Y.A) :
    (quadToRCVnProtomodularAlgebra Y).theta a b = Y.eps a • b := by rfl
/-- The `alpha` operation of `quadToRCVnProtomodularAlgebra Y`. -/
@[simp] theorem quadToRCVnProtomodularAlgebra_alpha (Y : PrincipalActionQuadObj.{u} n)
    (i : Fin n) (a b : Y.A) : (quadToRCVnProtomodularAlgebra Y).alpha i a b =
      Y.mu ((Y.isPrincipal.equivOfBasepoint b).symm a) i := by rfl
/-- The `const` element of `quadToRCVnProtomodularAlgebra Y`. -/
@[simp] theorem quadToRCVnProtomodularAlgebra_const (Y : PrincipalActionQuadObj.{u} n)
    (i : Fin n) : (quadToRCVnProtomodularAlgebra Y).const i = Y.mu 1 i := by rfl
/-- The protomodular algebra `quadToRCVnProtomodularAlgebra Y` is right-cancellable. -/
theorem quadToRCVn_isRightCancellable (Y : PrincipalActionQuadObj.{u} n) :
    @IsRightCancellable n Y.A (quadToRCVnProtomodularAlgebra Y) := by
  let _ := quadToRCVnProtomodularAlgebra Y; rw [isRightCancellable_iff]; intro i a a' b b'
  have hg (x : Y.A) : (Y.isPrincipal.equivOfBasepoint (Y.eps a' • x)).symm (Y.eps a • x) =
      Y.eps a * (Y.eps a')⁻¹ :=
    (Y.isPrincipal.equivOfBasepoint_symm_eq_iff _ _ _).mpr (by rw [mul_smul, inv_smul_smul])
  simp only [quadToRCVnProtomodularAlgebra_alpha,
    quadToRCVnProtomodularAlgebra_theta, hg b, hg b']
/-- Object map of the functor `G : PrincipalActionQuadCat.{u} n ⥤ RCVnCat.{u} n`. -/
@[expose] noncomputable def quadToRCVnObj (Y : PrincipalActionQuadCat.{u} n) : RCVnCat.{u} n where
  A := Y.A; inst := quadToRCVnProtomodularAlgebra Y
  isRightCancellable := quadToRCVn_isRightCancellable Y
/-- Functor `G : PrincipalActionQuadCat.{u} n ⥤ RCVnCat.{u} n`. -/
noncomputable def quadToRCVnFunctor (n : ℕ) : PrincipalActionQuadCat.{u} n ⥤ RCVnCat.{u} n where
  obj := quadToRCVnObj
  map {X Y} (f : PrincipalActionQuadHom X Y) :=
    { toFun := f.toFun
      map_theta' := fun (a : Fin n → X.A) (b : X.A) ↦
        (f.map_smul' (X.eps a) b).trans (congrArg (· • f.toFun b) (f.map_eps' a))
      map_alpha' := fun i (a b : X.A) ↦ by
        have hg : (Y.isPrincipal.equivOfBasepoint (f.toFun b)).symm (f.toFun a) =
            f.mapGroup ((X.isPrincipal.equivOfBasepoint b).symm a) :=
          (Y.isPrincipal.equivOfBasepoint_symm_eq_iff _ _ _).mpr <| by
            rw [← f.map_smul', IsPrincipalAction.equivOfBasepoint_symm_smul]
        change f.toFun (X.mu _ i) = Y.mu _ i; rw [hg, ← f.map_mu']; rfl
      map_const' := fun i ↦
        (congrFun (f.map_mu' 1) i).trans (congrArg (fun g ↦ Y.mu g i) f.mapGroup.map_one) }
  map_id _ := ProtomodularHom.ext fun _ ↦ rfl; map_comp _ _ := ProtomodularHom.ext fun _ ↦ rfl

private theorem quadToRCVn_rcvnToQuad_inst (X : RCVnCat.{u} n) :
    quadToRCVnProtomodularAlgebra (rcvnToQuadObj X) = X.inst :=
  ProtomodularAlgebra.ext rfl
    (funext fun i ↦ funext fun (a : X.A) ↦ funext fun (b : X.A) ↦ by
      change rcvnMu X ((isPrincipalAction_translationSubgroup
        X.isRightCancellable).equivOfBasepoint b |>.symm a) i = X.inst.alpha i a b
      rw [rcvnMu_eq X _ i b, IsPrincipalAction.equivOfBasepoint_symm_smul])
    (funext fun i ↦ by
      change rcvnMu X 1 i = X.inst.const i
      rw [rcvnMu_eq X 1 i (X.inst.const i), one_smul, X.inst.alpha_self])
/-- On objects, `G (F X) = X` strictly (`quadToRCVnObj (rcvnToQuadObj X) = X`). -/
theorem quadToRCVn_rcvnToQuad_obj (X : RCVnCat.{u} n) : quadToRCVnObj (rcvnToQuadObj X) = X := by
  have hi := quadToRCVn_rcvnToQuad_inst X; cases X; change RCVnObj.mk _ _ _ = _; congr 1
private noncomputable def rcvnUnitIso (n : ℕ) :
    Functor.id (RCVnCat.{u} n) ≅ rcvnToQuadFunctor n ⋙ quadToRCVnFunctor n :=
  NatIso.ofComponents (fun X ↦
    have h := quadToRCVn_rcvnToQuad_inst X
    { hom := ⟨id, fun _ _ ↦ rfl, fun i (a b : X.A) ↦ (congrArg (fun I ↦ I.alpha i a b) h).symm,
        fun i ↦ (congrArg (fun I ↦ I.const i) h).symm⟩
      inv := ⟨id, fun _ _ ↦ rfl, fun i (a b : X.A) ↦ congrArg (fun I ↦ I.alpha i a b) h,
        fun i ↦ congrArg (fun I ↦ I.const i) h⟩
      hom_inv_id := ProtomodularHom.ext fun _ ↦ rfl
      inv_hom_id := ProtomodularHom.ext fun _ ↦ rfl }) fun _ ↦ ProtomodularHom.ext fun _ ↦ rfl

private noncomputable abbrev qSub (Y : PrincipalActionQuadObj.{u} n) :=
  @translationSubgroup n Y.A (quadToRCVnProtomodularAlgebra Y) (quadToRCVn_isRightCancellable Y)
private theorem qSub_eq_of_smul (Y : PrincipalActionQuadObj.{u} n) {g₁ g₂ : qSub Y}
    (h : Nonempty Y.A → ∃ u : Y.A, g₁ • u = g₂ • u) : g₁ = g₂ := by
  let _ := quadToRCVnProtomodularAlgebra Y
  rcases isEmpty_or_nonempty Y.A with he | hne
  · exact Subtype.ext <| Equiv.Perm.ext fun a ↦ (he.false a).elim
  · obtain ⟨u, hu⟩ := h hne
    exact (isPrincipalAction_translationSubgroup _).isCancelSMul.right_cancel g₁ g₂ u hu
private noncomputable def quadCounitEquiv (Y : PrincipalActionQuadObj.{u} n) : Y.G ≃* qSub Y where
  toFun g := @thetaBarHom n Y.A (quadToRCVnProtomodularAlgebra Y)
    (quadToRCVn_isRightCancellable Y) (Y.mu g)
  invFun h := let _ := Classical.propDecidable (Nonempty Y.A)
    if hne : Nonempty Y.A then
      (Y.isPrincipal.equivOfBasepoint hne.some).symm (h • hne.some) else 1
  left_inv g := by
    dsimp; split_ifs with hne
    · exact (Y.isPrincipal.equivOfBasepoint_symm_eq_iff _ _ _).mpr
        (congrArg (· • hne.some) (Y.eps_mu g).symm)
    · rw [← Y.eps_mu 1, ← Y.eps_mu g]
      exact congrArg Y.eps (funext fun i ↦ False.elim (hne ⟨Y.mu 1 i⟩))
  right_inv h := qSub_eq_of_smul Y fun hne ↦ ⟨hne.some, by
    dsimp; split_ifs; exact (congrArg (· • hne.some) (Y.eps_mu _)).trans
      (IsPrincipalAction.equivOfBasepoint_symm_smul _ _ _)⟩
  map_mul' g₁ g₂ := qSub_eq_of_smul Y fun hne ↦ ⟨hne.some, by
    let _ := quadToRCVnProtomodularAlgebra Y
    simp only [mul_smul, thetaBarHom_smul, quadToRCVnProtomodularAlgebra_theta, Y.eps_mu]⟩
private theorem quadCounitEquiv_smul (Y : PrincipalActionQuadObj.{u} n) (g : Y.G) (a : Y.A) :
    quadCounitEquiv Y g • a = g • a := by
  change (quadToRCVnProtomodularAlgebra Y).theta (Y.mu g) a = g • a
  rw [quadToRCVnProtomodularAlgebra_theta, Y.eps_mu]
private theorem quadCounit_map_eps (Y : PrincipalActionQuadObj.{u} n) (a : Fin n → Y.A) :
    quadCounitEquiv Y (Y.eps a) = @thetaBarHom n Y.A (quadToRCVnProtomodularAlgebra Y)
      (quadToRCVn_isRightCancellable Y) a := by
  let _ := quadToRCVnProtomodularAlgebra Y
  exact qSub_eq_of_smul Y fun ⟨u⟩ ↦
    ⟨u, (quadCounitEquiv_smul Y (Y.eps a) u).trans (thetaBarHom_smul _ a u).symm⟩
private theorem quadCounit_mu (Y : PrincipalActionQuadObj.{u} n) (g : Y.G) :
    Y.mu g = rcvnMu (quadToRCVnObj Y) (quadCounitEquiv Y g) := funext fun i ↦ by
  let u : Y.A := Y.mu 1 ⟨0, Fin.pos i⟩
  have h1 : Y.mu g i = (quadToRCVnProtomodularAlgebra Y).alpha i (quadCounitEquiv Y g • u) u := by
    rw [quadToRCVnProtomodularAlgebra_alpha, quadCounitEquiv_smul,
      (Y.isPrincipal.equivOfBasepoint_symm_eq_iff u _ g).mpr rfl]
  exact h1.trans (rcvnMu_eq (quadToRCVnObj Y) (quadCounitEquiv Y g) i u).symm
private theorem quadCounit_nat {X Y : PrincipalActionQuadCat.{u} n}
    (f : PrincipalActionQuadHom X Y) (g : rSub (quadToRCVnObj X)) :
    (quadCounitEquiv Y).symm (rcvnToQuadMapGroup (X := quadToRCVnObj X)
      (Y := quadToRCVnObj Y) ((quadToRCVnFunctor n).map f) g) =
      f.mapGroup ((quadCounitEquiv X).symm g) := by
  let g' : qSub X := g; let x := (quadCounitEquiv X).symm g'
  change (quadCounitEquiv Y).symm _ = f.mapGroup x; apply (quadCounitEquiv Y).symm_apply_eq.mpr
  refine rcvnSubgroup_eq_of_exists_smul_eq (quadToRCVnObj Y) fun hn ↦
    ⟨f.toFun (X.mu 1 ⟨0, hn⟩), ?_⟩
  have hx : quadCounitEquiv X x = g' := (quadCounitEquiv X).apply_symm_apply g'
  have h2 : g' • (X.mu 1 ⟨0, hn⟩ : X.A) = x • X.mu 1 ⟨0, hn⟩ := hx ▸ quadCounitEquiv_smul X x _
  exact (rcvnMap_thetaBarHom_mu_smul ((quadToRCVnFunctor n).map f) g _).trans
    ((congrArg f.toFun h2).trans
      ((f.map_smul' x _).trans (quadCounitEquiv_smul Y (f.mapGroup x) _).symm))
private noncomputable def quadCounitIso (n : ℕ) :
    quadToRCVnFunctor n ⋙ rcvnToQuadFunctor n ≅ Functor.id (PrincipalActionQuadCat.{u} n) :=
  NatIso.ofComponents (fun Y ↦
    { hom := ⟨fun x : Y.A ↦ x, (quadCounitEquiv Y).symm.toMonoidHom,
        fun g (a : Y.A) ↦ (congrArg (· • a)
          ((quadCounitEquiv Y).apply_symm_apply (g : qSub Y)).symm).trans
          (quadCounitEquiv_smul Y _ a),
        fun g ↦ (congrArg (rcvnMu (quadToRCVnObj Y))
          ((quadCounitEquiv Y).apply_symm_apply (g : qSub Y)).symm).trans
          (quadCounit_mu Y _).symm,
        fun a ↦ (quadCounitEquiv Y).injective
          ((MulEquiv.apply_symm_apply _ _).trans (quadCounit_map_eps Y a).symm)⟩
      inv := ⟨fun x : Y.A ↦ x, (quadCounitEquiv Y).toMonoidHom,
        fun g a ↦ (quadCounitEquiv_smul Y g a).symm, quadCounit_mu Y, quadCounit_map_eps Y⟩
      hom_inv_id := PrincipalActionQuadHom.ext rfl <|
        MonoidHom.ext (quadCounitEquiv Y).apply_symm_apply
      inv_hom_id := PrincipalActionQuadHom.ext rfl <|
        MonoidHom.ext (quadCounitEquiv Y).symm_apply_apply })
    (fun f ↦ PrincipalActionQuadHom.ext rfl <| MonoidHom.ext (quadCounit_nat f))

/-- **Proposition 4.7**: Equivalence between `RCVnCat.{u} n` and
`PrincipalActionQuadCat.{u} n`. -/
noncomputable def rcvnEquivPrincipalActionQuad (n : ℕ) :
    RCVnCat.{u} n ≌ PrincipalActionQuadCat.{u} n :=
  CategoryTheory.Equivalence.mk (rcvnToQuadFunctor n) (quadToRCVnFunctor n)
    (rcvnUnitIso n) (quadCounitIso n)
/-- **Proposition 4.7 (strictness, inverse)**: `quadToRCVnObj Y` is strict iff `μ (ε a) = a`. -/
theorem isStrict_quadToRCVn_iff_leftInverse (Y : PrincipalActionQuadObj.{u} n) :
    IsStrict n (quadToRCVnObj Y) ↔ ∀ a : Fin n → Y.A, Y.mu (Y.eps a) = a := by
  change @IsStrict n Y.A (quadToRCVnProtomodularAlgebra Y) ↔ _
  let _ := quadToRCVnProtomodularAlgebra Y; rw [isStrict_iff]
  refine ⟨fun hs a ↦ funext fun i ↦ ?_, fun hinv i a b ↦ ?_⟩
  · have hi := hs i a (a i)
    change Y.mu ((Y.isPrincipal.equivOfBasepoint (a i)).symm (Y.eps a • a i)) i = a i at hi
    rwa [(Y.isPrincipal.equivOfBasepoint_symm_eq_iff (a i) _ (Y.eps a)).mpr rfl] at hi
  · change Y.mu ((Y.isPrincipal.equivOfBasepoint b).symm (Y.eps a • b)) i = a i
    rw [(Y.isPrincipal.equivOfBasepoint_symm_eq_iff b _ (Y.eps a)).mpr rfl, hinv a]
/-- **Proposition 4.7 (strictness)**: `quadToRCVnObj Y` is strict iff `ε, μ` are bijective. -/
theorem isStrict_quadToRCVn_iff (Y : PrincipalActionQuadObj.{u} n) :
    IsStrict n (quadToRCVnObj Y) ↔ Function.Bijective Y.eps ∧ Function.Bijective Y.mu := by
  rw [isStrict_quadToRCVn_iff_leftInverse]
  exact ⟨fun h ↦ ⟨⟨fun a₁ a₂ e ↦ by rw [← h a₁, ← h a₂, e], fun g ↦ ⟨Y.mu g, Y.eps_mu g⟩⟩,
    ⟨fun g₁ g₂ e ↦ by rw [← Y.eps_mu g₁, ← Y.eps_mu g₂, e], fun a ↦ ⟨Y.eps a, h a⟩⟩⟩,
    fun ⟨heps, _⟩ a ↦ heps.1 (Y.eps_mu (Y.eps a))⟩
/-- **Proposition 4.7 (`RCVnCat` strictness)**: `X` is strict iff `F(X)` has bijective `ε, μ`. -/
theorem isStrict_rcvn_iff_bijective_eps_mu (X : RCVnCat.{u} n) : IsStrict n X.A ↔
    Function.Bijective (rcvnToQuadObj X).eps ∧ Function.Bijective (rcvnToQuadObj X).mu :=
  (congrArg (fun Z : RCVnCat.{u} n ↦ IsStrict n Z.A)
    (quadToRCVn_rcvnToQuad_obj X)).symm.to_iff.trans (isStrict_quadToRCVn_iff (rcvnToQuadObj X))
/-- **Proposition 4.7 (`n = 1` group characterization)**: For `n = 1`, `quadToRCVnObj Y` is a
group with `mul = theta` and `1 = const 0 = Y.mu 1 0` iff `Y.eps (fun _ ↦ a) • Y.mu 1 0 = a`. -/
theorem isGroup_quadToRCVn_iff (Y : PrincipalActionQuadObj.{u} 1) :
    (∃ inst : Group Y.A,
      (∀ a b : Y.A, (quadToRCVnObj Y).inst.theta (fun _ ↦ a) b = @Mul.mul Y.A inst.toMul a b) ∧
      (quadToRCVnObj Y).inst.const 0 = @One.one Y.A inst.toOne) ↔
      ∀ a : Y.A, Y.eps (fun _ ↦ a) • Y.mu 1 0 = a := by
  have htfae := (@lemma3_5_tfae Y.A (quadToRCVnProtomodularAlgebra Y)).out 1 3
  exact ⟨fun h ↦ (htfae.mpr h).2, fun h ↦ htfae.mp ⟨quadToRCVn_isRightCancellable Y, h⟩⟩
/-- Any group structure on `Y.A` with `mul = theta` automatically has `1 = Y.mu 1 0`. -/
theorem isGroup_quadToRCVn_any_unit_iff (Y : PrincipalActionQuadObj.{u} 1) :
    (∃ inst : Group Y.A, ∀ a b : Y.A,
      (quadToRCVnObj Y).inst.theta (fun _ ↦ a) b = @Mul.mul Y.A inst.toMul a b) ↔
      ∀ a : Y.A, Y.eps (fun _ ↦ a) • Y.mu 1 0 = a := by
  refine ⟨fun ⟨inst, hmul⟩ ↦ (isGroup_quadToRCVn_iff Y).mp ⟨inst, hmul, ?_⟩, fun h ↦
    let ⟨inst, hmul, _⟩ := (isGroup_quadToRCVn_iff Y).mpr h; ⟨inst, hmul⟩⟩
  let _ : Group Y.A := inst
  exact ((@mul_one Y.A _ ((quadToRCVnObj Y).inst.const 0)).symm.trans (hmul _ 1).symm).trans
    ((congrArg (fun u ↦ (quadToRCVnProtomodularAlgebra Y).theta u (1 : Y.A))
      (funext fun i ↦ congrArg _ (Subsingleton.elim 0 i))).trans
      (@theta_const 1 _ (quadToRCVnProtomodularAlgebra Y) 1))

end Prop47
end Papers.arxiv_2103_00278
